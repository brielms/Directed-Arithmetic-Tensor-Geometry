/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.ES.BrooksAndPlanar
import DATG.Targets.ES.AsymFiveAndWeightedDAG
import DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
import DATG.Targets.ES.UnconditionalSixReselection
import Mathlib.Tactic

/-!
# DATG.Targets.ES.RescuedSixColorAndGlobalSix — Rescued 6-Color KP Saddles (`51/130`, `79/130`, `53/105`), Unconditional `Δ⁻ ≤ 6, 7`, Auto-Peel Unrestricted `W₄ ∪ W₅` Half Closure, & `pOrd` / `H₈^rot` Obstructions

Machine-checked Lean 4.35 certification of Carbon #8 Objective 1 (Theorems 1.1, 1.2, 1.3 &
Obstructions 1.A, 1.B) for the Erdős–Székely quasi-kernel conjecture (`ES-QK`), allowing
arbitrary digons and unbounded out-degrees throughout:

1. **Theorem 1.1 (`tbSingletonFirstSet`, `isKernelPerfect_tbSingletonFirstSet`,
   `deltaIn_le_three_kp_cover_51_130`, `deltaIn_le_four_vQK_le_79_130`,
   `deltaIn_le_three_vQK_le_53_105`):**
   - Singleton-first 4-block KP law `tbSingletonFirstSet` (`P_{1,2,2,1}`) and unconditional
     hereditary kernel-perfection (arbitrary digons).
   - Full Block-0 depth-2 rescue on `tbEvenSet` (`P_{2,2,2}`) and `tbSingletonFirstSet`
     (`P_{1,2,2,1}`), combined with exact single-owner loss bounds on `paletteThresholdSet`
     (`Local2`) and fast `decide +kernel` finite orbit certification:
     * `6 : 1 : 6` saddle (`kappaRescued616 = (1, 259/390, 287/585, 51/130)`):
       `Δ⁻(D) ≤ 3 ⇒ γ_KP, γ_cov ≥ 51 / 130` (beating `7 / 18`) and
       `Δ⁻(D) ≤ 4 ⇒ HasQKLoadLe (79 / 130)`, `130 * D.q2 ≤ 79 * |V|`, weighted 2-QK, `DPCG.vQK ≤ 79 / 130`;
     * `3 : 4` two-law saddle (`kappaRescued34 = (1, 2/3, 52/105, 8/21)`):
       unconditional non-planar arbitrary-digon `Δ⁻(D) ≤ 3 ⇒ HasQKLoadLe (53 / 105)`,
       `105 * D.q2 ≤ 53 * |V|`, weighted 2-QK, `DPCG.vQK ≤ 53 / 105`.
2. **Theorem 1.2 (`deltaIn_le_six_q2_le_1902_3695`, `deltaIn_le_seven_q2_le_657_1184`):**
   - Upgraded unconditional global-reselection size bounds (arbitrary digons, zero forbidden cycles):
     `Δ⁻(D) ≤ 6 ⇒ 3695 * D.q2 ≤ 1902 * |V|` (`< 926 / 1785`) and
     `Δ⁻(D) ≤ 7 ⇒ 1184 * D.q2 ≤ 657 * |V|` (`< 5040 / 9071`).
3. **Theorem 1.3 (`deltaIn_le_six_auto_peel_unrestricted_W4_W5_q2_le_half`):**
   - Automatic peeling of all weight-4 cycles `Cyc₄`, all weight-3 regular 5-tournaments `𝒞₅`,
     and all mixed `(w ∈ {3, 4}, d⁻ ≤ 1)` cycles `Cyc(U₁)`, plus unrestricted `W₄ ∪ W₅`
     backward contraction proving `2 * D.q2 ≤ |V|` at `Δ⁻(D) ≤ 6` whenever `d⁻_{D^a[H₀]}(v) ≤ 4 - w(v)`
     holds solely on `w ∈ {2, 3}` (zero assumptions on `W₄` or `W₅`!).
4. **Certified Obstructions 1.A & 1.B (`pord_deltaIn_six_dual_wall`,
   `h8rot_naive_holeRotation_refutation`):**
   - Exact algebraic `pOrd` dual lower bound `λ ≥ max((3 - 2c_E - 2b₀(3))/6, (7 - 5c_E - 4b₀(3))/12)`,
     forcing `1 / 30 ≤ λ` even under an oracle `γ_KP = 1 / 2` law on `U_samp`.
   - Explicit 8-vertex oriented `C₅^{1,2}`-free weight-3 witness `H₈^rot` where Hole-Rotation Red
     5-DAG `K₁ = {0,1,2,3,4}` gives `78 < 80` (`-2`), while cover-optimal 5-DAG `K₂ = {0,1,3,4,6}`
     gives `≥ 90 > 80` (`+10`) against every valid maximal independent hit.
-/

namespace DATG.Targets.ES.RescuedSixColorAndGlobalSix

open Finset
open scoped BigOperators Classical
open DATG.Core
open DATG.Core.Bridges
open DATG.Targets.ES.BrooksAndPlanar
open DATG.Targets.ES.AsymFiveAndWeightedDAG
open DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
open DATG.Targets.ES.UnconditionalSixReselection

/-! ## Section 1: Fixed-Prefix Permutation Counting & `tbSingletonFirstSet` (`P_{1,2,2,1}`) -/

section RescuedSixColorLaw

variable {V : Type*}

/-- Exact count of permutations `π : Equiv.Perm α` extending a fixed injection `e : ↥U ↪ α`. -/
private lemma card_perm_extending_r6 {α : Type*} [Fintype α] [DecidableEq α]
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
        ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => by change g x.1 = e x; simp [g, x.2]⟩⟩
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

/-- Universal triple-target permutation count for fixed-prefix Block-0 rescue. -/
private lemma card_perm_maps_triple_into_r6 {α : Type*} [Fintype α] [DecidableEq α]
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
          intro x₁ x₂ h; dsimp only [fU] at h
          by_cases hp1 : x₁.1 ∈ P <;> by_cases hp2 : x₂.1 ∈ P
          · simp only [hp1, hp2, ↓reduceDIte] at h
            exact Subtype.ext (congrArg (Subtype.val : ↥P → α) (eP.injective (Subtype.ext h)))
          · by_cases ha2 : x₂.1 ∈ A
            · simp only [hp1, hp2, ha2, ↓reduceDIte] at h
              exact False.elim (Finset.disjoint_left.mp hQR₂ (eP ⟨x₁.1, hp1⟩).2 (h ▸ hR (eA ⟨x₂.1, ha2⟩).2))
            · simp only [hp1, hp2, ha2, ↓reduceDIte] at h
              exact False.elim (Finset.disjoint_left.mp hQR₂ (eP ⟨x₁.1, hp1⟩).2 (h ▸ (Finset.mem_sdiff.mp (eB _).2).1))
          · by_cases ha1 : x₁.1 ∈ A
            · simp only [hp1, hp2, ha1, ↓reduceDIte] at h
              exact False.elim (Finset.disjoint_left.mp hQR₂ (eP ⟨x₂.1, hp2⟩).2 (h.symm ▸ hR (eA ⟨x₁.1, ha1⟩).2))
            · simp only [hp1, hp2, ha1, ↓reduceDIte] at h
              exact False.elim (Finset.disjoint_left.mp hQR₂ (eP ⟨x₂.1, hp2⟩).2 (h.symm ▸ (Finset.mem_sdiff.mp (eB _).2).1))
          · by_cases ha1 : x₁.1 ∈ A <;> by_cases ha2 : x₂.1 ∈ A
            · simp only [hp1, hp2, ha1, ha2, ↓reduceDIte] at h
              exact Subtype.ext (congrArg (Subtype.val : ↥A → α) (eA.injective (Subtype.ext h)))
            · simp only [hp1, hp2, ha1, ha2, ↓reduceDIte] at h
              exact False.elim ((Finset.mem_sdiff.mp (eB _).2).2
                (h ▸ Finset.mem_image_of_mem (fun a : ↥A => (eA a).1) (Finset.mem_univ (⟨x₁.1, ha1⟩ : ↥A))))
            · simp only [hp1, hp2, ha1, ha2, ↓reduceDIte] at h
              exact False.elim ((Finset.mem_sdiff.mp (eB _).2).2
                (h.symm ▸ Finset.mem_image_of_mem (fun a : ↥A => (eA a).1) (Finset.mem_univ (⟨x₂.1, ha2⟩ : ↥A))))
            · simp only [hp1, hp2, ha1, ha2, ↓reduceDIte] at h
              exact Subtype.ext (congrArg (Subtype.val : ↥B → α) (eB.injective (Subtype.ext h)))
        let eU : ↥U ↪ α := ⟨fU, hfU_inj⟩
        have hEq_filt : fibB eB = Finset.univ.filter (fun π : Equiv.Perm α => ∀ x : ↥U, π x.1 = eU x) := by
          ext π; simp only [fibB, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hP, hA, hB⟩ ⟨x, hx⟩
            change π x = fU ⟨x, hx⟩; dsimp only [fU]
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
        rw [hEq_filt, card_perm_extending_r6 U eU, hU_card, Nat.sub_add_eq, Nat.sub_add_eq]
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

private lemma card_perm_symm_fixed_prefix_win_r6 {α : Type*} [Fintype α] [DecidableEq α]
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
  have hsymm : ∀ (R₁' : Finset α), R₁' ⊆ R₂ →
      (Finset.univ.filter (fun π : Equiv.Perm α =>
        (∀ p ∈ P, π.symm p ∈ Q) ∧ (∀ a ∈ A, π.symm a ∈ R₁') ∧ (∀ b ∈ B, π.symm b ∈ R₂))).card =
      Q.card.descFactorial P.card * R₁'.card.descFactorial A.card *
        (R₂.card - A.card).descFactorial B.card *
        (Fintype.card α - P.card - A.card - B.card).factorial := fun R₁' hR' => by
    let S₁ := Finset.univ.filter (fun π : Equiv.Perm α =>
      (∀ p ∈ P, π.symm p ∈ Q) ∧ (∀ a ∈ A, π.symm a ∈ R₁') ∧ (∀ b ∈ B, π.symm b ∈ R₂))
    let S₂ := Finset.univ.filter (fun π : Equiv.Perm α =>
      (∀ p ∈ P, π p ∈ Q) ∧ (∀ a ∈ A, π a ∈ R₁') ∧ (∀ b ∈ B, π b ∈ R₂))
    have himg : S₁.image Equiv.symm = S₂ := by
      ext σ; simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨π, hπ, heq⟩ => heq ▸ hπ,
        fun hσ => ⟨σ.symm, by simpa only [Equiv.symm_symm] using hσ, Equiv.symm_symm σ⟩⟩
    have hc : S₁.card = S₂.card := by
      rw [← himg, Finset.card_image_of_injective _ Equiv.symm_bijective.injective]
    exact hc.trans (card_perm_maps_triple_into_r6 hPA hPB hAB hQR₂ hR')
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
  rw [hEq, Finset.card_sdiff_of_subset hSkip_sub]
  change All.card - Skip.card = _
  rw [hsymm R₂ Finset.Subset.rfl, hsymm R₁ hR, ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.mul_sub_left_distrib]

/-- Block index `blk1221 π c = ((π.symm c).val + 1) / 2 ∈ {0, 1, 2, 3}` for `P_{1,2,2,1}`:
`C₀ = {π 0}`, `C₁ = {π 1, π 2}`, `C₂ = {π 3, π 4}`, `C₃ = {π 5}`. -/
def blk1221 (π : Equiv.Perm (Fin 6)) (c : Fin 6) : ℕ :=
  ((π.symm c).val + 1) / 2

/-- Inductive 4-block union for `P_{1,2,2,1}` (`K₀ = ∅`, `K_{r+1} = K_r ∪ {v ∈ V_r : N⁻_T(v) ∩ K_r = ∅}`). -/
noncomputable def tbSingletonFirstUnion [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) : ℕ → Finset V
  | 0 => ∅
  | r + 1 =>
    let prev := tbSingletonFirstUnion D T col π r
    prev ∪ (T.filter (fun v => blk1221 π (col v) = r)).filter (fun v => ∀ u ∈ prev, ¬ D.adj u v)

/-- **Singleton-First 4-Block KP Set `tbSingletonFirstSet` (`P_{1,2,2,1}`):**
`C₀ = {π 0}` (independent), `C₁ = {π 1, π 2}` (bipartite), `C₂ = {π 3, π 4}` (bipartite),
`C₃ = {π 5}` (independent). -/
noncomputable def tbSingletonFirstSet [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) : Finset V :=
  tbSingletonFirstUnion D T col π 4

private lemma tbSingletonFirstUnion_subset [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    ∀ r, tbSingletonFirstUnion D T col π r ⊆ T
  | 0 => Finset.empty_subset _
  | r + 1 => Finset.union_subset (tbSingletonFirstUnion_subset D T col π r)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))

private lemma tbSingletonFirstUnion_mono [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    tbSingletonFirstUnion D T col π r₁ ⊆ tbSingletonFirstUnion D T col π r₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma tbSingletonFirstUnion_block_lt [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    ∀ (r : ℕ) {v : V}, v ∈ tbSingletonFirstUnion D T col π r → blk1221 π (col v) < r
  | 0, _, hv => False.elim (Finset.notMem_empty _ hv)
  | r + 1, _, hv => by
    rcases Finset.mem_union.mp hv with hprev | hcur
    · exact Nat.lt_succ_of_lt (tbSingletonFirstUnion_block_lt D T col π r hprev)
    · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hcur).1).2; omega

/-- **Unconditional Hereditary Kernel-Perfection of `tbSingletonFirstSet` (`P_{1,2,2,1}`, Arbitrary Digons):** -/
theorem isKernelPerfect_tbSingletonFirstSet [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    (π : Equiv.Perm (Fin 6)) :
    D.IsKernelPerfect (tbSingletonFirstSet D T col π) := by
  have hcol_ind : ∀ c : Fin 6, D.IsIndep (T.filter (fun v => col v = c)) := fun c u hu v hv hadj =>
    hproper u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hblk_kp : ∀ r < 4, D.IsKernelPerfect (T.filter (fun v => blk1221 π (col v) = r)) := by
    intro r hr4
    interval_cases r
    · have hsub : T.filter (fun v => blk1221 π (col v) = 0) ⊆ T.filter (fun v => col v = π 0) := by
        intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvT, h0⟩
        unfold blk1221 at h0
        have hs : π.symm (col v) = 0 := Fin.ext (by omega)
        exact Finset.mem_filter.mpr ⟨hvT, by rw [← hs, Equiv.apply_symm_apply]⟩
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind (π 0))
        (fun _ h => False.elim (Finset.notMem_empty _ h)) U (hU.trans (hsub.trans Finset.subset_union_left))
    · have hsub : T.filter (fun v => blk1221 π (col v) = 1) ⊆
          T.filter (fun v => col v = π 1) ∪ T.filter (fun v => col v = π 2) := by
        intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvT, h1⟩
        unfold blk1221 at h1
        rcases (show (π.symm (col v)).val = 1 ∨ (π.symm (col v)).val = 2 by omega) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, by
            have hs : π.symm (col v) = 1 := Fin.ext ha; rw [← hs, Equiv.apply_symm_apply]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, by
            have hs : π.symm (col v) = 2 := Fin.ext hb; rw [← hs, Equiv.apply_symm_apply]⟩)
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind (π 1)) (hcol_ind (π 2)) U (hU.trans hsub)
    · have hsub : T.filter (fun v => blk1221 π (col v) = 2) ⊆
          T.filter (fun v => col v = π 3) ∪ T.filter (fun v => col v = π 4) := by
        intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvT, h2⟩
        unfold blk1221 at h2
        rcases (show (π.symm (col v)).val = 3 ∨ (π.symm (col v)).val = 4 by omega) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, by
            have hs : π.symm (col v) = 3 := Fin.ext ha; rw [← hs, Equiv.apply_symm_apply]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, by
            have hs : π.symm (col v) = 4 := Fin.ext hb; rw [← hs, Equiv.apply_symm_apply]⟩)
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind (π 3)) (hcol_ind (π 4)) U (hU.trans hsub)
    · have hsub : T.filter (fun v => blk1221 π (col v) = 3) ⊆ T.filter (fun v => col v = π 5) := by
        intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvT, h3⟩
        unfold blk1221 at h3; have hlt := (π.symm (col v)).isLt
        have hs : π.symm (col v) = 5 := Fin.ext (by omega)
        exact Finset.mem_filter.mpr ⟨hvT, by rw [← hs, Equiv.apply_symm_apply]⟩
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind (π 5))
        (fun _ h => False.elim (Finset.notMem_empty _ h)) U (hU.trans (hsub.trans Finset.subset_union_left))
  suffices ∀ r ≤ 4, D.IsKernelPerfect (tbSingletonFirstUnion D T col π r) from this 4 le_rfl
  intro r hr; induction r with
  | zero =>
    intro U hU; simp only [tbSingletonFirstUnion] at hU; rw [Finset.subset_empty.mp hU]
    exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
  | succ r ih =>
    exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D (ih (by omega))
      (fun U hU => hblk_kp r (by omega) U (hU.trans (Finset.filter_subset _ _)))
      (fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu)

/-- Exact rescued survival weight per outside pair `P ⊆ Out` (`|P| = 2`) for `tbEvenSet` (`P_{2,2,2}`). -/
def w222 (k_al : ℕ) : ℕ :=
  2 * ((4 - 2) * (3).descFactorial k_al + (2 - 0) * (1).descFactorial k_al) * (3 - k_al).factorial

/-- Exact rescued survival weight per outside singleton `c₀ ∈ Out` for `tbSingletonFirstSet` (`P_{1,2,2,1}`). -/
def w1221 (k_al : ℕ) : ℕ :=
  ((5 - 3) * (4).descFactorial k_al + (3 - 1) * (2).descFactorial k_al +
   (1 - 0) * (0).descFactorial k_al) * (4 - k_al).factorial

/-- Exact single-owner loss count (out of `720`) in `paletteThresholdSet` (`Local2`). -/
def loss6Single (s h : ℕ) : ℕ :=
  if s < 2 then 0
  else 720 / (s * (s - 1)) - 720 / ((s + h) * (s + h - 1)) -
    h * (h - 1) * 720 / ((s + h) * (s + h - 1) * s * (s - 1))

/-- **Block-0 Depth-2 Rescue Lower Bound for `tbEvenSet` (`P_{2,2,2}`):** -/
private lemma tbEvenSet_six_block0_rescue_count [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {v : V} (hv : v ∈ T) :
    let Sv := paletteOf D T col v
    let Out := Finset.univ \ Sv
    240 + ∑ P ∈ Out.powersetCard 2,
      w222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (paletteOf D T col u \ Sv))).image col).card ≤
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π)).card := by
  intro Sv Out
  let Q0 : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => i.val < 2)
  have hQ0_card : Q0.card = 2 := by decide
  let R (t : ℕ) : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => 2 * t ≤ i.val)
  have hR_card : ∀ t ≤ 3, (R t).card = 6 - 2 * t := fun t ht => by interval_cases t <;> decide
  have hR_sub : ∀ t, R (t + 1) ⊆ R t := fun t i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have hQ0_disj_R : ∀ t, 1 ≤ t → Disjoint Q0 (R t) := fun t ht =>
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hmono : ∀ π t₁ t₂, t₁ ≤ t₂ →
      tbEvenUnion D T (r := 3) col π t₁ ⊆ tbEvenUnion D T (r := 3) col π t₂ := by
    intro π t₁ t₂ hle; induction hle with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans Finset.subset_union_left
  have hsub_T : ∀ π t, tbEvenUnion D T (r := 3) col π t ⊆ T := by
    intro π t; induction t with
    | zero => exact Finset.empty_subset _
    | succ t ih => exact Finset.union_subset ih ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))
  have hblk_lt : ∀ π t {w}, w ∈ tbEvenUnion D T (r := 3) col π t → (π.symm (col w)).val / 2 < t := by
    intro π t; induction t with
    | zero => intro _ h; exact False.elim (Finset.notMem_empty _ h)
    | succ t ih =>
      intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
      · exact Nat.lt_succ_of_lt (ih h1)
      · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
  let Ev0 : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter (fun π => ¬ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R 1))
  have hEv0_card : Ev0.card = 240 := by
    have h := card_perm_symm_fixed_prefix_win_r6 (P := (∅ : Finset (Fin 6))) (A := {col v}) (B := ∅)
      (Q := ∅) (R₁ := R 1) (R₂ := Finset.univ)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) (Finset.subset_univ _)
      (fun π => ¬ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R 1)) (fun _ => by simp)
    rw [Finset.card_empty, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, hR_card 1 (by omega)] at h
    change Ev0.card = _ at h; rw [h]; decide
  have hEv0_sub : Ev0 ⊆ Finset.univ.filter (fun π => v ∈ tbEvenSet D T (r := 3) col π) := by
    intro π hπ
    have hnot := (Finset.mem_filter.mp hπ).2
    have hlt2 : (π.symm (col v)).val < 2 := by
      by_contra hge; exact hnot (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_singleton.mp ha]; omega⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono π 1 3 (by omega) ?_⟩
    simp only [tbEvenUnion, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]
    exact Or.inr ⟨hv, by omega⟩
  let Bal (P : Finset (Fin 6)) : Finset (Fin 6) :=
    ((D.inNbrsOn T v).filter (fun u => Disjoint P (paletteOf D T col u \ Sv))).image col
  let WinP (P : Finset (Fin 6)) (t : ℕ) : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter (fun π =>
      (∀ p ∈ P, π.symm p ∈ Q0) ∧ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R t) ∧
      (∀ b ∈ Bal P, π.symm b ∈ R t) ∧ ¬ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R (t + 1)))
  let EvP (P : Finset (Fin 6)) : Finset (Equiv.Perm (Fin 6)) := WinP P 1 ∪ WinP P 2
  have hWinP_blk : ∀ {P t π}, π ∈ WinP P t → (π.symm (col v)).val / 2 = t := by
    intro P t π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hAt, _, hnot1⟩
    have hge : 2 * t ≤ (π.symm (col v)).val := (Finset.mem_filter.mp (hAt (col v) (Finset.mem_singleton_self _))).2
    have hlt : (π.symm (col v)).val < 2 * (t + 1) := by
      by_contra hge'; exact hnot1 (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_singleton.mp ha]; omega⟩)
    omega
  have hWinP_sub : ∀ P ∈ Out.powersetCard 2, ∀ t ∈ ({1, 2} : Finset ℕ),
      WinP P t ⊆ Finset.univ.filter (fun π => v ∈ tbEvenSet D T (r := 3) col π) := by
    intro P hP t ht π hπ
    have hP_sub : P ⊆ Out := (Finset.mem_powersetCard.mp hP).1
    have ht12 : t = 1 ∨ t = 2 := by simpa using ht
    have hblk := hWinP_blk hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hPQ0, _, hBt, _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono π (t + 1) 3 (by omega) ?_⟩
    simp only [tbEvenUnion, Finset.mem_union, Finset.mem_filter]
    refine Or.inr ⟨⟨hv, hblk⟩, fun u huPrev huv => ?_⟩
    have huT : u ∈ T := hsub_T π t huPrev
    have hblku : (π.symm (col u)).val / 2 < t := hblk_lt π t huPrev
    have hdisj_u : Disjoint P (paletteOf D T col u \ Sv) := by
      rw [Finset.disjoint_left]; intro c hcP hcOu
      have hcSu : c ∈ paletteOf D T col u := (Finset.mem_sdiff.mp hcOu).1
      have hcNotSv : c ∉ Sv := (Finset.mem_sdiff.mp hcOu).2
      have hcNotcu : c ≠ col u := fun h => hcNotSv (h ▸ pred_col_mem_paletteOf D T col huT huv)
      have hc_im : c ∈ (D.inNbrsOn T u).image col := (Finset.mem_insert.mp hcSu).resolve_left hcNotcu
      rcases Finset.mem_image.mp hc_im with ⟨w, hw, hcw⟩
      have hwT : w ∈ T := (D.mem_inNbrsOn.mp hw).1
      have hwu : D.adj w u := (D.mem_inNbrsOn.mp hw).2
      have hcw_lt2 : (π.symm (col w)).val < 2 := by rw [hcw]; exact (Finset.mem_filter.mp (hPQ0 c hcP)).2
      have hwK1 : w ∈ tbEvenUnion D T (r := 3) col π 1 := by
        simp only [tbEvenUnion, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true]
        exact Or.inr ⟨hwT, by omega⟩
      have himg_eq : P.image π.symm = Q0 := Finset.eq_of_subset_of_card_le
        (fun i hi => by rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩; exact hPQ0 p hp)
        (by rw [Finset.card_image_of_injective _ π.symm.injective, (Finset.mem_powersetCard.mp hP).2, hQ0_card])
      have hcu_notP : col u ∉ P := fun h => (Finset.mem_sdiff.mp (hP_sub h)).2 (pred_col_mem_paletteOf D T col huT huv)
      have hcu_ge2 : 2 ≤ (π.symm (col u)).val := by
        by_contra hlt2
        have hm : π.symm (col u) ∈ Q0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [← himg_eq, Finset.mem_image] at hm
        rcases hm with ⟨p, hp, hpq⟩; exact hcu_notP (π.symm.injective hpq ▸ hp)
      have huNotIn : ∀ s, u ∉ tbEvenUnion D T (r := 3) col π s := by
        intro s; induction s with
        | zero => exact Finset.notMem_empty _
        | succ s ih =>
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact ih h1
          · rcases Finset.mem_filter.mp h2 with ⟨h2', hno⟩
            have hdiv : (π.symm (col u)).val / 2 = s := (Finset.mem_filter.mp h2').2
            exact hno w (hmono π 1 s (by omega) hwK1) hwu
      exact huNotIn t huPrev
    have hcu_Bal : col u ∈ Bal P := Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨D.mem_inNbrsOn.mpr ⟨huT, huv⟩, hdisj_u⟩, rfl⟩
    have hge : 2 * t ≤ (π.symm (col u)).val := (Finset.mem_filter.mp (hBt (col u) hcu_Bal)).2
    omega
  have hEvP_card : ∀ P ∈ Out.powersetCard 2, (EvP P).card = w222 (Bal P).card := by
    intro P hP
    have hP_sub : P ⊆ Out := (Finset.mem_powersetCard.mp hP).1
    have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    have hPA : Disjoint P {col v} := Finset.disjoint_singleton_right.mpr fun h =>
      (Finset.mem_sdiff.mp (hP_sub h)).2 (col_mem_paletteOf D T col v)
    have hBal_sub : Bal P ⊆ Sv := fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
      have hu' := D.mem_inNbrsOn.mp (Finset.mem_filter.mp hu).1
      exact pred_col_mem_paletteOf D T col hu'.1 hu'.2
    have hPB : Disjoint P (Bal P) := Finset.disjoint_left.mpr fun c hcP hcB =>
      (Finset.mem_sdiff.mp (hP_sub hcP)).2 (hBal_sub hcB)
    have hAB : Disjoint ({col v} : Finset (Fin 6)) (Bal P) := Finset.disjoint_singleton_left.mpr fun hcB => by
      rcases Finset.mem_image.mp hcB with ⟨u, hu, hcu⟩
      have hu' := D.mem_inNbrsOn.mp (Finset.mem_filter.mp hu).1
      exact hproper u hu'.1 v hv hu'.2 hcu
    have hWin_c : ∀ t, 1 ≤ t → t ≤ 2 →
        (WinP P t).card = 2 * ((6 - 2 * t) - (6 - 2 * (t + 1))) *
          (6 - 2 * t - 1).descFactorial (Bal P).card * (6 - 2 - 1 - (Bal P).card).factorial := by
      intro t ht1 ht2
      have h := card_perm_symm_fixed_prefix_win_r6 hPA hPB hAB (hQ0_disj_R t ht1) (hR_sub t)
        (fun π => (∀ p ∈ P, π.symm p ∈ Q0) ∧ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R t) ∧
          (∀ b ∈ Bal P, π.symm b ∈ R t) ∧ ¬ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R (t + 1)))
        (fun _ => Iff.rfl)
      rw [hQ0_card, hP2, Finset.card_singleton, hR_card t (by omega), hR_card (t + 1) (by omega), Fintype.card_fin] at h
      change (WinP P t).card = _ at h
      rw [h]; simp only [Nat.descFactorial_one, show Nat.descFactorial 2 2 = 2 by decide]
    have hd12 : Disjoint (WinP P 1) (WinP P 2) := Finset.disjoint_left.mpr fun π h1 h2 => by
      have := hWinP_blk h1; have := hWinP_blk h2; omega
    dsimp only [EvP]
    rw [Finset.card_union_of_disjoint hd12, hWin_c 1 le_rfl (by omega), hWin_c 2 (by omega) le_rfl]
    unfold w222; ring
  have hEvP_disj : Set.PairwiseDisjoint (↑(Out.powersetCard 2) : Set (Finset (Fin 6))) EvP := by
    intro P₁ hP₁ P₂ hP₂ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
    have h1Q : ∀ p ∈ P₁, π.symm p ∈ Q0 := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have h2Q : ∀ p ∈ P₂, π.symm p ∈ Q0 := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have h1eq : P₁.image π.symm = Q0 := Finset.eq_of_subset_of_card_le
      (fun i hi => by rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩; exact h1Q p hp)
      (by rw [Finset.card_image_of_injective _ π.symm.injective, (Finset.mem_powersetCard.mp hP₁).2, hQ0_card])
    have h2eq : P₂.image π.symm = Q0 := Finset.eq_of_subset_of_card_le
      (fun i hi => by rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩; exact h2Q p hp)
      (by rw [Finset.card_image_of_injective _ π.symm.injective, (Finset.mem_powersetCard.mp hP₂).2, hQ0_card])
    ext c
    have h1i : c ∈ P₁ ↔ π.symm c ∈ Q0 := by
      rw [← h1eq, Finset.mem_image]; exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨p, hp, heq⟩ => π.symm.injective heq ▸ hp⟩
    have h2i : c ∈ P₂ ↔ π.symm c ∈ Q0 := by
      rw [← h2eq, Finset.mem_image]; exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨p, hp, heq⟩ => π.symm.injective heq ▸ hp⟩
    exact h1i.trans h2i.symm
  have hEv0_disj : Disjoint Ev0 ((Out.powersetCard 2).biUnion EvP) := by
    refine Finset.disjoint_left.mpr fun π h0 hU => ?_
    rcases Finset.mem_biUnion.mp hU with ⟨P, _, hP⟩
    have hA1 : ∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R 1 := by
      rcases Finset.mem_union.mp hP with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.2.1
      · exact fun a ha => hR_sub 1 ((Finset.mem_filter.mp h2).2.2.1 a ha)
    exact (Finset.mem_filter.mp h0).2 hA1
  have htot_sub : Ev0 ∪ (Out.powersetCard 2).biUnion EvP ⊆
      Finset.univ.filter (fun π => v ∈ tbEvenSet D T (r := 3) col π) :=
    Finset.union_subset hEv0_sub (Finset.biUnion_subset.mpr fun P hP =>
      Finset.union_subset (hWinP_sub P hP 1 (by simp)) (hWinP_sub P hP 2 (by simp)))
  have hle := Finset.card_le_card htot_sub
  rw [Finset.card_union_of_disjoint hEv0_disj, hEv0_card, Finset.card_biUnion hEvP_disj,
    Finset.sum_congr rfl hEvP_card] at hle
  exact hle

/-- **Block-0 Depth-2 Rescue Lower Bound for `tbSingletonFirstSet` (`P_{1,2,2,1}`):** -/
private lemma tbSingletonFirstSet_block0_rescue_count [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {v : V} (hv : v ∈ T) :
    let Sv := paletteOf D T col v
    let Out := Finset.univ \ Sv
    120 + ∑ c₀ ∈ Out,
      w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card ≤
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbSingletonFirstSet D T col π)).card := by
  intro Sv Out
  let Q0 : Finset (Fin 6) := {0}
  have hQ0_card : Q0.card = 1 := Finset.card_singleton 0
  let R (t : ℕ) : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => 2 * t - 1 ≤ i.val)
  have hR_card : ∀ t, 1 ≤ t → t ≤ 4 → (R t).card = if t = 4 then 0 else 7 - 2 * t := fun t ht1 ht4 => by
    interval_cases t <;> decide
  have hR_sub : ∀ t, 1 ≤ t → R (t + 1) ⊆ R t := fun t ht i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have hQ0_disj_R : ∀ t, 1 ≤ t → Disjoint Q0 (R t) := fun t ht =>
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have hi0 : i = 0 := Finset.mem_singleton.mp h1
      have := (Finset.mem_filter.mp h2).2; rw [hi0] at this; simp at this; omega
  let Ev0 : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter (fun π => ¬ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R 1))
  have hEv0_card : Ev0.card = 120 := by
    have h := card_perm_symm_fixed_prefix_win_r6 (P := (∅ : Finset (Fin 6))) (A := {col v}) (B := ∅)
      (Q := ∅) (R₁ := R 1) (R₂ := Finset.univ)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) (Finset.subset_univ _)
      (fun π => ¬ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R 1)) (fun _ => by simp)
    rw [Finset.card_empty, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, hR_card 1 le_rfl (by omega)] at h
    change Ev0.card = _ at h; rw [h]; decide
  have hEv0_sub : Ev0 ⊆ Finset.univ.filter (fun π => v ∈ tbSingletonFirstSet D T col π) := by
    intro π hπ
    have hnot := (Finset.mem_filter.mp hπ).2
    have h0 : (π.symm (col v)).val = 0 := by
      by_contra hne; exact hnot (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_singleton.mp ha]; omega⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tbSingletonFirstUnion_mono D T col π (by omega : 1 ≤ 4) ?_⟩
    simp only [tbSingletonFirstUnion, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]
    exact Or.inr ⟨hv, by unfold blk1221; omega⟩
  let Bal (c₀ : Fin 6) : Finset (Fin 6) :=
    ((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col
  let WinC (c₀ : Fin 6) (t : ℕ) : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter (fun π =>
      (∀ p ∈ ({c₀} : Finset (Fin 6)), π.symm p ∈ Q0) ∧ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R t) ∧
      (∀ b ∈ Bal c₀, π.symm b ∈ R t) ∧ ¬ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R (t + 1)))
  let EvC (c₀ : Fin 6) : Finset (Equiv.Perm (Fin 6)) := WinC c₀ 1 ∪ WinC c₀ 2 ∪ WinC c₀ 3
  have hWinC_blk : ∀ {c₀ t π}, 1 ≤ t → t ≤ 3 → π ∈ WinC c₀ t → blk1221 π (col v) = t := by
    intro c₀ t π ht1 ht3 hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hAt, _, hnot1⟩
    have hge : 2 * t - 1 ≤ (π.symm (col v)).val := (Finset.mem_filter.mp (hAt (col v) (Finset.mem_singleton_self _))).2
    have hlt : (π.symm (col v)).val < 2 * (t + 1) - 1 := by
      by_contra hge'; exact hnot1 (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_singleton.mp ha]; omega⟩)
    unfold blk1221; omega
  have hWinC_sub : ∀ c₀ ∈ Out, ∀ t ∈ ({1, 2, 3} : Finset ℕ),
      WinC c₀ t ⊆ Finset.univ.filter (fun π => v ∈ tbSingletonFirstSet D T col π) := by
    intro c₀ hc₀ t ht π hπ
    have ht_b : 1 ≤ t ∧ t ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega
    have hblk := hWinC_blk ht_b.1 ht_b.2 hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hQ0, _, hBt, _⟩
    have hc₀_zero : π.symm c₀ = 0 := Finset.mem_singleton.mp (hQ0 c₀ (Finset.mem_singleton_self c₀))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tbSingletonFirstUnion_mono D T col π (by omega : t + 1 ≤ 4) ?_⟩
    simp only [tbSingletonFirstUnion, Finset.mem_union, Finset.mem_filter]
    refine Or.inr ⟨⟨hv, hblk⟩, fun u huPrev huv => ?_⟩
    have huT : u ∈ T := tbSingletonFirstUnion_subset D T col π t huPrev
    have hblku : blk1221 π (col u) < t := tbSingletonFirstUnion_block_lt D T col π t huPrev
    have hc₀_not_Ou : c₀ ∉ paletteOf D T col u \ Sv := by
      intro hcOu
      have hcSu : c₀ ∈ paletteOf D T col u := (Finset.mem_sdiff.mp hcOu).1
      have hcNotSv : c₀ ∉ Sv := (Finset.mem_sdiff.mp hcOu).2
      have hcNotcu : c₀ ≠ col u := fun h => hcNotSv (h ▸ pred_col_mem_paletteOf D T col huT huv)
      have hc_im : c₀ ∈ (D.inNbrsOn T u).image col := (Finset.mem_insert.mp hcSu).resolve_left hcNotcu
      rcases Finset.mem_image.mp hc_im with ⟨w, hw, hcw⟩
      have hwT : w ∈ T := (D.mem_inNbrsOn.mp hw).1
      have hwu : D.adj w u := (D.mem_inNbrsOn.mp hw).2
      have hwK1 : w ∈ tbSingletonFirstUnion D T col π 1 := by
        simp only [tbSingletonFirstUnion, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true]
        exact Or.inr ⟨hwT, by unfold blk1221; rw [hcw, hc₀_zero]; simp⟩
      have hblku_ge1 : 1 ≤ blk1221 π (col u) := by
        have hne0 : (π.symm (col u)).val ≠ 0 := fun h =>
          hcNotcu.symm (π.symm.injective (Fin.ext h |>.trans hc₀_zero.symm))
        unfold blk1221; omega
      have huNotIn : ∀ s, u ∉ tbSingletonFirstUnion D T col π s := by
        intro s; induction s with
        | zero => exact Finset.notMem_empty _
        | succ s ih =>
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact ih h1
          · rcases Finset.mem_filter.mp h2 with ⟨h2', hno⟩
            have hbe : blk1221 π (col u) = s := (Finset.mem_filter.mp h2').2
            exact hno w (tbSingletonFirstUnion_mono D T col π (by omega : 1 ≤ s) hwK1) hwu
      exact huNotIn t huPrev
    have hcu_Bal : col u ∈ Bal c₀ := Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨D.mem_inNbrsOn.mpr ⟨huT, huv⟩, hc₀_not_Ou⟩, rfl⟩
    have hge : 2 * t - 1 ≤ (π.symm (col u)).val := (Finset.mem_filter.mp (hBt (col u) hcu_Bal)).2
    unfold blk1221 at hblku; omega
  have hEvC_card : ∀ c₀ ∈ Out, (EvC c₀).card = w1221 (Bal c₀).card := by
    intro c₀ hc₀
    have hc₀NotSv : c₀ ∉ Sv := (Finset.mem_sdiff.mp hc₀).2
    have hPA : Disjoint ({c₀} : Finset (Fin 6)) {col v} :=
      Finset.disjoint_singleton.mpr fun h => hc₀NotSv (h ▸ col_mem_paletteOf D T col v)
    have hBal_sub : Bal c₀ ⊆ Sv := fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
      have hu' := D.mem_inNbrsOn.mp (Finset.mem_filter.mp hu).1
      exact pred_col_mem_paletteOf D T col hu'.1 hu'.2
    have hPB : Disjoint ({c₀} : Finset (Fin 6)) (Bal c₀) :=
      Finset.disjoint_singleton_left.mpr fun h => hc₀NotSv (hBal_sub h)
    have hAB : Disjoint ({col v} : Finset (Fin 6)) (Bal c₀) := Finset.disjoint_singleton_left.mpr fun hcB => by
      rcases Finset.mem_image.mp hcB with ⟨u, hu, hcu⟩
      have hu' := D.mem_inNbrsOn.mp (Finset.mem_filter.mp hu).1
      exact hproper u hu'.1 v hv hu'.2 hcu
    have hWin_c : ∀ t, 1 ≤ t → t ≤ 3 →
        (WinC c₀ t).card = ((7 - 2 * t) - (if t + 1 = 4 then 0 else 7 - 2 * (t + 1))) *
          (7 - 2 * t - 1).descFactorial (Bal c₀).card * (6 - 1 - 1 - (Bal c₀).card).factorial := by
      intro t ht1 ht3
      have h := card_perm_symm_fixed_prefix_win_r6 hPA hPB hAB (hQ0_disj_R t ht1) (hR_sub t ht1)
        (fun π => (∀ p ∈ ({c₀} : Finset (Fin 6)), π.symm p ∈ Q0) ∧ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R t) ∧
          (∀ b ∈ Bal c₀, π.symm b ∈ R t) ∧ ¬ (∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R (t + 1)))
        (fun _ => Iff.rfl)
      rw [hQ0_card, Finset.card_singleton, Finset.card_singleton,
        hR_card t ht1 (by omega), hR_card (t + 1) (by omega) (by omega), Fintype.card_fin] at h
      have hnt : t ≠ 4 := by omega
      change (WinC c₀ t).card = _ at h
      rw [h]; simp only [hnt, ↓reduceIte, Nat.descFactorial_one, one_mul]
    have hd12 : Disjoint (WinC c₀ 1) (WinC c₀ 2) := Finset.disjoint_left.mpr fun π h1 h2 => by
      have := hWinC_blk (by omega) (by omega) h1; have := hWinC_blk (by omega) (by omega) h2; omega
    have hd12_3 : Disjoint (WinC c₀ 1 ∪ WinC c₀ 2) (WinC c₀ 3) := Finset.disjoint_left.mpr fun π h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1' | h1' <;>
        (have := hWinC_blk (by omega) (by omega) h1'; have := hWinC_blk (by omega) (by omega) h2; omega)
    dsimp only [EvC]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hWin_c 1 le_rfl (by omega), hWin_c 2 (by omega) (by omega), hWin_c 3 (by omega) le_rfl]
    unfold w1221; simp only [show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 4 by decide, ↓reduceIte]; ring
  have hEvC_disj : Set.PairwiseDisjoint (↑Out : Set (Fin 6)) EvC := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
    have h10 : π.symm c₁ = 0 := by
      rcases Finset.mem_union.mp h1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1' | h2'
        · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h1').2.1 c₁ (Finset.mem_singleton_self _))
        · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h2').2.1 c₁ (Finset.mem_singleton_self _))
      · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h3).2.1 c₁ (Finset.mem_singleton_self _))
    have h20 : π.symm c₂ = 0 := by
      rcases Finset.mem_union.mp h2 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1' | h2'
        · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h1').2.1 c₂ (Finset.mem_singleton_self _))
        · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h2').2.1 c₂ (Finset.mem_singleton_self _))
      · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h3).2.1 c₂ (Finset.mem_singleton_self _))
    exact π.symm.injective (h10.trans h20.symm)
  have hEv0_disj : Disjoint Ev0 (Out.biUnion EvC) := by
    refine Finset.disjoint_left.mpr fun π h0 hU => ?_
    rcases Finset.mem_biUnion.mp hU with ⟨c₀, _, hc₀⟩
    have hA1 : ∀ a ∈ ({col v} : Finset (Fin 6)), π.symm a ∈ R 1 := by
      rcases Finset.mem_union.mp hc₀ with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.2.1
        · exact fun a ha => hR_sub 1 le_rfl ((Finset.mem_filter.mp h2).2.2.1 a ha)
      · exact fun a ha => hR_sub 1 le_rfl (hR_sub 2 (by omega) ((Finset.mem_filter.mp h3).2.2.1 a ha))
    exact (Finset.mem_filter.mp h0).2 hA1
  have htot_sub : Ev0 ∪ Out.biUnion EvC ⊆
      Finset.univ.filter (fun π => v ∈ tbSingletonFirstSet D T col π) :=
    Finset.union_subset hEv0_sub (Finset.biUnion_subset.mpr fun c₀ hc₀ =>
      Finset.union_subset
        (Finset.union_subset (hWinC_sub c₀ hc₀ 1 (by simp)) (hWinC_sub c₀ hc₀ 2 (by simp)))
        (hWinC_sub c₀ hc₀ 3 (by simp)))
  have hle := Finset.card_le_card htot_sub
  rw [Finset.card_union_of_disjoint hEv0_disj, hEv0_card, Finset.card_biUnion hEvC_disj,
    Finset.sum_congr rfl hEvC_card] at hle
  exact hle

/-- Exact single-predecessor loss bound `loss6Single s h` for `paletteThresholdSet` (`Local2`). -/
private lemma paletteThreshold_exact_single_loss (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huv : D.adj u v) :
    let Sv := paletteOf D T col v
    let h := (paletteOf D T col u \ Sv).card
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
      rank6 π (col v) ≤ paletteThreshold D T col π v ∧
      rank6 π (col u) ≤ paletteThreshold D T col π u ∧
      paletteThreshold D T col π u < paletteThreshold D T col π v)).card ≤ loss6Single Sv.card h := by
  intro Sv h
  set Su := paletteOf D T col u
  set H := Su \ Sv
  set s := Sv.card
  have hcu_ne_cv : col u ≠ col v := hproper u huT v hvT huv
  have hcv_Sv : col v ∈ Sv := col_mem_paletteOf D T col v
  have hcu_Sv : col u ∈ Sv := pred_col_mem_paletteOf D T col huT huv
  have hcu_Su : col u ∈ Su := col_mem_paletteOf D T col u
  have hs2 : 2 ≤ s := (Finset.card_pair hcu_ne_cv).symm ▸ Finset.card_le_card (fun c hc => by
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact hcu_Sv
    · rw [Finset.mem_singleton.mp hc']; exact hcv_Sv)
  have hdisj : Disjoint Sv H := Finset.disjoint_sdiff
  have hU_card : (Sv ∪ H).card = s + h := Finset.card_union_of_disjoint hdisj
  have hsh_le6 : s + h ≤ 6 := hU_card ▸ (Finset.card_le_univ (Sv ∪ H)).trans (by rw [Fintype.card_fin])
  let Loss := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
    rank6 π (col v) ≤ paletteThreshold D T col π v ∧
    rank6 π (col u) ≤ paletteThreshold D T col π u ∧
    paletteThreshold D T col π u < paletteThreshold D T col π v)
  let E0 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π Sv (col u) (col v))
  let E1 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π (Sv ∪ H) (col u) (col v))
  let E2 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
    (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ IsFirstTwoIn π (Sv ∪ H) x y) ∧ IsFirstTwoIn π Sv (col u) (col v))
  have hLoss_sub : Loss ⊆ E0 \ (E1 ∪ E2) := by
    intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hcv, hcu, hlt_tu_tv⟩
    obtain ⟨htv_mem, hmv_lt, hlt_v, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
    have hSv_ne : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
      Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
    have hcu_lt_tv : rank6 π (col u) < paletteThreshold D T col π v := lt_of_le_of_lt hcu hlt_tu_tv
    have hcu_eq_m : rank6 π (col u) = (((paletteOf D T col v).image (rank6 π)).min' hSv_ne) :=
      (hlt_v _ (Finset.mem_image_of_mem _ hcu_Sv)).mp hcu_lt_tv
    have hcv_ne_m : rank6 π (col v) ≠ (((paletteOf D T col v).image (rank6 π)).min' hSv_ne) := fun heq =>
      hcu_ne_cv (rank6_inj π (hcu_eq_m.trans heq.symm))
    have hcv_eq_tv : rank6 π (col v) = paletteThreshold D T col π v :=
      le_antisymm hcv (hge_v _ (Finset.mem_image_of_mem _ hcv_Sv) hcv_ne_m)
    have hFT : IsFirstTwoIn π Sv (col u) (col v) := by
      refine ⟨hcu_Sv, hcv_Sv, hcu_ne_cv, by omega, fun x hx hxu hxv => ?_⟩
      have hx_ne_m : rank6 π x ≠ (((paletteOf D T col v).image (rank6 π)).min' hSv_ne) := fun heq =>
        hxu (rank6_inj π (heq.trans hcu_eq_m.symm))
      have hge := hge_v _ (Finset.mem_image_of_mem _ hx) hx_ne_m
      have hne : rank6 π x ≠ rank6 π (col v) := fun heq => hxv (rank6_inj π heq)
      omega
    have hSu2 : 2 ≤ (paletteOf D T col u).card := by
      by_contra hlt
      have h6 := (paletteThreshold_eq_six_iff D T col π u).mpr (by omega)
      have hle6 := paletteThreshold_le_six D T col π v; omega
    obtain ⟨htu_mem, hmu_lt, _, hge_u⟩ := paletteThreshold_spec_of_card_ge_two D T col π u hSu2
    have hSu_ne : ((paletteOf D T col u).image (rank6 π)).Nonempty :=
      Finset.Nonempty.image ⟨col u, hcu_Su⟩ _
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFT⟩, fun h12 => ?_⟩
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have hFTU := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_image.mp htu_mem with ⟨c, hcSu, hrc⟩
      have hcu_ne : c ≠ col u := fun heq => by
        subst heq
        have hle_c : rank6 π (col u) ≤ ((paletteOf D T col u).image (rank6 π)).min' hSu_ne :=
          Finset.le_min' _ hSu_ne _ fun r hr => by
            rcases Finset.mem_image.mp hr with ⟨x, hxSu, rfl⟩
            by_cases hxc : x = col u
            · rw [hxc]
            · by_cases hxv : x = col v
              · rw [hxv]; exact le_of_lt hFTU.2.2.2.1
              · exact le_of_lt (lt_trans hFTU.2.2.2.1 (hFTU.2.2.2.2 x (by
                  by_cases hxS : x ∈ Sv
                  · exact Finset.mem_union_left _ hxS
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxSu, hxS⟩)) hxc hxv))
        omega
      have hcU : c ∈ Sv ∪ H := by
        by_cases hcSv : c ∈ Sv
        · exact Finset.mem_union_left _ hcSv
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcSu, hcSv⟩)
      have hge : rank6 π (col v) ≤ rank6 π c := by
        by_cases hcv' : c = col v
        · rw [hcv']
        · exact le_of_lt (hFTU.2.2.2.2 c hcU hcu_ne hcv')
      omega
    · rcases (Finset.mem_filter.mp h2).2.1 with ⟨x, hxH, y, hyH, hxy, hFTxy⟩
      have hxu : x ≠ col u := fun heq => (Finset.mem_sdiff.mp hxH).2 (heq ▸ hcu_Sv)
      have hyu : y ≠ col u := fun heq => (Finset.mem_sdiff.mp hyH).2 (heq ▸ hcu_Sv)
      have hy_lt : rank6 π y < rank6 π (col u) :=
        hFTxy.2.2.2.2 (col u) (Finset.mem_union_left _ hcu_Sv) hxu.symm hyu.symm
      have hx_lt_y : rank6 π x < rank6 π y := hFTxy.2.2.2.1
      have hne_mu : rank6 π y ≠ ((paletteOf D T col u).image (rank6 π)).min' hSu_ne := fun heq => by
        have := Finset.min'_le ((paletteOf D T col u).image (rank6 π)) (rank6 π x)
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hxH).1)
        omega
      have htu_le : paletteThreshold D T col π u ≤ rank6 π y :=
        hge_u _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hyH).1) hne_mu
      omega
  have hE1_sub : E1 ⊆ E0 := fun π hπ => by
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, _, _, hlt, hmin⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu_Sv, hcv_Sv, hcu_ne_cv, hlt,
      fun x hx => hmin x (Finset.mem_union_left _ hx)⟩
  have hE2_sub : E2 ⊆ E0 := fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.2⟩
  have hE12_disj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun π h1 h2 => by
    rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, _, hlt1, hmin1⟩
    rcases (Finset.mem_filter.mp h2).2.1 with ⟨x, hxH, y, hyH, _, _, _, _, hlt2, hmin2⟩
    have hxu : x ≠ col u := fun heq => (Finset.mem_sdiff.mp hxH).2 (heq ▸ hcu_Sv)
    have hxv : x ≠ col v := fun heq => (Finset.mem_sdiff.mp hxH).2 (heq ▸ hcv_Sv)
    have hyu : y ≠ col u := fun heq => (Finset.mem_sdiff.mp hyH).2 (heq ▸ hcu_Sv)
    have h1' := hmin1 x (Finset.mem_union_right _ hxH) hxu hxv
    have h2' := hmin2 (col u) (Finset.mem_union_left _ hcu_Sv) hxu.symm hyu.symm
    omega
  have hle := Finset.card_le_card hLoss_sub
  rw [Finset.card_sdiff_of_subset (Finset.union_subset hE1_sub hE2_sub),
    Finset.card_union_of_disjoint hE12_disj] at hle
  have h0 : s * (s - 1) * E0.card = 720 := card_isFirstTwoIn Sv hcu_Sv hcv_Sv hcu_ne_cv
  have h1 : (s + h) * (s + h - 1) * E1.card = 720 := by
    have := card_isFirstTwoIn (Sv ∪ H) (Finset.mem_union_left _ hcu_Sv) (Finset.mem_union_left _ hcv_Sv) hcu_ne_cv
    rwa [hU_card] at this
  have h2 : (s + h) * (s + h - 1) * s * (s - 1) * E2.card = h * (h - 1) * 720 := by
    have := card_isFirstTwoIn_joint hdisj hcu_Sv hcv_Sv hcu_ne_cv
    rwa [hU_card] at this
  change Loss.card ≤ loss6Single s h
  have hle' : Loss.card ≤ E0.card - (E1.card + E2.card) := hle
  clear hLoss_sub hE1_sub hE2_sub hE12_disj hle
  have hs6 : s ≤ 6 := by omega
  have hh6 : h ≤ 6 := by omega
  interval_cases s <;> interval_cases h <;> first | omega | (dsimp only [loss6Single]; norm_num at h0 h1 h2 ⊢; omega)

/-- Exact lower bound `288` for `paletteThresholdSet` when `|S_v| = 3`:
`IsFirstIn` (`240`) plus the two `t_v = 1` events (`rank6 π c = 0 ∧ rank6 π (col v) = 1`, `24` each). -/
private lemma paletteThreshold_s3_ge_288 (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {v : V} (hvT : v ∈ T) (hs3 : (paletteOf D T col v).card = 3) :
    288 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ paletteThresholdSet D T col π)).card := by
  set Sv := paletteOf D T col v
  have hcv_Sv : col v ∈ Sv := col_mem_paletteOf D T col v
  let F1 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))
  let F01 (c : Fin 6) := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
    rank6 π c = 0 ∧ rank6 π (col v) = 1)
  let Rest := Sv.erase (col v)
  have hRest_card : Rest.card = 2 := by rw [Finset.card_erase_of_mem hcv_Sv, hs3]
  have hF1_sub : F1 ⊆ Finset.univ.filter (fun π => v ∈ paletteThresholdSet D T col π) := by
    intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hmin⟩
    obtain ⟨_, hmv_lt, _, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v (by dsimp only [Sv] at hs3; omega)
    have hne : ((paletteOf D T col v).image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
    have hm_eq : ((paletteOf D T col v).image (rank6 π)).min' hne = rank6 π (col v) := by
      apply le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv))
      rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨c, hc, hrc⟩
      by_cases hcv : c = col v
      · rw [← hrc, hcv]
      · rw [← hrc]; exact le_of_lt (hmin c hc hcv)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_paletteThresholdSet.mpr ⟨hvT, by omega, ?_⟩⟩
    intro u huT huv _ hlt
    have hcu_Sv : col u ∈ Sv := pred_col_mem_paletteOf D T col huT huv
    have hcu_ne : col u ≠ col v := hproper u huT v hvT huv
    have hlt_vu := hmin (col u) hcu_Sv hcu_ne
    have htv_le := hge_v (rank6 π (col u)) (Finset.mem_image_of_mem _ hcu_Sv) (by omega)
    omega
  have hF01_sub : ∀ c ∈ Rest, F01 c ⊆ Finset.univ.filter (fun π => v ∈ paletteThresholdSet D T col π) := by
    intro c hc π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hc0, hv1⟩
    have hcSv : c ∈ Sv := (Finset.mem_erase.mp hc).2
    have hcv_ne : c ≠ col v := (Finset.mem_erase.mp hc).1
    obtain ⟨ht_mem, hm_lt, _, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v (by dsimp only [Sv] at hs3; omega)
    have hne : ((paletteOf D T col v).image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
    have hm0 : ((paletteOf D T col v).image (rank6 π)).min' hne = 0 :=
      Nat.eq_zero_of_le_zero (hc0 ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcSv))
    have htv1 : paletteThreshold D T col π v = 1 := by
      apply le_antisymm (hv1 ▸ hge_v (rank6 π (col v)) (Finset.mem_image_of_mem _ hcv_Sv) (by omega))
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_paletteThresholdSet.mpr ⟨hvT, by omega, ?_⟩⟩
    intro u _ _ _ hlt
    -- For ANY `u`, `1 ≤ paletteThreshold D T col π u`, contradicting `hlt : t_u < 1`!
    have htu_ge1 : 1 ≤ paletteThreshold D T col π u := by
      by_cases h2 : 2 ≤ (paletteOf D T col u).card
      · obtain ⟨_, hmu_lt, _, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π u h2; omega
      · have h6 := (paletteThreshold_eq_six_iff D T col π u).mpr (by omega); omega
    omega
  have hF01_card : ∀ c ∈ Rest, (F01 c).card = 24 := by
    intro c hc
    have hne : c ≠ col v := (Finset.mem_erase.mp hc).1
    have hEq : F01 c = Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π Finset.univ c (col v)) := by
      ext π; simp only [F01, Finset.mem_filter, Finset.mem_univ, true_and, IsFirstTwoIn]
      constructor
      · rintro ⟨hc0, hv1⟩
        refine ⟨hne, by omega, fun x _ hxc hxv => ?_⟩
        have h1 : rank6 π x ≠ 0 := fun h => hxc (rank6_inj π (h.trans hc0.symm))
        have h2 : rank6 π x ≠ 1 := fun h => hxv (rank6_inj π (h.trans hv1.symm))
        omega
      · rintro ⟨_, hlt, hmin⟩
        have hge2 : ∀ x : Fin 6, x ≠ c → x ≠ col v → 2 ≤ rank6 π x := fun x h1 h2 => by
          have := hmin x trivial h1 h2; omega
        have hc0 : rank6 π c = 0 := by
          by_contra h0
          have hx := hge2 (π 0) (fun h => h0 (by unfold rank6; rw [← h, Equiv.symm_apply_apply]; rfl))
            (fun h => by have hcv0 : rank6 π (col v) = 0 := (by unfold rank6; rw [← h, Equiv.symm_apply_apply]; rfl); omega)
          have h0' : rank6 π (π 0) = 0 := by unfold rank6; simp
          omega
        have hv1 : rank6 π (col v) = 1 := by
          by_contra h1
          have hx := hge2 (π 1)
            (fun h => by have hc1 : rank6 π c = 1 := (by unfold rank6; rw [← h, Equiv.symm_apply_apply]; rfl); omega)
            (fun h => h1 (by unfold rank6; rw [← h, Equiv.symm_apply_apply]; rfl))
          have h1' : rank6 π (π 1) = 1 := by unfold rank6; simp
          omega
        exact ⟨hc0, hv1⟩
    rw [hEq]
    have h2 := card_isFirstTwoIn Finset.univ (Finset.mem_univ c) (Finset.mem_univ (col v)) hne
    rw [Finset.card_univ, Fintype.card_fin] at h2; omega
  have hF01_disj : Set.PairwiseDisjoint (↑Rest : Set (Fin 6)) F01 := fun c₁ _ c₂ _ hne =>
    Finset.disjoint_left.mpr fun π h1 h2 => hne (rank6_inj π ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
  have hF1_disj : Disjoint F1 (Rest.biUnion F01) := Finset.disjoint_left.mpr fun π h1 h2 => by
    rcases Finset.mem_biUnion.mp h2 with ⟨c, hc, hπc⟩
    have hlt := (Finset.mem_filter.mp h1).2.2 c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1
    have hc0 := (Finset.mem_filter.mp hπc).2.1; omega
  have hF1_c := card_isFirstIn Sv hcv_Sv
  rw [hs3] at hF1_c
  change 3 * F1.card = 720 at hF1_c
  have hle := Finset.card_le_card (Finset.union_subset hF1_sub (Finset.biUnion_subset.mpr hF01_sub))
  rw [Finset.card_union_of_disjoint hF1_disj, Finset.card_biUnion hF01_disj,
    Finset.sum_congr rfl hF01_card, Finset.sum_const, hRest_card, smul_eq_mul] at hle
  omega

/-- Fast `decide +kernel` certificate for `d = 1, s = 2` (`h ∈ {0..4}`) on `(P_{2,2,2}, P_{1,2,2,1}, Local2)`. -/
private def sixColorD1Cert : Bool :=
  (List.range 5).all fun h =>
    let cDisj := (4 - h) * (3 - h) / 2
    let n222 := 240 + cDisj * w222 1 + (6 - cDisj) * w222 0
    let n1221 := 120 + (4 - h) * w1221 1 + h * w1221 0
    let nLoc := 720 - loss6Single 2 h
    -- `6:1:6` target `259/390`: `6*n222 + n1221 + 6*nLoc >= 259 * 24` (`13*720 / 390 = 24`)
    (6 * n222 + n1221 + 6 * nLoc ≥ 259 * 24) &&
    -- `3:4` target `2/3`: `3*n222 + 4*nLoc >= 2 * 1680` (`7*720 / 3 = 1680`)
    (3 * n222 + 4 * nLoc ≥ 2 * 1680)

private lemma sixColorD1Cert_ok : sixColorD1Cert = true := by decide +kernel

/-- Popcount of a 3-bit mask `m < 8`. -/
private def pop3r6 (m : ℕ) : ℕ :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2)

/-- Fast `decide +kernel` certificate for `d = 2, s = 3` (`64` subset pairs `(m₀, m₁) ∈ {0..7}²`). -/
private def sixColorD2S3Cert : Bool :=
  (List.range 8).all fun m0 =>
    (List.range 8).all fun m1 =>
      let pairAl (mask : ℕ) : ℕ :=
        (if (m0 &&& mask) == 0 then 1 else 0) + (if (m1 &&& mask) == 0 then 1 else 0)
      let singAl (bit : ℕ) : ℕ :=
        (if (m0 &&& bit) == 0 then 1 else 0) + (if (m1 &&& bit) == 0 then 1 else 0)
      let n222 := 240 + w222 (pairAl 3) + w222 (pairAl 5) + w222 (pairAl 6)
      let n1221 := 120 + w1221 (singAl 1) + w1221 (singAl 2) + w1221 (singAl 4)
      let nLoc := 480 - loss6Single 3 (pop3r6 m0) - loss6Single 3 (pop3r6 m1)
      -- `6:1:6` target `287/585`: `13*720 / 585 = 16`, so `>= 287 * 16`
      (6 * n222 + n1221 + 6 * nLoc ≥ 287 * 16) &&
      -- `3:4` target `52/105`: `7*720 / 105 = 48`, so `>= 52 * 48`
      (3 * n222 + 4 * nLoc ≥ 52 * 48)

private lemma sixColorD2S3Cert_ok : sixColorD2S3Cert = true := by decide +kernel

/-- Popcount of a 2-bit mask `m < 4`. -/
private def pop2r6 (m : ℕ) : ℕ :=
  (m % 2) + ((m / 2) % 2)

/-- Fast `decide +kernel` certificate for `d = 3, s = 4` (`64` subset triples `(m₀, m₁, m₂) ∈ {0..3}³`). -/
private def sixColorD3S4Cert : Bool :=
  (List.range 4).all fun m0 =>
    (List.range 4).all fun m1 =>
      (List.range 4).all fun m2 =>
        let kPair := (if m0 == 0 then 1 else 0) + (if m1 == 0 then 1 else 0) + (if m2 == 0 then 1 else 0)
        let singAl (bit : ℕ) : ℕ :=
          (if (m0 &&& bit) == 0 then 1 else 0) + (if (m1 &&& bit) == 0 then 1 else 0) +
          (if (m2 &&& bit) == 0 then 1 else 0)
        let n222 := 240 + w222 kPair
        let n1221 := 120 + w1221 (singAl 1) + w1221 (singAl 2)
        let nLoc := 360 - loss6Single 4 (pop2r6 m0) - loss6Single 4 (pop2r6 m1) - loss6Single 4 (pop2r6 m2)
        -- `6:1:6` target `51/130`: `13*720 / 130 = 72`, so `>= 51 * 72`
        (6 * n222 + n1221 + 6 * nLoc ≥ 51 * 72) &&
        -- `3:4` target `8/21`: `7*720 / 21 = 240`, so `>= 8 * 240`
        (3 * n222 + 4 * nLoc ≥ 8 * 240)

private lemma sixColorD3S4Cert_ok : sixColorD3S4Cert = true := by decide +kernel

/-- Degree-sensitive survival floor of the `6 : 1 : 6` rescued 6-color KP saddle law:
`(1, 259/390, 287/585, 51/130)` for `d = 0, 1, 2, 3`. -/
noncomputable def kappaRescued616 : ℕ → ℝ
  | 0 => 1
  | 1 => 259 / 390
  | 2 => 287 / 585
  | _ => 51 / 130

lemma kappaRescued616_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    kappaRescued616 d₂ ≤ kappaRescued616 d₁ := by
  match d₁, d₂ with
  | 0, 0 => exact le_rfl
  | 0, 1 => unfold kappaRescued616; norm_num
  | 0, 2 => unfold kappaRescued616; norm_num
  | 0, _ + 3 => unfold kappaRescued616; norm_num
  | 1, 1 => exact le_rfl
  | 1, 2 => unfold kappaRescued616; norm_num
  | 1, _ + 3 => unfold kappaRescued616; norm_num
  | 2, 2 => exact le_rfl
  | 2, _ + 3 => unfold kappaRescued616; norm_num
  | _ + 3, _ + 3 => exact le_rfl
  | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 => omega

/-- Degree-sensitive survival floor of the `3 : 4` two-law rescued 6-color KP saddle law:
`(1, 2/3, 52/105, 8/21)` for `d = 0, 1, 2, 3`. -/
noncomputable def kappaRescued34 : ℕ → ℝ
  | 0 => 1
  | 1 => 2 / 3
  | 2 => 52 / 105
  | _ => 8 / 21

lemma kappaRescued34_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    kappaRescued34 d₂ ≤ kappaRescued34 d₁ := by
  match d₁, d₂ with
  | 0, 0 => exact le_rfl
  | 0, 1 => unfold kappaRescued34; norm_num
  | 0, 2 => unfold kappaRescued34; norm_num
  | 0, _ + 3 => unfold kappaRescued34; norm_num
  | 1, 1 => exact le_rfl
  | 1, 2 => unfold kappaRescued34; norm_num
  | 1, _ + 3 => unfold kappaRescued34; norm_num
  | 2, 2 => exact le_rfl
  | 2, _ + 3 => unfold kappaRescued34; norm_num
  | _ + 3, _ + 3 => exact le_rfl
  | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 => omega

/-- Exact candidate count `s * #{π | rank6 π (col v) ≤ t_v} = 1440` for `2 ≤ s`. -/
private lemma paletteThreshold_cand_count_r6 (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (v : V) (hs2 : 2 ≤ (paletteOf D T col v).card) :
    let Sv := paletteOf D T col v
    Sv.card * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
      rank6 π (col v) ≤ paletteThreshold D T col π v)).card = 1440 := by
  intro Sv
  have hcv_Sv : col v ∈ Sv := col_mem_paletteOf D T col v
  let Cand := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => rank6 π (col v) ≤ paletteThreshold D T col π v)
  let F1 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))
  let F2 (c : Fin 6) := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π Sv c (col v))
  have hCand_eq : Cand = F1 ∪ (Sv.erase (col v)).biUnion F2 := by
    ext π
    simp only [Cand, F1, F2, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_univ, true_and]
    obtain ⟨htv_mem, hmv_lt, hlt_iff, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
    constructor
    · intro hle
      have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
        Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
      by_cases hlt : rank6 π (col v) < paletteThreshold D T col π v
      · left
        have hm_eq := (hlt_iff _ (Finset.mem_image_of_mem _ hcv_Sv)).mp hlt
        refine ⟨hcv_Sv, fun x hx hxv => ?_⟩
        have hrx_ne : rank6 π x ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := fun h =>
          hxv (rank6_inj π (h.trans hm_eq.symm))
        have := hge_v _ (Finset.mem_image_of_mem _ hx) hrx_ne; omega
      · right
        have htv_eq : rank6 π (col v) = paletteThreshold D T col π v := by omega
        rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨c, hcSv, hcm⟩
        have hcv_ne : c ≠ col v := fun h => by rw [h] at hcm; omega
        refine ⟨c, ⟨hcv_ne, hcSv⟩, hcSv, hcv_Sv, hcv_ne, by omega, fun x hx hxc hxv => ?_⟩
        have hrx_ne : rank6 π x ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := fun h =>
          hxc (rank6_inj π (h.trans hcm.symm))
        have hge := hge_v _ (Finset.mem_image_of_mem _ hx) hrx_ne
        have hne : rank6 π x ≠ rank6 π (col v) := fun h => hxv (rank6_inj π h)
        omega
    · rintro (⟨_, hmin⟩ | ⟨c, ⟨hcv_ne, hcSv⟩, _, _, _, hlt_cv, hmin2⟩)
      · have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
        have hmin_ge : rank6 π (col v) ≤ ((paletteOf D T col v).image (rank6 π)).min' hne_v := by
          rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨c, hc, hrc⟩
          by_cases hcv : c = col v
          · rw [← hrc, hcv]
          · rw [← hrc]; exact le_of_lt (hmin c hc hcv)
        omega
      · have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
        have hcm : rank6 π c = ((paletteOf D T col v).image (rank6 π)).min' hne_v := by
          apply le_antisymm
          · rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨x, hx, hrx⟩
            by_cases hxc : x = c
            · rw [← hrx, hxc]
            · by_cases hxv : x = col v
              · rw [← hrx, hxv]; exact le_of_lt hlt_cv
              · rw [← hrx]; exact le_of_lt (lt_trans hlt_cv (hmin2 x hx hxc hxv))
          · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcSv)
        rcases Finset.mem_image.mp htv_mem with ⟨x, hxSv, hrx⟩
        have hxc : x ≠ c := fun h => by rw [h] at hrx; omega
        by_cases hxv : x = col v
        · rw [← hrx, hxv]
        · have hlt := hmin2 x hxSv hxc hxv
          have hle := hge_v _ (Finset.mem_image_of_mem _ hcv_Sv) (by omega)
          omega
  have hF1_disj : Disjoint F1 ((Sv.erase (col v)).biUnion F2) :=
    Finset.disjoint_left.mpr fun π h1 h2 => by
      rcases Finset.mem_biUnion.mp h2 with ⟨c, hc, hπc⟩
      have hlt1 := (Finset.mem_filter.mp h1).2.2 c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1
      have hlt2 := (Finset.mem_filter.mp hπc).2.2.2.2.1; omega
  have hF2_disj : Set.PairwiseDisjoint (↑(Sv.erase (col v)) : Set (Fin 6)) F2 := fun c₁ _ c₂ _ hne =>
    Finset.disjoint_left.mpr fun π h1 h2 => by
      rcases (Finset.mem_filter.mp h1).2 with ⟨hc₁, _, hne1, _, hmin1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hc₂, _, hne2, _, hmin2⟩
      have h1' := hmin1 c₂ hc₂ hne.symm hne2
      have h2' := hmin2 c₁ hc₁ hne hne1; omega
  have hsum_F2 : Sv.card * (Sv.card - 1) * ((Sv.erase (col v)).biUnion F2).card = (Sv.card - 1) * 720 := by
    rw [Finset.card_biUnion hF2_disj, Finset.mul_sum]
    have heq : ∀ c ∈ Sv.erase (col v), Sv.card * (Sv.card - 1) * (F2 c).card = 720 := fun c hc =>
      card_isFirstTwoIn Sv (Finset.mem_erase.mp hc).2 hcv_Sv (Finset.mem_erase.mp hc).1
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hcv_Sv, smul_eq_mul]
  have hF2_eq : Sv.card * ((Sv.erase (col v)).biUnion F2).card = 720 := by
    have hs1 : 0 < Sv.card - 1 := by dsimp only [Sv]; omega
    exact Nat.eq_of_mul_eq_mul_left hs1 (by linarith)
  have hF1_eq := card_isFirstIn Sv hcv_Sv
  change Sv.card * Cand.card = 1440
  rw [hCand_eq, Finset.card_union_of_disjoint hF1_disj, mul_add, hF1_eq, hF2_eq]

/-- Helper: general 3-law 6-color KP mixture (`P_{2,2,2}, P_{1,2,2,1}, Local2`) over `Equiv.Perm (Fin 6)`. -/
private lemma hasKPCoverProbFn_of_three_sixColor_laws [Fintype V]
    (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    (w2 w1 wL : ℕ) (hWpos : 0 < w2 + w1 + wL) (p : V → ℝ)
    (hbound : ∀ v ∈ T,
      p v * (((w2 + w1 + wL) * 720 : ℕ) : ℝ) ≤
        ((w2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π)).card +
          w1 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbSingletonFirstSet D T col π)).card +
          wL * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ paletteThresholdSet D T col π)).card : ℕ) : ℝ)) :
    HasKPCoverProbFn D T p := by
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let G2 (π : Equiv.Perm (Fin 6)) := tbEvenSet D T (r := 3) col π
  let G1 (π : Equiv.Perm (Fin 6)) := tbSingletonFirstSet D T col π
  let GT (π : Equiv.Perm (Fin 6)) := paletteThresholdSet D T col π
  have hG2_sub : ∀ π, G2 π ⊆ T := by
    intro π; suffices ∀ b, tbEvenUnion D T (r := 3) col π b ⊆ T from this 3
    intro b; induction b with
    | zero => exact Finset.empty_subset _
    | succ b ih => exact Finset.union_subset ih ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))
  have hG2_kp : ∀ π, D.IsKernelPerfect (G2 π) := by
    intro π
    have hcol_ind : ∀ c : Fin 6, D.IsIndep (T.filter (fun v => col v = c)) := fun c u hu v hv hadj =>
      hproper u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    have hblock_kp : ∀ b : ℕ, D.IsKernelPerfect (T.filter (fun v => (π.symm (col v)).val / 2 = b)) := by
      intro b; by_cases hb : 2 * b + 1 < 6
      · let c₁ := π ⟨2 * b, by omega⟩; let c₂ := π ⟨2 * b + 1, hb⟩
        have hsub : T.filter (fun v => (π.symm (col v)).val / 2 = b) ⊆
            T.filter (fun v => col v = c₁) ∪ T.filter (fun v => col v = c₂) := by
          intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvT, hdiv⟩
          rcases (show (π.symm (col v)).val = 2 * b ∨ (π.symm (col v)).val = 2 * b + 1 by omega) with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, by
              have : π.symm (col v) = ⟨2 * b, by omega⟩ := Fin.ext h0; dsimp only [c₁]; rw [← this, Equiv.apply_symm_apply]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, by
              have : π.symm (col v) = ⟨2 * b + 1, hb⟩ := Fin.ext h1; dsimp only [c₂]; rw [← this, Equiv.apply_symm_apply]⟩)
        exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂) U (hU.trans hsub)
      · have hemp : T.filter (fun v => (π.symm (col v)).val / 2 = b) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hdiv; have := (π.symm (col v)).isLt; omega
        rw [hemp]; intro U hU; rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    suffices ∀ b, D.IsKernelPerfect (tbEvenUnion D T (r := 3) col π b) from this 3
    intro b; induction b with
    | zero =>
      intro U hU; simp only [tbEvenUnion] at hU; rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    | succ b ih =>
      exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D ih
        (fun U hU => hblock_kp b U (hU.trans (Finset.filter_subset _ _)))
        (fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu)
  have hG2_mem : ∀ π, G2 π ∈ KP := fun π => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hG2_sub π), hG2_kp π⟩
  have hG1_mem : ∀ π, G1 π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (tbSingletonFirstUnion_subset D T col π 4),
      isKernelPerfect_tbSingletonFirstSet D T hproper π⟩
  have hGT_mem : ∀ π, GT π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (paletteThresholdSet_subset D T col π),
      isKernelPerfect_paletteThresholdSet D T hproper π⟩
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin 6))).card = 720 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  let den : ℝ := (((w2 + w1 + wL) * 720 : ℕ) : ℝ)
  have hden_pos : 0 < den := by dsimp only [den]; exact_mod_cast Nat.mul_pos hWpos (by omega)
  let μ : Finset V → ℝ := fun K =>
    ((w2 * (Finset.univ.filter (fun π => G2 π = K)).card +
      w1 * (Finset.univ.filter (fun π => G1 π = K)).card +
      wL * (Finset.univ.filter (fun π => GT π = K)).card : ℕ) : ℝ) / den
  have hsum_gen : ∀ (G : Equiv.Perm (Fin 6) → Finset V), (∀ π, G π ∈ KP) →
      ∑ K ∈ KP, (Finset.univ.filter (fun π => G π = K)).card = 720 := fun G hG => by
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
          wL * (Finset.univ.filter (fun π => GT π = K)).card) = (w2 + w1 + wL) * 720 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          hsum_gen G2 hG2_mem, hsum_gen G1 hG1_mem, hsum_gen GT hGT_mem]
        ring
      dsimp only [μ]; rw [← Finset.sum_div, ← Nat.cast_sum, hnat, div_self hden_pos.ne']
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hev_gen : ∀ (G : Equiv.Perm (Fin 6) → Finset V), (∀ π, G π ∈ KP) →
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

/-- Helper for `d = 2, s = 3` in `sixColor_rescued_vertex_counts`. -/
private lemma sixColor_rescued_d2_s3 [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {v : V} (hvT : v ∈ T) (hd2 : D.inDegOn T v = 2) (hs3 : (paletteOf D T col v).card = 3) :
    let N2 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π)).card
    let N1 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbSingletonFirstSet D T col π)).card
    let NL := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ paletteThresholdSet D T col π)).card
    287 * 16 ≤ 6 * N2 + N1 + 6 * NL ∧ 52 * 48 ≤ 3 * N2 + 4 * NL := by
  intro N2 N1 NL
  set Sv := paletteOf D T col v
  set Out := Finset.univ \ Sv
  have hOut3 : Out.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hR2 := tbEvenSet_six_block0_rescue_count D T hproper hvT
  have hR1 := tbSingletonFirstSet_block0_rescue_count D T hproper hvT
  dsimp only at hR2 hR1
  change 240 + ∑ P ∈ Out.powersetCard 2,
    w222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (paletteOf D T col u \ Sv))).image col).card ≤ N2 at hR2
  change 120 + ∑ c₀ ∈ Out,
    w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card ≤ N1 at hR1
  obtain ⟨u₀, u₁, hu01, hpair_eq⟩ := Finset.card_eq_two.mp hd2
  have hcol_ne : col u₀ ≠ col u₁ := by
    intro heq
    have hSv_eq : Sv = {col v, col u₀} := by
      dsimp only [Sv, paletteOf]; rw [hpair_eq, Finset.image_insert, Finset.image_singleton, heq, Finset.pair_eq_singleton]
    have hle2 := hSv_eq ▸ Finset.card_insert_le (col v) {col u₀}
    rw [Finset.card_singleton] at hle2; omega
  obtain ⟨c0, c1, c2, hc01, hc02, hc12, hOut_eq⟩ := Finset.card_eq_three.mp hOut3
  set O0 := paletteOf D T col u₀ \ Sv; set O1 := paletteOf D T col u₁ \ Sv
  have hO0_sub : O0 ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  have hO1_sub : O1 ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  let bit (O : Finset (Fin 6)) (c : Fin 6) (w : ℕ) : ℕ := if c ∈ O then w else 0
  let m0 : ℕ := bit O0 c0 1 + bit O0 c1 2 + bit O0 c2 4
  let m1 : ℕ := bit O1 c0 1 + bit O1 c1 2 + bit O1 c2 4
  have hm0_lt : m0 < 8 := by dsimp only [m0, bit]; split_ifs <;> omega
  have hm1_lt : m1 < 8 := by dsimp only [m1, bit]; split_ifs <;> omega
  have hpop : ∀ (O : Finset (Fin 6)), O ⊆ Out →
      pop3r6 (bit O c0 1 + bit O c1 2 + bit O c2 4) = O.card := fun O hO => by
    have hO_eq : O = (if c0 ∈ O then {c0} else ∅) ∪ (if c1 ∈ O then {c1} else ∅) ∪ (if c2 ∈ O then {c2} else ∅) := by
      ext x; constructor
      · intro hx
        have hxOut : x ∈ ({c0, c1, c2} : Finset (Fin 6)) := hOut_eq ▸ hO hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxOut
        rcases hxOut with rfl | rfl | rfl <;> simp [hx]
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
      have hd1 : Disjoint (if c0 ∈ O then ({c0} : Finset (Fin 6)) else ∅) (if c1 ∈ O then {c1} else ∅) := by split_ifs <;> simp [hc01]
      have hd2 : Disjoint ((if c0 ∈ O then ({c0} : Finset (Fin 6)) else ∅) ∪ (if c1 ∈ O then {c1} else ∅))
          (if c2 ∈ O then {c2} else ∅) := by split_ifs <;> simp [hc02, hc12, hc02.symm, hc12.symm]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]; split_ifs <;> simp
    rw [hcard_O]; unfold pop3r6; dsimp only [bit]; split_ifs <;> decide
  have hbit_sing : ∀ (O : Finset (Fin 6)),
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 1 == 0) = decide (c0 ∉ O) ∧
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 2 == 0) = decide (c1 ∉ O) ∧
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 4 == 0) = decide (c2 ∉ O) := fun O => by
    by_cases h0 : c0 ∈ O <;> by_cases h1 : c1 ∈ O <;> by_cases h2 : c2 ∈ O <;> simp [bit, h0, h1, h2]
  have hbit_pair : ∀ (O : Finset (Fin 6)),
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 3 == 0) = decide (Disjoint ({c0, c1} : Finset (Fin 6)) O) ∧
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 5 == 0) = decide (Disjoint ({c0, c2} : Finset (Fin 6)) O) ∧
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 6 == 0) = decide (Disjoint ({c1, c2} : Finset (Fin 6)) O) := fun O => by
    by_cases h0 : c0 ∈ O <;> by_cases h1 : c1 ∈ O <;> by_cases h2 : c2 ∈ O <;>
      simp [bit, h0, h1, h2, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
  have hbal2 : ∀ (p0 p1 : Prop) [Decidable p0] [Decidable p1],
      (((D.inNbrsOn T v).filter (fun u => if u = u₀ then p0 else p1)).image col).card =
      (if p0 then 1 else 0) + (if p1 then 1 else 0) := by
    intro p0 p1 _ _
    have hcol_inj2 : Set.InjOn col ↑(D.inNbrsOn T v) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact False.elim (hcol_ne hxy)
      · exact False.elim (hcol_ne hxy.symm)
      · rfl
    rw [Finset.card_image_of_injOn (hcol_inj2.mono (Finset.filter_subset _ _)), hpair_eq,
      Finset.filter_insert, Finset.filter_singleton]
    simp only [↓reduceIte, hu01.symm]
    split_ifs <;> simp [hu01]
  have hpow2 : Out.powersetCard 2 = {{c0, c1}, {c0, c2}, {c1, c2}} := by
    ext P; simp only [Finset.mem_powersetCard, hOut_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hPsub, hP2⟩; obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
      have hx : x ∈ ({c0, c1, c2} : Finset (Fin 6)) := hPsub (Finset.mem_insert_self x {y})
      have hy : y ∈ ({c0, c1, c2} : Finset (Fin 6)) := hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact absurd rfl hxy
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp, Finset.card_pair hc01⟩
      · exact ⟨fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp, Finset.card_pair hc02⟩
      · exact ⟨fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp, Finset.card_pair hc12⟩
  have hp01_02 : ({c0, c1} : Finset (Fin 6)) ≠ {c0, c2} := fun h => by
    have hm : c1 ∈ ({c0, c2} : Finset (Fin 6)) := h ▸ (by simp)
    simp [hc01.symm, hc12] at hm
  have hp01_12 : ({c0, c1} : Finset (Fin 6)) ≠ {c1, c2} := fun h => by
    have hm : c0 ∈ ({c1, c2} : Finset (Fin 6)) := h ▸ (by simp)
    simp [hc01, hc02] at hm
  have hp02_12 : ({c0, c2} : Finset (Fin 6)) ≠ {c1, c2} := fun h => by
    have hm : c0 ∈ ({c1, c2} : Finset (Fin 6)) := h ▸ (by simp)
    simp [hc01, hc02] at hm
  have hfilt_p : ∀ P : Finset (Fin 6),
      ((D.inNbrsOn T v).filter (fun u => Disjoint P (paletteOf D T col u \ Sv))).image col =
      ((D.inNbrsOn T v).filter (fun u => if u = u₀ then Disjoint P O0 else Disjoint P O1)).image col := fun P => by
    apply congrArg (Finset.image col); ext u
    simp only [Finset.mem_filter, hpair_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2, hp⟩
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, ↓reduceIte]; rwa [h1] at hp
      · refine ⟨Or.inr h2, ?_⟩; simp only [show u ≠ u₀ from h2 ▸ hu01.symm, ↓reduceIte]; rwa [h2] at hp
    · rintro ⟨h1 | h2, hp⟩
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, ↓reduceIte] at hp; rwa [h1]
      · refine ⟨Or.inr h2, ?_⟩; simp only [show u ≠ u₀ from h2 ▸ hu01.symm, ↓reduceIte] at hp; rwa [h2]
  have hfilt_c : ∀ c : Fin 6,
      ((D.inNbrsOn T v).filter (fun u => c ∉ paletteOf D T col u \ Sv)).image col =
      ((D.inNbrsOn T v).filter (fun u => if u = u₀ then c ∉ O0 else c ∉ O1)).image col := fun c => by
    apply congrArg (Finset.image col); ext u
    simp only [Finset.mem_filter, hpair_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2, hp⟩
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, ↓reduceIte]; rwa [h1] at hp
      · refine ⟨Or.inr h2, ?_⟩; simp only [show u ≠ u₀ from h2 ▸ hu01.symm, ↓reduceIte]; rwa [h2] at hp
    · rintro ⟨h1 | h2, hp⟩
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, ↓reduceIte] at hp; rwa [h1]
      · refine ⟨Or.inr h2, ?_⟩; simp only [show u ≠ u₀ from h2 ▸ hu01.symm, ↓reduceIte] at hp; rwa [h2]
  rw [hpow2, Finset.sum_insert (by simp [hp01_02, hp01_12]), Finset.sum_insert (by simp [hp02_12]),
    Finset.sum_singleton, hfilt_p {c0, c1}, hfilt_p {c0, c2}, hfilt_p {c1, c2},
    hbal2 (Disjoint {c0, c1} O0) (Disjoint {c0, c1} O1),
    hbal2 (Disjoint {c0, c2} O0) (Disjoint {c0, c2} O1),
    hbal2 (Disjoint {c1, c2} O0) (Disjoint {c1, c2} O1)] at hR2
  rw [hOut_eq, Finset.sum_insert (by simp [hc01, hc02]), Finset.sum_insert (by simp [hc12]),
    Finset.sum_singleton, hfilt_c c0, hfilt_c c1, hfilt_c c2,
    hbal2 (c0 ∉ O0) (c0 ∉ O1), hbal2 (c1 ∉ O0) (c1 ∉ O1), hbal2 (c2 ∉ O0) (c2 ∉ O1)] at hR1
  have hCand := paletteThreshold_cand_count_r6 D T col v (by change 2 ≤ Sv.card; omega)
  dsimp only at hCand; change Sv.card * _ = 1440 at hCand; rw [hs3] at hCand
  have hNL_b : (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => rank6 π (col v) ≤ paletteThreshold D T col π v)).card ≤
      NL + ∑ u ∈ D.inNbrsOn T v, loss6Single Sv.card (paletteOf D T col u \ Sv).card := by
    let Cand := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => rank6 π (col v) ≤ paletteThreshold D T col π v)
    have hsub : Cand ⊆ Finset.univ.filter (fun π => v ∈ paletteThresholdSet D T col π) ∪
        (D.inNbrsOn T v).biUnion (fun u => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)) := by
      intro π hπ; have hcv := (Finset.mem_filter.mp hπ).2
      by_cases hwin : ∀ u ∈ T, D.adj u v → rank6 π (col u) ≤ paletteThreshold D T col π u →
          ¬ paletteThreshold D T col π u < paletteThreshold D T col π v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_paletteThresholdSet.mpr ⟨hvT, hcv, hwin⟩⟩)
      · push Not at hwin; rcases hwin with ⟨u, huT, huv, hcu, hlt⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, D.mem_inNbrsOn.mpr ⟨huT, huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv, hcu, hlt⟩⟩)
    calc Cand.card
        ≤ NL + ∑ u ∈ D.inNbrsOn T v, (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
            rank6 π (col v) ≤ paletteThreshold D T col π v ∧
            rank6 π (col u) ≤ paletteThreshold D T col π u ∧
            paletteThreshold D T col π u < paletteThreshold D T col π v)).card :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      _ ≤ NL + ∑ u ∈ D.inNbrsOn T v, loss6Single Sv.card (paletteOf D T col u \ Sv).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u hu =>
            paletteThreshold_exact_single_loss D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2) _
  rw [hpair_eq, Finset.sum_insert (by simp [hu01]), Finset.sum_singleton, hs3] at hNL_b
  change _ ≤ NL + (loss6Single 3 O0.card + loss6Single 3 O1.card) at hNL_b
  rw [← hpop O0 hO0_sub, ← hpop O1 hO1_sub] at hNL_b
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp sixColorD2S3Cert_ok m0 (List.mem_range.mpr hm0_lt))
    m1 (List.mem_range.mpr hm1_lt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hp0 := hbit_pair O0; have hp1 := hbit_pair O1
  have hs0 := hbit_sing O0; have hs1' := hbit_sing O1
  dsimp only [m0, m1] at hcert hNL_b
  rw [hp0.1, hp1.1, hp0.2.1, hp1.2.1, hp0.2.2, hp1.2.2,
    hs0.1, hs1'.1, hs0.2.1, hs1'.2.1, hs0.2.2, hs1'.2.2] at hcert
  simp only [decide_eq_true_eq] at hcert
  exact ⟨by omega, by omega⟩

/-- Helper for `d = 3, s = 4` in `sixColor_rescued_vertex_counts`. -/
private lemma sixColor_rescued_d3_s4 [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {v : V} (hvT : v ∈ T) (hd3' : D.inDegOn T v = 3) (hs4 : (paletteOf D T col v).card = 4) :
    let N2 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π)).card
    let N1 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbSingletonFirstSet D T col π)).card
    let NL := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ paletteThresholdSet D T col π)).card
    51 * 72 ≤ 6 * N2 + N1 + 6 * NL ∧ 8 * 240 ≤ 3 * N2 + 4 * NL := by
  intro N2 N1 NL
  set Sv := paletteOf D T col v
  set Out := Finset.univ \ Sv
  have hOut2 : Out.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hR2 := tbEvenSet_six_block0_rescue_count D T hproper hvT
  have hR1 := tbSingletonFirstSet_block0_rescue_count D T hproper hvT
  dsimp only at hR2 hR1
  change 240 + ∑ P ∈ Out.powersetCard 2,
    w222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (paletteOf D T col u \ Sv))).image col).card ≤ N2 at hR2
  change 120 + ∑ c₀ ∈ Out,
    w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card ≤ N1 at hR1
  obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, htri_eq⟩ := Finset.card_eq_three.mp hd3'
  have hcol_inj : Set.InjOn col ↑(D.inNbrsOn T v) := by
    apply Finset.injOn_of_card_image_eq
    have hcv_not : col v ∉ (D.inNbrsOn T v).image col := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
      exact hproper u (D.mem_inNbrsOn.mp hu).1 v hvT (D.mem_inNbrsOn.mp hu).2 heq
    have hSv_c : Sv.card = ((D.inNbrsOn T v).image col).card + 1 := by
      dsimp only [Sv, paletteOf]; rw [Finset.card_insert_of_notMem hcv_not]
    change ((D.inNbrsOn T v).image col).card = D.inDegOn T v; omega
  obtain ⟨c0, c1, hc01, hOut_eq⟩ := Finset.card_eq_two.mp hOut2
  set O0 := paletteOf D T col u₀ \ Sv
  set O1 := paletteOf D T col u₁ \ Sv
  set O2 := paletteOf D T col u₂ \ Sv
  have hO0_sub : O0 ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  have hO1_sub : O1 ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  have hO2_sub : O2 ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  let bit (O : Finset (Fin 6)) (c : Fin 6) (w : ℕ) : ℕ := if c ∈ O then w else 0
  let m0 : ℕ := bit O0 c0 1 + bit O0 c1 2
  let m1 : ℕ := bit O1 c0 1 + bit O1 c1 2
  let m2 : ℕ := bit O2 c0 1 + bit O2 c1 2
  have hm0_lt : m0 < 4 := by dsimp only [m0, bit]; split_ifs <;> omega
  have hm1_lt : m1 < 4 := by dsimp only [m1, bit]; split_ifs <;> omega
  have hm2_lt : m2 < 4 := by dsimp only [m2, bit]; split_ifs <;> omega
  have hpop : ∀ (O : Finset (Fin 6)), O ⊆ Out →
      pop2r6 (bit O c0 1 + bit O c1 2) = O.card := fun O hO => by
    have hO_eq : O = (if c0 ∈ O then {c0} else ∅) ∪ (if c1 ∈ O then {c1} else ∅) := by
      ext x; constructor
      · intro hx
        have hxOut : x ∈ ({c0, c1} : Finset (Fin 6)) := hOut_eq ▸ hO hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxOut
        rcases hxOut with rfl | rfl <;> simp [hx]
      · intro hx; simp only [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · split_ifs at h1 with h; · rw [Finset.mem_singleton.mp h1]; exact h
          · exact False.elim (Finset.notMem_empty _ h1)
        · split_ifs at h2 with h; · rw [Finset.mem_singleton.mp h2]; exact h
          · exact False.elim (Finset.notMem_empty _ h2)
    have hcard_O : O.card = (if c0 ∈ O then 1 else 0) + (if c1 ∈ O then 1 else 0) := by
      conv_lhs => rw [hO_eq]
      have hd1 : Disjoint (if c0 ∈ O then ({c0} : Finset (Fin 6)) else ∅) (if c1 ∈ O then {c1} else ∅) := by split_ifs <;> simp [hc01]
      rw [Finset.card_union_of_disjoint hd1]; split_ifs <;> simp
    rw [hcard_O]; unfold pop2r6; dsimp only [bit]; split_ifs <;> decide
  have hbit_eq0 : ∀ (O : Finset (Fin 6)),
      ((bit O c0 1 + bit O c1 2) == 0) = decide (Disjoint ({c0, c1} : Finset (Fin 6)) O) ∧
      ((bit O c0 1 + bit O c1 2) &&& 1 == 0) = decide (c0 ∉ O) ∧
      ((bit O c0 1 + bit O c1 2) &&& 2 == 0) = decide (c1 ∉ O) := fun O => by
    by_cases h0 : c0 ∈ O <;> by_cases h1 : c1 ∈ O <;>
      simp [bit, h0, h1, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
  have hbal3 : ∀ (p0 p1 p2 : Prop) [Decidable p0] [Decidable p1] [Decidable p2],
      (((D.inNbrsOn T v).filter (fun u => if u = u₀ then p0 else if u = u₁ then p1 else p2)).image col).card =
      (if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0) := by
    intro p0 p1 p2 _ _ _
    rw [Finset.card_image_of_injOn (hcol_inj.mono (Finset.filter_subset _ _)), htri_eq]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp only [↓reduceIte, hu01.symm, hu02.symm, hu12.symm]
    split_ifs <;> simp [hu01, hu02, hu12]
  have hpow2 : Out.powersetCard 2 = {{c0, c1}} := by
    rw [← hOut2, Finset.powersetCard_self, hOut_eq]
  have hfilt_p : ((D.inNbrsOn T v).filter (fun u => Disjoint ({c0, c1} : Finset (Fin 6)) (paletteOf D T col u \ Sv))).image col =
      ((D.inNbrsOn T v).filter (fun u => if u = u₀ then Disjoint {c0, c1} O0 else if u = u₁ then Disjoint {c0, c1} O1 else Disjoint {c0, c1} O2)).image col := by
    apply congrArg (Finset.image col); ext u
    simp only [Finset.mem_filter, htri_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2 | h3, hp⟩
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, ↓reduceIte]; rwa [h1] at hp
      · refine ⟨Or.inr (Or.inl h2), ?_⟩; simp only [h2, hu01.symm, ↓reduceIte]; rwa [h2] at hp
      · refine ⟨Or.inr (Or.inr h3), ?_⟩; simp only [h3, hu02.symm, hu12.symm, ↓reduceIte]; rwa [h3] at hp
    · rintro ⟨h1 | h2 | h3, hp⟩
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, ↓reduceIte] at hp; rwa [h1]
      · refine ⟨Or.inr (Or.inl h2), ?_⟩; simp only [h2, hu01.symm, ↓reduceIte] at hp; rwa [h2]
      · refine ⟨Or.inr (Or.inr h3), ?_⟩; simp only [h3, hu02.symm, hu12.symm, ↓reduceIte] at hp; rwa [h3]
  have hfilt_c : ∀ c : Fin 6,
      ((D.inNbrsOn T v).filter (fun u => c ∉ paletteOf D T col u \ Sv)).image col =
      ((D.inNbrsOn T v).filter (fun u => if u = u₀ then c ∉ O0 else if u = u₁ then c ∉ O1 else c ∉ O2)).image col := fun c => by
    apply congrArg (Finset.image col); ext u
    simp only [Finset.mem_filter, htri_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2 | h3, hp⟩
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, ↓reduceIte]; rwa [h1] at hp
      · refine ⟨Or.inr (Or.inl h2), ?_⟩; simp only [h2, hu01.symm, ↓reduceIte]; rwa [h2] at hp
      · refine ⟨Or.inr (Or.inr h3), ?_⟩; simp only [h3, hu02.symm, hu12.symm, ↓reduceIte]; rwa [h3] at hp
    · rintro ⟨h1 | h2 | h3, hp⟩
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, ↓reduceIte] at hp; rwa [h1]
      · refine ⟨Or.inr (Or.inl h2), ?_⟩; simp only [h2, hu01.symm, ↓reduceIte] at hp; rwa [h2]
      · refine ⟨Or.inr (Or.inr h3), ?_⟩; simp only [h3, hu02.symm, hu12.symm, ↓reduceIte] at hp; rwa [h3]
  rw [hpow2, Finset.sum_singleton, hfilt_p,
    hbal3 (Disjoint {c0, c1} O0) (Disjoint {c0, c1} O1) (Disjoint {c0, c1} O2)] at hR2
  rw [hOut_eq, Finset.sum_insert (by simp [hc01]), Finset.sum_singleton,
    hfilt_c c0, hfilt_c c1,
    hbal3 (c0 ∉ O0) (c0 ∉ O1) (c0 ∉ O2), hbal3 (c1 ∉ O0) (c1 ∉ O1) (c1 ∉ O2)] at hR1
  have hCand := paletteThreshold_cand_count_r6 D T col v (by change 2 ≤ Sv.card; omega)
  dsimp only at hCand; change Sv.card * _ = 1440 at hCand; rw [hs4] at hCand
  have hNL_b : (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => rank6 π (col v) ≤ paletteThreshold D T col π v)).card ≤
      NL + ∑ u ∈ D.inNbrsOn T v, loss6Single Sv.card (paletteOf D T col u \ Sv).card := by
    let Cand := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => rank6 π (col v) ≤ paletteThreshold D T col π v)
    have hsub : Cand ⊆ Finset.univ.filter (fun π => v ∈ paletteThresholdSet D T col π) ∪
        (D.inNbrsOn T v).biUnion (fun u => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)) := by
      intro π hπ; have hcv := (Finset.mem_filter.mp hπ).2
      by_cases hwin : ∀ u ∈ T, D.adj u v → rank6 π (col u) ≤ paletteThreshold D T col π u →
          ¬ paletteThreshold D T col π u < paletteThreshold D T col π v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_paletteThresholdSet.mpr ⟨hvT, hcv, hwin⟩⟩)
      · push Not at hwin; rcases hwin with ⟨u, huT, huv, hcu, hlt⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, D.mem_inNbrsOn.mpr ⟨huT, huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv, hcu, hlt⟩⟩)
    calc Cand.card
        ≤ NL + ∑ u ∈ D.inNbrsOn T v, (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
            rank6 π (col v) ≤ paletteThreshold D T col π v ∧
            rank6 π (col u) ≤ paletteThreshold D T col π u ∧
            paletteThreshold D T col π u < paletteThreshold D T col π v)).card :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      _ ≤ NL + ∑ u ∈ D.inNbrsOn T v, loss6Single Sv.card (paletteOf D T col u \ Sv).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u hu =>
            paletteThreshold_exact_single_loss D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2) _
  rw [htri_eq, Finset.sum_insert (by simp [hu01, hu02]), Finset.sum_insert (by simp [hu12]),
    Finset.sum_singleton, hs4] at hNL_b
  change _ ≤ NL + (loss6Single 4 O0.card + (loss6Single 4 O1.card + loss6Single 4 O2.card)) at hNL_b
  rw [← hpop O0 hO0_sub, ← hpop O1 hO1_sub, ← hpop O2 hO2_sub] at hNL_b
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp sixColorD3S4Cert_ok m0 (List.mem_range.mpr hm0_lt))
    m1 (List.mem_range.mpr hm1_lt)) m2 (List.mem_range.mpr hm2_lt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hb0 := hbit_eq0 O0; have hb1 := hbit_eq0 O1; have hb2 := hbit_eq0 O2
  dsimp only [m0, m1, m2] at hcert hNL_b
  rw [hb0.1, hb1.1, hb2.1, hb0.2.1, hb1.2.1, hb2.2.1, hb0.2.2, hb1.2.2, hb2.2.2] at hcert
  simp only [decide_eq_true_eq] at hcert
  exact ⟨by omega, by omega⟩

/-- Core per-vertex integer bounds for BOTH the `6:1:6` and `3:4` rescued 6-color laws at `d ≤ 3`. -/
private lemma sixColor_rescued_vertex_counts [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {v : V} (hvT : v ∈ T) (hd3 : D.inDegOn T v ≤ 3) :
    let N2 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π)).card
    let N1 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbSingletonFirstSet D T col π)).card
    let NL := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ paletteThresholdSet D T col π)).card
    (D.inDegOn T v = 0 → 9360 ≤ 6 * N2 + N1 + 6 * NL ∧ 5040 ≤ 3 * N2 + 4 * NL) ∧
    (D.inDegOn T v = 1 → 259 * 24 ≤ 6 * N2 + N1 + 6 * NL ∧ 2 * 1680 ≤ 3 * N2 + 4 * NL) ∧
    (D.inDegOn T v = 2 → 287 * 16 ≤ 6 * N2 + N1 + 6 * NL ∧ 52 * 48 ≤ 3 * N2 + 4 * NL) ∧
    (D.inDegOn T v = 3 → 51 * 72 ≤ 6 * N2 + N1 + 6 * NL ∧ 8 * 240 ≤ 3 * N2 + 4 * NL) := by
  intro N2 N1 NL
  set Sv := paletteOf D T col v
  set Out := Finset.univ \ Sv
  have hcv_Sv : col v ∈ Sv := col_mem_paletteOf D T col v
  have hOut_card : Out.card = 6 - Sv.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hR2 := tbEvenSet_six_block0_rescue_count D T hproper hvT
  have hR1 := tbSingletonFirstSet_block0_rescue_count D T hproper hvT
  dsimp only at hR2 hR1
  change 240 + ∑ P ∈ Out.powersetCard 2,
    w222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (paletteOf D T col u \ Sv))).image col).card ≤ N2 at hR2
  change 120 + ∑ c₀ ∈ Out,
    w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card ≤ N1 at hR1
  have hSv_le : Sv.card ≤ D.inDegOn T v + 1 := paletteOf_card_le D T col v
  have hSv_ge1 : 1 ≤ Sv.card := Finset.card_pos.mpr ⟨col v, hcv_Sv⟩
  have hSv_ge2 : 1 ≤ D.inDegOn T v → 2 ≤ Sv.card := fun hpos => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have huT := (D.mem_inNbrsOn.mp hu).1; have huv := (D.mem_inNbrsOn.mp hu).2
    exact (Finset.card_pair (hproper u huT v hvT huv)).symm ▸ Finset.card_le_card (fun c hc => by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact pred_col_mem_paletteOf D T col huT huv
      · rw [Finset.mem_singleton.mp hc']; exact hcv_Sv)
  have hFirst_le_NL : (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))).card ≤ NL := by
    apply Finset.card_le_card; intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hmin⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_paletteThresholdSet.mpr ⟨hvT, ?_, ?_⟩⟩
    · by_cases hs2 : 2 ≤ (paletteOf D T col v).card
      · obtain ⟨_, hmv_lt, _, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
        have hne : ((paletteOf D T col v).image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
        have hm_eq : ((paletteOf D T col v).image (rank6 π)).min' hne = rank6 π (col v) := by
          apply le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv))
          rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨c, hc, hrc⟩
          by_cases hcv : c = col v
          · rw [← hrc, hcv]
          · rw [← hrc]; exact le_of_lt (hmin c hc hcv)
        omega
      · rw [(paletteThreshold_eq_six_iff D T col π v).mpr (by omega)]; exact le_of_lt (rank6_lt_six π (col v))
    · intro u huT huv _ hlt
      have hcu_Sv := pred_col_mem_paletteOf D T col huT huv
      have hcu_ne := hproper u huT v hvT huv
      have hs2 : 2 ≤ (paletteOf D T col v).card := (Finset.card_pair hcu_ne).symm ▸ Finset.card_le_card (fun c hc => by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact hcu_Sv
        · rw [Finset.mem_singleton.mp hc']; exact hcv_Sv)
      obtain ⟨_, _, _, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
      have hne : ((paletteOf D T col v).image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
      have hm_le : ((paletteOf D T col v).image (rank6 π)).min' hne ≤ rank6 π (col v) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv)
      have hlt_vu := hmin (col u) hcu_Sv hcu_ne
      have htv_le := hge_v _ (Finset.mem_image_of_mem _ hcu_Sv) (by omega)
      omega
  have hNL_union : ∀ (hs2 : 2 ≤ Sv.card),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => rank6 π (col v) ≤ paletteThreshold D T col π v)).card ≤
      NL + ∑ u ∈ D.inNbrsOn T v, loss6Single Sv.card (paletteOf D T col u \ Sv).card := fun _ => by
    let Cand := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => rank6 π (col v) ≤ paletteThreshold D T col π v)
    have hsub : Cand ⊆ Finset.univ.filter (fun π => v ∈ paletteThresholdSet D T col π) ∪
        (D.inNbrsOn T v).biUnion (fun u => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)) := by
      intro π hπ
      have hcv := (Finset.mem_filter.mp hπ).2
      by_cases hwin : ∀ u ∈ T, D.adj u v → rank6 π (col u) ≤ paletteThreshold D T col π u →
          ¬ paletteThreshold D T col π u < paletteThreshold D T col π v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_paletteThresholdSet.mpr ⟨hvT, hcv, hwin⟩⟩)
      · push Not at hwin; rcases hwin with ⟨u, huT, huv, hcu, hlt⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, D.mem_inNbrsOn.mpr ⟨huT, huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv, hcu, hlt⟩⟩)
    calc Cand.card
        ≤ NL + ∑ u ∈ D.inNbrsOn T v, (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
            rank6 π (col v) ≤ paletteThreshold D T col π v ∧
            rank6 π (col u) ≤ paletteThreshold D T col π u ∧
            paletteThreshold D T col π u < paletteThreshold D T col π v)).card :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      _ ≤ NL + ∑ u ∈ D.inNbrsOn T v, loss6Single Sv.card (paletteOf D T col u \ Sv).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u hu =>
            paletteThreshold_exact_single_loss D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2) _
  -- Helper: unrescued lower bounds for `N1` by palette size `s = 1, 2, 3`.
  have hBal_le : ∀ (S : Finset V), S ⊆ D.inNbrsOn T v → (S.image col).card ≤ Sv.card - 1 := fun S hS => by
    have hsub : S.image col ⊆ Sv.erase (col v) := fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
      have hu' := D.mem_inNbrsOn.mp (hS hu)
      exact Finset.mem_erase.mpr ⟨hproper u hu'.1 v hvT hu'.2, pred_col_mem_paletteOf D T col hu'.1 hu'.2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hcv_Sv])
  have hw1_anti : ∀ a b, a ≤ b → b ≤ 3 → w1221 b ≤ w1221 a := by
    intro a b hab hb3; have ha3 : a ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> first | omega | decide
  have hN1_s1 : Sv.card = 1 → 720 ≤ N1 := fun hs1 => by
    have hO5 : Out.card = 5 := by omega
    have hsum : 5 * w1221 0 ≤ ∑ c₀ ∈ Out, w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card := by
      calc 5 * w1221 0 = ∑ _c ∈ Out, w1221 0 := by rw [Finset.sum_const, hO5, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun c _ => by
          have hb := hBal_le ((D.inNbrsOn T v).filter (fun u => c ∉ paletteOf D T col u \ Sv)) (Finset.filter_subset _ _)
          have h0 : (((D.inNbrsOn T v).filter (fun u => c ∉ paletteOf D T col u \ Sv)).image col).card = 0 := by omega
          rw [h0]
    have hv : w1221 0 = 120 := by decide
    omega
  have hN1_s2 : Sv.card = 2 → 408 ≤ N1 := fun hs2 => by
    have hO4 : Out.card = 4 := by omega
    have hsum : 4 * w1221 1 ≤ ∑ c₀ ∈ Out, w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card := by
      calc 4 * w1221 1 = ∑ _c ∈ Out, w1221 1 := by rw [Finset.sum_const, hO4, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun c _ => hw1_anti _ 1
            (by have hb := hBal_le ((D.inNbrsOn T v).filter (fun u => c ∉ paletteOf D T col u \ Sv)) (Finset.filter_subset _ _); omega) (by omega)
    have hv : w1221 1 = 72 := by decide
    omega
  have hN1_s3 : Sv.card = 3 → 288 ≤ N1 := fun hs3 => by
    have hO3 : Out.card = 3 := by omega
    have hsum : 3 * w1221 2 ≤ ∑ c₀ ∈ Out, w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card := by
      calc 3 * w1221 2 = ∑ _c ∈ Out, w1221 2 := by rw [Finset.sum_const, hO3, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun c _ => hw1_anti _ 2
            (by have hb := hBal_le ((D.inNbrsOn T v).filter (fun u => c ∉ paletteOf D T col u \ Sv)) (Finset.filter_subset _ _); omega) (by omega)
    have hv : w1221 2 = 56 := by decide
    omega
  obtain ⟨hNp1, hNp2, hNp3, _⟩ := tbEvenSet_six_count_with_rescue D T hproper hvT
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `d = 0`:
    intro hd0
    have hs1 : Sv.card = 1 := by omega
    have h2 : 720 ≤ N2 := hNp1 hs1
    have h1 : 720 ≤ N1 := hN1_s1 hs1
    have hF := card_isFirstIn Sv hcv_Sv; rw [hs1] at hF
    omega
  · -- `d = 1`, `s = 2`:
    intro hd1
    have hs2 : Sv.card = 2 := by have := hSv_ge2 (by omega); omega
    obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hd1
    have hu₀_mem : u₀ ∈ D.inNbrsOn T v := hu₀_eq ▸ Finset.mem_singleton_self u₀
    have hu₀T := (D.mem_inNbrsOn.mp hu₀_mem).1; have hu₀v := (D.mem_inNbrsOn.mp hu₀_mem).2
    set O0 := paletteOf D T col u₀ \ Sv
    have hO0_sub : O0 ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    have hOut4 : Out.card = 4 := by omega
    set h := O0.card
    have hh4 : h ≤ 4 := (Finset.card_le_card hO0_sub).trans_eq hOut4
    -- `N2`:
    have hpow6 : (Out.powersetCard 2).card = 6 := by rw [Finset.card_powersetCard, hOut4]; decide
    let DisjP := (Out \ O0).powersetCard 2
    have hDisjP_sub : DisjP ⊆ Out.powersetCard 2 := Finset.powersetCard_mono Finset.sdiff_subset
    have hDisjP_card : DisjP.card = (4 - h) * (3 - h) / 2 := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hO0_sub, hOut4]
      change (4 - h).choose 2 = (4 - h) * (3 - h) / 2
      interval_cases h <;> decide
    have hsum2 : ∑ P ∈ Out.powersetCard 2,
        w222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (paletteOf D T col u \ Sv))).image col).card =
        ((4 - h) * (3 - h) / 2) * w222 1 + (6 - (4 - h) * (3 - h) / 2) * w222 0 := by
      have hval : ∀ P ∈ Out.powersetCard 2,
          w222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (paletteOf D T col u \ Sv))).image col).card =
          if P ∈ DisjP then w222 1 else w222 0 := fun P hP => by
        have hPsub := (Finset.mem_powersetCard.mp hP).1; have hP2 := (Finset.mem_powersetCard.mp hP).2
        have hiff : P ∈ DisjP ↔ Disjoint P O0 := by
          simp only [DisjP, Finset.mem_powersetCard, hP2, and_true, Finset.subset_sdiff, hPsub, true_and]
        by_cases hd : Disjoint P O0
        · simp only [hiff.mpr hd, ↓reduceIte]; rw [hu₀_eq]
          have hf : ({u₀} : Finset V).filter (fun u => Disjoint P (paletteOf D T col u \ Sv)) = {u₀} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun hu => hu.1, fun hu => ⟨hu, hu ▸ hd⟩⟩
          rw [hf, Finset.image_singleton, Finset.card_singleton]
        · simp only [show P ∉ DisjP from fun hm => hd (hiff.mp hm), ↓reduceIte]; rw [hu₀_eq]
          have hf : ({u₀} : Finset V).filter (fun u => Disjoint P (paletteOf D T col u \ Sv)) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, h'⟩; exact hd h'
          rw [hf, Finset.image_empty, Finset.card_empty]
      rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hf1 : (Out.powersetCard 2).filter (fun P => P ∈ DisjP) = DisjP := by
        ext P; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hm => hDisjP_sub hm
      have hf2' : ((Out.powersetCard 2).filter (fun P => P ∉ DisjP)).card = 6 - (4 - h) * (3 - h) / 2 := by
        have := Finset.card_filter_add_card_filter_not (s := Out.powersetCard 2) (p := fun P => P ∈ DisjP)
        rw [hf1, hDisjP_card, hpow6] at this; omega
      rw [hf1, hDisjP_card, hf2']
    -- `N1`:
    have hsum1 : ∑ c₀ ∈ Out,
        w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card =
        (4 - h) * w1221 1 + h * w1221 0 := by
      have hval : ∀ c₀ ∈ Out,
          w1221 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv)).image col).card =
          if c₀ ∈ O0 then w1221 0 else w1221 1 := fun c₀ _ => by
        by_cases hm : c₀ ∈ O0
        · simp only [hm, ↓reduceIte]; rw [hu₀_eq]
          have hf : ({u₀} : Finset V).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, h'⟩; exact h' hm
          rw [hf, Finset.image_empty, Finset.card_empty]
        · simp only [hm, ↓reduceIte]; rw [hu₀_eq]
          have hf : ({u₀} : Finset V).filter (fun u => c₀ ∉ paletteOf D T col u \ Sv) = {u₀} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun hu => hu.1, fun hu => ⟨hu, hu ▸ hm⟩⟩
          rw [hf, Finset.image_singleton, Finset.card_singleton]
      rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hf1 : Out.filter (fun c => c ∈ O0) = O0 := by
        ext c; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hm => hO0_sub hm
      have hf2' : (Out.filter (fun c => c ∉ O0)).card = 4 - h := by
        have := Finset.card_filter_add_card_filter_not (s := Out) (p := fun c => c ∈ O0)
        rw [hf1, hOut4] at this; omega
      rw [hf1, hf2']; change h * w1221 0 + (4 - h) * w1221 1 = _; omega
    -- `NL`:
    have hCand := paletteThreshold_cand_count_r6 D T col v (by dsimp only [Sv] at hs2; omega)
    dsimp only at hCand; change Sv.card * _ = 1440 at hCand; rw [hs2] at hCand
    have hNL_b := hNL_union (by omega)
    rw [hu₀_eq, Finset.sum_singleton, hs2] at hNL_b
    change _ ≤ NL + loss6Single 2 h at hNL_b
    have hcert := List.all_eq_true.mp sixColorD1Cert_ok h (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    rw [hsum2] at hR2; rw [hsum1] at hR1
    exact ⟨by omega, by omega⟩
  · -- `d = 2`, `s ∈ {2, 3}`:
    intro hd2
    have hs23 : Sv.card = 2 ∨ Sv.card = 3 := by have := hSv_ge2 (by omega); omega
    rcases hs23 with hs2 | hs3
    · have h2 := hNp2 hs2; have h1 := hN1_s2 hs2
      have hF := card_isFirstIn Sv hcv_Sv; rw [hs2] at hF
      exact ⟨by omega, by omega⟩
    · exact sixColor_rescued_d2_s3 D T hproper hvT hd2 hs3
  · -- `d = 3`, `s ∈ {2, 3, 4}`:
    intro hd3'
    have hs234 : Sv.card = 2 ∨ Sv.card = 3 ∨ Sv.card = 4 := by have := hSv_ge2 (by omega); omega
    rcases hs234 with hs2 | hs3 | hs4
    · have h2 := hNp2 hs2; have h1 := hN1_s2 hs2
      have hF := card_isFirstIn Sv hcv_Sv; rw [hs2] at hF
      exact ⟨by omega, by omega⟩
    · have h2 := hNp3 hs3; have h1 := hN1_s3 hs3
      have hL := paletteThreshold_s3_ge_288 D T hproper hvT hs3
      exact ⟨by omega, by omega⟩
    · exact sixColor_rescued_d3_s4 D T hproper hvT hd3' hs4

/-- Proper 6-coloring `6:1:6` saddle KP cover `(1, 259/390, 287/585, 51/130)`. -/
theorem hasKPCoverProbFn_rescued_6_1_6 [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v) :
    HasKPCoverProbFn D T (fun v => kappaRescued616 (D.inDegOn T v)) := by
  refine hasKPCoverProbFn_of_three_sixColor_laws D T hproper 6 1 6 (by omega) _ fun v hv => ?_
  have hc := sixColor_rescued_vertex_counts D T hproper hv (hΔ v hv)
  have hdv := hΔ v hv
  rcases (show D.inDegOn T v = 0 ∨ D.inDegOn T v = 1 ∨ D.inDegOn T v = 2 ∨ D.inDegOn T v = 3 by omega)
    with h0 | h1 | h2 | h3
  · rw [h0]; unfold kappaRescued616; have h := (hc.1 h0).1
    have hr : ((9360 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h
    push_cast at hr ⊢; linarith
  · rw [h1]; unfold kappaRescued616; have h := (hc.2.1 h1).1
    have hr : ((259 * 24 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h
    push_cast at hr ⊢; linarith
  · rw [h2]; unfold kappaRescued616; have h := (hc.2.2.1 h2).1
    have hr : ((287 * 16 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h
    push_cast at hr ⊢; linarith
  · rw [h3]; unfold kappaRescued616; have h := (hc.2.2.2 h3).1
    have hr : ((51 * 72 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h
    push_cast at hr ⊢; linarith

/-- Proper 6-coloring `3:4` two-law saddle KP cover `(1, 2/3, 52/105, 8/21)`. -/
theorem hasKPCoverProbFn_rescued_3_4 [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v) :
    HasKPCoverProbFn D T (fun v => kappaRescued34 (D.inDegOn T v)) := by
  refine hasKPCoverProbFn_of_three_sixColor_laws D T hproper 3 0 4 (by omega) _ fun v hv => ?_
  have hc := sixColor_rescued_vertex_counts D T hproper hv (hΔ v hv)
  have hdv := hΔ v hv
  rcases (show D.inDegOn T v = 0 ∨ D.inDegOn T v = 1 ∨ D.inDegOn T v = 2 ∨ D.inDegOn T v = 3 by omega)
    with h0 | h1 | h2 | h3
  · rw [h0]; unfold kappaRescued34; have h := (hc.1 h0).2
    have hr : ((5040 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h
    push_cast at hr ⊢; linarith
  · rw [h1]; unfold kappaRescued34; have h := (hc.2.1 h1).2
    have hr : ((2 * 1680 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h
    push_cast at hr ⊢; linarith
  · rw [h2]; unfold kappaRescued34; have h := (hc.2.2.1 h2).2
    have hr : ((52 * 48 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h
    push_cast at hr ⊢; linarith
  · rw [h3]; unfold kappaRescued34; have h := (hc.2.2.2 h3).2
    have hr : ((8 * 240 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h
    push_cast at hr ⊢; linarith

/-- Shared strong-component topological lifting from any proper-6-coloring KP cover law `qFn`
with `qFn 3 ≤ 3/7` to ALL induced subdigraphs `D[T]` with `Δ⁻(D[T]) ≤ 3` (handling regular
7-tournament strong components via `regular_odd_tournament_kp_cover`). -/
private lemma inDegOn_le_three_kp_cover_lift [Fintype V] (D : HoleRotation.Digraph V)
    (qFn : ℕ → ℝ) (hq_anti : ∀ {d₁ d₂}, d₁ ≤ d₂ → qFn d₂ ≤ qFn d₁) (hq3 : qFn 3 ≤ 3 / 7)
    (hcol_law : ∀ U : Finset V, (∀ v ∈ U, D.inDegOn U v ≤ 3) →
      ∀ col : V → Fin 6, (∀ u ∈ U, ∀ v ∈ U, D.adj u v → col u ≠ col v) →
      HasKPCoverProbFn D U (fun v => qFn (D.inDegOn U v)))
    (T : Finset V) (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3) :
    HasKPCoverProbFn D T (fun v => qFn (D.inDegOn T v)) := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hTne : T.Nonempty
    · by_cases hstrong : ∀ u ∈ T, ∀ v ∈ T, Relation.ReflTransGen (D.stepIn T) u v
      · by_cases hcore : ∃ W : Finset V, W ⊆ T ∧ W.Nonempty ∧ ∀ w ∈ W, 6 ≤ D.totDegOn W w
        · rcases hcore with ⟨W, hWT, hWne, hW6⟩
          have hW_in_le : ∀ w ∈ W, D.inDegOn W w ≤ 3 := fun w hw => (D.inDegOn_mono hWT w).trans (hΔ w (hWT hw))
          have hW_tot_le : ∀ w ∈ W, D.totDegOn W w ≤ D.outDegOn W w + D.inDegOn W w := fun w _ => by
            unfold HoleRotation.Digraph.totDegOn HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
            rw [D.undirNbrsOn_eq_union W w]; exact Finset.card_union_le _ _
          have hsum_eq : ∑ w ∈ W, D.totDegOn W w = 6 * W.card ∧ ∑ w ∈ W, D.inDegOn W w = 3 * W.card := by
            have h1 : 6 * W.card ≤ ∑ w ∈ W, D.totDegOn W w := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW6
            have h2 := Finset.sum_le_sum hW_tot_le
            have h3 : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 2 * ∑ w ∈ W, D.inDegOn W w := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W]; ring
            have h4 : ∑ w ∈ W, D.inDegOn W w ≤ 3 * W.card := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW_in_le
            omega
          have hW_in3 : ∀ w ∈ W, D.inDegOn W w = 3 := fun w hw => by
            by_contra hne
            have hlt := Finset.sum_lt_sum (fun u hu => hW_in_le u hu) ⟨w, hw, by have := hW_in_le w hw; omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_tot6 : ∀ w ∈ W, D.totDegOn W w = 6 := fun w hw => by
            by_contra hne
            have hlt := Finset.sum_lt_sum (fun u hu => hW6 u hu) ⟨w, hw, by have := hW6 w hw; omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_no_in_ext : ∀ u ∈ T, ∀ w ∈ W, D.adj u w → u ∈ W := by
            intro u huT w hwW huw
            have hsub : D.inNbrsOn W w ⊆ D.inNbrsOn T w := Finset.filter_subset_filter _ hWT
            have hcard : (D.inNbrsOn T w).card ≤ (D.inNbrsOn W w).card := by
              change D.inDegOn T w ≤ D.inDegOn W w; rw [hW_in3 w hwW]; exact hΔ w (hWT hwW)
            exact (D.mem_inNbrsOn.mp ((Finset.eq_of_subset_of_card_le hsub hcard).symm ▸
              D.mem_inNbrsOn.mpr ⟨huT, huw⟩)).1
          have hWT_eq : W = T := Finset.Subset.antisymm hWT fun u huT => by
            obtain ⟨w₀, hw₀⟩ := hWne
            have hreach := hstrong u huT w₀ (hWT hw₀)
            induction hreach using Relation.ReflTransGen.head_induction_on with
            | refl => exact hw₀
            | @head a b hab _ ih' => exact hW_no_in_ext a hab.1 b (ih' hab.2.1) hab.2.2
          subst hWT_eq
          have hT_out_in : ∀ w ∈ W, D.outDegOn W w + D.inDegOn W w = 6 := by
            have hsum_oi : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 6 * W.card := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W, hsum_eq.2]; ring
            intro w hw; by_contra hne
            have hlt : ∑ _u ∈ W, 6 < ∑ u ∈ W, (D.outDegOn W u + D.inDegOn W u) :=
              Finset.sum_lt_sum (fun u hu => by have := hW_tot_le u hu; have := hW_tot6 u hu; omega)
                ⟨w, hw, by have := hW_tot_le w hw; have := hW_tot6 w hw; omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hT_reg : ∀ w ∈ W, D.inDegOn W w = 3 ∧ D.outDegOn W w = 3 ∧ D.totDegOn W w = 6 :=
            fun w hw => by have := hW_in3 w hw; have := hT_out_in w hw; have := hW_tot6 w hw; exact ⟨by omega, by omega, by omega⟩
          have hT_ori : ∀ u ∈ W, ∀ v ∈ W, D.adj u v → ¬ D.adj v u := by
            intro u hu v hv huv hvu
            have hcard_u : (D.outNbrsOn W u ∪ D.inNbrsOn W u).card = 6 := by
              rw [← D.undirNbrsOn_eq_union W u]; exact hW_tot6 u hu
            have hcard_inter : 1 ≤ (D.outNbrsOn W u ∩ D.inNbrsOn W u).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨D.mem_outNbrsOn.mpr ⟨hv, huv⟩, D.mem_inNbrsOn.mpr ⟨hv, hvu⟩⟩⟩
            have hiu := Finset.card_union_add_card_inter (D.outNbrsOn W u) (D.inNbrsOn W u)
            have := hT_out_in u hu; unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn at this; omega
          have hW_ge : 7 ≤ W.card := by
            obtain ⟨w₀, hw₀⟩ := hWne
            have hsub : D.undirNbrsOn W w₀ ⊆ W.erase w₀ := fun u hu =>
              Finset.mem_erase.mpr ⟨by rintro rfl; rcases (D.mem_undirNbrsOn.mp hu).2 with h | h <;> exact D.loopless u h,
                (D.mem_undirNbrsOn.mp hu).1⟩
            have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hw₀] at hle
            have h6 := hW_tot6 w₀ hw₀; unfold HoleRotation.Digraph.totDegOn at h6; omega
          by_cases hcard_eq : W.card = 7
          · have ht := regular_odd_tournament_kp_cover D (r := 3) (by omega) W hcard_eq hT_ori hT_reg
            exact hasKPCoverProbFn_mono ht fun w hw => by rw [hW_in3 w hw]; norm_num at hq3 ⊢; linarith
          · have hconn_u : ∀ u ∈ W, ∀ v ∈ W, D.undirReach W u v := fun u hu v hv =>
              Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) u v (hstrong u hu v hv)
            obtain ⟨col, hcol⟩ := IndegreeFive.brooks_regular_coloring D (Δ := 6) (by omega) W hconn_u hW_tot6 (by omega)
            exact hcol_law W hΔ col hcol
        · push Not at hcore
          obtain ⟨col, hcol⟩ := exists_proper_coloring_of_degen D (k := 6) (by omega) T hcore
          exact hcol_law T hΔ col hcol
      · push Not at hstrong
        rcases hstrong with ⟨u₀, hu₀T, v₀, hv₀T, hno_uv⟩
        let C : Finset V := T.filter (fun w => Relation.ReflTransGen (D.stepIn T) u₀ w)
        have hCT : C ⊆ T := Finset.filter_subset _ T
        have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨hu₀T, Relation.ReflTransGen.refl⟩
        have hv₀NotC : v₀ ∉ C := fun h => hno_uv (Finset.mem_filter.mp h).2
        have hC_lt : C.card < n := by
          rw [← hn]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCT, fun h => hv₀NotC (h.symm ▸ hv₀T)⟩)
        have hR_lt : (T \ C).card < n := by
          rw [Finset.card_sdiff_of_subset hCT, hn]
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨u₀, hu₀C⟩
          have hle : C.card ≤ T.card := Finset.card_le_card hCT; omega
        have hno_CR : ∀ u ∈ C, ∀ v ∈ T \ C, ¬ D.adj u v := fun u hu v hv huv =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 ⟨hCT hu, (Finset.mem_sdiff.mp hv).1, huv⟩⟩)
        have hC_prob := ih C.card hC_lt C (fun v hv => (D.inDegOn_mono hCT v).trans (hΔ v (hCT hv))) rfl
        have hR_prob := ih (T \ C).card hR_lt (T \ C)
          (fun v hv => (D.inDegOn_mono Finset.sdiff_subset v).trans (hΔ v (Finset.sdiff_subset hv))) rfl
        exact hasKPCoverProbFn_of_outClosed D hCT hno_CR hC_prob hR_prob
          (fun v _ => hq_anti (D.inDegOn_mono hCT v))
          (fun v _ => hq_anti (D.inDegOn_mono Finset.sdiff_subset v))
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne; subst hTne
      let μ0 : Finset V → ℝ := fun K => if K = ∅ then 1 else 0
      have hEq : (∅ : Finset V).powerset.filter D.IsKernelPerfect = {∅} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
        refine ⟨fun h => h.1, fun h => ⟨h, fun U hU => ?_⟩⟩
        rw [h] at hU; rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h' => False.elim (Finset.notMem_empty _ h'), Finset.empty_subset _⟩
      refine ⟨μ0, ⟨fun K _ => by dsimp only [μ0]; split_ifs <;> norm_num,
        fun K hK => by have hne : K ≠ ∅ := fun h => hK (by rw [hEq, h]; exact Finset.mem_singleton_self _); simp [μ0, hne],
        by rw [hEq]; simp [μ0]⟩, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- **Theorem 1.1(a) (Subset Form — `6:1:6` Saddle KP Cover `(1, 259/390, 287/585, 51/130)`):** -/
theorem inDegOn_le_three_kp_cover_rescued_6_1_6 [Fintype V] (D : HoleRotation.Digraph V)
    (T : Finset V) (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3) :
    HasKPCoverProbFn D T (fun v => kappaRescued616 (D.inDegOn T v)) :=
  inDegOn_le_three_kp_cover_lift D kappaRescued616 kappaRescued616_anti
    (by unfold kappaRescued616; norm_num) (fun U hU _ hcol => hasKPCoverProbFn_rescued_6_1_6 D U hU hcol) T hΔ

/-- **Theorem 1.1(b) (Subset Form — `3:4` Two-Law Saddle KP Cover `(1, 2/3, 52/105, 8/21)`):** -/
theorem inDegOn_le_three_kp_cover_rescued_3_4 [Fintype V] (D : HoleRotation.Digraph V)
    (T : Finset V) (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3) :
    HasKPCoverProbFn D T (fun v => kappaRescued34 (D.inDegOn T v)) :=
  inDegOn_le_three_kp_cover_lift D kappaRescued34 kappaRescued34_anti
    (by unfold kappaRescued34; norm_num) (fun U hU _ hcol => hasKPCoverProbFn_rescued_3_4 D U hU hcol) T hΔ

/-- **Theorem 1.1(a) (HEADLINE — `Δ⁻(D) ≤ 3 ⇒ γ_KP, γ_cov ≥ 51 / 130 > 7 / 18`, Arbitrary Digons):** -/
theorem deltaIn_le_three_kp_cover_51_130 [Fintype V] [inst : DecidableEq V] (D : Coverage.Digraph V)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ 3) :
    HasKPCoverProbFn (covToHR D) Finset.univ (fun v => kappaRescued616 ((covToHR D).inDeg v)) ∧
    HasKPCoverProb (covToHR D) Finset.univ (51 / 130 : ℝ) ∧
    D.HasCovGe (51 / 130 : ℝ) ∧
    (51 / 130 : ℝ) ≤ D.gammaCov := by
  obtain rfl : inst = Classical.decEq V := Subsingleton.elim _ _
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 3 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have hfn := inDegOn_le_three_kp_cover_rescued_6_1_6 (covToHR D) Finset.univ (fun v _ => hΔ_hr v)
  have h51 : HasKPCoverProb (covToHR D) Finset.univ (51 / 130 : ℝ) :=
    hasKPCoverProbFn_mono hfn fun v _ => kappaRescued616_anti (hΔ_hr v)
  have hcov : D.HasCovGe (51 / 130 : ℝ) := by
    intro w hw
    rcases h51 with ⟨μ, hμ_prob, hμ_cov⟩
    let KP : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter (covToHR D).IsKernelPerfect
    have hKP_ne : KP.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun U hU => by
      rw [Finset.subset_empty.mp hU]; exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩⟩⟩
    obtain ⟨K, hK_mem, hK_max⟩ := KP.exists_max_image (fun K => ∑ v ∈ K, w v) hKP_ne
    have havg : (51 / 130 : ℝ) * (∑ v : V, w v) ≤ ∑ v ∈ K, w v := by
      have hswap : ∑ K' ∈ KP, μ K' * (∑ v ∈ K', w v) =
          ∑ v : V, w v * (∑ K' ∈ KP, if v ∈ K' then μ K' else 0) := by
        have h1 : ∀ K' ∈ KP, μ K' * (∑ v ∈ K', w v) = ∑ v : V, if v ∈ K' then w v * μ K' else 0 := fun K' _ => by
          rw [Finset.mul_sum, ← Finset.sum_filter, show Finset.univ.filter (fun v => v ∈ K') = K' by ext v; simp]
          exact Finset.sum_congr rfl fun v _ => mul_comm _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K' _ => by split_ifs <;> ring
      calc (51 / 130 : ℝ) * (∑ v : V, w v)
          = ∑ v : V, w v * (51 / 130 : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
        _ ≤ ∑ v : V, w v * (∑ K' ∈ KP, if v ∈ K' then μ K' else 0) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hμ_cov v (Finset.mem_univ v)) (hw v)
        _ = ∑ K' ∈ KP, μ K' * (∑ v ∈ K', w v) := hswap.symm
        _ ≤ ∑ K' ∈ KP, μ K' * (∑ v ∈ K, w v) :=
            Finset.sum_le_sum fun K' hK' => mul_le_mul_of_nonneg_left (hK_max K' hK') (hμ_prob.1 K' hK')
        _ = ∑ v ∈ K, w v := by rw [← Finset.sum_mul, hμ_prob.2.2, one_mul]
    obtain ⟨Q, hQ_qk, hK_cl, _⟩ := target_lemma_global_kp (covToHR D) K (Finset.mem_filter.mp hK_mem).2
    refine ⟨Q, (AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ_qk, havg.trans ?_⟩
    have hsub : K ⊆ D.closedIn Q := fun v hv => by
      rcases (covToHR D).mem_closedIn.mp (hK_cl hv) with hvQ | ⟨q, hq, hvq⟩
      · exact D.subset_closedIn Q hvQ
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hq, hvq⟩⟩)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v
  have hgamma : (51 / 130 : ℝ) ≤ D.gammaCov := by
    by_cases hE : IsEmpty V
    · rw [Coverage.Digraph.gammaCov_of_isEmpty]; norm_num
    · have : Nonempty V := not_isEmpty_iff.mp hE
      exact (D.hasCovGe_iff_le_gammaCov _).mp hcov
  exact ⟨hfn, h51, hcov, hgamma⟩

/-- **Theorem 1.1(a') (HEADLINE — `Δ⁻(D) ≤ 4 ⇒ v_QK ≤ 79 / 130 < 11 / 18`, `130 * D.q2 ≤ 79 * |V|`):** -/
theorem deltaIn_le_four_vQK_le_79_130 [Fintype V] [inst : DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 4) :
    HasQKLoadLe (covToHR D) (79 / 130 : ℝ) ∧
    130 * D.q2 ≤ 79 * Fintype.card V ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ Q : Finset V, (covToHR D).IsQuasiKernel 2 Q ∧
        130 * ∑ v ∈ Q, w v ≤ 79 * ∑ v : V, w v) ∧
    (∀ [Nonempty V] [DecidableRel (covToDPCG D).adj]
      [Fintype (DPCG.QKSet (covToDPCG D) 2)] [Nonempty (DPCG.QKSet (covToDPCG D) 2)],
      DPCG.vQK (covToDPCG D) 2 ≤ 79 / 130) := by
  obtain rfl : inst = Classical.decEq V := Subsingleton.elim _ _
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 4 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have hload : HasQKLoadLe (covToHR D) (79 / 130 : ℝ) := by
    rw [show (79 / 130 : ℝ) = 1 - (51 / 130 : ℝ) by norm_num]
    refine kp_cover_exit_vQK_dist (covToHR D) hsf (by norm_num) fun S hS ex hex => ?_
    have hdisj : Disjoint S (S.image ex) := Finset.disjoint_left.mpr fun s hs hT => by
      rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩; exact hS s' hs' s hs (heq ▸ hex s')
    have hT3 : ∀ y ∈ S.image ex, (covToHR D).inDegOn (S.image ex) y ≤ 3 := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨s, hsS, rfl⟩
      have hsub : insert s ((covToHR D).inNbrsOn (S.image ex) (ex s)) ⊆ (covToHR D).inNbrs (ex s) := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact (covToHR D).mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex u⟩
        · exact (covToHR D).mem_inNbrsOn.mpr ⟨Finset.mem_univ _, ((covToHR D).mem_inNbrsOn.mp huT).2⟩
      have hs_not : s ∉ (covToHR D).inNbrsOn (S.image ex) (ex s) := fun h =>
        Finset.disjoint_left.mp hdisj hsS ((covToHR D).mem_inNbrsOn.mp h).1
      have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hs_not] at hcard
      have hΔy := hΔ_hr (ex s)
      unfold HoleRotation.Digraph.inDeg at hΔy; unfold HoleRotation.Digraph.inDegOn at hΔy ⊢
      unfold HoleRotation.Digraph.inNbrs at hcard; omega
    exact hasKPCoverProbFn_mono (inDegOn_le_three_kp_cover_rescued_6_1_6 (covToHR D) (S.image ex) hT3)
      fun y hy => kappaRescued616_anti (hT3 y hy)
  refine ⟨hload, ?_, ?_, ?_⟩
  · have hq := q2_le_of_hr_probDist D hload
    have hr : (130 * D.q2 : ℝ) ≤ (79 * Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  · intro w hw
    rcases hload with ⟨μ, hprob, hmarg⟩
    obtain ⟨Q, hQ, hQw⟩ := BoundedTreewidth.weighted_qk_of_membership_dist (covToHR D) hprob hmarg w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG D) hload

/-- **Theorem 1.1(b) (HEADLINE — Unconditional Non-Planar Arbitrary-Digon `Δ⁻(D) ≤ 3 ⇒ v_QK ≤ 53 / 105`):**
Slashes `5 / 9 ≈ 0.55556` down to `53 / 105 ≈ 0.50476` (>91.4% of the remaining gap to `1/2`!)
using ONLY the `3 : 4` two-law saddle (`tbEvenSet` + `paletteThresholdSet`)! -/
theorem deltaIn_le_three_vQK_le_53_105 [Fintype V] [inst : DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 3) :
    HasQKLoadLe (covToHR D) (53 / 105 : ℝ) ∧
    105 * D.q2 ≤ 53 * Fintype.card V ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ Q : Finset V, (covToHR D).IsQuasiKernel 2 Q ∧
        105 * ∑ v ∈ Q, w v ≤ 53 * ∑ v : V, w v) ∧
    (∀ [Nonempty V] [DecidableRel (covToDPCG D).adj]
      [Fintype (DPCG.QKSet (covToDPCG D) 2)] [Nonempty (DPCG.QKSet (covToDPCG D) 2)],
      DPCG.vQK (covToDPCG D) 2 ≤ 53 / 105) := by
  obtain rfl : inst = Classical.decEq V := Subsingleton.elim _ _
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 3 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have hload : HasQKLoadLe (covToHR D) (53 / 105 : ℝ) := by
    rw [show (53 / 105 : ℝ) = 1 - (52 / 105 : ℝ) by norm_num]
    refine kp_cover_exit_vQK_dist (covToHR D) hsf (by norm_num) fun S hS ex hex => ?_
    have hdisj : Disjoint S (S.image ex) := Finset.disjoint_left.mpr fun s hs hT => by
      rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩; exact hS s' hs' s hs (heq ▸ hex s')
    have hT2 : ∀ y ∈ S.image ex, (covToHR D).inDegOn (S.image ex) y ≤ 2 := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨s, hsS, rfl⟩
      have hsub : insert s ((covToHR D).inNbrsOn (S.image ex) (ex s)) ⊆ (covToHR D).inNbrs (ex s) := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact (covToHR D).mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex u⟩
        · exact (covToHR D).mem_inNbrsOn.mpr ⟨Finset.mem_univ _, ((covToHR D).mem_inNbrsOn.mp huT).2⟩
      have hs_not : s ∉ (covToHR D).inNbrsOn (S.image ex) (ex s) := fun h =>
        Finset.disjoint_left.mp hdisj hsS ((covToHR D).mem_inNbrsOn.mp h).1
      have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hs_not] at hcard
      have hΔy := hΔ_hr (ex s)
      unfold HoleRotation.Digraph.inDeg at hΔy; unfold HoleRotation.Digraph.inDegOn at hΔy ⊢
      unfold HoleRotation.Digraph.inNbrs at hcard; omega
    exact hasKPCoverProbFn_mono
      (inDegOn_le_three_kp_cover_rescued_3_4 (covToHR D) (S.image ex) (fun y hy => (hT2 y hy).trans (by omega)))
      fun y hy => kappaRescued34_anti (hT2 y hy)
  refine ⟨hload, ?_, ?_, ?_⟩
  · have hq := q2_le_of_hr_probDist D hload
    have hr : (105 * D.q2 : ℝ) ≤ (53 * Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  · intro w hw
    rcases hload with ⟨μ, hprob, hmarg⟩
    obtain ⟨Q, hQ, hQw⟩ := BoundedTreewidth.weighted_qk_of_membership_dist (covToHR D) hprob hmarg w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG D) hload

end RescuedSixColorLaw

/-! ## Section 2: Theorem 1.2 — Upgraded Unconditional `Δ⁻ ≤ 6` (`3695 q₂ ≤ 1902 |V|`) & `Δ⁻ ≤ 7` (`1184 q₂ ≤ 657 |V|`) -/

section GlobalReselectionUpgraded

variable {V : Type*} [Fintype V]

private lemma perm_exists_period_r6 {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    ∃ p > 0, (σ^[p]) a = a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ^[n]) a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply σ.injective.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply σ.injective.iterate j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq

private lemma perm_iter_symm_r6 {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) (k : ℕ) :
    ∃ m : ℕ, (σ^[m]) ((σ^[k]) a) = a ∧ (σ.symm^[m]) a = (σ^[k]) a := by
  obtain ⟨p, hp, hpa⟩ := perm_exists_period_r6 σ a
  have hmul_p : ∀ q : ℕ, (σ^[q * p]) a = a := fun q => by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
  have hkq : k ≤ (k + 1) * p := (Nat.le_succ k).trans (by simpa using Nat.mul_le_mul_left (k + 1) hp)
  let m := (k + 1) * p - k
  have hfwd : (σ^[m]) ((σ^[k]) a) = a := by
    rw [← Function.iterate_add_apply, show m + k = (k + 1) * p by omega, hmul_p (k + 1)]
  have hcomp : ∀ (n : ℕ) (x : β), (σ^[n]) ((σ.symm^[n]) x) = x := fun n x => by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  have hbwd : (σ.symm^[m]) a = (σ^[k]) a := by apply σ.injective.iterate m; rw [hcomp m a, hfwd]
  exact ⟨m, hfwd, hbwd⟩

/-- Automatic top-weight cycle extraction `extract_top_weight_orbits` at `w_top = d_max - 2`
(`w_top = 4` for `d_max = 6`, `w_top = 5` for `d_max = 7`). -/
private lemma extract_top_weight_orbits_r6 {D : HoleRotation.Digraph V} (d : MinQKDecomp D)
    {d_max : ℕ} (hd : 5 ≤ d_max) (hΔ : ∀ v : V, D.inDeg v ≤ d_max) :
    let w_top : ℕ := d_max - 2
    let W_top : Finset V := d.H.filter (fun v => d.w v = w_top)
    let Cyc : Finset V := W_top.filter (fun v => Relation.TransGen (D.asym.stepIn W_top) v v)
    ∃ (orbits : Finset (Finset V)) (T_orbits : Finset V),
      orbits.biUnion id = Cyc ∧
      (∀ O ∈ orbits, O ⊆ d.H ∧ 3 ≤ O.card ∧ ∀ v ∈ O, d.w v = w_top) ∧
      Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id ∧
      T_orbits ⊆ Cyc ∧
      D.asym.IsAcyclic T_orbits ∧
      (∀ O ∈ orbits, ∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ O, D.adj u v → u ∈ O) ∧
      (∀ v ∈ d.H \ Cyc, D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ d_max) ∧
      (∀ O ∈ orbits, ∀ S : Finset V, D.IsIndep S → T_orbits ⊆ D.closedIn S →
        (w_top - 1) * O.card - (w_top - 2) ≤
          (∑ v ∈ O ∩ D.closedIn S, (d.w v - 1)) + (O ∩ D.inNbrsSet S).card) ∧
      (∀ O ∈ orbits, ∀ R₀ : Finset V, R₀ ⊆ d.F → D.IsIndep R₀ → T_orbits ⊆ D.closedInOn d.F R₀ →
        (w_top - 1) * (O.card - 1) ≤ ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) ∧
        (O ⊆ D.closedInOn d.F R₀ ∨
          (1 ≤ (O ∩ D.inNbrsOnSet d.F R₀).card ∧
            ((O ∩ D.inNbrsOnSet d.F R₀).card = 1 → 1 ≤ (O ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card)))) := by
  intro w_top W_top Cyc
  let H := D.asym
  have hH_outQ : ∀ v ∈ d.H, D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ d_max := by
    intro v hvH
    obtain ⟨p, hpP, hpv⟩ := d.extra_pred v hvH
    let Xv : Finset V := d.X.filter (fun x => d.ex x = v)
    have hdisj1 : Disjoint (D.inNbrsOn (Finset.univ \ d.Q) v) (insert p Xv) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have huNotQ : u ∉ d.Q := (Finset.mem_sdiff.mp (D.mem_inNbrsOn.mp hu1).1).2
        rcases Finset.mem_insert.mp hu2 with rfl | huX
        · exact huNotQ (d.hPQ hpP)
        · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hpNotXv : p ∉ Xv := fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hpP
    have hsub : D.inNbrsOn (Finset.univ \ d.Q) v ∪ insert p Xv ⊆ D.inNbrs v := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp h1).2⟩
      · rcases Finset.mem_insert.mp h2 with rfl | huX
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huX).2 ▸ d.hex_adj u (Finset.mem_filter.mp huX).1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hpNotXv] at hcard
    have hΔv := hΔ v; unfold HoleRotation.Digraph.inDeg at hΔv; unfold HoleRotation.Digraph.inDegOn at hΔv ⊢
    unfold HoleRotation.Digraph.inNbrs at hcard; dsimp only [MinQKDecomp.w, Xv] at *; omega
  have hWtop_sub_H : W_top ⊆ d.H := Finset.filter_subset _ d.H
  have hCyc_sub_Wtop : Cyc ⊆ W_top := Finset.filter_subset _ W_top
  have hCyc_sub_H : Cyc ⊆ d.H := hCyc_sub_Wtop.trans hWtop_sub_H
  have hH_sub_NQ : d.H ⊆ Finset.univ \ d.Q := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F hv)⟩
  have hWtop_in1 : ∀ v ∈ W_top, D.inDegOn (Finset.univ \ d.Q) v ≤ 1 := fun v hv => by
    have := hH_outQ v (hWtop_sub_H hv); have := (Finset.mem_filter.mp hv).2; omega
  have hCyc_uniq_full : ∀ v ∈ Cyc, ∃! u, u ∈ Finset.univ \ d.Q ∧ D.adj u v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvW, hcyc⟩
    have hex_in : ∃ u ∈ W_top, H.adj u v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail u _ _ huv => exact ⟨u, huv.1, huv.2.2⟩
    rcases hex_in with ⟨u, huW, huv⟩
    refine ⟨u, ⟨hH_sub_NQ (hWtop_sub_H huW), huv.1⟩, fun u' ⟨hu'NQ, hu'v⟩ => ?_⟩
    by_contra hne
    have hsub : ({u', u} : Finset V) ⊆ D.inNbrsOn (Finset.univ \ d.Q) v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact D.mem_inNbrsOn.mpr ⟨hu'NQ, hu'v⟩
      · rw [Finset.mem_singleton.mp hz1]; exact D.mem_inNbrsOn.mpr ⟨hH_sub_NQ (hWtop_sub_H huW), huv.1⟩
    have h2 : 2 ≤ D.inDegOn (Finset.univ \ d.Q) v := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have := hWtop_in1 v hvW; omega
  have hCyc_pred_in_Cyc : ∀ v ∈ Cyc, ∀ u ∈ Finset.univ \ d.Q, D.adj u v → u ∈ Cyc ∧ H.adj u v := by
    intro v hv u huNQ huv
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have huniq := (hCyc_uniq_full v hv).choose_spec
    have hex_in : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv => exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex_in with ⟨w', hwCyc, hwv⟩
    have hu_eq : u = w' := (huniq.2 u ⟨huNQ, huv⟩).trans (huniq.2 w' ⟨hH_sub_NQ (hCyc_sub_H hwCyc), hwv.1⟩).symm
    exact hu_eq ▸ ⟨hwCyc, hwv⟩
  let predCyc : {v // v ∈ Cyc} → {v // v ∈ Cyc} := fun v =>
    ⟨(hCyc_uniq_full v.1 v.2).choose,
      (hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_uniq_full v.1 v.2).choose_spec.1.1 (hCyc_uniq_full v.1 v.2).choose_spec.1.2).1⟩
  have hpred_adj : ∀ v : {v // v ∈ Cyc}, H.adj (predCyc v).1 v.1 := fun v =>
    (hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_uniq_full v.1 v.2).choose_spec.1.1 (hCyc_uniq_full v.1 v.2).choose_spec.1.2).2
  have hpred_surj : Function.Surjective predCyc := fun u => by
    have hcyc := (Finset.mem_filter.mp u.2).2
    have hex_out : ∃ v ∈ Cyc, H.adj u.1 v := by
      obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hcyc
      have h1 : H.stepIn W_top u.1 (f 1) := by rw [← hf0]; exact hfstep 0 hk
      have hf1_cyc : Relation.TransGen (H.stepIn W_top) (f 1) (f 1) := by
        by_cases hk1 : k = 1
        · subst hk1; rw [hfk] at h1; exact False.elim (H.loopless _ h1.2.2)
        · have hback : Relation.TransGen (H.stepIn W_top) (f 1) u.1 := by
            rw [HoleRotation.Digraph.transGen_iff_exists_walk]
            refine ⟨k - 1, fun i => f (i + 1), by omega, rfl, ?_, fun i hi => hfstep (i + 1) (by omega)⟩
            dsimp only; rw [show k - 1 + 1 = k by omega, hfk]
          exact Relation.TransGen.tail hback h1
      exact ⟨f 1, Finset.mem_filter.mpr ⟨h1.2.1, hf1_cyc⟩, h1.2.2⟩
    rcases hex_out with ⟨v, hvCyc, huv⟩
    exact ⟨⟨v, hvCyc⟩, Subtype.ext (((hCyc_uniq_full v hvCyc).choose_spec.2 u.1 ⟨hH_sub_NQ (hCyc_sub_H u.2), huv.1⟩).symm)⟩
  let predEquiv : Equiv.Perm {v // v ∈ Cyc} :=
    Equiv.ofBijective predCyc ⟨Finite.injective_iff_surjective.mpr hpred_surj, hpred_surj⟩
  let succCyc : Equiv.Perm {v // v ∈ Cyc} := predEquiv.symm
  have hsucc_adj : ∀ u : {v // v ∈ Cyc}, H.adj u.1 (succCyc u).1 := fun u => by
    have h := hpred_adj (succCyc u)
    change H.adj (predEquiv (predEquiv.symm u)).1 (succCyc u).1 at h
    rwa [predEquiv.apply_symm_apply u] at h
  let orb (v : {v // v ∈ Cyc}) : Finset V :=
    Cyc.filter (fun w' => ∃ hw : w' ∈ Cyc, ∃ k : ℕ, (succCyc^[k]) v = ⟨w', hw⟩)
  have horb_self : ∀ v : {v // v ∈ Cyc}, v.1 ∈ orb v := fun v => Finset.mem_filter.mpr ⟨v.2, v.2, 0, rfl⟩
  have horb_sub_Cyc : ∀ v, orb v ⊆ Cyc := fun v => Finset.filter_subset _ Cyc
  have horb_closed_succ : ∀ (v u : {v // v ∈ Cyc}), u.1 ∈ orb v → (succCyc u).1 ∈ orb v := fun v u hu => by
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, k, hk⟩
    exact Finset.mem_filter.mpr ⟨(succCyc u).2, (succCyc u).2, k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have horb_closed_pred : ∀ (v u : {v // v ∈ Cyc}), u.1 ∈ orb v → (predCyc u).1 ∈ orb v := fun v u hu => by
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, k, hk⟩
    have hp : predCyc u = succCyc.symm u := rfl
    rw [hp]
    obtain ⟨p, hp_pos, hper⟩ := perm_exists_period_r6 succCyc v
    have hcomp : ∀ n : ℕ, succCyc.symm ((succCyc^[n + 1]) v) = (succCyc^[n]) v := fun n => by
      rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
    refine Finset.mem_filter.mpr ⟨(succCyc.symm u).2, (succCyc.symm u).2, k + p - 1, ?_⟩
    have h1 : (succCyc^[k + p]) v = u := by rw [Function.iterate_add_apply, hper, hk]
    have h2 := hcomp (k + p - 1); rw [show k + p - 1 + 1 = k + p by omega, h1] at h2; exact h2.symm
  have horb_eq_or_disj : ∀ (v₁ v₂ : {v // v ∈ Cyc}), orb v₁ = orb v₂ ∨ Disjoint (orb v₁) (orb v₂) := fun v₁ v₂ => by
    by_cases hdisj : Disjoint (orb v₁) (orb v₂)
    · exact Or.inr hdisj
    · left; rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz1, hz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨_, k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨_, k₂, hk₂⟩
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm_r6 succCyc v₁ k₁
      obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm_r6 succCyc v₂ k₂
      rw [hk₁] at hm₁; rw [hk₂] at hm₂
      ext w'; simp only [orb, Finset.mem_filter]
      exact ⟨fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₁ + k₂, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₂, hm₁, hk]⟩,
        fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₂ + k₁, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hm₂, hk]⟩⟩
  let orbits : Finset (Finset V) := (Finset.univ : Finset {v // v ∈ Cyc}).image orb
  have horbits_disj : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id := fun O₁ hO₁ O₂ hO₂ hne => by
    rcases Finset.mem_image.mp hO₁ with ⟨v₁, _, rfl⟩; rcases Finset.mem_image.mp hO₂ with ⟨v₂, _, rfl⟩
    exact (horb_eq_or_disj v₁ v₂).resolve_left hne
  have horbits_biUnion : orbits.biUnion id = Cyc := by
    ext v; simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, hv⟩ => horb_sub_Cyc u hv, fun hv => ⟨orb ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, horb_self ⟨v, hv⟩⟩⟩
  have horbits_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact ⟨v.1, horb_self v⟩
  have horbits_card3 : ∀ O ∈ orbits, 3 ≤ O.card := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    let v₁ := succCyc v; let v₂ := succCyc v₁
    have h01 : v.1 ≠ v₁.1 := fun h => H.loopless v.1 (by have := hsucc_adj v; rwa [← h] at this)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (by have := hsucc_adj v₁; rwa [← h] at this)
    have h02 : v.1 ≠ v₂.1 := fun h => D.asym_isOriented v.1 v₁.1 (hsucc_adj v) (by have := hsucc_adj v₁; rwa [← h] at this)
    have hsub : ({v.1, v₁.1, v₂.1} : Finset V) ⊆ orb v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact horb_self v
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact horb_closed_succ v v (horb_self v)
        · rw [Finset.mem_singleton.mp hz2]; exact horb_closed_succ v v₁ (horb_closed_succ v v (horb_self v))
    have hc3 : ({v.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    exact hc3 ▸ Finset.card_le_card hsub
  have horbits_isol : ∀ O ∈ orbits, ∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ O, D.adj u v → u ∈ O := by
    intro O hO u huNQ v hvO huv
    rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
    have hvCyc : v ∈ Cyc := horb_sub_Cyc v₀ hvO
    rw [(hCyc_uniq_full v hvCyc).choose_spec.2 u ⟨huNQ, huv⟩]
    exact horb_closed_pred v₀ ⟨v, hvCyc⟩ hvO
  let rep (O : Finset V) (hO : O ∈ orbits) : V := (horbits_ne O hO).choose
  have hrep_mem : ∀ O (hO : O ∈ orbits), rep O hO ∈ O := fun O hO => (horbits_ne O hO).choose_spec
  let Reps : Finset V := orbits.attach.image (fun O => rep O.1 O.2)
  let T_orbits : Finset V := Cyc \ Reps
  have hTorb_acyc : H.IsAcyclic T_orbits := by
    intro v hv
    obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
    have hf0C : f 0 ∈ Cyc := (Finset.mem_sdiff.mp (hfstep 0 hk).1).1
    have hstep_succ : ∀ i < k, ∃ (h1 : f i ∈ Cyc) (h2 : f (i + 1) ∈ Cyc),
        succCyc ⟨f i, h1⟩ = ⟨f (i + 1), h2⟩ := fun i hi => by
      have hs := hfstep i hi
      have h1 : f i ∈ Cyc := (Finset.mem_sdiff.mp hs.1).1
      have h2 : f (i + 1) ∈ Cyc := (Finset.mem_sdiff.mp hs.2.1).1
      have hpred : predCyc ⟨f (i + 1), h2⟩ = ⟨f i, h1⟩ :=
        Subtype.ext ((hCyc_uniq_full (f (i + 1)) h2).choose_spec.2 (f i) ⟨hH_sub_NQ (hCyc_sub_H h1), hs.2.2.1⟩).symm
      exact ⟨h1, h2, by rw [← hpred]; exact predEquiv.symm_apply_apply _⟩
    have hiter : ∀ t ≤ k, ∃ ht : f t ∈ Cyc, (succCyc^[t]) ⟨f 0, hf0C⟩ = ⟨f t, ht⟩ := fun t => by
      induction t with
      | zero => intro _; exact ⟨hf0C, rfl⟩
      | succ t ih =>
        intro htk; obtain ⟨htC, hteq⟩ := ih (by omega); obtain ⟨_, ht1C, hstep1⟩ := hstep_succ t (by omega)
        exact ⟨ht1C, by rw [Function.iterate_succ_apply', hteq]; exact hstep1⟩
    have hmem_orb : ∀ m : ℕ, ((succCyc^[m]) ⟨f 0, hf0C⟩).1 ∈ T_orbits := by
      have hper : (succCyc^[k]) ⟨f 0, hf0C⟩ = ⟨f 0, hf0C⟩ := by
        obtain ⟨hkC, hkeq⟩ := hiter k le_rfl; exact hkeq.trans (Subtype.ext (hfk.trans hf0.symm))
      have hmul : ∀ q : ℕ, (succCyc^[q * k]) ⟨f 0, hf0C⟩ = ⟨f 0, hf0C⟩ := fun q => by
        induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
      intro m
      have hmod : (succCyc^[m]) ⟨f 0, hf0C⟩ = (succCyc^[m % k]) ⟨f 0, hf0C⟩ := by
        conv_lhs => rw [← Nat.div_add_mod m k, add_comm, mul_comm, Function.iterate_add_apply, hmul]
      rw [hmod]; have hlt : m % k < k := Nat.mod_lt m hk
      obtain ⟨hC, heq⟩ := hiter (m % k) (le_of_lt hlt); rw [heq]; exact (hfstep (m % k) hlt).1
    let O₀ := orb ⟨f 0, hf0C⟩
    have hO₀_mem : O₀ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
    rcases (Finset.mem_filter.mp (hrep_mem O₀ hO₀_mem)).2 with ⟨_, m, hm⟩
    have hrmT : rep O₀ hO₀_mem ∈ T_orbits := by have := hmem_orb m; rwa [hm] at this
    exact (Finset.mem_sdiff.mp hrmT).2 (Finset.mem_image.mpr ⟨⟨O₀, hO₀_mem⟩, Finset.mem_attach _ _, rfl⟩)
  have hO_inter_Reps : ∀ O (hO : O ∈ orbits), O ∩ Reps = {rep O hO} := fun O hO => by
    ext z; simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hzO, ⟨O', hO'⟩, h⟩ => by
        subst h; by_cases hEq : O' = O
        · subst hEq; rfl
        · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO),
      fun h => by subst h; exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩⟩
  refine ⟨orbits, T_orbits, horbits_biUnion, ?_, horbits_disj, Finset.sdiff_subset,
    hTorb_acyc, horbits_isol, fun v hv => hH_outQ v (Finset.mem_sdiff.mp hv).1, ?_, ?_⟩
  · intro O hO
    have hO_sub_Cyc : O ⊆ Cyc := by rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
    exact ⟨hO_sub_Cyc.trans hCyc_sub_H, horbits_card3 O hO,
      fun v hv => (Finset.mem_filter.mp (hCyc_sub_Wtop (hO_sub_Cyc hv))).2⟩
  · intro O hO S _ hT_cov
    have hO_sub_Cyc : O ⊆ Cyc := by rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
    have hO_w : ∀ v ∈ O, d.w v = w_top := fun v hv => (Finset.mem_filter.mp (hCyc_sub_Wtop (hO_sub_Cyc hv))).2
    have hO_er_cov : O.erase (rep O hO) ⊆ O ∩ D.closedIn S := fun v hv => by
      have hvO := Finset.mem_of_mem_erase hv
      have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (hO_inter_Reps O hO ▸ Finset.mem_inter.mpr ⟨hvO, hr⟩))
      exact Finset.mem_inter.mpr ⟨hvO, hT_cov (Finset.mem_sdiff.mpr ⟨hO_sub_Cyc hvO, hvNotRep⟩)⟩
    have hO_card3 := horbits_card3 O hO
    by_cases hfull : O ⊆ D.closedIn S
    · have hE_eq : ∑ v ∈ O ∩ D.closedIn S, (d.w v - 1) = (w_top - 1) * O.card := by
        rw [Finset.inter_eq_left.mpr hfull, Finset.sum_congr rfl fun v hv => by rw [hO_w v hv],
          Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    · have hrNotB : rep O hO ∉ D.closedIn S := fun hcov => hfull fun v hv => by
        by_cases hvr : v = rep O hO
        · exact hvr ▸ hcov
        · exact (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hvr, hv⟩))).2
      have hEO_ge : (w_top - 1) * (O.card - 1) ≤ ∑ v ∈ O ∩ D.closedIn S, (d.w v - 1) := by
        calc (w_top - 1) * (O.card - 1) = (w_top - 1) * (O.erase (rep O hO)).card := by rw [Finset.card_erase_of_mem (hrep_mem O hO)]
          _ = ∑ v ∈ O.erase (rep O hO), (d.w v - 1) := by
              rw [Finset.sum_congr rfl fun v hv => by rw [hO_w v (Finset.mem_of_mem_erase hv)], Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ O ∩ D.closedIn S, (d.w v - 1) := Finset.sum_le_sum_of_subset hO_er_cov
      rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
      let r₀ : {v // v ∈ Cyc} := ⟨rep (orb v₀) hO, hO_sub_Cyc (hrep_mem (orb v₀) hO)⟩
      let s₁ := succCyc r₀
      have hs₁O : s₁.1 ∈ orb v₀ := horb_closed_succ v₀ r₀ (hrep_mem (orb v₀) hO)
      have hs₁_ne : s₁.1 ≠ r₀.1 := fun h => H.loopless r₀.1 (h ▸ hsucc_adj r₀)
      have hs₁_cov : s₁.1 ∈ D.closedIn S := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₁_ne, hs₁O⟩))).2
      have hs₁_notS : s₁.1 ∉ S := fun hsS => hrNotB (D.mem_closedIn.mpr (Or.inr ⟨s₁.1, hsS, (hsucc_adj r₀).1⟩))
      have hs₁_in : s₁.1 ∈ orb v₀ ∩ D.inNbrsSet S := Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.mem_closedIn.mp hs₁_cov).resolve_left hs₁_notS⟩⟩
      have hτ_ge1 : 1 ≤ (orb v₀ ∩ D.inNbrsSet S).card := Finset.card_pos.mpr ⟨s₁.1, hs₁_in⟩
      have hmul : (w_top - 1) * (orb v₀).card = (w_top - 1) * ((orb v₀).card - 1) + (w_top - 1) := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ (orb v₀).card)]
      omega
  · intro O hO R₀ hR₀F hR₀_ind hT_cov
    have hO_sub_Cyc : O ⊆ Cyc := by rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
    have hO_w : ∀ v ∈ O, d.w v = w_top := fun v hv => (Finset.mem_filter.mp (hCyc_sub_Wtop (hO_sub_Cyc hv))).2
    have hO_er_cov : O.erase (rep O hO) ⊆ O ∩ D.closedInOn d.F R₀ := fun v hv => by
      have hvO := Finset.mem_of_mem_erase hv
      have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (hO_inter_Reps O hO ▸ Finset.mem_inter.mpr ⟨hvO, hr⟩))
      exact Finset.mem_inter.mpr ⟨hvO, hT_cov (Finset.mem_sdiff.mpr ⟨hO_sub_Cyc hvO, hvNotRep⟩)⟩
    have hEO_ge : (w_top - 1) * (O.card - 1) ≤ ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) := by
      calc (w_top - 1) * (O.card - 1) = (w_top - 1) * (O.erase (rep O hO)).card := by rw [Finset.card_erase_of_mem (hrep_mem O hO)]
        _ = ∑ v ∈ O.erase (rep O hO), (d.w v - 1) := by
            rw [Finset.sum_congr rfl fun v hv => by rw [hO_w v (Finset.mem_of_mem_erase hv)], Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) := Finset.sum_le_sum_of_subset hO_er_cov
    refine ⟨hEO_ge, ?_⟩
    by_cases hfull : O ⊆ D.closedInOn d.F R₀
    · exact Or.inl hfull
    · right
      have hrNotB : rep O hO ∉ D.closedInOn d.F R₀ := fun hcov => hfull fun v hv => by
        by_cases hvr : v = rep O hO
        · exact hvr ▸ hcov
        · exact (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hvr, hv⟩))).2
      rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
      let r₀ : {v // v ∈ Cyc} := ⟨rep (orb v₀) hO, hO_sub_Cyc (hrep_mem (orb v₀) hO)⟩
      let s₁ := succCyc r₀; let s₂ := succCyc s₁
      have hs₁O : s₁.1 ∈ orb v₀ := horb_closed_succ v₀ r₀ (hrep_mem (orb v₀) hO)
      have hs₂O : s₂.1 ∈ orb v₀ := horb_closed_succ v₀ s₁ hs₁O
      have hs₁_ne : s₁.1 ≠ r₀.1 := fun h => H.loopless r₀.1 (h ▸ hsucc_adj r₀)
      have hs₂_ne_s₁ : s₂.1 ≠ s₁.1 := fun h => H.loopless s₁.1 (h ▸ hsucc_adj s₁)
      have hs₂_ne_r₀ : s₂.1 ≠ r₀.1 := fun h => D.asym_isOriented r₀.1 s₁.1 (hsucc_adj r₀) (h ▸ hsucc_adj s₁)
      have hs₁_cov : s₁.1 ∈ D.closedInOn d.F R₀ := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₁_ne, hs₁O⟩))).2
      have hs₁_notR : s₁.1 ∉ R₀ := fun hsR => hrNotB
        (D.mem_closedInOn.mpr ⟨d.H_subset_F (hCyc_sub_H r₀.2), Or.inr ⟨s₁.1, hsR, (hsucc_adj r₀).1⟩⟩)
      have hs₁_I : s₁.1 ∈ orb v₀ ∩ D.inNbrsOnSet d.F R₀ := Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hs₁_cov).1, (D.mem_closedInOn.mp hs₁_cov).2.resolve_left hs₁_notR⟩⟩
      refine ⟨Finset.card_pos.mpr ⟨s₁.1, hs₁_I⟩, fun hτ1 => ?_⟩
      have hs₂_cov : s₂.1 ∈ D.closedInOn d.F R₀ := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₂_ne_r₀, hs₂O⟩))).2
      have hs₂_R : s₂.1 ∈ R₀ := by
        by_contra hs₂NotR
        have hs₂_I : s₂.1 ∈ orb v₀ ∩ D.inNbrsOnSet d.F R₀ := Finset.mem_inter.mpr ⟨hs₂O,
          Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hs₂_cov).1, (D.mem_closedInOn.mp hs₂_cov).2.resolve_left hs₂NotR⟩⟩
        have hsub : ({s₁.1, s₂.1} : Finset V) ⊆ orb v₀ ∩ D.inNbrsOnSet d.F R₀ := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hs₁_I
          · rw [Finset.mem_singleton.mp hz']; exact hs₂_I
        have h2 : 2 ≤ (orb v₀ ∩ D.inNbrsOnSet d.F R₀).card :=
          (Finset.card_pair hs₂_ne_s₁.symm).symm ▸ Finset.card_le_card hsub
        omega
      exact Finset.card_pos.mpr ⟨s₁.1, Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨d.H_subset_F (hCyc_sub_H s₁.2),
          ⟨s₂.1, Finset.mem_inter.mpr ⟨hs₂_R, d.H_subset_T (hCyc_sub_H s₂.2)⟩, (hsucc_adj s₁).1⟩⟩⟩⟩

omit [Fintype V] in
private lemma maximum_weight_target_exchange_with_pretarget_r6
    (D : HoleRotation.Digraph V) (F H₀ T_pre : Finset V)
    (hHF : H₀ ⊆ F) (hTF : T_pre ⊆ F) (hT_acyc : D.asym.IsAcyclic T_pre)
    (hno_into_T : ∀ u ∈ H₀, ∀ v ∈ T_pre, ¬ D.asym.adj u v)
    (d_cap : ℕ) (w : V → ℕ) (a : V → ℝ)
    (ha_pos : ∀ v ∈ H₀, 0 < a v) (ha_ge1 : ∀ v ∈ H₀, 1 ≤ a v)
    (h2a : ∀ u ∈ H₀, ∀ v ∈ H₀, ∀ z ∈ H₀, a z < a u + a v)
    (hdeg : ∀ v ∈ H₀, D.asym.inDegOn F v + w v + 1 ≤ d_cap) :
    ∃ (K R₀ : Finset V) (b : V → V),
      K ⊆ H₀ ∧ D.asym.IsAcyclic K ∧
      D.IsQuasiKernelOn F 2 R₀ ∧
      T_pre ⊆ D.closedInOn F R₀ ∧
      K ⊆ D.closedInOn F R₀ ∧
      (let M := H₀ \ D.closedInOn F R₀
       let C := K ∩ D.inNbrsOnSet F R₀
       let R_K := K ∩ R₀
       let M_tight := M.filter (fun v => D.asym.inDegOn M v + w v + 2 = d_cap)
       (∀ N : Finset V, N ⊆ M → D.asym.IsAcyclic N → ∑ v ∈ N, a v ≤ ∑ v ∈ C, a v) ∧
       (∀ v ∈ M, D.asym.inDegOn M v + w v + 2 ≤ d_cap) ∧
       (∀ v ∈ M_tight, b v ∈ R_K ∧ a v ≤ a (b v)) ∧
       Set.InjOn b M_tight ∧
       ∑ v ∈ M_tight, (a v - 1) ≤ ∑ r ∈ R_K, (a r - 1)) := by
  let dags : Finset (Finset V) := H₀.powerset.filter D.asym.IsAcyclic
  have hdags_ne : dags.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), D.asym.isAcyclic_empty⟩⟩
  obtain ⟨K, hK_mem, hK_max⟩ := dags.exists_max_image (fun S => ∑ v ∈ S, a v) hdags_ne
  have hKH : K ⊆ H₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hK_mem).1
  have hK_acyc : D.asym.IsAcyclic K := (Finset.mem_filter.mp hK_mem).2
  have hTK_acyc : D.asym.IsAcyclic (T_pre ∪ K) :=
    isAcyclic_union_of_no_back_arcs D.asym hT_acyc hK_acyc (fun u hu v hv => hno_into_T u (hKH hu) v hv)
  obtain ⟨R₁, hR₁, hTK_cov₁⟩ :=
    IndegreeFive.target_lemma_on_asym_acyclic D F (T_pre ∪ K) (Finset.union_subset hTF (hKH.trans hHF)) hTK_acyc
  let extCands : Finset (Finset V) := F.powerset.filter (fun R => R₁ ⊆ R ∧ D.IsIndep R)
  have hR₁_mem : R₁ ∈ extCands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR₁.1, Finset.Subset.rfl, hR₁.2.1⟩
  obtain ⟨R₀, hR₀_mem, hR₀_max⟩ := extCands.exists_max_image Finset.card ⟨R₁, hR₁_mem⟩
  have hR₀_F : R₀ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₀_mem).1
  have hR₁_R₀ : R₁ ⊆ R₀ := (Finset.mem_filter.mp hR₀_mem).2.1
  have hR₀_ind : D.IsIndep R₀ := (Finset.mem_filter.mp hR₀_mem).2.2
  have hR₀_qk : D.IsQuasiKernelOn F 2 R₀ := ⟨hR₀_F, hR₀_ind, hR₁.2.2.trans (D.iterClosedInOn_mono Finset.Subset.rfl hR₁_R₀ 2)⟩
  have hTK_cov : T_pre ∪ K ⊆ D.closedInOn F R₀ := hTK_cov₁.trans (D.closedInOn_mono Finset.Subset.rfl hR₁_R₀)
  have hT_cov : T_pre ⊆ D.closedInOn F R₀ := Finset.subset_union_left.trans hTK_cov
  have hK_cov : K ⊆ D.closedInOn F R₀ := Finset.subset_union_right.trans hTK_cov
  have hR₀_max_ind : ∀ v ∈ F, v ∉ R₀ → ∃ r ∈ R₀, D.adj v r ∨ D.adj r v := by
    intro v hvF hvNot; by_contra hno; push Not at hno
    let R' : Finset V := insert v R₀
    have hR'_ind : D.IsIndep R' := fun x hx y hy hadj => by
      rcases Finset.mem_insert.mp hx with rfl | hxR <;> rcases Finset.mem_insert.mp hy with rfl | hyR
      · exact D.loopless _ hadj
      · exact (hno y hyR).1 hadj
      · exact (hno x hxR).2 hadj
      · exact hR₀_ind x hxR y hyR hadj
    have hle := hR₀_max R' (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvF hR₀_F), hR₁_R₀.trans (Finset.subset_insert v R₀), hR'_ind⟩)
    rw [Finset.card_insert_of_notMem hvNot] at hle; omega
  let M : Finset V := H₀ \ D.closedInOn F R₀
  let C : Finset V := K ∩ D.inNbrsOnSet F R₀
  let R_K : Finset V := K ∩ R₀
  let M_tight : Finset V := M.filter (fun v => D.asym.inDegOn M v + w v + 2 = d_cap)
  have hK_split : K = R_K ∪ C := by
    ext v; simp only [R_K, C, Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
    exact ⟨fun hvK => by
        rcases (D.mem_closedInOn.mp (hK_cov hvK)).2 with hvR | hexR
        · exact Or.inl ⟨hvK, hvR⟩
        · exact Or.inr ⟨hvK, hHF (hKH hvK), hexR⟩,
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj_RKC : Disjoint R_K C := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩
    exact hR₀_ind v (Finset.mem_inter.mp h1).2 r hr hvr
  have hEq9 : ∀ N : Finset V, N ⊆ M → D.asym.IsAcyclic N → ∑ v ∈ N, a v ≤ ∑ v ∈ C, a v := by
    intro N hNM hN_acyc
    have hdisj_RN : Disjoint R_K N := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (hNM h2)).2 (D.mem_closedInOn.mpr ⟨hR₀_F (Finset.mem_inter.mp h1).2, Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hRN_acyc : D.asym.IsAcyclic (R_K ∪ N) :=
      isAcyclic_union_of_no_back_arcs D.asym
        (D.asym.isAcyclic_of_isIndep fun x hx y hy hadj =>
          hR₀_ind x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hadj.1)
        hN_acyc
        (fun b hb r hr hadj => (Finset.mem_sdiff.mp (hNM hb)).2
          (D.mem_closedInOn.mpr ⟨hHF (Finset.mem_sdiff.mp (hNM hb)).1, Or.inr ⟨r, (Finset.mem_inter.mp hr).2, hadj.1⟩⟩))
    have hle := hK_max (R_K ∪ N) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (Finset.inter_subset_left.trans hKH) (hNM.trans Finset.sdiff_subset)), hRN_acyc⟩)
    rw [Finset.sum_union hdisj_RN] at hle; conv_rhs at hle => rw [hK_split]
    rw [Finset.sum_union hdisj_RKC] at hle; linarith
  have hM_pred_R₀ : ∀ v ∈ M, ∃ r ∈ R₀, D.asym.adj r v := fun v hvM => by
    have hvH := (Finset.mem_sdiff.mp hvM).1; have hvNotB := (Finset.mem_sdiff.mp hvM).2
    have hvNotR₀ : v ∉ R₀ := fun hvR => hvNotB (D.mem_closedInOn.mpr ⟨hHF hvH, Or.inl hvR⟩)
    obtain ⟨r, hrR₀, hadj⟩ := hR₀_max_ind v (hHF hvH) hvNotR₀
    have hnot_vr : ¬ D.adj v r := fun hvr => hvNotB (D.mem_closedInOn.mpr ⟨hHF hvH, Or.inr ⟨r, hrR₀, hvr⟩⟩)
    rcases hadj with hvr | hrv
    · exact False.elim (hnot_vr hvr)
    · exact ⟨r, hrR₀, hrv, hnot_vr⟩
  have hM_pred_K : ∀ v ∈ M, ∃ k ∈ K, D.asym.adj k v := fun v hvM => by
    have hvH := (Finset.mem_sdiff.mp hvM).1
    have hvNotK : v ∉ K := fun hvK => (Finset.mem_sdiff.mp hvM).2 (hK_cov hvK)
    by_contra hno; push Not at hno
    have hle := hK_max (insert v K) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvH hKH), D.asym.isAcyclic_insert_of_no_in hK_acyc hno⟩)
    rw [Finset.sum_insert hvNotK] at hle; linarith [ha_pos v hvH]
  have hM_sub_F : M ⊆ F := Finset.sdiff_subset.trans hHF
  have hM_deg : ∀ v ∈ M, D.asym.inDegOn M v + w v + 2 ≤ d_cap := fun v hvM => by
    obtain ⟨r, hrR₀, hrv⟩ := hM_pred_R₀ v hvM
    have hr_not_inM : r ∉ D.asym.inNbrsOn M v := fun h =>
      (Finset.mem_sdiff.mp (D.asym.mem_inNbrsOn.mp h).1).2 (D.mem_closedInOn.mpr ⟨hR₀_F hrR₀, Or.inl hrR₀⟩)
    have hsub : insert r (D.asym.inNbrsOn M v) ⊆ D.asym.inNbrsOn F v := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huM
      · exact D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩
      · exact D.asym.inNbrsOn_mono hM_sub_F v huM
    have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hr_not_inM] at hcard
    have hdv := hdeg v (Finset.mem_sdiff.mp hvM).1
    change (D.asym.inNbrsOn M v).card + w v + 2 ≤ d_cap
    change (D.asym.inNbrsOn F v).card + w v + 1 ≤ d_cap at hdv; omega
  have hTight_uniq : ∀ v ∈ M_tight, ∃ r ∈ R_K, D.asym.adj r v ∧ (∀ k ∈ K, D.asym.adj k v → k = r) := by
    intro v hvT
    have hvM := (Finset.mem_filter.mp hvT).1; have htight := (Finset.mem_filter.mp hvT).2
    obtain ⟨r, hrR₀, hrv⟩ := hM_pred_R₀ v hvM; obtain ⟨k, hkK, hkv⟩ := hM_pred_K v hvM
    have hout_eq : ∀ u₁ u₂ : V, u₁ ∈ D.asym.inNbrsOn F v → u₁ ∉ M → u₂ ∈ D.asym.inNbrsOn F v → u₂ ∉ M → u₁ = u₂ := by
      intro u₁ u₂ h1 hn1 h2 hn2; by_contra hne
      have hsub : insert u₁ (insert u₂ (D.asym.inNbrsOn M v)) ⊆ D.asym.inNbrsOn F v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact h1
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact h2
          · exact D.asym.inNbrsOn_mono hM_sub_F v hz2
      have h1not : u₁ ∉ insert u₂ (D.asym.inNbrsOn M v) := fun hm => by
        rcases Finset.mem_insert.mp hm with h | h
        · exact hne h
        · exact hn1 (D.asym.mem_inNbrsOn.mp h).1
      have h2not : u₂ ∉ D.asym.inNbrsOn M v := fun hm => hn2 (D.asym.mem_inNbrsOn.mp hm).1
      have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem h2not] at hcard
      have hdv := hdeg v (Finset.mem_sdiff.mp hvM).1
      change (D.asym.inNbrsOn F v).card + w v + 1 ≤ d_cap at hdv
      change (D.asym.inNbrsOn M v).card + w v + 2 = d_cap at htight; omega
    have hr_notM : r ∉ M := fun hm => (Finset.mem_sdiff.mp hm).2 (D.mem_closedInOn.mpr ⟨hR₀_F hrR₀, Or.inl hrR₀⟩)
    have hk_notM : k ∉ M := fun hm => (Finset.mem_sdiff.mp hm).2 (hK_cov hkK)
    have hrk : r = k := hout_eq r k (D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩) hr_notM
      (D.asym.mem_inNbrsOn.mpr ⟨hHF (hKH hkK), hkv⟩) hk_notM
    refine ⟨r, Finset.mem_inter.mpr ⟨hrk ▸ hkK, hrR₀⟩, hrv, fun k' hk'K hk'v =>
      hout_eq k' r (D.asym.mem_inNbrsOn.mpr ⟨hHF (hKH hk'K), hk'v⟩)
        (fun hm => (Finset.mem_sdiff.mp hm).2 (hK_cov hk'K))
        (D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩) hr_notM⟩
  let b : V → V := fun v => if hv : v ∈ M_tight then (hTight_uniq v hv).choose else v
  have hb_spec : ∀ v ∈ M_tight, b v ∈ R_K ∧ D.asym.adj (b v) v ∧ ∀ k ∈ K, D.asym.adj k v → k = b v :=
    fun v hv => by simp only [b, hv, ↓reduceDIte]; exact (hTight_uniq v hv).choose_spec
  have hb_val : ∀ v ∈ M_tight, b v ∈ R_K ∧ a v ≤ a (b v) := fun v hvT => by
    have hvM := (Finset.mem_filter.mp hvT).1; have hvH := (Finset.mem_sdiff.mp hvM).1
    have hvNotK : v ∉ K := fun hvK => (Finset.mem_sdiff.mp hvM).2 (hK_cov hvK)
    obtain ⟨hbRK, _, hbUniq⟩ := hb_spec v hvT
    have hbK := (Finset.mem_inter.mp hbRK).1
    have hK'_acyc : D.asym.IsAcyclic (insert v (K.erase (b v))) :=
      D.asym.isAcyclic_insert_of_no_in (hK_acyc.mono (Finset.erase_subset _ K)) fun u hu huv =>
        (Finset.mem_erase.mp hu).1 (hbUniq u (Finset.mem_erase.mp hu).2 huv)
    have hle := hK_max (insert v (K.erase (b v))) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvH ((Finset.erase_subset _ K).trans hKH)), hK'_acyc⟩)
    rw [Finset.sum_insert (fun h => hvNotK (Finset.erase_subset _ K h))] at hle
    have hsum_er := Finset.add_sum_erase K a hbK
    exact ⟨hbRK, by linarith⟩
  have hb_inj : Set.InjOn b M_tight := by
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
    have hv₁T := Finset.mem_coe.mp hv₁; have hv₂T := Finset.mem_coe.mp hv₂
    have hv₁M := (Finset.mem_filter.mp hv₁T).1; have hv₂M := (Finset.mem_filter.mp hv₂T).1
    have hv₁H := (Finset.mem_sdiff.mp hv₁M).1; have hv₂H := (Finset.mem_sdiff.mp hv₂M).1
    let u₀ := b v₁; have hu₀RK := (hb_spec v₁ hv₁T).1; have hu₀K := (Finset.mem_inter.mp hu₀RK).1
    have hpair_acyc : D.asym.IsAcyclic ({v₁, v₂} : Finset V) :=
      D.asym.isAcyclic_of_totDegOn_le_one D.asym_isOriented fun x hx => by
        have hsub : D.asym.undirNbrsOn {v₁, v₂} x ⊆ ({v₁, v₂} : Finset V).erase x := fun z hz => by
          rcases D.asym.mem_undirNbrsOn.mp hz with ⟨hzP, hadj⟩
          exact Finset.mem_erase.mpr ⟨fun h => D.asym.undirAdj_irrefl x (h ▸ hadj), hzP⟩
        have hcard := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hx, Finset.card_pair hne] at hcard; exact hcard
    have hK''_acyc : D.asym.IsAcyclic (({v₁, v₂} : Finset V) ∪ K.erase u₀) :=
      isAcyclic_union_of_no_back_arcs D.asym hpair_acyc (hK_acyc.mono (Finset.erase_subset u₀ K)) fun k hk z hz hkz => by
        rcases Finset.mem_insert.mp hz with hzv₁ | hz2
        · rw [hzv₁] at hkz
          exact (Finset.mem_erase.mp hk).1 ((hb_spec v₁ hv₁T).2.2 k (Finset.mem_erase.mp hk).2 hkz)
        · rw [Finset.mem_singleton.mp hz2] at hkz
          exact (Finset.mem_erase.mp hk).1 (((hb_spec v₂ hv₂T).2.2 k (Finset.mem_erase.mp hk).2 hkz).trans heq.symm)
    have hdisj_PK : Disjoint ({v₁, v₂} : Finset V) (K.erase u₀) := Finset.disjoint_left.mpr fun z h1 h2 => by
      have hzK := (Finset.mem_erase.mp h2).2
      rcases Finset.mem_insert.mp h1 with rfl | h12
      · exact (Finset.mem_sdiff.mp hv₁M).2 (hK_cov hzK)
      · exact (Finset.mem_sdiff.mp hv₂M).2 (hK_cov (Finset.mem_singleton.mp h12 ▸ hzK))
    have hle := hK_max (({v₁, v₂} : Finset V) ∪ K.erase u₀) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.insert_subset hv₁H (Finset.singleton_subset_iff.mpr hv₂H))
        ((Finset.erase_subset u₀ K).trans hKH)), hK''_acyc⟩)
    rw [Finset.sum_union hdisj_PK, Finset.sum_pair hne] at hle
    have hsum_er := Finset.add_sum_erase K a hu₀K
    linarith [h2a v₁ hv₁H v₂ hv₂H u₀ (hKH hu₀K)]
  have hEq10 : ∑ v ∈ M_tight, (a v - 1) ≤ ∑ r ∈ R_K, (a r - 1) := by
    have himg_sub : M_tight.image b ⊆ R_K := fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩; exact (hb_val v hv).1
    calc ∑ v ∈ M_tight, (a v - 1)
        ≤ ∑ v ∈ M_tight, (a (b v) - 1) := Finset.sum_le_sum fun v hv => by linarith [(hb_val v hv).2]
      _ = ∑ r ∈ M_tight.image b, (a r - 1) := (Finset.sum_image (f := fun r => a r - 1) hb_inj).symm
      _ ≤ ∑ r ∈ R_K, (a r - 1) := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun r hr _ => by
          have := ha_ge1 r (hKH (Finset.mem_inter.mp hr).1); linarith
  exact ⟨K, R₀, b, hKH, hK_acyc, hR₀_qk, hT_cov, hK_cov, hEq9, hM_deg, hb_val, hb_inj, hEq10⟩

private lemma forward_diff_pOrd_mono_r6 {a β : ℝ} (ha : 0 ≤ a) (i o : ℕ) :
    ((a * pOrd i (o + 1) + β * ((o + 1 : ℕ) : ℝ)) - (a * pOrd i o + β * (o : ℝ))) ≤
    ((a * pOrd i (o + 2) + β * ((o + 2 : ℕ) : ℝ)) - (a * pOrd i (o + 1) + β * ((o + 1 : ℕ) : ℝ))) := by
  have hd : ∀ n : ℕ,
      (a * pOrd i (n + 1) + β * ((n + 1 : ℕ) : ℝ)) - (a * pOrd i n + β * (n : ℝ)) =
      β - a * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        1 / (((i : ℝ) + (n : ℝ) + 1) * ((i : ℝ) + (n : ℝ) + 2))) := fun n => by
    unfold pOrd; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (i : ℝ) + (n : ℝ) + 1 := by positivity
    have h4 : (0 : ℝ) < (i : ℝ) + (n : ℝ) + 2 := by positivity
    field_simp; ring
  rw [hd o, hd (o + 1)]
  suffices h : 1 / ((((o + 1 : ℕ) : ℝ) + 1) * (((o + 1 : ℕ) : ℝ) + 2)) -
      1 / (((i : ℝ) + ((o + 1 : ℕ) : ℝ) + 1) * ((i : ℝ) + ((o + 1 : ℕ) : ℝ) + 2)) ≤
      1 / (((o : ℝ) + 1) * ((o : ℝ) + 2)) -
      1 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2)) by nlinarith
  have hdiff : (1 / (((o : ℝ) + 1) * ((o : ℝ) + 2)) - 1 / (((o : ℝ) + 2) * ((o : ℝ) + 3))) -
      (1 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2)) -
      1 / (((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3))) =
      2 / (((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3)) -
      2 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3)) := by
    have h1 : (0 : ℝ) < (o : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (o : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (o : ℝ) + 3 := by positivity
    have h4 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 1 := by positivity
    have h5 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 2 := by positivity
    have h6 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 3 := by positivity
    field_simp; ring
  have hle_den : ((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3) ≤
      ((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3) := by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have h12 : ((o : ℝ) + 1) * ((o : ℝ) + 2) ≤ ((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    exact mul_le_mul h12 (by linarith) (by positivity) (by positivity)
  have hdiv_le : 2 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3)) ≤
      2 / (((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hle_den
  push_cast
  rw [show (o : ℝ) + 1 + 1 = (o : ℝ) + 2 by ring, show (o : ℝ) + 1 + 2 = (o : ℝ) + 3 by ring,
    show (i : ℝ) + ((o : ℝ) + 1) + 1 = (i : ℝ) + (o : ℝ) + 2 by ring,
    show (i : ℝ) + ((o : ℝ) + 1) + 2 = (i : ℝ) + (o : ℝ) + 3 by ring]
  linarith

private lemma FResel_nonneg_of_threshold_r6 {d_max w i o₀ : ℕ} {qFn : ℕ → ℝ} {α γ lam β : ℝ}
    (ha : 0 ≤ aResel d_max qFn α γ lam w)
    (hsmall : ∀ o < o₀, 0 ≤ FResel d_max qFn α γ lam β w i o)
    (hval : 0 ≤ FResel d_max qFn α γ lam β w i o₀)
    (hdiff : 0 ≤ (aResel d_max qFn α γ lam w * pOrd i (o₀ + 1) + β * ((o₀ + 1 : ℕ) : ℝ)) -
      (aResel d_max qFn α γ lam w * pOrd i o₀ + β * (o₀ : ℝ))) :
    ∀ o : ℕ, 0 ≤ FResel d_max qFn α γ lam β w i o := by
  let c : ℝ := (if i + w + 2 = d_max then aResel d_max qFn α γ lam w - 1 else 0) -
    tResel d_max qFn γ lam w - β * (i : ℝ)
  have hrew : ∀ o : ℕ, FResel d_max qFn α γ lam β w i o =
      aResel d_max qFn α γ lam w * pOrd i o + β * (o : ℝ) + c := fun o => by dsimp only [FResel, c]; ring
  have hdiff_ge : ∀ t : ℕ,
      0 ≤ (aResel d_max qFn α γ lam w * pOrd i (o₀ + t + 1) + β * ((o₀ + t + 1 : ℕ) : ℝ)) -
        (aResel d_max qFn α γ lam w * pOrd i (o₀ + t) + β * ((o₀ + t : ℕ) : ℝ)) := fun t => by
    induction t with
    | zero => simpa using hdiff
    | succ t ih =>
      have hm := forward_diff_pOrd_mono_r6 (β := β) ha i (o₀ + t)
      rw [show o₀ + (t + 1) = o₀ + t + 1 by omega, show o₀ + t + 1 + 1 = o₀ + t + 2 by omega]; linarith
  have htail : ∀ t : ℕ, 0 ≤ FResel d_max qFn α γ lam β w i (o₀ + t) := fun t => by
    induction t with
    | zero => simpa using hval
    | succ t ih =>
      have hd := hdiff_ge t
      rw [hrew (o₀ + (t + 1)), show o₀ + (t + 1) = o₀ + t + 1 by omega]; rw [hrew (o₀ + t)] at ih; linarith
  intro o; by_cases hlt : o < o₀
  · exact hsmall o hlt
  · rw [← show o₀ + (o - o₀) = o by omega]; exact htail (o - o₀)

/-- Unified Global-Reselection + Top-Cycle-Peeling Weighted-DAG Master Theorem (parameterized
over any `Δ⁻(D[U]) ≤ 3` KP cover law `qFn`). -/
private theorem global_reselection_weighted_dag_master_r6 {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) {d_max : ℕ} (hd : 6 ≤ d_max) (hΔ : ∀ v : V, D.inDeg v ≤ d_max)
    {qFn : ℕ → ℝ} (hq_nn : ∀ k, 0 ≤ qFn k)
    (hq_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → qFn k₂ ≤ qFn k₁)
    (hq_kp : ∀ U : Finset V, (∀ u ∈ U, D.inDegOn U u ≤ 3) →
      HasKPCoverProbFn D U (fun u => qFn (D.inDegOn U u)))
    {α γ lam β : ℝ} (hα1 : 1 ≤ α) (hαγ : α ≤ γ) (hlam : 0 ≤ lam)
    (htang : ∀ fa : ℕ, fa ≤ d_max →
      α * (fa : ℝ) - γ ≤ if d_max - 3 ≤ fa then (fa : ℝ) * qFn (d_max - fa) else 0)
    (hcyc_ok : ∀ L_O : ℕ, 3 ≤ L_O →
      (L_O : ℝ) * tPrice lam (d_max - 2) ≤
        ((1 + α + γ) / (1 + γ)) * ((((d_max - 2) - 1) * L_O - ((d_max - 2) - 2) : ℕ) : ℝ))
    (ha_mono : ∀ w₁ w₂ : ℕ, 2 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ d_max - 2 →
      aResel d_max qFn α γ lam w₁ ≤ aResel d_max qFn α γ lam w₂)
    (h2a : aResel d_max qFn α γ lam (d_max - 2) < 2 * aResel d_max qFn α γ lam 2)
    (hLocal : ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ d_max →
      0 ≤ FResel d_max qFn α γ lam β w i o) :
    (2 - lam) * (d.Q.card : ℝ) ≤ (Fintype.card V : ℝ) := by
  let w_top : ℕ := d_max - 2
  have h1γ_pos : (0 : ℝ) < 1 + γ := by linarith
  have hcE_ge1 : (1 : ℝ) ≤ (α + γ) / (1 + γ) := by rw [one_le_div h1γ_pos]; linarith
  obtain ⟨orbits, T_orbits, horbits_bi, horbits_spec, horbits_disj, hTorb_sub_Cyc, hTorb_acyc,
      horbits_isol, hH₀_outQ, hO_glob, hO_loc⟩ := extract_top_weight_orbits_r6 d (by omega) hΔ
  let Cyc : Finset V := orbits.biUnion id
  have hCyc_eq : Cyc = (d.H.filter (fun v => d.w v = w_top)).filter
      (fun v => Relation.TransGen (D.asym.stepIn (d.H.filter (fun v => d.w v = w_top))) v v) := horbits_bi
  rw [← hCyc_eq] at hTorb_sub_Cyc hH₀_outQ
  let Src : Finset V := d.H.filter (fun v => d.w v = d_max - 1)
  let H₀ : Finset V := (d.H \ Cyc) \ Src
  let T_pre : Finset V := T_orbits ∪ Src
  let V₁ : Finset V := d.F.filter (fun v => d.w v = 1)
  have horb_disj_raw : ∀ O₁ ∈ orbits, ∀ O₂ ∈ orbits, O₁ ≠ O₂ → Disjoint O₁ O₂ := fun _ h1 _ h2 hne => horbits_disj h1 h2 hne
  have hCyc_sub_H : Cyc ⊆ d.H := Finset.biUnion_subset.mpr fun O hO => (horbits_spec O hO).1
  have hSrc_sub_H : Src ⊆ d.H := Finset.filter_subset _ d.H
  have hSrc_sub_F : Src ⊆ d.F := hSrc_sub_H.trans d.H_subset_F
  have hSrc_sub_T : Src ⊆ d.T := hSrc_sub_H.trans d.H_subset_T
  have hSrc_w : ∀ v ∈ Src, d.w v = d_max - 1 := fun v hv => (Finset.mem_filter.mp hv).2
  have hSrc_disj_Cyc : Disjoint Src Cyc := Finset.disjoint_left.mpr fun v hvS hvC => by
    rcases Finset.mem_biUnion.mp hvC with ⟨O, hO, hvO⟩
    have := hSrc_w v hvS; have := (horbits_spec O hO).2.2 v hvO; omega
  have hSrc_no_in : ∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ Src, ¬ D.adj u v := fun u huNQ v hvS huv => by
    have hdeg := hH₀_outQ v (Finset.mem_sdiff.mpr ⟨hSrc_sub_H hvS, Finset.disjoint_left.mp hSrc_disj_Cyc hvS⟩)
    have hw := hSrc_w v hvS
    have hpos : 1 ≤ D.inDegOn (Finset.univ \ d.Q) v := Finset.card_pos.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huNQ, huv⟩⟩
    omega
  have hSrc_indep : D.IsIndep Src := fun u hu v hv huv =>
    hSrc_no_in u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q (hSrc_sub_F hu)⟩) v hv huv
  have hH₀_sub_HC : H₀ ⊆ d.H \ Cyc := Finset.sdiff_subset
  have hH₀_sub_H : H₀ ⊆ d.H := hH₀_sub_HC.trans Finset.sdiff_subset
  have hH₀_sub_F : H₀ ⊆ d.F := hH₀_sub_H.trans d.H_subset_F
  have hTorb_sub_F : T_orbits ⊆ d.F := hTorb_sub_Cyc.trans (hCyc_sub_H.trans d.H_subset_F)
  have hTpre_sub_F : T_pre ⊆ d.F := Finset.union_subset hTorb_sub_F hSrc_sub_F
  have hno_into_Cyc : ∀ u ∈ Finset.univ \ d.Q, u ∉ Cyc → ∀ v ∈ Cyc, ¬ D.adj u v := fun u huNQ huNotC v hvC huv => by
    rcases Finset.mem_biUnion.mp hvC with ⟨O, hO, hvO⟩
    exact huNotC (Finset.mem_biUnion.mpr ⟨O, hO, horbits_isol O hO u huNQ v hvO huv⟩)
  have hTpre_acyc : D.asym.IsAcyclic T_pre :=
    isAcyclic_union_of_no_back_arcs D.asym hTorb_acyc (D.asym.isAcyclic_of_isIndep fun u hu v hv h => hSrc_indep u hu v hv h.1)
      (fun u huS v hvT huv => hno_into_Cyc u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q (hSrc_sub_F huS)⟩)
        (Finset.disjoint_left.mp hSrc_disj_Cyc huS) v (hTorb_sub_Cyc hvT) huv.1)
  have hH₀_w_le : ∀ v ∈ H₀, d.w v ≤ w_top := fun v hv => by
    have := hH₀_outQ v (hH₀_sub_HC hv)
    have hne : d.w v ≠ d_max - 1 := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hH₀_sub_H hv, h⟩)
    omega
  have hH₀_w_ge2 : ∀ v ∈ H₀, 2 ≤ d.w v := fun v hv => (Finset.mem_filter.mp (hH₀_sub_H hv)).2
  let a : V → ℝ := fun v => aResel d_max qFn α γ lam (d.w v)
  have ha_ge1 : ∀ v ∈ H₀, 1 ≤ a v := fun v hv => by
    have hw2r : (2 : ℝ) ≤ (d.w v : ℝ) := by exact_mod_cast hH₀_w_ge2 v hv
    have h1 : (0 : ℝ) ≤ ((α + γ) / (1 + γ) - 1) * ((d.w v : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : (0 : ℝ) ≤ b0Bonus d_max qFn γ (d.w v) := by
      dsimp only [b0Bonus]; split_ifs
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq_nn _)) h1γ_pos.le
      · exact le_rfl
    have h3 : (0 : ℝ) ≤ lam * (d.w v : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
    dsimp only [a, aResel]; linarith
  have ha_pos : ∀ v ∈ H₀, 0 < a v := fun v hv => by linarith [ha_ge1 v hv]
  have h2a_H₀ : ∀ u ∈ H₀, ∀ v ∈ H₀, ∀ z ∈ H₀, a z < a u + a v := fun u hu v hv z hz => by
    have hau := ha_mono 2 (d.w u) le_rfl (hH₀_w_ge2 u hu) (hH₀_w_le u hu)
    have hav := ha_mono 2 (d.w v) le_rfl (hH₀_w_ge2 v hv) (hH₀_w_le v hv)
    have haz := ha_mono (d.w z) w_top (hH₀_w_ge2 z hz) (hH₀_w_le z hz) le_rfl
    dsimp only [a]; linarith
  have hH₀_asym_deg : ∀ v ∈ H₀, D.asym.inDegOn d.F v + d.w v + 1 ≤ d_max := fun v hv => by
    have h1 : D.asym.inDegOn d.F v ≤ D.inDegOn (Finset.univ \ d.Q) v := Finset.card_le_card fun u hu => by
      rcases D.asym.mem_inNbrsOn.mp hu with ⟨huF, huv, _⟩
      exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q huF⟩, huv⟩
    have := hH₀_outQ v (hH₀_sub_HC hv); omega
  have hno_H₀_Tpre : ∀ u ∈ H₀, ∀ v ∈ T_pre, ¬ D.asym.adj u v := fun u hu v hv huv => by
    have huNQ : u ∈ Finset.univ \ d.Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q (hH₀_sub_F hu)⟩
    rcases Finset.mem_union.mp hv with hvT | hvS
    · exact hno_into_Cyc u huNQ (Finset.mem_sdiff.mp (hH₀_sub_HC hu)).2 v (hTorb_sub_Cyc hvT) huv.1
    · exact hSrc_no_in u huNQ v hvS huv.1
  obtain ⟨K, R₀, _, hKH₀, _, hR₀_qk, hTpre_cov, hK_cov, hEq9, hM_deg, _, _, hEq10⟩ :=
    maximum_weight_target_exchange_with_pretarget_r6 D d.F H₀ T_pre
      hH₀_sub_F hTpre_sub_F hTpre_acyc hno_H₀_Tpre d_max d.w a ha_pos ha_ge1 h2a_H₀ hH₀_asym_deg
  have hTorb_cov : T_orbits ⊆ D.closedInOn d.F R₀ := Finset.subset_union_left.trans hTpre_cov
  have hSrc_cov : Src ⊆ D.closedInOn d.F R₀ := Finset.subset_union_right.trans hTpre_cov
  obtain ⟨J, wit, hJ_sub, hwit_inj, hwit_spec, hEq3, hEq4⟩ :=
    protected_image_bound D d.hQ d.hQ_min d.hPQ d.hPA d.hpriv_inj
      (fun p hp => ⟨(d.hpriv_spec p hp).1, (d.hpriv_spec p hp).2.1⟩)
      (fun x hx => ⟨d.hex_adj x hx, d.hex_F x hx⟩) hR₀_qk
  let U₀ : Finset V := d.P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
  let Dis₀ : Finset V := d.A.filter (fun a => ∀ p ∈ d.P \ U₀, ¬ D.adj a p)
  let Bad : Finset V := Dis₀.filter (fun a => ∃ r ∈ R₀, D.adj a r)
  let Good : Finset V := Dis₀ \ Bad
  let W : Finset V := ((d.Z ∩ R₀) \ J).filter (fun r => ∃ a ∈ Good, D.adj r a)
  let g : V → V := fun x => if hx : x ∈ W then (Finset.mem_filter.mp hx).2.choose else x
  have hg_spec : ∀ x ∈ W, g x ∈ Good ∧ D.adj x (g x) := fun x hx => by
    simp only [g, hx, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2.choose_spec
  let fa (a : V) : ℕ := (W.filter (fun x => g x = a)).card
  let A_thresh : Finset V := Good.filter (fun a => d_max - 3 ≤ fa a)
  let H_samp : Finset V := H₀.filter (fun v => d_max - 4 ≤ d.w v)
  let Usamp : Finset V := A_thresh ∪ H_samp
  have hsum_fa : ∑ a ∈ Good, fa a = W.card := by
    have hpart : Good.biUnion (fun a => W.filter (fun x => g x = a)) = W := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hxW, _⟩ => hxW, fun hxW => ⟨g x, (hg_spec x hxW).1, hxW, rfl⟩⟩
    have hd' : Set.PairwiseDisjoint (↑Good : Set V) (fun a => W.filter (fun x => g x = a)) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [fa]; rw [← Finset.card_biUnion hd', hpart]
  have hW_disj_Usamp : Disjoint W Usamp := Finset.disjoint_left.mpr fun x hxW hxU => by
    have hxZ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).1).1
    rcases Finset.mem_union.mp hxU with hxA | hxH
    · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).1).1).1).2 with ⟨q, hq, hxq⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxZ).1).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hq, hxq⟩))
    · exact (Finset.mem_sdiff.mp hxZ).2 (d.H_subset_T (hH₀_sub_H (Finset.mem_filter.mp hxH).1))
  have hUsamp_disj_Q : Disjoint Usamp d.Q := Finset.disjoint_left.mpr fun u huU huQ => by
    rcases Finset.mem_union.mp huU with huA | huH
    · exact Finset.disjoint_left.mp d.disjoint_Q_A huQ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA).1).1).1
    · exact Finset.disjoint_left.mp d.disjoint_F_Q (hH₀_sub_F (Finset.mem_filter.mp huH).1) huQ
  have hUsamp_disj_Cyc : Disjoint Usamp Cyc := Finset.disjoint_left.mpr fun u huU huC => by
    rcases Finset.mem_union.mp huU with huA | huH
    · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA).1).1).1).2 with ⟨q, hq, huq⟩
      exact (Finset.mem_sdiff.mp (d.H_subset_F (hCyc_sub_H huC))).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hq, huq⟩))
    · exact (Finset.mem_sdiff.mp (hH₀_sub_HC (Finset.mem_filter.mp huH).1)).2 huC
  have hUsamp_in_A : ∀ a ∈ A_thresh, D.inDegOn Usamp a + fa a ≤ d_max := fun a haA => by
    have hsub : D.inNbrsOn Usamp a ∪ W.filter (fun x => g x = a) ⊆ D.inNbrs a := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp h1).2⟩
      · rcases Finset.mem_filter.mp h2 with ⟨huW, rfl⟩; exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (hg_spec u huW).2⟩
    have hd' : Disjoint (D.inNbrsOn Usamp a) (W.filter (fun x => g x = a)) :=
      Finset.disjoint_left.mpr fun u h1 h2 => Finset.disjoint_left.mp hW_disj_Usamp (Finset.mem_filter.mp h2).1 (D.mem_inNbrsOn.mp h1).1
    have hle := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hd'] at hle
    have hΔa := hΔ a; unfold HoleRotation.Digraph.inDeg at hΔa; unfold HoleRotation.Digraph.inDegOn at hΔa ⊢
    unfold HoleRotation.Digraph.inNbrs at hle; dsimp only [fa]; omega
  have hUsamp_in_H : ∀ v ∈ H_samp, D.inDegOn Usamp v + d.w v + 1 ≤ d_max := fun v hv => by
    have h1 := D.inDegOn_mono (fun u hu => Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q hu⟩) v
    have h2 := hH₀_outQ v (hH₀_sub_HC (Finset.mem_filter.mp hv).1); omega
  have hUsamp_in3 : ∀ u ∈ Usamp, D.inDegOn Usamp u ≤ 3 := fun u hu => by
    rcases Finset.mem_union.mp hu with huA | huH
    · have := hUsamp_in_A u huA; have : d_max - 3 ≤ fa u := (Finset.mem_filter.mp huA).2; omega
    · have := hUsamp_in_H u huH; have : d_max - 4 ≤ d.w u := (Finset.mem_filter.mp huH).2; omega
  obtain ⟨μ, hμ_prob, hμ_cov⟩ := hq_kp Usamp hUsamp_in3
  let KP : Finset (Finset V) := Usamp.powerset.filter D.IsKernelPerfect
  have hK_Tpre_kp : ∀ S ∈ KP, D.IsKernelPerfect (S ∪ T_pre) := fun S hS => by
    have hS_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hST_kp : D.IsKernelPerfect (S ∪ T_orbits) :=
      TotalBipartite.isKernelPerfect_union_of_no_arcs_into D (Finset.mem_filter.mp hS).2
        (D.Richardson_asym_dag_kp T_orbits hTorb_acyc) fun u huS v hvT huv =>
          hno_into_Cyc u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q (hS_sub huS)⟩)
            (Finset.disjoint_left.mp hUsamp_disj_Cyc (hS_sub huS)) v (hTorb_sub_Cyc hvT) huv
    have hSrc_kp : D.IsKernelPerfect Src := by
      simpa using TotalBipartite.isKernelPerfect_of_bipartite D hSrc_indep (fun _ h => False.elim (Finset.notMem_empty _ h))
    rw [show S ∪ T_pre = (S ∪ T_orbits) ∪ Src by ext x; simp only [T_pre, Finset.mem_union]; tauto]
    refine TotalBipartite.isKernelPerfect_union_of_no_arcs_into D hST_kp hSrc_kp fun u hu v hvS huv => ?_
    have huNQ : u ∈ Finset.univ \ d.Q := by
      rcases Finset.mem_union.mp hu with huS | huT
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q (hS_sub huS)⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q (hTorb_sub_F huT)⟩
    exact hSrc_no_in u huNQ v hvS huv
  let Qs (S : Finset V) : Finset V :=
    if hS : S ∈ KP then (target_lemma_global_kp D (S ∪ T_pre) (hK_Tpre_kp S hS)).choose else d.Q
  have hQs_spec : ∀ S ∈ KP, D.IsQuasiKernel 2 (Qs S) ∧ S ∪ T_pre ⊆ D.closedIn (Qs S) ∧
      Disjoint (Qs S) (D.inNbrsSet (S ∪ T_pre) \ (S ∪ T_pre)) := fun S hS => by
    simp only [Qs, hS, ↓reduceDIte]; exact (target_lemma_global_kp D (S ∪ T_pre) (hK_Tpre_kp S hS)).choose_spec
  let Jp (U : Finset V) : Finset V := J.filter (fun x => wit x ∈ U)
  have hV₁_sub_T : V₁ ⊆ d.T := fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩
  have hH₀_sub_T : H₀ ⊆ d.T := hH₀_sub_H.trans d.H_subset_T
  have hCyc_sub_T : Cyc ⊆ d.T := hCyc_sub_H.trans d.H_subset_T
  have hd_V₁_H : Disjoint V₁ d.H := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_V₁_H₀ : Disjoint V₁ H₀ := hd_V₁_H.mono_right hH₀_sub_H
  have hd_V₁H₀_Cyc : Disjoint (V₁ ∪ H₀) Cyc := Finset.disjoint_union_left.mpr
    ⟨hd_V₁_H.mono_right hCyc_sub_H, Finset.disjoint_left.mpr fun v hvH₀ hvC => (Finset.mem_sdiff.mp (hH₀_sub_HC hvH₀)).2 hvC⟩
  have hd_V₁H₀Cyc_Src : Disjoint (V₁ ∪ H₀ ∪ Cyc) Src := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hd_V₁_H.mono_right hSrc_sub_H, Finset.disjoint_sdiff.symm⟩, hSrc_disj_Cyc.symm⟩
  have hT_eq : d.T = V₁ ∪ H₀ ∪ Cyc ∪ Src := by
    ext v; simp only [Finset.mem_union]
    constructor
    · intro hvT; have hvF := (Finset.mem_filter.mp hvT).1; have hw1 := (Finset.mem_filter.mp hvT).2
      by_cases hw2 : 2 ≤ d.w v
      · have hvH : v ∈ d.H := Finset.mem_filter.mpr ⟨hvF, hw2⟩
        by_cases hvS : v ∈ Src
        · exact Or.inr hvS
        · by_cases hvC : v ∈ Cyc
          · exact Or.inl (Or.inr hvC)
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvH, hvC⟩, hvS⟩)))
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hvF, by omega⟩)))
    · rintro (((h1 | h2) | h3) | h4)
      · exact hV₁_sub_T h1
      · exact hH₀_sub_T h2
      · exact hCyc_sub_T h3
      · exact hSrc_sub_T h4
  have hJp_le : ∀ U : Finset V, (Jp U).card + (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card ≤ (U ∩ D.inNbrsOnSet d.F R₀).card := fun U => by
    have hsub : (Jp U).image wit ⊆ (U ∩ D.inNbrsOnSet d.F R₀) \ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)) := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxJ, hwxU⟩
      rcases Finset.mem_sdiff.mp (hwit_spec x hxJ).1 with ⟨hwI, hwNotIT⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwxU, (Finset.mem_inter.mp hwI).2⟩,
        fun h => hwNotIT (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwI).1, (Finset.mem_inter.mp h).2⟩)⟩
    have hmono : U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) ⊆ U ∩ D.inNbrsOnSet d.F R₀ :=
      Finset.inter_subset_inter_left fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzF, r, hr, hzr⟩
        exact Finset.mem_filter.mpr ⟨hzF, r, (Finset.mem_inter.mp hr).1, hzr⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (hwit_inj.mono (Finset.filter_subset _ J)), Finset.card_sdiff_of_subset hmono] at hle
    have := Finset.card_le_card hmono; dsimp only [Jp]; omega
  have hperS : ∀ S ∈ KP,
      ((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) +
      ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
      (((d_max - 2) * Src.card : ℕ) : ℝ) +
      ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
      ((W.filter (fun x => g x ∈ S)).card : ℝ) ≤ (d.y : ℝ) := by
    intro S hS
    obtain ⟨hQs_qk, hQs_cov, hQs_ext⟩ := hQs_spec S hS
    have htrim := d.global_trim hQs_qk
    have hSrc_E : ∑ v ∈ Src ∩ D.closedIn (Qs S), (d.w v - 1) = (d_max - 2) * Src.card := by
      rw [Finset.inter_eq_left.mpr ((Finset.subset_union_right.trans Finset.subset_union_right).trans hQs_cov),
        Finset.sum_congr rfl fun v hv => (show d.w v - 1 = d_max - 2 by rw [hSrc_w v hv]; omega),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hE_split : ∑ v ∈ d.T ∩ D.closedIn (Qs S), (d.w v - 1) =
        (∑ v ∈ H₀ ∩ D.closedIn (Qs S), (d.w v - 1)) +
        (∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedIn (Qs S), (d.w v - 1)) + (d_max - 2) * Src.card := by
      have hV₁_z : ∑ v ∈ V₁ ∩ D.closedIn (Qs S), (d.w v - 1) = 0 :=
        Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
      have h1 : d.T ∩ D.closedIn (Qs S) = (V₁ ∩ D.closedIn (Qs S)) ∪ (H₀ ∩ D.closedIn (Qs S)) ∪ (Cyc ∩ D.closedIn (Qs S)) ∪ (Src ∩ D.closedIn (Qs S)) := by
        rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
      have hbi : Cyc ∩ D.closedIn (Qs S) = orbits.biUnion (fun O => O ∩ D.closedIn (Qs S)) := by
        ext z; simp only [Cyc, Finset.mem_inter, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨O, hO, hzO⟩, hzS⟩ => ⟨O, hO, hzO, hzS⟩, fun ⟨O, hO, hzO, hzS⟩ => ⟨⟨O, hO, hzO⟩, hzS⟩⟩
      rw [h1, Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀Cyc_Src.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (hd_V₁_H₀.mono Finset.inter_subset_left Finset.inter_subset_left),
        hV₁_z, zero_add, hSrc_E, hbi,
        Finset.sum_biUnion fun O₁ hO₁ O₂ hO₂ hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (horb_disj_raw O₁ hO₁ O₂ hO₂ hne)]
    have hτ_split : (d.T ∩ D.inNbrsSet (Qs S)).card =
        (V₁ ∩ D.inNbrsSet (Qs S)).card + (H₀ ∩ D.inNbrsSet (Qs S)).card +
        (∑ O ∈ orbits, (O ∩ D.inNbrsSet (Qs S)).card) + (Src ∩ D.inNbrsSet (Qs S)).card := by
      have h1 : d.T ∩ D.inNbrsSet (Qs S) = (V₁ ∩ D.inNbrsSet (Qs S)) ∪ (H₀ ∩ D.inNbrsSet (Qs S)) ∪ (Cyc ∩ D.inNbrsSet (Qs S)) ∪ (Src ∩ D.inNbrsSet (Qs S)) := by
        rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
      have hbi : Cyc ∩ D.inNbrsSet (Qs S) = orbits.biUnion (fun O => O ∩ D.inNbrsSet (Qs S)) := by
        ext z; simp only [Cyc, Finset.mem_inter, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨O, hO, hzO⟩, hzS⟩ => ⟨O, hO, hzO, hzS⟩, fun ⟨O, hO, hzO, hzS⟩ => ⟨⟨O, hO, hzO⟩, hzS⟩⟩
      rw [h1, Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀Cyc_Src.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (hd_V₁_H₀.mono Finset.inter_subset_left Finset.inter_subset_left),
        hbi, Finset.card_biUnion fun O₁ hO₁ O₂ hO₂ hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (horb_disj_raw O₁ hO₁ O₂ hO₂ hne)]
    have hHsamp_le : ∑ v ∈ S ∩ H_samp, (d.w v - 1) ≤ ∑ v ∈ H₀ ∩ D.closedIn (Qs S), (d.w v - 1) :=
      Finset.sum_le_sum_of_subset fun v hv => Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).1, hQs_cov (Finset.mem_union_left _ (Finset.mem_inter.mp hv).1)⟩
    have hO_sum_le : ∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) ≤
        (∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedIn (Qs S), (d.w v - 1)) + ∑ O ∈ orbits, (O ∩ D.inNbrsSet (Qs S)).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun O hO => hO_glob O hO (Qs S) hQs_qk.2.1 ((Finset.subset_union_left.trans Finset.subset_union_right).trans hQs_cov)
    have hJW_le : (Jp H₀).card + (Jp V₁).card + (W.filter (fun x => g x ∈ S)).card ≤
        (H₀ ∩ D.inNbrsSet (Qs S)).card + (V₁ ∩ D.inNbrsSet (Qs S)).card + (d.Z \ Qs S).card := by
      have hJH_Q : (Jp H₀ ∩ Qs S).card ≤ (H₀ ∩ D.inNbrsSet (Qs S)).card := by
        rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
        exact Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          rcases Finset.mem_inter.mp hx with ⟨hxJ, hxQ⟩; rcases Finset.mem_filter.mp hxJ with ⟨hxJ', hwx⟩
          exact Finset.mem_inter.mpr ⟨hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, (hwit_spec x hxJ').2⟩⟩⟩
      have hJV_Q : (Jp V₁ ∩ Qs S).card ≤ (V₁ ∩ D.inNbrsSet (Qs S)).card := by
        rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
        exact Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          rcases Finset.mem_inter.mp hx with ⟨hxJ, hxQ⟩; rcases Finset.mem_filter.mp hxJ with ⟨hxJ', hwx⟩
          exact Finset.mem_inter.mpr ⟨hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, (hwit_spec x hxJ').2⟩⟩⟩
      have hW_not_Q : W.filter (fun x => g x ∈ S) ⊆ d.Z \ Qs S := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxW, hgxS⟩
        have hxZ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).1).1
        refine Finset.mem_sdiff.mpr ⟨hxZ, fun hxQ => Finset.disjoint_left.mp hQs_ext hxQ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨g x, Finset.mem_union_left _ hgxS, (hg_spec x hxW).2⟩⟩, fun hm => ?_⟩)⟩
        rcases Finset.mem_union.mp hm with hxS | hxP
        · exact Finset.disjoint_left.mp hW_disj_Usamp hxW ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hxS)
        · rcases Finset.mem_union.mp hxP with hxT | hxSrc
          · exact (Finset.mem_sdiff.mp hxZ).2 (hCyc_sub_T (hTorb_sub_Cyc hxT))
          · exact (Finset.mem_sdiff.mp hxZ).2 (hSrc_sub_T hxSrc)
      have hZ_sub : (Jp H₀ \ Qs S) ∪ (Jp V₁ \ Qs S) ∪ W.filter (fun x => g x ∈ S) ⊆ d.Z \ Qs S :=
        Finset.union_subset (Finset.union_subset
          (Finset.sdiff_subset_sdiff ((Finset.filter_subset _ J).trans (hJ_sub.trans Finset.inter_subset_right)) Finset.Subset.rfl)
          (Finset.sdiff_subset_sdiff ((Finset.filter_subset _ J).trans (hJ_sub.trans Finset.inter_subset_right)) Finset.Subset.rfl)) hW_not_Q
      have hd_HV : Disjoint (Jp H₀ \ Qs S) (Jp V₁ \ Qs S) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hd_V₁_H₀ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have hd_JW : Disjoint ((Jp H₀ \ Qs S) ∪ (Jp V₁ \ Qs S)) (W.filter (fun x => g x ∈ S)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have hxNotJ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
          rcases Finset.mem_union.mp h1 with hH | hV
          · exact hxNotJ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH).1).1
          · exact hxNotJ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hV).1).1
      have hZ_le := Finset.card_le_card hZ_sub
      rw [Finset.card_union_of_disjoint hd_JW, Finset.card_union_of_disjoint hd_HV] at hZ_le
      have := Finset.card_sdiff_add_card_inter (Jp H₀) (Qs S); have := Finset.card_sdiff_add_card_inter (Jp V₁) (Qs S); omega
    have hnat : (∑ v ∈ S ∩ H_samp, (d.w v - 1)) + (∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2))) +
        (d_max - 2) * Src.card + (Jp H₀).card + (Jp V₁).card + (W.filter (fun x => g x ∈ S)).card ≤ d.y := by omega
    exact_mod_cast hnat
  let prob (u : V) : ℝ := ∑ S ∈ KP, if u ∈ S then μ S else 0
  have havg_y : (∑ v ∈ H_samp, ((d.w v - 1 : ℕ) : ℝ) * prob v) +
      ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
      (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
      (∑ a ∈ A_thresh, (fa a : ℝ) * prob a) ≤ (d.y : ℝ) := by
    have h1 : ∑ S ∈ KP, μ S * (((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) +
        ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
        (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
        ((W.filter (fun x => g x ∈ S)).card : ℝ)) ≤ (d.y : ℝ) := by
      calc _ ≤ ∑ S ∈ KP, μ S * (d.y : ℝ) := Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hperS S hS) (hμ_prob.1 S hS)
        _ = (d.y : ℝ) := by rw [← Finset.sum_mul, hμ_prob.2.2, one_mul]
    have hswap_H : ∑ S ∈ KP, μ S * ((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) =
        ∑ v ∈ H_samp, ((d.w v - 1 : ℕ) : ℝ) * prob v := by
      have hterm : ∀ S ∈ KP, μ S * ((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) =
          ∑ v ∈ H_samp, if v ∈ S then ((d.w v - 1 : ℕ) : ℝ) * μ S else 0 := fun S _ => by
        rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter]
        rw [show H_samp.filter (fun v => v ∈ S) = S ∩ H_samp by ext v; simp [and_comm]]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [prob]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    have hswap_W : ∑ a ∈ A_thresh, (fa a : ℝ) * prob a ≤ ∑ S ∈ KP, μ S * ((W.filter (fun x => g x ∈ S)).card : ℝ) := by
      have hle_S : ∀ S ∈ KP, (∑ a ∈ A_thresh, if a ∈ S then (fa a : ℝ) else 0) ≤ ((W.filter (fun x => g x ∈ S)).card : ℝ) := fun S _ => by
        have hsub : (A_thresh.filter (fun a => a ∈ S)).biUnion (fun a => W.filter (fun x => g x = a)) ⊆ W.filter (fun x => g x ∈ S) := fun x hx => by
          rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩; rcases Finset.mem_filter.mp hxa with ⟨hxW, rfl⟩
          exact Finset.mem_filter.mpr ⟨hxW, (Finset.mem_filter.mp ha).2⟩
        have hd' : Set.PairwiseDisjoint (↑(A_thresh.filter (fun a => a ∈ S)) : Set V) (fun a => W.filter (fun x => g x = a)) :=
          fun _ _ _ _ hne => Finset.disjoint_left.mpr fun x h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hc := Finset.card_le_card hsub; rw [Finset.card_biUnion hd'] at hc; rw [← Finset.sum_filter]; exact_mod_cast hc
      calc ∑ a ∈ A_thresh, (fa a : ℝ) * prob a
          = ∑ S ∈ KP, μ S * (∑ a ∈ A_thresh, if a ∈ S then (fa a : ℝ) else 0) := by
            have h1' : ∀ S ∈ KP, μ S * (∑ a ∈ A_thresh, if a ∈ S then (fa a : ℝ) else 0) =
                ∑ a ∈ A_thresh, if a ∈ S then (fa a : ℝ) * μ S else 0 := fun S _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h1', Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [prob]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
        _ ≤ _ := Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hle_S S hS) (hμ_prob.1 S hS)
    have hconst : ∑ S ∈ KP, μ S * (((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
          (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ)) =
        ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
          (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) := by
      rw [← Finset.sum_mul, hμ_prob.2.2, one_mul]
    have hsplit : ∑ S ∈ KP, μ S * (((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) +
        ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
        (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
        ((W.filter (fun x => g x ∈ S)).card : ℝ)) =
        (∑ S ∈ KP, μ S * ((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ)) +
        (∑ S ∈ KP, μ S * (((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
          (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ))) +
        (∑ S ∈ KP, μ S * ((W.filter (fun x => g x ∈ S)).card : ℝ)) := by
      simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by ring
    rw [hsplit, hswap_H, hconst] at h1; linarith only [h1, hswap_W]
  have hGood_tang : α * (W.card : ℝ) - γ * (Good.card : ℝ) ≤ ∑ a ∈ A_thresh, (fa a : ℝ) * prob a := by
    have hpt : ∀ a ∈ Good, α * (fa a : ℝ) - γ ≤ if a ∈ A_thresh then (fa a : ℝ) * prob a else 0 := fun a haGood => by
      have hfa_le : fa a ≤ d_max := (Finset.card_le_card fun x hx =>
        D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸ (hg_spec x (Finset.mem_filter.mp hx).1).2⟩).trans (hΔ a)
      have ht := htang (fa a) hfa_le
      by_cases haT : a ∈ A_thresh
      · have hge : d_max - 3 ≤ fa a := (Finset.mem_filter.mp haT).2
        simp only [haT, ↓reduceIte]; simp only [hge, ↓reduceIte] at ht
        have hp : qFn (d_max - fa a) ≤ prob a := (hq_anti (by have := hUsamp_in_A a haT; omega)).trans (hμ_cov a (Finset.mem_union_left _ haT))
        have := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (fa a)); linarith
      · have hlt : ¬ d_max - 3 ≤ fa a := fun h => haT (Finset.mem_filter.mpr ⟨haGood, h⟩)
        simp only [haT, ↓reduceIte]; simp only [hlt, ↓reduceIte] at ht; exact ht
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.sum_filter, show Good.filter (fun a => a ∈ A_thresh) = A_thresh by
      ext a; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => (Finset.mem_filter.mp h).1] at hsum
    have hLHS : ∑ a ∈ Good, (α * (fa a : ℝ) - γ) = α * (W.card : ℝ) - γ * (Good.card : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum_fa, Finset.sum_const, nsmul_eq_mul, mul_comm (Good.card : ℝ)]
    linarith only [hsum, hLHS]
  have hH_bonus_low : (1 + γ) * ∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v) ≤ ∑ v ∈ H_samp, ((d.w v - 1 : ℕ) : ℝ) * prob v := by
    have hrew : (1 + γ) * ∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v) = ∑ v ∈ H_samp, ((d.w v - 1 : ℕ) : ℝ) * qFn (d_max - 1 - d.w v) := by
      rw [Finset.mul_sum]
      trans (∑ v ∈ H₀, if d_max - 4 ≤ d.w v then ((d.w v - 1 : ℕ) : ℝ) * qFn (d_max - 1 - d.w v) else 0)
      · refine Finset.sum_congr rfl fun v _ => ?_; dsimp only [b0Bonus]; split_ifs
        · rw [mul_div_cancel₀ _ h1γ_pos.ne']
        · ring
      · rw [← Finset.sum_filter]
    rw [hrew]
    exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
      ((hq_anti (by have := hUsamp_in_H v hv; omega)).trans (hμ_cov v (Finset.mem_union_right _ hv))) (Nat.cast_nonneg _)
  have hGood_card : Good.card + Bad.card = Dis₀.card := by
    have h := Finset.card_sdiff_add_card_inter Dis₀ Bad; rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ Dis₀)] at h; exact h
  have hJ_split : J.card = (Jp V₁).card + (Jp H₀).card + (∑ O ∈ orbits, (Jp O).card) + (Jp Src).card := by
    have hJ_eq : J = Jp V₁ ∪ Jp H₀ ∪ Jp Cyc ∪ Jp Src := by
      ext x; simp only [Jp, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hxJ; have hwxT : wit x ∈ d.T := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hwit_spec x hxJ).1).1).1
        rw [hT_eq] at hwxT
        rcases Finset.mem_union.mp hwxT with h123 | h4
        · rcases Finset.mem_union.mp h123 with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Or.inl (Or.inl (Or.inl ⟨hxJ, h1⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hxJ, h2⟩))
          · exact Or.inl (Or.inr ⟨hxJ, h3⟩)
        · exact Or.inr ⟨hxJ, h4⟩
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint (Jp V₁) (Jp H₀) := Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hd_V₁_H₀ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (Jp V₁ ∪ Jp H₀) (Jp Cyc) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with hV | hH
      · exact Finset.disjoint_left.mp hd_V₁H₀_Cyc (Finset.mem_union_left _ (Finset.mem_filter.mp hV).2) (Finset.mem_filter.mp h2).2
      · exact Finset.disjoint_left.mp hd_V₁H₀_Cyc (Finset.mem_union_right _ (Finset.mem_filter.mp hH).2) (Finset.mem_filter.mp h2).2
    have hd3 : Disjoint (Jp V₁ ∪ Jp H₀ ∪ Jp Cyc) (Jp Src) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with h12 | hC
      · rcases Finset.mem_union.mp h12 with hV | hH
        · exact Finset.disjoint_left.mp hd_V₁H₀Cyc_Src (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hV).2)) (Finset.mem_filter.mp h2).2
        · exact Finset.disjoint_left.mp hd_V₁H₀Cyc_Src (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hH).2)) (Finset.mem_filter.mp h2).2
      · exact Finset.disjoint_left.mp hd_V₁H₀Cyc_Src (Finset.mem_union_right _ (Finset.mem_filter.mp hC).2) (Finset.mem_filter.mp h2).2
    have hbi : Jp Cyc = orbits.biUnion Jp := by
      ext x; simp only [Jp, Cyc, Finset.mem_filter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨hxJ, O, hO, hwx⟩ => ⟨O, hO, hxJ, hwx⟩, fun ⟨O, hO, hxJ, hwx⟩ => ⟨hxJ, O, hO, hwx⟩⟩
    rw [hJ_eq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hbi]
    rw [Finset.card_biUnion (s := orbits) (t := Jp) fun O₁ hO₁ O₂ hO₂ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp (horb_disj_raw O₁ hO₁ O₂ hO₂ hne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2]
  have hE_split : d.E R₀ = (∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1)) +
      (∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1)) + (d_max - 2) * Src.card := by
    have hV₁_z : ∑ v ∈ V₁ ∩ D.closedInOn d.F R₀, (d.w v - 1) = 0 :=
      Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
    have hSrc_E : ∑ v ∈ Src ∩ D.closedInOn d.F R₀, (d.w v - 1) = (d_max - 2) * Src.card := by
      rw [Finset.inter_eq_left.mpr hSrc_cov, Finset.sum_congr rfl fun v hv => (show d.w v - 1 = d_max - 2 by rw [hSrc_w v hv]; omega),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h1 : d.D₀ R₀ = (V₁ ∩ D.closedInOn d.F R₀) ∪ (H₀ ∩ D.closedInOn d.F R₀) ∪ (Cyc ∩ D.closedInOn d.F R₀) ∪ (Src ∩ D.closedInOn d.F R₀) := by
      dsimp only [MinQKDecomp.D₀]; rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
    have hbi : Cyc ∩ D.closedInOn d.F R₀ = orbits.biUnion (fun O => O ∩ D.closedInOn d.F R₀) := by
      ext z; simp only [Cyc, Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨O, hO, hzO⟩, hzR⟩ => ⟨O, hO, hzO, hzR⟩, fun ⟨O, hO, hzO, hzR⟩ => ⟨⟨O, hO, hzO⟩, hzR⟩⟩
    dsimp only [MinQKDecomp.E]
    rw [h1, Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀Cyc_Src.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.sum_union (hd_V₁_H₀.mono Finset.inter_subset_left Finset.inter_subset_left),
      hV₁_z, zero_add, hSrc_E, hbi,
      Finset.sum_biUnion fun O₁ hO₁ O₂ hO₂ hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (horb_disj_raw O₁ hO₁ O₂ hO₂ hne)]
  have hτ_split : d.τ R₀ = (V₁ ∩ D.inNbrsOnSet d.F R₀).card + (H₀ ∩ D.inNbrsOnSet d.F R₀).card +
      (∑ O ∈ orbits, (O ∩ D.inNbrsOnSet d.F R₀).card) + (Src ∩ D.inNbrsOnSet d.F R₀).card := by
    have h1 : d.T ∩ D.inNbrsOnSet d.F R₀ = (V₁ ∩ D.inNbrsOnSet d.F R₀) ∪ (H₀ ∩ D.inNbrsOnSet d.F R₀) ∪ (Cyc ∩ D.inNbrsOnSet d.F R₀) ∪ (Src ∩ D.inNbrsOnSet d.F R₀) := by
      rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
    have hbi : Cyc ∩ D.inNbrsOnSet d.F R₀ = orbits.biUnion (fun O => O ∩ D.inNbrsOnSet d.F R₀) := by
      ext z; simp only [Cyc, Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨O, hO, hzO⟩, hzR⟩ => ⟨O, hO, hzO, hzR⟩, fun ⟨O, hO, hzO, hzR⟩ => ⟨⟨O, hO, hzO⟩, hzR⟩⟩
    dsimp only [MinQKDecomp.τ]
    rw [h1, Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀Cyc_Src.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_union_of_disjoint (hd_V₁_H₀.mono Finset.inter_subset_left Finset.inter_subset_left),
      hbi, Finset.card_biUnion fun O₁ hO₁ O₂ hO₂ hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (horb_disj_raw O₁ hO₁ O₂ hO₂ hne)]
  have hO_comb : ∀ O ∈ orbits,
      (1 + α + γ) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) ≤
        (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) +
        (α + γ) * (((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) -
        α * ((Jp O).card : ℝ) := fun O hO => by
    obtain ⟨hEO_ge, hcases⟩ := hO_loc O hO R₀ hR₀_qk.1 hR₀_qk.2.1 hTorb_cov
    have hJpO := hJp_le O; have hO3 := (horbits_spec O hO).2.1; have hOw := (horbits_spec O hO).2.2
    have hmul : (w_top - 1) * O.card = (w_top - 1) * (O.card - 1) + (w_top - 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ O.card)]
    have hsub_nat : (w_top - 1) * O.card - (w_top - 2) = (w_top - 1) * (O.card - 1) + 1 := by omega
    have hτ_nn : (0 : ℝ) ≤ ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := Nat.cast_nonneg _
    rcases hcases with hfull | ⟨hτ1, hσ1⟩
    · have hE_eq : ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) = (w_top - 1) * O.card := by
        rw [Finset.inter_eq_left.mpr hfull, Finset.sum_congr rfl fun v hv => by rw [hOw v hv], Finset.sum_const, smul_eq_mul, mul_comm]
      have hle_E : (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) ≤ ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by
        rw [hE_eq]; exact_mod_cast Nat.sub_le _ _
      have hJp_le_τ : ((Jp O).card : ℝ) ≤ ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by exact_mod_cast (by omega : (Jp O).card ≤ (O ∩ D.inNbrsOnSet d.F R₀).card)
      nlinarith only [hle_E, hJp_le_τ, hτ_nn, hα1, hαγ]
    · by_cases hτ_eq1 : (O ∩ D.inNbrsOnSet d.F R₀).card = 1
      · have hσ_pos := hσ1 hτ_eq1; have hJp0 : (Jp O).card = 0 := by omega
        have hE_r : (((w_top - 1) * (O.card - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hEO_ge
        have hsub_r : (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) = (((w_top - 1) * (O.card - 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hsub_nat
        rw [hτ_eq1, hJp0, hsub_r, Nat.cast_one, Nat.cast_zero]; nlinarith only [hE_r, hα1, hαγ]
      · have hτ2 : (2 : ℝ) ≤ ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by exact_mod_cast (by omega : 2 ≤ (O ∩ D.inNbrsOnSet d.F R₀).card)
        have hJp_le_τ : ((Jp O).card : ℝ) ≤ ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by exact_mod_cast (by omega : (Jp O).card ≤ (O ∩ D.inNbrsOnSet d.F R₀).card)
        have hE_r : (((w_top - 1) * (O.card - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hEO_ge
        have hsub_r : (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) = (((w_top - 1) * (O.card - 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hsub_nat
        rw [hsub_r]; nlinarith only [hE_r, hτ2, hJp_le_τ, hα1, hαγ]
  have hBudget :
      (∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
      ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) +
      ((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
      ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v)) ≤ (d.y : ℝ) := by
    have hEq3_r : (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) + (Dis₀.card : ℝ) + ((d.Z \ R₀).card : ℝ) ≤ (d.y : ℝ) := by exact_mod_cast hEq3
    have hEq4_r : (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) ≤ (J.card : ℝ) + ((d.Z \ R₀).card : ℝ) + (Bad.card : ℝ) + (W.card : ℝ) := by exact_mod_cast hEq4
    have hG_r : (Good.card : ℝ) + (Bad.card : ℝ) = (Dis₀.card : ℝ) := by exact_mod_cast hGood_card
    have hcomb_raw : (1 + γ) * (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v)) +
        ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) + (((d_max - 2) * Src.card : ℕ) : ℝ) +
        ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) + (α + γ) * ((d.E R₀ : ℝ) + (d.τ R₀ : ℝ)) - α * (J.card : ℝ) ≤ (1 + γ) * (d.y : ℝ) := by
      have hz_nn : (0 : ℝ) ≤ ((d.Z \ R₀).card : ℝ) := Nat.cast_nonneg _
      have hb_nn : (0 : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [havg_y, hGood_tang, hH_bonus_low, hEq3_r, hEq4_r, hG_r, hα1, hαγ, hz_nn, hb_nn]
    have hEr : (d.E R₀ : ℝ) = ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
        (∑ O ∈ orbits, ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) + (((d_max - 2) * Src.card : ℕ) : ℝ) := by
      rw [hE_split]; simp only [Nat.cast_add, Nat.cast_sum]
    have hτr : (d.τ R₀ : ℝ) = ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) +
        (∑ O ∈ orbits, ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) + ((Src ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
      rw [hτ_split]; simp only [Nat.cast_add, Nat.cast_sum]
    have hJr : (J.card : ℝ) = ((Jp V₁).card : ℝ) + ((Jp H₀).card : ℝ) +
        (∑ O ∈ orbits, ((Jp O).card : ℝ)) + ((Jp Src).card : ℝ) := by rw [hJ_split]; simp only [Nat.cast_add, Nat.cast_sum]
    have hJpH_le : ((Jp H₀).card : ℝ) ≤ ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by have := hJp_le H₀; exact_mod_cast (by omega : (Jp H₀).card ≤ (H₀ ∩ D.inNbrsOnSet d.F R₀).card)
    have hJpV_le : ((Jp V₁).card : ℝ) ≤ ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by have := hJp_le V₁; exact_mod_cast (by omega : (Jp V₁).card ≤ (V₁ ∩ D.inNbrsOnSet d.F R₀).card)
    have hJpS_le : ((Jp Src).card : ℝ) ≤ ((Src ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by have := hJp_le Src; exact_mod_cast (by omega : (Jp Src).card ≤ (Src ∩ D.inNbrsOnSet d.F R₀).card)
    have hO_tot : ∑ O ∈ orbits, (1 + α + γ) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) ≤
        ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
        (α + γ) * ((∑ O ∈ orbits, ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) +
          (∑ O ∈ orbits, ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ))) - α * (∑ O ∈ orbits, ((Jp O).card : ℝ)) := by
      have hsum := Finset.sum_le_sum hO_comb
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      rw [← Finset.mul_sum, Nat.cast_sum]
      linarith only [hsum]
    have hV₁_nn : (0 : ℝ) ≤ ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := Nat.cast_nonneg _
    have hSrc_τ_nn : (0 : ℝ) ≤ ((Src ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := Nat.cast_nonneg _
    have hscaled : (1 + γ) * ((∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
         ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) +
         ((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
         ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v))) ≤ (1 + γ) * (d.y : ℝ) := by
      have hmul_O : (1 + γ) * ∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) =
          ∑ O ∈ orbits, (1 + α + γ) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun O _ => by rw [← mul_assoc, mul_div_cancel₀ _ h1γ_pos.ne']
      have hmul_S : (1 + γ) * (((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ)) =
          (1 + α + γ) * (((d_max - 2) * Src.card : ℕ) : ℝ) := by rw [← mul_assoc, mul_div_cancel₀ _ h1γ_pos.ne']
      have hmul_E : (1 + γ) * (((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) =
          (α + γ) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by rw [← mul_assoc, mul_div_cancel₀ _ h1γ_pos.ne']
      have hdist : (1 + γ) * ((∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
           ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) +
           ((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
           ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v))) =
          (∑ O ∈ orbits, (1 + α + γ) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
          (1 + α + γ) * (((d_max - 2) * Src.card : ℕ) : ℝ) +
          (α + γ) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
          (1 + γ) * ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + (1 + γ) * (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v)) := by
        rw [mul_add, mul_add, mul_add, mul_add, hmul_O, hmul_S, hmul_E]
      rw [hdist]; rw [hEr, hτr, hJr] at hcomb_raw
      nlinarith only [hcomb_raw, hO_tot, hJpH_le, hJpV_le, hJpS_le, hα1, hαγ, h1γ_pos, hV₁_nn, hSrc_τ_nn]
    exact le_of_mul_le_mul_left hscaled h1γ_pos
  let M : Finset V := H₀ \ D.closedInOn d.F R₀
  let C : Finset V := K ∩ D.inNbrsOnSet d.F R₀
  let R_K : Finset V := K ∩ R₀
  let M_tight : Finset V := M.filter (fun v => D.asym.inDegOn M v + d.w v + 2 = d_max)
  obtain ⟨N, hNM, hN_acyc, hN_exp⟩ := order_dag_expectation D M a
  have hExp_le_C : ∑ v ∈ M, a v * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v) ≤ ∑ v ∈ C, a v := hN_exp.trans (hEq9 N hNM hN_acyc)
  have hM_sum_nn : 0 ≤ ∑ v ∈ M, FResel d_max qFn α γ lam β (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v) :=
    Finset.sum_nonneg fun v hvM => hLocal (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v) (hH₀_w_ge2 v (Finset.mem_sdiff.mp hvM).1) (hM_deg v hvM)
  have hdeg_cancel : ∑ v ∈ M, β * ((D.asym.outDegOn M v : ℝ) - (D.asym.inDegOn M v : ℝ)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, D.asym.sum_outDegOn_eq_sum_inDegOn M, sub_self, mul_zero]
  have hM_t_le : ∑ v ∈ M, tResel d_max qFn γ lam (d.w v) ≤ ∑ v ∈ C, a v + ∑ r ∈ R_K, (a r - 1) := by
    have hsplit : ∑ v ∈ M, FResel d_max qFn α γ lam β (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v) =
        (∑ v ∈ M, a v * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v)) + (∑ v ∈ M_tight, (a v - 1)) -
        (∑ v ∈ M, tResel d_max qFn γ lam (d.w v)) + (∑ v ∈ M, β * ((D.asym.outDegOn M v : ℝ) - (D.asym.inDegOn M v : ℝ))) := by
      simp only [FResel, a, Finset.sum_add_distrib, Finset.sum_sub_distrib, M_tight, ← Finset.sum_filter]
    rw [hsplit, hdeg_cancel, add_zero] at hM_sum_nn; linarith only [hM_sum_nn, hExp_le_C, hEq10]
  let Hcov : Finset V := H₀ ∩ D.closedInOn d.F R₀
  let Hrem : Finset V := (H₀ \ K) ∩ D.closedInOn d.F R₀
  have hH₀_split : H₀ = Hcov ∪ M := by ext v; simp only [Hcov, M, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hd_Hcov_M : Disjoint Hcov M := Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hHcov_split : Hcov = K ∪ Hrem := by
    ext v; simp only [Hcov, Hrem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨hvH, hvB⟩ => if hvK : v ∈ K then Or.inl hvK else Or.inr ⟨⟨hvH, hvK⟩, hvB⟩,
      fun h => h.elim (fun hvK => ⟨hKH₀ hvK, hK_cov hvK⟩) (fun ⟨⟨hvH, _⟩, hvB⟩ => ⟨hvH, hvB⟩)⟩
  have hd_KHrem : Disjoint K Hrem := Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 h1
  have hK_split : K = R_K ∪ C := by
    ext v; simp only [R_K, C, Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
    exact ⟨fun hvK => by
        rcases (D.mem_closedInOn.mp (hK_cov hvK)).2 with hvR | hexR
        · exact Or.inl ⟨hvK, hvR⟩
        · exact Or.inr ⟨hvK, hH₀_sub_F (hKH₀ hvK), hexR⟩,
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hd_RKC : Disjoint R_K C := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩; exact hR₀_qk.2.1 v (Finset.mem_inter.mp h1).2 r hr hvr
  let pay (v : V) : ℝ := ((α + γ) / (1 + γ)) * ((d.w v - 1 : ℕ) : ℝ) + (if v ∈ D.inNbrsOnSet d.F R₀ then 1 else 0)
  have hH₀_tRed_le : ∑ v ∈ H₀, tResel d_max qFn γ lam (d.w v) ≤ ∑ v ∈ Hcov, pay v := by
    have hpay_RK : ∀ v ∈ R_K, tResel d_max qFn γ lam (d.w v) + (a v - 1) ≤ pay v := fun v hv => by
      have hw1 : 1 ≤ d.w v := by have := hH₀_w_ge2 v (hKH₀ (Finset.mem_inter.mp hv).1); omega
      dsimp only [tResel, a, aResel, pay]; rw [Nat.cast_sub hw1, Nat.cast_one]
      have heq : ((α + γ) / (1 + γ)) * ((d.w v : ℝ) - 1) =
          (((d.w v : ℝ) - 1) - b0Bonus d_max qFn γ (d.w v) - lam * (d.w v : ℝ)) +
          (1 + ((α + γ) / (1 + γ) - 1) * ((d.w v : ℝ) - 1) + b0Bonus d_max qFn γ (d.w v) + lam * (d.w v : ℝ) - 1) := by ring
      rw [heq]; split_ifs <;> linarith
    have hpay_C : ∀ v ∈ C, tResel d_max qFn γ lam (d.w v) + a v ≤ pay v := fun v hv => by
      have hw1 : 1 ≤ d.w v := by have := hH₀_w_ge2 v (hKH₀ (Finset.mem_inter.mp hv).1); omega
      dsimp only [tResel, a, aResel, pay]
      rw [Nat.cast_sub hw1, Nat.cast_one]
      simp only [(Finset.mem_inter.mp hv).2, ↓reduceIte]
      have heq : ((α + γ) / (1 + γ)) * ((d.w v : ℝ) - 1) + 1 =
          (((d.w v : ℝ) - 1) - b0Bonus d_max qFn γ (d.w v) - lam * (d.w v : ℝ)) +
          (1 + ((α + γ) / (1 + γ) - 1) * ((d.w v : ℝ) - 1) + b0Bonus d_max qFn γ (d.w v) + lam * (d.w v : ℝ)) := by ring
      linarith
    have hpay_rem : ∀ v ∈ Hrem, tResel d_max qFn γ lam (d.w v) ≤ pay v := fun v hv => by
      have hvH := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1
      have hw1 : 1 ≤ d.w v := by have := hH₀_w_ge2 v hvH; omega
      have ha1 := ha_ge1 v hvH; dsimp only [tResel, a, aResel, pay] at ha1 ⊢; rw [Nat.cast_sub hw1, Nat.cast_one]
      have heq : ((α + γ) / (1 + γ)) * ((d.w v : ℝ) - 1) =
          (((d.w v : ℝ) - 1) - b0Bonus d_max qFn γ (d.w v) - lam * (d.w v : ℝ)) +
          (1 + ((α + γ) / (1 + γ) - 1) * ((d.w v : ℝ) - 1) + b0Bonus d_max qFn γ (d.w v) + lam * (d.w v : ℝ) - 1) := by ring
      rw [heq]; split_ifs <;> linarith
    rw [hH₀_split, Finset.sum_union hd_Hcov_M, hHcov_split, Finset.sum_union hd_KHrem, Finset.sum_union hd_KHrem,
      hK_split, Finset.sum_union hd_RKC, Finset.sum_union hd_RKC]
    have hRK : ∑ v ∈ R_K, tResel d_max qFn γ lam (d.w v) + ∑ v ∈ R_K, (a v - 1) ≤ ∑ v ∈ R_K, pay v := by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpay_RK
    have hC : ∑ v ∈ C, tResel d_max qFn γ lam (d.w v) + ∑ v ∈ C, a v ≤ ∑ v ∈ C, pay v := by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpay_C
    have hRem := Finset.sum_le_sum hpay_rem
    linarith only [hM_t_le, hRK, hC, hRem]
  have hpay_eq : ∑ v ∈ Hcov, pay v ≤ ((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
    have hsplit : ∑ v ∈ Hcov, pay v = ((α + γ) / (1 + γ)) * ((∑ v ∈ Hcov, (d.w v - 1) : ℕ) : ℝ) +
        ∑ v ∈ Hcov, (if v ∈ D.inNbrsOnSet d.F R₀ then (1 : ℝ) else 0) := by simp only [pay, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
    have hτ_le : ∑ v ∈ Hcov, (if v ∈ D.inNbrsOnSet d.F R₀ then (1 : ℝ) else 0) ≤ ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card fun v hv => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩
    rw [hsplit]; linarith only [hτ_le]
  have hH₀_tPrice : ∑ v ∈ H₀, tPrice lam (d.w v) = ∑ v ∈ H₀, tResel d_max qFn γ lam (d.w v) + ∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by dsimp only [tPrice, tResel]; ring
  have hCyc_tPrice : ∑ v ∈ Cyc, tPrice lam (d.w v) ≤
      ∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) := by
    rw [show Cyc = orbits.biUnion id from rfl, Finset.sum_biUnion horbits_disj]
    refine Finset.sum_le_sum fun O hO => ?_
    have hO_eq : ∑ v ∈ O, tPrice lam (d.w v) = (O.card : ℝ) * tPrice lam w_top := by
      rw [Finset.sum_congr rfl fun v hv => by rw [(horbits_spec O hO).2.2 v hv], Finset.sum_const, nsmul_eq_mul]
    dsimp only [id]; rw [hO_eq]; exact hcyc_ok O.card (horbits_spec O hO).2.1
  have hSrc_tPrice : ∑ v ∈ Src, tPrice lam (d.w v) ≤ ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) := by
    have hpt : ∀ v ∈ Src, tPrice lam (d.w v) ≤ ((1 + α + γ) / (1 + γ)) * ((d_max - 2 : ℕ) : ℝ) := fun v hv => by
      have hcast1 : ((d_max - 1 : ℕ) : ℝ) - 1 = ((d_max - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d_max), Nat.cast_sub (by omega : 2 ≤ d_max)]; push_cast; ring
      have hrat : (1 : ℝ) ≤ (1 + α + γ) / (1 + γ) := by rw [le_div_iff₀ h1γ_pos]; linarith
      have hd2_nn : (0 : ℝ) ≤ ((d_max - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hlam_nn : (0 : ℝ) ≤ lam * ((d_max - 1 : ℕ) : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
      dsimp only [tPrice]; rw [hSrc_w v hv, hcast1]; nlinarith only [hrat, hd2_nn, hlam_nn]
    calc ∑ v ∈ Src, tPrice lam (d.w v) ≤ ∑ _v ∈ Src, ((1 + α + γ) / (1 + γ)) * ((d_max - 2 : ℕ) : ℝ) := Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; ring
  have hH_split : d.H = H₀ ∪ Cyc ∪ Src := by
    ext v; simp only [H₀, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hvH => if hvS : v ∈ Src then Or.inr hvS else if hvC : v ∈ Cyc then Or.inl (Or.inr hvC) else Or.inl (Or.inl ⟨⟨hvH, hvC⟩, hvS⟩),
      fun h => by
        rcases h with (⟨⟨h, _⟩, _⟩ | h) | h
        · exact h
        · exact hCyc_sub_H h
        · exact hSrc_sub_H h⟩
  have hH_tPrice_le_y : ∑ v ∈ d.H, tPrice lam (d.w v) ≤ (d.y : ℝ) := by
    rw [hH_split, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff.symm, hSrc_disj_Cyc.symm⟩),
      Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp (hH₀_sub_HC h1)).2 h2)]
    linarith only [hH₀_tPrice, hH₀_tRed_le, hpay_eq, hCyc_tPrice, hSrc_tPrice, hBudget]
  have hL_lamQ_le_y : (d.L : ℝ) - lam * (d.Q.card : ℝ) ≤ (d.y : ℝ) := by
    have hL_H : d.L = ∑ v ∈ d.H, (d.w v - 1) := by
      dsimp only [MinQKDecomp.L]
      rw [← Finset.sum_subset d.H_subset_T fun v hvT hvNotH => by
        have hvF := (Finset.mem_filter.mp hvT).1; have hw1 := (Finset.mem_filter.mp hvT).2
        have hwlt : d.w v < 2 := by by_contra hge; exact hvNotH (Finset.mem_filter.mpr ⟨hvF, by omega⟩)
        omega]
    have hsum_wH_le_Q : ∑ v ∈ d.H, d.w v ≤ d.Q.card := by
      calc ∑ v ∈ d.H, d.w v ≤ ∑ v ∈ d.T, d.w v := Finset.sum_le_sum_of_subset d.H_subset_T
        _ ≤ d.P.card + ∑ v ∈ d.T, d.w v := Nat.le_add_left _ _
        _ = d.Q.card := d.Q_card_eq.symm
    have hH_cast : ∑ v ∈ d.H, tPrice lam (d.w v) = (d.L : ℝ) - lam * ((∑ v ∈ d.H, d.w v : ℕ) : ℝ) := by
      rw [hL_H, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v hvH => ?_
      dsimp only [tPrice]; rw [Nat.cast_sub (by have := (Finset.mem_filter.mp hvH).2; omega), Nat.cast_one]
    have hQw : ((∑ v ∈ d.H, d.w v : ℕ) : ℝ) ≤ (d.Q.card : ℝ) := by exact_mod_cast hsum_wH_le_Q
    nlinarith only [hH_tPrice_le_y, hH_cast, hQw, hlam]
  have hpart_r : (Fintype.card V : ℝ) + (d.L : ℝ) = 2 * (d.Q.card : ℝ) + (d.y : ℝ) := by exact_mod_cast d.partition_eq
  linarith

private lemma FResel_d6_rescued34 :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 6 →
      0 ≤ FResel 6 kappaRescued34 1 (212 / 105) (109 / 1902) (1 / 8) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 4 := by omega
  interval_cases w
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaRescued34])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued34, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaRescued34])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued34, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaRescued34])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued34, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaRescued34])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued34, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaRescued34])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued34, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FResel_nonneg_of_threshold_r6 (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaRescued34])
      (by intro o' h; omega)
      (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued34, pOrd])
      (by norm_num [aResel, b0Bonus, kappaRescued34, pOrd]) o

private lemma FResel_d7_rescued616 :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 7 →
      0 ≤ FResel 7 kappaRescued616 (287 / 234) (287 / 78) (130 / 657) (1 / 6) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 5 := by omega
  interval_cases w
  · have hi_le : i ≤ 3 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
    · exact FResel_nonneg_of_threshold_r6 (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaRescued616])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
        (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FResel_nonneg_of_threshold_r6 (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaRescued616])
      (by intro o' h; omega)
      (by norm_num [FResel, aResel, tResel, b0Bonus, kappaRescued616, pOrd])
      (by norm_num [aResel, b0Bonus, kappaRescued616, pOrd]) o

/-- **Theorem 1.2(a) (`HoleRotation.Digraph` form — Unconditional `Δ⁻ ≤ 6 ⇒ 3695 q₂ ≤ 1902 |V|`):** -/
theorem deltaIn_le_six_q2_le_1902_3695_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 3695 * Q.card ≤ 1902 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := global_reselection_weighted_dag_master_r6 d (d_max := 6) (by omega) hΔ
    (qFn := kappaRescued34)
    (fun k => by match k with | 0 => norm_num [kappaRescued34] | 1 => norm_num [kappaRescued34] | 2 => norm_num [kappaRescued34] | _ + 3 => norm_num [kappaRescued34])
    (fun h => kappaRescued34_anti h)
    (fun U hU => inDegOn_le_three_kp_cover_rescued_3_4 D U hU)
    (α := 1) (γ := 212 / 105) (lam := 109 / 1902) (β := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
    (fun fa hfa => by interval_cases fa <;> norm_num [kappaRescued34])
    (fun L_O hL => by
      have hcast : ((3 * L_O - 2 : ℕ) : ℝ) = 3 * (L_O : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 3 * L_O)]; push_cast; ring
      have hLr : (3 : ℝ) ≤ (L_O : ℝ) := by exact_mod_cast hL
      dsimp only [tPrice]; rw [show 6 - 2 = 4 by rfl, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, hcast]
      norm_num; linarith)
    (fun w₁ w₂ h1 h12 h2 => by
      have hw1_le : w₁ ≤ 4 := by omega
      have hw2_le : w₂ ≤ 4 := by omega
      interval_cases w₁ <;> interval_cases w₂ <;> first | omega | norm_num [aResel, b0Bonus, kappaRescued34])
    (by norm_num [aResel, b0Bonus, kappaRescued34])
    FResel_d6_rescued34
  have hr : ((3695 * d.Q.card : ℕ) : ℝ) ≤ ((1902 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Theorem 1.2(a) (HEADLINE — Unconditional `Δ⁻ ≤ 6 ⇒ 3695 * D.q2 ≤ 1902 * |V|`, Arbitrary Digons):** -/
theorem deltaIn_le_six_q2_le_1902_3695 [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6) :
    3695 * D.q2 ≤ 1902 * Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_six_q2_le_1902_3695_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

/-- **Theorem 1.2(b) (`HoleRotation.Digraph` form — Unconditional `Δ⁻ ≤ 7 ⇒ 1184 q₂ ≤ 657 |V|`):** -/
theorem deltaIn_le_seven_q2_le_657_1184_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 7) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 1184 * Q.card ≤ 657 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := global_reselection_weighted_dag_master_r6 d (d_max := 7) (by omega) hΔ
    (qFn := kappaRescued616)
    (fun k => by match k with | 0 => norm_num [kappaRescued616] | 1 => norm_num [kappaRescued616] | 2 => norm_num [kappaRescued616] | _ + 3 => norm_num [kappaRescued616])
    (fun h => kappaRescued616_anti h)
    (fun U hU => inDegOn_le_three_kp_cover_rescued_6_1_6 D U hU)
    (α := 287 / 234) (γ := 287 / 78) (lam := 130 / 657) (β := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num)
    (fun fa hfa => by interval_cases fa <;> norm_num [kappaRescued616])
    (fun L_O hL => by
      have hcast : ((4 * L_O - 3 : ℕ) : ℝ) = 4 * (L_O : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ 4 * L_O)]; push_cast; ring
      have hLr : (3 : ℝ) ≤ (L_O : ℝ) := by exact_mod_cast hL
      dsimp only [tPrice]; rw [show 7 - 2 = 5 by rfl, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, hcast]
      norm_num; linarith)
    (fun w₁ w₂ h1 h12 h2 => by
      have hw1_le : w₁ ≤ 5 := by omega
      have hw2_le : w₂ ≤ 5 := by omega
      interval_cases w₁ <;> interval_cases w₂ <;> first | omega | norm_num [aResel, b0Bonus, kappaRescued616])
    (by norm_num [aResel, b0Bonus, kappaRescued616])
    FResel_d7_rescued616
  have hr : ((1184 * d.Q.card : ℕ) : ℝ) ≤ ((657 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Theorem 1.2(b) (HEADLINE — Unconditional `Δ⁻ ≤ 7 ⇒ 1184 * D.q2 ≤ 657 * |V|`, Arbitrary Digons):** -/
theorem deltaIn_le_seven_q2_le_657_1184 [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 7) :
    1184 * D.q2 ≤ 657 * Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 7 := fun v => by rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_seven_q2_le_657_1184_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

end GlobalReselectionUpgraded

/-! ## Section 3: Theorem 1.3 — Automatic `Cyc₄ + 𝒞₅ + Cyc(U₁)` Peeling & Unrestricted `W₄ ∪ W₅` Exact Half Closure -/

section AutoPeelHalfClosure

variable {V : Type*} [Fintype V]

/-- Predicate: `U ⊆ V` is a 5-vertex weight-3 regular 5-tournament (Barrier C) inside `D`. -/
def IsRegFiveTournamentW3 (D : HoleRotation.Digraph V) (w : V → ℕ) (U : Finset V) : Prop :=
  U.card = 5 ∧ (∀ v ∈ U, w v = 3 ∧ D.inDegOn U v = 2 ∧ D.outDegOn U v = 2) ∧
    (∀ u ∈ U, ∀ v ∈ U, D.adj u v → ¬ D.adj v u)

/-- Every regular 5-tournament is isomorphic to `C₅(1, 2)`, hence admits a 3-vertex transitive
pre-target `T_U` with exact global `≥ 8` and local `E ≥ 6, τ ≥ 2, τ = 2 ⇒ σ ≥ 1` guarantees. -/
private lemma regFiveTournament_isBarrierCCopy_and_guarantees {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) (hΔ : ∀ v : V, D.inDeg v ≤ 6)
    {U : Finset V} (hU_H : U ⊆ d.H) (hU : IsRegFiveTournamentW3 D d.w U) :
    (∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ U, D.adj u v → u ∈ U) ∧
    (∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (D.stepIn U) x y) ∧
    ∃ T_U : Finset V,
      T_U ⊆ U ∧ D.asym.IsAcyclic T_U ∧
      (∀ S : Finset V, D.IsIndep S → T_U ⊆ D.closedIn S →
        8 ≤ (∑ v ∈ U ∩ D.closedIn S, (d.w v - 1)) + (U ∩ D.inNbrsSet S).card) ∧
      (∀ R₀ : Finset V, R₀ ⊆ d.F → D.IsIndep R₀ → T_U ⊆ D.closedInOn d.F R₀ →
        6 ≤ ∑ v ∈ U ∩ D.closedInOn d.F R₀, (d.w v - 1) ∧
        2 ≤ (U ∩ D.inNbrsOnSet d.F R₀).card ∧
        ((U ∩ D.inNbrsOnSet d.F R₀).card = 2 → 1 ≤ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card)) := by
  rcases hU with ⟨hU5, hUdeg, hUori⟩
  have hU_sub_NQ : U ⊆ Finset.univ \ d.Q := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F (hU_H hv))⟩
  have hH_outQ : ∀ v ∈ d.H, D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ 6 := fun v hvH => by
    obtain ⟨p, hpP, hpv⟩ := d.extra_pred v hvH
    let Xv : Finset V := d.X.filter (fun x => d.ex x = v)
    have hdisj1 : Disjoint (D.inNbrsOn (Finset.univ \ d.Q) v) (insert p Xv) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have huNotQ := (Finset.mem_sdiff.mp (D.mem_inNbrsOn.mp hu1).1).2
        rcases Finset.mem_insert.mp hu2 with rfl | huX
        · exact huNotQ (d.hPQ hpP)
        · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hpNotXv : p ∉ Xv := fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hpP
    have hsub : D.inNbrsOn (Finset.univ \ d.Q) v ∪ insert p Xv ⊆ D.inNbrs v := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp h1).2⟩
      · rcases Finset.mem_insert.mp h2 with rfl | huX
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huX).2 ▸ d.hex_adj u (Finset.mem_filter.mp huX).1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hpNotXv] at hcard
    have hΔv := hΔ v; unfold HoleRotation.Digraph.inDeg at hΔv; unfold HoleRotation.Digraph.inDegOn at hΔv ⊢
    unfold HoleRotation.Digraph.inNbrs at hcard; dsimp only [MinQKDecomp.w, Xv] at *; omega
  -- 1. Full in-closure in `V \ Q` (since `inDegOn U v = 2 = 5 - w v` exhausts `inDegOn (V \ Q) v ≤ 2`):
  have hisol : ∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ U, D.adj u v → u ∈ U := by
    intro u huNQ v hvU huv
    have hsub : D.inNbrsOn U v ⊆ D.inNbrsOn (Finset.univ \ d.Q) v := Finset.filter_subset_filter _ hU_sub_NQ
    have hcard : (D.inNbrsOn (Finset.univ \ d.Q) v).card ≤ (D.inNbrsOn U v).card := by
      have h1 := hH_outQ v (hU_H hvU); have h2 := hUdeg v hvU
      change D.inDegOn (Finset.univ \ d.Q) v ≤ D.inDegOn U v; omega
    exact (D.mem_inNbrsOn.mp ((Finset.eq_of_subset_of_card_le hsub hcard).symm ▸
      D.mem_inNbrsOn.mpr ⟨huNQ, huv⟩)).1
  -- Tournament property on `U`: every distinct `x, y ∈ U` have `x → y` or `y → x`.
  have htourn : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → D.adj x y ∨ D.adj y x := by
    intro x hx y hy hxy
    have hd_oi : Disjoint (D.outNbrsOn U x) (D.inNbrsOn U x) := Finset.disjoint_left.mpr fun z h1 h2 =>
      hUori x hx z (D.mem_outNbrsOn.mp h1).1 (D.mem_outNbrsOn.mp h1).2 (D.mem_inNbrsOn.mp h2).2
    have hsub : D.outNbrsOn U x ∪ D.inNbrsOn U x ⊆ U.erase x := fun z hz => by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact Finset.mem_erase.mpr ⟨fun h => D.loopless x (h ▸ (D.mem_outNbrsOn.mp h1).2), (D.mem_outNbrsOn.mp h1).1⟩
      · exact Finset.mem_erase.mpr ⟨fun h => D.loopless x (h ▸ (D.mem_inNbrsOn.mp h2).2), (D.mem_inNbrsOn.mp h2).1⟩
    have hcard : (U.erase x).card ≤ (D.outNbrsOn U x ∪ D.inNbrsOn U x).card := by
      rw [Finset.card_union_of_disjoint hd_oi, Finset.card_erase_of_mem hx, hU5]
      have := hUdeg x hx; unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn at this; omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hym : y ∈ D.outNbrsOn U x ∪ D.inNbrsOn U x := heq.symm ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    rcases Finset.mem_union.mp hym with h1 | h2
    · exact Or.inl (D.mem_outNbrsOn.mp h1).2
    · exact Or.inr (D.mem_inNbrsOn.mp h2).2
  -- 2. Strong connectivity of `U` (diameter ≤ 2 by pigeonhole `2 + 2 > 3`):
  have hstrong : ∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (D.stepIn U) x y := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · rcases htourn x hx y hy hxy with hdir | hrev
      · exact Relation.ReflTransGen.single ⟨hx, hy, hdir⟩
      · have hsub : D.outNbrsOn U x ∪ D.inNbrsOn U y ⊆ (U.erase x).erase y := fun z hz => by
          rcases Finset.mem_union.mp hz with h1 | h2
          · rcases D.mem_outNbrsOn.mp h1 with ⟨hzU, hxz⟩
            exact Finset.mem_erase.mpr ⟨fun h => hUori y hy x hx hrev (h ▸ hxz),
              Finset.mem_erase.mpr ⟨fun h => D.loopless x (h ▸ hxz), hzU⟩⟩
          · rcases D.mem_inNbrsOn.mp h2 with ⟨hzU, hzy⟩
            exact Finset.mem_erase.mpr ⟨fun h => D.loopless y (h ▸ hzy),
              Finset.mem_erase.mpr ⟨fun h => hUori y hy x hx hrev (h ▸ hzy), hzU⟩⟩
        have h3 : ((U.erase x).erase y).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩), Finset.card_erase_of_mem hx, hU5]
        have hi := Finset.card_union_add_card_inter (D.outNbrsOn U x) (D.inNbrsOn U y)
        have hle := Finset.card_le_card hsub
        have hdx := (hUdeg x hx).2.2; have hdy := (hUdeg y hy).2.1
        unfold HoleRotation.Digraph.outDegOn at hdx; unfold HoleRotation.Digraph.inDegOn at hdy
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (D.outNbrsOn U x ∩ D.inNbrsOn U y).card)
        rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single ⟨hx, (D.mem_outNbrsOn.mp hz1).1, (D.mem_outNbrsOn.mp hz1).2⟩)
          ⟨(D.mem_inNbrsOn.mp hz2).1, hy, (D.mem_inNbrsOn.mp hz2).2⟩
  -- 3. Explicit `C₅(1, 2)` cyclic ordering `(a, b, c, d', e)` and 3-vertex transitive pre-target `T_U = {a, b, c}`!
  obtain ⟨a, haU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨b₀, c₀, hbc₀, hout_a⟩ := Finset.card_eq_two.mp (hUdeg a haU).2.2
  obtain ⟨d₀, e₀, hde₀, hin_a⟩ := Finset.card_eq_two.mp (hUdeg a haU).2.1
  have hb₀m : b₀ ∈ D.outNbrsOn U a := hout_a ▸ by simp
  have hc₀m : c₀ ∈ D.outNbrsOn U a := hout_a ▸ by simp
  have hd₀m : d₀ ∈ D.inNbrsOn U a := hin_a ▸ by simp
  have he₀m : e₀ ∈ D.inNbrsOn U a := hin_a ▸ by simp
  have hb₀U := (D.mem_outNbrsOn.mp hb₀m).1; have hab₀ := (D.mem_outNbrsOn.mp hb₀m).2
  have hc₀U := (D.mem_outNbrsOn.mp hc₀m).1; have hac₀ := (D.mem_outNbrsOn.mp hc₀m).2
  have hd₀U := (D.mem_inNbrsOn.mp hd₀m).1; have hd₀a := (D.mem_inNbrsOn.mp hd₀m).2
  have he₀U := (D.mem_inNbrsOn.mp he₀m).1; have he₀a := (D.mem_inNbrsOn.mp he₀m).2
  -- Orient `(b, c)` so `b → c` and `(d', e)` so `d' → e`:
  have hor_bc : ∃ b c, b ∈ U ∧ c ∈ U ∧ b ≠ c ∧ D.adj a b ∧ D.adj a c ∧ D.adj b c ∧ D.outNbrsOn U a = {b, c} := by
    rcases htourn b₀ hb₀U c₀ hc₀U hbc₀ with h | h
    · exact ⟨b₀, c₀, hb₀U, hc₀U, hbc₀, hab₀, hac₀, h, hout_a⟩
    · exact ⟨c₀, b₀, hc₀U, hb₀U, hbc₀.symm, hac₀, hab₀, h, by rw [hout_a, Finset.pair_comm]⟩
  have hor_de : ∃ d' e, d' ∈ U ∧ e ∈ U ∧ d' ≠ e ∧ D.adj d' a ∧ D.adj e a ∧ D.adj d' e ∧ D.inNbrsOn U a = {d', e} := by
    rcases htourn d₀ hd₀U e₀ he₀U hde₀ with h | h
    · exact ⟨d₀, e₀, hd₀U, he₀U, hde₀, hd₀a, he₀a, h, hin_a⟩
    · exact ⟨e₀, d₀, he₀U, hd₀U, hde₀.symm, he₀a, hd₀a, h, by rw [hin_a, Finset.pair_comm]⟩
  obtain ⟨b, c, hbU, hcU, hbc, hab, hac, hbc_adj, hout_a'⟩ := hor_bc
  obtain ⟨d', e, hd'U, heU, hde, hda, hea, hde_adj, hin_a'⟩ := hor_de
  have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
  have hac_ne : a ≠ c := fun h => D.loopless a (h ▸ hac)
  have had_ne : a ≠ d' := fun h => D.loopless a (h ▸ hda)
  have hae_ne : a ≠ e := fun h => D.loopless a (h ▸ hea)
  have hbd_ne : b ≠ d' := fun h => hUori a haU b hbU hab (h ▸ hda)
  have hbe_ne : b ≠ e := fun h => hUori a haU b hbU hab (h ▸ hea)
  have hcd_ne : c ≠ d' := fun h => hUori a haU c hcU hac (h ▸ hda)
  have hce_ne : c ≠ e := fun h => hUori a haU c hcU hac (h ▸ hea)
  have hU_eq5 : U = {a, b, c, d', e} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, had_ne, hae_ne]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd_ne, hbe_ne]),
        Finset.card_insert_of_notMem (by simp [hcd_ne, hce_ne]),
        Finset.card_pair hde, hU5]
  -- Deduce remaining arcs of `C₅(1, 2)`: `c → d', c → e, b → d', e → b`!
  have hinc_eq : D.inNbrsOn U c = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact D.mem_inNbrsOn.mpr ⟨haU, hac⟩
      · rw [Finset.mem_singleton.mp hx']; exact D.mem_inNbrsOn.mpr ⟨hbU, hbc_adj⟩
    · rw [Finset.card_pair hab_ne]; exact le_of_eq (hUdeg c hcU).2.1
  have hcd : D.adj c d' := (htourn c hcU d' hd'U hcd_ne).resolve_right fun hdc => by
    have hm : d' ∈ ({a, b} : Finset V) := hinc_eq ▸ D.mem_inNbrsOn.mpr ⟨hd'U, hdc⟩
    simp [had_ne.symm, hbd_ne.symm] at hm
  have hce : D.adj c e := (htourn c hcU e heU hce_ne).resolve_right fun hec => by
    have hm : e ∈ ({a, b} : Finset V) := hinc_eq ▸ D.mem_inNbrsOn.mpr ⟨heU, hec⟩
    simp [hae_ne.symm, hbe_ne.symm] at hm
  have houtd_eq : D.outNbrsOn U d' = {a, e} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact D.mem_outNbrsOn.mpr ⟨haU, hda⟩
      · rw [Finset.mem_singleton.mp hx']; exact D.mem_outNbrsOn.mpr ⟨heU, hde_adj⟩
    · rw [Finset.card_pair hae_ne]; exact le_of_eq (hUdeg d' hd'U).2.2
  have hbd : D.adj b d' := (htourn b hbU d' hd'U hbd_ne).resolve_right fun hdb => by
    have hm : b ∈ ({a, e} : Finset V) := houtd_eq ▸ D.mem_outNbrsOn.mpr ⟨hbU, hdb⟩
    simp [hab_ne.symm, hbe_ne] at hm
  have houtb_eq : D.outNbrsOn U b = {c, d'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact D.mem_outNbrsOn.mpr ⟨hcU, hbc_adj⟩
      · rw [Finset.mem_singleton.mp hx']; exact D.mem_outNbrsOn.mpr ⟨hd'U, hbd⟩
    · rw [Finset.card_pair hcd_ne]; exact le_of_eq (hUdeg b hbU).2.2
  have heb : D.adj e b := (htourn e heU b hbU hbe_ne.symm).resolve_right fun hbe => by
    have hm : e ∈ ({c, d'} : Finset V) := houtb_eq ▸ D.mem_outNbrsOn.mpr ⟨heU, hbe⟩
    simp [hce_ne.symm, hde.symm] at hm
  -- Now `T_U := {a, b, c}` is transitive acyclic (`a → b → c, a → c`)!
  let T_U : Finset V := {a, b, c}
  have hTU_sub : T_U ⊆ U := fun x hx => by
    simp only [T_U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTU_acyc : D.asym.IsAcyclic T_U := by
    let rk : V → ℕ := fun x => if x = a then 0 else if x = b then 1 else 2
    have hlt : ∀ u ∈ T_U, ∀ v ∈ T_U, D.asym.adj u v → rk u < rk v := fun u hu v hv huv => by
      simp only [T_U, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
      · rw [hu, hv] at huv; exact False.elim (D.loopless _ huv.1)
      · rw [hu, hv]; simp [rk, hab_ne.symm]
      · rw [hu, hv]; simp [rk, hac_ne.symm, hbc.symm]
      · rw [hu, hv] at huv; exact False.elim (hUori a haU b hbU hab huv.1)
      · rw [hu, hv] at huv; exact False.elim (D.loopless _ huv.1)
      · rw [hu, hv]; simp [rk, hab_ne.symm, hac_ne.symm, hbc.symm]
      · rw [hu, hv] at huv; exact False.elim (hUori a haU c hcU hac huv.1)
      · rw [hu, hv] at huv; exact False.elim (hUori b hbU c hcU hbc_adj huv.1)
      · rw [hu, hv] at huv; exact False.elim (D.loopless _ huv.1)
    intro v hv
    have htr : ∀ {x y}, Relation.TransGen (D.asym.stepIn T_U) x y → rk x < rk y := fun h => by
      induction h with
      | single s => exact hlt _ s.1 _ s.2.1 s.2.2
      | tail _ s ih => exact lt_trans ih (hlt _ s.1 _ s.2.1 s.2.2)
    exact lt_irrefl (rk v) (htr hv)
  refine ⟨hisol, hstrong, T_U, hTU_sub, hTU_acyc, ?_, ?_⟩
  · -- Global `S` guarantee: `8 ≤ E*_U + τ*_U`!
    intro S hS_ind hTU_cov
    have hEw : ∀ A : Finset V, A ⊆ U → ∑ v ∈ A, (d.w v - 1) = 2 * A.card := fun A hA => by
      rw [Finset.sum_congr rfl fun v hv => show d.w v - 1 = 2 by have := (hUdeg v (hA hv)).1; omega,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hTU_card : T_U.card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc]
    have haB : a ∈ D.closedIn S := hTU_cov (by simp [T_U])
    have hbB : b ∈ D.closedIn S := hTU_cov (by simp [T_U])
    have hcB : c ∈ D.closedIn S := hTU_cov (by simp [T_U])
    have hcard_ge : ∀ x ∈ U, x ∈ D.closedIn S → x ∉ T_U → 4 ≤ (U ∩ D.closedIn S).card := fun x hxU hxB hxNot => by
      have hsub : insert x T_U ⊆ U ∩ D.closedIn S := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzT
        · exact Finset.mem_inter.mpr ⟨hxU, hxB⟩
        · exact Finset.mem_inter.mpr ⟨hTU_sub hzT, hTU_cov hzT⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hxNot, hTU_card] at hle; exact hle
    have hmem_I : ∀ x ∈ U, x ∈ D.closedIn S → x ∉ S → x ∈ U ∩ D.inNbrsSet S := fun x hxU hxB hxNotS =>
      Finset.mem_inter.mpr ⟨hxU, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (D.mem_closedIn.mp hxB).resolve_left hxNotS⟩⟩
    rw [hEw (U ∩ D.closedIn S) Finset.inter_subset_left]
    by_cases haS : a ∈ S
    · -- `a ∈ S ⇒ d' ∈ B(S) (d' → a), e ∈ B(S) (e → a)`, so all 5 of `U` are in `B(S)` ⇒ `2*5 = 10 ≥ 8`!
      have hdB : d' ∈ D.closedIn S := D.mem_closedIn.mpr (Or.inr ⟨a, haS, hda⟩)
      have h4 := hcard_ge d' hd'U hdB (by simp [T_U, had_ne.symm, hbd_ne.symm, hcd_ne.symm])
      omega
    · by_cases hbS : b ∈ S
      · -- `b ∈ S ⇒ e ∈ B(S) (e → b)`, so `|U ∩ B(S)| ≥ 4` ⇒ `2*4 = 8`!
        have heB : e ∈ D.closedIn S := D.mem_closedIn.mpr (Or.inr ⟨b, hbS, heb⟩)
        have h4 := hcard_ge e heU heB (by simp [T_U, hae_ne.symm, hbe_ne.symm, hce_ne.symm])
        omega
      · by_cases hcS : c ∈ S
        · -- `c ∈ S`, `a, b ∉ S ⇒ a, b ∈ U ∩ I(S)` (`τ* ≥ 2`), and `|U ∩ B(S)| ≥ 3` ⇒ `6 + 2 = 8`!
          have hsubB : T_U ⊆ U ∩ D.closedIn S := fun z hz => Finset.mem_inter.mpr ⟨hTU_sub hz, hTU_cov hz⟩
          have h3 : 3 ≤ (U ∩ D.closedIn S).card := hTU_card ▸ Finset.card_le_card hsubB
          have h2 : 2 ≤ (U ∩ D.inNbrsSet S).card := (Finset.card_pair hab_ne).symm ▸ Finset.card_le_card (fun z hz => by
            rcases Finset.mem_insert.mp hz with hza | hz'
            · rw [hza]; exact hmem_I a haU haB haS
            · rw [Finset.mem_singleton.mp hz']; exact hmem_I b hbU hbB hbS)
          omega
        · -- `a, b, c ∉ S ⇒ a, b, c ∈ U ∩ I(S)` (`τ* ≥ 3`), and `|U ∩ B(S)| ≥ 3` ⇒ `6 + 3 = 9 ≥ 8`!
          have hsubB : T_U ⊆ U ∩ D.closedIn S := fun z hz => Finset.mem_inter.mpr ⟨hTU_sub hz, hTU_cov hz⟩
          have h3 : 3 ≤ (U ∩ D.closedIn S).card := hTU_card ▸ Finset.card_le_card hsubB
          have h2 : 2 ≤ (U ∩ D.inNbrsSet S).card := (Finset.card_pair hab_ne).symm ▸ Finset.card_le_card (fun z hz => by
            rcases Finset.mem_insert.mp hz with hza | hz'
            · rw [hza]; exact hmem_I a haU haB haS
            · rw [Finset.mem_singleton.mp hz']; exact hmem_I b hbU hbB hbS)
          omega
  · -- Local `R₀` guarantee: `6 ≤ E_U`, `2 ≤ τ_U`, and `τ_U = 2 ⇒ 1 ≤ σ_U`!
    intro R₀ hR₀F hR₀_ind hTU_cov
    have hEw : ∀ A : Finset V, A ⊆ U → ∑ v ∈ A, (d.w v - 1) = 2 * A.card := fun A hA => by
      rw [Finset.sum_congr rfl fun v hv => show d.w v - 1 = 2 by have := (hUdeg v (hA hv)).1; omega,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hTU_card : T_U.card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc]
    have hE6 : 6 ≤ ∑ v ∈ U ∩ D.closedInOn d.F R₀, (d.w v - 1) := by
      rw [hEw (U ∩ D.closedInOn d.F R₀) Finset.inter_subset_left]
      have h3 : 3 ≤ (U ∩ D.closedInOn d.F R₀).card :=
        hTU_card ▸ Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hTU_sub hz, hTU_cov hz⟩
      omega
    have hmem_I : ∀ x ∈ U, x ∈ D.closedInOn d.F R₀ → x ∉ R₀ → x ∈ U ∩ D.inNbrsOnSet d.F R₀ := fun x hxU hxB hxNotR =>
      Finset.mem_inter.mpr ⟨hxU, Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hxB).1, (D.mem_closedInOn.mp hxB).2.resolve_left hxNotR⟩⟩
    have hmem_σ : ∀ x ∈ U, ∀ r ∈ U, r ∈ R₀ → D.adj x r → x ∈ U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) :=
      fun x hxU r hrU hrR hxr => Finset.mem_inter.mpr ⟨hxU, Finset.mem_filter.mpr
        ⟨d.H_subset_F (hU_H hxU), ⟨r, Finset.mem_inter.mpr ⟨hrR, d.H_subset_T (hU_H hrU)⟩, hxr⟩⟩⟩
    have haB : a ∈ D.closedInOn d.F R₀ := hTU_cov (by simp [T_U])
    have hbB : b ∈ D.closedInOn d.F R₀ := hTU_cov (by simp [T_U])
    have hcB : c ∈ D.closedInOn d.F R₀ := hTU_cov (by simp [T_U])
    -- Note `U` is a tournament, so `|U ∩ R₀| ≤ 1`!
    have hU_atMost1 : ∀ x ∈ U, ∀ y ∈ U, x ∈ R₀ → y ∈ R₀ → x = y := fun x hx y hy hxR hyR => by
      by_contra hne
      rcases htourn x hx y hy hne with h | h
      · exact hR₀_ind x hxR y hyR h
      · exact hR₀_ind y hyR x hxR h
    refine ⟨hE6, ?_, ?_⟩
    · by_cases haR : a ∈ R₀
      · have hbNot : b ∉ R₀ := fun h => hab_ne (hU_atMost1 a haU b hbU haR h)
        have hcNot : c ∉ R₀ := fun h => hac_ne (hU_atMost1 a haU c hcU haR h)
        exact (Finset.card_pair hbc).symm ▸ Finset.card_le_card (fun z hz => by
          rcases Finset.mem_insert.mp hz with hz1 | hz'
          · rw [hz1]; exact hmem_I b hbU hbB hbNot
          · rw [Finset.mem_singleton.mp hz']; exact hmem_I c hcU hcB hcNot)
      · by_cases hbR : b ∈ R₀
        · have hcNot : c ∉ R₀ := fun h => hbc (hU_atMost1 b hbU c hcU hbR h)
          exact (Finset.card_pair hac_ne).symm ▸ Finset.card_le_card (fun z hz => by
            rcases Finset.mem_insert.mp hz with hz1 | hz'
            · rw [hz1]; exact hmem_I a haU haB haR
            · rw [Finset.mem_singleton.mp hz']; exact hmem_I c hcU hcB hcNot)
        · exact (Finset.card_pair hab_ne).symm ▸ Finset.card_le_card (fun z hz => by
            rcases Finset.mem_insert.mp hz with hz1 | hz'
            · rw [hz1]; exact hmem_I a haU haB haR
            · rw [Finset.mem_singleton.mp hz']; exact hmem_I b hbU hbB hbR)
    · intro hτ2
      by_cases haR : a ∈ R₀
      · exact Finset.card_pos.mpr ⟨d', hmem_σ d' hd'U a haU haR hda⟩
      · by_cases hbR : b ∈ R₀
        · exact Finset.card_pos.mpr ⟨a, hmem_σ a haU b hbU hbR hab⟩
        · by_cases hcR : c ∈ R₀
          · exact Finset.card_pos.mpr ⟨a, hmem_σ a haU c hcU hcR hac⟩
          · -- If `a, b, c ∉ R₀`, then `{a, b, c} ⊆ U ∩ I_F(R₀)` contradicts `τ = 2`!
            have h3 : 3 ≤ (U ∩ D.inNbrsOnSet d.F R₀).card :=
              hTU_card ▸ Finset.card_le_card fun z hz => by
                simp only [T_U, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with hz1 | hz2 | hz3
                · rw [hz1]; exact hmem_I a haU haB haR
                · rw [hz2]; exact hmem_I b hbU hbB hbR
                · rw [hz3]; exact hmem_I c hcU hcB hcR
            omega

private lemma transGen_mono_r6 {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b)
    {a b : α} (hab : Relation.TransGen r a b) : Relation.TransGen s a b := by
  induction hab with
  | single h1 => exact Relation.TransGen.single (h _ _ h1)
  | tail _ h1 ih => exact ih.tail (h _ _ h1)

private lemma transGen_of_trans_reflTrans_r6 {α : Type*} {r : α → α → Prop} {a b c : α}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) : Relation.TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hbc ih => exact Relation.TransGen.tail ih hbc

omit [Fintype V] in
/-- Parameterized heavy two-color hole rotation target on any oriented subdigraph `H` with
weight-2 roots `V₂`, acyclic indegree-`≤ 1` chain vertices `W` (`w ∈ {3, 4}`), and indegree-`0`
sources `V₅` (`w = 5`). -/
private lemma heavy_two_color_target_r6 (H : HoleRotation.Digraph V) (hH_ori : H.IsOriented)
    (Hv V₂ W V₅ : Finset V)
    (hV₂_sub : V₂ ⊆ Hv) (hW_sub : W ⊆ Hv) (hV₅_sub : V₅ ⊆ Hv)
    (hdisj_V₂W : Disjoint V₂ W) (hdisj_V₂V₅ : Disjoint V₂ V₅) (hdisj_WV₅ : Disjoint W V₅)
    (hV₂_in : ∀ v ∈ V₂, H.inDegOn Hv v ≤ 2)
    (hW_in : ∀ v ∈ W, H.inDegOn Hv v ≤ 1)
    (hV₅_in : ∀ v ∈ V₅, H.inDegOn Hv v = 0)
    (hW_acyc : H.IsAcyclic W) :
    ∃ R B : Finset V,
      R ⊆ V₂ ∧ B ⊆ V₂ ∧
      H.IsAcyclic B ∧
      H.IsAcyclic (R ∪ W ∪ V₅) ∧
      (∀ S : Finset V, S ⊆ V₂ ∪ W ∪ V₅ → H.IsAcyclic S → S.card ≤ (R ∪ W ∪ V₅).card) ∧
      4 * (V₂ \ (R ∪ B)).card ≤ W.card := by
  let H' : Finset V := V₂ ∪ W ∪ V₅
  have hH'_sub_Hv : H' ⊆ Hv := Finset.union_subset (Finset.union_subset hV₂_sub hW_sub) hV₅_sub
  have hW_unique_in : ∀ w' ∈ W, ∀ u₁ ∈ H', ∀ u₂ ∈ H', H.adj u₁ w' → H.adj u₂ w' → u₁ = u₂ := by
    intro w' hw u₁ hu₁ u₂ hu₂ h1 h2; by_contra hne
    have hcard : 2 ≤ H.inDegOn Hv w' := (Finset.card_pair hne).symm ▸ Finset.card_le_card (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₁, h1⟩
      · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₂, h2⟩)
    have := hW_in w' hw; omega
  let WReachFrom (u x : V) : Prop :=
    u ∈ V₂ ∧ x ∈ W ∧ ∃ x₀ ∈ W, H.adj u x₀ ∧ Relation.ReflTransGen (H.stepIn W) x₀ x
  have hWReach_uniq : ∀ {x u₁ u₂ : V}, WReachFrom u₁ x → WReachFrom u₂ x → u₁ = u₂ := by
    have haux : ∀ {x₁ x₂ u₁ u₂ : V}, u₁ ∈ V₂ → u₂ ∈ V₂ → x₁ ∈ W → x₂ ∈ W →
        H.adj u₁ x₁ → H.adj u₂ x₂ → ∀ {x : V}, Relation.ReflTransGen (H.stepIn W) x₁ x →
        Relation.ReflTransGen (H.stepIn W) x₂ x → u₁ = u₂ := by
      intro x₁ x₂ u₁ u₂ hu₁ hu₂ hx₁ hx₂ h1 h2 x hr1
      induction hr1 with
      | refl =>
        intro hr2; cases hr2 with
        | refl =>
          exact hW_unique_in x₁ hx₁ u₁ (Finset.mem_union_left V₅ (Finset.mem_union_left W hu₁))
            u₂ (Finset.mem_union_left V₅ (Finset.mem_union_left W hu₂)) h1 h2
        | @tail c _ _ hcb =>
          have hEq := hW_unique_in x₁ hx₁ u₁ (Finset.mem_union_left V₅ (Finset.mem_union_left W hu₁))
            c (Finset.mem_union_left V₅ (Finset.mem_union_right V₂ hcb.1)) h1 hcb.2.2
          exact False.elim (Finset.disjoint_left.mp hdisj_V₂W hu₁ (hEq ▸ hcb.1))
      | @tail a b _ hab ih =>
        intro hr2; cases hr2 with
        | refl =>
          have hEq := hW_unique_in x₂ hab.2.1 u₂ (Finset.mem_union_left V₅ (Finset.mem_union_left W hu₂))
            a (Finset.mem_union_left V₅ (Finset.mem_union_right V₂ hab.1)) h2 hab.2.2
          exact False.elim (Finset.disjoint_left.mp hdisj_V₂W hu₂ (hEq ▸ hab.1))
        | @tail c _ hrc hcb =>
          have hac : a = c := hW_unique_in b hab.2.1
            a (Finset.mem_union_left V₅ (Finset.mem_union_right V₂ hab.1))
            c (Finset.mem_union_left V₅ (Finset.mem_union_right V₂ hcb.1)) hab.2.2 hcb.2.2
          exact ih (hac ▸ hrc)
    rintro x u₁ u₂ ⟨hu₁, _, x₁, hx₁, h1, hr1⟩ ⟨hu₂, _, x₂, hx₂, h2, hr2⟩
    exact haux hu₁ hu₂ hx₁ hx₂ h1 h2 hr1 hr2
  let α := {v : V // v ∈ V₂}
  let G : IndegreeFive.LoopDigraph α :=
    { adj := fun u v => H.adj u.1 v.1 ∨ ∃ x ∈ W, H.adj x v.1 ∧ WReachFrom u.1 x }
  let Gb : HoleRotation.Digraph α :=
    { adj := fun u v => H.adj u.1 v.1
      loopless := fun u => H.loopless u.1 }
  have hGb_ori : Gb.IsOriented := fun u v huv hvu => hH_ori u.1 v.1 huv hvu
  have hG_inDeg : ∀ v : α, G.inDeg v ≤ 2 := by
    intro v
    let psi (x : V) : Option α :=
      if hx2 : x ∈ V₂ then some ⟨x, hx2⟩
      else if hex : ∃ u : α, WReachFrom u.1 x then some hex.choose
      else none
    have hsub : (G.inNbrsOn Finset.univ v).image (some : α → Option α) ⊆ (H.inNbrsOn H' v.1).image psi := by
      intro o ho; rcases Finset.mem_image.mp ho with ⟨u, hu, rfl⟩
      rcases (G.mem_inNbrsOn.mp hu).2 with hdir | ⟨x, hxW, hxv, hreach⟩
      · refine Finset.mem_image.mpr ⟨u.1, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₅ (Finset.mem_union_left W u.2), hdir⟩, by simp [psi, u.2]⟩
      · refine Finset.mem_image.mpr ⟨x, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₅ (Finset.mem_union_right V₂ hxW), hxv⟩, ?_⟩
        have hxNot2 : x ∉ V₂ := Finset.disjoint_right.mp hdisj_V₂W hxW
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [psi, hxNot2, ↓reduceDIte, hex]; congr 1; exact Subtype.ext (hWReach_uniq hex.choose_spec hreach)
    calc G.inDeg v
        = ((G.inNbrsOn Finset.univ v).image (some : α → Option α)).card :=
          (Finset.card_image_of_injective _ (Option.some_injective α)).symm
      _ ≤ ((H.inNbrsOn H' v.1).image psi).card := Finset.card_le_card hsub
      _ ≤ (H.inNbrsOn H' v.1).card := Finset.card_image_le
      _ ≤ H.inDegOn Hv v.1 := Finset.card_le_card (Finset.filter_subset_filter _ hH'_sub_Hv)
      _ ≤ 2 := hV₂_in v.1 v.2
  have hG_loops_le : 2 * G.loops.card ≤ W.card := by
    let fib (v : α) : Finset V := W.filter (fun x => WReachFrom v.1 x)
    have hdisj : Set.PairwiseDisjoint (↑G.loops : Set α) fib := fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun x h1 h2 =>
        hne (Subtype.ext (hWReach_uniq (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2))
    have hge2 : ∀ v ∈ G.loops, 2 ≤ (fib v).card := fun v hv => by
      rcases (G.mem_loops.mp hv) with hdir | ⟨x, hxW, hxv, _, _, x₀, hx₀W, hvx₀, hwalk⟩
      · exact False.elim (H.loopless v.1 hdir)
      · have hx_ne : x₀ ≠ x := fun h => hH_ori v.1 x₀ hvx₀ (h ▸ hxv)
        exact (Finset.card_pair hx_ne).symm ▸ Finset.card_le_card fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact Finset.mem_filter.mpr ⟨hx₀W, v.2, hx₀W, z, hx₀W, hvx₀, Relation.ReflTransGen.refl⟩
          · rw [Finset.mem_singleton.mp hz1]; exact Finset.mem_filter.mpr ⟨hxW, v.2, hxW, x₀, hx₀W, hvx₀, hwalk⟩
    calc 2 * G.loops.card = ∑ _v ∈ G.loops, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ G.loops, (fib v).card := Finset.sum_le_sum hge2
      _ = (G.loops.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ W)
  obtain ⟨Rα, Bα, _, hRα_acyc, hBα_acyc, hRα_max, h2h_le⟩ :=
    IndegreeFive.two_color_hole_rotation_loops G Gb hGb_ori (fun _ _ h => Or.inl h) hG_inDeg
  let R : Finset V := Rα.image Subtype.val
  let B : Finset V := Bα.image Subtype.val
  have hR_sub_V₂ : R ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_sub_V₂ : B ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_acyc : H.IsAcyclic B := by
    intro v hv
    have hvB : v ∈ B := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hv2 : v ∈ V₂ := hB_sub_V₂ hvB
    have hmem : ∀ {a : V} (ha : a ∈ V₂), a ∈ B → (⟨a, ha⟩ : α) ∈ Bα := fun {a} ha hB => by
      rcases Finset.mem_image.mp hB with ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨a, ha⟩) ▸ hu
    have hwalk : ∀ {a b : V}, Relation.TransGen (H.stepIn B) a b →
        ∀ (ha : a ∈ V₂) (hb : b ∈ V₂), Relation.TransGen (Gb.stepIn Bα) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab; induction hab with
      | single hxy => intro ha hb; exact Relation.TransGen.single ⟨hmem ha hxy.1, hmem hb hxy.2.1, hxy.2.2⟩
      | @tail y z _ hyz ih =>
        intro ha hb; exact Relation.TransGen.tail (ih ha (hB_sub_V₂ hyz.1)) ⟨hmem (hB_sub_V₂ hyz.1) hyz.1, hmem hb hyz.2.1, hyz.2.2⟩
    exact hBα_acyc ⟨v, hv2⟩ (hwalk hv hv2 hv2)
  have hK'_acyc : H.IsAcyclic (R ∪ W ∪ V₅) := by
    have hRW_acyc : H.IsAcyclic (R ∪ W) := by
      intro v hv; obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
      by_cases hhasR : ∃ i < k, f i ∈ R
      · rcases hhasR with ⟨i₀, hi₀, hfi₀R⟩
        let g : ℕ → V := fun t => f ((i₀ + t) % k)
        have hg_step : ∀ t : ℕ, g t ∈ R ∪ W ∧ g (t + 1) ∈ R ∪ W ∧ H.adj (g t) (g (t + 1)) := fun t => by
          have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk; have hs := hstep ((i₀ + t) % k) hlt
          by_cases hlast : (i₀ + t) % k + 1 < k
          · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
              rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
              conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
              rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
            simpa only [g, hmod, HoleRotation.Digraph.stepIn] using hs
          · have hlast' : (i₀ + t) % k + 1 = k := by omega
            have hmod : (i₀ + (t + 1)) % k = 0 := by
              have hdm := Nat.div_add_mod (i₀ + t) k
              have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
              rw [hmul, Nat.mul_mod_right]
            rw [hlast', hfk, ← hf0] at hs; simpa only [g, hmod, HoleRotation.Digraph.stepIn] using hs
        have hg0 : g 0 ∈ R := by simpa only [g, add_zero, Nat.mod_eq_of_lt hi₀] using hfi₀R
        have hgk : g k = g 0 := by dsimp only [g]; rw [Nat.add_mod_right, add_zero]
        have hmemR : ∀ {a : V} (ha : a ∈ V₂), a ∈ R → (⟨a, ha⟩ : α) ∈ Rα := fun {a} ha hR => by
          rcases Finset.mem_image.mp hR with ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨a, ha⟩) ▸ hu
        have hbridge : ∀ n : ℕ, ∀ t : ℕ, (hgt : g t ∈ R) → (hgt' : g (t + n) ∈ R) →
            0 < n → Relation.TransGen (G.stepIn Rα) ⟨g t, hR_sub_V₂ hgt⟩ ⟨g (t + n), hR_sub_V₂ hgt'⟩ := by
          intro n; induction n using Nat.strong_induction_on with
          | h n ihn =>
            intro t hgt hgt' hn
            by_cases hmid : ∃ s : ℕ, 0 < s ∧ s < n ∧ g (t + s) ∈ R
            · rcases hmid with ⟨s, hs0, hsn, hgs⟩
              have h1 := ihn s hsn t hgt hgs hs0
              have hgt2 : g (t + s + (n - s)) ∈ R := by rw [add_assoc, Nat.add_sub_cancel' hsn.le]; exact hgt'
              have h2 := ihn (n - s) (by omega) (t + s) hgs hgt2 (by omega)
              have heq : (⟨g (t + s + (n - s)), hR_sub_V₂ hgt2⟩ : α) = ⟨g (t + n), hR_sub_V₂ hgt'⟩ :=
                Subtype.ext (congrArg g (by omega))
              exact h1.trans (heq ▸ h2)
            · push Not at hmid
              apply Relation.TransGen.single
              refine ⟨hmemR (hR_sub_V₂ hgt) hgt, hmemR (hR_sub_V₂ hgt') hgt', ?_⟩
              by_cases hn1 : n = 1
              · subst hn1; exact Or.inl (hg_step t).2.2
              · right
                have hallW : ∀ s : ℕ, 0 < s → s < n → g (t + s) ∈ W := fun s hs0 hsn =>
                  (Finset.mem_union.mp (hg_step (t + s)).1).resolve_left (hmid s hs0 hsn)
                have hwalkW : ∀ m : ℕ, 1 ≤ m → m < n →
                    Relation.ReflTransGen (H.stepIn W) (g (t + 1)) (g (t + m)) := fun m hm1 hmn => by
                  induction m with
                  | zero => omega
                  | succ m ihm =>
                    by_cases hm0 : m = 0
                    · subst hm0; exact Relation.ReflTransGen.refl
                    · exact Relation.ReflTransGen.tail (ihm (by omega) (by omega))
                        ⟨hallW m (by omega) (by omega), hallW (m + 1) (by omega) hmn,
                          by rw [show t + (m + 1) = (t + m) + 1 by omega]; exact (hg_step (t + m)).2.2⟩
                refine ⟨g (t + (n - 1)), hallW (n - 1) (by omega) (by omega),
                  by dsimp only; rw [show t + n = (t + (n - 1)) + 1 by omega]; exact (hg_step (t + (n - 1))).2.2,
                  hR_sub_V₂ hgt, hallW (n - 1) (by omega) (by omega),
                  g (t + 1), hallW 1 (by omega) (by omega), (hg_step t).2.2,
                  hwalkW (n - 1) (by omega) (by omega)⟩
        have hgk0 : g (0 + k) ∈ R := by rw [zero_add, hgk]; exact hg0
        have hcyc := hbridge k 0 hg0 hgk0 hk
        have heq : (⟨g (0 + k), hR_sub_V₂ hgk0⟩ : α) = ⟨g 0, hR_sub_V₂ hg0⟩ :=
          Subtype.ext (by dsimp only; rw [zero_add, hgk])
        exact hRα_acyc ⟨g 0, hR_sub_V₂ hg0⟩ (heq ▸ hcyc)
      · push Not at hhasR
        have hallW : ∀ i < k, f i ∈ W := fun i hi =>
          (Finset.mem_union.mp (hstep i hi).1).resolve_left (hhasR i hi)
        apply hW_acyc v; rw [HoleRotation.Digraph.transGen_iff_exists_walk]
        refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallW i hi, ?_, (hstep i hi).2.2⟩⟩
        by_cases hlt : i + 1 < k
        · exact hallW (i + 1) hlt
        · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallW 0 hk
    have hV₅_acyc : H.IsAcyclic V₅ := fun v hv => by
      have hex : ∃ u ∈ V₅, H.adj u v := by cases hv with | single h => exact ⟨v, h.1, h.2.2⟩ | tail _ h => exact ⟨_, h.1, h.2.2⟩
      rcases hex with ⟨u, hu, huv⟩
      have hv5 : v ∈ V₅ := by cases hv with | single h => exact h.2.1 | tail _ h => exact h.2.1
      have hpos : 0 < H.inDegOn Hv v := Finset.card_pos.mpr ⟨u, H.mem_inNbrsOn.mpr ⟨hV₅_sub hu, huv⟩⟩
      have := hV₅_in v hv5; omega
    rw [Finset.union_comm (R ∪ W) V₅]
    refine isAcyclic_union_of_no_back_arcs H hV₅_acyc hRW_acyc fun b hb a ha hadj => ?_
    have hbHv : b ∈ Hv := (Finset.mem_union.mp hb).elim (fun hR => hV₂_sub (hR_sub_V₂ hR)) (fun hW => hW_sub hW)
    have hpos : 0 < H.inDegOn Hv a := Finset.card_pos.mpr ⟨b, H.mem_inNbrsOn.mpr ⟨hbHv, hadj⟩⟩
    have := hV₅_in a ha; omega
  have hK'_max : ∀ S : Finset V, S ⊆ H' → H.IsAcyclic S → S.card ≤ (R ∪ W ∪ V₅).card := by
    intro S hSH' hS_acyc
    have hK'_card : (R ∪ W ∪ V₅).card = R.card + W.card + V₅.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_V₂V₅.mono_left hR_sub_V₂, hdisj_WV₅⟩),
        Finset.card_union_of_disjoint (hdisj_V₂W.mono_left hR_sub_V₂)]
    let Wmiss : Finset V := W \ S
    let Del : Finset α := Finset.univ.filter (fun u : α => ∃ x ∈ Wmiss, WReachFrom u.1 x)
    let RS : Finset α := Finset.univ.filter (fun u : α => u.1 ∈ S ∧ u ∉ Del)
    have hDel_le : Del.card ≤ Wmiss.card := by
      let f : α → V := fun u => if h : u ∈ Del then (Finset.mem_filter.mp h).2.choose else u.1
      have hsub : Del.image f ⊆ Wmiss := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        simp only [f, hu, ↓reduceDIte]; exact (Finset.mem_filter.mp hu).2.choose_spec.1
      have hinj : Set.InjOn f ↑Del := fun u₁ hu₁ u₂ hu₂ hEq => by
        simp only [f, Finset.mem_coe.mp hu₁, Finset.mem_coe.mp hu₂, ↓reduceDIte] at hEq
        exact Subtype.ext (hWReach_uniq (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2.choose_spec.2
          (hEq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2.choose_spec.2))
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
    have hRS_acyc : G.IsAcyclic RS := by
      intro u hu
      have hstep_lift : ∀ a b : α, G.stepIn RS a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b ⟨haRS, hbRS, hadj⟩
        have haS := (Finset.mem_filter.mp haRS).2.1; have hbS := (Finset.mem_filter.mp hbRS).2.1
        have haNotDel := (Finset.mem_filter.mp haRS).2.2
        rcases hadj with hdir | ⟨x, hxW, hxb, _, _, x₀, hx₀W, hax₀, hwalk⟩
        · exact Relation.TransGen.single ⟨haS, hbS, hdir⟩
        · have hall_in_S : ∀ {y : V}, Relation.ReflTransGen (H.stepIn W) x₀ y → y ∈ S := fun hry => by
            by_contra hyNotS
            exact haNotDel (Finset.mem_filter.mpr ⟨Finset.mem_univ a, _,
              Finset.mem_sdiff.mpr ⟨by cases hry with | refl => exact hx₀W | tail _ h => exact h.2.1, hyNotS⟩,
              a.2, by cases hry with | refl => exact hx₀W | tail _ h => exact h.2.1, x₀, hx₀W, hax₀, hry⟩)
          have hliftW : ∀ {y : V}, Relation.ReflTransGen (H.stepIn W) x₀ y → Relation.ReflTransGen (H.stepIn S) x₀ y := by
            intro y hry; induction hry with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q hrp hpq ih =>
              exact Relation.ReflTransGen.tail ih ⟨hall_in_S hrp, hall_in_S (Relation.ReflTransGen.tail hrp hpq), hpq.2.2⟩
          exact Relation.TransGen.tail (transGen_of_trans_reflTrans_r6
            (Relation.TransGen.single ⟨haS, hall_in_S Relation.ReflTransGen.refl, hax₀⟩) (hliftW hwalk))
            ⟨hall_in_S hwalk, hbS, hxb⟩
      have hlift : ∀ {a b : α}, Relation.TransGen (G.stepIn RS) a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab; induction hab with
        | single h => exact hstep_lift _ _ h
        | tail _ h ih => exact ih.trans (hstep_lift _ _ h)
      exact hS_acyc u.1 (hlift hu)
    have hRS_le_R : RS.card ≤ R.card := by
      have h1 := hRα_max RS hRS_acyc
      have h2 : R.card = Rα.card := Finset.card_image_of_injective Rα Subtype.val_injective; omega
    have hSV₂_le : (S ∩ V₂).card ≤ RS.card + Del.card := by
      have hsub : S ∩ V₂ ⊆ (RS ∪ Del).image Subtype.val := fun z hz => by
        rcases Finset.mem_inter.mp hz with ⟨hzS, hz2⟩
        by_cases hD : (⟨z, hz2⟩ : α) ∈ Del
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_right RS hD, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_left Del
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hD⟩), rfl⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (Finset.card_union_le RS Del)
    have hS_split : S.card = (S ∩ V₂).card + (S ∩ W).card + (S ∩ V₅).card := by
      have hEq : S = (S ∩ V₂) ∪ (S ∩ W) ∪ (S ∩ V₅) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hzS => by
            rcases Finset.mem_union.mp (hSH' hzS) with h1 | h5
            · rcases Finset.mem_union.mp h1 with h2 | hW
              · exact Or.inl (Or.inl ⟨hzS, h2⟩)
              · exact Or.inl (Or.inr ⟨hzS, hW⟩)
            · exact Or.inr ⟨hzS, h5⟩,
          fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
      conv_lhs => rw [hEq]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hdisj_V₂V₅.mono Finset.inter_subset_right Finset.inter_subset_right,
             hdisj_WV₅.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
        Finset.card_union_of_disjoint (hdisj_V₂W.mono Finset.inter_subset_right Finset.inter_subset_right)]
    have hW_split : (S ∩ W).card + Wmiss.card = W.card := by
      have h := Finset.card_sdiff_add_card_inter W S; rw [Finset.inter_comm] at h; dsimp only [Wmiss]; omega
    have hSV₅_le : (S ∩ V₅).card ≤ V₅.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hholes_card : (V₂ \ (R ∪ B)).card ≤ (Finset.univ \ (Rα ∪ Bα)).card := by
    have hsub : V₂ \ (R ∪ B) ⊆ (Finset.univ \ (Rα ∪ Bα)).image Subtype.val := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hv2, hvNotRB⟩
      refine Finset.mem_image.mpr ⟨⟨v, hv2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvα => ?_⟩, rfl⟩
      rcases Finset.mem_union.mp hvα with hR | hB
      · exact hvNotRB (Finset.mem_union_left B (Finset.mem_image.mpr ⟨⟨v, hv2⟩, hR, rfl⟩))
      · exact hvNotRB (Finset.mem_union_right R (Finset.mem_image.mpr ⟨⟨v, hv2⟩, hB, rfl⟩))
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2h_le' : 2 * (Finset.univ \ (Rα ∪ Bα)).card ≤ G.loops.card := by convert h2h_le
  have h4h : 4 * (V₂ \ (R ∪ B)).card ≤ W.card := calc
    4 * (V₂ \ (R ∪ B)).card ≤ 4 * (Finset.univ \ (Rα ∪ Bα)).card := Nat.mul_le_mul_left 4 hholes_card
    _ = 2 * (2 * (Finset.univ \ (Rα ∪ Bα)).card) := by ring
    _ ≤ 2 * G.loops.card := Nat.mul_le_mul_left 2 h2h_le'
    _ ≤ W.card := hG_loops_le
  exact ⟨R, B, hR_sub_V₂, hB_sub_V₂, hB_acyc, hK'_acyc, hK'_max, h4h⟩

/-- Heavy target lemma on `H₀` with UNRESTRICTED `W₄ ∪ W₅` (`d⁻_{D^a[H₀]}(v) ≤ 4 - w(v)` assumed
solely for `w ∈ {2, 3}`, automatically `≤ 1` on `W₄` and `= 0` on `W₅`, and ZERO pure `W₄` cycles
inside `H₀` because `Cyc₄` was already peeled!). -/
private lemma heavy_target_mixed_U1_unrestricted (D : HoleRotation.Digraph V) (w : V → ℕ) (H₀ : Finset V)
    (hH₀_w : ∀ v ∈ H₀, 2 ≤ w v ∧ w v ≤ 5)
    (hV₂_in : ∀ v ∈ H₀, w v = 2 → D.asym.inDegOn H₀ v ≤ 2)
    (hU₁_in : ∀ v ∈ H₀, (w v = 3 ∨ w v = 4) → D.asym.inDegOn H₀ v ≤ 1)
    (hV₅_in : ∀ v ∈ H₀, w v = 5 → D.asym.inDegOn H₀ v = 0)
    (hno_pure_W4_cyc : ∀ v ∈ H₀, w v = 4 → ¬ Relation.TransGen (D.asym.stepIn (H₀.filter (fun u => w u = 4))) v v) :
    ∃ (N : Finset V) (orbits : Finset (Finset V)) (K_H₀ : Finset V) (U₁' : Finset V) (r : ℕ),
      N ⊆ H₀ ∧
      (∀ O ∈ orbits, O ⊆ H₀ ∧ 3 ≤ O.card ∧ (∀ v ∈ O, w v = 3 ∨ w v = 4) ∧ (∃ v ∈ O, w v = 3)) ∧
      Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id ∧
      Disjoint N (orbits.biUnion id) ∧
      N ∪ orbits.biUnion id = H₀ ∧
      U₁' ⊆ N ∧
      (∀ v ∈ U₁', w v = 3 ∨ w v = 4) ∧
      4 * r ≤ U₁'.card ∧
      K_H₀ ⊆ H₀ ∧
      D.asym.IsAcyclic K_H₀ ∧
      -- Guarantee on `N`:
      (∀ F R₀ : Finset V, H₀ ⊆ F → R₀ ⊆ F → D.IsIndep R₀ → K_H₀ ⊆ D.closedInOn F R₀ →
        ∑ v ∈ N, (w v - 1) ≤ (∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1)) + (N ∩ D.inNbrsOnSet F R₀).card + r ∧
        2 * U₁'.card ≤ ∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1)) ∧
      -- Guarantee on each `O ∈ orbits` (picking a weight-3 representative `r_O ∈ O`!):
      (∀ O ∈ orbits, ∀ F R₀ : Finset V, H₀ ⊆ F → R₀ ⊆ F → D.IsIndep R₀ → K_H₀ ⊆ D.closedInOn F R₀ →
        (∑ v ∈ O, (w v - 1)) - 2 ≤ ∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) ∧
        (O ⊆ D.closedInOn F R₀ ∨
          (1 ≤ (O ∩ D.inNbrsOnSet F R₀).card ∧
            ((O ∩ D.inNbrsOnSet F R₀).card = 1 → 1 ≤ (O ∩ D.inNbrsOnSet F (R₀ ∩ H₀)).card)))) ∧
      -- Pure weight-3 triangle global boost (for `O ∈ orbits` with `|O| = 3` and all `w = 3`):
      (∀ O ∈ orbits, O.card = 3 → (∀ v ∈ O, w v = 3) →
        ∀ K Qs : Finset V, D.IsKernelPerfect K → D.IsIndep Qs → K ∩ O ⊆ D.closedIn Qs →
          5 * (K ∩ O).card ≤ 2 * ((∑ v ∈ O ∩ D.closedIn Qs, (w v - 1)) + (O ∩ D.inNbrsSet Qs).card)) := by
  let H := D.asym
  let U₁ : Finset V := H₀.filter (fun v => w v = 3 ∨ w v = 4)
  let Cyc : Finset V := U₁.filter (fun v => Relation.TransGen (H.stepIn U₁) v v)
  let N : Finset V := H₀ \ Cyc
  have hU₁_sub : U₁ ⊆ H₀ := Finset.filter_subset _ H₀
  have hCyc_sub_U₁ : Cyc ⊆ U₁ := Finset.filter_subset _ U₁
  have hCyc_sub_H₀ : Cyc ⊆ H₀ := hCyc_sub_U₁.trans hU₁_sub
  have hN_sub_H₀ : N ⊆ H₀ := Finset.sdiff_subset
  have hCyc_uniq : ∀ v ∈ Cyc, ∃! u, u ∈ H₀ ∧ H.adj u v := by
    intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvU, hcyc⟩
    have hex : ∃ u ∈ U₁, H.adj u v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail u _ _ huv => exact ⟨u, huv.1, huv.2.2⟩
    rcases hex with ⟨u, huU, huv⟩
    refine ⟨u, ⟨hU₁_sub huU, huv⟩, fun u' ⟨hu'H, hu'v⟩ => ?_⟩
    by_contra hne
    have h2 : 2 ≤ H.inDegOn H₀ v := (Finset.card_pair hne).symm ▸ Finset.card_le_card (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact H.mem_inNbrsOn.mpr ⟨hu'H, hu'v⟩
      · rw [Finset.mem_singleton.mp hz']; exact H.mem_inNbrsOn.mpr ⟨hU₁_sub huU, huv⟩)
    have := hU₁_in v (hU₁_sub hvU) (Finset.mem_filter.mp hvU).2; change H.inDegOn H₀ v ≤ 1 at this; omega
  have hCyc_pred_in : ∀ v ∈ Cyc, ∀ u ∈ H₀, H.adj u v → u ∈ Cyc := fun v hv u huH huv => by
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have hex : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv => exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex with ⟨w', hwC, hwv⟩
    have huniq := (hCyc_uniq v hv).choose_spec
    have heq : u = w' := (huniq.2 u ⟨huH, huv⟩).trans (huniq.2 w' ⟨hCyc_sub_H₀ hwC, hwv⟩).symm
    exact heq ▸ hwC
  let predC : {v // v ∈ Cyc} → {v // v ∈ Cyc} := fun v =>
    ⟨(hCyc_uniq v.1 v.2).choose, hCyc_pred_in v.1 v.2 _ (hCyc_uniq v.1 v.2).choose_spec.1.1 (hCyc_uniq v.1 v.2).choose_spec.1.2⟩
  have hpred_adj : ∀ v : {v // v ∈ Cyc}, H.adj (predC v).1 v.1 := fun v => (hCyc_uniq v.1 v.2).choose_spec.1.2
  have hpred_surj : Function.Surjective predC := fun u => by
    have hcyc := (Finset.mem_filter.mp u.2).2
    obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hcyc
    have h1 : H.stepIn U₁ u.1 (f 1) := by rw [← hf0]; exact hfstep 0 hk
    have hf1_cyc : Relation.TransGen (H.stepIn U₁) (f 1) (f 1) := by
      by_cases hk1 : k = 1
      · subst hk1; rw [hfk] at h1; exact False.elim (H.loopless _ h1.2.2)
      · exact Relation.TransGen.tail (HoleRotation.Digraph.transGen_iff_exists_walk.mpr
          ⟨k - 1, fun i => f (i + 1), by omega, rfl, by dsimp only; rw [show k - 1 + 1 = k by omega, hfk],
            fun i hi => hfstep (i + 1) (by omega)⟩) h1
    have hvC : f 1 ∈ Cyc := Finset.mem_filter.mpr ⟨h1.2.1, hf1_cyc⟩
    exact ⟨⟨f 1, hvC⟩, Subtype.ext (((hCyc_uniq (f 1) hvC).choose_spec.2 u.1 ⟨hCyc_sub_H₀ u.2, h1.2.2⟩).symm)⟩
  let predEq : Equiv.Perm {v // v ∈ Cyc} := Equiv.ofBijective predC ⟨Finite.injective_iff_surjective.mpr hpred_surj, hpred_surj⟩
  let succC : Equiv.Perm {v // v ∈ Cyc} := predEq.symm
  have hsucc_adj : ∀ u : {v // v ∈ Cyc}, H.adj u.1 (succC u).1 := fun u => by
    have h := hpred_adj (succC u); change H.adj (predEq (succC u)).1 (succC u).1 at h; rwa [predEq.apply_symm_apply u] at h
  let orb (v : {v // v ∈ Cyc}) : Finset V := Cyc.filter (fun w' => ∃ hw : w' ∈ Cyc, ∃ k : ℕ, (succC^[k]) v = ⟨w', hw⟩)
  have horb_self : ∀ v, v.1 ∈ orb v := fun v => Finset.mem_filter.mpr ⟨v.2, v.2, 0, rfl⟩
  have horb_sub_Cyc : ∀ v, orb v ⊆ Cyc := fun v => Finset.filter_subset _ Cyc
  have horb_closed_succ : ∀ v u, u.1 ∈ orb v → (succC u).1 ∈ orb v := fun v u hu => by
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, k, hk⟩
    exact Finset.mem_filter.mpr ⟨(succC u).2, (succC u).2, k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have horb_eq_or_disj : ∀ v₁ v₂, orb v₁ = orb v₂ ∨ Disjoint (orb v₁) (orb v₂) := fun v₁ v₂ => by
    by_cases hd : Disjoint (orb v₁) (orb v₂)
    · exact Or.inr hd
    · left; rw [Finset.not_disjoint_iff] at hd; rcases hd with ⟨z, hz1, hz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨_, k₁, hk₁⟩; rcases (Finset.mem_filter.mp hz2).2 with ⟨_, k₂, hk₂⟩
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm_r6 succC v₁ k₁; obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm_r6 succC v₂ k₂
      rw [hk₁] at hm₁; rw [hk₂] at hm₂
      ext w'; simp only [orb, Finset.mem_filter]
      exact ⟨fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₁ + k₂, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₂, hm₁, hk]⟩,
        fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₂ + k₁, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hm₂, hk]⟩⟩
  let orbits : Finset (Finset V) := (Finset.univ : Finset {v // v ∈ Cyc}).image orb
  have horbits_disj : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id := fun O₁ hO₁ O₂ hO₂ hne => by
    rcases Finset.mem_image.mp hO₁ with ⟨v₁, _, rfl⟩; rcases Finset.mem_image.mp hO₂ with ⟨v₂, _, rfl⟩
    exact (horb_eq_or_disj v₁ v₂).resolve_left hne
  have horbits_bi : orbits.biUnion id = Cyc := by
    ext v; simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, hv⟩ => horb_sub_Cyc u hv, fun hv => ⟨orb ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, horb_self ⟨v, hv⟩⟩⟩
  have horbits_card3 : ∀ O ∈ orbits, 3 ≤ O.card := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    let v₁ := succC v; let v₂ := succC v₁
    have h01 : v.1 ≠ v₁.1 := fun h => H.loopless v.1 (by have := hsucc_adj v; rwa [← h] at this)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (by have := hsucc_adj v₁; rwa [← h] at this)
    have h02 : v.1 ≠ v₂.1 := fun h => D.asym_isOriented v.1 v₁.1 (hsucc_adj v) (by have := hsucc_adj v₁; rwa [← h] at this)
    have hsub : ({v.1, v₁.1, v₂.1} : Finset V) ⊆ orb v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1; · exact horb_self v
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2; · exact horb_closed_succ v v (horb_self v)
        · rw [Finset.mem_singleton.mp hz2]; exact horb_closed_succ v v₁ (horb_closed_succ v v (horb_self v))
    have hc3 : ({v.1, v₁.1, v₂.1} : Finset V).card = 3 := by rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    exact hc3 ▸ Finset.card_le_card hsub
  -- Every orbit `O ∈ orbits` MUST contain at least one vertex of weight `3` (else `O` is a pure `W₄` cycle)!
  have horbits_has_w3 : ∀ O ∈ orbits, ∃ v ∈ O, w v = 3 := by
    intro O hO; by_contra hno; push Not at hno
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    have hall4 : ∀ x ∈ orb v, w x = 4 := fun x hx =>
      ((Finset.mem_filter.mp (hCyc_sub_U₁ (horb_sub_Cyc v hx))).2).resolve_left (hno x hx)
    obtain ⟨p, hp_pos, hper⟩ := perm_exists_period_r6 succC v
    have hwalk : Relation.TransGen (H.stepIn (H₀.filter (fun u => w u = 4))) v.1 v.1 := by
      rw [HoleRotation.Digraph.transGen_iff_exists_walk]
      refine ⟨p, fun i => ((succC^[i]) v).1, hp_pos, rfl, congrArg Subtype.val hper, fun i _ => ?_⟩
      have hm1 : ((succC^[i]) v).1 ∈ orb v := Finset.mem_filter.mpr ⟨((succC^[i]) v).2, ((succC^[i]) v).2, i, rfl⟩
      have hm2 : ((succC^[i + 1]) v).1 ∈ orb v := Finset.mem_filter.mpr ⟨((succC^[i + 1]) v).2, ((succC^[i + 1]) v).2, i + 1, rfl⟩
      refine ⟨Finset.mem_filter.mpr ⟨hCyc_sub_H₀ (horb_sub_Cyc v hm1), hall4 _ hm1⟩,
        Finset.mem_filter.mpr ⟨hCyc_sub_H₀ (horb_sub_Cyc v hm2), hall4 _ hm2⟩, ?_⟩
      dsimp only; rw [Function.iterate_succ_apply']; exact hsucc_adj _
    exact hno_pure_W4_cyc v.1 (hCyc_sub_H₀ v.2) (hall4 v.1 (horb_self v)) hwalk
  -- Choose a WEIGHT-3 representative `rep O hO ∈ O` for each `O ∈ orbits`!
  let rep (O : Finset V) (hO : O ∈ orbits) : V := (horbits_has_w3 O hO).choose
  have hrep_mem : ∀ O hO, rep O hO ∈ O := fun O hO => (horbits_has_w3 O hO).choose_spec.1
  have hrep_w3 : ∀ O hO, w (rep O hO) = 3 := fun O hO => (horbits_has_w3 O hO).choose_spec.2
  let Reps : Finset V := orbits.attach.image (fun O => rep O.1 O.2)
  let T_orb : Finset V := Cyc \ Reps
  have hTorb_acyc : H.IsAcyclic T_orb := by
    intro v hv; obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
    have hf0C : f 0 ∈ Cyc := (Finset.mem_sdiff.mp (hfstep 0 hk).1).1
    have hstep_succ : ∀ i < k, ∃ (h1 : f i ∈ Cyc) (h2 : f (i + 1) ∈ Cyc), succC ⟨f i, h1⟩ = ⟨f (i + 1), h2⟩ := fun i hi => by
      have hs := hfstep i hi; have h1 := (Finset.mem_sdiff.mp hs.1).1; have h2 := (Finset.mem_sdiff.mp hs.2.1).1
      have hpred : predC ⟨f (i + 1), h2⟩ = ⟨f i, h1⟩ := Subtype.ext ((hCyc_uniq (f (i + 1)) h2).choose_spec.2 (f i) ⟨hCyc_sub_H₀ h1, hs.2.2⟩).symm
      exact ⟨h1, h2, by rw [← hpred]; exact predEq.symm_apply_apply _⟩
    have hiter : ∀ t ≤ k, ∃ ht : f t ∈ Cyc, (succC^[t]) ⟨f 0, hf0C⟩ = ⟨f t, ht⟩ := fun t => by
      induction t with
      | zero => intro _; exact ⟨hf0C, rfl⟩
      | succ t ih => intro htk; obtain ⟨_, hteq⟩ := ih (by omega); obtain ⟨_, ht1C, hs1⟩ := hstep_succ t (by omega)
                     exact ⟨ht1C, by rw [Function.iterate_succ_apply', hteq]; exact hs1⟩
    have hper : (succC^[k]) ⟨f 0, hf0C⟩ = ⟨f 0, hf0C⟩ := by obtain ⟨_, hkeq⟩ := hiter k le_rfl; exact hkeq.trans (Subtype.ext (hfk.trans hf0.symm))
    have hmul : ∀ q : ℕ, (succC^[q * k]) ⟨f 0, hf0C⟩ = ⟨f 0, hf0C⟩ := fun q => by
      induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
    let O₀ := orb ⟨f 0, hf0C⟩; have hO₀ : O₀ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
    rcases (Finset.mem_filter.mp (hrep_mem O₀ hO₀)).2 with ⟨_, m, hm⟩
    have hmod : (succC^[m]) ⟨f 0, hf0C⟩ = (succC^[m % k]) ⟨f 0, hf0C⟩ := by
      conv_lhs => rw [← Nat.div_add_mod m k, add_comm, mul_comm, Function.iterate_add_apply, hmul]
    have hlt := Nat.mod_lt m hk; obtain ⟨_, heq⟩ := hiter (m % k) (le_of_lt hlt)
    have hrmT : rep O₀ hO₀ ∈ T_orb := by
      have h1 : f (m % k) ∈ T_orb := (hfstep (m % k) hlt).1
      have h2 : rep O₀ hO₀ = f (m % k) := congrArg Subtype.val (hm.symm.trans (hmod.trans heq))
      rwa [h2]
    exact (Finset.mem_sdiff.mp hrmT).2 (Finset.mem_image.mpr ⟨⟨O₀, hO₀⟩, Finset.mem_attach _ _, rfl⟩)
  -- Direct 2-color hole-rotation contraction of acyclic `U₁' := U₁ \ Cyc` onto `V₂` inside `N = H₀ \ Cyc`!
  let V₂ : Finset V := H₀.filter (fun v => w v = 2)
  let U₁' : Finset V := U₁ \ Cyc
  let V₅ : Finset V := H₀.filter (fun v => w v = 5)
  have hV₂_sub : V₂ ⊆ H₀ := Finset.filter_subset _ H₀
  have hU₁'_sub : U₁' ⊆ H₀ := Finset.sdiff_subset.trans hU₁_sub
  have hV₅_sub : V₅ ⊆ H₀ := Finset.filter_subset _ H₀
  have hdisj_V₂U₁' : Disjoint V₂ U₁' := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2; omega
  have hdisj_V₂V₅ : Disjoint V₂ V₅ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_U₁'V₅ : Disjoint U₁' V₅ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hU₁'_acyc : H.IsAcyclic U₁' := fun v hv => by
    have hvU₁' : v ∈ U₁' := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hcyc : Relation.TransGen (H.stepIn U₁) v v :=
      transGen_mono_r6 (fun _ _ h => ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2.1).1, h.2.2⟩) hv
    exact (Finset.mem_sdiff.mp hvU₁').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvU₁').1, hcyc⟩)
  have hN_eq : N = V₂ ∪ U₁' ∪ V₅ := by
    ext v; simp only [N, V₂, U₁', V₅, U₁, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hvH, hvNotC⟩; have := hH₀_w v hvH
      rcases (show w v = 2 ∨ (w v = 3 ∨ w v = 4) ∨ w v = 5 by omega) with h2 | h34 | h5
      · exact Or.inl (Or.inl ⟨hvH, h2⟩)
      · exact Or.inl (Or.inr ⟨⟨hvH, h34⟩, hvNotC⟩)
      · exact Or.inr ⟨hvH, h5⟩
    · rintro ((⟨hvH, h2⟩ | ⟨⟨hvH, _⟩, hvNotC⟩) | ⟨hvH, h5⟩)
      · exact ⟨hvH, fun hvC => by have := (Finset.mem_filter.mp (hCyc_sub_U₁ hvC)).2; omega⟩
      · exact ⟨hvH, hvNotC⟩
      · exact ⟨hvH, fun hvC => by have := (Finset.mem_filter.mp (hCyc_sub_U₁ hvC)).2; omega⟩
  obtain ⟨R, B, hR_sub_V₂, hB_sub_V₂, hB_acyc, hK'_acyc, hK'_max, h4r_le⟩ :=
    heavy_two_color_target_r6 H D.asym_isOriented H₀ V₂ U₁' V₅ hV₂_sub hU₁'_sub hV₅_sub
      hdisj_V₂U₁' hdisj_V₂V₅ hdisj_U₁'V₅
      (fun v hv => hV₂_in v (hV₂_sub hv) (Finset.mem_filter.mp hv).2)
      (fun v hv => hU₁_in v (hU₁'_sub hv) (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2)
      (fun v hv => hV₅_in v (hV₅_sub hv) (Finset.mem_filter.mp hv).2)
      hU₁'_acyc
  let K' : Finset V := R ∪ U₁' ∪ V₅
  let K_H₀ : Finset V := K' ∪ T_orb
  have hK'_sub_N : K' ⊆ N := by
    rw [hN_eq]; exact Finset.union_subset (Finset.union_subset
      (hR_sub_V₂.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left)) Finset.subset_union_right
  have hK_H₀_sub : K_H₀ ⊆ H₀ := Finset.union_subset (hK'_sub_N.trans hN_sub_H₀) (Finset.sdiff_subset.trans hCyc_sub_H₀)
  have hK_H₀_acyc : H.IsAcyclic K_H₀ := by
    dsimp only [K_H₀]; rw [Finset.union_comm]
    refine isAcyclic_union_of_no_back_arcs H hTorb_acyc hK'_acyc fun b hb a ha hadj => ?_
    exact (Finset.mem_sdiff.mp (hK'_sub_N hb)).2
      (hCyc_pred_in a (Finset.mem_sdiff.mp ha).1 b (hN_sub_H₀ (hK'_sub_N hb)) hadj)
  have horb_sub_Cyc_mem : ∀ O ∈ orbits, O ⊆ Cyc := fun O hO => by
    rw [← horbits_bi]; exact Finset.subset_biUnion_of_mem id hO
  have hdisj_NCyc : Disjoint N Cyc := Finset.disjoint_sdiff.symm
  have hunion_NCyc : N ∪ Cyc = H₀ := Finset.sdiff_union_of_subset hCyc_sub_H₀
  refine ⟨N, orbits, K_H₀, U₁', (V₂ \ (R ∪ B)).card, hN_sub_H₀,
    fun O hO => ⟨(horb_sub_Cyc_mem O hO).trans hCyc_sub_H₀, horbits_card3 O hO,
      fun v hv => (Finset.mem_filter.mp (hCyc_sub_U₁ (horb_sub_Cyc_mem O hO hv))).2,
      horbits_has_w3 O hO⟩,
    horbits_disj, horbits_bi.symm ▸ hdisj_NCyc, horbits_bi.symm ▸ hunion_NCyc,
    by rw [hN_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left,
    fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2,
    h4r_le, hK_H₀_sub, hK_H₀_acyc, ?_, ?_, ?_⟩
  · -- Guarantee on `N`:
    intro F R₀ hH₀F hR₀F hR₀_ind hK_cov
    have hK'_cov : K' ⊆ D.closedInOn F R₀ := Finset.subset_union_left.trans hK_cov
    have hU₁'_cov : U₁' ⊆ N ∩ D.closedInOn F R₀ := fun v hv =>
      Finset.mem_inter.mpr ⟨by rw [hN_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hv),
        hK'_cov (Finset.mem_union_left _ (Finset.mem_union_right _ hv))⟩
    have h2U₁' : 2 * U₁'.card ≤ ∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) := by
      calc 2 * U₁'.card = ∑ _v ∈ U₁', 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U₁', (w v - 1) := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; omega
        _ ≤ ∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) := Finset.sum_le_sum_of_subset hU₁'_cov
    let M : Finset V := N \ D.closedInOn F R₀
    have hM_sub_V₂ : M ⊆ V₂ := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvNotB⟩
      rw [hN_eq] at hvN
      rcases Finset.mem_union.mp hvN with h1 | h5
      · rcases Finset.mem_union.mp h1 with h2 | hU
        · exact h2
        · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_left _ (Finset.mem_union_right _ hU))))
      · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_right _ h5)))
    have hMB_acyc : H.IsAcyclic ((K' ∩ R₀) ∪ (M ∩ B)) := by
      refine isAcyclic_union_of_no_back_arcs H
        (H.isAcyclic_of_isIndep fun u hu v hv huv => hR₀_ind u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv.1)
        (hB_acyc.mono Finset.inter_subset_right) fun b hb a ha hadj => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
        (D.mem_closedInOn.mpr ⟨hH₀F (hN_sub_H₀ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).1),
          Or.inr ⟨a, (Finset.mem_inter.mp ha).2, hadj.1⟩⟩)
    have hMB_disj : Disjoint (K' ∩ R₀) (M ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
        (D.mem_closedInOn.mpr ⟨hR₀F (Finset.mem_inter.mp h1).2, Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hMB_sub_N : (K' ∩ R₀) ∪ (M ∩ B) ⊆ V₂ ∪ U₁' ∪ V₅ := by
      rw [← hN_eq]; exact Finset.union_subset (Finset.inter_subset_left.trans hK'_sub_N)
        (Finset.inter_subset_left.trans Finset.sdiff_subset)
    have hMB_le : (K' ∩ R₀).card + (M ∩ B).card ≤ K'.card := by
      rw [← Finset.card_union_of_disjoint hMB_disj]; exact hK'_max _ hMB_sub_N hMB_acyc
    have hK'_split : K'.card = (K' ∩ R₀).card + (K' ∩ D.inNbrsOnSet F R₀).card := by
      have hu : K' = (K' ∩ R₀) ∪ (K' ∩ D.inNbrsOnSet F R₀) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
        exact ⟨fun hv => by
            rcases D.mem_closedInOn.mp (hK'_cov hv) with ⟨hvF, hvR | hexR⟩
            · exact Or.inl ⟨hv, hvR⟩
            · exact Or.inr ⟨hv, hvF, hexR⟩,
          fun h => by rcases h with ⟨hv, _⟩ | ⟨hv, _, _⟩ <;> exact hv⟩
      have hd : Disjoint (K' ∩ R₀) (K' ∩ D.inNbrsOnSet F R₀) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩
        exact hR₀_ind v (Finset.mem_inter.mp h1).2 r hr hvr
      conv_lhs => rw [hu]; exact Finset.card_union_of_disjoint hd
    have hM_not_R : Disjoint M R := Finset.disjoint_left.mpr fun v hvM hvR =>
      (Finset.mem_sdiff.mp hvM).2 (hK'_cov (Finset.mem_union_left _ (Finset.mem_union_left _ hvR)))
    have hM_sdiff_B : M \ B ⊆ V₂ \ (R ∪ B) := fun v hv =>
      Finset.mem_sdiff.mpr ⟨hM_sub_V₂ (Finset.mem_sdiff.mp hv).1, fun hRB =>
        (Finset.mem_union.mp hRB).elim (fun hR => Finset.disjoint_left.mp hM_not_R (Finset.mem_sdiff.mp hv).1 hR)
          (Finset.mem_sdiff.mp hv).2⟩
    have hM_card : M.card ≤ (N ∩ D.inNbrsOnSet F R₀).card + (V₂ \ (R ∪ B)).card := by
      have hms := Finset.card_sdiff_add_card_inter M B
      have h1 : (M \ B).card ≤ (V₂ \ (R ∪ B)).card := Finset.card_le_card hM_sdiff_B
      have h2 : (K' ∩ D.inNbrsOnSet F R₀).card ≤ (N ∩ D.inNbrsOnSet F R₀).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right hK'_sub_N)
      omega
    have hLN_split : ∑ v ∈ N, (w v - 1) = (∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1)) + M.card := by
      have hu : N = (N ∩ D.closedInOn F R₀) ∪ M := by
        ext z; simp only [M, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases h : z ∈ D.closedInOn F R₀ <;> simp [h]
      have hd : Disjoint (N ∩ D.closedInOn F R₀) M := Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd]; congr 1
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 1 by have := (Finset.mem_filter.mp (hM_sub_V₂ hv)).2; omega]
      simp
    exact ⟨by omega, h2U₁'⟩
  · -- Guarantee on each `O ∈ orbits` (using weight-3 representative `rep O hO`!):
    intro O hO F R₀ hH₀F hR₀F hR₀_ind hK_cov
    have hO_sub_Cyc : O ⊆ Cyc := horb_sub_Cyc_mem O hO
    have hO_inter_Reps : O ∩ Reps = {rep O hO} := by
      ext z; simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hzO, ⟨O', hO'⟩, h⟩ => by
          subst h; by_cases hEq : O' = O
          · subst hEq; rfl
          · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO),
        fun h => by subst h; exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩⟩
    have hO_er_cov : O.erase (rep O hO) ⊆ O ∩ D.closedInOn F R₀ := fun v hv => by
      have hvO : v ∈ O := Finset.mem_of_mem_erase hv
      have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (hO_inter_Reps ▸ Finset.mem_inter.mpr ⟨hvO, hr⟩))
      exact Finset.mem_inter.mpr ⟨hvO, hK_cov (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨hO_sub_Cyc hvO, hvNotRep⟩))⟩
    have hEO_ge : (∑ v ∈ O, (w v - 1)) - 2 ≤ ∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) := by
      have hsplit := Finset.add_sum_erase O (fun v => w v - 1) (hrep_mem O hO)
      have hr2 : w (rep O hO) - 1 = 2 := by rw [hrep_w3 O hO]
      have hsub_le := Finset.sum_le_sum_of_subset (f := fun v => w v - 1) hO_er_cov
      omega
    refine ⟨hEO_ge, ?_⟩
    by_cases hfull : O ⊆ D.closedInOn F R₀
    · exact Or.inl hfull
    · right
      have hrNotB : rep O hO ∉ D.closedInOn F R₀ := fun hcov => hfull fun v hv => by
        by_cases hvr : v = rep O hO
        · exact hvr ▸ hcov
        · exact (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hvr, hv⟩))).2
      rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
      let r₀ : {v // v ∈ Cyc} := ⟨rep (orb v₀) hO, hO_sub_Cyc (hrep_mem (orb v₀) hO)⟩
      let s₁ := succC r₀; let s₂ := succC s₁
      have hs₁O : s₁.1 ∈ orb v₀ := horb_closed_succ v₀ r₀ (hrep_mem (orb v₀) hO)
      have hs₂O : s₂.1 ∈ orb v₀ := horb_closed_succ v₀ s₁ hs₁O
      have hs₁_ne : s₁.1 ≠ r₀.1 := fun h => H.loopless r₀.1 (h ▸ hsucc_adj r₀)
      have hs₂_ne_s₁ : s₂.1 ≠ s₁.1 := fun h => H.loopless s₁.1 (h ▸ hsucc_adj s₁)
      have hs₂_ne_r₀ : s₂.1 ≠ r₀.1 := fun h => D.asym_isOriented r₀.1 s₁.1 (hsucc_adj r₀) (h ▸ hsucc_adj s₁)
      have hs₁_cov : s₁.1 ∈ D.closedInOn F R₀ := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₁_ne, hs₁O⟩))).2
      have hs₁_notR : s₁.1 ∉ R₀ := fun hsR => hrNotB
        (D.mem_closedInOn.mpr ⟨hH₀F (hCyc_sub_H₀ r₀.2), Or.inr ⟨s₁.1, hsR, (hsucc_adj r₀).1⟩⟩)
      have hs₁_I : s₁.1 ∈ orb v₀ ∩ D.inNbrsOnSet F R₀ := Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hs₁_cov).1, (D.mem_closedInOn.mp hs₁_cov).2.resolve_left hs₁_notR⟩⟩
      refine ⟨Finset.card_pos.mpr ⟨s₁.1, hs₁_I⟩, fun hτ1 => ?_⟩
      have hs₂_cov : s₂.1 ∈ D.closedInOn F R₀ := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₂_ne_r₀, hs₂O⟩))).2
      have hs₂_R : s₂.1 ∈ R₀ := by
        by_contra hs₂NotR
        have hs₂_I : s₂.1 ∈ orb v₀ ∩ D.inNbrsOnSet F R₀ := Finset.mem_inter.mpr ⟨hs₂O,
          Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hs₂_cov).1, (D.mem_closedInOn.mp hs₂_cov).2.resolve_left hs₂NotR⟩⟩
        have h2 : 2 ≤ (orb v₀ ∩ D.inNbrsOnSet F R₀).card :=
          (Finset.card_pair hs₂_ne_s₁.symm).symm ▸ Finset.card_le_card fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hs₁_I
            · rw [Finset.mem_singleton.mp hz']; exact hs₂_I
        omega
      exact Finset.card_pos.mpr ⟨s₁.1, Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨hH₀F (hCyc_sub_H₀ s₁.2),
          ⟨s₂.1, Finset.mem_inter.mpr ⟨hs₂_R, hCyc_sub_H₀ s₂.2⟩, (hsucc_adj s₁).1⟩⟩⟩⟩
  · -- Pure weight-3 triangle global boost:
    intro O hO hO3 hOw3 K Qs hKP hQs_ind hKO_cov
    rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
    let v₁ := succC v₀; let v₂ := succC v₁
    have h01 : v₀.1 ≠ v₁.1 := fun h => H.loopless v₀.1 (h ▸ hsucc_adj v₀)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (h ▸ hsucc_adj v₁)
    have h02 : v₀.1 ≠ v₂.1 := fun h => D.asym_isOriented v₀.1 v₁.1 (hsucc_adj v₀) (h ▸ hsucc_adj v₁)
    have hsub3 : ({v₀.1, v₁.1, v₂.1} : Finset V) ⊆ orb v₀ := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1; · exact horb_self v₀
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2; · exact horb_closed_succ v₀ v₀ (horb_self v₀)
        · rw [Finset.mem_singleton.mp hz2]; exact horb_closed_succ v₀ v₁ (horb_closed_succ v₀ v₀ (horb_self v₀))
    have hc3 : ({v₀.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    have hO_eq : orb v₀ = {v₀.1, v₁.1, v₂.1} := (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    have hsucc_v₂ : succC v₂ = v₀ := by
      have hm : (succC v₂).1 ∈ orb v₀ := horb_closed_succ v₀ v₂ (hO_eq ▸ by simp)
      rw [hO_eq] at hm
      rcases Finset.mem_insert.mp hm with h | h1
      · exact Subtype.ext h
      · rcases Finset.mem_insert.mp h1 with h | h2
        · exact False.elim (D.asym_isOriented v₁.1 v₂.1 (hsucc_adj v₁) (h ▸ hsucc_adj v₂))
        · exact False.elim (H.loopless v₂.1 ((Finset.mem_singleton.mp h2) ▸ hsucc_adj v₂))
    have hadj01 : D.adj v₀.1 v₁.1 ∧ ¬ D.adj v₁.1 v₀.1 := hsucc_adj v₀
    have hadj12 : D.adj v₁.1 v₂.1 ∧ ¬ D.adj v₂.1 v₁.1 := hsucc_adj v₁
    have hadj20 : D.adj v₂.1 v₀.1 ∧ ¬ D.adj v₀.1 v₂.1 := by have := hsucc_adj v₂; rw [hsucc_v₂] at this; exact this
    have hnot_all : ¬ orb v₀ ⊆ K := by
      intro hsub; obtain ⟨J, hJO, hJind, hJabs⟩ := hKP (orb v₀) hsub
      have hmem : ∀ x ∈ orb v₀, x ∈ J ∨ ∃ y ∈ J, D.adj x y := fun x hx => (D.mem_closedInOn.mp (hJabs hx)).2
      have hJc : ∀ x ∈ J, x = v₀.1 ∨ x = v₁.1 ∨ x = v₂.1 := fun x hx => by
        have := hJO hx; rw [hO_eq] at this; simpa using this
      rcases hmem v₀.1 (hO_eq ▸ by simp) with h0J | ⟨y, hyJ, h0y⟩
      · have h2n : v₂.1 ∉ J := fun h => hJind v₂.1 h v₀.1 h0J hadj20.1
        have h1n : v₁.1 ∉ J := fun h => hJind v₀.1 h0J v₁.1 h hadj01.1
        rcases hmem v₁.1 (hO_eq ▸ by simp) with h1J | ⟨y, hyJ, h1y⟩
        · exact h1n h1J
        · rcases hJc y hyJ with hy | hy | hy
          · rw [hy] at h1y; exact hadj01.2 h1y
          · rw [hy] at h1y; exact D.loopless _ h1y
          · rw [hy] at hyJ; exact h2n hyJ
      · rcases hJc y hyJ with hy | hy | hy
        · rw [hy] at h0y; exact D.loopless _ h0y
        · rw [hy] at hyJ
          have h0n : v₀.1 ∉ J := fun h => hJind v₀.1 h v₁.1 hyJ hadj01.1
          have h2n : v₂.1 ∉ J := fun h => hJind v₁.1 hyJ v₂.1 h hadj12.1
          rcases hmem v₂.1 (hO_eq ▸ by simp) with h2J | ⟨z, hzJ, h2z⟩
          · exact h2n h2J
          · rcases hJc z hzJ with hz | hz | hz
            · rw [hz] at hzJ; exact h0n hzJ
            · rw [hz] at h2z; exact hadj12.2 h2z
            · rw [hz] at h2z; exact D.loopless _ h2z
        · rw [hy] at h0y; exact hadj20.2 h0y
    have hKO_le2 : (K ∩ orb v₀).card ≤ 2 := by
      have hlt : (K ∩ orb v₀).card < (orb v₀).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h =>
          hnot_all (by rw [← h]; exact Finset.inter_subset_left)⟩)
      omega
    have hEO_eq : ∑ v ∈ orb v₀ ∩ D.closedIn Qs, (w v - 1) = 2 * (orb v₀ ∩ D.closedIn Qs).card := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := hOw3 v (Finset.mem_inter.mp hv).1; omega,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hEO_eq]
    by_cases hhit : (orb v₀ ∩ Qs).Nonempty
    · rcases hhit with ⟨x, hx⟩
      have hxO : x ∈ ({v₀.1, v₁.1, v₂.1} : Finset V) := hO_eq ▸ (Finset.mem_inter.mp hx).1
      have hxQ : x ∈ Qs := (Finset.mem_inter.mp hx).2
      have hex_p : ∃ p ∈ orb v₀, p ≠ x ∧ D.adj p x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxO
        rcases hxO with rfl | rfl | rfl
        · exact ⟨v₂.1, hO_eq ▸ by simp, h02.symm, hadj20.1⟩
        · exact ⟨v₀.1, hO_eq ▸ by simp, h01, hadj01.1⟩
        · exact ⟨v₁.1, hO_eq ▸ by simp, h12, hadj12.1⟩
      rcases hex_p with ⟨p, hpO, hpx, hpx_adj⟩
      have hpI : p ∈ orb v₀ ∩ D.inNbrsSet Qs := Finset.mem_inter.mpr ⟨hpO,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, hpx_adj⟩⟩⟩
      have hB2 : 2 ≤ (orb v₀ ∩ D.closedIn Qs).card := (Finset.card_pair hpx).symm ▸ Finset.card_le_card fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hpO, D.mem_closedIn.mpr (Or.inr ⟨x, hxQ, hpx_adj⟩)⟩
        · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, D.mem_closedIn.mpr (Or.inl hxQ)⟩
      have hI1 : 1 ≤ (orb v₀ ∩ D.inNbrsSet Qs).card := Finset.card_pos.mpr ⟨p, hpI⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hhit
      have hKO_I : K ∩ orb v₀ ⊆ orb v₀ ∩ D.inNbrsSet Qs := fun z hz => by
        have hzO := (Finset.mem_inter.mp hz).2
        have hzNotQ : z ∉ Qs := fun hQ => by
          have : z ∈ orb v₀ ∩ Qs := Finset.mem_inter.mpr ⟨hzO, hQ⟩
          rw [hhit] at this; exact Finset.notMem_empty _ this
        exact Finset.mem_inter.mpr ⟨hzO, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.mem_closedIn.mp (hKO_cov hz)).resolve_left hzNotQ⟩⟩
      have hKO_B : K ∩ orb v₀ ⊆ orb v₀ ∩ D.closedIn Qs := fun z hz =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, hKO_cov hz⟩
      have h1 := Finset.card_le_card hKO_I; have h2 := Finset.card_le_card hKO_B
      omega

/-- **Theorem 1.3 (`HoleRotation.Digraph` form — Automatic `Cyc₄ + 𝒞₅ + Cyc(U₁)` Peeling &
Unrestricted `W₄ ∪ W₅` Exact Half Closure `2 |Q| ≤ |V|` at `Δ⁻ ≤ 6`):**
Eliminates ALL manual assumptions on `W₄` and `W₅`: after automatically peeling all weight-4
cycles `Cyc₄` (`ℓ ≥ 3`) and all weight-3 regular 5-tournaments `𝒞₅`, assuming `d⁻_{D^a[H₀]}(v) ≤ 4 - w(v)`
solely on `w ∈ {2, 3}` implies `2 * d.Q.card ≤ Fintype.card V`! -/
theorem deltaIn_le_six_auto_peel_unrestricted_W4_W5_q2_le_half_hr
    (D : HoleRotation.Digraph V) (hΔ : ∀ v : V, D.inDeg v ≤ 6) (d : MinQKDecomp D)
    (hH₀_w23 :
      let W₄ : Finset V := d.H.filter (fun v => d.w v = 4)
      let Cyc₄ : Finset V := W₄.filter (fun v => Relation.TransGen (D.asym.stepIn W₄) v v)
      let C₅fam : Finset (Finset V) := (d.H.powersetCard 5).filter (IsRegFiveTournamentW3 D d.w)
      let H₀ : Finset V := d.H \ (Cyc₄ ∪ C₅fam.biUnion id)
      ∀ v ∈ H₀, (d.w v = 2 ∨ d.w v = 3) → D.asym.inDegOn H₀ v + d.w v ≤ 4) :
    2 * d.Q.card ≤ Fintype.card V := by
  let W₄ : Finset V := d.H.filter (fun v => d.w v = 4)
  let Cyc₄ : Finset V := W₄.filter (fun v => Relation.TransGen (D.asym.stepIn W₄) v v)
  let C₅fam : Finset (Finset V) := (d.H.powersetCard 5).filter (IsRegFiveTournamentW3 D d.w)
  let C₅all : Finset V := C₅fam.biUnion id
  let H₀ : Finset V := d.H \ (Cyc₄ ∪ C₅all)
  have hH₀_w23' : ∀ v ∈ H₀, (d.w v = 2 ∨ d.w v = 3) → D.asym.inDegOn H₀ v + d.w v ≤ 4 := hH₀_w23
  -- 1. Automatic peeling of `Cyc₄` (`O₄`, `T_O₄`):
  obtain ⟨O₄, T_O₄, hO₄_bi, hO₄_spec, hO₄_disj, hTO₄_sub_Cyc₄, hTO₄_acyc, hO₄_isol, hH_outQ_raw,
      hO₄_glob, hO₄_loc⟩ := extract_top_weight_orbits_r6 d (d_max := 6) (by omega) hΔ
  have hO₄_bi' : O₄.biUnion id = Cyc₄ := hO₄_bi
  have hH_outQ : ∀ v ∈ d.H, D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ 6 := fun v hvH => by
    obtain ⟨p, hpP, hpv⟩ := d.extra_pred v hvH
    let Xv : Finset V := d.X.filter (fun x => d.ex x = v)
    have hdisj1 : Disjoint (D.inNbrsOn (Finset.univ \ d.Q) v) (insert p Xv) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have huNotQ := (Finset.mem_sdiff.mp (D.mem_inNbrsOn.mp hu1).1).2
        rcases Finset.mem_insert.mp hu2 with rfl | huX
        · exact huNotQ (d.hPQ hpP)
        · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hpNotXv : p ∉ Xv := fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hpP
    have hsub : D.inNbrsOn (Finset.univ \ d.Q) v ∪ insert p Xv ⊆ D.inNbrs v := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp h1).2⟩
      · rcases Finset.mem_insert.mp h2 with rfl | huX
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huX).2 ▸ d.hex_adj u (Finset.mem_filter.mp huX).1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hpNotXv] at hcard
    have hΔv := hΔ v; unfold HoleRotation.Digraph.inDeg at hΔv; unfold HoleRotation.Digraph.inDegOn at hΔv ⊢
    unfold HoleRotation.Digraph.inNbrs at hcard; dsimp only [MinQKDecomp.w, Xv] at *; omega
  -- 2. Automatic isolation & pairwise disjointness of `C₅fam`:
  have hC₅_sub_H : ∀ U ∈ C₅fam, U ⊆ d.H := fun U hU => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1
  have hC₅_reg : ∀ U ∈ C₅fam, IsRegFiveTournamentW3 D d.w U := fun U hU => (Finset.mem_filter.mp hU).2
  have hC₅_guar : ∀ U ∈ C₅fam,
      (∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ U, D.adj u v → u ∈ U) ∧
      (∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (D.stepIn U) x y) ∧
      ∃ T_U : Finset V, T_U ⊆ U ∧ D.asym.IsAcyclic T_U ∧
        (∀ S : Finset V, D.IsIndep S → T_U ⊆ D.closedIn S →
          8 ≤ (∑ v ∈ U ∩ D.closedIn S, (d.w v - 1)) + (U ∩ D.inNbrsSet S).card) ∧
        (∀ R₀ : Finset V, R₀ ⊆ d.F → D.IsIndep R₀ → T_U ⊆ D.closedInOn d.F R₀ →
          6 ≤ ∑ v ∈ U ∩ D.closedInOn d.F R₀, (d.w v - 1) ∧
          2 ≤ (U ∩ D.inNbrsOnSet d.F R₀).card ∧
          ((U ∩ D.inNbrsOnSet d.F R₀).card = 2 → 1 ≤ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card)) :=
    fun U hU => regFiveTournament_isBarrierCCopy_and_guarantees d hΔ (hC₅_sub_H U hU) (hC₅_reg U hU)
  have hC₅_disj : Set.PairwiseDisjoint (↑C₅fam : Set (Finset V)) id := by
    intro U₁ hU₁ U₂ hU₂ hne
    refine Finset.disjoint_left.mpr fun v₀ hv₁ hv₂ => hne ?_
    have hU₂_sub_U₁ : U₂ ⊆ U₁ := fun x hx => by
      have hreach := (hC₅_guar U₂ hU₂).2.1 x hx v₀ hv₂
      induction hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact hv₁
      | @head a b hab _ ih =>
        have haNQ : a ∈ Finset.univ \ d.Q := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ a, Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F (hC₅_sub_H U₂ hU₂ hab.1))⟩
        exact (hC₅_guar U₁ hU₁).1 a haNQ b (ih hab.2.1) hab.2.2
    exact (Finset.eq_of_subset_of_card_le hU₂_sub_U₁
      (by rw [(hC₅_reg U₁ hU₁).1, (hC₅_reg U₂ hU₂).1])).symm
  have hCyc₄_disj_C₅ : Disjoint Cyc₄ C₅all := Finset.disjoint_left.mpr fun v hv4 hv5 => by
    rcases Finset.mem_biUnion.mp hv5 with ⟨U, hU, hvU⟩
    have hw4 : d.w v = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv4).1).2
    have hw3 : d.w v = 3 := ((hC₅_reg U hU).2.1 v hvU).1; omega
  let T_C5 (U : Finset V) : Finset V := if hU : U ∈ C₅fam then (hC₅_guar U hU).2.2.choose else ∅
  let T_pre : Finset V := T_O₄ ∪ C₅fam.biUnion T_C5
  have hCyc₄_sub_H : Cyc₄ ⊆ d.H := (Finset.filter_subset _ W₄).trans (Finset.filter_subset _ d.H)
  have hC₅all_sub_H : C₅all ⊆ d.H := Finset.biUnion_subset.mpr hC₅_sub_H
  have hTpre_sub : T_pre ⊆ Cyc₄ ∪ C₅all := Finset.union_subset
    (hTO₄_sub_Cyc₄.trans Finset.subset_union_left)
    (Finset.biUnion_subset.mpr fun U hU => by
      have hs : T_C5 U ⊆ U := by simp only [T_C5, hU, ↓reduceDIte]; exact (hC₅_guar U hU).2.2.choose_spec.1
      exact hs.trans ((Finset.subset_biUnion_of_mem id hU).trans Finset.subset_union_right))
  have hno_into_pre : ∀ u ∈ Finset.univ \ d.Q, u ∉ Cyc₄ ∪ C₅all → ∀ v ∈ Cyc₄ ∪ C₅all, ¬ D.adj u v := by
    intro u huNQ huNot v hv huv
    rcases Finset.mem_union.mp hv with hv4 | hv5
    · rw [← hO₄_bi'] at hv4; rcases Finset.mem_biUnion.mp hv4 with ⟨O, hO, hvO⟩
      have huO := hO₄_isol O hO u huNQ v hvO huv
      exact huNot (Finset.mem_union_left _ (hO₄_bi' ▸ Finset.mem_biUnion.mpr ⟨O, hO, huO⟩))
    · rcases Finset.mem_biUnion.mp hv5 with ⟨U, hU, hvU⟩
      have huU := (hC₅_guar U hU).1 u huNQ v hvU huv
      exact huNot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U, hU, huU⟩))
  have hTpre_acyc : D.asym.IsAcyclic T_pre := by
    have hTC5_acyc : ∀ S : Finset (Finset V), S ⊆ C₅fam → D.asym.IsAcyclic (S.biUnion T_C5) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simpa using D.asym.isAcyclic_empty
      | @insert U S' hUnot ih =>
        intro hSsub; rw [Finset.biUnion_insert]
        have hU : U ∈ C₅fam := hSsub (Finset.mem_insert_self U S')
        have hS' : S' ⊆ C₅fam := (Finset.subset_insert U S').trans hSsub
        have h1 : D.asym.IsAcyclic (T_C5 U) := by
          simp only [T_C5, hU, ↓reduceDIte]; exact (hC₅_guar U hU).2.2.choose_spec.2.1
        refine isAcyclic_union_of_no_back_arcs D.asym h1 (ih hS') fun b hb a ha hadj => ?_
        rcases Finset.mem_biUnion.mp hb with ⟨U', hU'S', hbT'⟩
        have hU' : U' ∈ C₅fam := hS' hU'S'
        have hbU' : b ∈ U' := by
          have hs : T_C5 U' ⊆ U' := by simp only [T_C5, hU', ↓reduceDIte]; exact (hC₅_guar U' hU').2.2.choose_spec.1
          exact hs hbT'
        have haU : a ∈ U := by
          have hs : T_C5 U ⊆ U := by simp only [T_C5, hU, ↓reduceDIte]; exact (hC₅_guar U hU).2.2.choose_spec.1
          exact hs ha
        have hbNQ : b ∈ Finset.univ \ d.Q := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ b, Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F (hC₅_sub_H U' hU' hbU'))⟩
        have hbU : b ∈ U := (hC₅_guar U hU).1 b hbNQ a haU hadj.1
        exact Finset.disjoint_left.mp (hC₅_disj hU' hU (fun h => hUnot (h ▸ hU'S'))) hbU' hbU
    refine isAcyclic_union_of_no_back_arcs D.asym hTO₄_acyc (hTC5_acyc C₅fam Finset.Subset.rfl) fun b hb a ha hadj => ?_
    rcases Finset.mem_biUnion.mp hb with ⟨U, hU, hbT⟩
    have hbU : b ∈ U := by
      have hs : T_C5 U ⊆ U := by simp only [T_C5, hU, ↓reduceDIte]; exact (hC₅_guar U hU).2.2.choose_spec.1
      exact hs hbT
    have ha4 : a ∈ Cyc₄ := hTO₄_sub_Cyc₄ ha
    rw [← hO₄_bi'] at ha4; rcases Finset.mem_biUnion.mp ha4 with ⟨O, hO, haO⟩
    have hbNQ : b ∈ Finset.univ \ d.Q := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ b, Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F (hC₅_sub_H U hU hbU))⟩
    have hbO : b ∈ O := hO₄_isol O hO b hbNQ a haO hadj.1
    exact Finset.disjoint_left.mp hCyc₄_disj_C₅ (hO₄_bi' ▸ Finset.mem_biUnion.mpr ⟨O, hO, hbO⟩)
      (Finset.mem_biUnion.mpr ⟨U, hU, hbU⟩)
  -- 3. Apply `heavy_target_mixed_U1_unrestricted` to `H₀ = d.H \ (Cyc₄ ∪ C₅all)`!
  have hH₀_sub_H : H₀ ⊆ d.H := Finset.sdiff_subset
  have hH₀_sub_NQ : H₀ ⊆ Finset.univ \ d.Q := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F (hH₀_sub_H hv))⟩
  have hH₀_asym_le_outQ : ∀ v ∈ H₀, D.asym.inDegOn H₀ v ≤ D.inDegOn (Finset.univ \ d.Q) v := fun v _ =>
    Finset.card_le_card fun u hu => by
      rcases D.asym.mem_inNbrsOn.mp hu with ⟨huH₀, huv, _⟩
      exact D.mem_inNbrsOn.mpr ⟨hH₀_sub_NQ huH₀, huv⟩
  have hH₀_w : ∀ v ∈ H₀, 2 ≤ d.w v ∧ d.w v ≤ 5 := fun v hv => by
    have h2 : 2 ≤ d.w v := (Finset.mem_filter.mp (hH₀_sub_H hv)).2
    have h5 := hH_outQ v (hH₀_sub_H hv); omega
  have hV₂_in : ∀ v ∈ H₀, d.w v = 2 → D.asym.inDegOn H₀ v ≤ 2 := fun v hv h2 => by
    have := hH₀_w23' v hv (Or.inl h2); omega
  have hU₁_in : ∀ v ∈ H₀, (d.w v = 3 ∨ d.w v = 4) → D.asym.inDegOn H₀ v ≤ 1 := fun v hv h34 => by
    rcases h34 with h3 | h4
    · have := hH₀_w23' v hv (Or.inr h3); omega
    · have := hH₀_asym_le_outQ v hv; have := hH_outQ v (hH₀_sub_H hv); omega
  have hV₅_in : ∀ v ∈ H₀, d.w v = 5 → D.asym.inDegOn H₀ v = 0 := fun v hv h5 => by
    have := hH₀_asym_le_outQ v hv; have := hH_outQ v (hH₀_sub_H hv); omega
  have hno_pure_W4 : ∀ v ∈ H₀, d.w v = 4 → ¬ Relation.TransGen (D.asym.stepIn (H₀.filter (fun u => d.w u = 4))) v v := by
    intro v hv h4 hcyc
    have hcycW₄ : Relation.TransGen (D.asym.stepIn W₄) v v :=
      transGen_mono_r6 (fun _ _ h =>
        ⟨Finset.mem_filter.mpr ⟨hH₀_sub_H (Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.1).2⟩,
         Finset.mem_filter.mpr ⟨hH₀_sub_H (Finset.mem_filter.mp h.2.1).1, (Finset.mem_filter.mp h.2.1).2⟩, h.2.2⟩) hcyc
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hH₀_sub_H hv, h4⟩, hcycW₄⟩))
  obtain ⟨N, O_mix, K_H₀, U₁', r, hN_sub_H₀, hOmix_spec, hOmix_disj, hdisj_NOmix, hunion_NOmix,
      _, _, h4r_le_U₁', hKH₀_sub, hKH₀_acyc, hN_guar, hOmix_guar, hOmix3_guar⟩ :=
    heavy_target_mixed_U1_unrestricted D d.w H₀ hH₀_w hV₂_in hU₁_in hV₅_in hno_pure_W4
  -- 4. Hit `T_pre ∪ K_H₀` in `d.F` by `R₀` and sample `Usamp = A₃ ∪ H₀` via Theorem 3 (`7/18`):
  have hKR₀_acyc : D.asym.IsAcyclic (T_pre ∪ K_H₀) := by
    refine isAcyclic_union_of_no_back_arcs D.asym hTpre_acyc hKH₀_acyc fun b hb a ha hadj => ?_
    exact hno_into_pre b (hH₀_sub_NQ (hKH₀_sub hb)) (Finset.mem_sdiff.mp (hKH₀_sub hb)).2 a (hTpre_sub ha) hadj.1
  have hKR₀_sub_F : T_pre ∪ K_H₀ ⊆ d.F := Finset.union_subset
    (hTpre_sub.trans (Finset.union_subset (hCyc₄_sub_H.trans d.H_subset_F) (hC₅all_sub_H.trans d.H_subset_F)))
    (hKH₀_sub.trans (hH₀_sub_H.trans d.H_subset_F))
  obtain ⟨R₀, hR₀, hKR₀_cov⟩ := IndegreeFive.target_lemma_on_asym_acyclic D d.F (T_pre ∪ K_H₀) hKR₀_sub_F hKR₀_acyc
  obtain ⟨J, wit, hJ_sub, hwit_inj, hwit_spec, hEq3, hEq4⟩ :=
    protected_image_bound D d.hQ d.hQ_min d.hPQ d.hPA d.hpriv_inj
      (fun p hp => ⟨(d.hpriv_spec p hp).1, (d.hpriv_spec p hp).2.1⟩)
      (fun x hx => ⟨d.hex_adj x hx, d.hex_F x hx⟩) hR₀
  let V₁ : Finset V := d.F.filter (fun v => d.w v = 1)
  let U₀ : Finset V := d.P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
  let Dis₀ : Finset V := d.A.filter (fun a => ∀ p ∈ d.P \ U₀, ¬ D.adj a p)
  let Bad : Finset V := Dis₀.filter (fun a => ∃ r ∈ R₀, D.adj a r)
  let Good : Finset V := Dis₀ \ Bad
  let W : Finset V := ((d.Z ∩ R₀) \ J).filter (fun r => ∃ a ∈ Good, D.adj r a)
  let g : V → V := fun x => if hx : x ∈ W then (Finset.mem_filter.mp hx).2.choose else x
  have hg_spec : ∀ x ∈ W, g x ∈ Good ∧ D.adj x (g x) := fun x hx => by
    simp only [g, hx, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2.choose_spec
  let fa (a : V) : ℕ := (W.filter (fun x => g x = a)).card
  let A₃ : Finset V := Good.filter (fun a => 3 ≤ fa a)
  have hsum_fa : ∑ a ∈ Good, fa a = W.card := by
    have hpart : Good.biUnion (fun a => W.filter (fun x => g x = a)) = W := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hxW, _⟩ => hxW, fun hxW => ⟨g x, (hg_spec x hxW).1, hxW, rfl⟩⟩
    have hd : Set.PairwiseDisjoint (↑Good : Set V) (fun a => W.filter (fun x => g x = a)) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [fa]; rw [← Finset.card_biUnion hd, hpart]
  let Usamp : Finset V := A₃ ∪ H₀
  have hW_disj_Usamp : Disjoint W Usamp := Finset.disjoint_left.mpr fun x hxW hxU => by
    have hxZ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).1).1
    rcases Finset.mem_union.mp hxU with hxA₃ | hxH₀
    · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA₃).1).1).1).2 with ⟨q, hq, hxq⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxZ).1).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hq, hxq⟩))
    · exact (Finset.mem_sdiff.mp hxZ).2 (d.H_subset_T (hH₀_sub_H hxH₀))
  have hUsamp_disj_Q : Disjoint Usamp d.Q := Finset.disjoint_left.mpr fun u huU huQ => by
    rcases Finset.mem_union.mp huU with huA₃ | huH₀
    · exact Finset.disjoint_left.mp d.disjoint_Q_A huQ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA₃).1).1).1
    · exact Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F (hH₀_sub_H huH₀)) huQ
  have hUsamp_in_A₃ : ∀ a ∈ A₃, D.inDegOn Usamp a + fa a ≤ 6 := fun a haA₃ => by
    have hsub : D.inNbrsOn Usamp a ∪ W.filter (fun x => g x = a) ⊆ D.inNbrs a := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp h1).2⟩
      · rcases Finset.mem_filter.mp h2 with ⟨huW, hga⟩
        exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hga ▸ (hg_spec u huW).2⟩
    have hd : Disjoint (D.inNbrsOn Usamp a) (W.filter (fun x => g x = a)) :=
      Finset.disjoint_left.mpr fun u h1 h2 =>
        Finset.disjoint_left.mp hW_disj_Usamp (Finset.mem_filter.mp h2).1 (D.mem_inNbrsOn.mp h1).1
    have hle := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hd] at hle
    have := hΔ a; unfold HoleRotation.Digraph.inDeg at this; unfold HoleRotation.Digraph.inDegOn at this ⊢
    unfold HoleRotation.Digraph.inNbrs at hle; dsimp only [fa]; omega
  have hUsamp_in_H₀ : ∀ v ∈ H₀, D.inDegOn Usamp v + d.w v ≤ 5 := fun v hvH₀ => by
    have h1 := D.inDegOn_mono (fun u hu => Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q hu⟩) v
    have h2 := hH_outQ v (hH₀_sub_H hvH₀); omega
  have hUsamp_in3 : ∀ u ∈ Usamp, D.inDegOn Usamp u ≤ 3 := fun u hu => by
    rcases Finset.mem_union.mp hu with huA₃ | huH₀
    · have := hUsamp_in_A₃ u huA₃; have : 3 ≤ fa u := (Finset.mem_filter.mp huA₃).2; omega
    · have := hUsamp_in_H₀ u huH₀; have := (hH₀_w u huH₀).1; omega
  obtain ⟨μ, hμ_prob, hμ_cov⟩ := inDegOn_le_three_kp_cover_seven_eighteenths D Usamp hUsamp_in3
  let KP : Finset (Finset V) := Usamp.powerset.filter D.IsKernelPerfect
  have hUsamp_disj_pre : Disjoint Usamp (Cyc₄ ∪ C₅all) := Finset.disjoint_left.mpr fun u huU hv => by
    have huF : u ∈ d.F := d.H_subset_F ((Finset.union_subset hCyc₄_sub_H hC₅all_sub_H) hv)
    rcases Finset.mem_union.mp huU with huA₃ | huH₀
    · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA₃).1).1).1).2 with ⟨q, hq, huq⟩
      exact (Finset.mem_sdiff.mp huF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hq, huq⟩))
    · exact (Finset.mem_sdiff.mp huH₀).2 hv
  have hK_Tpre_kp : ∀ K ∈ KP, D.IsKernelPerfect (K ∪ T_pre) := fun K hK => by
    have hK_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    refine TotalBipartite.isKernelPerfect_union_of_no_arcs_into D (Finset.mem_filter.mp hK).2
      (D.Richardson_asym_dag_kp T_pre hTpre_acyc) fun u huK v hvT huv => ?_
    have huU := hK_sub huK
    have huNQ : u ∈ Finset.univ \ d.Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q huU⟩
    exact hno_into_pre u huNQ (Finset.disjoint_left.mp hUsamp_disj_pre huU) v (hTpre_sub hvT) huv
  let Qs (K : Finset V) : Finset V :=
    if hK : K ∈ KP then (target_lemma_global_kp D (K ∪ T_pre) (hK_Tpre_kp K hK)).choose else d.Q
  have hQs_spec : ∀ K ∈ KP, D.IsQuasiKernel 2 (Qs K) ∧ K ∪ T_pre ⊆ D.closedIn (Qs K) ∧
      Disjoint (Qs K) (D.inNbrsSet (K ∪ T_pre) \ (K ∪ T_pre)) := fun K hK => by
    simp only [Qs, hK, ↓reduceDIte]; exact (target_lemma_global_kp D (K ∪ T_pre) (hK_Tpre_kp K hK)).choose_spec
  -- 5. Partition `d.T = V₁ ⊔ N ⊔ Cyc_mix ⊔ Cyc₄ ⊔ C₅all` and close `14 * d.L ≤ 14 * d.y`:
  let CycMix : Finset V := O_mix.biUnion id
  let IsPureW3Tri (O : Finset V) : Prop := O.card = 3 ∧ ∀ v ∈ O, d.w v = 3
  let Jp (U : Finset V) : Finset V := J.filter (fun x => wit x ∈ U)
  have hV₁_sub_T : V₁ ⊆ d.T := fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩
  have hH₀_sub_T : H₀ ⊆ d.T := hH₀_sub_H.trans d.H_subset_T
  have hN_sub_T : N ⊆ d.T := hN_sub_H₀.trans hH₀_sub_T
  have hCycMix_sub_H₀ : CycMix ⊆ H₀ := Finset.biUnion_subset.mpr fun O hO => (hOmix_spec O hO).1
  have hCycMix_sub_T : CycMix ⊆ d.T := hCycMix_sub_H₀.trans hH₀_sub_T
  have hCyc₄_sub_T : Cyc₄ ⊆ d.T := hCyc₄_sub_H.trans d.H_subset_T
  have hC₅all_sub_T : C₅all ⊆ d.T := hC₅all_sub_H.trans d.H_subset_T
  have hd_V₁H : Disjoint V₁ d.H := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_H₀_pre : Disjoint H₀ (Cyc₄ ∪ C₅all) := Finset.disjoint_sdiff.symm
  have hd_V₁_N : Disjoint V₁ N := hd_V₁H.mono_right (hN_sub_H₀.trans hH₀_sub_H)
  have hd_V₁N_Mix : Disjoint (V₁ ∪ N) CycMix :=
    Finset.disjoint_union_left.mpr ⟨hd_V₁H.mono_right (hCycMix_sub_H₀.trans hH₀_sub_H), hdisj_NOmix⟩
  have hd_V₁NM_4 : Disjoint (V₁ ∪ N ∪ CycMix) Cyc₄ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hd_V₁H.mono_right hCyc₄_sub_H,
      (hd_H₀_pre.mono_left hN_sub_H₀).mono_right Finset.subset_union_left⟩,
      (hd_H₀_pre.mono_left hCycMix_sub_H₀).mono_right Finset.subset_union_left⟩
  have hd_V₁NM4_5 : Disjoint (V₁ ∪ N ∪ CycMix ∪ Cyc₄) C₅all := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd_V₁H.mono_right hC₅all_sub_H,
        (hd_H₀_pre.mono_left hN_sub_H₀).mono_right Finset.subset_union_right⟩,
        (hd_H₀_pre.mono_left hCycMix_sub_H₀).mono_right Finset.subset_union_right⟩,
      hCyc₄_disj_C₅⟩
  have hT_sub_parts : ∀ v ∈ d.T, v ∈ V₁ ∨ v ∈ N ∨ v ∈ CycMix ∨ v ∈ Cyc₄ ∨ v ∈ C₅all := fun v hvT => by
    have hvF := (Finset.mem_filter.mp hvT).1; have hw1 := (Finset.mem_filter.mp hvT).2
    by_cases hw2 : 2 ≤ d.w v
    · have hvH : v ∈ d.H := Finset.mem_filter.mpr ⟨hvF, hw2⟩
      by_cases hvP : v ∈ Cyc₄ ∪ C₅all
      · rcases Finset.mem_union.mp hvP with h4 | h5
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
      · have hvH₀ : v ∈ H₀ := Finset.mem_sdiff.mpr ⟨hvH, hvP⟩
        rw [← hunion_NOmix] at hvH₀
        rcases Finset.mem_union.mp hvH₀ with hN | hM
        · exact Or.inr (Or.inl hN)
        · exact Or.inr (Or.inr (Or.inl hM))
    · exact Or.inl (Finset.mem_filter.mpr ⟨hvF, by omega⟩)
  have hT_eq : d.T = V₁ ∪ N ∪ CycMix ∪ Cyc₄ ∪ C₅all := by
    ext v; simp only [Finset.mem_union]
    exact ⟨fun hvT => by
        rcases hT_sub_parts v hvT with h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h,
      fun h => by rcases h with ((((h | h) | h) | h) | h); exact hV₁_sub_T h; exact hN_sub_T h; exact hCycMix_sub_T h; exact hCyc₄_sub_T h; exact hC₅all_sub_T h⟩
  have hJp_le : ∀ U : Finset V, (Jp U).card + (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card ≤ (U ∩ D.inNbrsOnSet d.F R₀).card := fun U => by
    have hsub : (Jp U).image wit ⊆ (U ∩ D.inNbrsOnSet d.F R₀) \ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)) := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxJ, hwxU⟩
      rcases Finset.mem_sdiff.mp (hwit_spec x hxJ).1 with ⟨hwI, hwNotIT⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwxU, (Finset.mem_inter.mp hwI).2⟩,
        fun h => hwNotIT (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwI).1, (Finset.mem_inter.mp h).2⟩)⟩
    have hmono : U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) ⊆ U ∩ D.inNbrsOnSet d.F R₀ :=
      Finset.inter_subset_inter_left fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzF, r, hr, hzr⟩
        exact Finset.mem_filter.mpr ⟨hzF, r, (Finset.mem_inter.mp hr).1, hzr⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (hwit_inj.mono (Finset.filter_subset _ J)), Finset.card_sdiff_of_subset hmono] at hle
    have := Finset.card_le_card hmono; dsimp only [Jp]; omega
  have hsum_biUnion_inter : ∀ (fam : Finset (Finset V)) (S : Finset V) (fn : V → ℕ),
      Set.PairwiseDisjoint (↑fam : Set (Finset V)) id →
      ∑ v ∈ fam.biUnion id ∩ S, fn v = ∑ U ∈ fam, ∑ v ∈ U ∩ S, fn v := fun fam S fn hd => by
    have hbi : fam.biUnion id ∩ S = fam.biUnion (fun U => U ∩ S) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨U, hU, hzU⟩, hzS⟩ => ⟨U, hU, hzU, hzS⟩, fun ⟨U, hU, hzU, hzS⟩ => ⟨⟨U, hU, hzU⟩, hzS⟩⟩
    rw [hbi]; exact Finset.sum_biUnion fun U₁ h1 U₂ h2 hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hd h1 h2 hne)
  have hcard_biUnion_inter : ∀ (fam : Finset (Finset V)) (S : Finset V),
      Set.PairwiseDisjoint (↑fam : Set (Finset V)) id →
      (fam.biUnion id ∩ S).card = ∑ U ∈ fam, (U ∩ S).card := fun fam S hd => by
    have hbi : fam.biUnion id ∩ S = fam.biUnion (fun U => U ∩ S) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨U, hU, hzU⟩, hzS⟩ => ⟨U, hU, hzU, hzS⟩, fun ⟨U, hU, hzU, hzS⟩ => ⟨⟨U, hU, hzU⟩, hzS⟩⟩
    rw [hbi]; exact Finset.card_biUnion fun U₁ h1 U₂ h2 hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hd h1 h2 hne)
  have hcard_Jp_biUnion : ∀ (fam : Finset (Finset V)),
      Set.PairwiseDisjoint (↑fam : Set (Finset V)) id →
      (Jp (fam.biUnion id)).card = ∑ U ∈ fam, (Jp U).card := fun fam hd => by
    have hbi : Jp (fam.biUnion id) = fam.biUnion Jp := by
      ext x; simp only [Jp, Finset.mem_filter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨hxJ, U, hU, hwx⟩ => ⟨U, hU, hxJ, hwx⟩, fun ⟨U, hU, hxJ, hwx⟩ => ⟨hxJ, U, hU, hwx⟩⟩
    rw [hbi]; exact Finset.card_biUnion fun U₁ h1 U₂ h2 hne => Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp (hd h1 h2 hne) (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  -- Deterministic per-`K` global-trim bound:
  have hperK : ∀ K ∈ KP,
      ((∑ v ∈ K ∩ N, (d.w v - 1) : ℕ) : ℝ) +
      (∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ)) +
      (∑ O ∈ O₄, (((3 * O.card - 2 : ℕ) : ℝ))) + (8 : ℝ) * (C₅fam.card : ℝ) +
      ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) + ((W.filter (fun x => g x ∈ K)).card : ℝ) ≤ (d.y : ℝ) := by
    intro K hK
    obtain ⟨hQs_qk, hQs_cov, hQs_ext⟩ := hQs_spec K hK
    have htrim := d.global_trim hQs_qk
    have hEstar_split : ∑ v ∈ d.T ∩ D.closedIn (Qs K), (d.w v - 1) =
        (∑ v ∈ N ∩ D.closedIn (Qs K), (d.w v - 1)) +
        (∑ O ∈ O_mix, ∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1)) +
        (∑ O ∈ O₄, ∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1)) +
        (∑ U ∈ C₅fam, ∑ v ∈ U ∩ D.closedIn (Qs K), (d.w v - 1)) := by
      have hV₁_z : ∑ v ∈ V₁ ∩ D.closedIn (Qs K), (d.w v - 1) = 0 :=
        Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
      have h1 : d.T ∩ D.closedIn (Qs K) = (V₁ ∩ D.closedIn (Qs K)) ∪ (N ∩ D.closedIn (Qs K)) ∪
          (CycMix ∩ D.closedIn (Qs K)) ∪ (Cyc₄ ∩ D.closedIn (Qs K)) ∪ (C₅all ∩ D.closedIn (Qs K)) := by
        rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
      rw [h1, Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NM4_5.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NM_4.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁N_Mix.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (hd_V₁_N.mono Finset.inter_subset_left Finset.inter_subset_left),
        hV₁_z, zero_add, hsum_biUnion_inter O_mix _ _ hOmix_disj,
        ← hO₄_bi', hsum_biUnion_inter O₄ _ _ hO₄_disj, hsum_biUnion_inter C₅fam _ _ hC₅_disj]
    have hτstar_split : (d.T ∩ D.inNbrsSet (Qs K)).card =
        (V₁ ∩ D.inNbrsSet (Qs K)).card + (N ∩ D.inNbrsSet (Qs K)).card +
        (∑ O ∈ O_mix, (O ∩ D.inNbrsSet (Qs K)).card) +
        (∑ O ∈ O₄, (O ∩ D.inNbrsSet (Qs K)).card) +
        (∑ U ∈ C₅fam, (U ∩ D.inNbrsSet (Qs K)).card) := by
      have h1 : d.T ∩ D.inNbrsSet (Qs K) = (V₁ ∩ D.inNbrsSet (Qs K)) ∪ (N ∩ D.inNbrsSet (Qs K)) ∪
          (CycMix ∩ D.inNbrsSet (Qs K)) ∪ (Cyc₄ ∩ D.inNbrsSet (Qs K)) ∪ (C₅all ∩ D.inNbrsSet (Qs K)) := by
        rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
      rw [h1, Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NM4_5.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NM_4.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁N_Mix.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (hd_V₁_N.mono Finset.inter_subset_left Finset.inter_subset_left),
        hcard_biUnion_inter O_mix _ hOmix_disj, ← hO₄_bi', hcard_biUnion_inter O₄ _ hO₄_disj, hcard_biUnion_inter C₅fam _ hC₅_disj]
    have hN_le : ∑ v ∈ K ∩ N, (d.w v - 1) ≤ ∑ v ∈ N ∩ D.closedIn (Qs K), (d.w v - 1) :=
      Finset.sum_le_sum_of_subset fun v hv => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hQs_cov (Finset.mem_union_left _ (Finset.mem_inter.mp hv).1)⟩
    have hOmix_le : ∀ O ∈ O_mix,
        (if IsPureW3Tri O then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ)) ≤
        ((∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsSet (Qs K)).card : ℝ) := fun O hO => by
      have hKO_cov : K ∩ O ⊆ D.closedIn (Qs K) := fun v hv => hQs_cov (Finset.mem_union_left _ (Finset.mem_inter.mp hv).1)
      split_ifs with h3
      · have h5 := hOmix3_guar O hO h3.1 h3.2 K (Qs K) (Finset.mem_filter.mp hK).2 hQs_qk.2.1 hKO_cov
        have h5r : (5 : ℝ) * ((K ∩ O).card : ℝ) ≤ 2 * (((∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsSet (Qs K)).card : ℝ)) := by exact_mod_cast h5
        linarith
      · have hle : ∑ v ∈ K ∩ O, (d.w v - 1) ≤ ∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1) :=
          Finset.sum_le_sum_of_subset fun v hv => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hKO_cov hv⟩
        have hler : ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hle
        linarith [Nat.cast_nonneg (α := ℝ) (O ∩ D.inNbrsSet (Qs K)).card]
    have hO₄_le : ∑ O ∈ O₄, (3 * O.card - 2) ≤
        (∑ O ∈ O₄, ∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1)) + ∑ O ∈ O₄, (O ∩ D.inNbrsSet (Qs K)).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun O hO => hO₄_glob O hO (Qs K) hQs_qk.2.1 ((Finset.subset_union_left.trans Finset.subset_union_right).trans hQs_cov)
    have hC₅_le : 8 * C₅fam.card ≤
        (∑ U ∈ C₅fam, ∑ v ∈ U ∩ D.closedIn (Qs K), (d.w v - 1)) + ∑ U ∈ C₅fam, (U ∩ D.inNbrsSet (Qs K)).card := by
      rw [← Finset.sum_add_distrib]
      calc 8 * C₅fam.card = ∑ _U ∈ C₅fam, 8 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun U hU => by
            have hTU_cov : T_C5 U ⊆ D.closedIn (Qs K) := fun z hz =>
              hQs_cov (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U, hU, hz⟩)))
            exact (hC₅_guar U hU).2.2.choose_spec.2.2.1 (Qs K) hQs_qk.2.1 (by simpa [T_C5, hU] using hTU_cov)
    have hJW_le : (Jp N).card + (Jp V₁).card + (W.filter (fun x => g x ∈ K)).card ≤
        (N ∩ D.inNbrsSet (Qs K)).card + (V₁ ∩ D.inNbrsSet (Qs K)).card + (d.Z \ Qs K).card := by
      have hJN_Q : (Jp N ∩ Qs K).card ≤ (N ∩ D.inNbrsSet (Qs K)).card := by
        rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
        exact Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          rcases Finset.mem_inter.mp hx with ⟨hxJN, hxQ⟩; rcases Finset.mem_filter.mp hxJN with ⟨hxJ, hwxN⟩
          exact Finset.mem_inter.mpr ⟨hwxN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, (hwit_spec x hxJ).2⟩⟩⟩
      have hJV₁_Q : (Jp V₁ ∩ Qs K).card ≤ (V₁ ∩ D.inNbrsSet (Qs K)).card := by
        rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
        exact Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          rcases Finset.mem_inter.mp hx with ⟨hxJV, hxQ⟩; rcases Finset.mem_filter.mp hxJV with ⟨hxJ, hwxV⟩
          exact Finset.mem_inter.mpr ⟨hwxV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, (hwit_spec x hxJ).2⟩⟩⟩
      have hW_not_Q : W.filter (fun x => g x ∈ K) ⊆ d.Z \ Qs K := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxW, hgxK⟩
        have hxZ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).1).1
        refine Finset.mem_sdiff.mpr ⟨hxZ, fun hxQ => Finset.disjoint_left.mp hQs_ext hxQ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨g x, Finset.mem_union_left _ hgxK, (hg_spec x hxW).2⟩⟩, fun hm => ?_⟩)⟩
        rcases Finset.mem_union.mp hm with hxK | hxP
        · exact Finset.disjoint_left.mp hW_disj_Usamp hxW ((Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1) hxK)
        · exact (Finset.mem_sdiff.mp hxZ).2 ((Finset.union_subset hCyc₄_sub_T hC₅all_sub_T) (hTpre_sub hxP))
      have hZ_sub : (Jp N \ Qs K) ∪ (Jp V₁ \ Qs K) ∪ W.filter (fun x => g x ∈ K) ⊆ d.Z \ Qs K :=
        Finset.union_subset (Finset.union_subset
          (Finset.sdiff_subset_sdiff ((Finset.filter_subset _ J).trans (hJ_sub.trans Finset.inter_subset_right)) Finset.Subset.rfl)
          (Finset.sdiff_subset_sdiff ((Finset.filter_subset _ J).trans (hJ_sub.trans Finset.inter_subset_right)) Finset.Subset.rfl)) hW_not_Q
      have hd_NV : Disjoint (Jp N \ Qs K) (Jp V₁ \ Qs K) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hd_V₁_N (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have hd_JW : Disjoint ((Jp N \ Qs K) ∪ (Jp V₁ \ Qs K)) (W.filter (fun x => g x ∈ K)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have hxNotJ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
          rcases Finset.mem_union.mp h1 with hN | hV
          · exact hxNotJ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hN).1).1
          · exact hxNotJ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hV).1).1
      have hZ_le := Finset.card_le_card hZ_sub
      rw [Finset.card_union_of_disjoint hd_JW, Finset.card_union_of_disjoint hd_NV] at hZ_le
      have := Finset.card_sdiff_add_card_inter (Jp N) (Qs K); have := Finset.card_sdiff_add_card_inter (Jp V₁) (Qs K); omega
    have hOmix_sum : (∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ)) ≤
        ((∑ O ∈ O_mix, ∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) + ((∑ O ∈ O_mix, (O ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hOmix_le
    have htrim_r : ((∑ v ∈ d.T ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) + ((d.T ∩ D.inNbrsSet (Qs K)).card : ℝ) + ((d.Z \ Qs K).card : ℝ) ≤ (d.y : ℝ) := by exact_mod_cast htrim
    have hE_r : ((∑ v ∈ d.T ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) =
        ((∑ v ∈ N ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) +
        ((∑ O ∈ O_mix, ∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) +
        ((∑ O ∈ O₄, ∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) +
        ((∑ U ∈ C₅fam, ∑ v ∈ U ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hEstar_split
    have hτ_r : ((d.T ∩ D.inNbrsSet (Qs K)).card : ℝ) =
        ((V₁ ∩ D.inNbrsSet (Qs K)).card : ℝ) + ((N ∩ D.inNbrsSet (Qs K)).card : ℝ) +
        ((∑ O ∈ O_mix, (O ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) +
        ((∑ O ∈ O₄, (O ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) +
        ((∑ U ∈ C₅fam, (U ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) := by exact_mod_cast hτstar_split
    have hNr : ((∑ v ∈ K ∩ N, (d.w v - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ N ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hN_le
    have hO₄r : (∑ O ∈ O₄, ((3 * O.card - 2 : ℕ) : ℝ)) ≤
        ((∑ O ∈ O₄, ∑ v ∈ O ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) + ((∑ O ∈ O₄, (O ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hO₄_le
    have hC₅r : (8 : ℝ) * (C₅fam.card : ℝ) ≤
        ((∑ U ∈ C₅fam, ∑ v ∈ U ∩ D.closedIn (Qs K), (d.w v - 1) : ℕ) : ℝ) + ((∑ U ∈ C₅fam, (U ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) := by exact_mod_cast hC₅_le
    have hJWr : ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) + ((W.filter (fun x => g x ∈ K)).card : ℝ) ≤
        ((N ∩ D.inNbrsSet (Qs K)).card : ℝ) + ((V₁ ∩ D.inNbrsSet (Qs K)).card : ℝ) + ((d.Z \ Qs K).card : ℝ) := by exact_mod_cast hJW_le
    linarith only [htrim_r, hE_r, hτ_r, hNr, hOmix_sum, hO₄r, hC₅r, hJWr]
  -- Average `hperK` over `μ` on `KP`:
  let prob (u : V) : ℝ := ∑ K ∈ KP, if u ∈ K then μ K else 0
  have havg_y :
      (∑ v ∈ N, ((d.w v - 1 : ℕ) : ℝ) * prob v) +
      (∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ∑ v ∈ O, prob v else ∑ v ∈ O, ((d.w v - 1 : ℕ) : ℝ) * prob v) +
      (∑ O ∈ O₄, ((3 * O.card - 2 : ℕ) : ℝ)) + (8 : ℝ) * (C₅fam.card : ℝ) +
      ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) + (∑ a ∈ A₃, (fa a : ℝ) * prob a) ≤ (d.y : ℝ) := by
    have h1 : ∑ K ∈ KP, μ K *
        (((∑ v ∈ K ∩ N, (d.w v - 1) : ℕ) : ℝ) +
         (∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ)) +
         (∑ O ∈ O₄, ((3 * O.card - 2 : ℕ) : ℝ)) + (8 : ℝ) * (C₅fam.card : ℝ) +
         ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) + ((W.filter (fun x => g x ∈ K)).card : ℝ)) ≤ (d.y : ℝ) := by
      calc _ ≤ ∑ K ∈ KP, μ K * (d.y : ℝ) := Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (hperK K hK) (hμ_prob.1 K hK)
        _ = (d.y : ℝ) := by rw [← Finset.sum_mul, hμ_prob.2.2, one_mul]
    have hswap_gen : ∀ (S : Finset V), ∑ K ∈ KP, μ K * ((∑ v ∈ K ∩ S, (d.w v - 1) : ℕ) : ℝ) =
        ∑ v ∈ S, ((d.w v - 1 : ℕ) : ℝ) * prob v := fun S => by
      have hterm : ∀ K ∈ KP, μ K * ((∑ v ∈ K ∩ S, (d.w v - 1) : ℕ) : ℝ) =
          ∑ v ∈ S, if v ∈ K then ((d.w v - 1 : ℕ) : ℝ) * μ K else 0 := fun K _ => by
        rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter, show S.filter (fun v => v ∈ K) = K ∩ S by ext v; simp [and_comm]]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [prob]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
    have hswap_O : ∑ K ∈ KP, μ K * (∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ)) =
        ∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ∑ v ∈ O, prob v else ∑ v ∈ O, ((d.w v - 1 : ℕ) : ℝ) * prob v := by
      have hterm : ∀ K ∈ KP, μ K * (∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ)) =
          ∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * (μ K * ((K ∩ O).card : ℝ)) else μ K * ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ) := fun K _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun O _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun O _ => ?_
      by_cases h3 : IsPureW3Tri O
      · simp only [h3, ↓reduceIte, ← Finset.mul_sum]
        congr 1
        have hcard_eq : ∀ K ∈ KP, μ K * ((K ∩ O).card : ℝ) = ∑ v ∈ O, if v ∈ K then μ K else 0 := fun K _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, show O.filter (fun v => v ∈ K) = K ∩ O by ext v; simp [and_comm]]
        rw [Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
      · simp only [h3, ↓reduceIte]; exact hswap_gen O
    have hswap_W : ∑ a ∈ A₃, (fa a : ℝ) * prob a ≤ ∑ K ∈ KP, μ K * ((W.filter (fun x => g x ∈ K)).card : ℝ) := by
      have hle_K : ∀ K ∈ KP, (∑ a ∈ A₃, if a ∈ K then (fa a : ℝ) else 0) ≤ ((W.filter (fun x => g x ∈ K)).card : ℝ) := fun K _ => by
        have hsub : (A₃.filter (fun a => a ∈ K)).biUnion (fun a => W.filter (fun x => g x = a)) ⊆ W.filter (fun x => g x ∈ K) := fun x hx => by
          rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩; rcases Finset.mem_filter.mp hxa with ⟨hxW, rfl⟩
          exact Finset.mem_filter.mpr ⟨hxW, (Finset.mem_filter.mp ha).2⟩
        have hd : Set.PairwiseDisjoint (↑(A₃.filter (fun a => a ∈ K)) : Set V) (fun a => W.filter (fun x => g x = a)) :=
          fun _ _ _ _ hne => Finset.disjoint_left.mpr fun x h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hc := Finset.card_le_card hsub; rw [Finset.card_biUnion hd] at hc; rw [← Finset.sum_filter]; exact_mod_cast hc
      calc ∑ a ∈ A₃, (fa a : ℝ) * prob a
          = ∑ K ∈ KP, μ K * (∑ a ∈ A₃, if a ∈ K then (fa a : ℝ) else 0) := by
            have h1' : ∀ K ∈ KP, μ K * (∑ a ∈ A₃, if a ∈ K then (fa a : ℝ) else 0) =
                ∑ a ∈ A₃, if a ∈ K then (fa a : ℝ) * μ K else 0 := fun K _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h1', Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [prob]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
        _ ≤ _ := Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (hle_K K hK) (hμ_prob.1 K hK)
    have hconst : ∑ K ∈ KP, μ K * ((∑ O ∈ O₄, ((3 * O.card - 2 : ℕ) : ℝ)) + (8 : ℝ) * (C₅fam.card : ℝ) + ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ)) =
        (∑ O ∈ O₄, ((3 * O.card - 2 : ℕ) : ℝ)) + (8 : ℝ) * (C₅fam.card : ℝ) + ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) := by
      rw [← Finset.sum_mul, hμ_prob.2.2, one_mul]
    have hsplit : ∑ K ∈ KP, μ K * (((∑ v ∈ K ∩ N, (d.w v - 1) : ℕ) : ℝ) +
        (∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ)) +
        (∑ O ∈ O₄, ((3 * O.card - 2 : ℕ) : ℝ)) + (8 : ℝ) * (C₅fam.card : ℝ) +
        ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) + ((W.filter (fun x => g x ∈ K)).card : ℝ)) =
        (∑ K ∈ KP, μ K * ((∑ v ∈ K ∩ N, (d.w v - 1) : ℕ) : ℝ)) +
        (∑ K ∈ KP, μ K * (∑ O ∈ O_mix, if IsPureW3Tri O then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else ((∑ v ∈ K ∩ O, (d.w v - 1) : ℕ) : ℝ))) +
        (∑ K ∈ KP, μ K * ((∑ O ∈ O₄, ((3 * O.card - 2 : ℕ) : ℝ)) + (8 : ℝ) * (C₅fam.card : ℝ) + ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ))) +
        (∑ K ∈ KP, μ K * ((W.filter (fun x => g x ∈ K)).card : ℝ)) := by
      simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun K _ => by ring
    rw [hsplit, hswap_gen N, hswap_O, hconst] at h1; linarith only [h1, hswap_W]
  -- Probability floors on `N`, `O_mix`, and `A₃`:
  have hlow_N : (7 / 18 : ℝ) * ((∑ v ∈ N, (d.w v - 1) : ℕ) : ℝ) ≤ ∑ v ∈ N, ((d.w v - 1 : ℕ) : ℝ) * prob v := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hvN => ?_
    have hvU : v ∈ Usamp := Finset.mem_union_right _ (hN_sub_H₀ hvN)
    rw [mul_comm (7 / 18 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((kappaLocalPaletteDeg_anti (hUsamp_in3 v hvU)).trans (hμ_cov v hvU)) (Nat.cast_nonneg _)
  have hlow_Omix : ∀ O ∈ O_mix,
      (if IsPureW3Tri O then (10 / 3 : ℝ) else (4 / 9 : ℝ) * ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ)) ≤
      (if IsPureW3Tri O then (5 / 2 : ℝ) * ∑ v ∈ O, prob v else ∑ v ∈ O, ((d.w v - 1 : ℕ) : ℝ) * prob v) := fun O hO => by
    have hprob49 : ∀ v ∈ O, (4 / 9 : ℝ) ≤ prob v := fun v hvO => by
      have hvH₀ := (hOmix_spec O hO).1 hvO
      have hdeg2 : D.inDegOn Usamp v ≤ 2 := by
        have := hUsamp_in_H₀ v hvH₀; have := (hOmix_spec O hO).2.2.1 v hvO; omega
      have hle := kappaLocalPaletteDeg_anti hdeg2; simp only [kappaLocalPaletteDeg] at hle
      exact hle.trans (hμ_cov v (Finset.mem_union_right _ hvH₀))
    split_ifs with h3
    · have hsum49 : (4 / 9 : ℝ) * (O.card : ℝ) ≤ ∑ v ∈ O, prob v := by
        calc (4 / 9 : ℝ) * (O.card : ℝ) = ∑ _v ∈ O, (4 / 9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ O, prob v := Finset.sum_le_sum hprob49
      rw [h3.1] at hsum49; norm_num at hsum49; linarith only [hsum49]
    · rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun v hvO => by
        rw [mul_comm (4 / 9 : ℝ)]; exact mul_le_mul_of_nonneg_left (hprob49 v hvO) (Nat.cast_nonneg _)
  have hEq12 : (4 * (W.card : ℝ) - 11 * (Good.card : ℝ)) / 3 ≤ ∑ a ∈ A₃, (fa a : ℝ) * prob a := by
    have hpt : ∀ a ∈ Good, (4 * (fa a : ℝ) - 11) / 3 ≤ if a ∈ A₃ then (fa a : ℝ) * prob a else 0 := fun a haGood => by
      have hfa_le6 : fa a ≤ 6 := (Finset.card_le_card fun x hx =>
        D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸ (hg_spec x (Finset.mem_filter.mp hx).1).2⟩).trans (hΔ a)
      by_cases ha3 : a ∈ A₃
      · simp only [ha3, ↓reduceIte]
        have hfa3 : 3 ≤ fa a := (Finset.mem_filter.mp ha3).2
        have hdeg := hUsamp_in_A₃ a ha3; have hp := hμ_cov a (Finset.mem_union_left _ ha3)
        rcases (show fa a = 3 ∨ fa a = 4 ∨ fa a = 5 ∨ fa a = 6 by omega) with hf | hf | hf | hf
        · have hle : (7 / 18 : ℝ) ≤ prob a := (show (7 / 18 : ℝ) = kappaLocalPaletteDeg 3 by rfl).trans_le ((kappaLocalPaletteDeg_anti (by omega)).trans hp)
          rw [hf]; norm_num; linarith only [hle]
        · have hle : (4 / 9 : ℝ) ≤ prob a := (show (4 / 9 : ℝ) = kappaLocalPaletteDeg 2 by rfl).trans_le ((kappaLocalPaletteDeg_anti (by omega)).trans hp)
          rw [hf]; norm_num; linarith only [hle]
        · have hle : (28 / 45 : ℝ) ≤ prob a := (show (28 / 45 : ℝ) = kappaLocalPaletteDeg 1 by rfl).trans_le ((kappaLocalPaletteDeg_anti (by omega)).trans hp)
          rw [hf]; norm_num; linarith only [hle]
        · have hle : (1 : ℝ) ≤ prob a := (show (1 : ℝ) = kappaLocalPaletteDeg 0 by rfl).trans_le ((kappaLocalPaletteDeg_anti (by omega)).trans hp)
          rw [hf]; norm_num; linarith only [hle]
      · simp only [ha3, ↓reduceIte]
        have hfa2 : fa a ≤ 2 := by by_contra h3; exact ha3 (Finset.mem_filter.mpr ⟨haGood, by omega⟩)
        have hfar : (fa a : ℝ) ≤ 2 := by exact_mod_cast hfa2
        linarith only [hfar]
    have hsum_pt := Finset.sum_le_sum hpt
    rw [← Finset.sum_filter, show Good.filter (fun a => a ∈ A₃) = A₃ by ext a; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => (Finset.mem_filter.mp h).1] at hsum_pt
    have hLHS : ∑ a ∈ Good, (4 * (fa a : ℝ) - 11) / 3 = (4 * (W.card : ℝ) - 11 * (Good.card : ℝ)) / 3 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum_fa, Finset.sum_const, nsmul_eq_mul, mul_comm (Good.card : ℝ)]
    linarith only [hsum_pt, hLHS]
  have hGood_card : Good.card + Bad.card = Dis₀.card := by
    have h := Finset.card_sdiff_add_card_inter Dis₀ Bad; rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ Dis₀)] at h; exact h
  -- Scaled Eq. (13):
  have hEq13 :
      (7 / 6 : ℝ) * ((∑ v ∈ N, (d.w v - 1) : ℕ) : ℝ) +
      (∑ O ∈ O_mix, if IsPureW3Tri O then (10 : ℝ) else (4 / 3 : ℝ) * ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ)) +
      (∑ O ∈ O₄, (3 : ℝ) * ((3 * O.card - 2 : ℕ) : ℝ)) + (24 : ℝ) * (C₅fam.card : ℝ) +
      (3 : ℝ) * ((Jp N).card : ℝ) + (3 : ℝ) * ((Jp V₁).card : ℝ) +
      (15 : ℝ) * ((d.E R₀ : ℝ) + (d.τ R₀ : ℝ)) - (4 : ℝ) * (J.card : ℝ) ≤ (14 : ℝ) * (d.y : ℝ) := by
    have hO_sum_low := Finset.sum_le_sum hlow_Omix
    have hO3_mul : (3 : ℝ) * ∑ O ∈ O_mix, (if IsPureW3Tri O then (10 / 3 : ℝ) else (4 / 9 : ℝ) * ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ)) =
        ∑ O ∈ O_mix, if IsPureW3Tri O then (10 : ℝ) else (4 / 3 : ℝ) * ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun O _ => by split_ifs <;> ring
    have hO₄_mul : (3 : ℝ) * ∑ O ∈ O₄, ((3 * O.card - 2 : ℕ) : ℝ) = ∑ O ∈ O₄, (3 : ℝ) * ((3 * O.card - 2 : ℕ) : ℝ) :=
      Finset.mul_sum _ _ _
    have hEq3_r : (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) + (Dis₀.card : ℝ) + ((d.Z \ R₀).card : ℝ) ≤ (d.y : ℝ) := by exact_mod_cast hEq3
    have hEq4_r : (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) ≤ (J.card : ℝ) + ((d.Z \ R₀).card : ℝ) + (Bad.card : ℝ) + (W.card : ℝ) := by exact_mod_cast hEq4
    have hG_r : (Good.card : ℝ) + (Bad.card : ℝ) = (Dis₀.card : ℝ) := by exact_mod_cast hGood_card
    have hz_nn : (0 : ℝ) ≤ ((d.Z \ R₀).card : ℝ) := Nat.cast_nonneg _
    have hb_nn : (0 : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_nonneg _
    linarith only [havg_y, hlow_N, hO_sum_low, hO3_mul, hO₄_mul, hEq12, hEq3_r, hEq4_r, hG_r, hz_nn, hb_nn]
  -- Split `d.E R₀`, `d.τ R₀`, `J.card`, `d.L` across the 5 parts!
  have hE_split : d.E R₀ =
      (∑ v ∈ N ∩ D.closedInOn d.F R₀, (d.w v - 1)) +
      (∑ O ∈ O_mix, ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1)) +
      (∑ O ∈ O₄, ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1)) +
      (∑ U ∈ C₅fam, ∑ v ∈ U ∩ D.closedInOn d.F R₀, (d.w v - 1)) := by
    have hV₁_z : ∑ v ∈ V₁ ∩ D.closedInOn d.F R₀, (d.w v - 1) = 0 :=
      Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
    have h1 : d.D₀ R₀ = (V₁ ∩ D.closedInOn d.F R₀) ∪ (N ∩ D.closedInOn d.F R₀) ∪
        (CycMix ∩ D.closedInOn d.F R₀) ∪ (Cyc₄ ∩ D.closedInOn d.F R₀) ∪ (C₅all ∩ D.closedInOn d.F R₀) := by
      dsimp only [MinQKDecomp.D₀]; rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
    dsimp only [MinQKDecomp.E]
    rw [h1, Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NM4_5.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NM_4.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁N_Mix.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.sum_union (hd_V₁_N.mono Finset.inter_subset_left Finset.inter_subset_left),
      hV₁_z, zero_add, hsum_biUnion_inter O_mix _ _ hOmix_disj,
      ← hO₄_bi', hsum_biUnion_inter O₄ _ _ hO₄_disj, hsum_biUnion_inter C₅fam _ _ hC₅_disj]
  have hτ_split : d.τ R₀ =
      (V₁ ∩ D.inNbrsOnSet d.F R₀).card + (N ∩ D.inNbrsOnSet d.F R₀).card +
      (∑ O ∈ O_mix, (O ∩ D.inNbrsOnSet d.F R₀).card) +
      (∑ O ∈ O₄, (O ∩ D.inNbrsOnSet d.F R₀).card) +
      (∑ U ∈ C₅fam, (U ∩ D.inNbrsOnSet d.F R₀).card) := by
    have h1 : d.T ∩ D.inNbrsOnSet d.F R₀ = (V₁ ∩ D.inNbrsOnSet d.F R₀) ∪ (N ∩ D.inNbrsOnSet d.F R₀) ∪
        (CycMix ∩ D.inNbrsOnSet d.F R₀) ∪ (Cyc₄ ∩ D.inNbrsOnSet d.F R₀) ∪ (C₅all ∩ D.inNbrsOnSet d.F R₀) := by
      rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
    dsimp only [MinQKDecomp.τ]
    rw [h1, Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NM4_5.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NM_4.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁N_Mix.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_union_of_disjoint (hd_V₁_N.mono Finset.inter_subset_left Finset.inter_subset_left),
      hcard_biUnion_inter O_mix _ hOmix_disj, ← hO₄_bi', hcard_biUnion_inter O₄ _ hO₄_disj, hcard_biUnion_inter C₅fam _ hC₅_disj]
  have hJ_split : J.card = (Jp V₁).card + (Jp N).card +
      (∑ O ∈ O_mix, (Jp O).card) + (∑ O ∈ O₄, (Jp O).card) + (∑ U ∈ C₅fam, (Jp U).card) := by
    have h1 : J = Jp V₁ ∪ Jp N ∪ Jp CycMix ∪ Jp Cyc₄ ∪ Jp C₅all := by
      ext x; simp only [Jp, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hxJ => by
          have hwxT := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hwit_spec x hxJ).1).1).1
          rcases hT_sub_parts (wit x) hwxT with h | h | h | h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxJ, h⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxJ, h⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨hxJ, h⟩))
          · exact Or.inl (Or.inr ⟨hxJ, h⟩)
          · exact Or.inr ⟨hxJ, h⟩,
        fun h => by rcases h with ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
    have hdJ : ∀ {U₁ U₂ : Finset V}, Disjoint U₁ U₂ → Disjoint (Jp U₁) (Jp U₂) := fun hU =>
      Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp hU (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [h1]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
          have hx5 := (Finset.mem_filter.mp h2).2
          have hx1 : wit x ∈ V₁ ∪ N ∪ CycMix ∪ Cyc₄ := by
            rcases Finset.mem_union.mp h1 with h1' | h4
            · rcases Finset.mem_union.mp h1' with h1'' | hM
              · rcases Finset.mem_union.mp h1'' with hV | hN
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hV).2))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hN).2))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hM).2)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mp h4).2
          exact Finset.disjoint_left.mp hd_V₁NM4_5 hx1 hx5),
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
          have hx4 := (Finset.mem_filter.mp h2).2
          have hx1 : wit x ∈ V₁ ∪ N ∪ CycMix := by
            rcases Finset.mem_union.mp h1 with h1' | hM
            · rcases Finset.mem_union.mp h1' with hV | hN
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hV).2)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hN).2)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mp hM).2
          exact Finset.disjoint_left.mp hd_V₁NM_4 hx1 hx4),
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
          have hxM := (Finset.mem_filter.mp h2).2
          have hx1 : wit x ∈ V₁ ∪ N := (Finset.mem_union.mp h1).elim
            (fun hV => Finset.mem_union_left _ (Finset.mem_filter.mp hV).2)
            (fun hN => Finset.mem_union_right _ (Finset.mem_filter.mp hN).2)
          exact Finset.disjoint_left.mp hd_V₁N_Mix hx1 hxM),
        Finset.card_union_of_disjoint (hdJ hd_V₁_N),
        hcard_Jp_biUnion O_mix hOmix_disj, ← hO₄_bi', hcard_Jp_biUnion O₄ hO₄_disj, hcard_Jp_biUnion C₅fam hC₅_disj]
  have hL_split : d.L = (∑ v ∈ N, (d.w v - 1)) + (∑ O ∈ O_mix, ∑ v ∈ O, (d.w v - 1)) +
      (∑ O ∈ O₄, 3 * O.card) + 10 * C₅fam.card := by
    have hV₁0 : ∑ v ∈ V₁, (d.w v - 1) = 0 := Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hLO₄ : ∑ v ∈ Cyc₄, (d.w v - 1) = ∑ O ∈ O₄, 3 * O.card := by
      rw [← hO₄_bi', Finset.sum_biUnion hO₄_disj]; simp only [id_eq]
      refine Finset.sum_congr rfl fun O hO => ?_
      rw [Finset.sum_congr rfl fun v hv => show d.w v - 1 = 3 by have := (hO₄_spec O hO).2.2 v hv; omega,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hLC₅ : ∑ v ∈ C₅all, (d.w v - 1) = 10 * C₅fam.card := by
      rw [Finset.sum_biUnion hC₅_disj]; simp only [id_eq]
      have h10 : ∀ U ∈ C₅fam, ∑ v ∈ U, (d.w v - 1) = 10 := fun U hU => by
        rw [Finset.sum_congr rfl fun v hv => show d.w v - 1 = 2 by have := ((hC₅_reg U hU).2.1 v hv).1; omega,
          Finset.sum_const, smul_eq_mul, (hC₅_reg U hU).1]
      rw [Finset.sum_congr rfl h10, Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [MinQKDecomp.L]
    rw [hT_eq, Finset.sum_union hd_V₁NM4_5, Finset.sum_union hd_V₁NM_4, Finset.sum_union hd_V₁N_Mix,
      Finset.sum_union hd_V₁_N, hV₁0, zero_add, Finset.sum_biUnion hOmix_disj, hLO₄, hLC₅]
    simp only [id_eq]
  -- Verify `14 * L_part` on EVERY part!
  have hpart_V₁ : (0 : ℝ) ≤ (15 : ℝ) * ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) - ((Jp V₁).card : ℝ) := by
    have h1 := hJp_le V₁
    have h1r : ((Jp V₁).card : ℝ) ≤ ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by exact_mod_cast (by omega : (Jp V₁).card ≤ (V₁ ∩ D.inNbrsOnSet d.F R₀).card)
    linarith only [h1r, Nat.cast_nonneg (α := ℝ) (V₁ ∩ D.inNbrsOnSet d.F R₀).card]
  have hpart_N : (14 : ℝ) * ((∑ v ∈ N, (d.w v - 1) : ℕ) : ℝ) ≤
      (7 / 6 : ℝ) * ((∑ v ∈ N, (d.w v - 1) : ℕ) : ℝ) +
      (15 : ℝ) * (((∑ v ∈ N ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((N ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) -
      ((Jp N).card : ℝ) := by
    obtain ⟨hLN, h2U₁'⟩ := hN_guar d.F R₀ (hH₀_sub_H.trans d.H_subset_F) hR₀.1 hR₀.2.1 (Finset.subset_union_right.trans hKR₀_cov)
    have hEN_le := Finset.sum_le_sum_of_subset (f := fun v => d.w v - 1) (Finset.inter_subset_left (s₁ := N) (s₂ := D.closedInOn d.F R₀))
    have hJN := hJp_le N
    have h1r : ((∑ v ∈ N, (d.w v - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ N ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((N ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + (r : ℝ) := by exact_mod_cast hLN
    have h2r : (8 : ℝ) * (r : ℝ) ≤ ((∑ v ∈ N ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 * r ≤ ∑ v ∈ N ∩ D.closedInOn d.F R₀, (d.w v - 1))
    have h3r : ((∑ v ∈ N ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ N, (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hEN_le
    have h4r : ((Jp N).card : ℝ) ≤ ((N ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by exact_mod_cast (by omega : (Jp N).card ≤ (N ∩ D.inNbrsOnSet d.F R₀).card)
    linarith only [h1r, h2r, h3r, h4r]
  have hpart_Omix : ∀ O ∈ O_mix,
      (14 : ℝ) * ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ) ≤
      (if IsPureW3Tri O then (10 : ℝ) else (4 / 3 : ℝ) * ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ)) +
      (15 : ℝ) * (((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) -
      (4 : ℝ) * ((Jp O).card : ℝ) := fun O hO => by
    obtain ⟨hEO, hcases⟩ := hOmix_guar O hO d.F R₀ (hH₀_sub_H.trans d.H_subset_F) hR₀.1 hR₀.2.1 (Finset.subset_union_right.trans hKR₀_cov)
    have hO3 := (hOmix_spec O hO).2.1
    have hOw34 := (hOmix_spec O hO).2.2.1
    have hJO := hJp_le O
    have hLO_ge6 : 6 ≤ ∑ v ∈ O, (d.w v - 1) := by
      calc 6 ≤ 2 * O.card := by omega
        _ = ∑ _v ∈ O, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ O, (d.w v - 1) := Finset.sum_le_sum fun v hv => by have := hOw34 v hv; omega
    have hσ_mono : (O ∩ D.inNbrsOnSet d.F (R₀ ∩ H₀)).card ≤ (O ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzF, u, hu, hzu⟩
        exact Finset.mem_filter.mpr ⟨hzF, u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hH₀_sub_T (Finset.mem_inter.mp hu).2⟩, hzu⟩)
    have hloc : 15 * (∑ v ∈ O, (d.w v - 1)) + 4 * (Jp O).card ≤
        15 * ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1)) + (O ∩ D.inNbrsOnSet d.F R₀).card) + 15 := by
      rcases hcases with hfull | ⟨hτ1, hτ1_σ⟩
      · rw [Finset.inter_eq_left.mpr hfull]; omega
      · by_cases hτeq1 : (O ∩ D.inNbrsOnSet d.F R₀).card = 1
        · have hσ1 := hτ1_σ hτeq1; omega
        · omega
    have hloc_r : (15 : ℝ) * ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ) + 4 * ((Jp O).card : ℝ) ≤
        15 * (((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) + 15 := by exact_mod_cast hloc
    split_ifs with h3
    · have hLO6 : ∑ v ∈ O, (d.w v - 1) = 6 := by
        rw [Finset.sum_congr rfl fun v hv => show d.w v - 1 = 2 by rw [h3.2 v hv], Finset.sum_const, smul_eq_mul, h3.1]
      rw [hLO6] at hloc_r ⊢; norm_num at hloc_r ⊢; linarith only [hloc_r]
    · have hLO_ge7 : 7 ≤ ∑ v ∈ O, (d.w v - 1) := by
        by_cases hcard3 : O.card = 3
        · have hex4 : ∃ v ∈ O, d.w v = 4 := by
            by_contra hno; push Not at hno
            exact h3 ⟨hcard3, fun v hv => (hOw34 v hv).resolve_right (hno v hv)⟩
          rcases hex4 with ⟨v₄, hv₄O, hw₄⟩
          have hsp := Finset.add_sum_erase O (fun v => d.w v - 1) hv₄O
          have her : 2 * (O.erase v₄).card ≤ ∑ v ∈ O.erase v₄, (d.w v - 1) := by
            calc 2 * (O.erase v₄).card = ∑ _v ∈ O.erase v₄, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun v hv => by have := hOw34 v (Finset.mem_of_mem_erase hv); omega
          rw [Finset.card_erase_of_mem hv₄O, hcard3] at her; omega
        · calc 7 ≤ 2 * O.card := by omega
            _ = ∑ _v ∈ O, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun v hv => by have := hOw34 v hv; omega
      have h7r : (7 : ℝ) ≤ ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hLO_ge7
      linarith only [hloc_r, h7r]
  have hpart_O₄ : ∀ O ∈ O₄,
      (14 : ℝ) * ((3 * O.card : ℕ) : ℝ) ≤
      (3 : ℝ) * ((3 * O.card - 2 : ℕ) : ℝ) +
      (15 : ℝ) * (((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) -
      (4 : ℝ) * ((Jp O).card : ℝ) := fun O hO => by
    obtain ⟨hEO, hcases⟩ := hO₄_loc O hO R₀ hR₀.1 hR₀.2.1 ((Finset.subset_union_left.trans Finset.subset_union_left).trans hKR₀_cov)
    have hO3 := (hO₄_spec O hO).2.1; have hOw := (hO₄_spec O hO).2.2; have hJO := hJp_le O
    have hmul : 3 * O.card = 3 * (O.card - 1) + 3 := by omega
    have hloc : 45 * O.card + 4 * (Jp O).card ≤
        15 * ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1)) + (O ∩ D.inNbrsOnSet d.F R₀).card) + 30 := by
      rcases hcases with hfull | ⟨hτ1, hτ1_σ⟩
      · have hEfull : ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) = 3 * O.card := by
          rw [Finset.inter_eq_left.mpr hfull, Finset.sum_congr rfl fun v hv => show d.w v - 1 = 3 by rw [hOw v hv],
            Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      · by_cases hτeq1 : (O ∩ D.inNbrsOnSet d.F R₀).card = 1
        · have hσ1 := hτ1_σ hτeq1; omega
        · omega
    have hloc_r : (45 : ℝ) * (O.card : ℝ) + 4 * ((Jp O).card : ℝ) ≤
        15 * (((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) + 30 := by exact_mod_cast hloc
    have hcast : ((3 * O.card - 2 : ℕ) : ℝ) = 3 * (O.card : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * O.card)]; push_cast; ring
    have h3r : (3 : ℝ) ≤ (O.card : ℝ) := by exact_mod_cast hO3
    rw [hcast, Nat.cast_mul, Nat.cast_ofNat]; linarith only [hloc_r, h3r]
  have hpart_C₅ : ∀ U ∈ C₅fam,
      (140 : ℝ) ≤ (24 : ℝ) +
      (15 : ℝ) * (((∑ v ∈ U ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((U ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) -
      (4 : ℝ) * ((Jp U).card : ℝ) := fun U hU => by
    have hTU_cov : T_C5 U ⊆ D.closedInOn d.F R₀ := fun z hz =>
      hKR₀_cov (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U, hU, hz⟩)))
    obtain ⟨hEU, hτ2, hτ2_σ⟩ := (hC₅_guar U hU).2.2.choose_spec.2.2.2 R₀ hR₀.1 hR₀.2.1 (by simpa [T_C5, hU] using hTU_cov)
    have hJU := hJp_le U
    have hnat : 116 + 4 * (Jp U).card ≤
        15 * ((∑ v ∈ U ∩ D.closedInOn d.F R₀, (d.w v - 1)) + (U ∩ D.inNbrsOnSet d.F R₀).card) := by
      by_cases h2 : (U ∩ D.inNbrsOnSet d.F R₀).card = 2
      · have hσ1 := hτ2_σ h2; omega
      · omega
    have hnat_r : (116 : ℝ) + 4 * ((Jp U).card : ℝ) ≤
        15 * (((∑ v ∈ U ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((U ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) := by exact_mod_cast hnat
    linarith only [hnat_r]
  -- Sum all 5 parts to get `14 * d.L ≤ 14 * d.y`, hence `2 * d.Q.card ≤ Fintype.card V`!
  have hsum_Omix := Finset.sum_le_sum hpart_Omix
  have hsum_O₄ := Finset.sum_le_sum hpart_O₄
  have hsum_C₅ := Finset.sum_le_sum hpart_C₅
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_Omix hsum_O₄ hsum_C₅
  have hEr : (d.E R₀ : ℝ) = ((∑ v ∈ N ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
      (∑ O ∈ O_mix, ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) +
      (∑ O ∈ O₄, ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) +
      (∑ U ∈ C₅fam, ((∑ v ∈ U ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) := by
    rw [hE_split]; simp only [Nat.cast_add, Nat.cast_sum]
  have hτr : (d.τ R₀ : ℝ) = ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + ((N ∩ D.inNbrsOnSet d.F R₀).card : ℝ) +
      (∑ O ∈ O_mix, ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) +
      (∑ O ∈ O₄, ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) +
      (∑ U ∈ C₅fam, ((U ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) := by
    rw [hτ_split]; simp only [Nat.cast_add, Nat.cast_sum]
  have hJr : (J.card : ℝ) = ((Jp V₁).card : ℝ) + ((Jp N).card : ℝ) +
      (∑ O ∈ O_mix, ((Jp O).card : ℝ)) + (∑ O ∈ O₄, ((Jp O).card : ℝ)) + (∑ U ∈ C₅fam, ((Jp U).card : ℝ)) := by
    rw [hJ_split]; simp only [Nat.cast_add, Nat.cast_sum]
  have hLr : (d.L : ℝ) = ((∑ v ∈ N, (d.w v - 1) : ℕ) : ℝ) +
      (∑ O ∈ O_mix, ((∑ v ∈ O, (d.w v - 1) : ℕ) : ℝ)) +
      (∑ O ∈ O₄, ((3 * O.card : ℕ) : ℝ)) + 10 * (C₅fam.card : ℝ) := by
    rw [hL_split]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  have h14Ly : (14 : ℝ) * (d.L : ℝ) ≤ (14 : ℝ) * (d.y : ℝ) := by
    simp only [← Finset.mul_sum] at hEq13
    linarith only [hEq13, hpart_V₁, hpart_N, hsum_Omix, hsum_O₄, hsum_C₅, hEr, hτr, hJr, hLr]
  have hLy : d.L ≤ d.y := by exact_mod_cast (by linarith only [h14Ly] : (d.L : ℝ) ≤ (d.y : ℝ))
  have hpart := d.partition_eq; omega

/-- **Theorem 1.3 (HEADLINE, `Coverage.Digraph` Form — Exact `2 * D.q2 ≤ |V|` at `Δ⁻ ≤ 6` with
Automatic `Cyc₄ + 𝒞₅ + Cyc(U₁)` Peeling & Unrestricted `W₄ ∪ W₅`):**
Zero structural assumptions on `W₄` or `W₅`, and zero manual designation of Barrier B / C copies:
for any finite loopless sink-free digraph `D` with `Δ⁻(D) ≤ 6` (arbitrary digons), if some
minimum-QK decomposition satisfies `d⁻_{D^a[H₀]}(v) ≤ 4 - w(v)` solely on `w ∈ {2, 3}` after
automatically peeling `Cyc₄` and `𝒞₅`, then `2 * D.q2 ≤ Fintype.card V`! -/
theorem deltaIn_le_six_auto_peel_unrestricted_W4_W5_q2_le_half [inst : DecidableEq V]
    (D : Coverage.Digraph V) (_hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6)
    (hdecomp :
      let H_D := covToHR D
      ∃ d : MinQKDecomp H_D,
        let W₄ : Finset V := d.H.filter (fun v => d.w v = 4)
        let Cyc₄ : Finset V := W₄.filter (fun v => Relation.TransGen (H_D.asym.stepIn W₄) v v)
        let C₅fam : Finset (Finset V) := (d.H.powersetCard 5).filter (IsRegFiveTournamentW3 H_D d.w)
        let H₀ : Finset V := d.H \ (Cyc₄ ∪ C₅fam.biUnion id)
        ∀ v ∈ H₀, (d.w v = 2 ∨ d.w v = 3) → H_D.asym.inDegOn H₀ v + d.w v ≤ 4) :
    2 * D.q2 ≤ Fintype.card V := by
  obtain rfl : inst = Classical.decEq V := Subsingleton.elim _ _
  rcases hdecomp with ⟨d, hH₀_w23⟩
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have h2Q : 2 * d.Q.card ≤ Fintype.card V :=
    deltaIn_le_six_auto_peel_unrestricted_W4_W5_q2_le_half_hr (covToHR D) hΔ_hr d hH₀_w23
  have hq2_le : D.q2 ≤ d.Q.card :=
    D.q2_le_of_isQuasiKernel ((AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D d.Q).mp d.hQ)
  omega

end AutoPeelHalfClosure

/-! ## Section 4: Certified Obstructions 1.A (`pOrd` Dual Wall) & 1.B (`H₈^rot` Hole-Rotation Refutation) -/

section Obstructions1AB

/-- **Obstruction 1.A (`pord_deltaIn_six_dual_wall` — Exact `pOrd` Dual Wall on `W₃` at `Δ⁻ ≤ 6`):**
1. For ANY covered-vertex multiplier `c_E`, passive weight-3 credit `b03`, gap `lam`, weight `a3`,
   and arc-cancellation slope `β ∈ ℝ`: whenever `a3 ≤ 2 * c_E - 1 + b03 + 3 * lam` and the two
   balanced `W₃` rows `(i, o) = (0, 0)` and `(1, 1)` are non-negative,
   `max ((3 - 2 * c_E - 2 * b03) / 6) ((7 - 5 * c_E - 4 * b03) / 12) ≤ lam`.
2. Even under an **oracle** KP cover law achieving uniform `γ_KP = 1 / 2` across `U_samp`
   (`1 ≤ α`, `3 * α - 3 / 2 ≤ γ`), EVERY convex combination `θ ∈ [0, 1]` of Eq. (6) `(6/5, 0)`
   and the oracle Eq. (13) scheme forces **`1 / 30 ≤ lam`**.
3. Directly on `FResel 6 qFn α γ lam β`: whenever `qFn 2 ≤ 1 / 2`, `1 ≤ α`, `3 * α - 3 / 2 ≤ γ`,
   non-negativity at `(w, i, o) = (3, 0, 0)` and `(3, 1, 1)` forces **`1 / 30 ≤ lam`**! -/
theorem pord_deltaIn_six_dual_wall :
    (∀ c_E b03 lam a3 β : ℝ,
      a3 ≤ 2 * c_E - 1 + b03 + 3 * lam →
      0 ≤ a3 * pOrd 0 0 - (2 - 3 * lam - b03) + β * ((0 : ℝ) - 0) →
      0 ≤ a3 * pOrd 1 1 + (a3 - 1) - (2 - 3 * lam - b03) + β * ((1 : ℝ) - 1) →
      max ((3 - 2 * c_E - 2 * b03) / 6) ((7 - 5 * c_E - 4 * b03) / 12) ≤ lam) ∧
    (∀ α γ θ lam a3 β : ℝ,
      1 ≤ α → 3 * α - 3 / 2 ≤ γ → 0 ≤ θ → θ ≤ 1 →
      (let c_E := (1 - θ) * ((α + γ) / (1 + γ)) + θ * (6 / 5)
       let b03 := (1 - θ) * (1 / (1 + γ))
       a3 ≤ 2 * c_E - 1 + b03 + 3 * lam →
       0 ≤ a3 * pOrd 0 0 - (2 - 3 * lam - b03) + β * ((0 : ℝ) - 0) →
       0 ≤ a3 * pOrd 1 1 + (a3 - 1) - (2 - 3 * lam - b03) + β * ((1 : ℝ) - 1) →
       (1 / 30 : ℝ) ≤ lam)) ∧
    (∀ (qFn : ℕ → ℝ) (α γ lam β : ℝ),
      qFn 2 ≤ 1 / 2 → 1 ≤ α → 3 * α - 3 / 2 ≤ γ →
      0 ≤ FResel 6 qFn α γ lam β 3 0 0 →
      0 ≤ FResel 6 qFn α γ lam β 3 1 1 →
      (1 / 30 : ℝ) ≤ lam) := by
  have hpart1 : ∀ c_E b03 lam a3 β : ℝ,
      a3 ≤ 2 * c_E - 1 + b03 + 3 * lam →
      0 ≤ a3 * pOrd 0 0 - (2 - 3 * lam - b03) + β * ((0 : ℝ) - 0) →
      0 ≤ a3 * pOrd 1 1 + (a3 - 1) - (2 - 3 * lam - b03) + β * ((1 : ℝ) - 1) →
      max ((3 - 2 * c_E - 2 * b03) / 6) ((7 - 5 * c_E - 4 * b03) / 12) ≤ lam := by
    intro c_E b03 lam a3 β ha h00 h11
    have hp00 : pOrd 0 0 = 1 := by unfold pOrd; norm_num
    have hp11 : pOrd 1 1 = 2 / 3 := by unfold pOrd; norm_num
    rw [hp00] at h00; rw [hp11] at h11
    exact max_le (by linarith) (by linarith)
  refine ⟨hpart1, ?_, ?_⟩
  · intro α γ θ lam a3 β hα hγ hθ0 hθ1 c_E b03 ha h00 h11
    have h1γ_pos : (0 : ℝ) < 1 + γ := by linarith
    have hor : 2 * ((α + γ) / (1 + γ)) + 2 * (1 / (1 + γ)) ≤ 14 / 5 := by
      have hnum : 2 * (α + γ) + 2 ≤ (14 / 5) * (1 + γ) := by linarith
      have hrew : 2 * ((α + γ) / (1 + γ)) + 2 * (1 / (1 + γ)) = (2 * (α + γ) + 2) / (1 + γ) := by ring
      rw [hrew, div_le_iff₀ h1γ_pos]; linarith
    have hmix : 2 * c_E + 2 * b03 ≤ 14 / 5 := by
      dsimp only [c_E, b03]
      have h1 : 2 * ((1 - θ) * ((α + γ) / (1 + γ)) + θ * (6 / 5)) + 2 * ((1 - θ) * (1 / (1 + γ))) =
          (1 - θ) * (2 * ((α + γ) / (1 + γ)) + 2 * (1 / (1 + γ))) + θ * (12 / 5) := by ring
      rw [h1]; nlinarith
    have hlb := le_trans (le_max_left _ _) (hpart1 c_E b03 lam a3 β ha h00 h11)
    linarith
  · intro qFn α γ lam β hq2 hα hγ h00 h11
    have h1γ_pos : (0 : ℝ) < 1 + γ := by linarith
    have hF00 : 0 ≤ aResel 6 qFn α γ lam 3 * pOrd 0 0 - (2 - 3 * lam - b0Bonus 6 qFn γ 3) + β * ((0 : ℝ) - 0) := by
      unfold FResel tResel at h00; norm_num at h00 ⊢; linarith
    have hF11 : 0 ≤ aResel 6 qFn α γ lam 3 * pOrd 1 1 + (aResel 6 qFn α γ lam 3 - 1) -
        (2 - 3 * lam - b0Bonus 6 qFn γ 3) + β * ((1 : ℝ) - 1) := by
      unfold FResel tResel at h11; norm_num at h11 ⊢; linarith
    have ha_eq : aResel 6 qFn α γ lam 3 = 2 * ((α + γ) / (1 + γ)) - 1 + b0Bonus 6 qFn γ 3 + 3 * lam := by
      unfold aResel; norm_num; ring
    have hb0_le : b0Bonus 6 qFn γ 3 ≤ 1 / (1 + γ) := by
      unfold b0Bonus; simp only [show 6 - 4 ≤ 3 by omega, ↓reduceIte, show 6 - 1 - 3 = 2 by rfl]
      push_cast; rw [div_le_div_iff_of_pos_right h1γ_pos]; linarith
    have hor : 2 * ((α + γ) / (1 + γ)) + 2 * (1 / (1 + γ)) ≤ 14 / 5 := by
      have hrew : 2 * ((α + γ) / (1 + γ)) + 2 * (1 / (1 + γ)) = (2 * (α + γ) + 2) / (1 + γ) := by ring
      rw [hrew, div_le_iff₀ h1γ_pos]; linarith
    have hlb := le_trans (le_max_left _ _)
      (hpart1 ((α + γ) / (1 + γ)) (b0Bonus 6 qFn γ 3) lam (aResel 6 qFn α γ lam 3) β (le_of_eq ha_eq) hF00 hF11)
    linarith

/-- In-neighbor bitmasks `[12, 24, 40, 96, 128, 65, 4, 2]` of the 8-vertex oriented witness `H₈^rot`. -/
def h8rotInMask : Fin 8 → ℕ
  | ⟨0, _⟩ => 12
  | ⟨1, _⟩ => 24
  | ⟨2, _⟩ => 40
  | ⟨3, _⟩ => 96
  | ⟨4, _⟩ => 128
  | ⟨5, _⟩ => 65
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 2

/-- Computable adjacency predicate for `H₈^rot` (`u → v` iff bit `u` is set in `h8rotInMask v`). -/
def h8rotAdj (u v : Fin 8) : Bool := Nat.testBit (h8rotInMask v) u.val

/-- **Explicit 8-Vertex Oriented Weight-3 Witness `H₈^rot`** refuting arbitrary 2-color Hole-Rotation
Red-DAG selection (`N⁻ = [{2,3}, {3,4}, {3,5}, {5,6}, {7}, {0,6}, {2}, {1}]`). -/
def H8rot : HoleRotation.Digraph (Fin 8) where
  adj u v := h8rotAdj u v = true
  loopless v h := by fin_cases v <;> revert h <;> decide

/-- Exact Eq. (6) minimax score `6 * E + 5 * τ + σ` on `H₈^rot` (all weights `w ≡ 3`, `5 * L = 80`)
for a target DAG `K ⊆ Fin 8` against any independent hit `R ⊆ Fin 8`. -/
noncomputable def h8rotEq6Score (K R : Finset (Fin 8)) : ℕ :=
  let I_int := Finset.univ.filter (fun u : Fin 8 => u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r)
  let B0 := R ∪ I_int
  let Out := Finset.univ.filter (fun v : Fin 8 => ∃ r ∈ R, H8rot.adj r v)
  let I_ext := (K \ B0) ∪ Finset.univ.filter (fun v : Fin 8 => v ∉ B0 ∧ v ∉ Out ∧ H8rot.inDeg v = 2)
  let B := B0 ∪ I_ext
  6 * (2 * B.card) + 5 * (I_int.card + I_ext.card) + I_int.card

private def pop8 (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin 8 => Nat.testBit m v.val)).card

private def h8rotPeelStep (m : ℕ) : ℕ :=
  m &&& (255 - ∑ v : Fin 8, if Nat.testBit m v.val && ((h8rotInMask v &&& m) == 0) then 2 ^ v.val else 0)

private def h8rotPeel8 (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => h8rotPeel8 (h8rotPeelStep m) k

private def h8rotIsAcycMask (m : ℕ) : Bool := h8rotPeel8 m 8 == 0

private def h8rotIsIndepMask (m : ℕ) : Bool :=
  (List.finRange 8).all fun u =>
    !(Nat.testBit m u.val) || (List.finRange 8).all fun v => !(Nat.testBit m v.val) || !(h8rotAdj u v)

private def h8rotEq6ScoreMask (kMask rMask : ℕ) : ℕ :=
  let isIint (u : Fin 8) : Bool :=
    !(Nat.testBit rMask u.val) && (List.finRange 8).any (fun r => Nat.testBit rMask r.val && h8rotAdj u r)
  let isB0 (u : Fin 8) : Bool := Nat.testBit rMask u.val || isIint u
  let isOut (v : Fin 8) : Bool :=
    (List.finRange 8).any (fun r => Nat.testBit rMask r.val && h8rotAdj r v)
  let inDeg2 (v : Fin 8) : Bool :=
    ((List.finRange 8).countP (fun u => h8rotAdj u v)) == 2
  let isIext (v : Fin 8) : Bool :=
    (Nat.testBit kMask v.val && !(isB0 v)) || (!(isB0 v) && !(isOut v) && inDeg2 v)
  let isB (v : Fin 8) : Bool := isB0 v || isIext v
  let cntB := (List.finRange 8).countP isB
  let cntInt := (List.finRange 8).countP isIint
  let cntExt := (List.finRange 8).countP isIext
  6 * (2 * cntB) + 5 * (cntInt + cntExt) + cntInt

private def h8rotCert : Bool :=
  -- 1. Oriented & inDeg ≤ 2
  ((List.finRange 8).all fun u => (List.finRange 8).all fun v => !(h8rotAdj u v && h8rotAdj v u)) &&
  ((List.finRange 8).all fun v => (List.finRange 8).countP (fun u => h8rotAdj u v) ≤ 2) &&
  -- 2. C₅^{1,2}-free (no 5-mask has all inDeg=outDeg=2)
  ((List.range 256).all fun m =>
    ((List.finRange 8).countP (fun v => Nat.testBit m v.val) != 5) ||
    !((List.finRange 8).all fun v =>
      !(Nat.testBit m v.val) ||
      (((List.finRange 8).countP (fun u => Nat.testBit m u.val && h8rotAdj u v) == 2) &&
       ((List.finRange 8).countP (fun u => Nat.testBit m u.val && h8rotAdj v u) == 2)))) &&
  -- 3. Every acyclic mask has popcount ≤ 5; masks 31 ({0..4}), 224 ({5..7}), 91 ({0,1,3,4,6}) are acyclic
  ((List.range 256).all fun m => !(h8rotIsAcycMask m) || (List.finRange 8).countP (fun v => Nat.testBit m v.val) ≤ 5) &&
  h8rotIsAcycMask 31 && h8rotIsAcycMask 224 && h8rotIsAcycMask 91 &&
  -- 4. R_H = {0,1} (mask 3) is independent and scores 78 on K₁ = {0..4} (mask 31)
  h8rotIsIndepMask 3 && (h8rotEq6ScoreMask 31 3 == 78) &&
  -- 5. K₂ = {0,1,3,4,6} (mask 91) scores ≥ 90 against EVERY independent mask R ⊆ Fin 8!
  ((List.range 256).all fun r => !(h8rotIsIndepMask r) || (90 ≤ h8rotEq6ScoreMask 91 r))

private lemma h8rotCert_ok : h8rotCert = true := by decide +kernel

private def buildMask8 (p : Fin 8 → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * buildMask8 p k + if p ⟨7 - k, by omega⟩ then 1 else 0

private lemma buildMask8_spec (p : Fin 8 → Bool) :
    ∀ k ≤ 8, buildMask8 p k < 2 ^ k ∧
      ∀ j < k, Nat.testBit (buildMask8 p k) j = p ⟨7 - (k - 1 - j), by omega⟩ := by
  intro k hk; induction k with
  | zero => exact ⟨by norm_num [buildMask8], fun _ hj => by omega⟩
  | succ k ih =>
    obtain ⟨hlt, hspec⟩ := ih (by omega)
    constructor
    · dsimp only [buildMask8]; rw [Nat.pow_succ]; split_ifs <;> omega
    · intro j hj
      dsimp only [buildMask8]
      cases j with
      | zero =>
        rw [Nat.testBit_zero]
        have hidx : (⟨7 - k, by omega⟩ : Fin 8) = ⟨7 - (k + 1 - 1 - 0), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]; cases p ⟨7 - (k + 1 - 1 - 0), by omega⟩ <;> simp [Nat.add_mod]
      | succ j' =>
        rw [Nat.testBit_succ]
        have hdiv : (2 * buildMask8 p k + if p ⟨7 - k, by omega⟩ then 1 else 0) / 2 = buildMask8 p k := by
          split_ifs <;> omega
        rw [hdiv, hspec j' (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega

private lemma exists_mask8 (S : Finset (Fin 8)) :
    ∃ m < 256, ∀ v : Fin 8, v ∈ S ↔ Nat.testBit m v.val = true := by
  let p : Fin 8 → Bool := fun v => decide (v ∈ S)
  obtain ⟨hlt, hspec⟩ := buildMask8_spec p 8 le_rfl
  refine ⟨buildMask8 p 8, by norm_num at hlt; exact hlt, fun v => ?_⟩
  have h := hspec v.val v.isLt
  have hv_eq : (⟨7 - (8 - 1 - v.val), by omega⟩ : Fin 8) = v := Fin.ext (by dsimp only; omega)
  rw [hv_eq] at h; rw [h]; simp [p]

private lemma h8rotPeelStep_sub (m : ℕ) (v : Fin 8) :
    Nat.testBit (h8rotPeelStep m) v.val = true → Nat.testBit m v.val = true := by
  intro h; unfold h8rotPeelStep at h; rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h.1

private lemma h8rotPeelStep_of_mem_pred (m : ℕ) (hm : m < 256) {u v : Fin 8}
    (hu : Nat.testBit m u.val = true) (hv : Nat.testBit m v.val = true) (huv : h8rotAdj u v = true) :
    Nat.testBit (h8rotPeelStep m) v.val = true := by
  have hcheck : ∀ m' < 256, ∀ u' v' : Fin 8,
      Nat.testBit m' u'.val = true → Nat.testBit m' v'.val = true → h8rotAdj u' v' = true →
      Nat.testBit (h8rotPeelStep m') v'.val = true := by
    have hb : ((List.range 256).all fun m' =>
        (List.finRange 8).all fun u' => (List.finRange 8).all fun v' =>
          !(Nat.testBit m' u'.val && Nat.testBit m' v'.val && h8rotAdj u' v') ||
          Nat.testBit (h8rotPeelStep m') v'.val) = true := by decide +kernel
    intro m' hm' u' v' hu' hv' huv'
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb m' (List.mem_range.mpr hm'))
      u' (List.mem_finRange u')) v' (List.mem_finRange v')
    simp [hu', hv', huv'] at h1; exact h1
  exact hcheck m hm u v hu hv huv

private lemma h8rotPeelStep_lt256 (m : ℕ) (hm : m < 256) : h8rotPeelStep m < 256 := by
  have hcheck : ((List.range 256).all fun m' => h8rotPeelStep m' < 256) = true := by decide +kernel
  have h := List.all_eq_true.mp hcheck m (List.mem_range.mpr hm)
  simpa using h

private lemma h8rotPeelStep_drop (m : ℕ) (hm : m < 256) {v : Fin 8}
    (hv : Nat.testBit m v.val = true)
    (hno : ∀ u : Fin 8, Nat.testBit m u.val = true → h8rotAdj u v = false) :
    Nat.testBit (h8rotPeelStep m) v.val = false := by
  have hcheck : ((List.range 256).all fun m' =>
      (List.finRange 8).all fun v' =>
        !(Nat.testBit m' v'.val && (List.finRange 8).all (fun u' => !(Nat.testBit m' u'.val) || !(h8rotAdj u' v'))) ||
        !(Nat.testBit (h8rotPeelStep m') v'.val)) = true := by decide +kernel
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcheck m (List.mem_range.mpr hm)) v (List.mem_finRange v)
  have hall : (List.finRange 8).all (fun u' => !(Nat.testBit m u'.val) || !(h8rotAdj u' v)) = true := by
    rw [List.all_eq_true]; intro u _; cases hb : Nat.testBit m u.val
    · simp
    · simp [hno u hb]
  simp [hv, hall] at h1; exact h1

private lemma h8rot_isAcyclic_iff_mask (S : Finset (Fin 8)) {m : ℕ} (hm : m < 256)
    (hS : ∀ v : Fin 8, v ∈ S ↔ Nat.testBit m v.val = true) :
    H8rot.IsAcyclic S ↔ h8rotIsAcycMask m = true := by
  have hpeel_lt_gen : ∀ k m', m' < 256 → h8rotPeel8 m' k < 256 := fun k => by
    induction k with
    | zero => intro m' hm'; exact hm'
    | succ k ih => intro m' hm'; exact ih _ (h8rotPeelStep_lt256 m' hm')
  have hpeel_lt : ∀ k, h8rotPeel8 m k < 256 := fun k => hpeel_lt_gen k m hm
  have hpeel_eq_gen : ∀ k m', h8rotPeel8 m' (k + 1) = h8rotPeelStep (h8rotPeel8 m' k) := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro m'; exact ih (h8rotPeelStep m')
  have hpeel_eq : ∀ k, h8rotPeel8 m (k + 1) = h8rotPeelStep (h8rotPeel8 m k) := fun k => hpeel_eq_gen k m
  constructor
  · intro hacyc
    -- In an acyclic `S`, if `h8rotPeel8 m 8 ≠ 0`, some nonempty `U ⊆ S` survives `h8rotPeelStep`
    -- (fixed point since `popcount` decreases at most 8 times), so every `v ∈ U` has an in-neighbor in `U`,
    -- yielding a cycle in `S`, contradiction!
    unfold h8rotIsAcycMask; simp only [beq_iff_eq]
    by_contra hne
    have hset_sub : ∀ k, Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m (k + 1)) v.val = true) ⊆
        Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m k) v.val = true) := fun k v hv => by
      rw [Finset.mem_filter] at hv ⊢; rw [hpeel_eq] at hv
      exact ⟨Finset.mem_univ _, h8rotPeelStep_sub _ v hv.2⟩
    have hcard_le : ∀ k, (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m (k + 1)) v.val = true)).card ≤
        (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m k) v.val = true)).card :=
      fun k => Finset.card_le_card (hset_sub k)
    have hpos8 : 0 < (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m 8) v.val = true)).card := by
      have hcheck : ((List.range 256).all fun m' => (m' == 0) || (List.finRange 8).any (fun v => Nat.testBit m' v.val)) = true := by decide +kernel
      have h1 := List.all_eq_true.mp hcheck (h8rotPeel8 m 8) (List.mem_range.mpr (hpeel_lt 8))
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h1
      rcases h1 with h0 | ⟨v, hv⟩
      · exact absurd h0 hne
      · exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hle0 : (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m 0) v.val = true)).card ≤ 8 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
    have hex_eq : ∃ k < 8, (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m (k + 1)) v.val = true)).card =
        (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m k) v.val = true)).card := by
      by_contra hno; push Not at hno
      have hlt : ∀ k < 8, (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m (k + 1)) v.val = true)).card + 1 ≤
          (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m k) v.val = true)).card := fun k hk => by
        have := hcard_le k; have := hno k hk; omega
      have h0 := hlt 0 (by omega); have h1 := hlt 1 (by omega); have h2 := hlt 2 (by omega)
      have h3 := hlt 3 (by omega); have h4 := hlt 4 (by omega); have h5 := hlt 5 (by omega)
      have h6 := hlt 6 (by omega); have h7 := hlt 7 (by omega)
      simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7; omega
    rcases hex_eq with ⟨k, hk, hceq⟩
    let U := Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m k) v.val = true)
    have hU_eq : Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m (k + 1)) v.val = true) = U :=
      Finset.eq_of_subset_of_card_le (hset_sub k) (le_of_eq hceq.symm)
    have hU_sub_S : U ⊆ S := by
      have hsub_all : ∀ j, Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m j) v.val = true) ⊆ S := fun j => by
        induction j with
        | zero => intro v hv; exact (hS v).mpr (Finset.mem_filter.mp hv).2
        | succ j ih => exact (hset_sub j).trans ih
      exact hsub_all k
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by
      have hmono : ∀ a b, a ≤ b → (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m b) v.val = true)).card ≤
          (Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m a) v.val = true)).card := fun a b hab => by
        induction hab with | refl => exact le_rfl | step _ ih => exact (hcard_le _).trans ih
      have := hmono k 8 (by omega); dsimp only [U]; omega)
    have hU_pred : ∀ v ∈ U, ∃ u ∈ U, H8rot.adj u v := fun v hv => by
      by_contra hno; push Not at hno
      have hv_k : Nat.testBit (h8rotPeel8 m k) v.val = true := (Finset.mem_filter.mp hv).2
      have hdrop := h8rotPeelStep_drop (h8rotPeel8 m k) (hpeel_lt k) hv_k fun u hu => by
        cases hb : h8rotAdj u v
        · rfl
        · exact False.elim (hno u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) hb)
      have hv_in1 : v ∈ Finset.univ.filter (fun v : Fin 8 => Nat.testBit (h8rotPeel8 m (k + 1)) v.val = true) := by
        rwa [hU_eq]
      have hv_k1 : Nat.testBit (h8rotPeel8 m (k + 1)) v.val = true := (Finset.mem_filter.mp hv_in1).2
      rw [hpeel_eq, hdrop] at hv_k1; simp at hv_k1
    obtain ⟨v₀, hv₀U⟩ := hU_ne
    let prev : {v // v ∈ U} → {v // v ∈ U} := fun x => ⟨(hU_pred x.1 x.2).choose, (hU_pred x.1 x.2).choose_spec.1⟩
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (prev^[n]) ⟨v₀, hv₀U⟩)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    have hstep_walk : ∀ t : ℕ, 0 < t → ∀ x : {v // v ∈ U},
        Relation.TransGen (H8rot.stepIn S) ((prev^[t]) x).1 x.1 := fun t => by
      induction t with
      | zero => intro h; omega
      | succ t ih =>
        intro _ x
        have h1 : H8rot.stepIn S (prev x).1 x.1 :=
          ⟨hU_sub_S (prev x).2, hU_sub_S x.2, (hU_pred x.1 x.2).choose_spec.2⟩
        by_cases ht0 : t = 0
        · subst ht0; exact Relation.TransGen.single h1
        · rw [Function.iterate_succ_apply]
          exact (ih (by omega) (prev x)).tail h1
    have hcyc := hstep_walk (j - i) (by omega) ((prev^[i]) ⟨v₀, hv₀U⟩)
    rw [← Function.iterate_add_apply, show j - i + i = j by omega, ← heq] at hcyc
    exact hacyc _ hcyc
  · intro hzero v hcyc
    unfold h8rotIsAcycMask at hzero; simp only [beq_iff_eq] at hzero
    -- Every vertex of a cycle in `S` survives EVERY `h8rotPeelStep`, contradicting `h8rotPeel8 m 8 = 0`!
    have hsurv : ∀ k, ∀ w : Fin 8, Relation.TransGen (H8rot.stepIn S) w w →
        Nat.testBit (h8rotPeel8 m k) w.val = true := by
      intro k; induction k with
      | zero => intro w hw; exact (hS w).mp (by cases hw with | single h => exact h.1 | tail _ h => exact h.2.1)
      | succ k ih =>
        intro w hw
        have hex : ∃ u : Fin 8, Relation.TransGen (H8rot.stepIn S) u u ∧ H8rot.adj u w := by
          cases hw with
          | single h => exact False.elim (H8rot.loopless w h.2.2)
          | @tail u _ hwu huw => exact ⟨u, Relation.TransGen.head huw hwu, huw.2.2⟩
        rcases hex with ⟨u, hu_cyc, huw⟩
        rw [hpeel_eq]
        exact h8rotPeelStep_of_mem_pred (h8rotPeel8 m k) (hpeel_lt k) (ih u hu_cyc) (ih w hw) huw
    have h8 := hsurv 8 v hcyc; rw [hzero] at h8; simp at h8

/-- **Obstruction 1.B (`h8rot_naive_holeRotation_refutation`):**
Certifies all five properties of the 8-vertex oriented weight-3 counterexample `H₈^rot`:
1. `H₈^rot` is oriented (digon-free) with `Δ⁻(H₈^rot) ≤ 2`;
2. `H₈^rot` contains ZERO weight-3 regular 5-tournaments (`C₅^{1,2}`-free);
3. `K₁ = {0, 1, 2, 3, 4}` and `B₁ = {5, 6, 7}` form an optimal 2-color Hole-Rotation Red/Blue DAG
   partition (`α_acyc(H₈^rot) = 5`, `|K₁| = 5`, `|B₁| = 3`, `r = 0` holes!);
4. Independent hit `R_H = {0, 1}` covers `K₁` (`B₀(R_H) = K₁`) and gives Eq. (6) score **`78 < 80`** (`-2`);
5. Cover-optimal 5-DAG `K₂ = {0, 1, 3, 4, 6}` achieves Eq. (6) score **`≥ 90 > 80`** (`+10`)
   against EVERY independent hit `R ⊆ Fin 8`! -/
theorem h8rot_naive_holeRotation_refutation :
    H8rot.IsOriented ∧
    (∀ v : Fin 8, H8rot.inDeg v ≤ 2) ∧
    (∀ U : Finset (Fin 8), ¬ IsRegFiveTournamentW3 H8rot (fun _ => 3) U) ∧
    (∀ S : Finset (Fin 8), H8rot.IsAcyclic S → S.card ≤ 5) ∧
    (let K₁ : Finset (Fin 8) := {0, 1, 2, 3, 4}
     let B₁ : Finset (Fin 8) := {5, 6, 7}
     let R_H : Finset (Fin 8) := {0, 1}
     let K₂ : Finset (Fin 8) := {0, 1, 3, 4, 6}
     K₁.card = 5 ∧ B₁.card = 3 ∧ Disjoint K₁ B₁ ∧ K₁ ∪ B₁ = Finset.univ ∧
     H8rot.IsAcyclic K₁ ∧ H8rot.IsAcyclic B₁ ∧
     H8rot.IsIndep R_H ∧ h8rotEq6Score K₁ R_H = 78 ∧
     K₂.card = 5 ∧ H8rot.IsAcyclic K₂ ∧
     ∀ R : Finset (Fin 8), H8rot.IsIndep R → 90 ≤ h8rotEq6Score K₂ R) := by
  have hc := h8rotCert_ok
  unfold h8rotCert at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hori_b, hdeg_b⟩, hnoC5_b⟩, hα5_b⟩, hK1_b⟩, hB1_b⟩, hK2_b⟩, hRH_b⟩, hsc78_b⟩, hsc90_b⟩
  have hcount_card : ∀ (p : Fin 8 → Bool),
      (Finset.univ.filter (fun v : Fin 8 => p v = true)).card = (List.finRange 8).countP p := fun p => by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter p)]
    apply congrArg Finset.card; ext v; simp
  have hori : H8rot.IsOriented := fun u v huv hvu => by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hori_b u (List.mem_finRange u)) v (List.mem_finRange v)
    simp [show h8rotAdj u v = true from huv, show h8rotAdj v u = true from hvu] at h
  have hdeg : ∀ v : Fin 8, H8rot.inDeg v ≤ 2 := fun v => by
    have h := List.all_eq_true.mp hdeg_b v (List.mem_finRange v)
    simp only [decide_eq_true_eq] at h
    have heq : H8rot.inDeg v = (Finset.univ.filter (fun u : Fin 8 => h8rotAdj u v = true)).card := by
      unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn HoleRotation.Digraph.inNbrsOn
      apply congrArg Finset.card; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [heq, hcount_card]; exact h
  have hnoC5 : ∀ U : Finset (Fin 8), ¬ IsRegFiveTournamentW3 H8rot (fun _ => 3) U := by
    intro U ⟨hU5, hUdeg, _⟩
    obtain ⟨m, hm, hUm⟩ := exists_mask8 U
    have h1 := List.all_eq_true.mp hnoC5_b m (List.mem_range.mpr hm)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_false] at h1
    have hcnt5 : (List.finRange 8).countP (fun v => Nat.testBit m v.val) = 5 := by
      rw [← hcount_card]; rw [← hU5]; apply congrArg Finset.card; ext v; simp [hUm]
    rcases h1 with hne5 | ⟨v, _, hvbad⟩
    · exact hne5 hcnt5
    · have hvb : Nat.testBit m v.val = true ∧
          ((List.finRange 8).countP (fun u => Nat.testBit m u.val && h8rotAdj u v) ≠ 2 ∨
           (List.finRange 8).countP (fun u => Nat.testBit m u.val && h8rotAdj v u) ≠ 2) := by
        cases hmv : Nat.testBit m v.val
        · simp [hmv] at hvbad
        · refine ⟨rfl, ?_⟩
          simp only [hmv, reduceCtorEq, false_or, Bool.and_eq_true, beq_iff_eq, not_and_or] at hvbad
          exact hvbad
      have hvU : v ∈ U := (hUm v).mpr hvb.1
      have hin2 : (List.finRange 8).countP (fun u => Nat.testBit m u.val && h8rotAdj u v) = 2 := by
        rw [← hcount_card, ← (hUdeg v hvU).2.1]
        unfold HoleRotation.Digraph.inDegOn HoleRotation.Digraph.inNbrsOn
        apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hUm]; rfl
      have hout2 : (List.finRange 8).countP (fun u => Nat.testBit m u.val && h8rotAdj v u) = 2 := by
        rw [← hcount_card, ← (hUdeg v hvU).2.2]
        unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.outNbrsOn
        apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hUm]; rfl
      rcases hvb.2 with h | h; exact h hin2; exact h hout2
  have hα5 : ∀ S : Finset (Fin 8), H8rot.IsAcyclic S → S.card ≤ 5 := fun S hS => by
    obtain ⟨m, hm, hSm⟩ := exists_mask8 S
    have hac : h8rotIsAcycMask m = true := (h8rot_isAcyclic_iff_mask S hm hSm).mp hS
    have h1 := List.all_eq_true.mp hα5_b m (List.mem_range.mpr hm)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hac, reduceCtorEq, false_or] at h1
    have hcard : S.card = (List.finRange 8).countP (fun v => Nat.testBit m v.val) := by
      rw [← hcount_card]; apply congrArg Finset.card; ext v; simp [hSm]
    omega
  have hind_iff : ∀ (R : Finset (Fin 8)) {m : ℕ}, (∀ v : Fin 8, v ∈ R ↔ Nat.testBit m v.val = true) →
      (H8rot.IsIndep R ↔ h8rotIsIndepMask m = true) := fun R m hRm => by
    unfold HoleRotation.Digraph.IsIndep h8rotIsIndepMask
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro hind u; by_cases hu : Nat.testBit m u.val = true
      · right; intro v; by_cases hv : Nat.testBit m v.val = true
        · right; cases hb : h8rotAdj u v; · rfl
          · exact False.elim (hind u ((hRm u).mpr hu) v ((hRm v).mpr hv) hb)
        · left; simpa using hv
      · left; simpa using hu
    · intro hall u hu v hv huv
      rcases hall u with hnu | hallv
      · rw [(hRm u).mp hu] at hnu; simp at hnu
      · rcases hallv v with hnv | hna
        · rw [(hRm v).mp hv] at hnv; simp at hnv
        · rw [show h8rotAdj u v = true from huv] at hna; simp at hna
  have hscore_eq : ∀ (K R : Finset (Fin 8)) {kM rM : ℕ},
      (∀ v : Fin 8, v ∈ K ↔ Nat.testBit kM v.val = true) →
      (∀ v : Fin 8, v ∈ R ↔ Nat.testBit rM v.val = true) →
      h8rotEq6Score K R = h8rotEq6ScoreMask kM rM := fun K R kM rM hKm hRm => by
    unfold h8rotEq6Score h8rotEq6ScoreMask
    dsimp only
    let isIint (u : Fin 8) : Bool :=
      !(Nat.testBit rM u.val) && (List.finRange 8).any (fun r => Nat.testBit rM r.val && h8rotAdj u r)
    let isB0 (u : Fin 8) : Bool := Nat.testBit rM u.val || isIint u
    let isOut (v : Fin 8) : Bool := (List.finRange 8).any (fun r => Nat.testBit rM r.val && h8rotAdj r v)
    let inDeg2 (v : Fin 8) : Bool := ((List.finRange 8).countP (fun u => h8rotAdj u v)) == 2
    let isIext (v : Fin 8) : Bool := (Nat.testBit kM v.val && !(isB0 v)) || (!(isB0 v) && !(isOut v) && inDeg2 v)
    let isB (v : Fin 8) : Bool := isB0 v || isIext v
    have hIint_iff : ∀ u : Fin 8, (u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r) ↔ isIint u = true := fun u => by
      simp only [isIint, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_finRange, true_and, hRm]
      constructor
      · rintro ⟨hn, r, hr, hur⟩; exact ⟨Bool.eq_false_iff.mpr hn, r, hr, hur⟩
      · rintro ⟨hf, r, hr, hur⟩; exact ⟨by simp [hf], r, hr, hur⟩
    have hB0_iff : ∀ u : Fin 8, (u ∈ R ∨ (u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r)) ↔ isB0 u = true := fun u => by
      rw [hIint_iff u, hRm u]; simp only [isB0, Bool.or_eq_true]
    have hOut_iff : ∀ v : Fin 8, (∃ r ∈ R, H8rot.adj r v) ↔ isOut v = true := fun v => by
      simp only [isOut, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, hRm]; rfl
    have hDeg2_iff : ∀ v : Fin 8, H8rot.inDeg v = 2 ↔ inDeg2 v = true := fun v => by
      have heq : H8rot.inDeg v = (Finset.univ.filter (fun u : Fin 8 => h8rotAdj u v = true)).card := by
        unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn HoleRotation.Digraph.inNbrsOn
        apply congrArg Finset.card; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [heq, hcount_card]; simp [inDeg2]
    have hIext_iff : ∀ v : Fin 8,
        ((v ∈ K ∧ ¬ (v ∈ R ∨ (v ∉ R ∧ ∃ r ∈ R, H8rot.adj v r))) ∨
         (¬ (v ∈ R ∨ (v ∉ R ∧ ∃ r ∈ R, H8rot.adj v r)) ∧ ¬ (∃ r ∈ R, H8rot.adj r v) ∧ H8rot.inDeg v = 2)) ↔
        isIext v = true := fun v => by
      rw [hB0_iff v, hOut_iff v, hDeg2_iff v, hKm v]
      dsimp only [isIext]
      cases isB0 v <;> cases isOut v <;> cases inDeg2 v <;> cases Nat.testBit kM v.val <;> decide
    have h1 : (Finset.univ.filter (fun u : Fin 8 => u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r)).card =
        (List.finRange 8).countP isIint := by
      rw [← hcount_card]; apply congrArg Finset.card; ext u; simp [hIint_iff]
    have h2 : ((K \ (R ∪ Finset.univ.filter (fun u : Fin 8 => u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r))) ∪
        Finset.univ.filter (fun v : Fin 8 => v ∉ R ∪ Finset.univ.filter (fun u : Fin 8 => u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r) ∧
          v ∉ Finset.univ.filter (fun w : Fin 8 => ∃ r ∈ R, H8rot.adj r w) ∧ H8rot.inDeg v = 2)).card =
        (List.finRange 8).countP isIext := by
      rw [← hcount_card]; apply congrArg Finset.card; ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hIext_iff v
    have h3 : ((R ∪ Finset.univ.filter (fun u : Fin 8 => u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r)) ∪
        ((K \ (R ∪ Finset.univ.filter (fun u : Fin 8 => u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r))) ∪
        Finset.univ.filter (fun v : Fin 8 => v ∉ R ∪ Finset.univ.filter (fun u : Fin 8 => u ∉ R ∧ ∃ r ∈ R, H8rot.adj u r) ∧
          v ∉ Finset.univ.filter (fun w : Fin 8 => ∃ r ∈ R, H8rot.adj r w) ∧ H8rot.inDeg v = 2))).card =
        (List.finRange 8).countP isB := by
      rw [← hcount_card]; apply congrArg Finset.card; ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, isB, Bool.or_eq_true]
      rw [hIext_iff v, hB0_iff v]
    rw [h1, h2, h3]
  refine ⟨hori, hdeg, hnoC5, hα5, ?_⟩
  let K₁ : Finset (Fin 8) := {0, 1, 2, 3, 4}
  let B₁ : Finset (Fin 8) := {5, 6, 7}
  let R_H : Finset (Fin 8) := {0, 1}
  let K₂ : Finset (Fin 8) := {0, 1, 3, 4, 6}
  have hK1_m : ∀ v : Fin 8, v ∈ K₁ ↔ Nat.testBit 31 v.val = true := fun v => by fin_cases v <;> decide
  have hB1_m : ∀ v : Fin 8, v ∈ B₁ ↔ Nat.testBit 224 v.val = true := fun v => by fin_cases v <;> decide
  have hRH_m : ∀ v : Fin 8, v ∈ R_H ↔ Nat.testBit 3 v.val = true := fun v => by fin_cases v <;> decide
  have hK2_m : ∀ v : Fin 8, v ∈ K₂ ↔ Nat.testBit 91 v.val = true := fun v => by fin_cases v <;> decide
  refine ⟨by decide, by decide, by decide, by decide,
    (h8rot_isAcyclic_iff_mask K₁ (by omega) hK1_m).mpr hK1_b,
    (h8rot_isAcyclic_iff_mask B₁ (by omega) hB1_m).mpr hB1_b,
    (hind_iff R_H hRH_m).mpr hRH_b,
    (hscore_eq K₁ R_H hK1_m hRH_m).trans (by simpa using hsc78_b),
    by decide,
    (h8rot_isAcyclic_iff_mask K₂ (by omega) hK2_m).mpr hK2_b, ?_⟩
  intro R hR
  obtain ⟨rM, hrM, hRm⟩ := exists_mask8 R
  have hindM := (hind_iff R hRm).mp hR
  have h90 := List.all_eq_true.mp hsc90_b rM (List.mem_range.mpr hrM)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hindM, reduceCtorEq, false_or] at h90
  rw [hscore_eq K₂ R hK2_m hRm]; exact h90

end Obstructions1AB

end DATG.Targets.ES.RescuedSixColorAndGlobalSix
