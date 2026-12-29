/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.IndependentSets
import DATG.Core.BlossomMatching
import Mathlib.Tactic

/-!
# DATG.Core.HypergraphNeighborhoodPacking — Neighborhood-Deletion Packing & Triangle-Free Degree-Two Bounds

Maximum-generality sovereign combinatorial engine for Directed Arithmetic Tensor Geometry (DATG):

1. **Abstract Neighborhood-Deletion Packing Lower Bound (`Section 1`):**
   - For any finite linear 3-uniform set system (arbitrary row and column types, 3 distinct columns
     per row, pairwise intersection `≤ 1`, column multiplicity `≤ 3`, no three rows meeting
     pairwise on three distinct columns) and any symmetric profile weight function `w : ℕ → ℕ → ℕ → ℚ`
     satisfying degree-ordered gain monotonicity, simultaneous-decrease superadditivity, and
     net loss `L(a, b, c) ≤ 1`, proves by cardinality induction via root-summed neighborhood
     deletion (`linearTriple_neighborhood_weight_bound`) that there exists a disjoint packing `P`
     with `∑ T ∈ F, tripleWeight w (colMult cols F) (cols T) ≤ (P.card : ℚ)`.
2. **Triangle-Free Independent Set Bound (`Section 2`):**
   - For every finite triangle-free simple graph `G` on `V`, proves
     `3 * Fintype.card V ≤ 5 * IndependentSets.indepNum G + G.edgeFinset.card`
     (`triangleFree_indepNum_ge_threeV_sub_E_div_five`) via degree-`≥ 3` deletion onto `Δ ≤ 2`
     components and cycle extraction.
3. **Triangle-Free Degree-`≤ 2` Matching Bound (`Section 3`):**
   - For every finite triangle-free simple graph `G` with `Δ(G) ≤ 2`, constructs a matching `M`
     satisfying `2 * G.edgeFinset.card ≤ 5 * M.card`
     (`degTwo_triangleFree_matching_ge_two_fifths`).
-/

namespace DATG.Core.HypergraphNeighborhoodPacking

open DATG.Core.IndependentSets
open DATG.Core.BlossomMatching
open scoped BigOperators Classical

/-! ## Section 1: Abstract Neighborhood-Deletion Packing Lower Bound -/

section NeighborhoodDeletionPacking

variable {Row Col : Type*} [DecidableEq Row] [DecidableEq Col]

/-- A finset `P ⊆ F` of rows is a disjoint packing if distinct rows have disjoint column sets. -/
def IsDisjointPacking (cols : Row → Finset Col) (F P : Finset Row) : Prop :=
  P ⊆ F ∧ ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (cols T₁) (cols T₂)

/-- Multiplicity of column `e` among rows in `F`. -/
noncomputable def colMult (cols : Row → Finset Col) (F : Finset Row) (e : Col) : ℕ :=
  (F.filter fun T => e ∈ cols T).card

/-- Conflict degree of row `T` in `F`: `∑ e ∈ cols T, (colMult cols F e - 1)`. -/
noncomputable def conflictDeg (cols : Row → Finset Col) (F : Finset Row) (T : Row) : ℕ :=
  ∑ e ∈ cols T, (colMult cols F e - 1)

/-- Single-coordinate gain `w(a - 1, b, c) - w(a, b, c)` from decrementing the first coordinate. -/
def coordGain (w : ℕ → ℕ → ℕ → ℚ) (a b c : ℕ) : ℚ :=
  w (a - 1) b c - w a b c

/-- Symmetric triple profile weight evaluated on a 3-element column finset `S`. -/
noncomputable def tripleWeight (w : ℕ → ℕ → ℕ → ℚ) (m : Col → ℕ) (S : Finset Col) : ℚ :=
  if h : S.card = 3 then
    let h3 := Finset.card_eq_three.mp h
    let e₁ := h3.choose
    let e₂ := h3.choose_spec.choose
    let e₃ := h3.choose_spec.choose_spec.choose
    w (m e₁) (m e₂) (m e₃)
  else 0

/-- Single-coordinate gain of lowering column `e` in a 3-element column finset `S`. -/
noncomputable def colGainAt (w : ℕ → ℕ → ℕ → ℚ) (m : Col → ℕ) (S : Finset Col) (e : Col) : ℚ :=
  if h : (S.erase e).card = 2 then
    let h2 := Finset.card_eq_two.mp h
    let e₂ := h2.choose
    let e₃ := h2.choose_spec.choose
    coordGain w (m e) (m e₂) (m e₃)
  else 0

/-- Net root-summed deletion loss `L(a, b, c)` at profile `(a, b, c)`. -/
def netLoss (w : ℕ → ℕ → ℕ → ℚ) (a b c : ℕ) : ℚ :=
  ((1 + (a - 1) + (b - 1) + (c - 1) : ℕ) : ℚ) * w a b c
    - (((a - 1) * ((b - 1) + (c - 1)) : ℕ) : ℚ) * coordGain w a b c
    - (((b - 1) * ((a - 1) + (c - 1)) : ℕ) : ℚ) * coordGain w b a c
    - (((c - 1) * ((a - 1) + (b - 1)) : ℕ) : ℚ) * coordGain w c a b

private lemma sym3_all {w : ℕ → ℕ → ℕ → ℚ}
    (h12 : ∀ a b c, w a b c = w b a c) (h23 : ∀ a b c, w a b c = w a c b) (a b c : ℕ) :
    w a b c = w a c b ∧ w a b c = w b a c ∧ w a b c = w b c a ∧
    w a b c = w c a b ∧ w a b c = w c b a := by
  refine ⟨h23 a b c, h12 a b c, ?_, ?_, ?_⟩
  · rw [h12 a b c, h23 b a c]
  · rw [h23 a b c, h12 a c b]
  · rw [h12 a b c, h23 b a c, h12 b c a]

/-- Evaluation of `tripleWeight` on an explicit 3-element set `{e₁, e₂, e₃}`. -/
lemma tripleWeight_eq {w : ℕ → ℕ → ℕ → ℚ}
    (h12 : ∀ a b c, w a b c = w b a c) (h23 : ∀ a b c, w a b c = w a c b)
    (m : Col → ℕ) {S : Finset Col} {e₁ e₂ e₃ : Col}
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (hS : S = {e₁, e₂, e₃}) :
    tripleWeight w m S = w (m e₁) (m e₂) (m e₃) := by
  have hcard : S.card = 3 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  simp only [tripleWeight, hcard, ↓reduceDIte]
  set h3 := Finset.card_eq_three.mp hcard
  set x := h3.choose
  set y := h3.choose_spec.choose
  set z := h3.choose_spec.choose_spec.choose
  obtain ⟨hxy, hxz, hyz, hxyz⟩ := h3.choose_spec.choose_spec.choose_spec
  have heq : ({x, y, z} : Finset Col) = {e₁, e₂, e₃} := hxyz.symm.trans hS
  have hx : x = e₁ ∨ x = e₂ ∨ x = e₃ := by
    have : x ∈ ({e₁, e₂, e₃} : Finset Col) := heq ▸ by simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hy : y = e₁ ∨ y = e₂ ∨ y = e₃ := by
    have : y ∈ ({e₁, e₂, e₃} : Finset Col) := heq ▸ by simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hz : z = e₁ ∨ z = e₂ ∨ z = e₃ := by
    have : z ∈ ({e₁, e₂, e₃} : Finset Col) := heq ▸ by simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hall := sym3_all h12 h23 (m e₁) (m e₂) (m e₃)
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz
  all_goals first
    | exact (hxy (hx.trans hy.symm)).elim
    | exact (hxz (hx.trans hz.symm)).elim
    | exact (hyz (hy.trans hz.symm)).elim
    | (change w (m x) (m y) (m z) = _; rw [hx, hy, hz];
       try (first | exact hall.1.symm | exact hall.2.1.symm | exact hall.2.2.1.symm
                  | exact hall.2.2.2.1.symm | exact hall.2.2.2.2.symm))

/-- Evaluation of `colGainAt` on an explicit 3-element set `{e₁, e₂, e₃}`. -/
lemma colGainAt_eq {w : ℕ → ℕ → ℕ → ℚ} (h23 : ∀ a b c, w a b c = w a c b)
    (m : Col → ℕ) {S : Finset Col} {e₁ e₂ e₃ : Col}
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (hS : S = {e₁, e₂, e₃}) :
    colGainAt w m S e₁ = coordGain w (m e₁) (m e₂) (m e₃) := by
  have her : S.erase e₁ = {e₂, e₃} := by
    rw [hS]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxne, rfl | rfl | rfl⟩
      · exact (hxne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hne12.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hne13.symm, Or.inr (Or.inr rfl)⟩
  have hcard : (S.erase e₁).card = 2 := by rw [her, Finset.card_pair hne23]
  simp only [colGainAt, hcard, ↓reduceDIte]
  set h2 := Finset.card_eq_two.mp hcard
  set y := h2.choose
  set z := h2.choose_spec.choose
  obtain ⟨hyz, hyzeq⟩ := h2.choose_spec.choose_spec
  have heq : ({y, z} : Finset Col) = {e₂, e₃} := hyzeq.symm.trans her
  have hy : y = e₂ ∨ y = e₃ := by
    have : y ∈ ({e₂, e₃} : Finset Col) := heq ▸ by simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hz : z = e₂ ∨ z = e₃ := by
    have : z ∈ ({e₂, e₃} : Finset Col) := heq ▸ by simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact (hyz (hy.trans hz.symm)).elim
  · change coordGain w (m e₁) (m y) (m z) = _; rw [hy, hz]
  · change coordGain w (m e₁) (m y) (m z) = _; rw [hy, hz]
    dsimp only [coordGain]; rw [h23 (m e₁ - 1) (m e₃) (m e₂), h23 (m e₁) (m e₃) (m e₂)]
  · exact (hyz (hy.trans hz.symm)).elim

omit [DecidableEq Row] in
private lemma colMult_mono {cols : Row → Finset Col} {F₁ F₂ : Finset Row} (hsub : F₁ ⊆ F₂) (e : Col) :
    colMult cols F₁ e ≤ colMult cols F₂ e :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

omit [DecidableEq Row] in
private lemma colMult_pos_of_mem {cols : Row → Finset Col} {F : Finset Row} {T : Row} {e : Col}
    (hTF : T ∈ F) (he : e ∈ cols T) : 1 ≤ colMult cols F e :=
  Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTF, he⟩⟩

private lemma card_closed_nbr_eq {cols : Row → Finset Col} {F : Finset Row}
    (h3 : ∀ T ∈ F, (cols T).card = 3)
    (hlin : ∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ → (cols T₁ ∩ cols T₂).card ≤ 1)
    {T : Row} (hTF : T ∈ F) :
    (F.filter fun R => ¬ Disjoint (cols R) (cols T)).card = 1 + conflictDeg cols F T := by
  have hT_nonempty : (cols T).Nonempty := Finset.card_pos.mp (by rw [h3 T hTF]; omega)
  have hT_mem : T ∈ F.filter fun R => ¬ Disjoint (cols R) (cols T) :=
    Finset.mem_filter.mpr ⟨hTF, fun hd => by
      obtain ⟨e, he⟩ := hT_nonempty; exact Finset.disjoint_left.mp hd he he⟩
  have hbi : (F.filter fun R => ¬ Disjoint (cols R) (cols T)).erase T =
      (cols T).biUnion fun e => (F.filter fun R => e ∈ cols R).erase T := by
    ext R
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_biUnion, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨hRT, hRF, e, heR, heT⟩
      exact ⟨e, heT, hRT, hRF, heR⟩
    · rintro ⟨e, heT, hRT, hRF, heR⟩
      exact ⟨hRT, hRF, e, heR, heT⟩
  have hdisj : Set.PairwiseDisjoint (cols T : Set Col)
      (fun e => (F.filter fun R => e ∈ cols R).erase T) := by
    intro e₁ h1 e₂ h2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro R hR1 hR2
    obtain ⟨hRT, hRF, he1R⟩ := Finset.mem_erase.mp hR1 |>.imp id Finset.mem_filter.mp
    have he2R : e₂ ∈ cols R := (Finset.mem_filter.mp (Finset.mem_erase.mp hR2).2).2
    have hsub : ({e₁, e₂} : Finset Col) ⊆ cols R ∩ cols T := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨he1R, h1⟩
      · exact Finset.mem_inter.mpr ⟨he2R, h2⟩
    have hle := (Finset.card_le_card hsub).trans (hlin R hRF T hTF hRT)
    rw [Finset.card_pair hne] at hle
    omega
  have her_card := Finset.card_erase_of_mem hT_mem
  rw [hbi, Finset.card_biUnion hdisj] at her_card
  have hsum : ∑ e ∈ cols T, ((F.filter fun R => e ∈ cols R).erase T).card = conflictDeg cols F T := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTF, he⟩)]
    rfl
  have hpos : 1 ≤ (F.filter fun R => ¬ Disjoint (cols R) (cols T)).card :=
    Finset.card_pos.mpr ⟨T, hT_mem⟩
  omega

/-- **Abstract Neighborhood-Deletion Packing Lower Bound (`linearTriple_neighborhood_weight_bound`):**
For any finite linear 3-uniform set system with column cap `≤ 3` and no three rows intersecting
pairwise on three distinct columns, and any symmetric profile weight `w : ℕ → ℕ → ℕ → ℚ`
satisfying degree-ordered gain monotonicity, simultaneous-decrease superadditivity, and
net loss `L(a, b, c) ≤ 1`, there exists a disjoint packing `P ⊆ F` with
`∑ T ∈ F, tripleWeight w (colMult cols F) (cols T) ≤ (P.card : ℚ)`. -/
theorem linearTriple_neighborhood_weight_bound
    (cols : Row → Finset Col) (F : Finset Row)
    (h3 : ∀ T ∈ F, (cols T).card = 3)
    (hlin : ∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ → (cols T₁ ∩ cols T₂).card ≤ 1)
    (hcap : ∀ e : Col, colMult cols F e ≤ 3)
    (hno6 : ∀ T₁ ∈ F, ∀ T₂ ∈ F, ∀ T₃ ∈ F,
      T₁ ≠ T₂ → T₁ ≠ T₃ → T₂ ≠ T₃ →
      ∀ e₁₂ e₁₃ e₂₃ : Col, e₁₂ ≠ e₁₃ → e₁₂ ≠ e₂₃ → e₁₃ ≠ e₂₃ →
      e₁₂ ∈ cols T₁ → e₁₂ ∈ cols T₂ →
      e₁₃ ∈ cols T₁ → e₁₃ ∈ cols T₃ →
      e₂₃ ∈ cols T₂ → e₂₃ ∈ cols T₃ → False)
    (w : ℕ → ℕ → ℕ → ℚ)
    (hsym12 : ∀ a b c, w a b c = w b a c)
    (hsym23 : ∀ a b c, w a b c = w a c b)
    (hmono : ∀ k b₁ c₁ b₂ c₂,
      2 ≤ k → k ≤ 3 → 1 ≤ b₁ → b₁ ≤ 3 → 1 ≤ c₁ → c₁ ≤ 3 →
      1 ≤ b₂ → b₂ ≤ 3 → 1 ≤ c₂ → c₂ ≤ 3 →
      (coordGain w k b₁ c₁ - coordGain w k b₂ c₂) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) ≥ 0)
    (hsuper : ∀ a b c a' b' c',
      1 ≤ a' → a' ≤ a → a ≤ 3 → a - a' ≤ 1 →
      1 ≤ b' → b' ≤ b → b ≤ 3 → b - b' ≤ 1 →
      1 ≤ c' → c' ≤ c → c ≤ 3 → c - c' ≤ 1 →
      w a b c +
        (if a' < a then coordGain w a b c else 0) +
        (if b' < b then coordGain w b a c else 0) +
        (if c' < c then coordGain w c a b else 0) ≤ w a' b' c')
    (hloss : ∀ a b c, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ c → c ≤ 3 →
      netLoss w a b c ≤ 1) :
    ∃ P : Finset Row, IsDisjointPacking cols F P ∧
      ∑ T ∈ F, tripleWeight w (colMult cols F) (cols T) ≤ (P.card : ℚ) := by
  have hmain : ∀ (n : ℕ) (F : Finset Row), F.card = n →
      (∀ T ∈ F, (cols T).card = 3) →
      (∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ → (cols T₁ ∩ cols T₂).card ≤ 1) →
      (∀ e : Col, colMult cols F e ≤ 3) →
      (∀ T₁ ∈ F, ∀ T₂ ∈ F, ∀ T₃ ∈ F,
        T₁ ≠ T₂ → T₁ ≠ T₃ → T₂ ≠ T₃ →
        ∀ e₁₂ e₁₃ e₂₃ : Col, e₁₂ ≠ e₁₃ → e₁₂ ≠ e₂₃ → e₁₃ ≠ e₂₃ →
        e₁₂ ∈ cols T₁ → e₁₂ ∈ cols T₂ →
        e₁₃ ∈ cols T₁ → e₁₃ ∈ cols T₃ →
        e₂₃ ∈ cols T₂ → e₂₃ ∈ cols T₃ → False) →
      ∃ P : Finset Row, IsDisjointPacking cols F P ∧
        ∑ T ∈ F, tripleWeight w (colMult cols F) (cols T) ≤ (P.card : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hFcard h3F hlinF hcapF hno6F
      by_cases hemp : F = ∅
      · subst hemp
        exact ⟨∅, ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩, by simp⟩
      have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let W (S : Finset Row) (T : Row) : ℚ := tripleWeight w (colMult cols S) (cols T)
      let surv (R : Row) : Finset Row := F.filter fun T => Disjoint (cols T) (cols R)
      let dead (R : Row) : Finset Row := F.filter fun T => ¬ Disjoint (cols T) (cols R)
      -- Claim A: For any root `R ∈ F`, survivor `T ∈ surv R`, and `e ∈ cols T`, at most one row
      -- `U ∈ F` containing `e` meets `R`, so `colMult cols F e - colMult cols (surv R) e ≤ 1`.
      have hdrop_le1 : ∀ R ∈ F, ∀ T ∈ surv R, ∀ e ∈ cols T,
          (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)).card ≤ 1 ∧
          colMult cols F e = colMult cols (surv R) e +
            (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)).card := by
        intro R hRF T hTs e heT
        obtain ⟨hTF, hdisjTR⟩ := Finset.mem_filter.mp hTs
        have he_notR : e ∉ cols R := Finset.disjoint_left.mp hdisjTR heT
        have hle1 : (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun U₁ h1 U₂ h2 => ?_
          by_contra hU12
          obtain ⟨hU1F, _, heU1, hnd1⟩ := Finset.mem_filter.mp h1
          obtain ⟨hU2F, _, heU2, hnd2⟩ := Finset.mem_filter.mp h2
          obtain ⟨f₁, hf1U, hf1R⟩ := Finset.not_disjoint_iff.mp hnd1
          obtain ⟨f₂, hf2U, hf2R⟩ := Finset.not_disjoint_iff.mp hnd2
          have hU1R : U₁ ≠ R := fun h => he_notR (h ▸ heU1)
          have hU2R : U₂ ≠ R := fun h => he_notR (h ▸ heU2)
          have hf1_ne : e ≠ f₁ := fun h => he_notR (h ▸ hf1R)
          have hf2_ne : e ≠ f₂ := fun h => he_notR (h ▸ hf2R)
          have hf12_ne : f₁ ≠ f₂ := fun h => by
            have hsub : ({e, f₁} : Finset Col) ⊆ cols U₁ ∩ cols U₂ := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨heU1, heU2⟩
              · exact Finset.mem_inter.mpr ⟨hf1U, h ▸ hf2U⟩
            have hle := (Finset.card_le_card hsub).trans (hlinF U₁ hU1F U₂ hU2F hU12)
            rw [Finset.card_pair hf1_ne] at hle
            omega
          exact hno6F U₁ hU1F U₂ hU2F R hRF hU12 hU1R hU2R e f₁ f₂
            hf1_ne hf2_ne hf12_ne heU1 heU2 hf1U hf1R hf2U hf2R
        have hpart : (F.filter fun U => e ∈ cols U) =
            ((surv R).filter fun U => e ∈ cols U) ∪
            (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)) := by
          ext U
          simp only [surv, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hUF, heU⟩
            by_cases hd : Disjoint (cols U) (cols R)
            · exact Or.inl ⟨⟨hUF, hd⟩, heU⟩
            · exact Or.inr ⟨hUF, fun h => hd (h ▸ hdisjTR), heU, hd⟩
          · rintro (⟨⟨hUF, _⟩, heU⟩ | ⟨hUF, _, heU, _⟩) <;> exact ⟨hUF, heU⟩
        have hdisj_p : Disjoint ((surv R).filter fun U => e ∈ cols U)
            (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)) := by
          rw [Finset.disjoint_left]
          intro U h1 h2
          exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        refine ⟨hle1, ?_⟩
        dsimp only [colMult]
        rw [hpart, Finset.card_union_of_disjoint hdisj_p]
      -- Per-root gain lower bound on each survivor `T ∈ surv R`.
      have hsurv_gain : ∀ R ∈ F, ∀ T ∈ surv R,
          ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)),
            colGainAt w (colMult cols F) (cols T) e ≤ W (surv R) T - W F T := by
        intro R hRF T hTs
        have hTF : T ∈ F := (Finset.mem_filter.mp hTs).1
        obtain ⟨e₁, e₂, e₃, hne12, hne13, hne23, hTcols⟩ := Finset.card_eq_three.mp (h3F T hTF)
        have he1T : e₁ ∈ cols T := hTcols ▸ by simp
        have he2T : e₂ ∈ cols T := hTcols ▸ by simp
        have he3T : e₃ ∈ cols T := hTcols ▸ by simp
        have h1 := hdrop_le1 R hRF T hTs e₁ he1T
        have h2 := hdrop_le1 R hRF T hTs e₂ he2T
        have h3' := hdrop_le1 R hRF T hTs e₃ he3T
        have hW_F : W F T = w (colMult cols F e₁) (colMult cols F e₂) (colMult cols F e₃) :=
          tripleWeight_eq hsym12 hsym23 _ hne12 hne13 hne23 hTcols
        have hW_S : W (surv R) T =
            w (colMult cols (surv R) e₁) (colMult cols (surv R) e₂) (colMult cols (surv R) e₃) :=
          tripleWeight_eq hsym12 hsym23 _ hne12 hne13 hne23 hTcols
        have hg1 : colGainAt w (colMult cols F) (cols T) e₁ =
            coordGain w (colMult cols F e₁) (colMult cols F e₂) (colMult cols F e₃) :=
          colGainAt_eq hsym23 _ hne12 hne13 hne23 hTcols
        have hg2 : colGainAt w (colMult cols F) (cols T) e₂ =
            coordGain w (colMult cols F e₂) (colMult cols F e₁) (colMult cols F e₃) :=
          colGainAt_eq hsym23 _ hne12.symm hne23 hne13 (by rw [hTcols]; ext; simp; tauto)
        have hg3 : colGainAt w (colMult cols F) (cols T) e₃ =
            coordGain w (colMult cols F e₃) (colMult cols F e₁) (colMult cols F e₂) :=
          colGainAt_eq hsym23 _ hne13.symm hne23.symm hne12 (by rw [hTcols]; ext; simp; tauto)
        have hsup := hsuper
          (colMult cols F e₁) (colMult cols F e₂) (colMult cols F e₃)
          (colMult cols (surv R) e₁) (colMult cols (surv R) e₂) (colMult cols (surv R) e₃)
          (colMult_pos_of_mem hTs he1T) (by omega) (hcapF e₁) (by omega)
          (colMult_pos_of_mem hTs he2T) (by omega) (hcapF e₂) (by omega)
          (colMult_pos_of_mem hTs he3T) (by omega) (hcapF e₃) (by omega)
        have hsum_e : ∀ (e : Col) (he : e ∈ cols T),
            (∑ _U ∈ (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)),
              colGainAt w (colMult cols F) (cols T) e) =
            if colMult cols (surv R) e < colMult cols F e
            then colGainAt w (colMult cols F) (cols T) e else 0 := by
          intro e he
          have hd := hdrop_le1 R hRF T hTs e he
          rw [Finset.sum_const, nsmul_eq_mul]
          by_cases hlt : colMult cols (surv R) e < colMult cols F e
          · have hc1 : (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)).card = 1 := by
              omega
            rw [hc1, ite_eq_left hlt]; norm_num
          · have hc0 : (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)).card = 0 := by
              omega
            rw [hc0, ite_eq_right hlt]; norm_num
        rw [Finset.sum_congr rfl hsum_e, hTcols,
          Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23, ← hTcols,
          hg1, hg2, hg3, hW_F, hW_S]
        linarith
      -- Claim B: For distinct `T, U ∈ F` sharing `e ∈ cols T ∩ cols U`, the roots `R ∈ F`
      -- preserving `T` while killing `U` are precisely those meeting `(cols U).erase e`,
      -- numbering `conflictDeg cols F U - (colMult cols F e - 1)`.
      have hroot_count : ∀ T ∈ F, ∀ e ∈ cols T, ∀ U ∈ (F.filter fun U => e ∈ cols U).erase T,
          (F.filter fun R => T ∈ surv R ∧ ¬ Disjoint (cols U) (cols R)).card =
            conflictDeg cols F U - (colMult cols F e - 1) := by
        intro T hTF e heT U hU
        obtain ⟨hUT, hUF_filt⟩ := Finset.mem_erase.mp hU
        obtain ⟨hUF, heU⟩ := Finset.mem_filter.mp hUF_filt
        have hbi : (F.filter fun R => T ∈ surv R ∧ ¬ Disjoint (cols U) (cols R)) =
            ((cols U).erase e).biUnion fun f => (F.filter fun R => f ∈ cols R).erase U := by
          ext R
          simp only [surv, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase,
            Finset.not_disjoint_iff]
          constructor
          · rintro ⟨hRF, ⟨_, hdisjTR⟩, f, hfU, hfR⟩
            have hfe : f ≠ e := fun h => Finset.disjoint_left.mp hdisjTR heT (h ▸ hfR)
            have hRU : R ≠ U := fun h => Finset.disjoint_left.mp hdisjTR heT (h ▸ heU)
            exact ⟨f, ⟨hfe, hfU⟩, hRU, hRF, hfR⟩
          · rintro ⟨f, ⟨hfe, hfU⟩, hRU, hRF, hfR⟩
            refine ⟨hRF, ⟨hTF, ?_⟩, f, hfU, hfR⟩
            rw [Finset.disjoint_left]
            intro g hgT hgR
            have hRT : R ≠ T := fun h => by
              have hsub : ({e, f} : Finset Col) ⊆ cols T ∩ cols U := fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨heT, heU⟩
                · exact Finset.mem_inter.mpr ⟨h ▸ hfR, hfU⟩
              have hle := (Finset.card_le_card hsub).trans (hlinF T hTF U hUF hUT.symm)
              rw [Finset.card_pair hfe.symm] at hle
              omega
            have hge : g ≠ e := fun h => by
              have hsub : ({e, f} : Finset Col) ⊆ cols U ∩ cols R := fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨heU, h ▸ hgR⟩
                · exact Finset.mem_inter.mpr ⟨hfU, hfR⟩
              have hle := (Finset.card_le_card hsub).trans (hlinF U hUF R hRF hRU.symm)
              rw [Finset.card_pair hfe.symm] at hle
              omega
            have hgf : g ≠ f := fun h => by
              have hsub : ({e, f} : Finset Col) ⊆ cols T ∩ cols U := fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨heT, heU⟩
                · exact Finset.mem_inter.mpr ⟨h ▸ hgT, hfU⟩
              have hle := (Finset.card_le_card hsub).trans (hlinF T hTF U hUF hUT.symm)
              rw [Finset.card_pair hfe.symm] at hle
              omega
            exact hno6F T hTF U hUF R hRF hUT.symm hRT.symm hRU.symm e g f
              hge.symm hfe.symm hgf heT heU hgT hgR hfU hfR
        have hdisj_bi : Set.PairwiseDisjoint (((cols U).erase e) : Set Col)
            (fun f => (F.filter fun R => f ∈ cols R).erase U) := by
          intro f₁ h1 f₂ h2 hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro R hR1 hR2
          obtain ⟨hRU, hRF_1⟩ := Finset.mem_erase.mp hR1
          have hRF : R ∈ F := (Finset.mem_filter.mp hRF_1).1
          have hf1R : f₁ ∈ cols R := (Finset.mem_filter.mp hRF_1).2
          have hf2R : f₂ ∈ cols R := (Finset.mem_filter.mp (Finset.mem_erase.mp hR2).2).2
          have hsub : ({f₁, f₂} : Finset Col) ⊆ cols U ∩ cols R := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp h1).2, hf1R⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp h2).2, hf2R⟩
          have hle := (Finset.card_le_card hsub).trans (hlinF U hUF R hRF hRU.symm)
          rw [Finset.card_pair hne] at hle
          omega
        rw [hbi, Finset.card_biUnion hdisj_bi]
        have hsum_er : ∑ f ∈ (cols U).erase e, ((F.filter fun R => f ∈ cols R).erase U).card =
            ∑ f ∈ (cols U).erase e, (colMult cols F f - 1) := by
          refine Finset.sum_congr rfl fun f hf => ?_
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hUF, (Finset.mem_erase.mp hf).2⟩)]
          rfl
        rw [hsum_er]
        have htot := Finset.add_sum_erase (cols U) (fun f => colMult cols F f - 1) heU
        dsimp only [conflictDeg]
        omega
      -- Degree-ordered pairing inequality for each column `e`.
      let usedCols : Finset Col := F.biUnion cols
      have hpair_col : ∀ e ∈ usedCols,
          ∑ T ∈ F.filter (fun T => e ∈ cols T),
            ∑ U ∈ (F.filter (fun U => e ∈ cols U)).erase T,
              (((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ) *
                colGainAt w (colMult cols F) (cols T) e) ≤
          ∑ T ∈ F.filter (fun T => e ∈ cols T),
            ∑ U ∈ (F.filter (fun U => e ∈ cols U)).erase T,
              (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                colGainAt w (colMult cols F) (cols T) e) := by
        intro e _
        set Fe := F.filter (fun T => e ∈ cols T)
        let fOwn (T U : Row) : ℚ :=
          ((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ) *
            colGainAt w (colMult cols F) (cols T) e
        let fOpp (T U : Row) : ℚ :=
          ((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
            colGainAt w (colMult cols F) (cols T) e
        -- Pointwise symmetrized comparison `fOwn T U + fOwn U T ≤ fOpp T U + fOpp U T` for `T ≠ U ∈ Fe`.
        have hpt : ∀ T ∈ Fe, ∀ U ∈ Fe, T ≠ U →
            fOwn T U + fOwn U T ≤ fOpp T U + fOpp U T := by
          intro T hT U hU hTU
          have hTF : T ∈ F := (Finset.mem_filter.mp hT).1
          have heT : e ∈ cols T := (Finset.mem_filter.mp hT).2
          have hUF : U ∈ F := (Finset.mem_filter.mp hU).1
          have heU : e ∈ cols U := (Finset.mem_filter.mp hU).2
          have hme2 : 2 ≤ colMult cols F e := by
            have hsub2 : ({T, U} : Finset Row) ⊆ Fe := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hle := Finset.card_le_card hsub2
            rw [Finset.card_pair hTU] at hle
            exact hle
          have hTe_card : ((cols T).erase e).card = 2 := by
            rw [Finset.card_erase_of_mem heT, h3F T hTF]
          have hUe_card : ((cols U).erase e).card = 2 := by
            rw [Finset.card_erase_of_mem heU, h3F U hUF]
          obtain ⟨t₂, t₃, ht23, hTe_eq⟩ := Finset.card_eq_two.mp hTe_card
          obtain ⟨u₂, u₃, hu23, hUe_eq⟩ := Finset.card_eq_two.mp hUe_card
          have hT_eq : cols T = {e, t₂, t₃} := by
            have := Finset.insert_erase heT; rw [hTe_eq] at this; exact this.symm
          have hU_eq : cols U = {e, u₂, u₃} := by
            have := Finset.insert_erase heU; rw [hUe_eq] at this; exact this.symm
          have het2 : e ≠ t₂ := (Finset.mem_erase.mp (hTe_eq ▸ Finset.mem_insert_self t₂ {t₃})).1.symm
          have het3 : e ≠ t₃ := (Finset.mem_erase.mp (hTe_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₃))).1.symm
          have heu2 : e ≠ u₂ := (Finset.mem_erase.mp (hUe_eq ▸ Finset.mem_insert_self u₂ {u₃})).1.symm
          have heu3 : e ≠ u₃ := (Finset.mem_erase.mp (hUe_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₃))).1.symm
          have ht2T : t₂ ∈ cols T := hT_eq ▸ by simp
          have ht3T : t₃ ∈ cols T := hT_eq ▸ by simp
          have hu2U : u₂ ∈ cols U := hU_eq ▸ by simp
          have hu3U : u₃ ∈ cols U := hU_eq ▸ by simp
          have hgT : colGainAt w (colMult cols F) (cols T) e =
              coordGain w (colMult cols F e) (colMult cols F t₂) (colMult cols F t₃) :=
            colGainAt_eq hsym23 _ het2 het3 ht23 hT_eq
          have hgU : colGainAt w (colMult cols F) (cols U) e =
              coordGain w (colMult cols F e) (colMult cols F u₂) (colMult cols F u₃) :=
            colGainAt_eq hsym23 _ heu2 heu3 hu23 hU_eq
          have hdT : conflictDeg cols F T - (colMult cols F e - 1) =
              (colMult cols F t₂ - 1) + (colMult cols F t₃ - 1) := by
            dsimp only [conflictDeg]
            rw [hT_eq, Finset.sum_insert (by simp [het2, het3]), Finset.sum_pair ht23]
            omega
          have hdU : conflictDeg cols F U - (colMult cols F e - 1) =
              (colMult cols F u₂ - 1) + (colMult cols F u₃ - 1) := by
            dsimp only [conflictDeg]
            rw [hU_eq, Finset.sum_insert (by simp [heu2, heu3]), Finset.sum_pair hu23]
            omega
          have hm_t2 := colMult_pos_of_mem hTF ht2T
          have hm_t3 := colMult_pos_of_mem hTF ht3T
          have hm_u2 := colMult_pos_of_mem hUF hu2U
          have hm_u3 := colMult_pos_of_mem hUF hu3U
          have hmon := hmono (colMult cols F e) (colMult cols F t₂) (colMult cols F t₃)
            (colMult cols F u₂) (colMult cols F u₃)
            hme2 (hcapF e) hm_t2 (hcapF t₂) hm_t3 (hcapF t₃) hm_u2 (hcapF u₂) hm_u3 (hcapF u₃)
          have hdiff_eq :
              (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) -
               ((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ)) =
              (((colMult cols F u₂ + colMult cols F u₃ : ℕ) : ℚ) -
               ((colMult cols F t₂ + colMult cols F t₃ : ℕ) : ℚ)) := by
            rw [hdT, hdU]
            have h1 : ((colMult cols F u₂ - 1) + (colMult cols F u₃ - 1) : ℕ) + 2 =
                colMult cols F u₂ + colMult cols F u₃ := by omega
            have h2 : ((colMult cols F t₂ - 1) + (colMult cols F t₃ - 1) : ℕ) + 2 =
                colMult cols F t₂ + colMult cols F t₃ := by omega
            have h1q : (((colMult cols F u₂ - 1) + (colMult cols F u₃ - 1) : ℕ) : ℚ) + 2 =
                ((colMult cols F u₂ + colMult cols F u₃ : ℕ) : ℚ) := by exact_mod_cast h1
            have h2q : (((colMult cols F t₂ - 1) + (colMult cols F t₃ - 1) : ℕ) : ℚ) + 2 =
                ((colMult cols F t₂ + colMult cols F t₃ : ℕ) : ℚ) := by exact_mod_cast h2
            linarith
          dsimp only [fOwn, fOpp]
          rw [hgT, hgU]
          rw [← hdiff_eq] at hmon
          have halg :
              (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                coordGain w (colMult cols F e) (colMult cols F t₂) (colMult cols F t₃) +
               ((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ) *
                coordGain w (colMult cols F e) (colMult cols F u₂) (colMult cols F u₃)) -
              (((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ) *
                coordGain w (colMult cols F e) (colMult cols F t₂) (colMult cols F t₃) +
               ((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                coordGain w (colMult cols F e) (colMult cols F u₂) (colMult cols F u₃)) =
              (coordGain w (colMult cols F e) (colMult cols F t₂) (colMult cols F t₃) -
               coordGain w (colMult cols F e) (colMult cols F u₂) (colMult cols F u₃)) *
              (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) -
               ((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ)) := by ring
          linarith
        -- Sum over off-diagonal pairs `(T, U)` and use `T ↔ U` symmetry.
        have hswap_sum : ∀ g : Row → Row → ℚ,
            ∑ T ∈ Fe, ∑ U ∈ Fe.erase T, g T U = ∑ T ∈ Fe, ∑ U ∈ Fe.erase T, g U T := by
          intro g
          have hrew : ∀ h : Row → Row → ℚ,
              ∑ T ∈ Fe, ∑ U ∈ Fe.erase T, h T U =
              ∑ T ∈ Fe, ∑ U ∈ Fe, if U ≠ T then h T U else 0 := fun h =>
            Finset.sum_congr rfl fun T _ => by
              rw [← Finset.sum_filter]
              congr 1; ext U; simp [Finset.mem_erase, and_comm]
          rw [hrew g, hrew (fun T U => g U T), Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
          by_cases h : T = U <;> simp [h, ne_comm]
        have hdouble :
            (∑ T ∈ Fe, ∑ U ∈ Fe.erase T, fOwn T U) + (∑ T ∈ Fe, ∑ U ∈ Fe.erase T, fOwn U T) ≤
            (∑ T ∈ Fe, ∑ U ∈ Fe.erase T, fOpp T U) + (∑ T ∈ Fe, ∑ U ∈ Fe.erase T, fOpp U T) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun T hT => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun U hU => ?_
          obtain ⟨hUT, hUFe⟩ := Finset.mem_erase.mp hU
          exact hpt T hT U hUFe hUT.symm
        rw [← hswap_sum fOwn, ← hswap_sum fOpp] at hdouble
        linarith
      -- Assemble the root-summed total weight loss `∑ R ∈ F, (∑ T ∈ F, W F T - ∑ T ∈ surv R, W (surv R) T) ≤ F.card`.
      have hsum_loss :
          ∑ R ∈ F, (∑ T ∈ F, W F T - ∑ T ∈ surv R, W (surv R) T) ≤ (F.card : ℚ) := by
        -- Rewrite each root's loss as `∑_{T ∈ dead R} W F T - ∑_{T ∈ surv R} (W (surv R) T - W F T)`.
        have hsplit_R : ∀ R ∈ F,
            (∑ T ∈ F, W F T - ∑ T ∈ surv R, W (surv R) T) =
            (∑ T ∈ dead R, W F T) - (∑ T ∈ surv R, (W (surv R) T - W F T)) := by
          intro R _
          have hpart : ∑ T ∈ F, W F T = (∑ T ∈ surv R, W F T) + (∑ T ∈ dead R, W F T) := by
            simpa [surv, dead] using
              (Finset.sum_filter_add_sum_filter_not (s := F)
                (p := fun T => Disjoint (cols T) (cols R)) (f := W F)).symm
          rw [hpart, Finset.sum_sub_distrib]
          ring
        rw [Finset.sum_congr rfl hsplit_R, Finset.sum_sub_distrib]
        -- Term 1: `∑ R ∈ F, ∑ T ∈ dead R, W F T = ∑ T ∈ F, (1 + d_T) * W F T`.
        have hterm1 : ∑ R ∈ F, ∑ T ∈ dead R, W F T =
            ∑ T ∈ F, ((1 + conflictDeg cols F T : ℕ) : ℚ) * W F T := by
          calc ∑ R ∈ F, ∑ T ∈ dead R, W F T
              = ∑ R ∈ F, ∑ T ∈ F, if ¬ Disjoint (cols T) (cols R) then W F T else 0 :=
                Finset.sum_congr rfl fun R _ => Finset.sum_filter _ _
            _ = ∑ T ∈ F, ∑ R ∈ F, if ¬ Disjoint (cols T) (cols R) then W F T else 0 :=
                Finset.sum_comm
            _ = ∑ T ∈ F, ((F.filter fun R => ¬ Disjoint (cols R) (cols T)).card : ℚ) * W F T := by
                refine Finset.sum_congr rfl fun T _ => ?_
                have hfilt : (∑ R ∈ F, if ¬ Disjoint (cols T) (cols R) then W F T else 0) =
                    ∑ R ∈ F.filter (fun R => ¬ Disjoint (cols R) (cols T)), W F T := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun R _ => by
                    by_cases hd : Disjoint (cols T) (cols R)
                    · simp [hd, hd.symm]
                    · have hd' : ¬ Disjoint (cols R) (cols T) := fun h => hd h.symm
                      simp [hd, hd']
                rw [hfilt, Finset.sum_const, nsmul_eq_mul]
            _ = ∑ T ∈ F, ((1 + conflictDeg cols F T : ℕ) : ℚ) * W F T :=
                Finset.sum_congr rfl fun T hTF => by rw [card_closed_nbr_eq h3F hlinF hTF]
        -- Term 2 lower bound via `hsurv_gain`, `hroot_count`, and `hpair_col`.
        have hterm2 :
            ∑ T ∈ F, ∑ e ∈ cols T,
              (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                colGainAt w (colMult cols F) (cols T) e ≤
            ∑ R ∈ F, ∑ T ∈ surv R, (W (surv R) T - W F T) := by
          have hstep1 :
              ∑ R ∈ F, ∑ T ∈ surv R, ∑ e ∈ cols T,
                ∑ U ∈ (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)),
                  colGainAt w (colMult cols F) (cols T) e ≤
              ∑ R ∈ F, ∑ T ∈ surv R, (W (surv R) T - W F T) :=
            Finset.sum_le_sum fun R hRF => Finset.sum_le_sum fun T hTs => hsurv_gain R hRF T hTs
          have hstep2 :
              ∑ R ∈ F, ∑ T ∈ surv R, ∑ e ∈ cols T,
                ∑ U ∈ (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)),
                  colGainAt w (colMult cols F) (cols T) e =
              ∑ e ∈ usedCols, ∑ T ∈ F.filter (fun T => e ∈ cols T),
                ∑ U ∈ (F.filter (fun U => e ∈ cols U)).erase T,
                  (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                    colGainAt w (colMult cols F) (cols T) e) := by
            -- Rewrite the quadruple sum as a sum over `R ∈ F`, `T ∈ F`, `e ∈ cols T`, `U ∈ (F_e).erase T`.
            have hlhs :
                ∑ R ∈ F, ∑ T ∈ surv R, ∑ e ∈ cols T,
                  ∑ U ∈ (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)),
                    colGainAt w (colMult cols F) (cols T) e =
                ∑ T ∈ F, ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                  (((F.filter fun R => T ∈ surv R ∧ ¬ Disjoint (cols U) (cols R)).card : ℚ) *
                    colGainAt w (colMult cols F) (cols T) e) := by
              calc ∑ R ∈ F, ∑ T ∈ surv R, ∑ e ∈ cols T,
                      ∑ U ∈ (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)),
                        colGainAt w (colMult cols F) (cols T) e
                  = ∑ R ∈ F, ∑ T ∈ F,
                      if T ∈ surv R then
                        ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                          if ¬ Disjoint (cols U) (cols R)
                          then colGainAt w (colMult cols F) (cols T) e else 0
                      else 0 := by
                    refine Finset.sum_congr rfl fun R _ => ?_
                    rw [← Finset.sum_filter,
                      show F.filter (fun T => T ∈ surv R) = surv R by
                        ext T; simp [surv]]
                    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun e _ => ?_
                    rw [← Finset.sum_filter]
                    congr 1; ext U
                    simp only [Finset.mem_filter, Finset.mem_erase]
                    tauto
                _ = ∑ T ∈ F, ∑ R ∈ F,
                      if T ∈ surv R then
                        ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                          if ¬ Disjoint (cols U) (cols R)
                          then colGainAt w (colMult cols F) (cols T) e else 0
                      else 0 := Finset.sum_comm
                _ = ∑ T ∈ F, ∑ R ∈ F, ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                      if T ∈ surv R ∧ ¬ Disjoint (cols U) (cols R)
                      then colGainAt w (colMult cols F) (cols T) e else 0 := by
                    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun R _ => ?_
                    by_cases hTs : T ∈ surv R
                    · simp [hTs]
                    · simp [hTs]
                _ = ∑ T ∈ F, ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                      ∑ R ∈ F, if T ∈ surv R ∧ ¬ Disjoint (cols U) (cols R)
                      then colGainAt w (colMult cols F) (cols T) e else 0 := by
                    refine Finset.sum_congr rfl fun T _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
                _ = ∑ T ∈ F, ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                      (((F.filter fun R => T ∈ surv R ∧ ¬ Disjoint (cols U) (cols R)).card : ℚ) *
                        colGainAt w (colMult cols F) (cols T) e) := by
                    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun e _ =>
                      Finset.sum_congr rfl fun U _ => ?_
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hlhs]
            -- Replace the root count using `hroot_count`, then swap `(T, e)` to `(e, T)`.
            have hrew :
                ∑ T ∈ F, ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                  (((F.filter fun R => T ∈ surv R ∧ ¬ Disjoint (cols U) (cols R)).card : ℚ) *
                    colGainAt w (colMult cols F) (cols T) e) =
                ∑ T ∈ F, ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                  (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                    colGainAt w (colMult cols F) (cols T) e) :=
              Finset.sum_congr rfl fun T hTF => Finset.sum_congr rfl fun e heT =>
                Finset.sum_congr rfl fun U hU => by rw [hroot_count T hTF e heT U hU]
            rw [hrew]
            calc ∑ T ∈ F, ∑ e ∈ cols T, ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                    (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                      colGainAt w (colMult cols F) (cols T) e)
                = ∑ T ∈ F, ∑ e ∈ usedCols,
                    if e ∈ cols T then
                      ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                        (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                          colGainAt w (colMult cols F) (cols T) e)
                    else 0 := by
                  refine Finset.sum_congr rfl fun T hTF => ?_
                  rw [← Finset.sum_filter]
                  congr 1; ext e
                  simp only [usedCols, Finset.mem_filter, Finset.mem_biUnion]
                  exact ⟨fun h => ⟨⟨T, hTF, h⟩, h⟩, fun h => h.2⟩
              _ = ∑ e ∈ usedCols, ∑ T ∈ F,
                    if e ∈ cols T then
                      ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                        (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                          colGainAt w (colMult cols F) (cols T) e)
                    else 0 := Finset.sum_comm
              _ = ∑ e ∈ usedCols, ∑ T ∈ F.filter (fun T => e ∈ cols T),
                    ∑ U ∈ (F.filter fun U => e ∈ cols U).erase T,
                      (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                        colGainAt w (colMult cols F) (cols T) e) :=
                  Finset.sum_congr rfl fun e _ => (Finset.sum_filter _ _).symm
          have hstep3 :
              ∑ e ∈ usedCols, ∑ T ∈ F.filter (fun T => e ∈ cols T),
                ∑ U ∈ (F.filter (fun U => e ∈ cols U)).erase T,
                  (((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ) *
                    colGainAt w (colMult cols F) (cols T) e) =
              ∑ T ∈ F, ∑ e ∈ cols T,
                (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                  colGainAt w (colMult cols F) (cols T) e := by
            have hinner : ∀ e ∈ usedCols,
                ∑ T ∈ F.filter (fun T => e ∈ cols T),
                  ∑ U ∈ (F.filter (fun U => e ∈ cols U)).erase T,
                    (((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ) *
                      colGainAt w (colMult cols F) (cols T) e) =
                ∑ T ∈ F.filter (fun T => e ∈ cols T),
                  (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                    colGainAt w (colMult cols F) (cols T) e := fun e _ => by
              refine Finset.sum_congr rfl fun T hT => ?_
              rw [Finset.sum_const, Finset.card_erase_of_mem hT, nsmul_eq_mul]
              change ((colMult cols F e - 1 : ℕ) : ℚ) * _ = _
              push_cast; ring
            rw [Finset.sum_congr rfl hinner]
            calc ∑ e ∈ usedCols, ∑ T ∈ F.filter (fun T => e ∈ cols T),
                    (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                      colGainAt w (colMult cols F) (cols T) e
                = ∑ e ∈ usedCols, ∑ T ∈ F,
                    if e ∈ cols T then
                      (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                        colGainAt w (colMult cols F) (cols T) e
                    else 0 := Finset.sum_congr rfl fun e _ => Finset.sum_filter _ _
              _ = ∑ T ∈ F, ∑ e ∈ usedCols,
                    if e ∈ cols T then
                      (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                        colGainAt w (colMult cols F) (cols T) e
                    else 0 := Finset.sum_comm
              _ = ∑ T ∈ F, ∑ e ∈ cols T,
                    (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                      colGainAt w (colMult cols F) (cols T) e := by
                  refine Finset.sum_congr rfl fun T hTF => ?_
                  rw [← Finset.sum_filter]
                  congr 1; ext e
                  simp only [usedCols, Finset.mem_filter, Finset.mem_biUnion]
                  exact ⟨fun h => h.2, fun h => ⟨⟨T, hTF, h⟩, h⟩⟩
          calc ∑ T ∈ F, ∑ e ∈ cols T,
                  (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                    colGainAt w (colMult cols F) (cols T) e
              = ∑ e ∈ usedCols, ∑ T ∈ F.filter (fun T => e ∈ cols T),
                  ∑ U ∈ (F.filter (fun U => e ∈ cols U)).erase T,
                    (((conflictDeg cols F T - (colMult cols F e - 1) : ℕ) : ℚ) *
                      colGainAt w (colMult cols F) (cols T) e) := hstep3.symm
            _ ≤ ∑ e ∈ usedCols, ∑ T ∈ F.filter (fun T => e ∈ cols T),
                  ∑ U ∈ (F.filter (fun U => e ∈ cols U)).erase T,
                    (((conflictDeg cols F U - (colMult cols F e - 1) : ℕ) : ℚ) *
                      colGainAt w (colMult cols F) (cols T) e) :=
                Finset.sum_le_sum fun e he => hpair_col e he
            _ = ∑ R ∈ F, ∑ T ∈ surv R, ∑ e ∈ cols T,
                  ∑ U ∈ (F.filter fun U => U ≠ T ∧ e ∈ cols U ∧ ¬ Disjoint (cols U) (cols R)),
                    colGainAt w (colMult cols F) (cols T) e := hstep2.symm
            _ ≤ ∑ R ∈ F, ∑ T ∈ surv R, (W (surv R) T - W F T) := hstep1
        -- Pointwise net loss `≤ 1` on every `T ∈ F`.
        have hper_T : ∀ T ∈ F,
            ((1 + conflictDeg cols F T : ℕ) : ℚ) * W F T -
              ∑ e ∈ cols T,
                (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                  colGainAt w (colMult cols F) (cols T) e ≤ 1 := by
          intro T hTF
          obtain ⟨e₁, e₂, e₃, hne12, hne13, hne23, hTcols⟩ := Finset.card_eq_three.mp (h3F T hTF)
          have hW_T : W F T = w (colMult cols F e₁) (colMult cols F e₂) (colMult cols F e₃) :=
            tripleWeight_eq hsym12 hsym23 _ hne12 hne13 hne23 hTcols
          have hg1 : colGainAt w (colMult cols F) (cols T) e₁ =
              coordGain w (colMult cols F e₁) (colMult cols F e₂) (colMult cols F e₃) :=
            colGainAt_eq hsym23 _ hne12 hne13 hne23 hTcols
          have hg2 : colGainAt w (colMult cols F) (cols T) e₂ =
              coordGain w (colMult cols F e₂) (colMult cols F e₁) (colMult cols F e₃) :=
            colGainAt_eq hsym23 _ hne12.symm hne23 hne13 (by rw [hTcols]; ext; simp; tauto)
          have hg3 : colGainAt w (colMult cols F) (cols T) e₃ =
              coordGain w (colMult cols F e₃) (colMult cols F e₁) (colMult cols F e₂) :=
            colGainAt_eq hsym23 _ hne13.symm hne23.symm hne12 (by rw [hTcols]; ext; simp; tauto)
          have hd_eq : conflictDeg cols F T =
              (colMult cols F e₁ - 1) + (colMult cols F e₂ - 1) + (colMult cols F e₃ - 1) := by
            dsimp only [conflictDeg]
            rw [hTcols, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
            omega
          have hL := hloss (colMult cols F e₁) (colMult cols F e₂) (colMult cols F e₃)
            (colMult_pos_of_mem hTF (hTcols ▸ by simp)) (hcapF e₁)
            (colMult_pos_of_mem hTF (hTcols ▸ by simp)) (hcapF e₂)
            (colMult_pos_of_mem hTF (hTcols ▸ by simp)) (hcapF e₃)
          rw [hW_T, hTcols, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23,
            ← hTcols, hg1, hg2, hg3, hd_eq]
          dsimp only [netLoss] at hL
          have hs1 : (colMult cols F e₁ - 1) + (colMult cols F e₂ - 1) + (colMult cols F e₃ - 1) -
              (colMult cols F e₁ - 1) = (colMult cols F e₂ - 1) + (colMult cols F e₃ - 1) := by omega
          have hs2 : (colMult cols F e₁ - 1) + (colMult cols F e₂ - 1) + (colMult cols F e₃ - 1) -
              (colMult cols F e₂ - 1) = (colMult cols F e₁ - 1) + (colMult cols F e₃ - 1) := by omega
          have hs3 : (colMult cols F e₁ - 1) + (colMult cols F e₂ - 1) + (colMult cols F e₃ - 1) -
              (colMult cols F e₃ - 1) = (colMult cols F e₁ - 1) + (colMult cols F e₂ - 1) := by omega
          have hadd : 1 + ((colMult cols F e₁ - 1) + (colMult cols F e₂ - 1) + (colMult cols F e₃ - 1)) =
              1 + (colMult cols F e₁ - 1) + (colMult cols F e₂ - 1) + (colMult cols F e₃ - 1) := by omega
          rw [hs1, hs2, hs3, hadd]
          linarith
        calc (∑ R ∈ F, ∑ T ∈ dead R, W F T) - (∑ R ∈ F, ∑ T ∈ surv R, (W (surv R) T - W F T))
            ≤ (∑ T ∈ F, ((1 + conflictDeg cols F T : ℕ) : ℚ) * W F T) -
              (∑ T ∈ F, ∑ e ∈ cols T,
                (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                  colGainAt w (colMult cols F) (cols T) e) := by rw [hterm1]; linarith
          _ = ∑ T ∈ F, (((1 + conflictDeg cols F T : ℕ) : ℚ) * W F T -
                ∑ e ∈ cols T,
                  (((colMult cols F e - 1) * (conflictDeg cols F T - (colMult cols F e - 1)) : ℕ) : ℚ) *
                    colGainAt w (colMult cols F) (cols T) e) := (Finset.sum_sub_distrib _ _).symm
          _ ≤ ∑ _T ∈ F, (1 : ℚ) := Finset.sum_le_sum hper_T
          _ = (F.card : ℚ) := by simp
      -- By averaging over `F.Nonempty`, some root `R₀ ∈ F` loses at most `1`.
      have hex_root : ∃ R₀ ∈ F, ∑ T ∈ F, W F T - ∑ T ∈ surv R₀, W (surv R₀) T ≤ 1 := by
        by_contra hno
        push Not at hno
        have hlt : ∑ _R ∈ F, (1 : ℚ) <
            ∑ R ∈ F, (∑ T ∈ F, W F T - ∑ T ∈ surv R, W (surv R) T) :=
          Finset.sum_lt_sum_of_nonempty hFne hno
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
        linarith
      obtain ⟨R₀, hR₀F, hR₀loss⟩ := hex_root
      have hsurv_sub : surv R₀ ⊆ F := Finset.filter_subset _ _
      have hR₀_not_surv : R₀ ∉ surv R₀ := by
        intro hm
        have hd := (Finset.mem_filter.mp hm).2
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [h3F R₀ hR₀F]; omega : 0 < (cols R₀).card)
        exact Finset.disjoint_left.mp hd he he
      have hsurv_lt : (surv R₀).card < n := by
        rw [← hFcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsurv_sub, fun heq => hR₀_not_surv (heq ▸ hR₀F)⟩)
      obtain ⟨P', hP'pack, hP'bound⟩ := ih (surv R₀).card hsurv_lt (surv R₀) rfl
        (fun T hT => h3F T (hsurv_sub hT))
        (fun T₁ h1 T₂ h2 hne => hlinF T₁ (hsurv_sub h1) T₂ (hsurv_sub h2) hne)
        (fun e => (colMult_mono hsurv_sub e).trans (hcapF e))
        (fun T₁ h1 T₂ h2 T₃ h3' => hno6F T₁ (hsurv_sub h1) T₂ (hsurv_sub h2) T₃ (hsurv_sub h3'))
      have hR₀_not_P' : R₀ ∉ P' := fun h => hR₀_not_surv (hP'pack.1 h)
      have hP_pack : IsDisjointPacking cols F (insert R₀ P') := by
        refine ⟨Finset.insert_subset hR₀F (hP'pack.1.trans hsurv_sub), fun T₁ h1 T₂ h2 hne => ?_⟩
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
          rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact (hne rfl).elim
        · exact ((Finset.mem_filter.mp (hP'pack.1 h2')).2).symm
        · exact (Finset.mem_filter.mp (hP'pack.1 h1')).2
        · exact hP'pack.2 T₁ h1' T₂ h2' hne
      refine ⟨insert R₀ P', hP_pack, ?_⟩
      rw [Finset.card_insert_of_notMem hR₀_not_P', Nat.cast_add, Nat.cast_one]
      change ∑ T ∈ F, W F T ≤ (P'.card : ℚ) + 1
      change ∑ T ∈ surv R₀, W (surv R₀) T ≤ (P'.card : ℚ) at hP'bound
      linarith
  exact hmain F.card F rfl h3 hlin hcap hno6

end NeighborhoodDeletionPacking

/-! ## Section 2: Shared Two-Regular Cycle Decomposition & Triangle-Free Independent Set Bound -/

section TriangleFreeDegreeTwo

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

private def subGraph {W : Type*} (H : SimpleGraph W) (S : Finset W) :
    SimpleGraph {u : W // u ∈ S} where
  Adj a b := H.Adj a.1 b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩

omit [DecidableEq V] in
private lemma mem_edgeFinset_iff_adj {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ G.edgeFinset ↔ G.Adj u v := by
  simp [SimpleGraph.mem_edgeFinset]

private lemma subGraph_cliqueFree_three {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} (S : Finset W) (htf : H.CliqueFree 3) :
    (subGraph H S).CliqueFree 3 := by
  intro s hs
  refine htf (s.image Subtype.val) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg Subtype.val h))
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]

private lemma subGraph_degree_le {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (S : Finset W) (v : {u : W // u ∈ S}) :
    (subGraph H S).degree v ≤ H.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw => (SimpleGraph.mem_neighborFinset H v.1 w.1).mpr
      ((SimpleGraph.mem_neighborFinset (subGraph H S) v w).mp hw))
    (fun _ _ _ _ h => Subtype.ext h)

/-- In any nonempty finite 2-regular triangle-free simple graph `G`, there exists a closed
`k`-cycle component (`k ≥ 4`) indexed injectively by `f : Fin k → V`. -/
private lemma exists_closed_cycle_of_two_regular (G : SimpleGraph V) [Nonempty V]
    (htf : G.CliqueFree 3) (hreg : ∀ v : V, G.degree v = 2) :
    ∃ (k : ℕ) (hk : 4 ≤ k) (f : Fin k → V),
      Function.Injective f ∧
      (∀ i : Fin k, G.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, G.neighborFinset (f i) =
        {f ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩,
         f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩}) := by
  have hnb_card : ∀ u : V, (G.neighborFinset u).card = 2 := fun u => by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hnext : ∀ prev curr : V, G.Adj prev curr →
      ∃ nxt : V, nxt ≠ prev ∧ G.Adj curr nxt := fun prev curr hadj => by
    have hcard1 : ((G.neighborFinset curr).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G curr prev).mpr hadj.symm),
        hnb_card curr]
    obtain ⟨nxt, hset⟩ := Finset.card_eq_one.mp hcard1
    obtain ⟨hne, hnb⟩ := Finset.mem_erase.mp (hset ▸ Finset.mem_singleton_self nxt)
    exact ⟨nxt, hne, (SimpleGraph.mem_neighborFinset G curr nxt).mp hnb⟩
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp (by rw [hnb_card u₀]; omega)
  let walk : ℕ → {p : V × V // G.Adj p.1 p.2} :=
    Nat.rec ⟨(u₀, u₁), (SimpleGraph.mem_neighborFinset G u₀ u₁).mp hu1⟩ fun _ p =>
      ⟨(p.1.2, (hnext p.1.1 p.1.2 p.2).choose), (hnext p.1.1 p.1.2 p.2).choose_spec.2⟩
  let seq : ℕ → V := fun m => (walk m).1.1
  have hseq_adj : ∀ m : ℕ, G.Adj (seq m) (seq (m + 1)) := fun m => (walk m).2
  have hseq_noback : ∀ m : ℕ, seq (m + 2) ≠ seq m := fun m =>
    (hnext (walk m).1.1 (walk m).1.2 (walk m).2).choose_spec.1
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq a = seq (a + d) := by
    have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) => seq i.1) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at this
      omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨i, j, heq, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, i.1, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq⟩
    · exact ⟨i.1 - j.1, by omega, j.1, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq.symm⟩
  let k := Nat.find hrep
  have hk_spec : 0 < k ∧ ∃ a : ℕ, seq a = seq (a + k) := Nat.find_spec hrep
  have hk_min : ∀ d, d < k → ¬ (0 < d ∧ ∃ a : ℕ, seq a = seq (a + d)) :=
    fun d hd => Nat.find_min hrep hd
  obtain ⟨a, ha_eq⟩ := hk_spec.2
  have hk4 : 4 ≤ k := by
    have hk1 : k ≠ 1 := fun h => by
      rw [h] at ha_eq; exact G.loopless.irrefl _ (ha_eq ▸ hseq_adj a)
    have hk2 : k ≠ 2 := fun h => by
      rw [h] at ha_eq; exact hseq_noback a ha_eq.symm
    have hk3 : k ≠ 3 := fun h => by
      rw [h] at ha_eq
      have h01 := hseq_adj a
      have h12 := hseq_adj (a + 1)
      have h20 : G.Adj (seq (a + 2)) (seq a) := ha_eq ▸ hseq_adj (a + 2)
      exact htf {seq a, seq (a + 1), seq (a + 2)}
        (SimpleGraph.is3Clique_iff.mpr ⟨seq a, seq (a + 1), seq (a + 2), h01, h20.symm, h12, rfl⟩)
    omega
  let f : Fin k → V := fun i => seq (a + i.1)
  let nxt (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prv (i : Fin k) : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hf_inj : Function.Injective f := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hk_min (j.1 - i.1) (by omega) ⟨by omega, a + i.1, by
        have hidx : a + i.1 + (j.1 - i.1) = a + j.1 := by omega
        rw [hidx]; exact hij⟩
    · exact hk_min (i.1 - j.1) (by omega) ⟨by omega, a + j.1, by
        have hidx : a + j.1 + (i.1 - j.1) = a + i.1 := by omega
        rw [hidx]; exact hij.symm⟩
  have hf_adj : ∀ i : Fin k, G.Adj (f i) (f (nxt i)) := fun i => by
    dsimp only [f, nxt]
    by_cases hlt : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt, ← Nat.add_assoc]; exact hseq_adj (a + i.1)
    · have heq : i.1 + 1 = k := by omega
      have hak : a + i.1 + 1 = a + k := by omega
      rw [heq, Nat.mod_self, Nat.add_zero, ha_eq, ← hak]; exact hseq_adj (a + i.1)
  have hnb_eq : ∀ i : Fin k, G.neighborFinset (f i) = {f (prv i), f (nxt i)} := fun i => by
    have hnxt_prv : nxt (prv i) = i := Fin.ext (by
      dsimp only [nxt, prv]
      by_cases h0 : i.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
          Nat.sub_add_cancel (by omega), Nat.mod_self]
      · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.1 - 1 < k),
          Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2])
    have hp_adj : G.Adj (f i) (f (prv i)) := (hnxt_prv ▸ hf_adj (prv i)).symm
    have hpn_ne : f (prv i) ≠ f (nxt i) := fun h => by
      have := congrArg Fin.val (hf_inj h)
      dsimp only [prv, nxt] at this
      by_cases h0 : i.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
          Nat.mod_eq_of_lt (by omega : 1 < k)] at this; omega
      · by_cases hl : i.1 + 1 = k
        · rw [hl, Nat.mod_self, show i.1 + k - 1 = (i.1 - 1) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < k)] at this; omega
        · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < k),
            Nat.mod_eq_of_lt (by omega : i.1 + 1 < k)] at this; omega
    exact (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hp_adj
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hf_adj i))
      (by rw [hnb_card (f i), Finset.card_pair hpn_ne])).symm
  exact ⟨k, hk4, f, hf_inj, hf_adj, hnb_eq⟩

/-- **Triangle-Free Independent Set Bound (`triangleFree_indepNum_ge_threeV_sub_E_div_five`):**
For every finite triangle-free simple graph `G` on `V`,
`3 * Fintype.card V ≤ 5 * IndependentSets.indepNum G + G.edgeFinset.card`. -/
theorem triangleFree_indepNum_ge_threeV_sub_E_div_five
    (G : SimpleGraph V) (htf : G.CliqueFree 3) :
    3 * Fintype.card V ≤ 5 * IndependentSets.indepNum G + G.edgeFinset.card := by
  have hmain : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W = n → H.CliqueFree 3 →
      3 * n ≤ 5 * IndependentSets.indepNum H + H.edgeFinset.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ H hcard hHtf
      -- Case 1: Some vertex `v` has degree `≥ 3`. Delete `v`: loses 1 vertex (`-3`), ≥ 3 edges (`-3`).
      by_cases hge3 : ∃ v : W, 3 ≤ H.degree v
      · obtain ⟨v, hv3⟩ := hge3
        let S : Finset W := Finset.univ.erase v
        let H' := subGraph H S
        have hcard' : Fintype.card {u : W // u ∈ S} = n - 1 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hpos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
        have hih := ih (n - 1) (by omega) H' hcard' (subGraph_cliqueFree_three S hHtf)
        have hind_le : IndependentSets.indepNum H' ≤ IndependentSets.indepNum H := by
          obtain ⟨I', hI', hI'c⟩ := exists_maxIndep H'
          rw [← hI'c, ← Finset.card_image_of_injective I' Subtype.val_injective]
          refine card_le_indepNum fun x hx y hy => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
          exact hI' a ha b hb
        let liftE : Finset (Sym2 W) := H'.edgeFinset.image (Sym2.map Subtype.val)
        let incV : Finset (Sym2 W) := (H.neighborFinset v).image fun w => s(v, w)
        have hdisjE : Disjoint liftE incV := Finset.disjoint_left.mpr fun e h1 h2 => by
          obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨w, _, hvw⟩ := Finset.mem_image.mp h2
          have hv_mem : v ∈ Sym2.map Subtype.val e' := hvw ▸ Sym2.mem_mk_left v w
          obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hv_mem
          exact (Finset.mem_erase.mp a.2).1 ha
        have hsubE : liftE ∪ incV ⊆ H.edgeFinset := by
          intro e he
          rcases Finset.mem_union.mp he with h1 | h2
          · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h1
            induction e' using Sym2.ind with | h a b =>
            have hadj : H'.Adj a b := (mem_edgeFinset_iff_adj (G := H')).mp he'
            exact (mem_edgeFinset_iff_adj (G := H)).mpr hadj
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
            exact (mem_edgeFinset_iff_adj (G := H)).mpr ((SimpleGraph.mem_neighborFinset H v w).mp hw)
        have hlift_card : liftE.card = H'.edgeFinset.card :=
          Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
        have hinc_card : incV.card = H.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_image_of_injective _ fun w₁ w₂ heq => ?_
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h
          · exact h2.trans h1
        have hedge : H'.edgeFinset.card + H.degree v ≤ H.edgeFinset.card := by
          rw [← hlift_card, ← hinc_card, ← Finset.card_union_of_disjoint hdisjE]
          exact Finset.card_le_card hsubE
        omega
      · push Not at hge3
        have hdeg2 : ∀ v : W, H.degree v ≤ 2 := fun v => by have := hge3 v; omega
        -- Case 2a: Isolated vertex `v` (`degree = 0`).
        by_cases h0 : ∃ v : W, H.degree v = 0
        · obtain ⟨v, hv0⟩ := h0
          let S : Finset W := Finset.univ.erase v
          let H' := subGraph H S
          have hcard' : Fintype.card {u : W // u ∈ S} = n - 1 := by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          have hpos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
          have hih := ih (n - 1) (by omega) H' hcard' (subGraph_cliqueFree_three S hHtf)
          have hno_adj : ∀ u : W, ¬ H.Adj v u := fun u hadj => by
            have hpos_d : 0 < H.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr hadj⟩
            omega
          have hind_step : IndependentSets.indepNum H' + 1 ≤ IndependentSets.indepNum H := by
            obtain ⟨I', hI', hI'c⟩ := exists_maxIndep H'
            let Ilift : Finset W := I'.image Subtype.val
            have hv_not : v ∉ Ilift := fun hm => by
              obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm; exact (Finset.mem_erase.mp a.2).1 ha
            have hind : ∀ x ∈ insert v Ilift, ∀ y ∈ insert v Ilift, ¬ H.Adj x y := by
              intro x hx y hy
              rcases Finset.mem_insert.mp hx with rfl | hx' <;>
                rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact H.loopless.irrefl _
              · exact hno_adj y
              · exact fun h => hno_adj x h.symm
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
                exact hI' a ha b hb
            have hle := card_le_indepNum hind
            rw [Finset.card_insert_of_notMem hv_not,
              Finset.card_image_of_injective _ Subtype.val_injective, hI'c] at hle
            exact hle
          have hedge : H'.edgeFinset.card ≤ H.edgeFinset.card := by
            rw [← Finset.card_image_of_injective H'.edgeFinset (Sym2.map.injective Subtype.val_injective)]
            refine Finset.card_le_card fun e he => ?_
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
            induction e' using Sym2.ind with | h a b =>
            have hadj : H'.Adj a b := (mem_edgeFinset_iff_adj (G := H')).mp he'
            exact (mem_edgeFinset_iff_adj (G := H)).mpr hadj
          omega
        -- Case 2b: Leaf vertex `v` (`degree = 1`) with unique neighbor `w`. Delete `{v, w}`:
        -- loses 2 vertices (`-6`), gains +1 independent vertex (`+5`), loses ≥ 1 edge (`+1`).
        · by_cases h1 : ∃ v : W, H.degree v = 1
          · obtain ⟨v, hv1⟩ := h1
            have hnb1 : (H.neighborFinset v).card = 1 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hv1]
            obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hnb1
            have hvw : H.Adj v w :=
              (SimpleGraph.mem_neighborFinset H v w).mp (hweq ▸ Finset.mem_singleton_self w)
            have hvw_ne : v ≠ w := H.ne_of_adj hvw
            let S : Finset W := (Finset.univ.erase v).erase w
            let H' := subGraph H S
            have hcard' : Fintype.card {u : W // u ∈ S} = n - 2 := by
              rw [Fintype.card_coe,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_univ w⟩),
                Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
              omega
            have hge2 : 2 ≤ n := by
              have := Finset.card_le_univ ({v, w} : Finset W)
              rwa [Finset.card_pair hvw_ne, hcard] at this
            have hih := ih (n - 2) (by omega) H' hcard' (subGraph_cliqueFree_three S hHtf)
            have hind_step : IndependentSets.indepNum H' + 1 ≤ IndependentSets.indepNum H := by
              obtain ⟨I', hI', hI'c⟩ := exists_maxIndep H'
              let Ilift : Finset W := I'.image Subtype.val
              have hv_not : v ∉ Ilift := fun hm => by
                obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
                exact (Finset.mem_erase.mp (Finset.mem_erase.mp a.2).2).1 ha
              have hno_adj_v : ∀ a : {u : W // u ∈ S}, ¬ H.Adj v a.1 := fun a hadj => by
                have haw : a.1 = w :=
                  Finset.mem_singleton.mp (hweq ▸ (SimpleGraph.mem_neighborFinset H v a.1).mpr hadj)
                exact (Finset.mem_erase.mp a.2).1 haw
              have hind : ∀ x ∈ insert v Ilift, ∀ y ∈ insert v Ilift, ¬ H.Adj x y := by
                intro x hx y hy
                rcases Finset.mem_insert.mp hx with rfl | hx' <;>
                  rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact H.loopless.irrefl _
                · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'; exact hno_adj_v b
                · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'; exact fun h => hno_adj_v a h.symm
                · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
                  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
                  exact hI' a ha b hb
              have hle := card_le_indepNum hind
              rw [Finset.card_insert_of_notMem hv_not,
                Finset.card_image_of_injective _ Subtype.val_injective, hI'c] at hle
              exact hle
            let liftE : Finset (Sym2 W) := H'.edgeFinset.image (Sym2.map Subtype.val)
            have hvw_not : s(v, w) ∉ liftE := fun hm => by
              obtain ⟨e', _, heq⟩ := Finset.mem_image.mp hm
              have hv_m : v ∈ Sym2.map Subtype.val e' := heq ▸ Sym2.mem_mk_left v w
              obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hv_m
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp a.2).2).1 ha
            have hsubE : insert s(v, w) liftE ⊆ H.edgeFinset := by
              intro e he
              rcases Finset.mem_insert.mp he with rfl | h'
              · exact (mem_edgeFinset_iff_adj (G := H)).mpr hvw
              · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h'
                induction e' using Sym2.ind with | h a b =>
                have hadj : H'.Adj a b := (mem_edgeFinset_iff_adj (G := H')).mp he'
                exact (mem_edgeFinset_iff_adj (G := H)).mpr hadj
            have hedge : H'.edgeFinset.card + 1 ≤ H.edgeFinset.card := by
              have hle := Finset.card_le_card hsubE
              rw [Finset.card_insert_of_notMem hvw_not,
                Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hle
              exact hle
            omega
          -- Case 2c: 2-regular!
          · by_cases hemp : IsEmpty W
            · have hn0 : n = 0 := by rw [← hcard]; exact Fintype.card_eq_zero
              omega
            · have : Nonempty W := not_isEmpty_iff.mp hemp
              have hreg : ∀ v : W, H.degree v = 2 := fun v => by
                have := hdeg2 v
                have hne0 : H.degree v ≠ 0 := fun h => h0 ⟨v, h⟩
                have hne1 : H.degree v ≠ 1 := fun h => h1 ⟨v, h⟩
                omega
              obtain ⟨k, hk4, f, hf_inj, hf_adj, hnb_eq⟩ :=
                exists_closed_cycle_of_two_regular H hHtf hreg
              let K : Finset W := Finset.univ.image f
              have hK_card : K.card = k := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
              have hK_closed : ∀ x ∈ K, ∀ y : W, H.Adj x y → y ∈ K := by
                intro x hx y hxy
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
                have hy_in := hnb_eq i ▸ (SimpleGraph.mem_neighborFinset H (f i) y).mpr hxy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
                rcases hy_in with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
              let S : Finset W := Kᶜ
              let H' := subGraph H S
              have hcard' : Fintype.card {u : W // u ∈ S} = n - k := by
                rw [Fintype.card_coe, Finset.card_compl, hK_card, hcard]
              have hk_le_n : k ≤ n := by rw [← hK_card, ← hcard]; exact Finset.card_le_univ K
              have hih := ih (n - k) (by omega) H' hcard' (subGraph_cliqueFree_three S hHtf)
              let evenCyc : Finset W :=
                (Finset.univ : Finset (Fin (k / 2))).image fun m => f ⟨2 * m.1, by omega⟩
              have heven_card : evenCyc.card = k / 2 := by
                rw [Finset.card_image_of_injective _ (fun m₁ m₂ heq => by
                  have := congrArg Fin.val (hf_inj heq); dsimp only at this; exact Fin.ext (by omega)),
                  Finset.card_univ, Fintype.card_fin]
              have heven_sub : evenCyc ⊆ K := fun x hx => by
                obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
              have heven_ind : ∀ x ∈ evenCyc, ∀ y ∈ evenCyc, ¬ H.Adj x y := by
                intro x hx y hy hadj
                obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hx
                obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hy
                have hm := hnb_eq ⟨2 * m₁.1, by omega⟩ ▸
                  (SimpleGraph.mem_neighborFinset H _ _).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h
                · have hv := congrArg Fin.val (hf_inj h); dsimp only at hv
                  by_cases hz : m₁.1 = 0
                  · rw [hz, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv
                    omega
                  · rw [show 2 * m₁.1 + k - 1 = (2 * m₁.1 - 1) + k by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega : 2 * m₁.1 - 1 < k)] at hv
                    omega
                · have hv := congrArg Fin.val (hf_inj h); dsimp only at hv
                  rw [Nat.mod_eq_of_lt (by omega : 2 * m₁.1 + 1 < k)] at hv
                  omega
              have hind_step : IndependentSets.indepNum H' + k / 2 ≤ IndependentSets.indepNum H := by
                obtain ⟨I', hI', hI'c⟩ := exists_maxIndep H'
                let Ilift : Finset W := I'.image Subtype.val
                have hdisjI : Disjoint evenCyc Ilift := Finset.disjoint_left.mpr fun x hx1 hx2 => by
                  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx2
                  exact (Finset.mem_compl.mp a.2) (heven_sub hx1)
                have hind : ∀ x ∈ evenCyc ∪ Ilift, ∀ y ∈ evenCyc ∪ Ilift, ¬ H.Adj x y := by
                  intro x hx y hy hadj
                  rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
                    rcases Finset.mem_union.mp hy with hy1 | hy2
                  · exact heven_ind x hx1 y hy1 hadj
                  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy2
                    exact (Finset.mem_compl.mp b.2) (hK_closed x (heven_sub hx1) b.1 hadj)
                  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx2
                    exact (Finset.mem_compl.mp a.2) (hK_closed y (heven_sub hy1) a.1 hadj.symm)
                  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx2
                    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy2
                    exact hI' a ha b hb hadj
                have hle := card_le_indepNum hind
                rw [Finset.card_union_of_disjoint hdisjI, heven_card,
                  Finset.card_image_of_injective _ Subtype.val_injective, hI'c] at hle
                omega
              let cycE : Finset (Sym2 W) :=
                (Finset.univ : Finset (Fin k)).image fun i =>
                  s(f i, f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
              have hcycE_inj : Function.Injective (fun i : Fin k =>
                  s(f i, f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) := by
                intro i j heq
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exact hf_inj h1
                · have hv1 := congrArg Fin.val (hf_inj h1)
                  have hv2 := congrArg Fin.val (hf_inj h2)
                  dsimp only at hv1 hv2
                  by_cases hi : i.1 + 1 < k <;> by_cases hj : j.1 + 1 < k
                  · rw [Nat.mod_eq_of_lt hj] at hv1; rw [Nat.mod_eq_of_lt hi] at hv2; omega
                  · have hje : j.1 + 1 = k := by omega
                    rw [hje, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt hi] at hv2; omega
                  · have hie : i.1 + 1 = k := by omega
                    rw [Nat.mod_eq_of_lt hj] at hv1; rw [hie, Nat.mod_self] at hv2; omega
                  · have hie : i.1 + 1 = k := by omega
                    have hje : j.1 + 1 = k := by omega
                    rw [hje, Nat.mod_self] at hv1; rw [hie, Nat.mod_self] at hv2; omega
              have hcycE_card : cycE.card = k := by
                rw [Finset.card_image_of_injective _ hcycE_inj, Finset.card_univ, Fintype.card_fin]
              let liftE : Finset (Sym2 W) := H'.edgeFinset.image (Sym2.map Subtype.val)
              have hdisjE : Disjoint cycE liftE := Finset.disjoint_left.mpr fun e h1 h2 => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨e', _, heq⟩ := Finset.mem_image.mp h2
                have hm : f i ∈ Sym2.map Subtype.val e' := heq ▸ Sym2.mem_mk_left _ _
                obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hm
                exact (Finset.mem_compl.mp a.2) (ha ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
              have hsubE : cycE ∪ liftE ⊆ H.edgeFinset := by
                intro e he
                rcases Finset.mem_union.mp he with h1 | h2
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
                  exact (mem_edgeFinset_iff_adj (G := H)).mpr (hf_adj i)
                · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h2
                  induction e' using Sym2.ind with | h a b =>
                  have hadj : H'.Adj a b := (mem_edgeFinset_iff_adj (G := H')).mp he'
                  exact (mem_edgeFinset_iff_adj (G := H)).mpr hadj
              have hedge : H'.edgeFinset.card + k ≤ H.edgeFinset.card := by
                have hle := Finset.card_le_card hsubE
                rw [Finset.card_union_of_disjoint hdisjE, hcycE_card,
                  Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hle
                omega
              omega
  exact hmain (Fintype.card V) G rfl htf

/-! ## Section 3: Triangle-Free Degree-`≤ 2` Matching Bound -/

/-- **Triangle-Free Degree-`≤ 2` Matching Bound (`degTwo_triangleFree_matching_ge_two_fifths`):**
Every finite triangle-free simple graph `G` with `Δ(G) ≤ 2` has a matching `M` satisfying
`2 * G.edgeFinset.card ≤ 5 * M.card`. -/
theorem degTwo_triangleFree_matching_ge_two_fifths
    (G : SimpleGraph V) (htf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    ∃ M : Finset (Sym2 V), BlossomMatching.IsMatching G M ∧
      2 * G.edgeFinset.card ≤ 5 * M.card := by
  have hmain : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W = n → H.CliqueFree 3 → (∀ v : W, H.degree v ≤ 2) →
      ∃ M : Finset (Sym2 W), BlossomMatching.IsMatching H M ∧
        2 * H.edgeFinset.card ≤ 5 * M.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ H hcard hHtf hHdeg
      have hlift : ∀ (S : Finset W) (M' : Finset (Sym2 {u : W // u ∈ S})),
          BlossomMatching.IsMatching (subGraph H S) M' →
          let M := M'.image (Sym2.map Subtype.val)
          M.card = M'.card ∧
          BlossomMatching.IsMatching H M ∧
          (∀ e ∈ M, ∀ u ∈ e, u ∈ S) := by
        intro S M' hM'
        let M := M'.image (Sym2.map Subtype.val)
        have hinj : Function.Injective (Sym2.map (Subtype.val : {u : W // u ∈ S} → W)) :=
          Sym2.map.injective Subtype.val_injective
        refine ⟨Finset.card_image_of_injective _ hinj, ⟨?_, ?_⟩, ?_⟩
        · intro e he
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
          induction e' using Sym2.ind with | h a b =>
          have hadj : (subGraph H S).Adj a b :=
            (mem_edgeFinset_iff_adj (G := subGraph H S)).mp (hM'.1 he')
          exact (mem_edgeFinset_iff_adj (G := H)).mpr hadj
        · intro v
          refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
          obtain ⟨he1M, hv1⟩ := Finset.mem_filter.mp h1
          obtain ⟨he2M, hv2⟩ := Finset.mem_filter.mp h2
          obtain ⟨e₁', h1', rfl⟩ := Finset.mem_image.mp he1M
          obtain ⟨e₂', h2', rfl⟩ := Finset.mem_image.mp he2M
          obtain ⟨a₁, ha1, rfl⟩ := Sym2.mem_map.mp hv1
          obtain ⟨a₂, ha2, ha12⟩ := Sym2.mem_map.mp hv2
          have haeq : a₁ = a₂ := Subtype.ext ha12.symm
          exact congrArg _ (hM'.edge_unique h1' h2' ha1 (haeq ▸ ha2))
        · intro e he u hu
          obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hu
          exact a.2
      -- Case 1: Isolated vertex `v` (`degree = 0`).
      by_cases h0 : ∃ v : W, H.degree v = 0
      · obtain ⟨v, hv0⟩ := h0
        let S : Finset W := Finset.univ.erase v
        let H' := subGraph H S
        have hcard' : Fintype.card {u : W // u ∈ S} = n - 1 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hpos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
        obtain ⟨M', hM'match, hM'sz⟩ := ih (n - 1) (by omega) H' hcard'
          (subGraph_cliqueFree_three S hHtf) (fun u => (subGraph_degree_le S u).trans (hHdeg u.1))
        have hl := hlift S M' hM'match
        have hedge : H.edgeFinset.card ≤ H'.edgeFinset.card := by
          have hsub : H.edgeFinset ⊆ H'.edgeFinset.image (Sym2.map Subtype.val) := by
            intro e he
            induction e using Sym2.ind with | h x y =>
            have hxy : H.Adj x y := (mem_edgeFinset_iff_adj (G := H)).mp he
            have hxv : x ∈ S := Finset.mem_erase.mpr ⟨fun h => by
              subst h
              have : 0 < H.degree x := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset H x y).mpr hxy⟩
              omega, Finset.mem_univ x⟩
            have hyv : y ∈ S := Finset.mem_erase.mpr ⟨fun h => by
              subst h
              have : 0 < H.degree y := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset H y x).mpr hxy.symm⟩
              omega, Finset.mem_univ y⟩
            exact Finset.mem_image.mpr
              ⟨s(⟨x, hxv⟩, ⟨y, hyv⟩), (mem_edgeFinset_iff_adj (G := H')).mpr hxy, rfl⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        exact ⟨M'.image (Sym2.map Subtype.val), hl.2.1, by omega⟩
      -- Case 2: Leaf vertex `v` (`degree = 1`) with unique neighbor `w`.
      · by_cases h1 : ∃ v : W, H.degree v = 1
        · obtain ⟨v, hv1⟩ := h1
          have hnb1 : (H.neighborFinset v).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hv1]
          obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hnb1
          have hvw : H.Adj v w :=
            (SimpleGraph.mem_neighborFinset H v w).mp (hweq ▸ Finset.mem_singleton_self w)
          have hvw_ne : v ≠ w := H.ne_of_adj hvw
          let S : Finset W := (Finset.univ.erase v).erase w
          let H' := subGraph H S
          have hcard' : Fintype.card {u : W // u ∈ S} = n - 2 := by
            rw [Fintype.card_coe,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_univ w⟩),
              Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
            omega
          have hge2 : 2 ≤ n := by
            have := Finset.card_le_univ ({v, w} : Finset W)
            rwa [Finset.card_pair hvw_ne, hcard] at this
          obtain ⟨M', hM'match, hM'sz⟩ := ih (n - 2) (by omega) H' hcard'
            (subGraph_cliqueFree_three S hHtf) (fun u => (subGraph_degree_le S u).trans (hHdeg u.1))
          have hl := hlift S M' hM'match
          set Mlift := M'.image (Sym2.map Subtype.val)
          have hedge : H.edgeFinset.card ≤ H'.edgeFinset.card + 2 := by
            let incW : Finset (Sym2 W) := (H.neighborFinset w).image fun z => s(w, z)
            have hsub : H.edgeFinset ⊆ H'.edgeFinset.image (Sym2.map Subtype.val) ∪ incW := by
              intro e he
              induction e using Sym2.ind with | h x y =>
              have hxy : H.Adj x y := (mem_edgeFinset_iff_adj (G := H)).mp he
              by_cases hxw : x = w
              · subst hxw
                exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨y, (SimpleGraph.mem_neighborFinset H _ _).mpr hxy, rfl⟩)
              · by_cases hyw : y = w
                · subst hyw
                  exact Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨x, (SimpleGraph.mem_neighborFinset H _ _).mpr hxy.symm, Sym2.eq_swap⟩)
                · have hxv : x ≠ v := fun h => by
                    subst h
                    exact hyw (Finset.mem_singleton.mp
                      (hweq ▸ (SimpleGraph.mem_neighborFinset H _ _).mpr hxy))
                  have hyv : y ≠ v := fun h => by
                    subst h
                    exact hxw (Finset.mem_singleton.mp
                      (hweq ▸ (SimpleGraph.mem_neighborFinset H _ _).mpr hxy.symm))
                  have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩⟩
                  have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyw, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩⟩
                  exact Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨s(⟨x, hxS⟩, ⟨y, hyS⟩),
                      (mem_edgeFinset_iff_adj (G := H')).mpr hxy, rfl⟩)
            have hincW : incW.card ≤ 2 :=
              Finset.card_image_le.trans (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hHdeg w)
            exact (Finset.card_le_card hsub).trans
              ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le hincW))
          have hvw_not : s(v, w) ∉ Mlift := fun hm =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hl.2.2 s(v, w) hm v (Sym2.mem_mk_left v w))).2).1 rfl
          refine ⟨insert s(v, w) Mlift, ⟨?_, ?_⟩, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | hm
            · exact (mem_edgeFinset_iff_adj (G := H)).mpr hvw
            · exact hl.2.1.1 hm
          · intro u
            refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
            obtain ⟨h1M, hu1⟩ := Finset.mem_filter.mp h1
            obtain ⟨h2M, hu2⟩ := Finset.mem_filter.mp h2
            rcases Finset.mem_insert.mp h1M with rfl | h1' <;>
              rcases Finset.mem_insert.mp h2M with rfl | h2'
            · rfl
            · exfalso
              have hSu := hl.2.2 e₂ h2' u hu2
              rcases Sym2.mem_iff.mp hu1 with rfl | rfl
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hSu).2).1 rfl
              · exact (Finset.mem_erase.mp hSu).1 rfl
            · exfalso
              have hSu := hl.2.2 e₁ h1' u hu1
              rcases Sym2.mem_iff.mp hu2 with rfl | rfl
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hSu).2).1 rfl
              · exact (Finset.mem_erase.mp hSu).1 rfl
            · exact hl.2.1.edge_unique h1' h2' hu1 hu2
          · rw [Finset.card_insert_of_notMem hvw_not, hl.1]; omega
        -- Case 3: 2-regular!
        · by_cases hemp : IsEmpty W
          · refine ⟨∅, BlossomMatching.IsMatching.empty H, ?_⟩
            have hE0 : H.edgeFinset = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro e; induction e using Sym2.ind with | h x _ => exact isEmptyElim x
            simp [hE0]
          · have : Nonempty W := not_isEmpty_iff.mp hemp
            have hreg : ∀ v : W, H.degree v = 2 := fun v => by
              have := hHdeg v
              have hne0 : H.degree v ≠ 0 := fun h => h0 ⟨v, h⟩
              have hne1 : H.degree v ≠ 1 := fun h => h1 ⟨v, h⟩
              omega
            obtain ⟨k, hk4, f, hf_inj, hf_adj, hnb_eq⟩ :=
              exists_closed_cycle_of_two_regular H hHtf hreg
            let K : Finset W := Finset.univ.image f
            have hK_card : K.card = k := by
              rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
            have hK_closed : ∀ x ∈ K, ∀ y : W, H.Adj x y → y ∈ K := by
              intro x hx y hxy
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              have hy_in := hnb_eq i ▸ (SimpleGraph.mem_neighborFinset H (f i) y).mpr hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
              rcases hy_in with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            let S : Finset W := Kᶜ
            let H' := subGraph H S
            have hcard' : Fintype.card {u : W // u ∈ S} = n - k := by
              rw [Fintype.card_coe, Finset.card_compl, hK_card, hcard]
            have hk_le_n : k ≤ n := by rw [← hK_card, ← hcard]; exact Finset.card_le_univ K
            obtain ⟨M', hM'match, hM'sz⟩ := ih (n - k) (by omega) H' hcard'
              (subGraph_cliqueFree_three S hHtf) (fun u => (subGraph_degree_le S u).trans (hHdeg u.1))
            have hl := hlift S M' hM'match
            set Mlift := M'.image (Sym2.map Subtype.val)
            let cycEdge (m : Fin (k / 2)) : Sym2 W :=
              s(f ⟨2 * m.1, by omega⟩, f ⟨2 * m.1 + 1, by omega⟩)
            let MK : Finset (Sym2 W) := Finset.univ.image cycEdge
            have hcyc_adj : ∀ m : Fin (k / 2),
                H.Adj (f ⟨2 * m.1, by omega⟩) (f ⟨2 * m.1 + 1, by omega⟩) := fun m => by
              have h := hf_adj ⟨2 * m.1, by omega⟩
              have hidx : (⟨(2 * m.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                  ⟨2 * m.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rwa [hidx] at h
            have hcyc_disj : ∀ m₁ m₂ : Fin (k / 2), m₁ ≠ m₂ → ∀ u : W,
                ¬ (u ∈ cycEdge m₁ ∧ u ∈ cycEdge m₂) := fun m₁ m₂ hne u ⟨h1', h2'⟩ => by
              rcases Sym2.mem_iff.mp h1' with rfl | rfl <;> rcases Sym2.mem_iff.mp h2' with h | h
              · have hv := congrArg Fin.val (hf_inj h); dsimp only at hv; exact hne (Fin.ext (by omega))
              · have hv := congrArg Fin.val (hf_inj h); dsimp only at hv; omega
              · have hv := congrArg Fin.val (hf_inj h); dsimp only at hv; omega
              · have hv := congrArg Fin.val (hf_inj h); dsimp only at hv; exact hne (Fin.ext (by omega))
            have hcyc_inj : Function.Injective cycEdge := fun m₁ m₂ heq => by
              by_contra hne
              exact hcyc_disj m₁ m₂ hne (f ⟨2 * m₁.1, by omega⟩)
                ⟨Sym2.mem_mk_left _ _, by rw [← heq]; exact Sym2.mem_mk_left _ _⟩
            have hMK_card : MK.card = k / 2 := by
              rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
            have hdisj_M : Disjoint MK Mlift := Finset.disjoint_left.mpr fun e h1' h2' => by
              obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1'
              exact (Finset.mem_compl.mp (hl.2.2 _ h2' (f ⟨2 * m.1, by omega⟩) (Sym2.mem_mk_left _ _)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have hK_edges_le : H.edgeFinset.card ≤ H'.edgeFinset.card + k := by
              let E_K := (Finset.univ : Finset (Fin k)).image fun i =>
                s(f i, f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
              have hsub : H.edgeFinset ⊆ H'.edgeFinset.image (Sym2.map Subtype.val) ∪ E_K := by
                intro e he
                induction e using Sym2.ind with | h x y =>
                have hxy : H.Adj x y := (mem_edgeFinset_iff_adj (G := H)).mp he
                by_cases hxK : x ∈ K
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxK
                  let prv : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
                  have hnxt_prv : (⟨(prv.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
                    Fin.ext (by
                      dsimp only [prv]
                      by_cases h0' : i.1 = 0
                      · rw [h0', zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                          Nat.sub_add_cancel (by omega), Nat.mod_self]
                      · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
                          Nat.mod_eq_of_lt (by omega : i.1 - 1 < k),
                          Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2])
                  have hy_in := hnb_eq i ▸ (SimpleGraph.mem_neighborFinset H (f i) y).mpr hxy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
                  rcases hy_in with rfl | rfl
                  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                      ⟨prv, Finset.mem_univ _, by rw [hnxt_prv, Sym2.eq_swap]⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
                · have hyK : y ∉ K := fun hy => hxK (hK_closed y hy x hxy.symm)
                  exact Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨s(⟨x, Finset.mem_compl.mpr hxK⟩, ⟨y, Finset.mem_compl.mpr hyK⟩),
                      (mem_edgeFinset_iff_adj (G := H')).mpr hxy, rfl⟩)
              have hEK : E_K.card ≤ k := Finset.card_image_le.trans (by simp)
              exact (Finset.card_le_card hsub).trans
                ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le hEK))
            refine ⟨MK ∪ Mlift, ⟨?_, ?_⟩, ?_⟩
            · intro e he
              rcases Finset.mem_union.mp he with h1' | h2'
              · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1'
                exact (mem_edgeFinset_iff_adj (G := H)).mpr (hcyc_adj m)
              · exact hl.2.1.1 h2'
            · intro u
              refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
              obtain ⟨h1M, hu1⟩ := Finset.mem_filter.mp h1
              obtain ⟨h2M, hu2⟩ := Finset.mem_filter.mp h2
              rcases Finset.mem_union.mp h1M with h1' | h1' <;>
                rcases Finset.mem_union.mp h2M with h2' | h2'
              · obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h1'
                obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp h2'
                by_contra hne
                exact hcyc_disj m₁ m₂ (fun h => hne (congrArg cycEdge h)) u ⟨hu1, hu2⟩
              · exfalso
                obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1'
                have huK : u ∈ K := by
                  rcases Sym2.mem_iff.mp hu1 with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨⟨2 * m.1, by omega⟩, Finset.mem_univ _, rfl⟩
                  · exact Finset.mem_image.mpr ⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_univ _, rfl⟩
                exact (Finset.mem_compl.mp (hl.2.2 e₂ h2' u hu2)) huK
              · exfalso
                obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h2'
                have huK : u ∈ K := by
                  rcases Sym2.mem_iff.mp hu2 with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨⟨2 * m.1, by omega⟩, Finset.mem_univ _, rfl⟩
                  · exact Finset.mem_image.mpr ⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_univ _, rfl⟩
                exact (Finset.mem_compl.mp (hl.2.2 e₁ h1' u hu1)) huK
              · exact hl.2.1.edge_unique h1' h2' hu1 hu2
            · rw [Finset.card_union_of_disjoint hdisj_M, hMK_card, hl.1]; omega
  exact hmain (Fintype.card V) G rfl htf hdeg

end TriangleFreeDegreeTwo

end DATG.Core.HypergraphNeighborhoodPacking
