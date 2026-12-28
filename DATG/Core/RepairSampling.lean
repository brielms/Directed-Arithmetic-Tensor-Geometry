/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DegeneratePeeling

/-!
# DATG.Core.RepairSampling — Finite Product Sampling, Deterministic `min_≺` Descending Repair Chains, Table-Free Linear/Diagonal Girth Windows, Continuous Real-Weighted Full Diagonal, and Sharp Layered-Power Pullback

General sovereign `DATG.Core` engine built directly on `DATG.Core.DegeneratePeeling` (zero
conjecture-specific specialization, zero `MeasureTheory`, zero finite lookup tables):

1. **Elementary Finite-Sum Independent Product Sampling Engine:**
   - Exact finite-sum product law `prodProb Y p S` and expectation `prodExpect Y p f` over
     `Y.powerset`, with partition-of-unity (`sum_prodProb_eq_one`), linearity, indicator laws,
     disjoint-support independence factorization (`prodExpect_mul_of_depends_disjoint`), and
     deterministic witness extraction (`exists_subset_lt_prodExpect`, `exists_subset_le_prodExpect`).
2. **Deterministic `min_≺` Descending Repair-Chain Cost Bounds:**
   - Unified `chainUnits` / `chainSize` construction over any peeling order `e : Fin Y.card ≃ Y`
     achieving exact expected repair-chain multiplier `M = max(2, 1 / (1 - p_miss))` with zero
     overlap ambiguity.
   - Master unweighted Bernoulli repair-sampling theorem (`unweighted_repair_sampling_bound`,
     covering both direct `A`-sampling and 2-layer step-back `C`-sampling, plus `T_0 = 2D - E`
     stop-cost lemma `unweighted_stop_T0_bound`).
   - Master continuous real-weighted Poisson-hazard repair-sampling theorem
     (`realWeighted_repair_sampling_bound`, 100% `w_max`-independent, zero vertex cloning,
     with exact rational Taylor lower bounds on `Real.exp`).
3. **100%-Table-Free Unweighted Linear & Diagonal Girth Windows:**
   - `girth_threeFourths_linear_window` (`q ≥ 70`, `4 * d ≤ 3 * q`, `1 ≤ d`)
   - `girth_fiveSixths_linear_window` (`q ≥ 74`, `6 * d ≤ 5 * q`, `1 ≤ d`)
   - `girth_diagonal_window` (`q ≥ 83`, `1 ≤ d ≤ q`)
   - `girth_unit_record_ball_window` (`q ≥ 89`, `1 ≤ d ≤ q + 3`): extracts a strongly-connected
     unit-record trap `T ⊆ L_{j-1}(o)` with `|T| ∈ [q + 1, d]`, `outBoundary G T = L_j(o)`, and
     `|outBoundary G T| = d - 1` at every first failure `j ≤ ⌈q/2⌉ + 1`.
4. **100%-Table-Free Continuous Real-Weighted Full Diagonal (`w v ≥ 1`, Unbounded `w_max`):**
   - `realWeighted_threeFourths_girth_bound` (`q ≥ 151`, `4 * δ ≤ 3 * q`)
   - `realWeighted_fiveSixths_girth_bound` (`q ≥ 162`, `6 * δ ≤ 5 * q`)
   - `realWeighted_diagonal_girth_bound` (`q ≥ 185`, `0 < δ ≤ q`): pointwise half-radius
     `j * δ ≤ w(H_j(o))` (`1 ≤ j ≤ ⌈q/2⌉`) and second-moment order
     `q * δ + (∑ v, (w v)^2) / W ≤ W`.
5. **Sharp Layered-Power Ball Pullback:**
   - `layered_power_sharp_ball_bound_diagonal` (`s = q / t ≥ 83`, `|V| ≤ s^2`) and
     `layered_power_sharp_ball_bound_fiveSixths` (`s = q / t ≥ 74`, `6 * (|V| - 1) ≤ 5 * s^2`):
     `∃ v, |H_t(v)| ≤ (|V| - 1) / s`.
-/

namespace DATG.Core.RepairSampling

open Finset
open scoped BigOperators Classical
open DATG.Core.Coverage DATG.Core.GaloisResidual DATG.Core.LayeredGirth DATG.Core.DegeneratePeeling

/-! ## Section 1: Elementary Finite-Sum Independent Product Sampling Engine -/

section ProductSampling

variable {V : Type*}

/-- Independent product probability of sampling exact subset `S ⊆ Y` with marginals `p : V → ℝ`. -/
noncomputable def prodProb (Y : Finset V) (p : V → ℝ) (S : Finset V) : ℝ :=
  (∏ y ∈ S, p y) * (∏ y ∈ Y \ S, (1 - p y))

/-- Expectation of `f : Finset V → ℝ` under independent product sampling on `Y`. -/
noncomputable def prodExpect (Y : Finset V) (p : V → ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ S ∈ Y.powerset, prodProb Y p S * f S

lemma prodProb_nonneg {Y S : Finset V} {p : V → ℝ}
    (hp : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1) (hSY : S ⊆ Y) :
    0 ≤ prodProb Y p S := by
  unfold prodProb
  apply mul_nonneg
  · exact Finset.prod_nonneg fun y hy => (hp y (hSY hy)).1
  · exact Finset.prod_nonneg fun y hy => sub_nonneg.2 (hp y (Finset.sdiff_subset hy)).2

lemma prodProb_insert_notMem {Y S : Finset V} {a : V} {p : V → ℝ}
    (ha : a ∉ Y) (hSY : S ⊆ Y) :
    prodProb (insert a Y) p S = (1 - p a) * prodProb Y p S := by
  unfold prodProb
  have haS : a ∉ S := fun h => ha (hSY h)
  have hsdiff : insert a Y \ S = insert a (Y \ S) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxY, hxS⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxY, hxS⟩
    · rintro (rfl | ⟨hxY, hxS⟩)
      · exact ⟨Or.inl rfl, haS⟩
      · exact ⟨Or.inr hxY, hxS⟩
  have hanot : a ∉ Y \ S := fun h => ha (Finset.sdiff_subset h)
  rw [hsdiff, Finset.prod_insert hanot]
  ring

lemma prodProb_insert_mem {Y S : Finset V} {a : V} {p : V → ℝ}
    (ha : a ∉ Y) (hSY : S ⊆ Y) :
    prodProb (insert a Y) p (insert a S) = p a * prodProb Y p S := by
  unfold prodProb
  have haS : a ∉ S := fun h => ha (hSY h)
  have hsdiff : insert a Y \ insert a S = Y \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxY, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨hxY, fun hxS => hnot (Or.inr hxS)⟩
    · rintro ⟨hxY, hxS⟩
      refine ⟨Or.inr hxY, ?_⟩
      rintro (rfl | h)
      · exact ha hxY
      · exact hxS h
  rw [hsdiff, Finset.prod_insert haS]
  ring

lemma prodExpect_empty (p : V → ℝ) (f : Finset V → ℝ) :
    prodExpect (∅ : Finset V) p f = f ∅ := by
  simp [prodExpect, prodProb]

lemma prodExpect_insert {Y : Finset V} {a : V} (ha : a ∉ Y) (p : V → ℝ) (f : Finset V → ℝ) :
    prodExpect (insert a Y) p f =
      (1 - p a) * prodExpect Y p f + p a * prodExpect Y p (fun S => f (insert a S)) := by
  unfold prodExpect
  rw [Finset.powerset_insert]
  have hdisj : Disjoint Y.powerset (Y.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.1 hS2 with ⟨T, _, rfl⟩
    have haSub : a ∈ Y := Finset.mem_powerset.1 hS1 (Finset.mem_insert_self a T)
    exact ha haSub
  rw [Finset.sum_union hdisj]
  have h1 : ∑ S ∈ Y.powerset, prodProb (insert a Y) p S * f S =
      (1 - p a) * ∑ S ∈ Y.powerset, prodProb Y p S * f S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [prodProb_insert_notMem ha (Finset.mem_powerset.1 hS)]
    ring
  have hinj : Set.InjOn (insert a) (Y.powerset : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.1 hS₁ h)
    have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.1 hS₂ h)
    ext x
    have hx := Finset.ext_iff.1 hEq x
    simp only [Finset.mem_insert] at hx
    by_cases hxa : x = a
    · subst hxa; simp [ha1, ha2]
    · simpa [hxa] using hx
  have h2 : ∑ S ∈ Y.powerset.image (insert a), prodProb (insert a Y) p S * f S =
      p a * ∑ S ∈ Y.powerset, prodProb Y p S * f (insert a S) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [prodProb_insert_mem ha (Finset.mem_powerset.1 hS)]
    ring
  rw [h1, h2]

/-- Partition of unity for independent product sampling: `∑ S ⊆ Y, prodProb Y p S = 1`. -/
theorem sum_prodProb_eq_one (Y : Finset V) (p : V → ℝ) :
    ∑ S ∈ Y.powerset, prodProb Y p S = 1 := by
  have h : prodExpect Y p (fun _ => (1 : ℝ)) = 1 := by
    induction Y using Finset.induction_on with
    | empty => simp [prodExpect_empty]
    | insert a Y ha ih =>
      rw [prodExpect_insert ha, ih]
      ring
  simpa [prodExpect] using h

lemma prodExpect_const (Y : Finset V) (p : V → ℝ) (c : ℝ) :
    prodExpect Y p (fun _ => c) = c := by
  unfold prodExpect
  rw [← Finset.sum_mul, sum_prodProb_eq_one, one_mul]

lemma prodExpect_add (Y : Finset V) (p : V → ℝ) (f g : Finset V → ℝ) :
    prodExpect Y p (fun S => f S + g S) = prodExpect Y p f + prodExpect Y p g := by
  unfold prodExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma prodExpect_const_mul (Y : Finset V) (p : V → ℝ) (c : ℝ) (f : Finset V → ℝ) :
    prodExpect Y p (fun S => c * f S) = c * prodExpect Y p f := by
  unfold prodExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma prodExpect_sum {ι : Type*} (I : Finset ι) (Y : Finset V) (p : V → ℝ)
    (f : ι → Finset V → ℝ) :
    prodExpect Y p (fun S => ∑ i ∈ I, f i S) = ∑ i ∈ I, prodExpect Y p (f i) := by
  unfold prodExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma prodExpect_congr {Y : Finset V} {p : V → ℝ} {f g : Finset V → ℝ}
    (hfg : ∀ S ⊆ Y, f S = g S) :
    prodExpect Y p f = prodExpect Y p g := by
  unfold prodExpect
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [hfg S (Finset.mem_powerset.1 hS)]

lemma prodExpect_mono {Y : Finset V} {p : V → ℝ}
    (hp : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1) {f g : Finset V → ℝ}
    (hfg : ∀ S ⊆ Y, f S ≤ g S) :
    prodExpect Y p f ≤ prodExpect Y p g := by
  unfold prodExpect
  refine Finset.sum_le_sum fun S hS => ?_
  exact mul_le_mul_of_nonneg_left (hfg S (Finset.mem_powerset.1 hS))
    (prodProb_nonneg hp (Finset.mem_powerset.1 hS))

/-- Indicator expectation: `E[1_{y ∈ S}] = p y` for every `y ∈ Y`. -/
theorem prodExpect_indicator_mem {Y : Finset V} {y : V} (hy : y ∈ Y) (p : V → ℝ) :
    prodExpect Y p (fun S => if y ∈ S then (1 : ℝ) else 0) = p y := by
  have hY : insert y (Y.erase y) = Y := Finset.insert_erase hy
  rw [← hY, prodExpect_insert (Finset.notMem_erase y Y)]
  have h1 : prodExpect (Y.erase y) p (fun S => if y ∈ S then (1 : ℝ) else 0) = 0 := by
    rw [prodExpect_congr (g := fun _ => (0 : ℝ)) (fun S hS => by
      have hnot : y ∉ S := fun h => (Finset.notMem_erase y Y) (hS h)
      simp [hnot]), prodExpect_const]
  have h2 : prodExpect (Y.erase y) p (fun S => if y ∈ insert y S then (1 : ℝ) else 0) = 1 := by
    simp [prodExpect_const]
  rw [h1, h2]
  ring

/-- Subset-avoidance expectation: `E[1_{S ∩ T = ∅}] = ∏ y ∈ T, (1 - p y)` for `T ⊆ Y`. -/
theorem prodExpect_indicator_disjoint {Y T : Finset V} (hTY : T ⊆ Y) (p : V → ℝ) :
    prodExpect Y p (fun S => if Disjoint S T then (1 : ℝ) else 0) = ∏ y ∈ T, (1 - p y) := by
  induction Y using Finset.induction_on generalizing T with
  | empty =>
    have hT0 : T = ∅ := Finset.subset_empty.1 hTY
    subst hT0
    simp [prodExpect_empty]
  | insert a Y ha ih =>
    rw [prodExpect_insert ha]
    by_cases haT : a ∈ T
    · let T' := T.erase a
      have hT'Y : T' ⊆ Y := by
        intro x hx
        rcases Finset.mem_erase.1 hx with ⟨hxa, hxT⟩
        exact (Finset.mem_insert.1 (hTY hxT)).resolve_left hxa
      have h1 : prodExpect Y p (fun S => if Disjoint S T then (1 : ℝ) else 0) =
          prodExpect Y p (fun S => if Disjoint S T' then (1 : ℝ) else 0) := by
        refine prodExpect_congr fun S hS => ?_
        have haS : a ∉ S := fun h => ha (hS h)
        have hiff : Disjoint S T ↔ Disjoint S T' := by
          simp only [Finset.disjoint_left, T', Finset.mem_erase]
          constructor
          · intro h x hxS hxT'; exact h hxS hxT'.2
          · intro h x hxS hxT
            exact h hxS ⟨fun hxa => haS (hxa ▸ hxS), hxT⟩
        simp [hiff]
      have h2 : prodExpect Y p (fun S => if Disjoint (insert a S) T then (1 : ℝ) else 0) = 0 := by
        rw [prodExpect_congr (g := fun _ => (0 : ℝ)) (fun S _ => by
          have hnd : ¬ Disjoint (insert a S) T := fun h =>
            Finset.disjoint_left.1 h (Finset.mem_insert_self a S) haT
          simp [hnd]), prodExpect_const]
      rw [h1, ih hT'Y, h2, mul_zero, add_zero]
      have hprod : ∏ y ∈ T, (1 - p y) = (1 - p a) * ∏ y ∈ T', (1 - p y) :=
        (Finset.mul_prod_erase T (fun y => 1 - p y) haT).symm
      rw [hprod]
    · have hTY' : T ⊆ Y := by
        intro x hx
        exact (Finset.mem_insert.1 (hTY hx)).resolve_left (fun hxa => haT (hxa ▸ hx))
      have h2 : prodExpect Y p (fun S => if Disjoint (insert a S) T then (1 : ℝ) else 0) =
          prodExpect Y p (fun S => if Disjoint S T then (1 : ℝ) else 0) := by
        refine prodExpect_congr fun S _ => ?_
        have hiff : Disjoint (insert a S) T ↔ Disjoint S T := by
          simp [Finset.disjoint_insert_left, haT]
        simp [hiff]
      rw [h2, ih hTY']
      ring

/-- **Disjoint-Support Factorization Law:**
If `f` depends only on `S ∩ Y₁`, `g` depends only on `S ∩ Y₂`, and `Y₁, Y₂ ⊆ Y` are disjoint,
then `E[f * g] = E[f] * E[g]`. -/
theorem prodExpect_mul_of_depends_disjoint {Y Y₁ Y₂ : Finset V}
    (hY₁ : Y₁ ⊆ Y) (hY₂ : Y₂ ⊆ Y) (hdisj : Disjoint Y₁ Y₂)
    (p : V → ℝ) {f g : Finset V → ℝ}
    (hf : ∀ S ⊆ Y, f S = f (S ∩ Y₁)) (hg : ∀ S ⊆ Y, g S = g (S ∩ Y₂)) :
    prodExpect Y p (fun S => f S * g S) = prodExpect Y p f * prodExpect Y p g := by
  induction Y using Finset.induction_on generalizing Y₁ Y₂ f g with
  | empty =>
    simp [prodExpect_empty]
  | insert a Y ha ih =>
    let Y₁' := Y₁.erase a
    let Y₂' := Y₂.erase a
    have hY₁' : Y₁' ⊆ Y := fun x hx =>
      (Finset.mem_insert.1 (hY₁ (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
    have hY₂' : Y₂' ⊆ Y := fun x hx =>
      (Finset.mem_insert.1 (hY₂ (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
    have hdisj' : Disjoint Y₁' Y₂' := hdisj.mono (Finset.erase_subset a Y₁) (Finset.erase_subset a Y₂)
    have hsub_ins : ∀ S ⊆ Y, S ⊆ insert a Y := fun S hS => hS.trans (Finset.subset_insert a Y)
    have hsub_ins2 : ∀ S ⊆ Y, insert a S ⊆ insert a Y := fun S hS => Finset.insert_subset_insert a hS
    have hinter_not : ∀ (S Z : Finset V), S ⊆ Y → S ∩ Z = S ∩ Z.erase a := by
      intro S Z hS
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hxS, hxZ⟩; exact ⟨hxS, by rintro rfl; exact ha (hS hxS), hxZ⟩
      · rintro ⟨hxS, _, hxZ⟩; exact ⟨hxS, hxZ⟩
    have hf0 : ∀ S ⊆ Y, f S = f (S ∩ Y₁') := fun S hS => by
      rw [hf S (hsub_ins S hS), hinter_not S Y₁ hS]
    have hg0 : ∀ S ⊆ Y, g S = g (S ∩ Y₂') := fun S hS => by
      rw [hg S (hsub_ins S hS), hinter_not S Y₂ hS]
    have hf1 : ∀ S ⊆ Y, f (insert a S) = f (insert a (S ∩ Y₁')) := fun S hS => by
      by_cases ha1 : a ∈ Y₁
      · have hEq : insert a S ∩ Y₁ = insert a (S ∩ Y₁') := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Y₁', Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hxS, hx1⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, fun hxa => ha (hS (hxa ▸ hxS)), hx1⟩
          · rintro (rfl | ⟨hxS, _, hx1⟩)
            · exact ⟨Or.inl rfl, ha1⟩
            · exact ⟨Or.inr hxS, hx1⟩
        rw [hf (insert a S) (hsub_ins2 S hS), hEq,
          hf (insert a (S ∩ Y₁')) (hsub_ins2 (S ∩ Y₁') (Finset.inter_subset_left.trans hS)),
          show insert a (S ∩ Y₁') ∩ Y₁ = insert a (S ∩ Y₁') by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Y₁', Finset.mem_erase]
            constructor
            · rintro ⟨hx, _⟩; exact hx
            · rintro (rfl | ⟨hxS, _, hx1⟩)
              · exact ⟨Or.inl rfl, ha1⟩
              · exact ⟨Or.inr ⟨hxS, fun hxa => ha (hS (hxa ▸ hxS)), hx1⟩, hx1⟩]
      · have hEq : insert a S ∩ Y₁ = S ∩ Y₁' := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Y₁', Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hxS, hx1⟩
            · exact absurd hx1 ha1
            · exact ⟨hxS, fun hxa : x = a => ha1 (hxa ▸ hx1), hx1⟩
          · rintro ⟨hxS, _, hx1⟩
            exact ⟨Or.inr hxS, hx1⟩
        have hEq2 : insert a (S ∩ Y₁') ∩ Y₁ = S ∩ Y₁' := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Y₁', Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hxS, _, hx1⟩, hx1'⟩
            · exact absurd hx1' ha1
            · exact ⟨hxS, fun hxa : x = a => ha1 (hxa ▸ hx1), hx1⟩
          · rintro ⟨hxS, hne, hx1⟩
            exact ⟨Or.inr ⟨hxS, hne, hx1⟩, hx1⟩
        rw [hf (insert a S) (hsub_ins2 S hS), hEq,
          hf (insert a (S ∩ Y₁')) (hsub_ins2 (S ∩ Y₁') (Finset.inter_subset_left.trans hS)), hEq2]
    have hg1 : ∀ S ⊆ Y, g (insert a S) = g (insert a (S ∩ Y₂')) := fun S hS => by
      by_cases ha2 : a ∈ Y₂
      · have hEq : insert a S ∩ Y₂ = insert a (S ∩ Y₂') := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Y₂', Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hxS, hx2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, fun hxa => ha (hS (hxa ▸ hxS)), hx2⟩
          · rintro (rfl | ⟨hxS, _, hx2⟩)
            · exact ⟨Or.inl rfl, ha2⟩
            · exact ⟨Or.inr hxS, hx2⟩
        rw [hg (insert a S) (hsub_ins2 S hS), hEq,
          hg (insert a (S ∩ Y₂')) (hsub_ins2 (S ∩ Y₂') (Finset.inter_subset_left.trans hS)),
          show insert a (S ∩ Y₂') ∩ Y₂ = insert a (S ∩ Y₂') by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Y₂', Finset.mem_erase]
            constructor
            · rintro ⟨hx, _⟩; exact hx
            · rintro (rfl | ⟨hxS, _, hx2⟩)
              · exact ⟨Or.inl rfl, ha2⟩
              · exact ⟨Or.inr ⟨hxS, fun hxa => ha (hS (hxa ▸ hxS)), hx2⟩, hx2⟩]
      · have hEq : insert a S ∩ Y₂ = S ∩ Y₂' := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Y₂', Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hxS, hx2⟩
            · exact absurd hx2 ha2
            · exact ⟨hxS, fun hxa : x = a => ha2 (hxa ▸ hx2), hx2⟩
          · rintro ⟨hxS, _, hx2⟩
            exact ⟨Or.inr hxS, hx2⟩
        have hEq2 : insert a (S ∩ Y₂') ∩ Y₂ = S ∩ Y₂' := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Y₂', Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hxS, _, hx2⟩, hx2'⟩
            · exact absurd hx2' ha2
            · exact ⟨hxS, fun hxa : x = a => ha2 (hxa ▸ hx2), hx2⟩
          · rintro ⟨hxS, hne, hx2⟩
            exact ⟨Or.inr ⟨hxS, hne, hx2⟩, hx2⟩
        rw [hg (insert a S) (hsub_ins2 S hS), hEq,
          hg (insert a (S ∩ Y₂')) (hsub_ins2 (S ∩ Y₂') (Finset.inter_subset_left.trans hS)), hEq2]
    rw [prodExpect_insert ha, prodExpect_insert ha, prodExpect_insert ha]
    rw [ih hY₁' hY₂' hdisj' hf0 hg0, ih hY₁' hY₂' hdisj' hf1 hg1]
    by_cases ha1 : a ∈ Y₁
    · have ha2 : a ∉ Y₂ := Finset.disjoint_left.1 hdisj ha1
      have hg_same : prodExpect Y p (fun S => g (insert a S)) = prodExpect Y p g := by
        refine prodExpect_congr fun S hS => ?_
        rw [hg (insert a S) (hsub_ins2 S hS), hg S (hsub_ins S hS)]
        congr 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxS, hx2⟩
          · exact absurd hx2 ha2
          · exact ⟨hxS, hx2⟩
        · rintro ⟨hxS, hx2⟩; exact ⟨Or.inr hxS, hx2⟩
      rw [hg_same]
      ring
    · have hf_same : prodExpect Y p (fun S => f (insert a S)) = prodExpect Y p f := by
        refine prodExpect_congr fun S hS => ?_
        rw [hf (insert a S) (hsub_ins2 S hS), hf S (hsub_ins S hS)]
        congr 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxS, hx1⟩
          · exact absurd hx1 ha1
          · exact ⟨hxS, hx1⟩
        · rintro ⟨hxS, hx1⟩; exact ⟨Or.inr hxS, hx1⟩
      rw [hf_same]
      ring

/-- Deterministic witness extraction (strict): if `E[f] < C`, some `S ⊆ Y` satisfies `f S < C`. -/
theorem exists_subset_lt_prodExpect {Y : Finset V} {p : V → ℝ}
    (hp : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1) {f : Finset V → ℝ} {C : ℝ}
    (hE : prodExpect Y p f < C) :
    ∃ S ⊆ Y, f S < C := by
  by_contra hno
  push Not at hno
  have hle : C ≤ prodExpect Y p f := by
    rw [← prodExpect_const Y p C]
    exact prodExpect_mono hp hno
  linarith

/-- Deterministic witness extraction (nonstrict): some `S ⊆ Y` satisfies `f S ≤ E[f]`. -/
theorem exists_subset_le_prodExpect {Y : Finset V} {p : V → ℝ}
    (hp : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1) (f : Finset V → ℝ) :
    ∃ S ⊆ Y, f S ≤ prodExpect Y p f := by
  by_contra hno
  push Not at hno
  have hlt : prodExpect Y p f < prodExpect Y p f := by
    have hsum_gt : ∑ S ∈ Y.powerset, prodProb Y p S * prodExpect Y p f <
        ∑ S ∈ Y.powerset, prodProb Y p S * f S := by
      have hex_pos : ∃ S₀ ∈ Y.powerset, 0 < prodProb Y p S₀ := by
        by_contra h0
        push Not at h0
        have hle0 : ∑ S ∈ Y.powerset, prodProb Y p S ≤ 0 :=
          Finset.sum_nonpos fun S hS => h0 S hS
        rw [sum_prodProb_eq_one] at hle0
        linarith
      rcases hex_pos with ⟨S₀, hS₀, hpos⟩
      refine Finset.sum_lt_sum (fun S hS =>
        mul_le_mul_of_nonneg_left (le_of_lt (hno S (Finset.mem_powerset.1 hS)))
          (prodProb_nonneg hp (Finset.mem_powerset.1 hS)))
        ⟨S₀, hS₀, mul_lt_mul_of_pos_left (hno S₀ (Finset.mem_powerset.1 hS₀)) hpos⟩
    have hconst : ∑ S ∈ Y.powerset, prodProb Y p S * prodExpect Y p f = prodExpect Y p f := by
      rw [← Finset.sum_mul, sum_prodProb_eq_one, one_mul]
    rw [hconst] at hsum_gt
    exact hsum_gt
  exact lt_irrefl _ hlt

end ProductSampling

/-! ## Section 2: Elementary Analytic Monotonicity, Taylor Bounds, and Quadratic Corner Helpers -/

section AnalyticHelpers

/-- Discrete Bernoulli peak bound: for `t ≥ 2`, `u = (t - 1) / t`, and any `k ≥ 1`,
`(k - 1) * u ^ k ≤ (t - 1) * u ^ t`. -/
theorem bernoulli_peak_le {t : ℕ} (ht : 2 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) - 1) * (((t : ℝ) - 1) / (t : ℝ)) ^ k ≤
      ((t : ℝ) - 1) * (((t : ℝ) - 1) / (t : ℝ)) ^ t := by
  set u : ℝ := ((t : ℝ) - 1) / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) (le_of_lt ht_pos)
  have hstep_up : ∀ m : ℕ, 1 ≤ m → m < t →
      ((m : ℝ) - 1) * u ^ m ≤ (m : ℝ) * u ^ (m + 1) := by
    intro m _ hmt
    have hmt_r : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_of_lt hmt)
    have hlin : ((m : ℝ) - 1) ≤ (m : ℝ) * u := by
      dsimp only [u]
      rw [mul_div_assoc', le_div_iff₀ ht_pos]
      nlinarith
    have hpow : u ^ (m + 1) = u * u ^ m := pow_succ' u m
    rw [hpow]
    have := mul_le_mul_of_nonneg_right hlin (pow_nonneg hu_nn m)
    linarith
  have hstep_dn : ∀ m : ℕ, t ≤ m →
      (m : ℝ) * u ^ (m + 1) ≤ ((m : ℝ) - 1) * u ^ m := by
    intro m htm
    have htm_r : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast htm
    have hlin : (m : ℝ) * u ≤ ((m : ℝ) - 1) := by
      dsimp only [u]
      rw [mul_div_assoc', div_le_iff₀ ht_pos]
      nlinarith
    have hpow : u ^ (m + 1) = u * u ^ m := pow_succ' u m
    rw [hpow]
    have := mul_le_mul_of_nonneg_right hlin (pow_nonneg hu_nn m)
    linarith
  rcases le_or_gt k t with hkt | htk
  · have hup : ∀ n : ℕ, k ≤ n → n ≤ t → ((k : ℝ) - 1) * u ^ k ≤ ((n : ℝ) - 1) * u ^ n := by
      intro n hkn
      induction n, hkn using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hkm ih =>
        intro hm1
        have h1 := ih (by omega)
        have h2 := hstep_up m (by omega) (by omega)
        push_cast
        linarith
    exact hup t hkt le_rfl
  · have hdn : ∀ n : ℕ, t ≤ n → ((n : ℝ) - 1) * u ^ n ≤ ((t : ℝ) - 1) * u ^ t := by
      intro n htn
      induction n, htn using Nat.le_induction with
      | base => exact le_rfl
      | succ m htm ih =>
        have h2 := hstep_dn m htm
        push_cast
        linarith
    exact hdn k (le_of_lt htk)

/-- Discrete Bernoulli tail monotonicity: for `2 ≤ t ≤ d₀ ≤ d`,
`(d - 1) * u ^ d ≤ (d₀ - 1) * u ^ d₀`. -/
theorem bernoulli_tail_le {t d₀ d : ℕ} (ht : 2 ≤ t) (htd : t ≤ d₀) (hd : d₀ ≤ d) :
    ((d : ℝ) - 1) * (((t : ℝ) - 1) / (t : ℝ)) ^ d ≤
      ((d₀ : ℝ) - 1) * (((t : ℝ) - 1) / (t : ℝ)) ^ d₀ := by
  set u : ℝ := ((t : ℝ) - 1) / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) (le_of_lt ht_pos)
  induction d, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ m hdm ih =>
    have htm_r : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans htd hdm)
    have hlin : (m : ℝ) * u ≤ ((m : ℝ) - 1) := by
      dsimp only [u]
      rw [mul_div_assoc', div_le_iff₀ ht_pos]
      nlinarith
    have hpow : u ^ (m + 1) = u * u ^ m := pow_succ' u m
    have hstep := mul_le_mul_of_nonneg_right hlin (pow_nonneg hu_nn m)
    push_cast
    rw [hpow]
    linarith

/-- Sharpened unweighted fixed-stop cost bound (`T_0 = 2 * D - E` when `D ≥ t + E - 1`):
for `t ≥ 2`, `1 ≤ k ≤ E`, `t + E ≤ D + 1`, `D + u ^ (E - k) * (D - k) ≤ 2 * D - E`. -/
theorem unweighted_stop_T0_bound {t E D k : ℕ} (ht : 2 ≤ t) (hk1 : 1 ≤ k) (hkE : k ≤ E)
    (hD : t + E ≤ D + 1) :
    (D : ℝ) + (((t : ℝ) - 1) / (t : ℝ)) ^ (E - k) * ((D : ℝ) - (k : ℝ)) ≤
      2 * (D : ℝ) - (E : ℝ) := by
  set u : ℝ := ((t : ℝ) - 1) / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) (le_of_lt ht_pos)
  suffices h : ∀ r : ℕ, r ≤ E - 1 →
      u ^ r * ((D : ℝ) - ((E - r : ℕ) : ℝ)) ≤ (D : ℝ) - (E : ℝ) by
    have hr := h (E - k) (by omega)
    have hEq : E - (E - k) = k := by omega
    rw [hEq] at hr
    linarith
  intro r hr
  induction r with
  | zero =>
    simp
  | succ m ih =>
    have hm_le : m ≤ E - 1 := by omega
    have hih := ih hm_le
    have hD_m : (t : ℝ) ≤ (D : ℝ) - ((E - (m + 1) : ℕ) : ℝ) := by
      have : t + (E - (m + 1)) ≤ D := by omega
      have hc : (t : ℝ) + ((E - (m + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast this
      linarith
    have hstep_lin : u * ((D : ℝ) - ((E - (m + 1) : ℕ) : ℝ)) ≤
        (D : ℝ) - ((E - m : ℕ) : ℝ) := by
      have hcast : ((E - m : ℕ) : ℝ) = ((E - (m + 1) : ℕ) : ℝ) + 1 := by
        have : E - m = E - (m + 1) + 1 := by omega
        exact_mod_cast this
      dsimp only [u]
      rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos, hcast]
      nlinarith
    have hpow : u ^ (m + 1) = u ^ m * u := pow_succ u m
    rw [hpow, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hstep_lin (pow_nonneg hu_nn m)) hih

/-- Elementary hazard bound: `1 - exp(-x) ≤ x`. -/
lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Elementary peak bound without calculus: for `0 < t`, `x * exp(-x / t) ≤ t * exp(-1)`. -/
lemma mul_exp_neg_div_le (x : ℝ) {t : ℝ} (ht : 0 < t) :
    x * Real.exp (-x / t) ≤ t * Real.exp (-1) := by
  have h1 := Real.add_one_le_exp (x / t - 1)
  have h2 : x / t ≤ Real.exp (x / t) * Real.exp (-1) := by
    have heq : Real.exp (x / t - 1) = Real.exp (x / t) * Real.exp (-1) := by
      rw [sub_eq_add_neg, Real.exp_add]
    linarith
  have hexp_pos : 0 < Real.exp (-x / t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h2 (mul_nonneg (le_of_lt ht) (le_of_lt hexp_pos))
  have hlhs : x / t * (t * Real.exp (-x / t)) = x * Real.exp (-x / t) := by
    field_simp [ne_of_gt ht]
  have hrhs : Real.exp (x / t) * Real.exp (-1) * (t * Real.exp (-x / t)) = t * Real.exp (-1) := by
    have hc : Real.exp (x / t) * Real.exp (-x / t) = 1 := by
      rw [← Real.exp_add]
      have h0 : x / t + -x / t = 0 := by ring
      rw [h0, Real.exp_zero]
    calc
      Real.exp (x / t) * Real.exp (-1) * (t * Real.exp (-x / t))
          = (Real.exp (x / t) * Real.exp (-x / t)) * (t * Real.exp (-1)) := by ring
      _ = t * Real.exp (-1) := by rw [hc, one_mul]
  linarith

/-- Elementary tail monotonicity without calculus: for `0 < t ≤ d₀ ≤ δ`,
`δ * exp(-δ / t) ≤ d₀ * exp(-d₀ / t)`. -/
lemma mul_exp_neg_div_antitone {t d₀ δ : ℝ} (ht : 0 < t) (htd : t ≤ d₀) (hd : d₀ ≤ δ) :
    δ * Real.exp (-δ / t) ≤ d₀ * Real.exp (-d₀ / t) := by
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le ht htd
  have h1 := Real.add_one_le_exp ((δ - d₀) / t)
  have hdiv : (δ - d₀) / d₀ ≤ (δ - d₀) / t :=
    div_le_div_of_nonneg_left (sub_nonneg.2 hd) ht htd
  have hratio : δ / d₀ ≤ Real.exp (δ / t) * Real.exp (-d₀ / t) := by
    have hsplit : δ / d₀ = (δ - d₀) / d₀ + 1 := by field_simp [ne_of_gt hd₀_pos]; ring
    have hexp : Real.exp ((δ - d₀) / t) = Real.exp (δ / t) * Real.exp (-d₀ / t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hexp_pos : 0 < Real.exp (-δ / t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hratio (mul_nonneg (le_of_lt hd₀_pos) (le_of_lt hexp_pos))
  have hlhs : δ / d₀ * (d₀ * Real.exp (-δ / t)) = δ * Real.exp (-δ / t) := by
    field_simp [ne_of_gt hd₀_pos]
  have hrhs : Real.exp (δ / t) * Real.exp (-d₀ / t) * (d₀ * Real.exp (-δ / t)) =
      d₀ * Real.exp (-d₀ / t) := by
    have hc : Real.exp (δ / t) * Real.exp (-δ / t) = 1 := by
      rw [← Real.exp_add]
      have h0 : δ / t + -δ / t = 0 := by ring
      rw [h0, Real.exp_zero]
    calc
      Real.exp (δ / t) * Real.exp (-d₀ / t) * (d₀ * Real.exp (-δ / t))
          = (Real.exp (δ / t) * Real.exp (-δ / t)) * (d₀ * Real.exp (-d₀ / t)) := by ring
      _ = d₀ * Real.exp (-d₀ / t) := by rw [hc, one_mul]
  linarith

/-- Exact rational Taylor upper bound on `Real.exp (-x)` for `0 ≤ x`:
if `0 < c` and `c ≤ ∑_{k=0}^n x^k / k!`, then `Real.exp (-x) ≤ c⁻¹`. -/
lemma exp_neg_le_inv_taylor {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (n : ℕ)
    (htaylor : c ≤ ∑ k ∈ Finset.range (n + 1), x ^ k / (Nat.factorial k : ℝ)) :
    Real.exp (-x) ≤ c⁻¹ := by
  have hexp_ge : c ≤ Real.exp x := le_trans htaylor (Real.sum_le_exp_of_nonneg hx (n + 1))
  rw [Real.exp_neg]
  exact inv_anti₀ hc hexp_ge

/-- Quadratic positivity from cutoff value, slope, and nonnegative leading coefficient. -/
lemma quad_pos_of_corners {A B C q₀ q : ℝ} (hq : q₀ ≤ q) (hA : 0 ≤ A)
    (hd1 : 0 ≤ 2 * A * q₀ + B) (h0 : 0 < A * q₀ ^ 2 + B * q₀ + C) :
    0 < A * q ^ 2 + B * q + C := by
  have hid : A * q ^ 2 + B * q + C =
      (A * q₀ ^ 2 + B * q₀ + C) + (2 * A * q₀ + B) * (q - q₀) + A * (q - q₀) ^ 2 := by ring
  nlinarith [sq_nonneg (q - q₀)]

/-- Concave quadratic positivity on `[a, b]` from strict positivity at endpoints `a` and `b`. -/
lemma concave_quad_pos_of_endpoints {c2 c1 c0 a b d : ℝ} (hc2 : c2 ≤ 0) (hab : a < b)
    (hda : a ≤ d) (hdb : d ≤ b)
    (ha : 0 < c2 * a ^ 2 + c1 * a + c0) (hb : 0 < c2 * b ^ 2 + c1 * b + c0) :
    0 < c2 * d ^ 2 + c1 * d + c0 := by
  have hid : (b - a) * (c2 * d ^ 2 + c1 * d + c0) =
      (b - d) * (c2 * a ^ 2 + c1 * a + c0) + (d - a) * (c2 * b ^ 2 + c1 * b + c0) +
        (-c2) * (b - a) * (d - a) * (b - d) := by ring
  have h3 : 0 ≤ (-c2) * (b - a) * (d - a) * (b - d) := by
    have hprod : 0 ≤ (d - a) * (b - d) := mul_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ (-c2) * (b - a) := mul_nonneg (by linarith) (by linarith)
    have hmul := mul_nonneg hc hprod
    linarith
  have hstrict : 0 < (b - d) * (c2 * a ^ 2 + c1 * a + c0) + (d - a) * (c2 * b ^ 2 + c1 * b + c0) := by
    by_cases hda' : a < d
    · have h1 : 0 ≤ (b - d) * (c2 * a ^ 2 + c1 * a + c0) := mul_nonneg (by linarith) (le_of_lt ha)
      have h2 : 0 < (d - a) * (c2 * b ^ 2 + c1 * b + c0) := mul_pos (by linarith) hb
      linarith
    · have hdeq : d = a := le_antisymm (not_lt.1 hda') hda
      subst hdeq
      have h1 : 0 < (b - d) * (c2 * d ^ 2 + c1 * d + c0) := mul_pos (by linarith) ha
      linarith
  nlinarith

/-- Affine strict upper bound on `[x₀, x₁]` from both endpoints. -/
lemma affine_lt_of_endpoints {A B C x₀ x₁ x : ℝ} (hx0 : x₀ ≤ x) (hx1 : x ≤ x₁)
    (h0 : A * x₀ + B < C) (h1 : A * x₁ + B < C) :
    A * x + B < C := by
  by_cases hA : 0 ≤ A <;> nlinarith

/-- Convex piecewise-affine strict upper bound `A * x + B + W * max 0 (x - θ) < C` on `[x₀, x₁]`
(`0 ≤ W`) from both endpoints. -/
lemma max_affine_lt_of_endpoints {A B W θ C x₀ x₁ x : ℝ} (hW : 0 ≤ W)
    (hx0 : x₀ ≤ x) (hx1 : x ≤ x₁)
    (h0 : A * x₀ + B + W * max 0 (x₀ - θ) < C)
    (h1 : A * x₁ + B + W * max 0 (x₁ - θ) < C) :
    A * x + B + W * max 0 (x - θ) < C := by
  by_cases hxθ : x ≤ θ
  · have hm : max 0 (x - θ) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    have h0' : A * x₀ + B < C := by
      have : 0 ≤ W * max 0 (x₀ - θ) := mul_nonneg hW (le_max_left _ _)
      linarith
    have h1' : A * x₁ + B < C := by
      have : 0 ≤ W * max 0 (x₁ - θ) := mul_nonneg hW (le_max_left _ _)
      linarith
    exact affine_lt_of_endpoints hx0 hx1 h0' h1'
  · have hm : max 0 (x - θ) = x - θ := max_eq_right (by linarith)
    rw [hm]
    have h0' : (A + W) * x₀ + (B - W * θ) < C := by
      have : W * (x₀ - θ) ≤ W * max 0 (x₀ - θ) := mul_le_mul_of_nonneg_left (le_max_right _ _) hW
      linarith
    have h1' : (A + W) * x₁ + (B - W * θ) < C := by
      have : W * (x₁ - θ) ≤ W * max 0 (x₁ - θ) := mul_le_mul_of_nonneg_left (le_max_right _ _) hW
      linarith
    have h := affine_lt_of_endpoints hx0 hx1 h0' h1'
    linarith

end AnalyticHelpers

/-! ## Section 3: Deterministic `min_≺` Descending Repair-Chain Engine -/

section RepairChains

variable {V : Type u} [Fintype V]

/-- Earlier out-neighbor indices of `e i` inside the ordered layer `(Y, e)`. -/
noncomputable def earlierNb (G : Digraph V) (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y})
    (i : Fin Y.card) : Finset (Fin Y.card) :=
  Finset.univ.filter fun j : Fin Y.card => j < i ∧ G.adj (e i).1 (e j).1

omit [Fintype V] in
lemma mem_earlierNb {G : Digraph V} {Y : Finset V} {e : Fin Y.card ≃ {y : V // y ∈ Y}}
    {i j : Fin Y.card} :
    j ∈ earlierNb G Y e i ↔ j < i ∧ G.adj (e i).1 (e j).1 := by
  simp [earlierNb]

lemma image_earlierNb_eq (G : Digraph V) (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y})
    (i : Fin Y.card) :
    (earlierNb G Y e i).image (fun j => (e j).1) = G.outN {(e i).1} ∩ earlierSet Y e i := by
  ext z
  simp only [Finset.mem_image, mem_earlierNb, Finset.mem_inter, Digraph.mem_outN,
    Finset.mem_singleton, exists_eq_left, mem_earlierSet]
  constructor
  · rintro ⟨j, ⟨hji, hadj⟩, rfl⟩
    exact ⟨hadj, j, hji, rfl⟩
  · rintro ⟨hadj, j, hji, rfl⟩
    exact ⟨j, ⟨hji, hadj⟩, rfl⟩

/-- **Deterministic `min_≺` Repair-Chain Unit Counter:**
Given an ordering `e` on `Y`, fixed set `P_fix`, and sample `S ⊆ Y`, recursively counts the
multiplicity of `+D` repair blocks deposited at vertex `v ∈ P_fix ∪ Y` along the
deterministic `min_≺` miss chain starting from index `i`. -/
noncomputable def chainUnits (G : Digraph V) (P_fix Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) (S : Finset V) (v : V) : ℕ :=
  if hfix : (G.outN {(e i).1} ∩ P_fix).Nonempty then
    (if v = (e i).1 then 1 else 0) + (if v = hfix.choose then 1 else 0)
  else if hne : (earlierNb G Y e i).Nonempty then
    let T := earlierNb G Y e i
    let E := T.image (fun j => (e j).1)
    if Disjoint S E then
      let j₀ := T.min' hne
      have _hdec : j₀.val < i.val := (mem_earlierNb.1 (Finset.min'_mem T hne)).1
      (if v = (e i).1 then 1 else 0) + chainUnits G P_fix Y e j₀ S v
    else
      if v = (e i).1 then 1 else 0
  else
    if v = (e i).1 then 1 else 0
termination_by i.val

/-- Total unit count `∑ v ∈ P_fix ∪ Y, chainUnits ... v` of a repair chain starting at `i`. -/
noncomputable def chainSize (G : Digraph V) (P_fix Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) (S : Finset V) : ℝ :=
  ∑ v ∈ P_fix ∪ Y, (chainUnits G P_fix Y e i S v : ℝ)

lemma chainUnits_self_pos (G : Digraph V) (P_fix Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) (S : Finset V) :
    1 ≤ chainUnits G P_fix Y e i S (e i).1 := by
  rw [chainUnits]
  by_cases hfix : (G.outN {(e i).1} ∩ P_fix).Nonempty
  · simp only [hfix, ↓reduceDIte, ↓reduceIte]; omega
  · simp only [hfix, ↓reduceDIte]
    by_cases hne : (earlierNb G Y e i).Nonempty
    · simp only [hne, ↓reduceDIte]
      by_cases hdisj : Disjoint S ((earlierNb G Y e i).image (fun j => (e j).1))
      · simp only [hdisj, ↓reduceIte]; omega
      · simp only [hdisj, ↓reduceIte]; exact le_rfl
    · simp only [hne, ↓reduceDIte, ↓reduceIte]; exact le_rfl

lemma chainUnits_support (G : Digraph V) (P_fix Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) (S : Finset V) {v : V}
    (hv : 0 < chainUnits G P_fix Y e i S v) :
    v ∈ P_fix ∪ Y := by
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rw [chainUnits] at hv
    by_cases hfix : (G.outN {(e i).1} ∩ P_fix).Nonempty
    · simp only [hfix, ↓reduceDIte] at hv
      by_cases hv1 : v = (e i).1
      · rw [hv1]; exact Finset.mem_union_right _ (e i).2
      · by_cases hv2 : v = hfix.choose
        · rw [hv2]; exact Finset.mem_union_left _ (Finset.mem_inter.1 hfix.choose_spec).2
        · simp only [hv1, hv2, ↓reduceIte, add_zero, lt_self_iff_false] at hv
    · simp only [hfix, ↓reduceDIte] at hv
      by_cases hne : (earlierNb G Y e i).Nonempty
      · simp only [hne, ↓reduceDIte] at hv
        by_cases hdisj : Disjoint S ((earlierNb G Y e i).image (fun j => (e j).1))
        · simp only [hdisj, ↓reduceIte] at hv
          by_cases hv1 : v = (e i).1
          · rw [hv1]; exact Finset.mem_union_right _ (e i).2
          · simp only [hv1, ↓reduceIte, zero_add] at hv
            let j₀ := (earlierNb G Y e i).min' hne
            have hjlt : j₀.val < n := hn ▸ (mem_earlierNb.1 (Finset.min'_mem _ hne)).1
            exact ih j₀.val hjlt j₀ hv rfl
        · simp only [hdisj, ↓reduceIte] at hv
          by_cases hv1 : v = (e i).1
          · rw [hv1]; exact Finset.mem_union_right _ (e i).2
          · simp only [hv1, ↓reduceIte, lt_self_iff_false] at hv
      · simp only [hne, ↓reduceDIte] at hv
        by_cases hv1 : v = (e i).1
        · rw [hv1]; exact Finset.mem_union_right _ (e i).2
        · simp only [hv1, ↓reduceIte, lt_self_iff_false] at hv

/-- Repair validity of `chainUnits`: if `P_fix` and `Y` are disjoint and every non-fixed vertex `i`
has a nonempty earlier neighbor set `earlierNb G Y e i`, then EVERY vertex `v ∈ Y` activated by
`chainUnits ... i S` has an out-neighbor `z ∈ P_fix ∪ Y` that is either activated by the same chain
OR lies in `S`. -/
lemma chainUnits_valid_disjoint (G : Digraph V) (P_fix Y : Finset V) (hdisjPY : Disjoint P_fix Y)
    (e : Fin Y.card ≃ {y : V // y ∈ Y})
    (hnonemp : ∀ i : Fin Y.card, (G.outN {(e i).1} ∩ P_fix).Nonempty ∨ (earlierNb G Y e i).Nonempty)
    (i : Fin Y.card) (S : Finset V) {v : V} (hvY : v ∈ Y)
    (hvpos : 0 < chainUnits G P_fix Y e i S v) :
    ∃ z ∈ G.outN {v} ∩ (P_fix ∪ Y), 1 ≤ chainUnits G P_fix Y e i S z ∨ z ∈ S := by
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hdef := hvpos
    rw [chainUnits] at hdef
    by_cases hfix : (G.outN {(e i).1} ∩ P_fix).Nonempty
    · simp only [hfix, ↓reduceDIte] at hdef
      by_cases hv1 : v = (e i).1
      · refine ⟨hfix.choose, ?_, Or.inl ?_⟩
        · rcases Finset.mem_inter.1 hfix.choose_spec with ⟨hO, hP⟩
          exact Finset.mem_inter.2 ⟨hv1 ▸ hO, Finset.mem_union_left _ hP⟩
        · rw [chainUnits]; simp only [hfix, ↓reduceDIte, ↓reduceIte]; omega
      · exfalso
        have hv2 : v ≠ hfix.choose := by
          rintro rfl
          exact Finset.disjoint_left.1 hdisjPY (Finset.mem_inter.1 hfix.choose_spec).2 hvY
        simp only [hv1, hv2, ↓reduceIte, add_zero, lt_self_iff_false] at hdef
    · simp only [hfix, ↓reduceDIte] at hdef
      by_cases hne : (earlierNb G Y e i).Nonempty
      · simp only [hne, ↓reduceDIte] at hdef
        by_cases hdisj : Disjoint S ((earlierNb G Y e i).image (fun j => (e j).1))
        · simp only [hdisj, ↓reduceIte] at hdef
          by_cases hv1 : v = (e i).1
          · let j₀ := (earlierNb G Y e i).min' hne
            have hjmem := mem_earlierNb.1 (Finset.min'_mem _ hne)
            refine ⟨(e j₀).1, ?_, Or.inl ?_⟩
            · refine Finset.mem_inter.2 ⟨?_, Finset.mem_union_right _ (e j₀).2⟩
              rw [hv1]
              exact G.mem_outN.2 ⟨(e i).1, Finset.mem_singleton_self _, hjmem.2⟩
            · rw [chainUnits]; simp only [hfix, hne, hdisj, ↓reduceDIte, ↓reduceIte]
              have hpos' := chainUnits_self_pos G P_fix Y e j₀ S
              dsimp only [j₀] at hpos' ⊢
              omega
          · simp only [hv1, ↓reduceIte, zero_add] at hdef
            let j₀ := (earlierNb G Y e i).min' hne
            have hjlt : j₀.val < n := hn ▸ (mem_earlierNb.1 (Finset.min'_mem _ hne)).1
            rcases ih j₀.val hjlt j₀ hdef rfl with ⟨z, hz, hz1 | hzS⟩
            · refine ⟨z, hz, Or.inl ?_⟩
              rw [chainUnits]; simp only [hfix, hne, hdisj, ↓reduceDIte, ↓reduceIte]
              dsimp only [j₀] at hz1 ⊢
              omega
            · exact ⟨z, hz, Or.inr hzS⟩
        · simp only [hdisj, ↓reduceIte] at hdef
          by_cases hv1 : v = (e i).1
          · have hnot : ¬ Disjoint S ((earlierNb G Y e i).image (fun j => (e j).1)) := hdisj
            rw [Finset.not_disjoint_iff] at hnot
            rcases hnot with ⟨z, hzS, hzE⟩
            rcases Finset.mem_image.1 hzE with ⟨j, hj, rfl⟩
            have hjmem := mem_earlierNb.1 hj
            refine ⟨(e j).1, ?_, Or.inr hzS⟩
            refine Finset.mem_inter.2 ⟨?_, Finset.mem_union_right _ (e j).2⟩
            rw [hv1]
            exact G.mem_outN.2 ⟨(e i).1, Finset.mem_singleton_self _, hjmem.2⟩
          · simp only [hv1, ↓reduceIte, lt_self_iff_false] at hdef
      · exfalso
        rcases hnonemp i with h1 | h2
        · exact hfix h1
        · exact hne h2

lemma chainSize_unfold (G : Digraph V) (P_fix Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) (S : Finset V) :
    chainSize G P_fix Y e i S =
      if (G.outN {(e i).1} ∩ P_fix).Nonempty then 2
      else if hne : (earlierNb G Y e i).Nonempty then
        1 + (if Disjoint S ((earlierNb G Y e i).image (fun j => (e j).1)) then 1 else 0) *
          chainSize G P_fix Y e ((earlierNb G Y e i).min' hne) S
      else 1 := by
  have hsum_ite : ∀ x ∈ P_fix ∪ Y,
      ∑ v ∈ P_fix ∪ Y, ((if v = x then (1 : ℕ) else 0) : ℝ) = 1 := by
    intro x hx
    simp [Finset.sum_ite_eq', hx]
  unfold chainSize
  by_cases hfix : (G.outN {(e i).1} ∩ P_fix).Nonempty
  · simp only [hfix, ↓reduceIte]
    have hpt : ∀ v ∈ P_fix ∪ Y, (chainUnits G P_fix Y e i S v : ℝ) =
        ((if v = (e i).1 then (1 : ℕ) else 0) : ℝ) + ((if v = hfix.choose then (1 : ℕ) else 0) : ℝ) := by
      intro v _
      rw [chainUnits]; simp only [hfix, ↓reduceDIte, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
      hsum_ite _ (Finset.mem_union_right _ (e i).2),
      hsum_ite _ (Finset.mem_union_left _ (Finset.mem_inter.1 hfix.choose_spec).2)]
    norm_num
  · simp only [hfix, ↓reduceIte]
    by_cases hne : (earlierNb G Y e i).Nonempty
    · simp only [hne, ↓reduceDIte]
      by_cases hdisj : Disjoint S ((earlierNb G Y e i).image (fun j => (e j).1))
      · simp only [hdisj, ↓reduceIte, one_mul]
        have hpt : ∀ v ∈ P_fix ∪ Y, (chainUnits G P_fix Y e i S v : ℝ) =
            ((if v = (e i).1 then (1 : ℕ) else 0) : ℝ) +
              (chainUnits G P_fix Y e ((earlierNb G Y e i).min' hne) S v : ℝ) := by
          intro v _
          rw [chainUnits]; simp only [hfix, hne, hdisj, ↓reduceDIte, ↓reduceIte,
            Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
          hsum_ite _ (Finset.mem_union_right _ (e i).2)]
      · simp only [hdisj, ↓reduceIte, zero_mul, add_zero]
        have hpt : ∀ v ∈ P_fix ∪ Y, (chainUnits G P_fix Y e i S v : ℝ) =
            ((if v = (e i).1 then (1 : ℕ) else 0) : ℝ) := by
          intro v _
          rw [chainUnits]; simp only [hfix, hne, hdisj, ↓reduceDIte, ↓reduceIte,
            Nat.cast_ite, Nat.cast_zero]
        rw [Finset.sum_congr rfl hpt, hsum_ite _ (Finset.mem_union_right _ (e i).2)]
    · simp only [hne, ↓reduceDIte]
      have hpt : ∀ v ∈ P_fix ∪ Y, (chainUnits G P_fix Y e i S v : ℝ) =
          ((if v = (e i).1 then (1 : ℕ) else 0) : ℝ) := by
        intro v _
        rw [chainUnits]; simp only [hfix, hne, ↓reduceDIte, Nat.cast_ite, Nat.cast_zero]
      rw [Finset.sum_congr rfl hpt, hsum_ite _ (Finset.mem_union_right _ (e i).2)]

lemma chainSize_depends_earlier (G : Digraph V) (P_fix Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) (S : Finset V) :
    chainSize G P_fix Y e i S = chainSize G P_fix Y e i (S ∩ earlierSet Y e i) := by
  induction hn : i.val using Nat.strong_induction_on generalizing i S with
  | h n ih =>
    rw [chainSize_unfold, chainSize_unfold]
    by_cases hfix : (G.outN {(e i).1} ∩ P_fix).Nonempty
    · simp only [hfix, ↓reduceIte]
    · simp only [hfix, ↓reduceIte]
      by_cases hne : (earlierNb G Y e i).Nonempty
      · simp only [hne, ↓reduceDIte]
        let T := earlierNb G Y e i
        let E := T.image (fun j => (e j).1)
        let j₀ := T.min' hne
        have hEsub : E ⊆ earlierSet Y e i := by
          intro z hz
          rcases Finset.mem_image.1 hz with ⟨j, hj, rfl⟩
          exact mem_earlierSet.2 ⟨j, (mem_earlierNb.1 hj).1, rfl⟩
        have hdisj_iff : Disjoint S E ↔ Disjoint (S ∩ earlierSet Y e i) E := by
          simp only [Finset.disjoint_left, Finset.mem_inter]
          constructor
          · intro h z hz hE; exact h hz.1 hE
          · intro h z hz hE; exact h ⟨hz, hEsub hE⟩ hE
        have hjlt : j₀.val < n := hn ▸ (mem_earlierNb.1 (Finset.min'_mem T hne)).1
        have hEsub_j₀ : earlierSet Y e j₀ ⊆ earlierSet Y e i := by
          intro z hz
          rcases mem_earlierSet.1 hz with ⟨k, hkj, rfl⟩
          exact mem_earlierSet.2 ⟨k, lt_trans hkj (mem_earlierNb.1 (Finset.min'_mem T hne)).1, rfl⟩
        have hinter_eq : (S ∩ earlierSet Y e i) ∩ earlierSet Y e j₀ = S ∩ earlierSet Y e j₀ := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.2 hEsub_j₀]
        have hrec : chainSize G P_fix Y e j₀ S =
            chainSize G P_fix Y e j₀ (S ∩ earlierSet Y e i) := by
          rw [ih j₀.val hjlt j₀ S rfl, ih j₀.val hjlt j₀ (S ∩ earlierSet Y e i) rfl, hinter_eq]
        change 1 + (if Disjoint S E then (1 : ℝ) else 0) * chainSize G P_fix Y e j₀ S =
          1 + (if Disjoint (S ∩ earlierSet Y e i) E then (1 : ℝ) else 0) *
            chainSize G P_fix Y e j₀ (S ∩ earlierSet Y e i)
        simp only [hdisj_iff, hrec]
      · simp only [hne, ↓reduceDIte]

/-- **Expected Repair-Chain Multiplier Bound:**
If every non-fixed vertex `i` has earlier-exit miss probability `∏_{z ∈ E_i} (1 - p z) ≤ p_miss`,
and `M ≥ 2`, `1 / (1 - p_miss) ≤ M` (`0 ≤ p_miss < 1`), then `E[chainSize i] ≤ M`. -/
theorem prodExpect_chainSize_le (G : Digraph V) (P_fix Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (p : V → ℝ) (hp : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1)
    {p_miss M : ℝ} (hpm_nn : 0 ≤ p_miss) (hpm_lt : p_miss < 1)
    (hM2 : 2 ≤ M) (hM_rec : 1 / (1 - p_miss) ≤ M)
    (hmiss : ∀ i : Fin Y.card,
      (G.outN {(e i).1} ∩ P_fix).Nonempty ∨
      ((earlierNb G Y e i).Nonempty ∧
        ∏ z ∈ (earlierNb G Y e i).image (fun j => (e j).1), (1 - p z) ≤ p_miss)) :
    ∀ i : Fin Y.card, prodExpect Y p (chainSize G P_fix Y e i) ≤ M := by
  intro i
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hfun : chainSize G P_fix Y e i = fun S =>
        if (G.outN {(e i).1} ∩ P_fix).Nonempty then (2 : ℝ)
        else if hne : (earlierNb G Y e i).Nonempty then
          1 + (if Disjoint S ((earlierNb G Y e i).image (fun j => (e j).1)) then (1 : ℝ) else 0) *
            chainSize G P_fix Y e ((earlierNb G Y e i).min' hne) S
        else 1 := funext fun S => chainSize_unfold G P_fix Y e i S
    rw [hfun]
    by_cases hfix : (G.outN {(e i).1} ∩ P_fix).Nonempty
    · simp only [hfix, ↓reduceIte]
      rw [prodExpect_const]
      exact hM2
    · rcases hmiss i with hfix' | ⟨hne, hprod_le⟩
      · exact absurd hfix' hfix
      · simp only [hfix, ↓reduceIte, hne, ↓reduceDIte]
        let T := earlierNb G Y e i
        let E := T.image (fun j => (e j).1)
        let j₀ := T.min' hne
        have hEY : E ⊆ Y := by
          intro z hz
          rcases Finset.mem_image.1 hz with ⟨j, _, rfl⟩
          exact (e j).2
        have hEarY : earlierSet Y e j₀ ⊆ Y := earlierSet_subset Y e j₀
        have hdisj_E_Ear : Disjoint E (earlierSet Y e j₀) := by
          rw [Finset.disjoint_left]
          intro z hzE hzEar
          rcases Finset.mem_image.1 hzE with ⟨j, hjT, rfl⟩
          rcases mem_earlierSet.1 hzEar with ⟨k, hkj₀, hEq⟩
          have hkj : k = j := e.injective (Subtype.ext hEq)
          subst hkj
          have hj₀le : j₀ ≤ k := Finset.min'_le T k hjT
          exact not_le_of_gt hkj₀ hj₀le
        have hf_dep : ∀ S ⊆ Y,
            (if Disjoint S E then (1 : ℝ) else 0) = if Disjoint (S ∩ E) E then (1 : ℝ) else 0 := by
          intro S _
          have hiff : Disjoint S E ↔ Disjoint (S ∩ E) E := by
            simp only [Finset.disjoint_left, Finset.mem_inter]
            exact ⟨fun h x hx => h hx.1, fun h x hxS hxE => h ⟨hxS, hxE⟩ hxE⟩
          simp [hiff]
        have hg_dep : ∀ S ⊆ Y,
            chainSize G P_fix Y e j₀ S = chainSize G P_fix Y e j₀ (S ∩ earlierSet Y e j₀) :=
          fun S _ => chainSize_depends_earlier G P_fix Y e j₀ S
        rw [prodExpect_add, prodExpect_const,
          prodExpect_mul_of_depends_disjoint hEY hEarY hdisj_E_Ear p hf_dep hg_dep,
          prodExpect_indicator_disjoint hEY p]
        have hjlt : j₀.val < n := hn ▸ (mem_earlierNb.1 (Finset.min'_mem T hne)).1
        have hIH : prodExpect Y p (chainSize G P_fix Y e j₀) ≤ M := ih j₀.val hjlt j₀ rfl
        have hcs_nn : 0 ≤ prodExpect Y p (chainSize G P_fix Y e j₀) := by
          rw [← prodExpect_const Y p 0]
          refine prodExpect_mono hp fun S _ => ?_
          unfold chainSize
          exact Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
        have hprod_nn : 0 ≤ ∏ z ∈ E, (1 - p z) :=
          Finset.prod_nonneg fun z hz => sub_nonneg.2 (hp z (hEY hz)).2
        have hmul : (∏ z ∈ E, (1 - p z)) * prodExpect Y p (chainSize G P_fix Y e j₀) ≤
            p_miss * M :=
          mul_le_mul hprod_le hIH hcs_nn hpm_nn
        have hM_ineq : 1 + p_miss * M ≤ M := by
          have h1 : 1 ≤ M * (1 - p_miss) := (div_le_iff₀ (sub_pos.2 hpm_lt)).1 hM_rec
          linarith
        linarith

/-- **Master Unweighted Bernoulli Descending Repair-Sampling Theorem:**
Unifies direct `A`-sampling (`A_keep = ∅`) and 2-layer step-back `C`-sampling (`A_keep = A'`)
into a single elementary finite-sum theorem producing a nonempty `QFree q` fiber blowup of
minimum out-degree `≥ D = d - 1` and order bounded by the exact expected bill. -/
theorem unweighted_repair_sampling_bound (G : Digraph V) {q d t E d₀ : ℕ}
    (hQ : QFree G q) (hd : 2 ≤ d) (ht : 2 ≤ t) (htd : t ≤ d₀) (hd₀ : d₀ ≤ d)
    (P_fix Y W_prev A_keep : Finset V)
    (hdisjPY : Disjoint P_fix Y) (_hWP : W_prev ⊆ P_fix) (_hAP : A_keep ⊆ P_fix)
    (hPne : P_fix.Nonempty)
    (hP_deg : ∀ u ∈ P_fix, u ∉ W_prev → u ∉ A_keep → d ≤ (G.outN {u} ∩ P_fix).card)
    (hW_deg : ∀ u ∈ W_prev, d ≤ (G.outN {u} ∩ (P_fix ∪ Y)).card)
    (hA_nb : ∀ a ∈ A_keep, ∃ y ∈ P_fix ∪ Y, G.adj a y)
    (e : Fin Y.card ≃ {y : V // y ∈ Y})
    (hE_pos : 1 ≤ E)
    (hpeel : ∀ i : Fin Y.card, (G.outN {(e i).1} ∩ P_fix).Nonempty ∨
      E ≤ (G.outN {(e i).1} ∩ earlierSet Y e i).card)
    {M K : ℝ}
    (hM2 : 2 ≤ M)
    (hM_rec : 1 / (1 - (((t : ℝ) - 1) / (t : ℝ)) ^ E) ≤ M)
    (hK1 : ((t : ℝ) - 1) * (((t : ℝ) - 1) / (t : ℝ)) ^ t ≤ K)
    (hK2 : M * ((d₀ : ℝ) - 1) * (((t : ℝ) - 1) / (t : ℝ)) ^ d₀ ≤ K)
    (hord : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : Digraph W),
      QFree H q → (∀ x : W, d - 1 ≤ outDeg H x) → q * (d - 1) + 1 ≤ Fintype.card W) :
    ((q * (d - 1) + 1 : ℕ) : ℝ) ≤
      (P_fix.card : ℝ) + (A_keep.card : ℝ) * M * ((d - 1 : ℕ) : ℝ) +
        (Y.card : ℝ) * M * ((d - 1 : ℕ) : ℝ) / (t : ℝ) + (W_prev.card : ℝ) * K := by
  let D : ℕ := d - 1
  have hD_pos : 1 ≤ D := by omega
  let p : V → ℝ := fun _ => 1 / (t : ℝ)
  let u : ℝ := ((t : ℝ) - 1) / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hp_valid : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1 := fun _ _ => by
    dsimp only [p]
    constructor
    · positivity
    · rw [div_le_one ht_pos]; exact_mod_cast (show 1 ≤ t by omega)
  have h1mp : ∀ y : V, 1 - p y = u := fun _ => by
    dsimp only [p, u]; field_simp [ne_of_gt ht_pos]
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) (le_of_lt ht_pos)
  have hu_lt1 : u < 1 := by
    dsimp only [u]; rw [div_lt_one ht_pos]; linarith
  have hpm_nn : 0 ≤ u ^ E := pow_nonneg hu_nn E
  have hpm_lt : u ^ E < 1 := pow_lt_one₀ hu_nn hu_lt1 (by omega)
  have hmiss : ∀ i : Fin Y.card, (G.outN {(e i).1} ∩ P_fix).Nonempty ∨
      ((earlierNb G Y e i).Nonempty ∧
        ∏ z ∈ (earlierNb G Y e i).image (fun j => (e j).1), (1 - p z) ≤ u ^ E) := by
    intro i
    rcases hpeel i with hfix | hcardE
    · exact Or.inl hfix
    · right
      have himg := image_earlierNb_eq G Y e i
      have hcard_img : E ≤ ((earlierNb G Y e i).image (fun j => (e j).1)).card := by
        rw [himg]; exact hcardE
      have hne_img : ((earlierNb G Y e i).image (fun j => (e j).1)).Nonempty :=
        Finset.card_pos.1 (by omega)
      have hne : (earlierNb G Y e i).Nonempty := Finset.image_nonempty.1 hne_img
      refine ⟨hne, ?_⟩
      simp_rw [h1mp, Finset.prod_const]
      exact pow_le_pow_of_le_one hu_nn (le_of_lt hu_lt1) hcard_img
  have hnonemp : ∀ i : Fin Y.card,
      (G.outN {(e i).1} ∩ P_fix).Nonempty ∨ (earlierNb G Y e i).Nonempty := fun i =>
    (hmiss i).imp id And.left
  have hE_chain : ∀ i : Fin Y.card, prodExpect Y p (chainSize G P_fix Y e i) ≤ M :=
    prodExpect_chainSize_le G P_fix Y e p hp_valid hpm_nn hpm_lt hM2 hM_rec hmiss
  -- Per-vertex repair helpers for `A_keep`
  let aUnit : V → Finset V → V → ℕ := fun a S v =>
    if ha : a ∈ A_keep then
      let y := (hA_nb a ha).choose
      if hyY : y ∈ Y then
        chainUnits G P_fix Y e (e.symm ⟨y, hyY⟩) S v
      else
        if v = y then 1 else 0
    else 0
  -- Per-vertex repair helpers for `W_prev`: split into `k < d` (private fix) vs `d ≤ k` (chain at min of d-subset)
  let wChainUnit : V → Finset V → V → ℕ := fun w S v =>
    if hw : w ∈ W_prev then
      if hkd : d ≤ (G.outN {w} ∩ Y).card then
        let T := (Finset.exists_subset_card_eq hkd).choose
        if Disjoint S T then
          let idxT := Finset.univ.filter fun j : Fin Y.card => (e j).1 ∈ T
          if hne : idxT.Nonempty then
            chainUnits G P_fix Y e (idxT.min' hne) S v
          else 0
        else 0
      else 0
    else 0
  let wPrivMult : V → Finset V → V → ℕ := fun w S v =>
    if hw : w ∈ W_prev then
      if hkd : d ≤ (G.outN {w} ∩ Y).card then 0
      else if hfix : (G.outN {w} ∩ P_fix).Nonempty then
        if Disjoint S (G.outN {w} ∩ Y) then
          if v = hfix.choose then (G.outN {w} ∩ Y).card - 1 else 0
        else 0
      else 0
    else 0
  -- Total chain units and total fiber multiplicity for realization `S ⊆ Y`
  let totUnits : Finset V → V → ℕ := fun S v =>
    (∑ i : Fin Y.card, if (e i).1 ∈ S then chainUnits G P_fix Y e i S v else 0) +
    (∑ a ∈ A_keep, aUnit a S v) +
    (∑ w ∈ W_prev, wChainUnit w S v)
  let mS : Finset V → V → ℕ := fun S v =>
    (if v ∈ P_fix then 1 else 0) + D * totUnits S v + ∑ w ∈ W_prev, wPrivMult w S v
  -- Step 1: For EVERY `S ⊆ Y`, the blowup `(P_fix ∪ Y, mS S)` is nonempty, `QFree q`, min out-degree `≥ D`,
  -- hence has `q * D + 1 ≤ ∑ v ∈ P_fix ∪ Y, mS S v`!
  have hreal_lower : ∀ S ⊆ Y, ((q * D + 1 : ℕ) : ℝ) ≤ ∑ v ∈ P_fix ∪ Y, (mS S v : ℝ) := by
    intro S hSY
    have hpos_ex : ∃ v ∈ P_fix ∪ Y, 0 < mS S v := by
      rcases hPne with ⟨v₀, hv₀⟩
      refine ⟨v₀, Finset.mem_union_left _ hv₀, ?_⟩
      simp [mS, hv₀]
    rcases induce_fiberBlowup_properties hQ (P_fix ∪ Y) (mS S) hpos_ex with
      ⟨hNe, hQ', hCard, hOut⟩
    have hdeg' : ∀ x : Σ v : {x : V // x ∈ P_fix ∪ Y}, Fin (mS S v.1),
        D ≤ outDeg (fiberBlowup (G.induce (P_fix ∪ Y)) (fun v => mS S v.1)) x := by
      intro x
      rw [hOut x]
      let u0 : V := x.1.1
      have hm_pos : 0 < mS S u0 := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.isLt
      have htot_ge_D : ∀ z ∈ G.outN {u0} ∩ (P_fix ∪ Y), 1 ≤ totUnits S z →
          D ≤ ∑ y ∈ G.outN {u0} ∩ (P_fix ∪ Y), mS S y := by
        intro z hz ht1
        have h1 : mS S z ≤ ∑ y ∈ G.outN {u0} ∩ (P_fix ∪ Y), mS S y :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
        have h2 : D ≤ mS S z := by
          dsimp only [mS]
          have : D ≤ D * totUnits S z := Nat.le_mul_of_pos_right D ht1
          omega
        exact le_trans h2 h1
      have hmemS_unit : ∀ z ∈ S, 1 ≤ totUnits S z := by
        intro z hzS
        have hzY : z ∈ Y := hSY hzS
        let iz := e.symm ⟨z, hzY⟩
        have hiz : (e iz).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzY⟩)
        have h1 : (if (e iz).1 ∈ S then chainUnits G P_fix Y e iz S z else 0) ≤
            ∑ i : Fin Y.card, if (e i).1 ∈ S then chainUnits G P_fix Y e i S z else 0 :=
          Finset.single_le_sum (f := fun i : Fin Y.card =>
            if (e i).1 ∈ S then chainUnits G P_fix Y e i S z else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ iz)
        rw [hiz] at h1
        simp only [hzS, ↓reduceIte] at h1
        have hself := hiz ▸ chainUnits_self_pos G P_fix Y e iz S
        dsimp only [totUnits]
        omega
      by_cases huP : u0 ∈ P_fix
      · by_cases huW : u0 ∈ W_prev
        · by_cases hkd : d ≤ (G.outN {u0} ∩ Y).card
          · let T := (Finset.exists_subset_card_eq hkd).choose
            have hTspec := (Finset.exists_subset_card_eq hkd).choose_spec
            have hTsub : T ⊆ G.outN {u0} ∩ Y := hTspec.1
            have hTcard : T.card = d := hTspec.2
            by_cases hdisjST : Disjoint S T
            · let idxT := Finset.univ.filter fun j : Fin Y.card => (e j).1 ∈ T
              have hne_idx : idxT.Nonempty := by
                have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
                rcases hTne with ⟨z, hzT⟩
                have hzY : z ∈ Y := (Finset.mem_inter.1 (hTsub hzT)).2
                refine ⟨e.symm ⟨z, hzY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
                simpa using hzT
              let j₀ := idxT.min' hne_idx
              have hj₀T : (e j₀).1 ∈ T := (Finset.mem_filter.1 (Finset.min'_mem idxT hne_idx)).2
              have hj₀mem : (e j₀).1 ∈ G.outN {u0} ∩ (P_fix ∪ Y) := by
                rcases Finset.mem_inter.1 (hTsub hj₀T) with ⟨hO, hY⟩
                exact Finset.mem_inter.2 ⟨hO, Finset.mem_union_right _ hY⟩
              apply htot_ge_D (e j₀).1 hj₀mem
              have h1 : wChainUnit u0 S (e j₀).1 ≤ ∑ w ∈ W_prev, wChainUnit w S (e j₀).1 :=
                Finset.single_le_sum (f := fun w => wChainUnit w S (e j₀).1)
                  (fun _ _ => Nat.zero_le _) huW
              have h2 : wChainUnit u0 S (e j₀).1 = chainUnits G P_fix Y e j₀ S (e j₀).1 := by
                simp only [wChainUnit, huW, hkd, hdisjST, hne_idx, ↓reduceDIte, ↓reduceIte,
                  T, idxT, j₀]
              have hself := chainUnits_self_pos G P_fix Y e j₀ S
              dsimp only [totUnits]
              omega
            · rw [Finset.not_disjoint_iff] at hdisjST
              rcases hdisjST with ⟨z, hzS, hzT⟩
              rcases Finset.mem_inter.1 (hTsub hzT) with ⟨hO, hY⟩
              exact htot_ge_D z (Finset.mem_inter.2 ⟨hO, Finset.mem_union_right _ hY⟩)
                (hmemS_unit z hzS)
          · by_cases hdisjSY : Disjoint S (G.outN {u0} ∩ Y)
            · have hsum_deg := hW_deg u0 huW
              have hsplit_O : G.outN {u0} ∩ (P_fix ∪ Y) =
                  (G.outN {u0} ∩ P_fix) ∪ (G.outN {u0} ∩ Y) := Finset.inter_union_distrib_left _ _ _
              have hdisj_O : Disjoint (G.outN {u0} ∩ P_fix) (G.outN {u0} ∩ Y) :=
                hdisjPY.mono Finset.inter_subset_right Finset.inter_subset_right
              have hcard_O : (G.outN {u0} ∩ (P_fix ∪ Y)).card =
                  (G.outN {u0} ∩ P_fix).card + (G.outN {u0} ∩ Y).card := by
                rw [hsplit_O, Finset.card_union_of_disjoint hdisj_O]
              have hfix : (G.outN {u0} ∩ P_fix).Nonempty := Finset.card_pos.1 (by omega)
              let zf := hfix.choose
              have hzf_mem : zf ∈ G.outN {u0} ∩ P_fix := hfix.choose_spec
              have hsubP : G.outN {u0} ∩ P_fix ⊆ G.outN {u0} ∩ (P_fix ∪ Y) :=
                Finset.inter_subset_inter_left Finset.subset_union_left
              have hsum_ge1 : (G.outN {u0} ∩ P_fix).card + ((G.outN {u0} ∩ Y).card - 1) ≤
                  ∑ y ∈ G.outN {u0} ∩ P_fix, mS S y := by
                have hpt_ge : ∀ y ∈ G.outN {u0} ∩ P_fix,
                    (1 + if y = zf then (G.outN {u0} ∩ Y).card - 1 else 0) ≤ mS S y := by
                  intro y hy
                  have hyP : y ∈ P_fix := (Finset.mem_inter.1 hy).2
                  have h1 : wPrivMult u0 S y ≤ ∑ w ∈ W_prev, wPrivMult w S y :=
                    Finset.single_le_sum (f := fun w => wPrivMult w S y)
                      (fun _ _ => Nat.zero_le _) huW
                  have h2 : wPrivMult u0 S y =
                      if y = zf then (G.outN {u0} ∩ Y).card - 1 else 0 := by
                    simp only [wPrivMult, huW, hkd, hfix, hdisjSY, ↓reduceDIte, ↓reduceIte, zf]
                  dsimp only [mS]
                  simp only [hyP, ↓reduceIte]
                  omega
                calc
                  (G.outN {u0} ∩ P_fix).card + ((G.outN {u0} ∩ Y).card - 1)
                      = ∑ y ∈ G.outN {u0} ∩ P_fix,
                          (1 + if y = zf then (G.outN {u0} ∩ Y).card - 1 else 0) := by
                        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                          Finset.sum_ite_eq']
                        simp only [hzf_mem, ↓reduceIte]
                  _ ≤ ∑ y ∈ G.outN {u0} ∩ P_fix, mS S y := Finset.sum_le_sum hpt_ge
              have hmono : ∑ y ∈ G.outN {u0} ∩ P_fix, mS S y ≤
                  ∑ y ∈ G.outN {u0} ∩ (P_fix ∪ Y), mS S y :=
                Finset.sum_le_sum_of_subset hsubP
              change D ≤ ∑ y ∈ G.outN {u0} ∩ (P_fix ∪ Y), mS S y
              dsimp only [D]
              omega
            · rw [Finset.not_disjoint_iff] at hdisjSY
              rcases hdisjSY with ⟨z, hzS, hzOY⟩
              rcases Finset.mem_inter.1 hzOY with ⟨hO, hY⟩
              exact htot_ge_D z (Finset.mem_inter.2 ⟨hO, Finset.mem_union_right _ hY⟩)
                (hmemS_unit z hzS)
        · by_cases huA : u0 ∈ A_keep
          · let y := (hA_nb u0 huA).choose
            have hy_spec := (hA_nb u0 huA).choose_spec
            have hy_mem : y ∈ G.outN {u0} ∩ (P_fix ∪ Y) :=
              Finset.mem_inter.2 ⟨G.mem_outN.2 ⟨u0, Finset.mem_singleton_self _, hy_spec.2⟩, hy_spec.1⟩
            apply htot_ge_D y hy_mem
            have h1 : aUnit u0 S y ≤ ∑ a ∈ A_keep, aUnit a S y :=
              Finset.single_le_sum (f := fun a => aUnit a S y) (fun _ _ => Nat.zero_le _) huA
            have h2 : 1 ≤ aUnit u0 S y := by
              simp only [aUnit, huA, ↓reduceDIte]
              by_cases hyY : y ∈ Y
              · simp only [hyY, ↓reduceDIte, y]
                have heq : (e (e.symm ⟨y, hyY⟩)).1 = y :=
                  congrArg Subtype.val (e.apply_symm_apply ⟨y, hyY⟩)
                have hpos := chainUnits_self_pos G P_fix Y e (e.symm ⟨y, hyY⟩) S
                rw [heq] at hpos
                exact hpos
              · simp only [hyY, ↓reduceDIte, ↓reduceIte, y, le_rfl]
            dsimp only [totUnits]
            omega
          · have hdegP := hP_deg u0 huP huW huA
            have hsubP : G.outN {u0} ∩ P_fix ⊆ G.outN {u0} ∩ (P_fix ∪ Y) :=
              Finset.inter_subset_inter_left Finset.subset_union_left
            have h1 : (G.outN {u0} ∩ P_fix).card ≤ ∑ y ∈ G.outN {u0} ∩ P_fix, mS S y := by
              calc
                (G.outN {u0} ∩ P_fix).card = ∑ _y ∈ G.outN {u0} ∩ P_fix, 1 := by simp
                _ ≤ ∑ y ∈ G.outN {u0} ∩ P_fix, mS S y := by
                  refine Finset.sum_le_sum fun y hy => ?_
                  dsimp only [mS]
                  simp only [(Finset.mem_inter.1 hy).2, ↓reduceIte]
                  omega
            have h2 : ∑ y ∈ G.outN {u0} ∩ P_fix, mS S y ≤
                ∑ y ∈ G.outN {u0} ∩ (P_fix ∪ Y), mS S y :=
              Finset.sum_le_sum_of_subset hsubP
            change D ≤ ∑ y ∈ G.outN {u0} ∩ (P_fix ∪ Y), mS S y
            dsimp only [D]
            omega
      · -- `u0 ∈ Y`: since `mS S u0 > 0` and `u0 ∉ P_fix`, `u0` was activated by some repair chain!
        have huY : u0 ∈ Y := (Finset.mem_union.1 x.1.2).resolve_left huP
        have hpriv0 : ∀ w ∈ W_prev, wPrivMult w S u0 = 0 := by
          intro w hw
          simp only [wPrivMult, hw, ↓reduceDIte]
          by_cases hkd : d ≤ (G.outN {w} ∩ Y).card
          · simp only [hkd, ↓reduceDIte]
          · simp only [hkd, ↓reduceDIte]
            by_cases hfix : (G.outN {w} ∩ P_fix).Nonempty
            · simp only [hfix, ↓reduceDIte]
              by_cases hdisj : Disjoint S (G.outN {w} ∩ Y)
              · simp only [hdisj, ↓reduceIte]
                have hne : u0 ≠ hfix.choose :=
                  fun h => huP (h ▸ (Finset.mem_inter.1 hfix.choose_spec).2)
                simp only [hne, ↓reduceIte]
              · simp only [hdisj, ↓reduceIte]
            · simp only [hfix, ↓reduceDIte]
        have hsum_priv0 : ∑ w ∈ W_prev, wPrivMult w S u0 = 0 := Finset.sum_eq_zero hpriv0
        have htot_pos : 0 < totUnits S u0 := by
          dsimp only [mS] at hm_pos
          simp only [huP, ↓reduceIte, hsum_priv0] at hm_pos
          by_contra h0
          have hEq0 : totUnits S u0 = 0 := by omega
          rw [hEq0] at hm_pos
          omega
        -- Extract the specific `chainUnits ... i S` with `0 < chainUnits ... i S u0`
        have hex_chain : ∃ (i : Fin Y.card),
            0 < chainUnits G P_fix Y e i S u0 ∧
            ∀ v : V, chainUnits G P_fix Y e i S v ≤ totUnits S v := by
          dsimp only [totUnits] at htot_pos
          by_cases h1 : 0 < ∑ i : Fin Y.card, if (e i).1 ∈ S then chainUnits G P_fix Y e i S u0 else 0
          · rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1) with ⟨i, _, hi⟩
            have hiS : (e i).1 ∈ S := by
              by_contra h
              simp only [h, ↓reduceIte] at hi
              exact hi rfl
            have hipos : 0 < chainUnits G P_fix Y e i S u0 := by
              simp only [hiS, ↓reduceIte] at hi
              omega
            refine ⟨i, hipos, fun v => ?_⟩
            have hle := Finset.single_le_sum (f := fun j : Fin Y.card =>
              if (e j).1 ∈ S then chainUnits G P_fix Y e j S v else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            simp only [hiS, ↓reduceIte] at hle
            dsimp only [totUnits]
            omega
          · by_cases h2 : 0 < ∑ a ∈ A_keep, aUnit a S u0
            · rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h2) with ⟨a, ha, ha_nz⟩
              have ha_def := ha_nz
              simp only [aUnit, ha, ↓reduceDIte] at ha_def
              split_ifs at ha_def with hyY heq
              · let i := e.symm ⟨(hA_nb a ha).choose, hyY⟩
                refine ⟨i, by dsimp only [i]; omega, fun v => ?_⟩
                have hle := Finset.single_le_sum (f := fun a' => aUnit a' S v)
                  (fun _ _ => Nat.zero_le _) ha
                have ha_eq : aUnit a S v = chainUnits G P_fix Y e i S v := by
                  simp only [aUnit, ha, hyY, ↓reduceDIte, i]
                dsimp only [totUnits]
                omega
              · exfalso
                have hyP : (hA_nb a ha).choose ∈ P_fix :=
                  ((hA_nb a ha).choose_spec.1 |> Finset.mem_union.1).resolve_right hyY
                exact huP (heq ▸ hyP)
              · exact absurd rfl ha_def
            · have h3 : 0 < ∑ w ∈ W_prev, wChainUnit w S u0 := by omega
              rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h3) with ⟨w, hw, hw_nz⟩
              have hw_def := hw_nz
              simp only [wChainUnit, hw, ↓reduceDIte] at hw_def
              split_ifs at hw_def with hkd hdisjST hne
              · let T := (Finset.exists_subset_card_eq hkd).choose
                let idxT := Finset.univ.filter fun j : Fin Y.card => (e j).1 ∈ T
                let i := idxT.min' hne
                refine ⟨i, by dsimp only [idxT, T, i]; omega, fun v => ?_⟩
                have hle := Finset.single_le_sum (f := fun w' => wChainUnit w' S v)
                  (fun _ _ => Nat.zero_le _) hw
                have hw_eq : wChainUnit w S v = chainUnits G P_fix Y e i S v := by
                  simp only [wChainUnit, hw, hkd, hdisjST, hne, ↓reduceDIte, ↓reduceIte,
                    T, idxT, i]
                dsimp only [totUnits]
                omega
              all_goals exact absurd rfl hw_def
        rcases hex_chain with ⟨i, hipos, hile⟩
        rcases chainUnits_valid_disjoint G P_fix Y hdisjPY e hnonemp i S huY hipos with
          ⟨z, hz, hz1 | hzS⟩
        · exact htot_ge_D z hz (le_trans hz1 (hile z))
        · exact htot_ge_D z hz (hmemS_unit z hzS)
    have hcard_ge := hord _ (fiberBlowup (G.induce (P_fix ∪ Y)) (fun v => mS S v.1)) hQ' hdeg'
    rw [hCard] at hcard_ge
    exact_mod_cast hcard_ge
  -- Step 2: Upper-bound `prodExpect Y p (fun S => ∑ v ∈ P_fix ∪ Y, (mS S v : ℝ))`!
  have hE_lower : ((q * D + 1 : ℕ) : ℝ) ≤
      prodExpect Y p (fun S => ∑ v ∈ P_fix ∪ Y, (mS S v : ℝ)) := by
    rw [← prodExpect_const Y p ((q * D + 1 : ℕ) : ℝ)]
    exact prodExpect_mono hp_valid hreal_lower
  -- Split `∑ v ∈ P_fix ∪ Y, (mS S v : ℝ)` into the 4 additive pieces
  have hsplit : ∀ S : Finset V,
      ∑ v ∈ P_fix ∪ Y, (mS S v : ℝ) =
        (P_fix.card : ℝ) +
        (D : ℝ) * (∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) +
        (D : ℝ) * (∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) +
        (∑ w ∈ W_prev, ((D : ℝ) * (∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ)) +
          ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ))) := by
    intro S
    have h1 : ∀ v : V, (mS S v : ℝ) =
        (if v ∈ P_fix then (1 : ℝ) else 0) +
        (D : ℝ) * (∑ i : Fin Y.card, if (e i).1 ∈ S then (chainUnits G P_fix Y e i S v : ℝ) else 0) +
        (D : ℝ) * (∑ a ∈ A_keep, (aUnit a S v : ℝ)) +
        ((D : ℝ) * (∑ w ∈ W_prev, (wChainUnit w S v : ℝ)) +
          ∑ w ∈ W_prev, (wPrivMult w S v : ℝ)) := by
      intro v
      dsimp only [mS, totUnits]
      push_cast
      ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hPcard : ∑ v ∈ P_fix ∪ Y, (if v ∈ P_fix then (1 : ℝ) else 0) = (P_fix.card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (P_fix ∪ Y).filter (· ∈ P_fix) = P_fix := by
        ext v; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
      rw [hfilt]
    have hYsum : ∑ v ∈ P_fix ∪ Y, (D : ℝ) *
          (∑ i : Fin Y.card, if (e i).1 ∈ S then (chainUnits G P_fix Y e i S v : ℝ) else 0) =
        (D : ℝ) * ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiS : (e i).1 ∈ S
      · simp [hiS, chainSize]
      · simp [hiS]
    have hAsum : ∑ v ∈ P_fix ∪ Y, (D : ℝ) * (∑ a ∈ A_keep, (aUnit a S v : ℝ)) =
        (D : ℝ) * ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hW1 : ∑ v ∈ P_fix ∪ Y, (D : ℝ) * ∑ w ∈ W_prev, (wChainUnit w S v : ℝ) =
        ∑ w ∈ W_prev, (D : ℝ) * ∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    have hW2 : ∑ v ∈ P_fix ∪ Y, ∑ w ∈ W_prev, (wPrivMult w S v : ℝ) =
        ∑ w ∈ W_prev, ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ) := Finset.sum_comm
    rw [hPcard, hYsum, hAsum, hW1, hW2]
  -- Bound each of the 3 non-constant expectations!
  have hEY_bound : prodExpect Y p (fun S =>
      ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) ≤
      (Y.card : ℝ) * M / (t : ℝ) := by
    rw [prodExpect_sum]
    calc
      ∑ i : Fin Y.card, prodExpect Y p
          (fun S => (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S)
          ≤ ∑ _i : Fin Y.card, (1 / (t : ℝ)) * M := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1Y : {(e i).1} ⊆ Y := Finset.singleton_subset_iff.2 (e i).2
            have h2Y : earlierSet Y e i ⊆ Y := earlierSet_subset Y e i
            have hdisj : Disjoint {(e i).1} (earlierSet Y e i) := by
              rw [Finset.disjoint_singleton_left]
              intro h
              rcases mem_earlierSet.1 h with ⟨j, hji, hEq⟩
              have hji' : j = i := e.injective (Subtype.ext hEq)
              subst hji'
              exact lt_irrefl _ hji
            have hf : ∀ S ⊆ Y, (if (e i).1 ∈ S then (1 : ℝ) else 0) =
                if (e i).1 ∈ S ∩ {(e i).1} then (1 : ℝ) else 0 := fun S _ => by simp
            have hg : ∀ S ⊆ Y, chainSize G P_fix Y e i S =
                chainSize G P_fix Y e i (S ∩ earlierSet Y e i) :=
              fun S _ => chainSize_depends_earlier G P_fix Y e i S
            rw [prodExpect_mul_of_depends_disjoint h1Y h2Y hdisj p hf hg,
              prodExpect_indicator_mem (e i).2 p]
            exact mul_le_mul_of_nonneg_left (hE_chain i) (by dsimp only [p]; positivity)
      _ = (Y.card : ℝ) * M / (t : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hEA_bound : prodExpect Y p (fun S => ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) ≤
      (A_keep.card : ℝ) * M := by
    rw [prodExpect_sum]
    calc
      ∑ a ∈ A_keep, prodExpect Y p (fun S => ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ))
          ≤ ∑ _a ∈ A_keep, M := by
            refine Finset.sum_le_sum fun a ha => ?_
            let y := (hA_nb a ha).choose
            have hy_mem : y ∈ P_fix ∪ Y := (hA_nb a ha).choose_spec.1
            by_cases hyY : y ∈ Y
            · have hEq : (fun S => ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) =
                  chainSize G P_fix Y e (e.symm ⟨y, hyY⟩) := by
                funext S
                unfold chainSize
                refine Finset.sum_congr rfl fun v _ => ?_
                simp only [aUnit, ha, hyY, ↓reduceDIte, y]
              rw [hEq]
              exact hE_chain (e.symm ⟨y, hyY⟩)
            · have hEq : (fun S => ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) = fun _ => (1 : ℝ) := by
                funext S
                have hpt : ∀ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ) = if v = y then 1 else 0 := by
                  intro v _
                  simp only [aUnit, ha, hyY, ↓reduceDIte, y]
                  split_ifs <;> simp
                rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
                simp only [hy_mem, ↓reduceIte]
              rw [hEq, prodExpect_const]
              linarith
      _ = (A_keep.card : ℝ) * M := by simp
  have hEW_bound : prodExpect Y p (fun S => ∑ w ∈ W_prev,
      ((D : ℝ) * (∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ)) +
        ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ))) ≤ (W_prev.card : ℝ) * K := by
    rw [prodExpect_sum]
    calc
      ∑ w ∈ W_prev, prodExpect Y p (fun S =>
          (D : ℝ) * (∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ)) +
            ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ))
          ≤ ∑ _w ∈ W_prev, K := by
            refine Finset.sum_le_sum fun w hw => ?_
            by_cases hkd : d ≤ (G.outN {w} ∩ Y).card
            · let T := (Finset.exists_subset_card_eq hkd).choose
              have hTspec := (Finset.exists_subset_card_eq hkd).choose_spec
              have hTsub : T ⊆ G.outN {w} ∩ Y := hTspec.1
              have hTY : T ⊆ Y := hTsub.trans Finset.inter_subset_right
              have hTcard : T.card = d := hTspec.2
              let idxT := Finset.univ.filter fun j : Fin Y.card => (e j).1 ∈ T
              have hne_idx : idxT.Nonempty := by
                rcases Finset.card_pos.1 (by omega : 0 < T.card) with ⟨z, hzT⟩
                refine ⟨e.symm ⟨z, hTY hzT⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
                simpa using hzT
              let j₀ := idxT.min' hne_idx
              have hEq : (fun S => (D : ℝ) * (∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ)) +
                    ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ)) =
                  fun S => (D : ℝ) * ((if Disjoint S T then (1 : ℝ) else 0) *
                    chainSize G P_fix Y e j₀ S) := by
                funext S
                have hp0 : ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ) = 0 :=
                  Finset.sum_eq_zero fun v _ => by
                    simp only [wPrivMult, hw, hkd, ↓reduceDIte, Nat.cast_zero]
                rw [hp0, add_zero]
                congr 1
                by_cases hdisjST : Disjoint S T
                · simp only [hdisjST, ↓reduceIte, one_mul, chainSize]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  simp only [wChainUnit, hw, hkd, hdisjST, hne_idx, ↓reduceDIte, ↓reduceIte,
                    T, idxT, j₀]
                · simp only [hdisjST, ↓reduceIte, zero_mul]
                  exact Finset.sum_eq_zero fun v _ => by
                    simp only [wChainUnit, hw, hkd, hdisjST, ↓reduceDIte, ↓reduceIte, T, Nat.cast_zero]
              rw [hEq, prodExpect_const_mul]
              have hdisj_T_Ear : Disjoint T (earlierSet Y e j₀) := by
                rw [Finset.disjoint_left]
                intro z hzT hzEar
                rcases mem_earlierSet.1 hzEar with ⟨k, hkj₀, rfl⟩
                have hk_in : k ∈ idxT := Finset.mem_filter.2 ⟨Finset.mem_univ _, hzT⟩
                exact not_le_of_gt hkj₀ (Finset.min'_le idxT k hk_in)
              have hf : ∀ S ⊆ Y, (if Disjoint S T then (1 : ℝ) else 0) =
                  if Disjoint (S ∩ T) T then (1 : ℝ) else 0 := fun S _ => by
                have hiff : Disjoint S T ↔ Disjoint (S ∩ T) T := by
                  simp only [Finset.disjoint_left, Finset.mem_inter]
                  exact ⟨fun h x hx => h hx.1, fun h x hxS hxT => h ⟨hxS, hxT⟩ hxT⟩
                simp [hiff]
              have hg : ∀ S ⊆ Y, chainSize G P_fix Y e j₀ S =
                  chainSize G P_fix Y e j₀ (S ∩ earlierSet Y e j₀) :=
                fun S _ => chainSize_depends_earlier G P_fix Y e j₀ S
              rw [prodExpect_mul_of_depends_disjoint hTY (earlierSet_subset Y e j₀) hdisj_T_Ear p hf hg,
                prodExpect_indicator_disjoint hTY p]
              simp_rw [h1mp, Finset.prod_const, hTcard]
              have htail := bernoulli_tail_le ht htd hd₀
              have hD_cast : (D : ℝ) = (d : ℝ) - 1 := by
                dsimp only [D]; rw [Nat.cast_sub (by omega), Nat.cast_one]
              have hmul : (D : ℝ) * (u ^ d * prodExpect Y p (chainSize G P_fix Y e j₀)) ≤
                  M * ((d : ℝ) - 1) * u ^ d := by
                have h1 : u ^ d * prodExpect Y p (chainSize G P_fix Y e j₀) ≤ u ^ d * M :=
                  mul_le_mul_of_nonneg_left (hE_chain j₀) (pow_nonneg hu_nn d)
                have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
                rw [hD_cast] at h2
                calc
                  (D : ℝ) * (u ^ d * prodExpect Y p (chainSize G P_fix Y e j₀))
                      = ((d : ℝ) - 1) * (u ^ d * prodExpect Y p (chainSize G P_fix Y e j₀)) := by rw [hD_cast]
                  _ ≤ ((d : ℝ) - 1) * (u ^ d * M) := h2
                  _ = M * ((d : ℝ) - 1) * u ^ d := by ring
              have hmul2 : M * ((d : ℝ) - 1) * u ^ d ≤ M * ((d₀ : ℝ) - 1) * u ^ d₀ := by
                have hM_nn : 0 ≤ M := by linarith
                have := mul_le_mul_of_nonneg_left htail hM_nn
                linarith
              linarith
            · have hsum_deg := hW_deg w hw
              have hsplit_O : G.outN {w} ∩ (P_fix ∪ Y) =
                  (G.outN {w} ∩ P_fix) ∪ (G.outN {w} ∩ Y) := Finset.inter_union_distrib_left _ _ _
              have hdisj_O : Disjoint (G.outN {w} ∩ P_fix) (G.outN {w} ∩ Y) :=
                hdisjPY.mono Finset.inter_subset_right Finset.inter_subset_right
              have hcard_O : (G.outN {w} ∩ (P_fix ∪ Y)).card =
                  (G.outN {w} ∩ P_fix).card + (G.outN {w} ∩ Y).card := by
                rw [hsplit_O, Finset.card_union_of_disjoint hdisj_O]
              have hfix : (G.outN {w} ∩ P_fix).Nonempty := Finset.card_pos.1 (by omega)
              let zf := hfix.choose
              have hzf_mem : zf ∈ P_fix ∪ Y :=
                Finset.mem_union_left _ (Finset.mem_inter.1 hfix.choose_spec).2
              let k := (G.outN {w} ∩ Y).card
              have hEq : (fun S => (D : ℝ) * (∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ)) +
                    ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ)) =
                  fun S => ((k - 1 : ℕ) : ℝ) * (if Disjoint S (G.outN {w} ∩ Y) then (1 : ℝ) else 0) := by
                funext S
                have hc0 : ∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ) = 0 :=
                  Finset.sum_eq_zero fun v _ => by
                    simp only [wChainUnit, hw, hkd, ↓reduceDIte, Nat.cast_zero]
                rw [hc0, mul_zero, zero_add]
                by_cases hdisjSY : Disjoint S (G.outN {w} ∩ Y)
                · simp only [hdisjSY, ↓reduceIte, mul_one]
                  have hpt : ∀ v ∈ P_fix ∪ Y,
                      (wPrivMult w S v : ℝ) = if v = zf then ((k - 1 : ℕ) : ℝ) else 0 := by
                    intro v _
                    simp only [wPrivMult, hw, hkd, hfix, hdisjSY, ↓reduceDIte, ↓reduceIte, zf, k]
                    split_ifs <;> simp
                  rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
                  simp only [hzf_mem, ↓reduceIte]
                · simp only [hdisjSY, ↓reduceIte, mul_zero]
                  exact Finset.sum_eq_zero fun v _ => by
                    simp only [wPrivMult, hw, hkd, hfix, hdisjSY, ↓reduceDIte, ↓reduceIte,
                      Nat.cast_zero]
              rw [hEq, prodExpect_const_mul, prodExpect_indicator_disjoint Finset.inter_subset_right p]
              simp_rw [h1mp, Finset.prod_const]
              rcases Nat.eq_zero_or_pos k with hk0 | hkpos
              · simp only [hk0, Nat.zero_sub, Nat.cast_zero, zero_mul]
                have hK_nn : 0 ≤ K := le_trans (mul_nonneg (by linarith) (pow_nonneg hu_nn t)) hK1
                exact hK_nn
              · have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                  rw [Nat.cast_sub hkpos, Nat.cast_one]
                rw [hk_cast]
                exact le_trans (bernoulli_peak_le ht hkpos) hK1
      _ = (W_prev.card : ℝ) * K := by simp
  have hE_eq : prodExpect Y p (fun S => ∑ v ∈ P_fix ∪ Y, (mS S v : ℝ)) =
      (P_fix.card : ℝ) +
      (D : ℝ) * prodExpect Y p (fun S =>
        ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) +
      (D : ℝ) * prodExpect Y p (fun S => ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) +
      prodExpect Y p (fun S => ∑ w ∈ W_prev,
        ((D : ℝ) * (∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ)) +
          ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ))) := by
    have hfn : (fun S => ∑ v ∈ P_fix ∪ Y, (mS S v : ℝ)) = fun S =>
        (((P_fix.card : ℝ) +
          (D : ℝ) * (∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S)) +
          (D : ℝ) * (∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ))) +
        (∑ w ∈ W_prev, ((D : ℝ) * (∑ v ∈ P_fix ∪ Y, (wChainUnit w S v : ℝ)) +
          ∑ v ∈ P_fix ∪ Y, (wPrivMult w S v : ℝ))) := funext hsplit
    rw [hfn, prodExpect_add, prodExpect_add, prodExpect_add, prodExpect_const,
      prodExpect_const_mul, prodExpect_const_mul]
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have h1 : (D : ℝ) * prodExpect Y p (fun S =>
      ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) ≤
      (Y.card : ℝ) * M * (D : ℝ) / (t : ℝ) := by
    calc
      (D : ℝ) * prodExpect Y p (fun S =>
          ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S)
          ≤ (D : ℝ) * ((Y.card : ℝ) * M / (t : ℝ)) := mul_le_mul_of_nonneg_left hEY_bound hD_nn
      _ = (Y.card : ℝ) * M * (D : ℝ) / (t : ℝ) := by ring
  have h2 : (D : ℝ) * prodExpect Y p (fun S => ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) ≤
      (A_keep.card : ℝ) * M * (D : ℝ) := by
    calc
      (D : ℝ) * prodExpect Y p (fun S => ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ))
          ≤ (D : ℝ) * ((A_keep.card : ℝ) * M) := mul_le_mul_of_nonneg_left hEA_bound hD_nn
      _ = (A_keep.card : ℝ) * M * (D : ℝ) := by ring
  linarith

/-- **Master Continuous Real-Weighted Poisson-Hazard Repair-Sampling Theorem (Unbounded `w_max`):**
Uses in-place weight increase (`w_S = w + addedWeight`) on `X_S = P_fix ∪ activeVerts(S)` (zero
vertex cloning, zero `-w(Y)` subtraction, 100% independent of `w_max`!), unifying both direct
`A`-sampling and 2-layer step-back `C`-sampling. -/
theorem realWeighted_repair_sampling_bound (G : Digraph V) {q : ℕ}
    (w : V → ℝ) (hw : ∀ v, (1 : ℝ) ≤ w v) {δ t E d₀ M K : ℝ}
    (hδ1 : 1 < δ) (ht : 0 < t) (htd : t ≤ d₀) (hd₀ : d₀ ≤ δ) (_hE_nn : 0 ≤ E)
    (P_fix Y W_prev A_keep : Finset V)
    (hdisjPY : Disjoint P_fix Y) (_hWP : W_prev ⊆ P_fix) (_hAP : A_keep ⊆ P_fix)
    (hPne : P_fix.Nonempty)
    (hP_deg : ∀ u ∈ P_fix, u ∉ W_prev → u ∉ A_keep → δ ≤ wSet w (G.outN {u} ∩ P_fix))
    (hW_deg : ∀ u ∈ W_prev, δ ≤ wSet w (G.outN {u} ∩ (P_fix ∪ Y)))
    (hA_nb : ∀ a ∈ A_keep, ∃ y ∈ P_fix ∪ Y, G.adj a y)
    (e : Fin Y.card ≃ {y : V // y ∈ Y})
    (hpeel : ∀ i : Fin Y.card, (G.outN {(e i).1} ∩ P_fix).Nonempty ∨
      (0 < E ∧ E ≤ wSet w (G.outN {(e i).1} ∩ earlierSet Y e i)))
    (hM2 : 2 ≤ M)
    (hp_lt1 : Real.exp (-E / t) < 1)
    (hM_rec : 1 / (1 - Real.exp (-E / t)) ≤ M)
    (hK1 : t * Real.exp (-1) ≤ K)
    (hK2 : M * d₀ * Real.exp (-d₀ / t) ≤ K)
    (hord : ∀ (X_S : Finset V), X_S ⊆ P_fix ∪ Y → X_S.Nonempty →
      ∀ w' : {x : V // x ∈ X_S} → ℝ, (∀ x, (1 : ℝ) ≤ w' x) →
      (∀ x, δ - 1 ≤ wOutDeg (G.induce X_S) w' x) → (q : ℝ) * (δ - 1) + 1 ≤ totalWeight w') :
    (q : ℝ) * (δ - 1) + 1 ≤
      wSet w (P_fix ∪ Y) + (A_keep.card : ℝ) * M * (δ - 1) +
        (wSet w Y / t) * M * (δ - 1) + (W_prev.card : ℝ) * K := by
  let D : ℝ := δ - 1
  have hD_pos : 0 < D := sub_pos.2 hδ1
  let p : V → ℝ := fun y => 1 - Real.exp (-w y / t)
  have hp_valid : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1 := fun y _ => by
    dsimp only [p]
    have hwy : 0 ≤ w y / t := div_nonneg (le_trans zero_le_one (hw y)) (le_of_lt ht)
    have hexp_le : Real.exp (-w y / t) ≤ 1 := by
      have : -w y / t ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.2 hwy
      exact Real.exp_le_one_iff.2 this
    exact ⟨by linarith, by linarith [Real.exp_pos (-w y / t)]⟩
  have h1mp : ∀ y : V, 1 - p y = Real.exp (-w y / t) := fun y => by dsimp only [p]; ring
  have hprod_exp : ∀ Z : Finset V, ∏ z ∈ Z, (1 - p z) = Real.exp (-wSet w Z / t) := by
    intro Z
    simp_rw [h1mp]
    rw [← Real.exp_sum]
    congr 1
    unfold wSet
    simp_rw [neg_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  have hpm_nn : 0 ≤ Real.exp (-E / t) := le_of_lt (Real.exp_pos _)
  have hmiss : ∀ i : Fin Y.card, (G.outN {(e i).1} ∩ P_fix).Nonempty ∨
      ((earlierNb G Y e i).Nonempty ∧
        ∏ z ∈ (earlierNb G Y e i).image (fun j => (e j).1), (1 - p z) ≤ Real.exp (-E / t)) := by
    intro i
    rcases hpeel i with hfix | ⟨hE_pos, hwE⟩
    · exact Or.inl hfix
    · right
      have himg := image_earlierNb_eq G Y e i
      have hne_img : ((earlierNb G Y e i).image (fun j => (e j).1)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [himg] at hemp
        rw [hemp] at hwE
        simp [wSet] at hwE
        linarith
      refine ⟨Finset.image_nonempty.1 hne_img, ?_⟩
      rw [hprod_exp, himg]
      apply Real.exp_le_exp.2
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hwE (le_of_lt ht))
  have hnonemp : ∀ i : Fin Y.card,
      (G.outN {(e i).1} ∩ P_fix).Nonempty ∨ (earlierNb G Y e i).Nonempty := fun i =>
    (hmiss i).imp id And.left
  have hE_chain : ∀ i : Fin Y.card, prodExpect Y p (chainSize G P_fix Y e i) ≤ M :=
    prodExpect_chainSize_le G P_fix Y e p hp_valid hpm_nn hp_lt1 hM2 hM_rec hmiss
  let aUnit : V → Finset V → V → ℕ := fun a S v =>
    if ha : a ∈ A_keep then
      let y := (hA_nb a ha).choose
      if hyY : y ∈ Y then chainUnits G P_fix Y e (e.symm ⟨y, hyY⟩) S v
      else if v = y then 1 else 0
    else 0
  let wChainUnit : V → Finset V → V → ℕ := fun u S v =>
    if hu : u ∈ W_prev then
      if hκ : δ ≤ wSet w (G.outN {u} ∩ Y) then
        if Disjoint S (G.outN {u} ∩ Y) then
          let idx := Finset.univ.filter fun j : Fin Y.card => (e j).1 ∈ G.outN {u} ∩ Y
          if hne : idx.Nonempty then chainUnits G P_fix Y e (idx.min' hne) S v else 0
        else 0
      else 0
    else 0
  let wPrivW : V → Finset V → V → ℝ := fun u S v =>
    if hu : u ∈ W_prev then
      if hκ : δ ≤ wSet w (G.outN {u} ∩ Y) then 0
      else if hfix : (G.outN {u} ∩ P_fix).Nonempty then
        if Disjoint S (G.outN {u} ∩ Y) then
          if v = hfix.choose then wSet w (G.outN {u} ∩ Y) else 0
        else 0
      else 0
    else 0
  let totUnits : Finset V → V → ℕ := fun S v =>
    (∑ i : Fin Y.card, if (e i).1 ∈ S then chainUnits G P_fix Y e i S v else 0) +
    (∑ a ∈ A_keep, aUnit a S v) +
    (∑ u ∈ W_prev, wChainUnit u S v)
  let addW : Finset V → V → ℝ := fun S v =>
    D * (totUnits S v : ℝ) + ∑ u ∈ W_prev, wPrivW u S v
  have hpriv_nn : ∀ u S v, 0 ≤ wPrivW u S v := fun u S v => by
    dsimp only [wPrivW]
    split_ifs
    all_goals first | exact le_rfl | exact wSet_nonneg (fun z _ => le_trans zero_le_one (hw z))
  have hadd_nn : ∀ S v, 0 ≤ addW S v := fun S v =>
    add_nonneg (mul_nonneg (le_of_lt hD_pos) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun u _ => hpriv_nn u S v)
  -- Step 1: For EVERY `S ⊆ Y`, set `X_S := P_fix ∪ (Y.filter (fun v => 0 < totUnits S v))`,
  -- weight `w' x := w x.1 + addW S x.1`, and apply `hord`!
  have hreal_lower : ∀ S ⊆ Y,
      (q : ℝ) * D + 1 ≤ wSet w (P_fix ∪ Y) + ∑ v ∈ P_fix ∪ Y, addW S v := by
    intro S hSY
    let X_S : Finset V := P_fix ∪ Y.filter (fun v => 0 < totUnits S v)
    have hXS_sub : X_S ⊆ P_fix ∪ Y := Finset.union_subset_union_right (Finset.filter_subset _ Y)
    have hXS_ne : X_S.Nonempty := hPne.mono Finset.subset_union_left
    let w' : {x : V // x ∈ X_S} → ℝ := fun x => w x.1 + addW S x.1
    have hw'_ge : ∀ x : {x : V // x ∈ X_S}, (1 : ℝ) ≤ w' x := fun x => by
      dsimp only [w']; linarith [hw x.1, hadd_nn S x.1]
    have hmemS_unit : ∀ z ∈ S, 1 ≤ totUnits S z := by
      intro z hzS
      have hzY : z ∈ Y := hSY hzS
      let iz := e.symm ⟨z, hzY⟩
      have hiz : (e iz).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzY⟩)
      have h1 : (if (e iz).1 ∈ S then chainUnits G P_fix Y e iz S z else 0) ≤
          ∑ i : Fin Y.card, if (e i).1 ∈ S then chainUnits G P_fix Y e i S z else 0 :=
        Finset.single_le_sum (f := fun i : Fin Y.card =>
          if (e i).1 ∈ S then chainUnits G P_fix Y e i S z else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ iz)
      rw [hiz] at h1
      simp only [hzS, ↓reduceIte] at h1
      have hself := hiz ▸ chainUnits_self_pos G P_fix Y e iz S
      dsimp only [totUnits]
      omega
    have htot_ge_D : ∀ (u0 : {x : V // x ∈ X_S}) (z : V),
        z ∈ G.outN {u0.1} ∩ (P_fix ∪ Y) → 1 ≤ totUnits S z →
        D ≤ wOutDeg (G.induce X_S) w' u0 := by
      intro u0 z hz ht1
      have hzX : z ∈ X_S := by
        rcases Finset.mem_union.1 (Finset.mem_inter.1 hz).2 with hzP | hzY
        · exact Finset.mem_union_left _ hzP
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hzY, by omega⟩)
      have hz_out : (⟨z, hzX⟩ : {x : V // x ∈ X_S}) ∈ (G.induce X_S).outN {u0} := by
        rcases G.mem_outN.1 (Finset.mem_inter.1 hz).1 with ⟨a, ha, haz⟩
        rw [Finset.mem_singleton] at ha
        exact (G.induce X_S).mem_outN.2 ⟨u0, Finset.mem_singleton_self u0, show G.adj u0.1 z from ha ▸ haz⟩
      have h1 : w' ⟨z, hzX⟩ ≤ wOutDeg (G.induce X_S) w' u0 :=
        Finset.single_le_sum (fun x _ => le_trans zero_le_one (hw'_ge x)) hz_out
      have h2 : D ≤ w' ⟨z, hzX⟩ := by
        dsimp only [w', addW]
        have ht1r : (1 : ℝ) ≤ (totUnits S z : ℝ) := by exact_mod_cast ht1
        have hpriv := Finset.sum_nonneg (s := W_prev) fun u _ => hpriv_nn u S z
        nlinarith [hw z]
      exact le_trans h2 h1
    have hdeg' : ∀ u0 : {x : V // x ∈ X_S}, D ≤ wOutDeg (G.induce X_S) w' u0 := by
      intro u0
      by_cases huP : u0.1 ∈ P_fix
      · by_cases huW : u0.1 ∈ W_prev
        · by_cases hκ : δ ≤ wSet w (G.outN {u0.1} ∩ Y)
          · by_cases hdisjSY : Disjoint S (G.outN {u0.1} ∩ Y)
            · let idx := Finset.univ.filter fun j : Fin Y.card => (e j).1 ∈ G.outN {u0.1} ∩ Y
              have hne_idx : idx.Nonempty := by
                have hneY : (G.outN {u0.1} ∩ Y).Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  rw [hemp] at hκ; simp [wSet] at hκ; linarith
                rcases hneY with ⟨z, hz⟩
                refine ⟨e.symm ⟨z, (Finset.mem_inter.1 hz).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
                simpa using hz
              let j₀ := idx.min' hne_idx
              have hj₀_mem : (e j₀).1 ∈ G.outN {u0.1} ∩ Y :=
                (Finset.mem_filter.1 (Finset.min'_mem idx hne_idx)).2
              apply htot_ge_D u0 (e j₀).1
                (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hj₀_mem).1, Finset.mem_union_right _ (e j₀).2⟩)
              have h1 : wChainUnit u0.1 S (e j₀).1 ≤ ∑ u ∈ W_prev, wChainUnit u S (e j₀).1 :=
                Finset.single_le_sum (f := fun u => wChainUnit u S (e j₀).1)
                  (fun _ _ => Nat.zero_le _) huW
              have h2 : wChainUnit u0.1 S (e j₀).1 = chainUnits G P_fix Y e j₀ S (e j₀).1 := by
                simp only [wChainUnit, huW, hκ, hdisjSY, hne_idx, ↓reduceDIte, ↓reduceIte, idx, j₀]
              have hself := chainUnits_self_pos G P_fix Y e j₀ S
              dsimp only [totUnits]; omega
            · rw [Finset.not_disjoint_iff] at hdisjSY
              rcases hdisjSY with ⟨z, hzS, hzOY⟩
              rcases Finset.mem_inter.1 hzOY with ⟨hO, hY⟩
              exact htot_ge_D u0 z (Finset.mem_inter.2 ⟨hO, Finset.mem_union_right _ hY⟩)
                (hmemS_unit z hzS)
          · by_cases hdisjSY : Disjoint S (G.outN {u0.1} ∩ Y)
            · have hsum_deg := hW_deg u0.1 huW
              have hsplit_O : G.outN {u0.1} ∩ (P_fix ∪ Y) =
                  (G.outN {u0.1} ∩ P_fix) ∪ (G.outN {u0.1} ∩ Y) := Finset.inter_union_distrib_left _ _ _
              have hdisj_O : Disjoint (G.outN {u0.1} ∩ P_fix) (G.outN {u0.1} ∩ Y) :=
                hdisjPY.mono Finset.inter_subset_right Finset.inter_subset_right
              have hw_O : wSet w (G.outN {u0.1} ∩ (P_fix ∪ Y)) =
                  wSet w (G.outN {u0.1} ∩ P_fix) + wSet w (G.outN {u0.1} ∩ Y) := by
                unfold wSet; rw [hsplit_O, Finset.sum_union hdisj_O]
              have hfix : (G.outN {u0.1} ∩ P_fix).Nonempty := by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty] at hemp
                have h0 : wSet w (G.outN {u0.1} ∩ P_fix) = 0 := by rw [hemp]; simp [wSet]
                rw [h0, zero_add] at hw_O; push Not at hκ; linarith
              let zf := hfix.choose
              have hzf_mem : zf ∈ G.outN {u0.1} ∩ P_fix := hfix.choose_spec
              have hsubP : G.outN {u0.1} ∩ P_fix ⊆ G.outN {u0.1} ∩ X_S :=
                Finset.inter_subset_inter_left Finset.subset_union_left
              have hge_P : wSet w (G.outN {u0.1} ∩ P_fix) + wSet w (G.outN {u0.1} ∩ Y) ≤
                  wSet (fun v => w v + addW S v) (G.outN {u0.1} ∩ P_fix) := by
                have hpt : ∀ y ∈ G.outN {u0.1} ∩ P_fix,
                    w y + (if y = zf then wSet w (G.outN {u0.1} ∩ Y) else 0) ≤ w y + addW S y := by
                  intro y _
                  have h1 : wPrivW u0.1 S y ≤ ∑ u ∈ W_prev, wPrivW u S y :=
                    Finset.single_le_sum (f := fun u => wPrivW u S y)
                      (fun u _ => hpriv_nn u S y) huW
                  have h2 : wPrivW u0.1 S y =
                      if y = zf then wSet w (G.outN {u0.1} ∩ Y) else 0 := by
                    simp only [wPrivW, huW, hκ, hfix, hdisjSY, ↓reduceDIte, ↓reduceIte, zf]
                  dsimp only [addW]
                  have hDnn : 0 ≤ D * (totUnits S y : ℝ) :=
                    mul_nonneg (le_of_lt hD_pos) (Nat.cast_nonneg _)
                  linarith
                unfold wSet
                calc
                  ∑ y ∈ G.outN {u0.1} ∩ P_fix, w y + ∑ y ∈ G.outN {u0.1} ∩ Y, w y
                      = ∑ y ∈ G.outN {u0.1} ∩ P_fix,
                          (w y + if y = zf then wSet w (G.outN {u0.1} ∩ Y) else 0) := by
                        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
                        simp only [hzf_mem, ↓reduceIte]; rfl
                  _ ≤ ∑ y ∈ G.outN {u0.1} ∩ P_fix, (w y + addW S y) := Finset.sum_le_sum hpt
              have hEq_ind : wOutDeg (G.induce X_S) w' u0 =
                  wSet (fun v => w v + addW S v) (G.outN {u0.1} ∩ X_S) :=
                wOutDeg_induce_eq G X_S (fun v => w v + addW S v) u0
              rw [hEq_ind]
              have hmono : wSet (fun v => w v + addW S v) (G.outN {u0.1} ∩ P_fix) ≤
                  wSet (fun v => w v + addW S v) (G.outN {u0.1} ∩ X_S) :=
                wSet_mono hsubP fun y _ => by linarith [hw y, hadd_nn S y]
              linarith
            · rw [Finset.not_disjoint_iff] at hdisjSY
              rcases hdisjSY with ⟨z, hzS, hzOY⟩
              rcases Finset.mem_inter.1 hzOY with ⟨hO, hY⟩
              exact htot_ge_D u0 z (Finset.mem_inter.2 ⟨hO, Finset.mem_union_right _ hY⟩)
                (hmemS_unit z hzS)
        · by_cases huA : u0.1 ∈ A_keep
          · let y := (hA_nb u0.1 huA).choose
            have hy_spec := (hA_nb u0.1 huA).choose_spec
            have hy_mem : y ∈ G.outN {u0.1} ∩ (P_fix ∪ Y) :=
              Finset.mem_inter.2 ⟨G.mem_outN.2 ⟨u0.1, Finset.mem_singleton_self _, hy_spec.2⟩, hy_spec.1⟩
            apply htot_ge_D u0 y hy_mem
            have h1 : aUnit u0.1 S y ≤ ∑ a ∈ A_keep, aUnit a S y :=
              Finset.single_le_sum (f := fun a => aUnit a S y) (fun _ _ => Nat.zero_le _) huA
            have h2 : 1 ≤ aUnit u0.1 S y := by
              simp only [aUnit, huA, ↓reduceDIte]
              by_cases hyY : y ∈ Y
              · simp only [hyY, ↓reduceDIte, y]
                have heq : (e (e.symm ⟨y, hyY⟩)).1 = y :=
                  congrArg Subtype.val (e.apply_symm_apply ⟨y, hyY⟩)
                have hpos := chainUnits_self_pos G P_fix Y e (e.symm ⟨y, hyY⟩) S
                rw [heq] at hpos
                exact hpos
              · simp only [hyY, ↓reduceDIte, ↓reduceIte, y, le_rfl]
            dsimp only [totUnits]; omega
          · have hdegP := hP_deg u0.1 huP huW huA
            have hsubP : G.outN {u0.1} ∩ P_fix ⊆ G.outN {u0.1} ∩ X_S :=
              Finset.inter_subset_inter_left Finset.subset_union_left
            rw [wOutDeg_induce_eq G X_S (fun v => w v + addW S v) u0]
            have h1 : wSet w (G.outN {u0.1} ∩ P_fix) ≤
                wSet (fun v => w v + addW S v) (G.outN {u0.1} ∩ P_fix) :=
              Finset.sum_le_sum fun y _ => by linarith [hadd_nn S y]
            have h2 : wSet (fun v => w v + addW S v) (G.outN {u0.1} ∩ P_fix) ≤
                wSet (fun v => w v + addW S v) (G.outN {u0.1} ∩ X_S) :=
              wSet_mono hsubP fun y _ => by linarith [hw y, hadd_nn S y]
            linarith
      · have hfilt : u0.1 ∈ Y.filter (fun v => 0 < totUnits S v) :=
          (Finset.mem_union.1 u0.2).resolve_left huP
        rcases Finset.mem_filter.1 hfilt with ⟨huY, htot_pos⟩
        have hex_chain : ∃ (i : Fin Y.card),
            0 < chainUnits G P_fix Y e i S u0.1 ∧
            ∀ v : V, chainUnits G P_fix Y e i S v ≤ totUnits S v := by
          dsimp only [totUnits] at htot_pos
          by_cases h1 : 0 < ∑ i : Fin Y.card, if (e i).1 ∈ S then chainUnits G P_fix Y e i S u0.1 else 0
          · rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1) with ⟨i, _, hi⟩
            have hiS : (e i).1 ∈ S := by
              by_contra h
              simp only [h, ↓reduceIte] at hi
              exact hi rfl
            have hipos : 0 < chainUnits G P_fix Y e i S u0.1 := by
              simp only [hiS, ↓reduceIte] at hi
              omega
            refine ⟨i, hipos, fun v => ?_⟩
            have hle := Finset.single_le_sum (f := fun j : Fin Y.card =>
              if (e j).1 ∈ S then chainUnits G P_fix Y e j S v else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            simp only [hiS, ↓reduceIte] at hle
            dsimp only [totUnits]; omega
          · by_cases h2 : 0 < ∑ a ∈ A_keep, aUnit a S u0.1
            · rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h2) with ⟨a, ha, ha_nz⟩
              have ha_def := ha_nz
              simp only [aUnit, ha, ↓reduceDIte] at ha_def
              split_ifs at ha_def with hyY heq
              · let i := e.symm ⟨(hA_nb a ha).choose, hyY⟩
                refine ⟨i, by dsimp only [i]; omega, fun v => ?_⟩
                have hle := Finset.single_le_sum (f := fun a' => aUnit a' S v)
                  (fun _ _ => Nat.zero_le _) ha
                have ha_eq : aUnit a S v = chainUnits G P_fix Y e i S v := by
                  simp only [aUnit, ha, hyY, ↓reduceDIte, i]
                dsimp only [totUnits]; omega
              · exfalso
                have hyP : (hA_nb a ha).choose ∈ P_fix :=
                  ((hA_nb a ha).choose_spec.1 |> Finset.mem_union.1).resolve_right hyY
                exact huP (heq ▸ hyP)
              · exact absurd rfl ha_def
            · have h3 : 0 < ∑ u ∈ W_prev, wChainUnit u S u0.1 := by omega
              rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h3) with ⟨u, hu, hu_nz⟩
              have hu_def := hu_nz
              simp only [wChainUnit, hu, ↓reduceDIte] at hu_def
              split_ifs at hu_def with hκ hdisjSY hne
              · let idx := Finset.univ.filter fun j : Fin Y.card => (e j).1 ∈ G.outN {u} ∩ Y
                let i := idx.min' hne
                refine ⟨i, by dsimp only [idx, i]; omega, fun v => ?_⟩
                have hle := Finset.single_le_sum (f := fun u' => wChainUnit u' S v)
                  (fun _ _ => Nat.zero_le _) hu
                have hu_eq : wChainUnit u S v = chainUnits G P_fix Y e i S v := by
                  simp only [wChainUnit, hu, hκ, hdisjSY, hne, ↓reduceDIte, ↓reduceIte, idx, i]
                dsimp only [totUnits]; omega
              all_goals exact absurd rfl hu_def
        rcases hex_chain with ⟨i, hipos, hile⟩
        rcases chainUnits_valid_disjoint G P_fix Y hdisjPY e hnonemp i S huY hipos with
          ⟨z, hz, hz1 | hzS⟩
        · exact htot_ge_D u0 z hz (le_trans hz1 (hile z))
        · exact htot_ge_D u0 z hz (hmemS_unit z hzS)
    have hW_ge := hord X_S hXS_sub hXS_ne w' hw'_ge hdeg'
    have hW_le : totalWeight w' ≤ wSet w (P_fix ∪ Y) + ∑ v ∈ P_fix ∪ Y, addW S v := by
      rw [totalWeight_induce_eq X_S (fun v => w v + addW S v)]
      unfold wSet
      rw [Finset.sum_add_distrib]
      have h1 : ∑ v ∈ X_S, w v ≤ ∑ v ∈ P_fix ∪ Y, w v :=
        Finset.sum_le_sum_of_subset_of_nonneg hXS_sub fun v _ _ => le_trans zero_le_one (hw v)
      have h2 : ∑ v ∈ X_S, addW S v ≤ ∑ v ∈ P_fix ∪ Y, addW S v :=
        Finset.sum_le_sum_of_subset_of_nonneg hXS_sub fun v _ _ => hadd_nn S v
      linarith
    linarith
  -- Step 2: Take expectations over `S ⊆ Y`
  have hE_lower : (q : ℝ) * D + 1 ≤
      wSet w (P_fix ∪ Y) + prodExpect Y p (fun S => ∑ v ∈ P_fix ∪ Y, addW S v) := by
    rw [← prodExpect_const Y p (wSet w (P_fix ∪ Y)), ← prodExpect_add,
      ← prodExpect_const Y p ((q : ℝ) * D + 1)]
    exact prodExpect_mono hp_valid hreal_lower
  have hsplit : ∀ S : Finset V,
      ∑ v ∈ P_fix ∪ Y, addW S v =
        D * (∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) +
        D * (∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) +
        ∑ u ∈ W_prev, (D * (∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ)) +
          ∑ v ∈ P_fix ∪ Y, wPrivW u S v) := by
    intro S
    have h1 : ∀ v : V, addW S v =
        D * (∑ i : Fin Y.card, if (e i).1 ∈ S then (chainUnits G P_fix Y e i S v : ℝ) else 0) +
        D * (∑ a ∈ A_keep, (aUnit a S v : ℝ)) +
        (D * (∑ u ∈ W_prev, (wChainUnit u S v : ℝ)) + ∑ u ∈ W_prev, wPrivW u S v) := by
      intro v
      dsimp only [addW, totUnits]
      push_cast
      ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hYsum : ∑ v ∈ P_fix ∪ Y, D *
          (∑ i : Fin Y.card, if (e i).1 ∈ S then (chainUnits G P_fix Y e i S v : ℝ) else 0) =
        D * ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiS : (e i).1 ∈ S
      · simp [hiS, chainSize]
      · simp [hiS]
    have hAsum : ∑ v ∈ P_fix ∪ Y, D * (∑ a ∈ A_keep, (aUnit a S v : ℝ)) =
        D * ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hW1 : ∑ v ∈ P_fix ∪ Y, D * ∑ u ∈ W_prev, (wChainUnit u S v : ℝ) =
        ∑ u ∈ W_prev, D * ∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    have hW2 : ∑ v ∈ P_fix ∪ Y, ∑ u ∈ W_prev, wPrivW u S v =
        ∑ u ∈ W_prev, ∑ v ∈ P_fix ∪ Y, wPrivW u S v := Finset.sum_comm
    rw [hYsum, hAsum, hW1, hW2]
  have hEY_bound : prodExpect Y p (fun S =>
      ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) ≤
      (wSet w Y / t) * M := by
    rw [prodExpect_sum]
    have hM_nn : 0 ≤ M := by linarith
    calc
      ∑ i : Fin Y.card, prodExpect Y p
          (fun S => (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S)
          ≤ ∑ i : Fin Y.card, (w (e i).1 / t) * M := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1Y : {(e i).1} ⊆ Y := Finset.singleton_subset_iff.2 (e i).2
            have h2Y : earlierSet Y e i ⊆ Y := earlierSet_subset Y e i
            have hdisj : Disjoint {(e i).1} (earlierSet Y e i) := by
              rw [Finset.disjoint_singleton_left]
              intro h
              rcases mem_earlierSet.1 h with ⟨j, hji, hEq⟩
              have hji' : j = i := e.injective (Subtype.ext hEq)
              subst hji'
              exact lt_irrefl _ hji
            have hf : ∀ S ⊆ Y, (if (e i).1 ∈ S then (1 : ℝ) else 0) =
                if (e i).1 ∈ S ∩ {(e i).1} then (1 : ℝ) else 0 := fun S _ => by simp
            have hg : ∀ S ⊆ Y, chainSize G P_fix Y e i S =
                chainSize G P_fix Y e i (S ∩ earlierSet Y e i) :=
              fun S _ => chainSize_depends_earlier G P_fix Y e i S
            rw [prodExpect_mul_of_depends_disjoint h1Y h2Y hdisj p hf hg,
              prodExpect_indicator_mem (e i).2 p]
            have hp_le : p (e i).1 ≤ w (e i).1 / t := by
              dsimp only [p]
              have := one_sub_exp_neg_le (w (e i).1 / t)
              simpa [neg_div] using this
            have hcs_nn : 0 ≤ prodExpect Y p (chainSize G P_fix Y e i) := by
              rw [← prodExpect_const Y p 0]
              exact prodExpect_mono hp_valid fun S _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            exact mul_le_mul hp_le (hE_chain i) hcs_nn
              (div_nonneg (le_trans zero_le_one (hw _)) (le_of_lt ht))
      _ = (wSet w Y / t) * M := by
            rw [← Finset.sum_mul, ← Finset.sum_div]
            congr 2
            unfold wSet
            rw [← Finset.sum_attach Y w, ← Finset.univ_eq_attach]
            exact Fintype.sum_equiv e (fun i => w (e i).1) (fun y => w y.1) (fun _ => rfl)
  have hEA_bound : prodExpect Y p (fun S => ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) ≤
      (A_keep.card : ℝ) * M := by
    rw [prodExpect_sum]
    calc
      ∑ a ∈ A_keep, prodExpect Y p (fun S => ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ))
          ≤ ∑ _a ∈ A_keep, M := by
            refine Finset.sum_le_sum fun a ha => ?_
            let y := (hA_nb a ha).choose
            have hy_mem : y ∈ P_fix ∪ Y := (hA_nb a ha).choose_spec.1
            by_cases hyY : y ∈ Y
            · have hEq : (fun S => ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) =
                  chainSize G P_fix Y e (e.symm ⟨y, hyY⟩) := by
                funext S
                unfold chainSize
                refine Finset.sum_congr rfl fun v _ => ?_
                simp only [aUnit, ha, hyY, ↓reduceDIte, y]
              rw [hEq]
              exact hE_chain (e.symm ⟨y, hyY⟩)
            · have hEq : (fun S => ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) = fun _ => (1 : ℝ) := by
                funext S
                have hpt : ∀ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ) = if v = y then 1 else 0 := by
                  intro v _
                  simp only [aUnit, ha, hyY, ↓reduceDIte, y]
                  split_ifs <;> simp
                rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
                simp only [hy_mem, ↓reduceIte]
              rw [hEq, prodExpect_const]
              linarith
      _ = (A_keep.card : ℝ) * M := by simp
  have hEW_bound : prodExpect Y p (fun S => ∑ u ∈ W_prev,
      (D * (∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ)) +
        ∑ v ∈ P_fix ∪ Y, wPrivW u S v)) ≤ (W_prev.card : ℝ) * K := by
    rw [prodExpect_sum]
    calc
      ∑ u ∈ W_prev, prodExpect Y p (fun S =>
          D * (∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ)) + ∑ v ∈ P_fix ∪ Y, wPrivW u S v)
          ≤ ∑ _u ∈ W_prev, K := by
            refine Finset.sum_le_sum fun u hu => ?_
            by_cases hκ : δ ≤ wSet w (G.outN {u} ∩ Y)
            · let T := G.outN {u} ∩ Y
              have hTY : T ⊆ Y := Finset.inter_subset_right
              let idx := Finset.univ.filter fun j : Fin Y.card => (e j).1 ∈ T
              have hne_idx : idx.Nonempty := by
                have hTne : T.Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  have h0 : wSet w T = 0 := by simp [hemp, wSet]
                  linarith
                rcases hTne with ⟨z, hzT⟩
                refine ⟨e.symm ⟨z, hTY hzT⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
                simpa using hzT
              let j₀ := idx.min' hne_idx
              have hEq : (fun S => D * (∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ)) +
                    ∑ v ∈ P_fix ∪ Y, wPrivW u S v) =
                  fun S => D * ((if Disjoint S T then (1 : ℝ) else 0) *
                    chainSize G P_fix Y e j₀ S) := by
                funext S
                have hp0 : ∑ v ∈ P_fix ∪ Y, wPrivW u S v = 0 :=
                  Finset.sum_eq_zero fun v _ => by
                    simp only [wPrivW, hu, hκ, ↓reduceDIte]
                rw [hp0, add_zero]
                congr 1
                by_cases hdisjST : Disjoint S T
                · simp only [hdisjST, ↓reduceIte, one_mul, chainSize]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  simp only [wChainUnit, hu, hκ, hdisjST, hne_idx, ↓reduceDIte, ↓reduceIte, T, idx, j₀]
                · simp only [hdisjST, ↓reduceIte, zero_mul]
                  exact Finset.sum_eq_zero fun v _ => by
                    simp only [wChainUnit, hu, hκ, hdisjST, ↓reduceDIte, ↓reduceIte, T, Nat.cast_zero]
              rw [hEq, prodExpect_const_mul]
              have hdisj_T_Ear : Disjoint T (earlierSet Y e j₀) := by
                rw [Finset.disjoint_left]
                intro z hzT hzEar
                rcases mem_earlierSet.1 hzEar with ⟨k, hkj₀, rfl⟩
                have hk_in : k ∈ idx := Finset.mem_filter.2 ⟨Finset.mem_univ _, hzT⟩
                exact not_le_of_gt hkj₀ (Finset.min'_le idx k hk_in)
              have hf : ∀ S ⊆ Y, (if Disjoint S T then (1 : ℝ) else 0) =
                  if Disjoint (S ∩ T) T then (1 : ℝ) else 0 := fun S _ => by
                have hiff : Disjoint S T ↔ Disjoint (S ∩ T) T := by
                  simp only [Finset.disjoint_left, Finset.mem_inter]
                  exact ⟨fun h x hx => h hx.1, fun h x hxS hxT => h ⟨hxS, hxT⟩ hxT⟩
                simp [hiff]
              have hg : ∀ S ⊆ Y, chainSize G P_fix Y e j₀ S =
                  chainSize G P_fix Y e j₀ (S ∩ earlierSet Y e j₀) :=
                fun S _ => chainSize_depends_earlier G P_fix Y e j₀ S
              rw [prodExpect_mul_of_depends_disjoint hTY (earlierSet_subset Y e j₀) hdisj_T_Ear p hf hg,
                prodExpect_indicator_disjoint hTY p, hprod_exp]
              have hexp_le : Real.exp (-wSet w T / t) ≤ Real.exp (-δ / t) := by
                apply Real.exp_le_exp.2
                rw [neg_div, neg_div]
                exact neg_le_neg (div_le_div_of_nonneg_right hκ (le_of_lt ht))
              have hM_nn : 0 ≤ M := by linarith
              have hcs_nn : 0 ≤ prodExpect Y p (chainSize G P_fix Y e j₀) := by
                rw [← prodExpect_const Y p 0]
                exact prodExpect_mono hp_valid fun S _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              have h1 : Real.exp (-wSet w T / t) * prodExpect Y p (chainSize G P_fix Y e j₀) ≤
                  Real.exp (-δ / t) * M :=
                mul_le_mul hexp_le (hE_chain j₀) hcs_nn (le_of_lt (Real.exp_pos _))
              have h2 : D * (Real.exp (-δ / t) * M) ≤ M * (δ * Real.exp (-δ / t)) := by
                have hD_le : D ≤ δ := by dsimp only [D]; linarith
                calc
                  D * (Real.exp (-δ / t) * M) ≤ δ * (Real.exp (-δ / t) * M) :=
                    mul_le_mul_of_nonneg_right hD_le (mul_nonneg (le_of_lt (Real.exp_pos _)) hM_nn)
                  _ = M * (δ * Real.exp (-δ / t)) := by ring
              have h3 : M * (δ * Real.exp (-δ / t)) ≤ M * (d₀ * Real.exp (-d₀ / t)) :=
                mul_le_mul_of_nonneg_left (mul_exp_neg_div_antitone ht htd hd₀) hM_nn
              have h0 := mul_le_mul_of_nonneg_left h1 (le_of_lt hD_pos)
              linarith
            · have hsum_deg := hW_deg u hu
              have hsplit_O : G.outN {u} ∩ (P_fix ∪ Y) =
                  (G.outN {u} ∩ P_fix) ∪ (G.outN {u} ∩ Y) := Finset.inter_union_distrib_left _ _ _
              have hdisj_O : Disjoint (G.outN {u} ∩ P_fix) (G.outN {u} ∩ Y) :=
                hdisjPY.mono Finset.inter_subset_right Finset.inter_subset_right
              have hw_O : wSet w (G.outN {u} ∩ (P_fix ∪ Y)) =
                  wSet w (G.outN {u} ∩ P_fix) + wSet w (G.outN {u} ∩ Y) := by
                unfold wSet; rw [hsplit_O, Finset.sum_union hdisj_O]
              have hfix : (G.outN {u} ∩ P_fix).Nonempty := by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty] at hemp
                have h0 : wSet w (G.outN {u} ∩ P_fix) = 0 := by rw [hemp]; simp [wSet]
                rw [h0, zero_add] at hw_O; push Not at hκ; linarith
              let zf := hfix.choose
              have hzf_mem : zf ∈ P_fix ∪ Y :=
                Finset.mem_union_left _ (Finset.mem_inter.1 hfix.choose_spec).2
              let κ := wSet w (G.outN {u} ∩ Y)
              have hEq : (fun S => D * (∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ)) +
                    ∑ v ∈ P_fix ∪ Y, wPrivW u S v) =
                  fun S => κ * (if Disjoint S (G.outN {u} ∩ Y) then (1 : ℝ) else 0) := by
                funext S
                have hc0 : ∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ) = 0 :=
                  Finset.sum_eq_zero fun v _ => by
                    simp only [wChainUnit, hu, hκ, ↓reduceDIte, Nat.cast_zero]
                rw [hc0, mul_zero, zero_add]
                by_cases hdisjSY : Disjoint S (G.outN {u} ∩ Y)
                · simp only [hdisjSY, ↓reduceIte, mul_one]
                  have hpt : ∀ v ∈ P_fix ∪ Y, wPrivW u S v = if v = zf then κ else 0 := by
                    intro v _
                    simp only [wPrivW, hu, hκ, hfix, hdisjSY, ↓reduceDIte, ↓reduceIte, zf, κ]
                  rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
                  simp only [hzf_mem, ↓reduceIte]
                · simp only [hdisjSY, ↓reduceIte, mul_zero]
                  exact Finset.sum_eq_zero fun v _ => by
                    simp only [wPrivW, hu, hκ, hfix, hdisjSY, ↓reduceDIte, ↓reduceIte]
              rw [hEq, prodExpect_const_mul,
                prodExpect_indicator_disjoint Finset.inter_subset_right p, hprod_exp]
              exact le_trans (mul_exp_neg_div_le κ ht) hK1
      _ = (W_prev.card : ℝ) * K := by simp
  have hE_eq : prodExpect Y p (fun S => ∑ v ∈ P_fix ∪ Y, addW S v) =
      D * prodExpect Y p (fun S =>
        ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) +
      D * prodExpect Y p (fun S => ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) +
      prodExpect Y p (fun S => ∑ u ∈ W_prev,
        (D * (∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ)) + ∑ v ∈ P_fix ∪ Y, wPrivW u S v)) := by
    have hfn : (fun S => ∑ v ∈ P_fix ∪ Y, addW S v) = fun S =>
        (D * (∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) +
          D * (∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ))) +
        (∑ u ∈ W_prev, (D * (∑ v ∈ P_fix ∪ Y, (wChainUnit u S v : ℝ)) +
          ∑ v ∈ P_fix ∪ Y, wPrivW u S v)) := funext hsplit
    rw [hfn, prodExpect_add, prodExpect_add, prodExpect_const_mul, prodExpect_const_mul]
  have h1 : D * prodExpect Y p (fun S =>
      ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S) ≤
      (wSet w Y / t) * M * D := by
    calc
      D * prodExpect Y p (fun S =>
          ∑ i : Fin Y.card, (if (e i).1 ∈ S then (1 : ℝ) else 0) * chainSize G P_fix Y e i S)
          ≤ D * ((wSet w Y / t) * M) := mul_le_mul_of_nonneg_left hEY_bound (le_of_lt hD_pos)
      _ = (wSet w Y / t) * M * D := by ring
  have h2 : D * prodExpect Y p (fun S => ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ)) ≤
      (A_keep.card : ℝ) * M * D := by
    calc
      D * prodExpect Y p (fun S => ∑ a ∈ A_keep, ∑ v ∈ P_fix ∪ Y, (aUnit a S v : ℝ))
          ≤ D * ((A_keep.card : ℝ) * M) := mul_le_mul_of_nonneg_left hEA_bound (le_of_lt hD_pos)
      _ = (A_keep.card : ℝ) * M * D := by ring
  linarith

end RepairChains

/-! ## Section 4: 100%-Table-Free Unweighted Upper Half-Plane Theorems -/

section UnweightedUpperHalfPlane

/-! ### Exact Rational Constants for the 3-Regime Tuple `((9, 3, 8, 0), (11, 7, None, 0), (9, 6, 3, 8))` -/

private lemma unw_const_reg1 :
    (2 : ℝ) ≤ 84 / 25 ∧
    1 / (1 - (((9 : ℝ) - 1) / (9 : ℝ)) ^ 3) ≤ 84 / 25 ∧
    ((9 : ℝ) - 1) * (((9 : ℝ) - 1) / (9 : ℝ)) ^ 9 ≤ 693 / 250 ∧
    (84 / 25 : ℝ) * ((35 : ℝ) - 1) * (((9 : ℝ) - 1) / (9 : ℝ)) ^ 35 ≤ 693 / 250 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma unw_const_reg2 :
    (2 : ℝ) ≤ 411 / 200 ∧
    1 / (1 - (((11 : ℝ) - 1) / (11 : ℝ)) ^ 7) ≤ 411 / 200 ∧
    ((11 : ℝ) - 1) * (((11 : ℝ) - 1) / (11 : ℝ)) ^ 11 ≤ 701 / 200 ∧
    (411 / 200 : ℝ) * ((35 : ℝ) - 1) * (((11 : ℝ) - 1) / (11 : ℝ)) ^ 35 ≤ 701 / 200 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma unw_const_reg3 :
    (2 : ℝ) ≤ 2 ∧
    1 / (1 - (((9 : ℝ) - 1) / (9 : ℝ)) ^ 6) ≤ 2 ∧
    ((9 : ℝ) - 1) * (((9 : ℝ) - 1) / (9 : ℝ)) ^ 9 ≤ 693 / 250 ∧
    (2 : ℝ) * ((35 : ℝ) - 1) * (((9 : ℝ) - 1) / (9 : ℝ)) ^ 35 ≤ 693 / 250 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Unified 3-regime unweighted first-failure elimination: at a first failure `3 ≤ j ≤ q - 1`
with `((j - 1 : ℕ) : ℝ) ≤ ((q : ℝ) + a_shift) / 2` and `q ≥ 70`, `q / 2 + 2 ≤ d ≤ q + 3`,
if all 3 regime margin bounds hold strictly at `(q, d)` and the inductive order bound holds at
`d - 1`, then the penultimate layer `L_{j-1}(o)` MUST contain a nonempty trapped subset `U`
with `∀ u ∈ U, d - |L_j(o)| ≤ |O_U(u)|` (and `1 ≤ d - |L_j(o)| ≤ 3`). -/
private theorem unweighted_first_failure_forces_trap {V : Type u} [Fintype V]
    (G : Digraph V) {q d j : ℕ} {a_shift : ℝ}
    (hq : 70 ≤ q) (hd_lo : 35 ≤ d) (hd_hi : d ≤ q + 3) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v)
    (o : V) (hj3 : 3 ≤ j) (hjq : j ≤ q)
    (hja : ((j - 1 : ℕ) : ℝ) ≤ ((q : ℝ) + a_shift) / 2)
    (hj_fail : (puncturedOutBall G o j).card < j * d)
    (hj_prev : ∀ k : ℕ, k < j → k * d ≤ (puncturedOutBall G o k).card)
    (hord_D : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : Digraph W),
      QFree H q → (∀ x : W, d - 1 ≤ outDeg H x) → q * (d - 1) + 1 ≤ Fintype.card W)
    (hM_prefix : (((q : ℝ) + a_shift) / 2) * (d : ℝ) + (d : ℝ) < (q : ℝ) * ((d : ℝ) - 1))
    (hM_reg1 : ∀ c : ℝ, 0 ≤ c → c ≤ (d : ℝ) + 8 →
      (((q : ℝ) + a_shift) / 2) * (d : ℝ) + 8 - c +
        c * (84 / 25) * ((d : ℝ) - 1) / 9 + (2 * (d : ℝ) + 8 - c) * (693 / 250) <
        (q : ℝ) * ((d : ℝ) - 1))
    (hM_reg2 : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * (d : ℝ) - 1 →
      (((q : ℝ) + a_shift) / 2) * (d : ℝ) + ((d : ℝ) - 1) - c +
        c * (411 / 200) * ((d : ℝ) - 1) / 11 + (3 * (d : ℝ) - 1 - c) * (701 / 200) <
        (q : ℝ) * ((d : ℝ) - 1))
    (hM_reg3 : ∀ c e : ℝ, 0 ≤ c → c ≤ (d : ℝ) + 3 → 0 ≤ e → e ≤ 2 * (d : ℝ) + 3 - c →
      (((q : ℝ) + a_shift) / 2) * (d : ℝ) + 3 - c - e +
        max 0 (c - ((d : ℝ) - 8)) * (1 + 2 * ((d : ℝ) - 1)) +
        e * 2 * ((d : ℝ) - 1) / 9 + (3 * (d : ℝ) + 3 - c - e) * (693 / 250) <
        (q : ℝ) * ((d : ℝ) - 1)) :
    ∃ U : Finset V, U ⊆ outLayer G o (j - 1) ∧ U.Nonempty ∧
      1 ≤ d - (outLayer G o j).card ∧ d - (outLayer G o j).card ≤ 3 ∧
      (∀ u ∈ U, G.outN {u} ⊆ U ∪ outLayer G o j) ∧
      ∀ u ∈ U, d - (outLayer G o j).card ≤ (G.outN {u} ∩ U).card := by
  let X : Finset V := puncturedOutBall G o (j - 1)
  let P : Finset V := puncturedOutBall G o (j - 2)
  let A : Finset V := outLayer G o (j - 1)
  let C : Finset V := outLayer G o (j - 2)
  let L : Finset V := outLayer G o j
  let D3 : Finset V := if j = 3 then ∅ else outLayer G o (j - 3)
  let H3 : Finset V := puncturedOutBall G o (j - 3)
  have hHj_card : (puncturedOutBall G o j).card = X.card + L.card := by
    have h1 : j = (j - 1) + 1 := by omega
    conv_lhs => rw [h1]
    simpa [X, L, ← h1] using card_puncturedOutBall_succ G o (j - 1)
  have hX_card : X.card = P.card + A.card := by
    have h1 : j - 1 = (j - 2) + 1 := by omega
    dsimp only [X, P, A]
    conv_lhs => rw [h1]
    simpa [← h1] using card_puncturedOutBall_succ G o (j - 2)
  have hP_card : P.card = H3.card + C.card := by
    have h1 : j - 2 = (j - 3) + 1 := by omega
    dsimp only [P, H3, C]
    conv_lhs => rw [h1]
    simpa [← h1] using card_puncturedOutBall_succ G o (j - 3)
  have hH3_ge : (j - 3) * d ≤ H3.card := hj_prev (j - 3) (by omega)
  have hP_ge : (j - 2) * d ≤ P.card := hj_prev (j - 2) (by omega)
  have hX_ge : (j - 1) * d ≤ X.card := hj_prev (j - 1) (by omega)
  have hD3_sum : C.card + D3.card ≤ P.card - (j - 4) * d := by
    by_cases hj3eq : j = 3
    · subst hj3eq
      simp only [D3, ↓reduceIte, Finset.card_empty, add_zero, Nat.reduceSub, zero_mul, Nat.sub_zero]
      have : H3 = ∅ := by simp [H3, puncturedOutBall_zero]
      omega
    · have hj4 : 4 ≤ j := by omega
      have hH4_ge : (j - 4) * d ≤ (puncturedOutBall G o (j - 4)).card := hj_prev (j - 4) (by omega)
      have hH3_eq : H3.card = (puncturedOutBall G o (j - 4)).card + D3.card := by
        have h1 : j - 3 = (j - 4) + 1 := by omega
        dsimp only [H3, D3]
        simp only [hj3eq, ↓reduceIte]
        conv_lhs => rw [h1]
        simpa [← h1] using card_puncturedOutBall_succ G o (j - 4)
      omega
  let b : ℕ := L.card
  have hb_lt : b < d := by
    have : (j - 1) * d + d = j * d := by
      have h1 : j = (j - 1) + 1 := by omega
      conv_rhs => rw [h1]; rw [Nat.add_mul, one_mul]
    omega
  let v : ℕ := d - b
  have hv_pos : 1 ≤ v := by omega
  have hv_le : v ≤ d := Nat.sub_le d b
  have ha_le : X.card ≤ (j - 1) * d + v - 1 := by
    have hjd : j * d = (j - 1) * d + d := by
      have h1 : j = (j - 1) + 1 := by omega
      conv_lhs => rw [h1]; rw [Nat.add_mul, one_mul]
    omega
  have hc_le : A.card ≤ d + v - 1 := by
    have : (j - 1) * d = (j - 2) * d + d := by
      have h1 : j - 1 = (j - 2) + 1 := by omega
      conv_lhs => rw [h1]; rw [Nat.add_mul, one_mul]
    omega
  have hce_le : A.card + C.card ≤ 2 * d + v - 1 := by
    have : (j - 1) * d = (j - 3) * d + 2 * d := by
      have h1 : j - 1 = (j - 3) + 2 := by omega
      conv_lhs => rw [h1]; rw [Nat.add_mul]
    omega
  have hcef_le : A.card + C.card + D3.card ≤ 3 * d + v - 1 := by
    by_cases hj3eq : j = 3
    · subst hj3eq
      simp only [D3, ↓reduceIte, Finset.card_empty, add_zero]
      omega
    · have : (j - 1) * d = (j - 4) * d + 3 * d := by
        have h1 : j - 1 = (j - 4) + 3 := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mul]
      omega
  have ha_real : (X.card : ℝ) ≤ (((q : ℝ) + a_shift) / 2) * (d : ℝ) + (v : ℝ) := by
    have h1 : (X.card : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * (d : ℝ) + (v : ℝ) := by
      have : X.card ≤ (j - 1) * d + v := by omega
      exact_mod_cast this
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hmul := mul_le_mul_of_nonneg_right hja hd_nn
    linarith [h1, hmul]
  have hX_out : ∀ u ∈ X, G.outN {u} ⊆ X ∪ L := by
    intro u hu
    have h1 : j = (j - 1) + 1 := by omega
    have hsub := outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu
    rw [puncturedOutBall_succ] at hsub
    simpa [X, L, ← h1] using hsub
  have hP_out : ∀ u ∈ P, G.outN {u} ⊆ X := by
    intro u hu
    have h1 : j - 1 = (j - 2) + 1 := by omega
    dsimp only [X]
    rw [h1]
    exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu
  have hH3_out : ∀ u ∈ H3, G.outN {u} ⊆ P := by
    intro u hu
    have h1 : j - 2 = (j - 3) + 1 := by omega
    dsimp only [P]
    rw [h1]
    exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu
  have hA_deg : ∀ u ∈ A, v ≤ (G.outN {u} ∩ X).card := by
    intro u huA
    have huX : u ∈ X := outLayer_subset_puncturedOutBall G o (by omega) le_rfl huA
    have hsub : G.outN {u} ⊆ (G.outN {u} ∩ X) ∪ (G.outN {u} ∩ L) := by
      intro y hy
      rcases Finset.mem_union.1 (hX_out u huX hy) with hyX | hyL
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hyX⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hy, hyL⟩)
    have hdisj : Disjoint (G.outN {u} ∩ X) (G.outN {u} ∩ L) :=
      (disjoint_puncturedOutBall_outLayer_succ G o (j - 1)).mono
        Finset.inter_subset_right
        (Finset.inter_subset_right.trans (by
          have h1 : j = (j - 1) + 1 := by omega
          simp [L, ← h1]))
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard_le
    have hL_le : (G.outN {u} ∩ L).card ≤ b := Finset.card_le_card Finset.inter_subset_right
    have hd_u : d ≤ (G.outN {u}).card := hdeg u
    omega
  -- Exclude `v = d` (`b = 0`)
  have hv_lt_d : v < d := by
    by_contra hge
    have hvd : v = d := by omega
    have hX_ne : X.Nonempty :=
      Finset.card_pos.1 (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hX_ge)
    have : Nonempty {x : V // x ∈ X} := hX_ne.to_subtype
    have hdeg_X : ∀ x : {x : V // x ∈ X}, d - 1 ≤ outDeg (G.induce X) x := by
      intro x
      rw [outN_induce_card]
      by_cases hxA : x.1 ∈ A
      · have := hA_deg x.1 hxA; omega
      · have hxP : x.1 ∈ P := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          have hx' : x.1 ∈ puncturedOutBall G o ((j - 2) + 1) := by
            have hx := x.2
            dsimp only [X] at hx
            rwa [← h1]
          rw [puncturedOutBall_succ] at hx'
          exact (Finset.mem_union.1 hx').resolve_right (by simpa [A, ← h1] using hxA)
        rw [Finset.inter_eq_left.2 (hP_out x.1 hxP)]
        have := hdeg x.1
        unfold outDeg at this
        omega
    have hordX := hord_D {x : V // x ∈ X} (G.induce X) (qFree_induce hQ X) hdeg_X
    rw [Fintype.card_coe] at hordX
    have hordX_r : (q : ℝ) * ((d : ℝ) - 1) + 1 ≤ (X.card : ℝ) := by
      have : ((q * (d - 1) + 1 : ℕ) : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hordX
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
      exact this
    rw [hvd] at ha_real
    linarith
  have hd_ge35 : 35 ≤ d := by omega
  have hD_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hqD_cast : ((q * (d - 1) + 1 : ℕ) : ℝ) = (q : ℝ) * ((d : ℝ) - 1) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, hD_cast, Nat.cast_one]
  have hPA_disj : Disjoint P A := by
    have h1 : j - 1 = (j - 2) + 1 := by omega
    simpa [P, A, ← h1] using disjoint_puncturedOutBall_outLayer_succ G o (j - 2)
  have hPA_union : P ∪ A = X := by
    have h1 : j - 1 = (j - 2) + 1 := by omega
    dsimp only [X]; rw [h1, puncturedOutBall_succ]; simp [P, A, ← h1]
  have hP_ne : P.Nonempty :=
    Finset.card_pos.1 (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hP_ge)
  have hCP : C ⊆ P := outLayer_subset_puncturedOutBall G o (by omega) le_rfl
  have hP_nonC : ∀ u ∈ P, u ∉ C → u ∉ (∅ : Finset V) → d ≤ (G.outN {u} ∩ P).card := by
    intro u huP huC _
    have huH3 : u ∈ H3 := by
      have h1 : j - 2 = (j - 3) + 1 := by omega
      dsimp only [P] at huP
      rw [h1, puncturedOutBall_succ] at huP
      exact (Finset.mem_union.1 huP).resolve_right (by simpa [C, ← h1] using huC)
    rw [Finset.inter_eq_left.2 (hH3_out u huH3)]
    exact hdeg u
  have hC_deg : ∀ u ∈ C, d ≤ (G.outN {u} ∩ (P ∪ A)).card := by
    intro u huC
    rw [hPA_union, Finset.inter_eq_left.2 (hP_out u (hCP huC))]
    exact hdeg u
  -- Case split on `v`: `4 ≤ v ≤ 8` (Reg 1), `9 ≤ v ≤ d - 1` (Reg 2), `1 ≤ v ≤ 3` (Reg 3)
  by_cases hv4 : 4 ≤ v
  · exfalso
    by_cases hv8 : v ≤ 8
    · -- Regime 1: Direct A, t = 9, E = 3, r_A = 1
      have hA_le_2q : A.card ≤ 2 * q := by omega
      rcases exists_degenerateOrder_unweighted G A 1 (fun S hSA hSne hdeg2 => by
        have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
        have h2 := exact_minOutDeg_two_qFree_bound (G.induce S)
          (fun x => by rw [outN_induce_card]; exact hdeg2 x.1 x.2) (qFree_induce hQ S)
        rw [Fintype.card_coe] at h2; omega) with ⟨eA, heA⟩
      have hpeelA : ∀ i : Fin A.card, (G.outN {(eA i).1} ∩ P).Nonempty ∨
          3 ≤ (G.outN {(eA i).1} ∩ earlierSet A eA i).card := by
        intro i
        by_cases hfix : (G.outN {(eA i).1} ∩ P).Nonempty
        · exact Or.inl hfix
        · right
          rw [Finset.not_nonempty_iff_eq_empty] at hfix
          have h1 := hA_deg (eA i).1 (eA i).2
          rw [← hPA_union, Finset.inter_union_distrib_left, hfix, Finset.empty_union,
            card_outN_inter_eq_earlier_add_later G A eA i] at h1
          have h2 := heA i
          omega
      rcases unw_const_reg1 with ⟨hM2, hM_rec, hK1, hK2⟩
      have hbill := unweighted_repair_sampling_bound G hQ (by omega) (t := 9) (E := 3) (d₀ := 35)
        (by omega) (by omega) hd_ge35 P A C ∅ hPA_disj hCP (Finset.empty_subset P) hP_ne
        hP_nonC hC_deg (fun _ h => absurd h (Finset.notMem_empty _)) eA (by omega) hpeelA
        hM2 hM_rec hK1 hK2 hord_D
      rw [hqD_cast, hD_cast, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, add_zero] at hbill
      have hP_eq : (P.card : ℝ) = (X.card : ℝ) - (A.card : ℝ) := by
        have : (X.card : ℝ) = (P.card : ℝ) + (A.card : ℝ) := by exact_mod_cast hX_card
        linarith
      have hc_le_r : (A.card : ℝ) ≤ (d : ℝ) + 8 := by
        have : A.card ≤ d + 8 := by omega
        exact_mod_cast this
      have he_le_r : (C.card : ℝ) ≤ 2 * (d : ℝ) + 8 - (A.card : ℝ) := by
        have : A.card + C.card ≤ 2 * d + 8 := by omega
        have hc : (A.card : ℝ) + (C.card : ℝ) ≤ 2 * (d : ℝ) + 8 := by exact_mod_cast this
        linarith
      have hv_r : (v : ℝ) ≤ 8 := by exact_mod_cast hv8
      have hmargin := hM_reg1 (A.card : ℝ) (Nat.cast_nonneg _) hc_le_r
      linarith [hbill, hP_eq, he_le_r, hv_r, hmargin, ha_real]
    · -- Regime 2: Direct A, t = 11, E = 7, r_A = 2
      have hv9 : 9 ≤ v := by omega
      have hA_le_3q : A.card ≤ 3 * q := by omega
      rcases exists_degenerateOrder_unweighted G A 2 (fun S hSA hSne hdeg3 => by
        have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
        have h3 := high_girth_qFree_exact_bound (G.induce S) (r := 3) (by omega)
          (fun x => by rw [outN_induce_card]; exact hdeg3 x.1 x.2) (by omega) (qFree_induce hQ S)
        rw [Fintype.card_coe] at h3; omega) with ⟨eA, heA⟩
      have hpeelA : ∀ i : Fin A.card, (G.outN {(eA i).1} ∩ P).Nonempty ∨
          7 ≤ (G.outN {(eA i).1} ∩ earlierSet A eA i).card := by
        intro i
        by_cases hfix : (G.outN {(eA i).1} ∩ P).Nonempty
        · exact Or.inl hfix
        · right
          rw [Finset.not_nonempty_iff_eq_empty] at hfix
          have h1 := hA_deg (eA i).1 (eA i).2
          rw [← hPA_union, Finset.inter_union_distrib_left, hfix, Finset.empty_union,
            card_outN_inter_eq_earlier_add_later G A eA i] at h1
          have h2 := heA i
          omega
      rcases unw_const_reg2 with ⟨hM2, hM_rec, hK1, hK2⟩
      have hbill := unweighted_repair_sampling_bound G hQ (by omega) (t := 11) (E := 7) (d₀ := 35)
        (by omega) (by omega) hd_ge35 P A C ∅ hPA_disj hCP (Finset.empty_subset P) hP_ne
        hP_nonC hC_deg (fun _ h => absurd h (Finset.notMem_empty _)) eA (by omega) hpeelA
        hM2 hM_rec hK1 hK2 hord_D
      rw [hqD_cast, hD_cast, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, add_zero] at hbill
      have hP_eq : (P.card : ℝ) = (X.card : ℝ) - (A.card : ℝ) := by
        have : (X.card : ℝ) = (P.card : ℝ) + (A.card : ℝ) := by exact_mod_cast hX_card
        linarith
      have hc_le_r : (A.card : ℝ) ≤ 2 * (d : ℝ) - 1 := by
        have : A.card + 1 ≤ 2 * d := by omega
        have hc : (A.card : ℝ) + 1 ≤ 2 * (d : ℝ) := by exact_mod_cast this
        linarith
      have he_le_r : (C.card : ℝ) ≤ 3 * (d : ℝ) - 1 - (A.card : ℝ) := by
        have : A.card + C.card + 1 ≤ 3 * d := by omega
        have hc : (A.card : ℝ) + (C.card : ℝ) + 1 ≤ 3 * (d : ℝ) := by exact_mod_cast this
        linarith
      have hv_r : (v : ℝ) ≤ (d : ℝ) - 1 := by
        have : v + 1 ≤ d := by omega
        have hc : (v : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
        linarith
      have hmargin := hM_reg2 (A.card : ℝ) (Nat.cast_nonneg _) hc_le_r
      linarith [hbill, hP_eq, he_le_r, hv_r, hmargin, ha_real]
  · -- Regime 3: `1 ≤ v ≤ 3`, Step-back to C, t = 9, E = 6, s = 8
    have hv3 : v ≤ 3 := by omega
    by_cases htrap : ∃ U : Finset V, U ⊆ A ∧ U.Nonempty ∧ ∀ u ∈ U, ∀ y ∈ (P ∪ A) \ U, ¬ G.adj u y
    · rcases htrap with ⟨U, hUA, hUne, hnoexit⟩
      refine ⟨U, hUA, hUne, hv_pos, hv3, ?_, fun u huU => ?_⟩
      · intro u huU y hy
        have huX : u ∈ X := outLayer_subset_puncturedOutBall G o (by omega) le_rfl (hUA huU)
        rcases Finset.mem_union.1 (hX_out u huX hy) with hyX | hyL
        · by_cases hyU : y ∈ U
          · exact Finset.mem_union_left _ hyU
          · exfalso
            rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
            rw [Finset.mem_singleton] at hz
            exact hnoexit u huU y (Finset.mem_sdiff.2 ⟨hPA_union.symm ▸ hyX, hyU⟩) (hz ▸ hzy)
        · exact Finset.mem_union_right _ hyL
      · have hsub : G.outN {u} ∩ X ⊆ G.outN {u} ∩ U := by
          intro y hy
          rcases Finset.mem_inter.1 hy with ⟨hyO, hyX⟩
          refine Finset.mem_inter.2 ⟨hyO, ?_⟩
          by_contra hyU
          rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
          rw [Finset.mem_singleton] at hz
          exact hnoexit u huU y (Finset.mem_sdiff.2 ⟨hPA_union.symm ▸ hyX, hyU⟩) (hz ▸ hzy)
        exact le_trans (hA_deg u (hUA huU)) (Finset.card_le_card hsub)
    · exfalso
      push Not at htrap
      rcases exists_reach_prefix_card_bound G P A htrap (d - 8) with
        ⟨A', hA'sub, hA'nb, hA'card, hAdel⟩
      let P_fix : Finset V := H3 ∪ A'
      have hH3C_disj : Disjoint H3 C := by
        have h1 : j - 2 = (j - 3) + 1 := by omega
        simpa [H3, C, ← h1] using disjoint_puncturedOutBall_outLayer_succ G o (j - 3)
      have hH3C_union : H3 ∪ C = P := by
        have h1 : j - 2 = (j - 3) + 1 := by omega
        dsimp only [P]; rw [h1, puncturedOutBall_succ]; simp [H3, C, ← h1]
      have hH3A'_disj : Disjoint H3 A' :=
        (hPA_disj.mono_left (by rw [← hH3C_union]; exact Finset.subset_union_left)).mono_right hA'sub
      have hPfix_C_disj : Disjoint P_fix C :=
        Finset.disjoint_union_left.2 ⟨hH3C_disj, (hPA_disj.symm.mono_left hA'sub).mono_right hCP⟩
      have hPfix_C_union : P_fix ∪ C = P ∪ A' := by
        dsimp only [P_fix]
        rw [Finset.union_right_comm, hH3C_union]
      have hD3_sub : D3 ⊆ P_fix := by
        by_cases hj3eq : j = 3
        · simp [D3, hj3eq]
        · dsimp only [D3]; simp only [hj3eq, ↓reduceIte]
          exact (outLayer_subset_puncturedOutBall G o (by omega) le_rfl).trans
            Finset.subset_union_left
      have hPfix_ne : P_fix.Nonempty := by
        by_cases hj3eq : j = 3
        · by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          change H3 ∪ A' = ∅ at hemp
          have hA'0 : A' = ∅ := Finset.subset_empty.1 (Finset.subset_union_right.trans hemp.subset)
          have hA_le : A.card ≤ d - 8 := by
            have := hA'card; rw [hA'0, Finset.card_empty] at this; omega
          have hC_deg8 : ∀ u : {x : V // x ∈ C}, 8 ≤ outDeg (G.induce C) u := by
            intro u
            rw [outN_induce_card]
            have hsubC : G.outN {u.1} ⊆ (G.outN {u.1} ∩ C) ∪ A := by
              intro y hy
              have hyX : y ∈ X := hP_out u.1 (hCP u.2) hy
              rw [← hPA_union, ← hH3C_union] at hyX
              have hH30 : H3 = ∅ := by simp [H3, hj3eq, puncturedOutBall_zero]
              rw [hH30, Finset.empty_union] at hyX
              rcases Finset.mem_union.1 hyX with hyC | hyA
              · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hyC⟩)
              · exact Finset.mem_union_right _ hyA
            have hcard_le := Finset.card_le_card hsubC
            have hunion_le := Finset.card_union_le (G.outN {u.1} ∩ C) A
            have hdu : d ≤ (G.outN {u.1}).card := hdeg u.1
            omega
          have hCne : C.Nonempty := by
            have h1 : C = G.outN {o} := by simp [C, hj3eq, outLayer_one]
            rw [h1]; exact Finset.card_pos.1 (by have := hdeg o; unfold outDeg at this; omega)
          have : Nonempty {x : V // x ∈ C} := hCne.to_subtype
          have h8 := high_girth_qFree_exact_bound (G.induce C) (r := 8) (by omega)
            hC_deg8 (by omega) (qFree_induce hQ C)
          rw [Fintype.card_coe] at h8
          omega
        · have hH3ne : H3.Nonempty :=
            Finset.card_pos.1 (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hH3_ge)
          exact hH3ne.mono Finset.subset_union_left
      have hPfix_non : ∀ u ∈ P_fix, u ∉ D3 → u ∉ A' → d ≤ (G.outN {u} ∩ P_fix).card := by
        intro u huP huD3 huA'
        have huH3 : u ∈ H3 := (Finset.mem_union.1 huP).resolve_right huA'
        have hj4 : 4 ≤ j := by
          by_contra hlt
          have hj3eq : j = 3 := by omega
          dsimp only [H3] at huH3
          rw [hj3eq] at huH3
          simp [puncturedOutBall_zero] at huH3
        have huH4 : u ∈ puncturedOutBall G o (j - 4) := by
          have h1 : j - 3 = (j - 4) + 1 := by omega
          dsimp only [H3] at huH3
          rw [h1, puncturedOutBall_succ] at huH3
          exact (Finset.mem_union.1 huH3).resolve_right (by simpa [D3, show j ≠ 3 by omega, ← h1] using huD3)
        have hsub : G.outN {u} ⊆ H3 := by
          have h1 : j - 3 = (j - 4) + 1 := by omega
          dsimp only [H3]; rw [h1]
          exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) huH4
        rw [Finset.inter_eq_left.2 (hsub.trans Finset.subset_union_left)]
        exact hdeg u
      have hD3_deg : ∀ u ∈ D3, d ≤ (G.outN {u} ∩ (P_fix ∪ C)).card := by
        intro u huD3
        have huH3 : u ∈ H3 := by
          by_cases hj3eq : j = 3
          · simp [D3, hj3eq] at huD3
          · exact outLayer_subset_puncturedOutBall G o (by omega) le_rfl (by simpa [D3, hj3eq] using huD3)
        rw [hPfix_C_union, Finset.inter_eq_left.2 ((hH3_out u huH3).trans Finset.subset_union_left)]
        exact hdeg u
      have hA'_nb' : ∀ a ∈ A', ∃ y ∈ P_fix ∪ C, G.adj a y := by
        intro a ha; rw [hPfix_C_union]; exact hA'nb a ha
      have hC_le_3q : C.card ≤ 3 * q := by omega
      rcases exists_degenerateOrder_unweighted G C 2 (fun S hSC hSne hdeg3 => by
        have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
        have h3 := high_girth_qFree_exact_bound (G.induce S) (r := 3) (by omega)
          (fun x => by rw [outN_induce_card]; exact hdeg3 x.1 x.2) (by omega) (qFree_induce hQ S)
        rw [Fintype.card_coe] at h3; omega) with ⟨eC, heC⟩
      have hpeelC : ∀ i : Fin C.card, (G.outN {(eC i).1} ∩ P_fix).Nonempty ∨
          6 ≤ (G.outN {(eC i).1} ∩ earlierSet C eC i).card := by
        intro i
        by_cases hfix : (G.outN {(eC i).1} ∩ P_fix).Nonempty
        · exact Or.inl hfix
        · right
          rw [Finset.not_nonempty_iff_eq_empty] at hfix
          have hsub : G.outN {(eC i).1} ⊆ (G.outN {(eC i).1} ∩ (P_fix ∪ C)) ∪ (A \ A') := by
            intro y hy
            have hyX : y ∈ X := hP_out (eC i).1 (hCP (eC i).2) hy
            rw [← hPA_union] at hyX
            rcases Finset.mem_union.1 hyX with hyP | hyA
            · exact Finset.mem_union_left _ (Finset.mem_inter.2
                ⟨hy, hPfix_C_union.symm ▸ Finset.mem_union_left _ hyP⟩)
            · by_cases hyA' : y ∈ A'
              · exact Finset.mem_union_left _ (Finset.mem_inter.2
                  ⟨hy, hPfix_C_union.symm ▸ Finset.mem_union_right _ hyA'⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hyA, hyA'⟩)
          have hcard1 := Finset.card_le_card hsub
          have hcard2 := Finset.card_union_le (G.outN {(eC i).1} ∩ (P_fix ∪ C)) (A \ A')
          have h8 : 8 ≤ (G.outN {(eC i).1} ∩ (P_fix ∪ C)).card := by
            have := hdeg (eC i).1; unfold outDeg at this; omega
          rw [Finset.inter_union_distrib_left, hfix, Finset.empty_union,
            card_outN_inter_eq_earlier_add_later G C eC i] at h8
          have h2 := heC i
          omega
      rcases unw_const_reg3 with ⟨hM2, hM_rec, hK1, hK2⟩
      have hbill := unweighted_repair_sampling_bound G hQ (by omega) (t := 9) (E := 6) (d₀ := 35)
        (by omega) (by omega) hd_ge35 P_fix C D3 A' hPfix_C_disj hD3_sub Finset.subset_union_right
        hPfix_ne hPfix_non hD3_deg hA'_nb' eC (by omega) hpeelC hM2 hM_rec hK1 hK2 hord_D
      rw [hqD_cast, hD_cast] at hbill
      have hPfix_card : P_fix.card = H3.card + A'.card :=
        Finset.card_union_of_disjoint hH3A'_disj
      have hH3_eq : (H3.card : ℝ) = (X.card : ℝ) - (A.card : ℝ) - (C.card : ℝ) := by
        have : X.card = H3.card + C.card + A.card := by omega
        have hc : (X.card : ℝ) = (H3.card : ℝ) + (C.card : ℝ) + (A.card : ℝ) := by exact_mod_cast this
        linarith
      have hm_eq : (A'.card : ℝ) = max 0 ((A.card : ℝ) - ((d : ℝ) - 8)) := by
        rw [hA'card]
        by_cases hcd : A.card ≤ d - 8
        · have h0 : A.card - (d - 8) = 0 := by omega
          rw [h0, Nat.cast_zero, eq_comm, max_eq_left]
          have : (A.card : ℝ) ≤ ((d - 8 : ℕ) : ℝ) := by exact_mod_cast hcd
          rw [Nat.cast_sub (by omega)] at this; norm_num at this; linarith
        · have hpos : d - 8 ≤ A.card := by omega
          rw [Nat.cast_sub hpos, Nat.cast_sub (by omega), eq_comm, max_eq_right]
          · norm_num
          · have : ((d - 8 : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hpos
            rw [Nat.cast_sub (by omega)] at this; norm_num at this; linarith
      have hc_le_r : (A.card : ℝ) ≤ (d : ℝ) + 3 := by
        have : A.card ≤ d + 3 := by omega
        exact_mod_cast this
      have he_le_r : (C.card : ℝ) ≤ 2 * (d : ℝ) + 3 - (A.card : ℝ) := by
        have : A.card + C.card ≤ 2 * d + 3 := by omega
        have hc : (A.card : ℝ) + (C.card : ℝ) ≤ 2 * (d : ℝ) + 3 := by exact_mod_cast this
        linarith
      have hf_le_r : (D3.card : ℝ) ≤ 3 * (d : ℝ) + 3 - (A.card : ℝ) - (C.card : ℝ) := by
        have : A.card + C.card + D3.card ≤ 3 * d + 3 := by omega
        have hc : (A.card : ℝ) + (C.card : ℝ) + (D3.card : ℝ) ≤ 3 * (d : ℝ) + 3 := by exact_mod_cast this
        linarith
      have hv_r : (v : ℝ) ≤ 3 := by exact_mod_cast hv3
      have hmargin := hM_reg3 (A.card : ℝ) (C.card : ℝ) (Nat.cast_nonneg _) hc_le_r
        (Nat.cast_nonneg _) he_le_r
      have hPfix_r : (P_fix.card : ℝ) = (H3.card : ℝ) + (A'.card : ℝ) := by exact_mod_cast hPfix_card
      rw [hPfix_r, hH3_eq, hm_eq] at hbill
      have hsplit_m : max 0 ((A.card : ℝ) - ((d : ℝ) - 8)) * (1 + 2 * ((d : ℝ) - 1)) =
          max 0 ((A.card : ℝ) - ((d : ℝ) - 8)) + max 0 ((A.card : ℝ) - ((d : ℝ) - 8)) * 2 * ((d : ℝ) - 1) := by ring
      linarith [hbill, hsplit_m, hf_le_r, hv_r, hmargin, ha_real]

private lemma unweighted_margin_reg1 {q d α β a_shift : ℝ}
    (hd_lo : q / 2 ≤ d) (hd_hi : d ≤ α * q + β) (hgap : q / 2 < α * q + β)
    (hr1_c0_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 8 + (2 * (q / 2) + 8) * (693 / 250)))
    (hr1_c0_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 8 + (2 * (α * q + β) + 8) * (693 / 250)))
    (hr1_c1_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + (q / 2 + 8) * (84 / 25) * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)))
    (hr1_c1_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + ((α * q + β) + 8) * (84 / 25) * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250))) :
    ∀ c : ℝ, 0 ≤ c → c ≤ d + 8 →
      ((q + a_shift) / 2) * d + 8 - c + c * (84 / 25) * (d - 1) / 9 + (2 * d + 8 - c) * (693 / 250) <
        q * (d - 1) := by
  intro c hc0 hc1
  have hconc := fun {c2 c1 c0 : ℝ} (hc2 : c2 ≤ 0)
      (hlo : 0 < c2 * (q / 2) ^ 2 + c1 * (q / 2) + c0)
      (hhi : 0 < c2 * (α * q + β) ^ 2 + c1 * (α * q + β) + c0) =>
    concave_quad_pos_of_endpoints hc2 hgap hd_lo hd_hi hlo hhi
  have h0 : ((q + a_shift) / 2) * d + 8 + (2 * d + 8) * (693 / 250) < q * (d - 1) := by
    have h := hconc (c2 := 0) (c1 := q - (q + a_shift) / 2 - 2 * (693 / 250))
      (c0 := -q - 8 - 8 * (693 / 250)) le_rfl
      (by have hid : (0 : ℝ) * (q / 2) ^ 2 + (q - (q + a_shift) / 2 - 2 * (693 / 250)) * (q / 2) +
            (-q - 8 - 8 * (693 / 250)) =
            q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 8 + (2 * (q / 2) + 8) * (693 / 250)) := by ring
          linarith)
      (by have hid : (0 : ℝ) * (α * q + β) ^ 2 + (q - (q + a_shift) / 2 - 2 * (693 / 250)) * (α * q + β) +
            (-q - 8 - 8 * (693 / 250)) =
            q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 8 + (2 * (α * q + β) + 8) * (693 / 250)) := by ring
          linarith)
    have hid : (0 : ℝ) * d ^ 2 + (q - (q + a_shift) / 2 - 2 * (693 / 250)) * d +
        (-q - 8 - 8 * (693 / 250)) =
        q * (d - 1) - (((q + a_shift) / 2) * d + 8 + (2 * d + 8) * (693 / 250)) := by ring
    linarith
  have h1 : ((q + a_shift) / 2) * d - d + (d + 8) * (84 / 25) * (d - 1) / 9 + d * (693 / 250) <
      q * (d - 1) := by
    have h := hconc (c2 := -(84 / 25) / 9)
      (c1 := q - (q + a_shift) / 2 + 1 - 7 * (84 / 25) / 9 - 693 / 250)
      (c0 := -q + 8 * (84 / 25) / 9) (by norm_num)
      (by have hid : (-(84 / 25) / 9) * (q / 2) ^ 2 +
            (q - (q + a_shift) / 2 + 1 - 7 * (84 / 25) / 9 - 693 / 250) * (q / 2) + (-q + 8 * (84 / 25) / 9) =
            q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + (q / 2 + 8) * (84 / 25) * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)) := by ring
          linarith)
      (by have hid : (-(84 / 25) / 9) * (α * q + β) ^ 2 +
            (q - (q + a_shift) / 2 + 1 - 7 * (84 / 25) / 9 - 693 / 250) * (α * q + β) + (-q + 8 * (84 / 25) / 9) =
            q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + ((α * q + β) + 8) * (84 / 25) * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250)) := by ring
          linarith)
    have hid : (-(84 / 25) / 9) * d ^ 2 +
        (q - (q + a_shift) / 2 + 1 - 7 * (84 / 25) / 9 - 693 / 250) * d + (-q + 8 * (84 / 25) / 9) =
        q * (d - 1) - (((q + a_shift) / 2) * d - d + (d + 8) * (84 / 25) * (d - 1) / 9 + d * (693 / 250)) := by ring
    linarith
  have ha := affine_lt_of_endpoints (A := (84 / 25) * (d - 1) / 9 - 1 - 693 / 250)
    (B := ((q + a_shift) / 2) * d + 8 + (2 * d + 8) * (693 / 250))
    (C := q * (d - 1)) hc0 hc1 (by linarith)
    (by have hid : ((84 / 25) * (d - 1) / 9 - 1 - 693 / 250) * (d + 8) +
          (((q + a_shift) / 2) * d + 8 + (2 * d + 8) * (693 / 250)) =
          ((q + a_shift) / 2) * d - d + (d + 8) * (84 / 25) * (d - 1) / 9 + d * (693 / 250) := by ring
        linarith)
  have hid : ((84 / 25) * (d - 1) / 9 - 1 - 693 / 250) * c +
      (((q + a_shift) / 2) * d + 8 + (2 * d + 8) * (693 / 250)) =
      ((q + a_shift) / 2) * d + 8 - c + c * (84 / 25) * (d - 1) / 9 + (2 * d + 8 - c) * (693 / 250) := by ring
  linarith

private lemma unweighted_margin_reg2 {q d α β a_shift : ℝ}
    (hd_lo : q / 2 ≤ d) (hd_hi : d ≤ α * q + β) (hgap : q / 2 < α * q + β)
    (hr2_c0_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + (q / 2 - 1) + (3 * (q / 2) - 1) * (701 / 200)))
    (hr2_c0_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + (α * q + β - 1) + (3 * (α * q + β) - 1) * (701 / 200)))
    (hr2_c1_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + (2 * (q / 2) - 1) * (411 / 200) * (q / 2 - 1) / 11 + (q / 2) * (701 / 200)))
    (hr2_c1_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + (2 * (α * q + β) - 1) * (411 / 200) * (α * q + β - 1) / 11 + (α * q + β) * (701 / 200))) :
    ∀ c : ℝ, 0 ≤ c → c ≤ 2 * d - 1 →
      ((q + a_shift) / 2) * d + (d - 1) - c + c * (411 / 200) * (d - 1) / 11 + (3 * d - 1 - c) * (701 / 200) <
        q * (d - 1) := by
  intro c hc0 hc1
  have hconc := fun {c2 c1 c0 : ℝ} (hc2 : c2 ≤ 0)
      (hlo : 0 < c2 * (q / 2) ^ 2 + c1 * (q / 2) + c0)
      (hhi : 0 < c2 * (α * q + β) ^ 2 + c1 * (α * q + β) + c0) =>
    concave_quad_pos_of_endpoints hc2 hgap hd_lo hd_hi hlo hhi
  have h0 : ((q + a_shift) / 2) * d + (d - 1) + (3 * d - 1) * (701 / 200) < q * (d - 1) := by
    have h := hconc (c2 := 0) (c1 := q - (q + a_shift) / 2 - 1 - 3 * (701 / 200))
      (c0 := -q + 1 + 701 / 200) le_rfl
      (by have hid : (0 : ℝ) * (q / 2) ^ 2 + (q - (q + a_shift) / 2 - 1 - 3 * (701 / 200)) * (q / 2) +
            (-q + 1 + 701 / 200) =
            q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + (q / 2 - 1) + (3 * (q / 2) - 1) * (701 / 200)) := by ring
          linarith)
      (by have hid : (0 : ℝ) * (α * q + β) ^ 2 + (q - (q + a_shift) / 2 - 1 - 3 * (701 / 200)) * (α * q + β) +
            (-q + 1 + 701 / 200) =
            q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + (α * q + β - 1) + (3 * (α * q + β) - 1) * (701 / 200)) := by ring
          linarith)
    have hid : (0 : ℝ) * d ^ 2 + (q - (q + a_shift) / 2 - 1 - 3 * (701 / 200)) * d +
        (-q + 1 + 701 / 200) =
        q * (d - 1) - (((q + a_shift) / 2) * d + (d - 1) + (3 * d - 1) * (701 / 200)) := by ring
    linarith
  have h1 : ((q + a_shift) / 2) * d - d + (2 * d - 1) * (411 / 200) * (d - 1) / 11 +
      d * (701 / 200) < q * (d - 1) := by
    have h := hconc (c2 := -2 * (411 / 200) / 11)
      (c1 := q - (q + a_shift) / 2 + 1 + 3 * (411 / 200) / 11 - 701 / 200)
      (c0 := -q - (411 / 200) / 11) (by norm_num)
      (by have hid : (-2 * (411 / 200) / 11) * (q / 2) ^ 2 +
            (q - (q + a_shift) / 2 + 1 + 3 * (411 / 200) / 11 - 701 / 200) * (q / 2) + (-q - (411 / 200) / 11) =
            q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + (2 * (q / 2) - 1) * (411 / 200) * (q / 2 - 1) / 11 + (q / 2) * (701 / 200)) := by ring
          linarith)
      (by have hid : (-2 * (411 / 200) / 11) * (α * q + β) ^ 2 +
            (q - (q + a_shift) / 2 + 1 + 3 * (411 / 200) / 11 - 701 / 200) * (α * q + β) + (-q - (411 / 200) / 11) =
            q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + (2 * (α * q + β) - 1) * (411 / 200) * (α * q + β - 1) / 11 + (α * q + β) * (701 / 200)) := by ring
          linarith)
    have hid : (-2 * (411 / 200) / 11) * d ^ 2 +
        (q - (q + a_shift) / 2 + 1 + 3 * (411 / 200) / 11 - 701 / 200) * d + (-q - (411 / 200) / 11) =
        q * (d - 1) - (((q + a_shift) / 2) * d - d + (2 * d - 1) * (411 / 200) * (d - 1) / 11 + d * (701 / 200)) := by ring
    linarith
  have ha := affine_lt_of_endpoints (A := (411 / 200) * (d - 1) / 11 - 1 - 701 / 200)
    (B := ((q + a_shift) / 2) * d + (d - 1) + (3 * d - 1) * (701 / 200))
    (C := q * (d - 1)) hc0 hc1 (by linarith)
    (by have hid : ((411 / 200) * (d - 1) / 11 - 1 - 701 / 200) * (2 * d - 1) +
          (((q + a_shift) / 2) * d + (d - 1) + (3 * d - 1) * (701 / 200)) =
          ((q + a_shift) / 2) * d - d + (2 * d - 1) * (411 / 200) * (d - 1) / 11 + d * (701 / 200) := by ring
        linarith)
  have hid : ((411 / 200) * (d - 1) / 11 - 1 - 701 / 200) * c +
      (((q + a_shift) / 2) * d + (d - 1) + (3 * d - 1) * (701 / 200)) =
      ((q + a_shift) / 2) * d + (d - 1) - c + c * (411 / 200) * (d - 1) / 11 + (3 * d - 1 - c) * (701 / 200) := by ring
  linarith

private lemma unweighted_margin_reg3 {q d α β a_shift : ℝ}
    (hd8 : 8 ≤ d) (hd_lo : q / 2 ≤ d) (hd_hi : d ≤ α * q + β) (hgap : q / 2 < α * q + β)
    (hr3_00_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 3 + (3 * (q / 2) + 3) * (693 / 250)))
    (hr3_00_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 3 + (3 * (α * q + β) + 3) * (693 / 250)))
    (hr3_01_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 3 - (2 * (q / 2) + 3) + (2 * (q / 2) + 3) * 2 * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)))
    (hr3_01_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 3 - (2 * (α * q + β) + 3) + (2 * (α * q + β) + 3) * 2 * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250)))
    (hr3_10_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + 11 * (1 + 2 * (q / 2 - 1)) + (2 * (q / 2)) * (693 / 250)))
    (hr3_10_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + 11 * (1 + 2 * (α * q + β - 1)) + (2 * (α * q + β)) * (693 / 250)))
    (hr3_11_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - 2 * (q / 2) + 11 * (1 + 2 * (q / 2 - 1)) + (q / 2) * 2 * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)))
    (hr3_11_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - 2 * (α * q + β) + 11 * (1 + 2 * (α * q + β - 1)) + (α * q + β) * 2 * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250))) :
    ∀ c e : ℝ, 0 ≤ c → c ≤ d + 3 → 0 ≤ e → e ≤ 2 * d + 3 - c →
      ((q + a_shift) / 2) * d + 3 - c - e + max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) +
        e * 2 * (d - 1) / 9 + (3 * d + 3 - c - e) * (693 / 250) < q * (d - 1) := by
  intro c e hc0 hc1 he0 he1
  have hconc := fun {c2 c1 c0 : ℝ} (hc2 : c2 ≤ 0)
      (hlo : 0 < c2 * (q / 2) ^ 2 + c1 * (q / 2) + c0)
      (hhi : 0 < c2 * (α * q + β) ^ 2 + c1 * (α * q + β) + c0) =>
    concave_quad_pos_of_endpoints hc2 hgap hd_lo hd_hi hlo hhi
  have h00 : ((q + a_shift) / 2) * d + 3 + (3 * d + 3) * (693 / 250) < q * (d - 1) := by
    have h := hconc (c2 := 0) (c1 := q - (q + a_shift) / 2 - 3 * (693 / 250))
      (c0 := -q - 3 - 3 * (693 / 250)) le_rfl
      (by have hid : (0 : ℝ) * (q / 2) ^ 2 + (q - (q + a_shift) / 2 - 3 * (693 / 250)) * (q / 2) +
            (-q - 3 - 3 * (693 / 250)) =
            q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 3 + (3 * (q / 2) + 3) * (693 / 250)) := by ring
          linarith only [hid, hr3_00_lo])
      (by have hid : (0 : ℝ) * (α * q + β) ^ 2 + (q - (q + a_shift) / 2 - 3 * (693 / 250)) * (α * q + β) +
            (-q - 3 - 3 * (693 / 250)) =
            q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 3 + (3 * (α * q + β) + 3) * (693 / 250)) := by ring
          linarith only [hid, hr3_00_hi])
    have hid : (0 : ℝ) * d ^ 2 + (q - (q + a_shift) / 2 - 3 * (693 / 250)) * d +
        (-q - 3 - 3 * (693 / 250)) =
        q * (d - 1) - (((q + a_shift) / 2) * d + 3 + (3 * d + 3) * (693 / 250)) := by ring
    linarith
  have h01 : ((q + a_shift) / 2) * d + 3 - (2 * d + 3) + (2 * d + 3) * 2 * (d - 1) / 9 +
      d * (693 / 250) < q * (d - 1) := by
    have h := hconc (c2 := -4 / 9) (c1 := q - (q + a_shift) / 2 + 2 - 2 / 9 - 693 / 250)
      (c0 := -q + 6 / 9) (by norm_num)
      (by have hid : (-4 / 9 : ℝ) * (q / 2) ^ 2 + (q - (q + a_shift) / 2 + 2 - 2 / 9 - 693 / 250) * (q / 2) +
            (-q + 6 / 9) =
            q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 3 - (2 * (q / 2) + 3) + (2 * (q / 2) + 3) * 2 * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)) := by ring
          linarith)
      (by have hid : (-4 / 9 : ℝ) * (α * q + β) ^ 2 + (q - (q + a_shift) / 2 + 2 - 2 / 9 - 693 / 250) * (α * q + β) +
            (-q + 6 / 9) =
            q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 3 - (2 * (α * q + β) + 3) + (2 * (α * q + β) + 3) * 2 * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250)) := by ring
          linarith)
    have hid : (-4 / 9 : ℝ) * d ^ 2 + (q - (q + a_shift) / 2 + 2 - 2 / 9 - 693 / 250) * d + (-q + 6 / 9) =
        q * (d - 1) - (((q + a_shift) / 2) * d + 3 - (2 * d + 3) + (2 * d + 3) * 2 * (d - 1) / 9 + d * (693 / 250)) := by ring
    linarith
  have h10 : ((q + a_shift) / 2) * d - d + 11 * (1 + 2 * (d - 1)) + 2 * d * (693 / 250) <
      q * (d - 1) := by
    have h := hconc (c2 := 0) (c1 := q - (q + a_shift) / 2 + 1 - 22 - 2 * (693 / 250))
      (c0 := -q + 11) le_rfl
      (by have hid : (0 : ℝ) * (q / 2) ^ 2 + (q - (q + a_shift) / 2 + 1 - 22 - 2 * (693 / 250)) * (q / 2) + (-q + 11) =
            q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + 11 * (1 + 2 * (q / 2 - 1)) + (2 * (q / 2)) * (693 / 250)) := by ring
          linarith)
      (by have hid : (0 : ℝ) * (α * q + β) ^ 2 + (q - (q + a_shift) / 2 + 1 - 22 - 2 * (693 / 250)) * (α * q + β) + (-q + 11) =
            q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + 11 * (1 + 2 * (α * q + β - 1)) + (2 * (α * q + β)) * (693 / 250)) := by ring
          linarith)
    have hid : (0 : ℝ) * d ^ 2 + (q - (q + a_shift) / 2 + 1 - 22 - 2 * (693 / 250)) * d + (-q + 11) =
        q * (d - 1) - (((q + a_shift) / 2) * d - d + 11 * (1 + 2 * (d - 1)) + 2 * d * (693 / 250)) := by ring
    linarith
  have h11 : ((q + a_shift) / 2) * d - 2 * d + 11 * (1 + 2 * (d - 1)) +
      d * 2 * (d - 1) / 9 + d * (693 / 250) < q * (d - 1) := by
    have h := hconc (c2 := -2 / 9) (c1 := q - (q + a_shift) / 2 + 2 - 22 + 2 / 9 - 693 / 250)
      (c0 := -q + 11) (by norm_num)
      (by have hid : (-2 / 9 : ℝ) * (q / 2) ^ 2 + (q - (q + a_shift) / 2 + 2 - 22 + 2 / 9 - 693 / 250) * (q / 2) + (-q + 11) =
            q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - 2 * (q / 2) + 11 * (1 + 2 * (q / 2 - 1)) + (q / 2) * 2 * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)) := by ring
          linarith)
      (by have hid : (-2 / 9 : ℝ) * (α * q + β) ^ 2 + (q - (q + a_shift) / 2 + 2 - 22 + 2 / 9 - 693 / 250) * (α * q + β) + (-q + 11) =
            q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - 2 * (α * q + β) + 11 * (1 + 2 * (α * q + β - 1)) + (α * q + β) * 2 * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250)) := by ring
          linarith)
    have hid : (-2 / 9 : ℝ) * d ^ 2 + (q - (q + a_shift) / 2 + 2 - 22 + 2 / 9 - 693 / 250) * d + (-q + 11) =
        q * (d - 1) - (((q + a_shift) / 2) * d - 2 * d + 11 * (1 + 2 * (d - 1)) + d * 2 * (d - 1) / 9 + d * (693 / 250)) := by ring
    linarith
  have hd_ge8 : 8 ≤ d := hd8
  have hW_nn : 0 ≤ 1 + 2 * (d - 1) := by linarith
  have he_at0 : ((q + a_shift) / 2) * d + 3 - c +
      max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) + (3 * d + 3 - c) * (693 / 250) < q * (d - 1) := by
    have h := max_affine_lt_of_endpoints (A := -1 - 693 / 250)
      (B := ((q + a_shift) / 2) * d + 3 + (3 * d + 3) * (693 / 250))
      (W := 1 + 2 * (d - 1)) (θ := d - 8) (C := q * (d - 1)) hW_nn hc0 hc1
      (by
        have hm : max 0 ((0 : ℝ) - (d - 8)) = 0 := max_eq_left (by linarith)
        rw [hm]; linarith)
      (by
        have hm : max 0 ((d + 3) - (d - 8)) = 11 := by
          rw [show d + 3 - (d - 8) = (11 : ℝ) by ring]; norm_num
        rw [hm]; linarith)
    linarith
  have he_at1 : ((q + a_shift) / 2) * d + 3 - c - (2 * d + 3 - c) +
      max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) + (2 * d + 3 - c) * 2 * (d - 1) / 9 +
      d * (693 / 250) < q * (d - 1) := by
    have h := max_affine_lt_of_endpoints (A := -2 * (d - 1) / 9)
      (B := ((q + a_shift) / 2) * d + 3 - (2 * d + 3) + (2 * d + 3) * 2 * (d - 1) / 9 +
        d * (693 / 250))
      (W := 1 + 2 * (d - 1)) (θ := d - 8) (C := q * (d - 1)) hW_nn hc0 hc1
      (by
        have hm : max 0 ((0 : ℝ) - (d - 8)) = 0 := max_eq_left (by linarith)
        rw [hm]; linarith)
      (by
        have hm : max 0 ((d + 3) - (d - 8)) = 11 := by
          rw [show d + 3 - (d - 8) = (11 : ℝ) by ring]; norm_num
        rw [hm]
        have hid : (-2 * (d - 1) / 9) * (d + 3) +
            (((q + a_shift) / 2) * d + 3 - (2 * d + 3) + (2 * d + 3) * 2 * (d - 1) / 9 + d * (693 / 250)) +
            11 * (1 + 2 * (d - 1)) =
            ((q + a_shift) / 2) * d - 2 * d + 11 * (1 + 2 * (d - 1)) + d * 2 * (d - 1) / 9 + d * (693 / 250) := by ring
        linarith)
    have hid : (-2 * (d - 1) / 9) * c +
        (((q + a_shift) / 2) * d + 3 - (2 * d + 3) + (2 * d + 3) * 2 * (d - 1) / 9 + d * (693 / 250)) +
        max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) =
        ((q + a_shift) / 2) * d + 3 - c - (2 * d + 3 - c) +
        max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) + (2 * d + 3 - c) * 2 * (d - 1) / 9 + d * (693 / 250) := by ring
    linarith
  have ha := affine_lt_of_endpoints (A := 2 * (d - 1) / 9 - 1 - 693 / 250)
    (B := ((q + a_shift) / 2) * d + 3 - c + max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) +
      (3 * d + 3 - c) * (693 / 250))
    (C := q * (d - 1)) he0 he1 (by linarith)
    (by have hid : (2 * (d - 1) / 9 - 1 - 693 / 250) * (2 * d + 3 - c) +
          (((q + a_shift) / 2) * d + 3 - c + max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) +
            (3 * d + 3 - c) * (693 / 250)) =
          ((q + a_shift) / 2) * d + 3 - c - (2 * d + 3 - c) +
            max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) + (2 * d + 3 - c) * 2 * (d - 1) / 9 + d * (693 / 250) := by ring
        linarith)
  have hid : (2 * (d - 1) / 9 - 1 - 693 / 250) * e +
      (((q + a_shift) / 2) * d + 3 - c + max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) +
        (3 * d + 3 - c) * (693 / 250)) =
      ((q + a_shift) / 2) * d + 3 - c - e + max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) +
        e * 2 * (d - 1) / 9 + (3 * d + 3 - c - e) * (693 / 250) := by ring
  linarith

/-- Generic margin checker for the 3 unweighted regimes at linear upper bound `d ≤ α * q + β`,
cutoff `q₀`, and shift `a_shift`. Checks the 2-point endpoints in `c, e` and concave quadratic
endpoints in `d ∈ [q/2, α*q + β]`. -/
private lemma unweighted_margins_of_endpoints {q d q₀ α β a_shift : ℝ}
    (hq : q₀ ≤ q) (hd_lo : q / 2 ≤ d) (hd_hi : d ≤ α * q + β)
    (hgap : q / 2 < α * q + β)
    (hpre_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + q / 2))
    (hpre_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + (α * q + β)))
    (hr1_c0_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 8 + (2 * (q / 2) + 8) * (693 / 250)))
    (hr1_c0_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 8 + (2 * (α * q + β) + 8) * (693 / 250)))
    (hr1_c1_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + (q / 2 + 8) * (84 / 25) * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)))
    (hr1_c1_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + ((α * q + β) + 8) * (84 / 25) * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250)))
    (hr2_c0_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + (q / 2 - 1) + (3 * (q / 2) - 1) * (701 / 200)))
    (hr2_c0_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + (α * q + β - 1) + (3 * (α * q + β) - 1) * (701 / 200)))
    (hr2_c1_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + (2 * (q / 2) - 1) * (411 / 200) * (q / 2 - 1) / 11 + (q / 2) * (701 / 200)))
    (hr2_c1_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + (2 * (α * q + β) - 1) * (411 / 200) * (α * q + β - 1) / 11 + (α * q + β) * (701 / 200)))
    (hr3_00_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 3 + (3 * (q / 2) + 3) * (693 / 250)))
    (hr3_00_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 3 + (3 * (α * q + β) + 3) * (693 / 250)))
    (hr3_01_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + 3 - (2 * (q / 2) + 3) + (2 * (q / 2) + 3) * 2 * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)))
    (hr3_01_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + 3 - (2 * (α * q + β) + 3) + (2 * (α * q + β) + 3) * 2 * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250)))
    (hr3_10_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - q / 2 + 11 * (1 + 2 * (q / 2 - 1)) + (2 * (q / 2)) * (693 / 250)))
    (hr3_10_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - (α * q + β) + 11 * (1 + 2 * (α * q + β - 1)) + (2 * (α * q + β)) * (693 / 250)))
    (hr3_11_lo : 0 < q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) - 2 * (q / 2) + 11 * (1 + 2 * (q / 2 - 1)) + (q / 2) * 2 * (q / 2 - 1) / 9 + (q / 2) * (693 / 250)))
    (hr3_11_hi : 0 < q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) - 2 * (α * q + β) + 11 * (1 + 2 * (α * q + β - 1)) + (α * q + β) * 2 * (α * q + β - 1) / 9 + (α * q + β) * (693 / 250)))
    (hq0 : 16 ≤ q₀ := by norm_num) :
    (((q + a_shift) / 2) * d + d < q * (d - 1)) ∧
    (∀ c : ℝ, 0 ≤ c → c ≤ d + 8 →
      ((q + a_shift) / 2) * d + 8 - c + c * (84 / 25) * (d - 1) / 9 + (2 * d + 8 - c) * (693 / 250) <
        q * (d - 1)) ∧
    (∀ c : ℝ, 0 ≤ c → c ≤ 2 * d - 1 →
      ((q + a_shift) / 2) * d + (d - 1) - c + c * (411 / 200) * (d - 1) / 11 + (3 * d - 1 - c) * (701 / 200) <
        q * (d - 1)) ∧
    (∀ c e : ℝ, 0 ≤ c → c ≤ d + 3 → 0 ≤ e → e ≤ 2 * d + 3 - c →
      ((q + a_shift) / 2) * d + 3 - c - e + max 0 (c - (d - 8)) * (1 + 2 * (d - 1)) +
        e * 2 * (d - 1) / 9 + (3 * d + 3 - c - e) * (693 / 250) < q * (d - 1)) := by
  have hd8 : 8 ≤ d := by linarith
  refine ⟨?_,
    unweighted_margin_reg1 hd_lo hd_hi hgap hr1_c0_lo hr1_c0_hi hr1_c1_lo hr1_c1_hi,
    unweighted_margin_reg2 hd_lo hd_hi hgap hr2_c0_lo hr2_c0_hi hr2_c1_lo hr2_c1_hi,
    unweighted_margin_reg3 hd8 hd_lo hd_hi hgap hr3_00_lo hr3_00_hi hr3_01_lo hr3_01_hi
      hr3_10_lo hr3_10_hi hr3_11_lo hr3_11_hi⟩
  have h := concave_quad_pos_of_endpoints (c2 := 0) (c1 := q - (q + a_shift) / 2 - 1) (c0 := -q)
    le_rfl hgap hd_lo hd_hi
    (by have hid : (0 : ℝ) * (q / 2) ^ 2 + (q - (q + a_shift) / 2 - 1) * (q / 2) + (-q) =
          q * (q / 2 - 1) - (((q + a_shift) / 2) * (q / 2) + q / 2) := by ring
        linarith only [hid, hpre_lo])
    (by have hid : (0 : ℝ) * (α * q + β) ^ 2 + (q - (q + a_shift) / 2 - 1) * (α * q + β) + (-q) =
          q * (α * q + β - 1) - (((q + a_shift) / 2) * (α * q + β) + (α * q + β)) := by ring
        linarith only [hid, hpre_hi])
  have hid : (0 : ℝ) * d ^ 2 + (q - (q + a_shift) / 2 - 1) * d + (-q) =
      q * (d - 1) - (((q + a_shift) / 2) * d + d) := by ring
  linarith

/-- Generic inductive driver for unweighted linear/diagonal windows (`d ≤ q`, `a_shift = -1`). -/
private theorem girth_linear_window_inductive (q : ℕ) (hq : 70 ≤ q) (d_cap : ℕ)
    (hcap : d_cap ≤ q)
    (hmarg : ∀ d : ℕ, q / 2 + 2 ≤ d → d ≤ d_cap →
      ((((q : ℝ) + (-1)) / 2) * (d : ℝ) + (d : ℝ) < (q : ℝ) * ((d : ℝ) - 1)) ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ (d : ℝ) + 8 →
        (((q : ℝ) + (-1)) / 2) * (d : ℝ) + 8 - c +
          c * (84 / 25) * ((d : ℝ) - 1) / 9 + (2 * (d : ℝ) + 8 - c) * (693 / 250) <
          (q : ℝ) * ((d : ℝ) - 1)) ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ 2 * (d : ℝ) - 1 →
        (((q : ℝ) + (-1)) / 2) * (d : ℝ) + ((d : ℝ) - 1) - c +
          c * (411 / 200) * ((d : ℝ) - 1) / 11 + (3 * (d : ℝ) - 1 - c) * (701 / 200) <
          (q : ℝ) * ((d : ℝ) - 1)) ∧
      (∀ c e : ℝ, 0 ≤ c → c ≤ (d : ℝ) + 3 → 0 ≤ e → e ≤ 2 * (d : ℝ) + 3 - c →
        (((q : ℝ) + (-1)) / 2) * (d : ℝ) + 3 - c - e +
          max 0 (c - ((d : ℝ) - 8)) * (1 + 2 * ((d : ℝ) - 1)) +
          e * 2 * ((d : ℝ) - 1) / 9 + (3 * (d : ℝ) + 3 - c - e) * (693 / 250) <
          (q : ℝ) * ((d : ℝ) - 1))) :
    ∀ d : ℕ, 1 ≤ d → d ≤ d_cap →
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : Digraph V),
        QFree G q → (∀ v : V, d ≤ outDeg G v) →
        (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
        q * d + 1 ≤ Fintype.card V := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1 hdcap V _ _ G hQ hdeg
    by_cases hbase : d ≤ q / 2 + 1
    · have hball := unweighted_halfRadius_ball_growth G (by omega) hd1 hQ (by omega) hdeg
      exact ⟨hball, card_order_of_halfRadius G (by omega) hQ hball⟩
    · have hd_lo : q / 2 + 2 ≤ d := by omega
      have hball : ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
          j * d ≤ (puncturedOutBall G o j).card := by
        by_contra hfail
        push Not at hfail
        rcases hfail with ⟨o, j₀, hj₀1, hj₀l, hj₀lt⟩
        have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ (q + 1) / 2 ∧ (puncturedOutBall G o j).card < j * d :=
          ⟨j₀, hj₀1, hj₀l, hj₀lt⟩
        let j := Nat.find hex
        have hj_spec := Nat.find_spec hex
        have hj1 : 1 ≤ j := hj_spec.1
        have hjl : j ≤ (q + 1) / 2 := hj_spec.2.1
        have hjlt : (puncturedOutBall G o j).card < j * d := hj_spec.2.2
        have hj_prev : ∀ k : ℕ, k < j → k * d ≤ (puncturedOutBall G o k).card := by
          intro k hkj
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp
          · by_contra hlt
            push Not at hlt
            exact Nat.find_min hex hkj ⟨hkpos, le_trans (le_of_lt hkj) hjl, hlt⟩
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have hj_eq : j = 1 := by omega
          rw [hj_eq, puncturedOutBall_one, one_mul] at hjlt
          have := hdeg o; unfold outDeg at this; omega
        have hj3 : 3 ≤ j := by
          by_contra hlt
          have hj_eq : j = 2 := by omega
          rw [hj_eq] at hjlt
          have := unweighted_radius_two_ball_growth G (by omega) hd1 (by omega) hQ hdeg o
          omega
        have hja : ((j - 1 : ℕ) : ℝ) ≤ ((q : ℝ) + (-1)) / 2 := by
          have h1 : 2 * (j - 1) ≤ q - 1 := by omega
          have hc : 2 * ((j - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h1
          have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        rcases hmarg d hd_lo hdcap with ⟨hm0, hm1, hm2, hm3⟩
        have hord_D : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : Digraph W),
            QFree H q → (∀ x : W, d - 1 ≤ outDeg H x) → q * (d - 1) + 1 ≤ Fintype.card W :=
          fun W _ _ H hQH hdegH => (ih (d - 1) (by omega) (by omega) (by omega) H hQH hdegH).2
        rcases unweighted_first_failure_forces_trap G hq (by omega) (by omega) hQ hdeg o hj3 (by omega)
            hja hjlt hj_prev hord_D hm0 hm1 hm2 hm3 with ⟨U, hUA, hUne, hv1, hv3, _, hUdeg⟩
        -- Since `d ≤ q`, NO nonempty trapped subset `U ⊆ L_{j-1}(o)` can exist!
        have hX_ge : (j - 1) * d ≤ (puncturedOutBall G o (j - 1)).card := hj_prev (j - 1) (by omega)
        have hP_ge : (j - 2) * d ≤ (puncturedOutBall G o (j - 2)).card := hj_prev (j - 2) (by omega)
        have hHj_eq : (puncturedOutBall G o j).card =
            (puncturedOutBall G o (j - 1)).card + (outLayer G o j).card := by
          have h1 : j = (j - 1) + 1 := by omega
          conv_lhs => rw [h1]
          simpa [← h1] using card_puncturedOutBall_succ G o (j - 1)
        have hX_eq : (puncturedOutBall G o (j - 1)).card =
            (puncturedOutBall G o (j - 2)).card + (outLayer G o (j - 1)).card := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          conv_lhs => rw [h1]
          simpa [← h1] using card_puncturedOutBall_succ G o (j - 2)
        have hA_le : (outLayer G o (j - 1)).card ≤ d + (d - (outLayer G o j).card) - 1 := by
          have h1 : j * d = (j - 2) * d + 2 * d := by
            have : j = (j - 2) + 2 := by omega
            conv_lhs => rw [this, Nat.add_mul]
          omega
        have : Nonempty {x : V // x ∈ U} := hUne.to_subtype
        have hU_ge := high_girth_qFree_exact_bound (G.induce U) (r := d - (outLayer G o j).card)
          hv1 (fun x => by rw [outN_induce_card]; exact hUdeg x.1 x.2) (by omega) (qFree_induce hQ U)
        rw [Fintype.card_coe] at hU_ge
        have hU_le : U.card ≤ (outLayer G o (j - 1)).card := Finset.card_le_card hUA
        let v := d - (outLayer G o j).card
        have hv_mul : v * q = (v - 1) * q + q := by
          have : v = (v - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.add_mul, one_mul]
        have hv_ge : (v - 1) * 1 ≤ (v - 1) * q := Nat.mul_le_mul_left (v - 1) (by omega)
        change v * q + 1 ≤ U.card at hU_ge
        change (outLayer G o (j - 1)).card ≤ d + v - 1 at hA_le
        omega
      exact ⟨hball, card_order_of_halfRadius G (by omega) hQ hball⟩

/-- **100%-Table-Free `3/4`-Linear Window (`q ≥ 70`, `4 * d ≤ 3 * q`, `1 ≤ d`):**
Every nonempty finite `QFree G q` digraph with minimum out-degree `≥ d` satisfies
pointwise half-radius ball growth `j * d ≤ |H_j(o)|` (`1 ≤ j ≤ ⌈q/2⌉`) and `q * d + 1 ≤ |V|`. -/
theorem girth_threeFourths_linear_window {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 70 ≤ q) (hd1 : 1 ≤ d) (h34 : 4 * d ≤ 3 * q) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V := by
  have h := girth_linear_window_inductive q hq ((3 * q) / 4) (by omega) (fun d' hd'_lo hd'_hi => by
    have hq_r : (70 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hd_lo : (q : ℝ) / 2 ≤ (d' : ℝ) := by
      have : q ≤ 2 * d' := by omega
      have hc : (q : ℝ) ≤ 2 * (d' : ℝ) := by exact_mod_cast this
      linarith
    have hd_hi : (d' : ℝ) ≤ (3 / 4 : ℝ) * (q : ℝ) + 0 := by
      have : 4 * d' ≤ 3 * q := by omega
      have hc : 4 * (d' : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast this
      linarith
    exact unweighted_margins_of_endpoints (q₀ := 70) (α := 3 / 4) (β := 0) (a_shift := -1)
      hq_r hd_lo hd_hi (by linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -5 / 4) (C := 0) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 3 / 8) (B := -11 / 8) (C := 0) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -1761 / 500) (C := -3772 / 125) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 3 / 8) (B := -4783 / 1000) (C := -3772 / 125) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 47 / 300) (B := -2207 / 750) (C := 224 / 75) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 33 / 200) (B := -1957 / 500) (C := 224 / 75) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -2603 / 400) (C := 901 / 200) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 3 / 8) (B := -7409 / 800) (C := 901 / 200) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 689 / 4400) (B := -3789 / 2200) (C := -411 / 2200) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 2901 / 17600) (B := -9167 / 4400) (C := -411 / 2200) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -1227 / 250) (C := -2829 / 250) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 3 / 8) (B := -3431 / 500) (C := -2829 / 250) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 36) (B := -1403 / 1125) (C := 2 / 3) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 8) (B := -514 / 375) (C := 2 / 3) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -7011 / 500) (C := 11) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 3 / 8) (B := -20533 / 1000) (C := 11) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 7 / 36) (B := -13528 / 1125) (C := 11) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -13153 / 750) (C := 11) (q₀ := 70) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith))
  exact h d hd1 (by omega) G hQ hdeg

/-- **100%-Table-Free `5/6 + 1`-Linear Window (`q ≥ 74`, `6 * d ≤ 5 * q + 6`, `1 ≤ d`):**
Slightly stronger than `6 * d ≤ 5 * q` so that layered-power pullback at `s ≥ 74` requires zero
divisibility caveats. -/
theorem girth_fiveSixths_plus_one_window {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 74 ≤ q) (hd1 : 1 ≤ d) (h56 : 6 * d ≤ 5 * q + 6) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V := by
  have h := girth_linear_window_inductive q (by omega) ((5 * q + 6) / 6) (by omega) (fun d' hd'_lo hd'_hi => by
    have hq_r : (74 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hd_lo : (q : ℝ) / 2 ≤ (d' : ℝ) := by
      have : q ≤ 2 * d' := by omega
      have hc : (q : ℝ) ≤ 2 * (d' : ℝ) := by exact_mod_cast this
      linarith
    have hd_hi : (d' : ℝ) ≤ (5 / 6 : ℝ) * (q : ℝ) + 1 := by
      have : 6 * d' ≤ 5 * q + 6 := by omega
      have hc : 6 * (d' : ℝ) ≤ 5 * (q : ℝ) + 6 := by exact_mod_cast this
      linarith
    exact unweighted_margins_of_endpoints (q₀ := 74) (α := 5 / 6) (β := 1) (a_shift := -1)
      hq_r hd_lo hd_hi (by linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -5 / 4) (C := 0) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 12) (B := -11 / 12) (C := -1 / 2) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -1761 / 500) (C := -3772 / 125) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 12) (B := -1411 / 300) (C := -1761 / 50) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 47 / 300) (B := -2207 / 750) (C := 224 / 75) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 17 / 108) (B := -109 / 25) (C := -159 / 125) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -2603 / 400) (C := 901 / 200) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 12) (B := -2323 / 240) (C := -651 / 100) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 689 / 4400) (B := -3789 / 2200) (C := -411 / 2200) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 83 / 528) (B := -3071 / 1320) (C := -401 / 200) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -1227 / 250) (C := -2829 / 250) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 12) (B := -526 / 75) (C := -4783 / 250) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 36) (B := -1403 / 1125) (C := 2 / 3) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 35 / 324) (B := -2231 / 1350) (C := -34 / 125) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -7011 / 500) (C := 11) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 12) (B := -6661 / 300) (C := -3761 / 250) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 7 / 36) (B := -13528 / 1125) (C := 11) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 85 / 324) (B := -25981 / 1350) (C := -1409 / 125) (q₀ := 74) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith))
  exact h d hd1 (by omega) G hQ hdeg

/-- **100%-Table-Free `5/6`-Linear Window (`q ≥ 74`, `6 * d ≤ 5 * q`, `1 ≤ d`):**
Every nonempty finite `QFree G q` digraph with minimum out-degree `≥ d` satisfies
`j * d ≤ |H_j(o)|` (`1 ≤ j ≤ ⌈q/2⌉`) and `q * d + 1 ≤ |V|`. -/
theorem girth_fiveSixths_linear_window {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 74 ≤ q) (hd1 : 1 ≤ d) (h56 : 6 * d ≤ 5 * q) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V :=
  girth_fiveSixths_plus_one_window G hq hd1 (by omega) hQ hdeg

/-- **100%-Table-Free Full Diagonal Window (`q ≥ 83`, `1 ≤ d ≤ q`):**
Every nonempty finite `QFree G q` digraph with minimum out-degree `≥ d` satisfies
`j * d ≤ |H_j(o)|` (`1 ≤ j ≤ ⌈q/2⌉`) and `q * d + 1 ≤ |V|`. -/
theorem girth_diagonal_window {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 83 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V := by
  have h := girth_linear_window_inductive q (by omega) q le_rfl (fun d' hd'_lo hd'_hi => by
    have hq_r : (83 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hd_lo : (q : ℝ) / 2 ≤ (d' : ℝ) := by
      have : q ≤ 2 * d' := by omega
      have hc : (q : ℝ) ≤ 2 * (d' : ℝ) := by exact_mod_cast this
      linarith
    have hd_hi : (d' : ℝ) ≤ 1 * (q : ℝ) + 0 := by
      have hc : (d' : ℝ) ≤ (q : ℝ) := by exact_mod_cast hd'_hi
      linarith
    exact unweighted_margins_of_endpoints (q₀ := 83) (α := 1) (β := 0) (a_shift := -1)
      hq_r hd_lo hd_hi (by linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -5 / 4) (C := 0) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 2) (B := -3 / 2) (C := 0) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -1761 / 500) (C := -3772 / 125) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 2) (B := -1511 / 250) (C := -3772 / 125) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 47 / 300) (B := -2207 / 750) (C := 224 / 75) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 19 / 150) (B := -1832 / 375) (C := 224 / 75) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -2603 / 400) (C := 901 / 200) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 2) (B := -2403 / 200) (C := 901 / 200) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 689 / 4400) (B := -3789 / 2200) (C := -411 / 2200) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 139 / 1100) (B := -2689 / 1100) (C := -411 / 2200) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -1227 / 250) (C := -2829 / 250) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 2) (B := -1102 / 125) (C := -2829 / 250) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 36) (B := -1403 / 1125) (C := 2 / 3) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 18) (B := -1681 / 1125) (C := 2 / 3) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 4) (B := -7011 / 500) (C := 11) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 1 / 2) (B := -6761 / 250) (C := 11) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 7 / 36) (B := -13528 / 1125) (C := 11) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
      (by have := quad_pos_of_corners (A := 5 / 18) (B := -25931 / 1125) (C := 11) (q₀ := 83) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith))
  exact h d hd1 hdq G hQ hdeg

/-- **100%-Table-Free Subdiagonal Unit-Record Ball Window (`q ≥ 89`, `1 ≤ d ≤ q + 3`):**
Whenever `|H_j(o)| < j * d` at a first failure `1 ≤ j ≤ ⌈q/2⌉ + 1` (assuming the inductive order
bound `q * (d - 1) + 1 ≤ |V'|` for `QFree(q)` digraphs of minimum out-degree `≥ d - 1`),
there MUST exist a strongly-connected **unit-record trap** `T ⊆ L_{j-1}(o)` satisfying:
1. `T.Nonempty` and `∀ u ∈ T, 1 ≤ (G.outN {u} ∩ T).card`,
2. `q + 1 ≤ T.card ∧ T.card ≤ d`,
3. `outBoundary G T = outLayer G o j` and `(outBoundary G T).card = d - 1`, and
4. `∀ x ∈ T, ∀ y ∈ T, ∃ k, ReachInOn G T k x y`. -/
theorem girth_unit_record_ball_window {V : Type u} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d j : ℕ} (hq : 89 ≤ q) (hd1 : 1 ≤ d) (hd_hi : d ≤ q + 3) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v)
    (hord_D : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : Digraph W),
      QFree H q → (∀ x : W, d - 1 ≤ outDeg H x) → q * (d - 1) + 1 ≤ Fintype.card W)
    (o : V) (hj1 : 1 ≤ j) (hjl : j ≤ (q + 1) / 2 + 1)
    (hj_fail : (puncturedOutBall G o j).card < j * d)
    (hj_prev : ∀ k : ℕ, k < j → k * d ≤ (puncturedOutBall G o k).card) :
    ∃ T : Finset V, T ⊆ outLayer G o (j - 1) ∧ T.Nonempty ∧
      (∀ u ∈ T, 1 ≤ (G.outN {u} ∩ T).card) ∧
      q + 1 ≤ T.card ∧ T.card ≤ d ∧
      outBoundary G T = outLayer G o j ∧ (outBoundary G T).card = d - 1 ∧
      (∀ x ∈ T, ∀ y ∈ T, ∃ k : ℕ, ReachInOn G T k x y) := by
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj_eq : j = 1 := by omega
    rw [hj_eq, puncturedOutBall_one, one_mul] at hj_fail
    have := hdeg o; unfold outDeg at this; omega
  -- Helper: extract strongly-connected unit-record trap `T` from any trapped `U ⊆ L_{j-1}(o)`
  have htrap_extract : ∀ (U : Finset V), U ⊆ outLayer G o (j - 1) → U.Nonempty →
      (∀ u ∈ U, G.outN {u} ⊆ U ∪ outLayer G o j) →
      (∀ u ∈ U, d - (outLayer G o j).card ≤ (G.outN {u} ∩ U).card) →
      (outLayer G o j).card < d →
      U.card ≤ d + (d - (outLayer G o j).card) - 1 →
      ∃ T : Finset V, T ⊆ outLayer G o (j - 1) ∧ T.Nonempty ∧
        (∀ u ∈ T, 1 ≤ (G.outN {u} ∩ T).card) ∧
        q + 1 ≤ T.card ∧ T.card ≤ d ∧
        outBoundary G T = outLayer G o j ∧ (outBoundary G T).card = d - 1 ∧
        (∀ x ∈ T, ∀ y ∈ T, ∃ k : ℕ, ReachInOn G T k x y) := by
    intro U hUA hUne hUout hUdeg hblt hUcard
    let v := d - (outLayer G o j).card
    have hv1 : 1 ≤ v := by omega
    have hv_eq1 : v = 1 := by
      by_contra hne1
      have hv2 : 2 ≤ v := by omega
      have hU' : U.card ≤ d + v - 1 := hUcard
      have : Nonempty {x : V // x ∈ U} := hUne.to_subtype
      by_cases hvq : v ≤ q
      · have hordU := (girth_diagonal_window (G.induce U) (by omega) (by omega) hvq
          (qFree_induce hQ U) (fun x => by rw [outN_induce_card]; exact hUdeg x.1 x.2)).2
        rw [Fintype.card_coe] at hordU
        have hmul : (q - 1) * 2 ≤ (q - 1) * v := Nat.mul_le_mul_left (q - 1) hv2
        have hqv : q * v = (q - 1) * v + v := by
          rw [← Nat.add_one_mul]; congr 1; omega
        omega
      · have hordU := (girth_diagonal_window (G.induce U) (by omega) (by omega) le_rfl
          (qFree_induce hQ U) (fun x => by
            rw [outN_induce_card]
            have := hUdeg x.1 x.2; omega)).2
        rw [Fintype.card_coe] at hordU
        have hv_le_d : v ≤ d := Nat.sub_le _ _
        have hqq : 89 * q ≤ q * q := Nat.mul_le_mul_right q hq
        omega
    have hb_eq : (outLayer G o j).card = d - 1 := by omega
    rcases exists_minimal_outClosed_trap G U hUne with ⟨T, hTU, hTne, hTout, hTsc⟩
    have hTdeg1 : ∀ u ∈ T, 1 ≤ (G.outN {u} ∩ T).card := by
      intro u huT
      have hsub : G.outN {u} ∩ U ⊆ G.outN {u} ∩ T := by
        intro y hy
        rcases Finset.mem_inter.1 hy with ⟨hyO, hyU⟩
        rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        exact Finset.mem_inter.2 ⟨hyO, hTout u huT y hyU (hz ▸ hzy)⟩
      have h1 := hUdeg u (hTU huT)
      have h2 := Finset.card_le_card hsub
      omega
    have : Nonempty {x : V // x ∈ T} := hTne.to_subtype
    have hT_ge : q + 1 ≤ T.card := by
      have hSF : (G.induce T).SinkFree := (sinkFree_iff_one_le_outDeg _).2 fun x => by
        rw [outN_induce_card]; exact hTdeg1 x.1 x.2
      have h := qFree_lt_card_of_sinkFree (G.induce T) hSF (qFree_induce hQ T)
      rw [Fintype.card_coe] at h; omega
    have hT_le : T.card ≤ d := by
      have := Finset.card_le_card hTU
      omega
    have hbd_sub : outBoundary G T ⊆ outLayer G o j := by
      intro y hy
      rcases mem_outBoundary.1 hy with ⟨hynotT, x, hxT, hxy⟩
      have hyUorL := hUout x (hTU hxT) (G.mem_outN.2 ⟨x, Finset.mem_singleton_self _, hxy⟩)
      rcases Finset.mem_union.1 hyUorL with hyU | hyL
      · exact absurd (hTout x hxT y hyU hxy) hynotT
      · exact hyL
    have hex_deg1 : ∃ u ∈ T, (G.outN {u} ∩ T).card ≤ 1 := by
      by_contra hall
      push Not at hall
      have h2q := exact_minOutDeg_two_qFree_bound (G.induce T)
        (fun x => by rw [outN_induce_card]; have := hall x.1 x.2; omega) (qFree_induce hQ T)
      rw [Fintype.card_coe] at h2q; omega
    rcases hex_deg1 with ⟨u₀, hu₀T, hu₀le1⟩
    have hsub_u0 : G.outN {u₀} ⊆ (G.outN {u₀} ∩ T) ∪ outBoundary G T := by
      intro y hy
      by_cases hyT : y ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hyT⟩)
      · rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        exact Finset.mem_union_right _ (mem_outBoundary.2 ⟨hyT, u₀, hu₀T, hz ▸ hzy⟩)
    have hbd_ge : d - 1 ≤ (outBoundary G T).card := by
      have h1 := Finset.card_le_card hsub_u0
      have h2 := Finset.card_union_le (G.outN {u₀} ∩ T) (outBoundary G T)
      have h3 : d ≤ (G.outN {u₀}).card := hdeg u₀
      omega
    have hbd_eq : outBoundary G T = outLayer G o j :=
      Finset.eq_of_subset_of_card_le hbd_sub (by omega)
    exact ⟨T, hTU.trans hUA, hTne, hTdeg1, hT_ge, hT_le, hbd_eq, by rw [hbd_eq, hb_eq], hTsc⟩
  -- Handle `j = 2` directly!
  by_cases hj2eq : j = 2
  · subst hj2eq
    let L₁ := outLayer G o 1
    let L₂ := outLayer G o 2
    have hL₁_eq : L₁ = G.outN {o} := outLayer_one G o
    have hH₂ : (puncturedOutBall G o 2).card = L₁.card + L₂.card := by
      have h := card_puncturedOutBall_succ G o 1
      rw [puncturedOutBall_one] at h; simpa [L₁, L₂, hL₁_eq] using h
    have hL₁_ge : d ≤ L₁.card := by rw [hL₁_eq]; exact hdeg o
    have hL₂_lt : L₂.card < d := by omega
    have hL₁_ne : L₁.Nonempty := Finset.card_pos.1 (by omega)
    have hL₁_out : ∀ u ∈ L₁, G.outN {u} ⊆ L₁ ∪ L₂ := by
      intro u hu
      have hu1 : u ∈ puncturedOutBall G o 1 := by rw [puncturedOutBall_one, ← hL₁_eq]; exact hu
      have hsub := outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu1
      rw [puncturedOutBall_succ, puncturedOutBall_one, ← hL₁_eq] at hsub
      exact hsub
    have hL₁_deg : ∀ u ∈ L₁, d - L₂.card ≤ (G.outN {u} ∩ L₁).card := by
      intro u hu
      have hsub : G.outN {u} ⊆ (G.outN {u} ∩ L₁) ∪ L₂ := by
        intro y hy
        rcases Finset.mem_union.1 (hL₁_out u hu hy) with hy1 | hy2
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hy1⟩)
        · exact Finset.mem_union_right _ hy2
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (G.outN {u} ∩ L₁) L₂
      have h3 : d ≤ (G.outN {u}).card := hdeg u
      omega
    exact htrap_extract L₁ Subset.rfl hL₁_ne hL₁_out hL₁_deg hL₂_lt
      (by dsimp only [L₁, L₂] at hH₂ hL₂_lt ⊢; omega)
  · -- `3 ≤ j ≤ (q + 1) / 2 + 1`
    have hj3 : 3 ≤ j := by omega
    by_cases hd_half : 2 * d < q
    · exfalso
      -- `d ≤ (q - 1) / 2`, so `(j - 1) + d ≤ (q + 1) / 2 + (q - 1) / 2 = q`!
      let X : Finset V := puncturedOutBall G o (j - 1)
      let A : Finset V := outLayer G o (j - 1)
      let L : Finset V := outLayer G o j
      have hHj_eq : (puncturedOutBall G o j).card = X.card + L.card := by
        have h1 : j = (j - 1) + 1 := by omega
        conv_lhs => rw [h1]
        simpa [X, L, ← h1] using card_puncturedOutBall_succ G o (j - 1)
      have hX_eq : X.card = (puncturedOutBall G o (j - 2)).card + A.card := by
        have h1 : j - 1 = (j - 2) + 1 := by omega
        dsimp only [X, A]
        conv_lhs => rw [h1]
        simpa [← h1] using card_puncturedOutBall_succ G o (j - 2)
      have hX_ge : (j - 1) * d ≤ X.card := hj_prev (j - 1) (by omega)
      have hP_ge : (j - 2) * d ≤ (puncturedOutBall G o (j - 2)).card := hj_prev (j - 2) (by omega)
      let b : ℕ := L.card
      have hb_lt : b < d := by
        have : j * d = (j - 1) * d + d := by
          have h1 : j = (j - 1) + 1 := by omega
          conv_lhs => rw [h1, Nat.add_mul, one_mul]
        omega
      let v : ℕ := d - b
      have hv1 : 1 ≤ v := by omega
      have hX_out : ∀ u ∈ X, G.outN {u} ⊆ X ∪ L := by
        intro u hu
        have h1 : j = (j - 1) + 1 := by omega
        have hsub := outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu
        rw [puncturedOutBall_succ] at hsub; simpa [X, L, ← h1] using hsub
      have hP_out : ∀ u ∈ X, u ∉ A → G.outN {u} ⊆ X := by
        intro u hu huA
        have hu_prev : u ∈ puncturedOutBall G o (j - 2) := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          dsimp only [X] at hu; rw [h1, puncturedOutBall_succ] at hu
          exact (Finset.mem_union.1 hu).resolve_right (by simpa [A, ← h1] using huA)
        have h1 : j - 1 = (j - 2) + 1 := by omega
        dsimp only [X]; rw [h1]
        exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu_prev
      have hA_inX : ∀ u ∈ A, v ≤ (G.outN {u} ∩ X).card := by
        intro u huA
        have huX : u ∈ X := outLayer_subset_puncturedOutBall G o (by omega) le_rfl huA
        have hsub : G.outN {u} ⊆ (G.outN {u} ∩ X) ∪ L := by
          intro y hy
          rcases Finset.mem_union.1 (hX_out u huX hy) with hyX | hyL
          · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hyX⟩)
          · exact Finset.mem_union_right _ hyL
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (G.outN {u} ∩ X) L
        have h3 : d ≤ (G.outN {u}).card := hdeg u
        omega
      have hA_hasNb : ∀ u : {x : V // x ∈ A}, ∃ y : V, y ∈ G.outN {u.1} ∩ X := fun u =>
        Finset.card_pos.1 (by have := hA_inX u.1 u.2; omega)
      choose f hf using hA_hasNb
      let S : Finset V := Finset.univ.image f
      have hS_sub : S ⊆ X := by
        intro y hy; rcases Finset.mem_image.1 hy with ⟨u, _, rfl⟩
        exact (Finset.mem_inter.1 (hf u)).2
      have hS_card : S.card ≤ A.card := le_trans Finset.card_image_le (by simp)
      let m : V → ℕ := fun z => if z ∈ S then 1 + b else 1
      have hX_ne : X.Nonempty :=
        Finset.card_pos.1 (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hX_ge)
      rcases hX_ne with ⟨x₀, hx₀⟩
      rcases induce_fiberBlowup_properties hQ X m ⟨x₀, hx₀, by dsimp only [m]; split_ifs <;> omega⟩
        with ⟨hNe, hQ', hCard, hOut⟩
      have hdeg' : ∀ x : Σ z : {z : V // z ∈ X}, Fin (m z.1),
          d ≤ outDeg (fiberBlowup (G.induce X) (fun z => m z.1)) x := by
        intro x
        rw [hOut x]
        by_cases hxA : x.1.1 ∈ A
        · let y := f ⟨x.1.1, hxA⟩
          have hy_mem : y ∈ G.outN {x.1.1} ∩ X := hf ⟨x.1.1, hxA⟩
          have hyS : y ∈ S := Finset.mem_image.2 ⟨⟨x.1.1, hxA⟩, Finset.mem_univ _, rfl⟩
          have hge1 : (G.outN {x.1.1} ∩ X).card + b ≤ ∑ z ∈ G.outN {x.1.1} ∩ X, m z := by
            calc
              (G.outN {x.1.1} ∩ X).card + b
                  = ∑ z ∈ G.outN {x.1.1} ∩ X, (1 + if z = y then b else 0) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                      Finset.sum_ite_eq']
                    simp only [hy_mem, ↓reduceIte]
              _ ≤ ∑ z ∈ G.outN {x.1.1} ∩ X, m z := by
                    refine Finset.sum_le_sum fun z _ => ?_
                    dsimp only [m]
                    split_ifs with h1 h2 <;> try omega
                    subst h1; exact absurd hyS h2
          have := hA_inX x.1.1 hxA
          omega
        · have hsub := hP_out x.1.1 x.1.2 hxA
          rw [Finset.inter_eq_left.2 hsub]
          have hge1 : (G.outN {x.1.1}).card ≤ ∑ z ∈ G.outN {x.1.1}, m z := by
            calc
              (G.outN {x.1.1}).card = ∑ _z ∈ G.outN {x.1.1}, 1 := by simp
              _ ≤ ∑ z ∈ G.outN {x.1.1}, m z := Finset.sum_le_sum fun z _ => by
                dsimp only [m]; split_ifs <;> omega
          have := hdeg x.1.1; unfold outDeg at this; omega
      have hord' := high_girth_qFree_exact_bound (fiberBlowup (G.induce X) (fun z => m z.1))
        hd1 hdeg' (by omega) hQ'
      rw [hCard] at hord'
      have hsum_m : ∑ z ∈ X, m z = X.card + S.card * b := by
        have h1 : ∀ z, m z = 1 + if z ∈ S then b else 0 := fun z => by dsimp only [m]; split_ifs <;> omega
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        have hfilt : X.filter (· ∈ S) = S := by
          ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
        rw [hfilt]
      rw [hsum_m] at hord'
      have hX_lt : X.card + 1 ≤ (j - 1) * d + v := by
        have : j * d = (j - 1) * d + d := by
          have h1 : j = (j - 1) + 1 := by omega
          conv_lhs => rw [h1, Nat.add_mul, one_mul]
        omega
      have hA_lt : A.card + 1 ≤ d + v := by
        have : (j - 1) * d = (j - 2) * d + d := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          conv_lhs => rw [h1, Nat.add_mul, one_mul]
        omega
      have hjd_le_q : (j - 1) + d ≤ q := by omega
      have hr1 : (q : ℝ) * (d : ℝ) + 1 ≤ ((j - 1 : ℕ) : ℝ) * (d : ℝ) + (v : ℝ) - 1 +
          ((d : ℝ) + (v : ℝ) - 1) * ((d : ℝ) - (v : ℝ)) := by
        have h1 : (q : ℝ) * (d : ℝ) + 1 ≤ (X.card : ℝ) + (S.card : ℝ) * (b : ℝ) := by
          rw [Nat.mul_comm] at hord'
          have : ((q * d + 1 : ℕ) : ℝ) ≤ ((X.card + S.card * b : ℕ) : ℝ) := by exact_mod_cast hord'
          push_cast at this; linarith
        have h2 : (X.card : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * (d : ℝ) + (v : ℝ) - 1 := by
          have : ((X.card + 1 : ℕ) : ℝ) ≤ (((j - 1) * d + v : ℕ) : ℝ) := by exact_mod_cast hX_lt
          push_cast at this; linarith
        have h3 : (S.card : ℝ) ≤ (d : ℝ) + (v : ℝ) - 1 := by
          have : ((S.card + 1 : ℕ) : ℝ) ≤ ((d + v : ℕ) : ℝ) := by exact_mod_cast (show S.card + 1 ≤ d + v by omega)
          push_cast at this; linarith
        have h4 : (b : ℝ) = (d : ℝ) - (v : ℝ) := by
          have : b + v = d := by omega
          have hc : (b : ℝ) + (v : ℝ) = (d : ℝ) := by exact_mod_cast this
          linarith
        have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith
      have hjd_r : ((j - 1 : ℕ) : ℝ) + (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hjd_le_q
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith [sq_nonneg ((v : ℝ) - 1)]
    · -- `q / 2 ≤ d ≤ q + 3`: invoke the 3-regime engine at `a_shift = 1`, `q₀ = 89`, `α = 1`, `β = 3`!
      have hq_r : (89 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hd_lo_r : (q : ℝ) / 2 ≤ (d : ℝ) := by
        have : q ≤ 2 * d := by omega
        have hc : (q : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
        linarith
      have hd_hi_r : (d : ℝ) ≤ 1 * (q : ℝ) + 3 := by
        have hc : (d : ℝ) ≤ (q : ℝ) + 3 := by exact_mod_cast hd_hi
        linarith
      have hja : ((j - 1 : ℕ) : ℝ) ≤ ((q : ℝ) + 1) / 2 := by
        have : 2 * (j - 1) ≤ q + 1 := by omega
        have hc : 2 * ((j - 1 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast this
        linarith
      rcases unweighted_margins_of_endpoints (q₀ := 89) (α := 1) (β := 3) (a_shift := 1)
          hq_r hd_lo_r hd_hi_r (by linarith)
          (by have := quad_pos_of_corners (A := 1 / 4) (B := -7 / 4) (C := 0) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 2) (B := -1) (C := -9 / 2) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 4) (B := -2011 / 500) (C := -3772 / 125) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 2) (B := -693 / 125) (C := -12077 / 250) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 47 / 300) (B := -1291 / 375) (C := 224 / 75) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 19 / 150) (B := -4969 / 750) (C := -5636 / 375) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 4) (B := -2803 / 400) (C := 901 / 200) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 2) (B := -2303 / 200) (C := -1577 / 50) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 689 / 4400) (B := -4889 / 2200) (C := -411 / 2200) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 139 / 1100) (B := -921 / 220) (C := -23943 / 2200) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 4) (B := -676 / 125) (C := -2829 / 250) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 2) (B := -2079 / 250) (C := -9441 / 250) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 5 / 36) (B := -3931 / 2250) (C := 2 / 3) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 18) (B := -8237 / 2250) (C := -977 / 125) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 4) (B := -7261 / 500) (C := 11) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 1 / 2) (B := -3318 / 125) (C := -17533 / 250) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 7 / 36) (B := -28181 / 2250) (C := 11) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
          (by have := quad_pos_of_corners (A := 5 / 18) (B := -53737 / 2250) (C := -22556 / 375) (q₀ := 89) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        with ⟨hm0, hm1, hm2, hm3⟩
      rcases unweighted_first_failure_forces_trap G (by omega) (by omega) hd_hi hQ hdeg o hj3
          (by omega) hja hj_fail hj_prev hord_D hm0 hm1 hm2 hm3 with
        ⟨U, hUA, hUne, hv1, _, hUout, hUdeg⟩
      have hX_ge : (j - 1) * d ≤ (puncturedOutBall G o (j - 1)).card := hj_prev (j - 1) (by omega)
      have hP_ge : (j - 2) * d ≤ (puncturedOutBall G o (j - 2)).card := hj_prev (j - 2) (by omega)
      have hHj_eq : (puncturedOutBall G o j).card =
          (puncturedOutBall G o (j - 1)).card + (outLayer G o j).card := by
        have h1 : j = (j - 1) + 1 := by omega
        conv_lhs => rw [h1]
        simpa [← h1] using card_puncturedOutBall_succ G o (j - 1)
      have hX_eq : (puncturedOutBall G o (j - 1)).card =
          (puncturedOutBall G o (j - 2)).card + (outLayer G o (j - 1)).card := by
        have h1 : j - 1 = (j - 2) + 1 := by omega
        conv_lhs => rw [h1]
        simpa [← h1] using card_puncturedOutBall_succ G o (j - 2)
      have hU_card : U.card ≤ d + (d - (outLayer G o j).card) - 1 := by
        have h1 : j * d = (j - 2) * d + 2 * d := by
          have : j = (j - 2) + 2 := by omega
          conv_lhs => rw [this, Nat.add_mul]
        have h2 := Finset.card_le_card hUA
        omega
      exact htrap_extract U hUA hUne hUout hUdeg (by omega) hU_card

end UnweightedUpperHalfPlane

/-! ## Section 5: 100%-Table-Free Continuous Real-Weighted Full Diagonal (`w v ≥ 1`, Unbounded `w_max`) -/

section RealWeightedUpperHalfPlane

/-! ### Exact Rational Taylor Certificates on `Real.exp (-x)` (Zero Floats!) -/

private lemma exp_neg_one_le : Real.exp (-1 : ℝ) ≤ 73577 / 200000 := by
  have h := exp_neg_le_inv_taylor (x := 1) (c := 200000 / 73577) (by norm_num) (by norm_num) 7 (by
    norm_num [Finset.sum_range_succ, Nat.factorial])
  norm_num at h
  exact h

private lemma rw_const_t8_E2 :
    (2 : ℝ) ≤ 4521 / 1000 ∧
    Real.exp (-(2 : ℝ) / 8) < 1 ∧
    1 / (1 - Real.exp (-(2 : ℝ) / 8)) ≤ 4521 / 1000 ∧
    (8 : ℝ) * Real.exp (-1) ≤ 368 / 125 ∧
    (4521 / 1000 : ℝ) * (151 / 2) * Real.exp (-(151 / 2) / 8) ≤ 368 / 125 := by
  have h1 : Real.exp (-(2 : ℝ) / 8) ≤ 3521 / 4521 := by
    have ht := exp_neg_le_inv_taylor (x := 1 / 4) (c := 4521 / 3521) (by norm_num) (by norm_num) 4 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  have h2 : Real.exp (-(151 / 2 : ℝ) / 8) ≤ (368 / 125) / ((4521 / 1000) * (151 / 2)) := by
    have ht := exp_neg_le_inv_taylor (x := 151 / 16) (c := ((4521 / 1000) * (151 / 2)) / (368 / 125))
      (by norm_num) (by norm_num) 3 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  refine ⟨by norm_num, by linarith, ?_, by linarith [exp_neg_one_le], ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · linarith

private lemma rw_const_t12_E10 :
    (2 : ℝ) ≤ 2 ∧
    Real.exp (-(10 : ℝ) / 12) < 1 ∧
    1 / (1 - Real.exp (-(10 : ℝ) / 12)) ≤ 2 ∧
    (12 : ℝ) * Real.exp (-1) ≤ 883 / 200 ∧
    (2 : ℝ) * (151 / 2) * Real.exp (-(151 / 2) / 12) ≤ 883 / 200 := by
  have h1 : Real.exp (-(10 : ℝ) / 12) ≤ 1 / 2 := by
    have ht := exp_neg_le_inv_taylor (x := 5 / 6) (c := 2) (by norm_num) (by norm_num) 2 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  have h2 : Real.exp (-(151 / 2 : ℝ) / 12) ≤ (883 / 200) / ((2 : ℝ) * (151 / 2)) := by
    have ht := exp_neg_le_inv_taylor (x := 151 / 24) (c := ((2 : ℝ) * (151 / 2)) / (883 / 200))
      (by norm_num) (by norm_num) 3 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  refine ⟨le_rfl, by linarith, ?_, by linarith [exp_neg_one_le], ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · linarith

private lemma rw_const_t16_E11_151 :
    (2 : ℝ) ≤ 503 / 250 ∧
    Real.exp (-(11 : ℝ) / 16) < 1 ∧
    1 / (1 - Real.exp (-(11 : ℝ) / 16)) ≤ 503 / 250 ∧
    (16 : ℝ) * Real.exp (-1) ≤ 5887 / 1000 ∧
    (503 / 250 : ℝ) * (151 / 2) * Real.exp (-(151 / 2) / 16) ≤ 5887 / 1000 := by
  have h1 : Real.exp (-(11 : ℝ) / 16) ≤ 253 / 503 := by
    have ht := exp_neg_le_inv_taylor (x := 11 / 16) (c := 503 / 253) (by norm_num) (by norm_num) 5 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  have h2 : Real.exp (-(151 / 2 : ℝ) / 16) ≤ (5887 / 1000) / ((503 / 250) * (151 / 2)) := by
    have ht := exp_neg_le_inv_taylor (x := 151 / 32) (c := ((503 / 250) * (151 / 2)) / (5887 / 1000))
      (by norm_num) (by norm_num) 3 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  refine ⟨by norm_num, by linarith, ?_, by linarith [exp_neg_one_le], ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · linarith

private lemma rw_const_t10_E3_81 :
    (2 : ℝ) ≤ 3859 / 1000 ∧
    Real.exp (-(3 : ℝ) / 10) < 1 ∧
    1 / (1 - Real.exp (-(3 : ℝ) / 10)) ≤ 3859 / 1000 ∧
    (10 : ℝ) * Real.exp (-1) ≤ 3679 / 1000 ∧
    (3859 / 1000 : ℝ) * 81 * Real.exp (-(81 : ℝ) / 10) ≤ 3679 / 1000 := by
  have h1 : Real.exp (-(3 : ℝ) / 10) ≤ 2859 / 3859 := by
    have ht := exp_neg_le_inv_taylor (x := 3 / 10) (c := 3859 / 2859) (by norm_num) (by norm_num) 4 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  have h2 : Real.exp (-(81 : ℝ) / 10) ≤ (3679 / 1000) / ((3859 / 1000) * 81) := by
    have ht := exp_neg_le_inv_taylor (x := 81 / 10) (c := ((3859 / 1000) * 81) / (3679 / 1000))
      (by norm_num) (by norm_num) 3 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  refine ⟨by norm_num, by linarith, ?_, by linarith [exp_neg_one_le], ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · linarith

private lemma rw_const_t14_E12_81 :
    (2 : ℝ) ≤ 2 ∧
    Real.exp (-(12 : ℝ) / 14) < 1 ∧
    1 / (1 - Real.exp (-(12 : ℝ) / 14)) ≤ 2 ∧
    (14 : ℝ) * Real.exp (-1) ≤ 5151 / 1000 ∧
    (2 : ℝ) * 81 * Real.exp (-(81 : ℝ) / 14) ≤ 5151 / 1000 := by
  have h1 : Real.exp (-(12 : ℝ) / 14) ≤ 1 / 2 := by
    have ht := exp_neg_le_inv_taylor (x := 6 / 7) (c := 2) (by norm_num) (by norm_num) 2 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  have h2 : Real.exp (-(81 : ℝ) / 14) ≤ (5151 / 1000) / ((2 : ℝ) * 81) := by
    have ht := exp_neg_le_inv_taylor (x := 81 / 14) (c := ((2 : ℝ) * 81) / (5151 / 1000))
      (by norm_num) (by norm_num) 3 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  refine ⟨le_rfl, by linarith, ?_, by linarith [exp_neg_one_le], ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · linarith

private lemma rw_const_t16_E11_81 :
    (2 : ℝ) ≤ 503 / 250 ∧
    Real.exp (-(11 : ℝ) / 16) < 1 ∧
    1 / (1 - Real.exp (-(11 : ℝ) / 16)) ≤ 503 / 250 ∧
    (16 : ℝ) * Real.exp (-1) ≤ 5887 / 1000 ∧
    (503 / 250 : ℝ) * 81 * Real.exp (-(81 : ℝ) / 16) ≤ 5887 / 1000 := by
  rcases rw_const_t16_E11_151 with ⟨hM2, hlt, hMrec, hK1, hK2⟩
  refine ⟨hM2, hlt, hMrec, hK1, ?_⟩
  have hant := mul_exp_neg_div_antitone (t := 16) (d₀ := 151 / 2) (δ := 81)
    (by norm_num) (by norm_num) (by norm_num)
  nlinarith

private lemma rw_const_t18_E13_185 :
    (2 : ℝ) ≤ 2 ∧
    Real.exp (-(13 : ℝ) / 18) < 1 ∧
    1 / (1 - Real.exp (-(13 : ℝ) / 18)) ≤ 2 ∧
    (18 : ℝ) * Real.exp (-1) ≤ 3311 / 500 ∧
    (2 : ℝ) * (185 / 2) * Real.exp (-(185 / 2) / 18) ≤ 3311 / 500 := by
  have h1 : Real.exp (-(13 : ℝ) / 18) ≤ 1 / 2 := by
    have ht := exp_neg_le_inv_taylor (x := 13 / 18) (c := 2) (by norm_num) (by norm_num) 3 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  have h2 : Real.exp (-(185 / 2 : ℝ) / 18) ≤ (3311 / 500) / ((2 : ℝ) * (185 / 2)) := by
    have ht := exp_neg_le_inv_taylor (x := 185 / 36) (c := ((2 : ℝ) * (185 / 2)) / (3311 / 500))
      (by norm_num) (by norm_num) 3 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at ht ⊢; exact ht
  refine ⟨le_rfl, by linarith, ?_, by linarith [exp_neg_one_le], ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · linarith

/-- Generic margin checker for the 3 continuous real-weighted regimes at slope `δ ≤ α * q`. -/
private lemma rw_margins_of_endpoints {q δ α v₁ v₂ S₁ t₁ t₂ t₃ M₁ K₁ M₂ K₂ M₃ K₃ : ℝ}
    (hd_lo : q / 2 ≤ δ) (hd_hi : δ ≤ α * q) (hgap : q / 2 < α * q)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₃ : 0 < t₃)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hpre_lo : 0 < q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + q / 2))
    (hpre_hi : 0 < q * (α * q - 1) - (((q - 1) / 2) * (α * q) + α * q))
    (hr1_0_lo : 0 < q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + v₂ + (2 * (q / 2) + v₂) * K₁))
    (hr1_0_hi : 0 < q * (α * q - 1) - (((q - 1) / 2) * (α * q) + v₂ + (2 * (α * q) + v₂) * K₁))
    (hr1_1_lo : 0 < q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + v₂ + ((q / 2 + v₂) / t₁) * M₁ * (q / 2 - 1) + (q / 2) * K₁))
    (hr1_1_hi : 0 < q * (α * q - 1) - (((q - 1) / 2) * (α * q) + v₂ + ((α * q + v₂) / t₁) * M₁ * (α * q - 1) + (α * q) * K₁))
    (hr2_0_lo : 0 < q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + q / 2 + (3 * (q / 2)) * K₂))
    (hr2_0_hi : 0 < q * (α * q - 1) - (((q - 1) / 2) * (α * q) + α * q + (3 * (α * q)) * K₂))
    (hr2_1_lo : 0 < q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + q / 2 + ((2 * (q / 2)) / t₂) * M₂ * (q / 2 - 1) + (q / 2) * K₂))
    (hr2_1_hi : 0 < q * (α * q - 1) - (((q - 1) / 2) * (α * q) + α * q + ((2 * (α * q)) / t₂) * M₂ * (α * q - 1) + (α * q) * K₂))
    (hr3_0_lo : 0 < q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + v₁ + (v₁ + S₁ + 1) * M₃ * (q / 2 - 1) + (3 * (q / 2) + v₁) * K₃))
    (hr3_0_hi : 0 < q * (α * q - 1) - (((q - 1) / 2) * (α * q) + v₁ + (v₁ + S₁ + 1) * M₃ * (α * q - 1) + (3 * (α * q) + v₁) * K₃))
    (hr3_1_lo : 0 < q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + v₁ + (v₁ + S₁ + 1) * M₃ * (q / 2 - 1) + ((2 * (q / 2) + v₁) / t₃) * M₃ * (q / 2 - 1) + (q / 2) * K₃))
    (hr3_1_hi : 0 < q * (α * q - 1) - (((q - 1) / 2) * (α * q) + v₁ + (v₁ + S₁ + 1) * M₃ * (α * q - 1) + ((2 * (α * q) + v₁) / t₃) * M₃ * (α * q - 1) + (α * q) * K₃)) :
    (((q - 1) / 2) * δ + δ < q * (δ - 1)) ∧
    (∀ c : ℝ, 0 ≤ c → c ≤ δ + v₂ →
      ((q - 1) / 2) * δ + v₂ + (c / t₁) * M₁ * (δ - 1) + (2 * δ + v₂ - c) * K₁ < q * (δ - 1)) ∧
    (∀ c : ℝ, 0 ≤ c → c ≤ 2 * δ →
      ((q - 1) / 2) * δ + δ + (c / t₂) * M₂ * (δ - 1) + (3 * δ - c) * K₂ < q * (δ - 1)) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 2 * δ + v₁ →
      ((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) + (e / t₃) * M₃ * (δ - 1) +
        (3 * δ + v₁ - e) * K₃ < q * (δ - 1)) := by
  have hconc := fun {c2 c1 c0 : ℝ} (hc2 : c2 ≤ 0)
      (hlo : 0 < c2 * (q / 2) ^ 2 + c1 * (q / 2) + c0)
      (hhi : 0 < c2 * (α * q) ^ 2 + c1 * (α * q) + c0) =>
    concave_quad_pos_of_endpoints hc2 hgap hd_lo hd_hi hlo hhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hconc (c2 := 0) (c1 := q - (q - 1) / 2 - 1) (c0 := -q) le_rfl
      (by linarith) (by linarith)
    linarith
  · intro c hc0 hc1
    have h0 : ((q - 1) / 2) * δ + v₂ + (2 * δ + v₂) * K₁ < q * (δ - 1) := by
      have h := hconc (c2 := 0) (c1 := q - (q - 1) / 2 - 2 * K₁) (c0 := -q - v₂ - v₂ * K₁) le_rfl
        (by linarith) (by linarith)
      linarith
    have h1 : ((q - 1) / 2) * δ + v₂ + ((δ + v₂) / t₁) * M₁ * (δ - 1) + δ * K₁ < q * (δ - 1) := by
      have h := hconc (c2 := -M₁ / t₁)
        (c1 := q - (q - 1) / 2 - (v₂ - 1) * M₁ / t₁ - K₁)
        (c0 := -q - v₂ + v₂ * M₁ / t₁)
        (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hM₁) (le_of_lt ht₁))
        (by
          have hid : (-M₁ / t₁) * (q / 2) ^ 2 + (q - (q - 1) / 2 - (v₂ - 1) * M₁ / t₁ - K₁) * (q / 2) +
              (-q - v₂ + v₂ * M₁ / t₁) =
              q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + v₂ + ((q / 2 + v₂) / t₁) * M₁ * (q / 2 - 1) + (q / 2) * K₁) := by
            ring
          linarith)
        (by
          have hid : (-M₁ / t₁) * (α * q) ^ 2 + (q - (q - 1) / 2 - (v₂ - 1) * M₁ / t₁ - K₁) * (α * q) +
              (-q - v₂ + v₂ * M₁ / t₁) =
              q * (α * q - 1) - (((q - 1) / 2) * (α * q) + v₂ + ((α * q + v₂) / t₁) * M₁ * (α * q - 1) + (α * q) * K₁) := by
            ring
          linarith)
      have hid : (-M₁ / t₁) * δ ^ 2 + (q - (q - 1) / 2 - (v₂ - 1) * M₁ / t₁ - K₁) * δ +
          (-q - v₂ + v₂ * M₁ / t₁) =
          q * (δ - 1) - (((q - 1) / 2) * δ + v₂ + ((δ + v₂) / t₁) * M₁ * (δ - 1) + δ * K₁) := by
        ring
      linarith
    have ha := affine_lt_of_endpoints (A := (M₁ * (δ - 1)) / t₁ - K₁)
      (B := ((q - 1) / 2) * δ + v₂ + (2 * δ + v₂) * K₁) (C := q * (δ - 1)) hc0 hc1
      (by linarith)
      (by
        have hid : ((M₁ * (δ - 1)) / t₁ - K₁) * (δ + v₂) + (((q - 1) / 2) * δ + v₂ + (2 * δ + v₂) * K₁) =
            ((q - 1) / 2) * δ + v₂ + ((δ + v₂) / t₁) * M₁ * (δ - 1) + δ * K₁ := by
          ring
        linarith)
    have hid : ((M₁ * (δ - 1)) / t₁ - K₁) * c + (((q - 1) / 2) * δ + v₂ + (2 * δ + v₂) * K₁) =
        ((q - 1) / 2) * δ + v₂ + (c / t₁) * M₁ * (δ - 1) + (2 * δ + v₂ - c) * K₁ := by
      ring
    linarith
  · intro c hc0 hc1
    have h0 : ((q - 1) / 2) * δ + δ + 3 * δ * K₂ < q * (δ - 1) := by
      have h := hconc (c2 := 0) (c1 := q - (q - 1) / 2 - 1 - 3 * K₂) (c0 := -q) le_rfl
        (by linarith) (by linarith)
      linarith
    have h1 : ((q - 1) / 2) * δ + δ + ((2 * δ) / t₂) * M₂ * (δ - 1) + δ * K₂ < q * (δ - 1) := by
      have h := hconc (c2 := -2 * M₂ / t₂)
        (c1 := q - (q - 1) / 2 - 1 + 2 * M₂ / t₂ - K₂) (c0 := -q)
        (by exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt ht₂))
        (by
          have hid : (-2 * M₂ / t₂) * (q / 2) ^ 2 + (q - (q - 1) / 2 - 1 + 2 * M₂ / t₂ - K₂) * (q / 2) + (-q) =
              q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + q / 2 + ((2 * (q / 2)) / t₂) * M₂ * (q / 2 - 1) + (q / 2) * K₂) := by
            ring
          linarith)
        (by
          have hid : (-2 * M₂ / t₂) * (α * q) ^ 2 + (q - (q - 1) / 2 - 1 + 2 * M₂ / t₂ - K₂) * (α * q) + (-q) =
              q * (α * q - 1) - (((q - 1) / 2) * (α * q) + α * q + ((2 * (α * q)) / t₂) * M₂ * (α * q - 1) + (α * q) * K₂) := by
            ring
          linarith)
      have hid : (-2 * M₂ / t₂) * δ ^ 2 + (q - (q - 1) / 2 - 1 + 2 * M₂ / t₂ - K₂) * δ + (-q) =
          q * (δ - 1) - (((q - 1) / 2) * δ + δ + ((2 * δ) / t₂) * M₂ * (δ - 1) + δ * K₂) := by
        ring
      linarith
    have ha := affine_lt_of_endpoints (A := (M₂ * (δ - 1)) / t₂ - K₂)
      (B := ((q - 1) / 2) * δ + δ + 3 * δ * K₂) (C := q * (δ - 1)) hc0 hc1
      (by linarith)
      (by
        have hid : ((M₂ * (δ - 1)) / t₂ - K₂) * (2 * δ) + (((q - 1) / 2) * δ + δ + 3 * δ * K₂) =
            ((q - 1) / 2) * δ + δ + ((2 * δ) / t₂) * M₂ * (δ - 1) + δ * K₂ := by
          ring
        linarith)
    have hid : ((M₂ * (δ - 1)) / t₂ - K₂) * c + (((q - 1) / 2) * δ + δ + 3 * δ * K₂) =
        ((q - 1) / 2) * δ + δ + (c / t₂) * M₂ * (δ - 1) + (3 * δ - c) * K₂ := by
      ring
    linarith
  · intro e he0 he1
    have h0 : ((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) + (3 * δ + v₁) * K₃ < q * (δ - 1) := by
      have h := hconc (c2 := 0)
        (c1 := q - (q - 1) / 2 - (v₁ + S₁ + 1) * M₃ - 3 * K₃)
        (c0 := -q - v₁ + (v₁ + S₁ + 1) * M₃ - v₁ * K₃) le_rfl (by linarith) (by linarith)
      linarith
    have h1 : ((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) +
        ((2 * δ + v₁) / t₃) * M₃ * (δ - 1) + δ * K₃ < q * (δ - 1) := by
      have h := hconc (c2 := -2 * M₃ / t₃)
        (c1 := q - (q - 1) / 2 - (v₁ + S₁ + 1) * M₃ - (v₁ - 2) * M₃ / t₃ - K₃)
        (c0 := -q - v₁ + (v₁ + S₁ + 1) * M₃ + v₁ * M₃ / t₃)
        (by exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt ht₃))
        (by
          have hid : (-2 * M₃ / t₃) * (q / 2) ^ 2 +
              (q - (q - 1) / 2 - (v₁ + S₁ + 1) * M₃ - (v₁ - 2) * M₃ / t₃ - K₃) * (q / 2) +
              (-q - v₁ + (v₁ + S₁ + 1) * M₃ + v₁ * M₃ / t₃) =
              q * (q / 2 - 1) - (((q - 1) / 2) * (q / 2) + v₁ + (v₁ + S₁ + 1) * M₃ * (q / 2 - 1) +
                ((2 * (q / 2) + v₁) / t₃) * M₃ * (q / 2 - 1) + (q / 2) * K₃) := by
            ring
          linarith)
        (by
          have hid : (-2 * M₃ / t₃) * (α * q) ^ 2 +
              (q - (q - 1) / 2 - (v₁ + S₁ + 1) * M₃ - (v₁ - 2) * M₃ / t₃ - K₃) * (α * q) +
              (-q - v₁ + (v₁ + S₁ + 1) * M₃ + v₁ * M₃ / t₃) =
              q * (α * q - 1) - (((q - 1) / 2) * (α * q) + v₁ + (v₁ + S₁ + 1) * M₃ * (α * q - 1) +
                ((2 * (α * q) + v₁) / t₃) * M₃ * (α * q - 1) + (α * q) * K₃) := by
            ring
          linarith)
      have hid : (-2 * M₃ / t₃) * δ ^ 2 +
          (q - (q - 1) / 2 - (v₁ + S₁ + 1) * M₃ - (v₁ - 2) * M₃ / t₃ - K₃) * δ +
          (-q - v₁ + (v₁ + S₁ + 1) * M₃ + v₁ * M₃ / t₃) =
          q * (δ - 1) - (((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) +
            ((2 * δ + v₁) / t₃) * M₃ * (δ - 1) + δ * K₃) := by
        ring
      linarith
    have ha := affine_lt_of_endpoints (A := (M₃ * (δ - 1)) / t₃ - K₃)
      (B := ((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) + (3 * δ + v₁) * K₃)
      (C := q * (δ - 1)) he0 he1 (by linarith)
      (by
        have hid : ((M₃ * (δ - 1)) / t₃ - K₃) * (2 * δ + v₁) +
            (((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) + (3 * δ + v₁) * K₃) =
            ((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) +
              ((2 * δ + v₁) / t₃) * M₃ * (δ - 1) + δ * K₃ := by
          ring
        linarith)
    have hid : ((M₃ * (δ - 1)) / t₃ - K₃) * e +
        (((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) + (3 * δ + v₁) * K₃) =
        ((q - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) +
          (e / t₃) * M₃ * (δ - 1) + (3 * δ + v₁ - e) * K₃ := by
      ring
    linarith

/-- Helper for Direct `A`-sampling (`v₁ < v`, Regimes 1 & 2) in the continuous real-weighted engine. -/
private lemma realWeighted_elim_direct {V : Type u} [Fintype V] (G : Digraph V) {q : ℕ}
    (hq : 151 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ d₀ v v₁ v₂ t₁ t₂ M₁ K₁ M₂ K₂ : ℝ}
    (hδ_gt1 : 1 < δ) (hδ_le_q : δ ≤ (q : ℝ)) (hd₀_le_δ : d₀ ≤ δ)
    (hv1_gt2 : 2 < v₁) (hv1_lt_v2 : v₁ < v₂) (hv1_lt_v : v₁ < v) (hv_le : v ≤ δ)
    (ht1_pos : 0 < t₁) (ht1_le : t₁ ≤ d₀) (hM1_2 : 2 ≤ M₁)
    (hp1_lt1 : Real.exp (-(v₁ - 2) / t₁) < 1) (hM1_rec : 1 / (1 - Real.exp (-(v₁ - 2) / t₁)) ≤ M₁)
    (hK1_1 : t₁ * Real.exp (-1) ≤ K₁) (hK1_2 : M₁ * d₀ * Real.exp (-d₀ / t₁) ≤ K₁)
    (ht2_pos : 0 < t₂) (ht2_le : t₂ ≤ d₀) (hM2_2 : 2 ≤ M₂)
    (hp2_lt1 : Real.exp (-(v₂ - 2) / t₂) < 1) (hM2_rec : 1 / (1 - Real.exp (-(v₂ - 2) / t₂)) ≤ M₂)
    (hK2_1 : t₂ * Real.exp (-1) ≤ K₂) (hK2_2 : M₂ * d₀ * Real.exp (-d₀ / t₂) ≤ K₂)
    (X P A C : Finset V) (hPA_disj : Disjoint P A) (hPA_union : P ∪ A = X)
    (hP_ne : P.Nonempty) (hCP : C ⊆ P)
    (hP_nonC : ∀ u ∈ P, u ∉ C → u ∉ (∅ : Finset V) → δ ≤ wSet w (G.outN {u} ∩ P))
    (hC_deg : ∀ u ∈ C, δ ≤ wSet w (G.outN {u} ∩ (P ∪ A)))
    (hA_deg : ∀ u ∈ A, v ≤ wSet w (G.outN {u} ∩ X))
    (hX_lt_q : wSet w X < (((q : ℝ) - 1) / 2) * δ + v)
    (hA_lt : wSet w A < δ + v) (hAC_lt : wSet w A + wSet w C < 2 * δ + v)
    (hm1 : ∀ c : ℝ, 0 ≤ c → c ≤ δ + v₂ →
      (((q : ℝ) - 1) / 2) * δ + v₂ + (c / t₁) * M₁ * (δ - 1) + (2 * δ + v₂ - c) * K₁ <
        (q : ℝ) * (δ - 1))
    (hm2 : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * δ →
      (((q : ℝ) - 1) / 2) * δ + δ + (c / t₂) * M₂ * (δ - 1) + (3 * δ - c) * K₂ <
        (q : ℝ) * (δ - 1))
    (hord_D : ∀ (X_S : Finset V), X_S.Nonempty →
      ∀ w' : {x : V // x ∈ X_S} → ℝ, (∀ x, (1 : ℝ) ≤ w' x) →
      (∀ x, δ - 1 ≤ wOutDeg (G.induce X_S) w' x) → (q : ℝ) * (δ - 1) + 1 ≤ totalWeight w') :
    False := by
  have hw_nn : ∀ x : V, 0 ≤ w x := fun x => le_trans zero_le_one (hw x)
  have hA_lt_2q : wSet w A < 2 * (q : ℝ) := by linarith
  rcases exists_degenerateOrder_weighted G w A (fun z _ => hw_nn z) 2 (fun S hSA hSne hdeg2 => by
    have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
    have h2 := realWeighted_girth_order_add_one (G.induce S) (by omega) (qFree_induce hQ S)
      (fun x => hw x.1) (by norm_num : (0 : ℝ) < 2)
      (by
        have h1 : (2 : ℕ) ≤ q / 2 + 1 := by omega
        exact_mod_cast h1)
      (fun x => by rw [wOutDeg_induce_eq]; exact hdeg2 x.1 x.2)
    rw [totalWeight_induce_eq] at h2
    linarith) with ⟨eA, heA⟩
  by_cases hv2 : v ≤ v₂
  · have hpeelA : ∀ i : Fin A.card, (G.outN {(eA i).1} ∩ P).Nonempty ∨
        (0 < v₁ - 2 ∧ v₁ - 2 ≤ wSet w (G.outN {(eA i).1} ∩ earlierSet A eA i)) := by
      intro i
      by_cases hfix : (G.outN {(eA i).1} ∩ P).Nonempty
      · exact Or.inl hfix
      · right
        refine ⟨by linarith, ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hfix
        have h1 := hA_deg (eA i).1 (eA i).2
        rw [← hPA_union, Finset.inter_union_distrib_left, hfix, Finset.empty_union,
          wSet_outN_inter_eq_earlier_add_later G w A eA i] at h1
        have hlat := heA i
        linarith
    have hbill := realWeighted_repair_sampling_bound G w hw hδ_gt1 ht1_pos ht1_le
      hd₀_le_δ (by linarith) P A C ∅ hPA_disj hCP (Finset.empty_subset P)
      hP_ne hP_nonC hC_deg (fun _ h => absurd h (Finset.notMem_empty _)) eA hpeelA
      hM1_2 hp1_lt1 hM1_rec hK1_1 hK1_2 (fun X_S _ hXSne w' hw' hdeg' => hord_D X_S hXSne w' hw' hdeg')
    rw [hPA_union, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, add_zero] at hbill
    have hA_nn : 0 ≤ wSet w A := wSet_nonneg fun z _ => hw_nn z
    have hA_le : wSet w A ≤ δ + v₂ := by linarith
    have hC_card_le : (C.card : ℝ) ≤ 2 * δ + v₂ - wSet w A := by
      have h1 := card_le_wSet_of_one_le (S := C) (fun z _ => hw z)
      linarith
    have hK1_nn : 0 ≤ K₁ := le_trans (mul_nonneg (le_of_lt ht1_pos) (le_of_lt (Real.exp_pos _))) hK1_1
    have hmul_K : (C.card : ℝ) * K₁ ≤ (2 * δ + v₂ - wSet w A) * K₁ :=
      mul_le_mul_of_nonneg_right hC_card_le hK1_nn
    have hmargin := hm1 (wSet w A) hA_nn hA_le
    linarith only [hbill, hX_lt_q, hmul_K, hmargin, hv2]
  · push Not at hv2
    have hpeelA : ∀ i : Fin A.card, (G.outN {(eA i).1} ∩ P).Nonempty ∨
        (0 < v₂ - 2 ∧ v₂ - 2 ≤ wSet w (G.outN {(eA i).1} ∩ earlierSet A eA i)) := by
      intro i
      by_cases hfix : (G.outN {(eA i).1} ∩ P).Nonempty
      · exact Or.inl hfix
      · right
        refine ⟨by linarith, ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hfix
        have h1 := hA_deg (eA i).1 (eA i).2
        rw [← hPA_union, Finset.inter_union_distrib_left, hfix, Finset.empty_union,
          wSet_outN_inter_eq_earlier_add_later G w A eA i] at h1
        have hlat := heA i
        linarith
    have hbill := realWeighted_repair_sampling_bound G w hw hδ_gt1 ht2_pos ht2_le
      hd₀_le_δ (by linarith) P A C ∅ hPA_disj hCP (Finset.empty_subset P)
      hP_ne hP_nonC hC_deg (fun _ h => absurd h (Finset.notMem_empty _)) eA hpeelA
      hM2_2 hp2_lt1 hM2_rec hK2_1 hK2_2 (fun X_S _ hXSne w' hw' hdeg' => hord_D X_S hXSne w' hw' hdeg')
    rw [hPA_union, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, add_zero] at hbill
    have hA_nn : 0 ≤ wSet w A := wSet_nonneg fun z _ => hw_nn z
    have hA_le : wSet w A ≤ 2 * δ := by linarith
    have hC_card_le : (C.card : ℝ) ≤ 3 * δ - wSet w A := by
      have h1 := card_le_wSet_of_one_le (S := C) (fun z _ => hw z)
      linarith
    have hK2_nn : 0 ≤ K₂ := le_trans (mul_nonneg (le_of_lt ht2_pos) (le_of_lt (Real.exp_pos _))) hK2_1
    have hmul_K : (C.card : ℝ) * K₂ ≤ (3 * δ - wSet w A) * K₂ :=
      mul_le_mul_of_nonneg_right hC_card_le hK2_nn
    have hmargin := hm2 (wSet w A) hA_nn hA_le
    linarith only [hbill, hX_lt_q, hmul_K, hmargin, hv_le]

/-- **Unified 3-Regime Continuous Real-Weighted Induction Driver (`w v ≥ 1`, Unbounded `w_max`):**
Inducts on `k = ⌈δ⌉` from the continuous real-weighted half-radius base `δ ≤ ⌊q/2⌋ + 1`. -/
private theorem realWeighted_girth_window_inductive (q : ℕ) (hq : 151 ≤ q)
    {δ_cap d₀ v₁ v₂ S₁ t₁ t₂ t₃ M₁ K₁ M₂ K₂ M₃ K₃ : ℝ}
    (hcap_le : δ_cap ≤ (q : ℝ)) (hd₀_le : d₀ ≤ (q : ℝ) / 2)
    (hv1_gt2 : 2 < v₁) (hv1_lt_v2 : v₁ < v₂) (hv1_le_half : v₁ ≤ ((q / 2 : ℕ) : ℝ) + 1)
    (hS1_gt3 : 3 < S₁) (hS1_le_half : S₁ ≤ ((q / 2 : ℕ) : ℝ) + 1)
    (ht1_pos : 0 < t₁) (ht1_le : t₁ ≤ d₀) (hM1_2 : 2 ≤ M₁)
    (hp1_lt1 : Real.exp (-(v₁ - 2) / t₁) < 1) (hM1_rec : 1 / (1 - Real.exp (-(v₁ - 2) / t₁)) ≤ M₁)
    (hK1_1 : t₁ * Real.exp (-1) ≤ K₁) (hK1_2 : M₁ * d₀ * Real.exp (-d₀ / t₁) ≤ K₁)
    (ht2_pos : 0 < t₂) (ht2_le : t₂ ≤ d₀) (hM2_2 : 2 ≤ M₂)
    (hp2_lt1 : Real.exp (-(v₂ - 2) / t₂) < 1) (hM2_rec : 1 / (1 - Real.exp (-(v₂ - 2) / t₂)) ≤ M₂)
    (hK2_1 : t₂ * Real.exp (-1) ≤ K₂) (hK2_2 : M₂ * d₀ * Real.exp (-d₀ / t₂) ≤ K₂)
    (ht3_pos : 0 < t₃) (ht3_le : t₃ ≤ d₀) (hM3_2 : 2 ≤ M₃)
    (hp3_lt1 : Real.exp (-(S₁ - 3) / t₃) < 1) (hM3_rec : 1 / (1 - Real.exp (-(S₁ - 3) / t₃)) ≤ M₃)
    (hK3_1 : t₃ * Real.exp (-1) ≤ K₃) (hK3_2 : M₃ * d₀ * Real.exp (-d₀ / t₃) ≤ K₃)
    (hmarg : ∀ δ : ℝ, (q : ℝ) / 2 ≤ δ → δ ≤ δ_cap →
      ((((q : ℝ) - 1) / 2) * δ + δ < (q : ℝ) * (δ - 1)) ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ δ + v₂ →
        (((q : ℝ) - 1) / 2) * δ + v₂ + (c / t₁) * M₁ * (δ - 1) + (2 * δ + v₂ - c) * K₁ <
          (q : ℝ) * (δ - 1)) ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ 2 * δ →
        (((q : ℝ) - 1) / 2) * δ + δ + (c / t₂) * M₂ * (δ - 1) + (3 * δ - c) * K₂ <
          (q : ℝ) * (δ - 1)) ∧
      (∀ e : ℝ, 0 ≤ e → e ≤ 2 * δ + v₁ →
        (((q : ℝ) - 1) / 2) * δ + v₁ + (v₁ + S₁ + 1) * M₃ * (δ - 1) + (e / t₃) * M₃ * (δ - 1) +
          (3 * δ + v₁ - e) * K₃ < (q : ℝ) * (δ - 1))) :
    ∀ (k : ℕ) {V : Type u} [Fintype V] [Nonempty V] (G : Digraph V),
      QFree G q → ∀ {w : V → ℝ}, (∀ v, (1 : ℝ) ≤ w v) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ (k : ℝ) → δ ≤ δ_cap →
      (∀ v, δ ≤ wOutDeg G w v) →
      (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
      (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G _ w _ δ hδ_pos hδ_k _ _
    simp only [Nat.cast_zero] at hδ_k
    linarith
  | succ k ih =>
    intro V _ _ G hQ w hw δ hδ_pos hδ_k hδ_cap hdeg
    by_cases hbase : δ ≤ ((q / 2 : ℕ) : ℝ) + 1
    · exact ⟨realWeighted_halfRadius_ball_growth G (by omega) hQ hw hδ_pos hbase hdeg,
        realWeighted_girth_order_secondMoment G (by omega) hQ hw hδ_pos hbase hdeg⟩
    · push Not at hbase
      have hδ_half : (q : ℝ) / 2 ≤ δ := by
        have : (q : ℝ) / 2 ≤ ((q / 2 : ℕ) : ℝ) + 1 := by
          have h1 : q ≤ 2 * (q / 2 + 1) := by omega
          have hc : (q : ℝ) ≤ 2 * (((q / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
          linarith
        linarith
      have hδ_gt1 : 1 < δ := by
        have : (151 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith
      have hδ_le_q : δ ≤ (q : ℝ) := le_trans hδ_cap hcap_le
      have hord_D : ∀ (X_S : Finset V), X_S.Nonempty →
          ∀ w' : {x : V // x ∈ X_S} → ℝ, (∀ x, (1 : ℝ) ≤ w' x) →
          (∀ x, δ - 1 ≤ wOutDeg (G.induce X_S) w' x) → (q : ℝ) * (δ - 1) + 1 ≤ totalWeight w' := by
        intro X_S hXSne w' hw' hdeg'
        have : Nonempty {x : V // x ∈ X_S} := hXSne.to_subtype
        have hD_k : δ - 1 ≤ (k : ℝ) := by push_cast at hδ_k; linarith
        exact realWeighted_order_add_one_of_secondMoment hw'
          (ih (G.induce X_S) (qFree_induce hQ X_S) hw' (by linarith) hD_k (by linarith) hdeg').2
      have hball : ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
          (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j) := by
        by_contra hfail
        push Not at hfail
        rcases hfail with ⟨o, j₀, hj₀1, hj₀l, hj₀lt⟩
        have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ (q + 1) / 2 ∧ wSet w (puncturedOutBall G o j) < (j : ℝ) * δ :=
          ⟨j₀, hj₀1, hj₀l, hj₀lt⟩
        let j := Nat.find hex
        have hj_spec := Nat.find_spec hex
        have hj1 : 1 ≤ j := hj_spec.1
        have hjl : j ≤ (q + 1) / 2 := hj_spec.2.1
        have hjlt : wSet w (puncturedOutBall G o j) < (j : ℝ) * δ := hj_spec.2.2
        have hj_prev : ∀ m : ℕ, m < j → (m : ℝ) * δ ≤ wSet w (puncturedOutBall G o m) := by
          intro m hmj
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · simp [puncturedOutBall_zero, wSet]
          · by_contra hlt
            push Not at hlt
            exact Nat.find_min hex hmj ⟨hmpos, le_trans (le_of_lt hmj) hjl, hlt⟩
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have hj_eq : j = 1 := by omega
          rw [hj_eq, puncturedOutBall_one] at hjlt
          have := hdeg o; unfold wOutDeg at this; simp at hjlt; linarith
        have hj3 : 3 ≤ j := by
          by_contra hlt
          have hj_eq : j = 2 := by omega
          rw [hj_eq] at hjlt
          have := realWeighted_radius_two_ball_growth G (by omega) hQ hw hδ_pos hδ_le_q hdeg o
          norm_num at hjlt; linarith
        let X : Finset V := puncturedOutBall G o (j - 1)
        let P : Finset V := puncturedOutBall G o (j - 2)
        let A : Finset V := outLayer G o (j - 1)
        let C : Finset V := outLayer G o (j - 2)
        let L : Finset V := outLayer G o j
        let D3 : Finset V := if j = 3 then ∅ else outLayer G o (j - 3)
        let H3 : Finset V := puncturedOutBall G o (j - 3)
        have hw_nn : ∀ x : V, 0 ≤ w x := fun x => le_trans zero_le_one (hw x)
        have hHj_w : wSet w (puncturedOutBall G o j) = wSet w X + wSet w L := by
          have h1 : j = (j - 1) + 1 := by omega
          conv_lhs => rw [h1]
          simpa [X, L, ← h1] using wSet_puncturedOutBall_succ G w o (j - 1)
        have hX_w : wSet w X = wSet w P + wSet w A := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          dsimp only [X, P, A]
          conv_lhs => rw [h1]
          simpa [← h1] using wSet_puncturedOutBall_succ G w o (j - 2)
        have hP_w : wSet w P = wSet w H3 + wSet w C := by
          have h1 : j - 2 = (j - 3) + 1 := by omega
          dsimp only [P, H3, C]
          conv_lhs => rw [h1]
          simpa [← h1] using wSet_puncturedOutBall_succ G w o (j - 3)
        have hX_ge : ((j - 1 : ℕ) : ℝ) * δ ≤ wSet w X := hj_prev (j - 1) (by omega)
        have hP_ge : ((j - 2 : ℕ) : ℝ) * δ ≤ wSet w P := hj_prev (j - 2) (by omega)
        have hH3_ge : ((j - 3 : ℕ) : ℝ) * δ ≤ wSet w H3 := hj_prev (j - 3) (by omega)
        let b : ℝ := wSet w L
        let v : ℝ := δ - b
        have hb_nn : 0 ≤ b := wSet_nonneg fun x _ => hw_nn x
        have hj_c1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
          have h1 : j = (j - 1) + 1 := by omega
          exact_mod_cast h1
        have hj_c2 : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          exact_mod_cast h1
        have hj_c3 : ((j - 2 : ℕ) : ℝ) = ((j - 3 : ℕ) : ℝ) + 1 := by
          have h1 : j - 2 = (j - 3) + 1 := by omega
          exact_mod_cast h1
        have hv_pos : 0 < v := by dsimp only [v, b]; rw [hj_c1] at hjlt; linarith
        have hv_le : v ≤ δ := by dsimp only [v]; linarith
        have hX_lt : wSet w X < ((j - 1 : ℕ) : ℝ) * δ + v := by
          dsimp only [v, b]; rw [hj_c1] at hjlt; linarith
        have hja : ((j - 1 : ℕ) : ℝ) ≤ ((q : ℝ) - 1) / 2 := by
          have h1 : 2 * (j - 1) ≤ q - 1 := by omega
          have hc : 2 * ((j - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h1
          have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        have hX_lt_q : wSet w X < (((q : ℝ) - 1) / 2) * δ + v := by
          have hmul := mul_le_mul_of_nonneg_right hja (le_of_lt hδ_pos)
          linarith [hX_lt, hmul]
        have hA_lt : wSet w A < δ + v := by rw [hj_c2] at hX_lt; linarith
        have hAC_lt : wSet w A + wSet w C < 2 * δ + v := by rw [hj_c2, hj_c3] at hX_lt; linarith
        have hACD_lt : wSet w A + wSet w C + wSet w D3 < 3 * δ + v := by
          by_cases hj3eq : j = 3
          · have hD3_0 : wSet w D3 = 0 := by simp [D3, hj3eq, wSet]
            linarith [hAC_lt, hD3_0, hδ_pos]
          · have hH4_ge : ((j - 4 : ℕ) : ℝ) * δ ≤ wSet w (puncturedOutBall G o (j - 4)) :=
              hj_prev (j - 4) (by omega)
            have hH3_w : wSet w H3 = wSet w (puncturedOutBall G o (j - 4)) + wSet w D3 := by
              have h1 : j - 3 = (j - 4) + 1 := by omega
              dsimp only [H3, D3]
              simp only [hj3eq, ↓reduceIte]
              conv_lhs => rw [h1]
              simpa [← h1] using wSet_puncturedOutBall_succ G w o (j - 4)
            have hj_c4 : ((j - 3 : ℕ) : ℝ) = ((j - 4 : ℕ) : ℝ) + 1 := by
              have h1 : j - 3 = (j - 4) + 1 := by omega
              exact_mod_cast h1
            rw [hj_c2, hj_c3, hj_c4] at hX_lt
            linarith
        have hX_out : ∀ u ∈ X, G.outN {u} ⊆ X ∪ L := by
          intro u hu
          have h1 : j = (j - 1) + 1 := by omega
          have hsub := outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu
          rw [puncturedOutBall_succ] at hsub; simpa [X, L, ← h1] using hsub
        have hP_out : ∀ u ∈ P, G.outN {u} ⊆ X := by
          intro u hu
          have h1 : j - 1 = (j - 2) + 1 := by omega
          dsimp only [X]; rw [h1]
          exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu
        have hH3_out : ∀ u ∈ H3, G.outN {u} ⊆ P := by
          intro u hu
          have h1 : j - 2 = (j - 3) + 1 := by omega
          dsimp only [P]; rw [h1]
          exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu
        have hA_deg : ∀ u ∈ A, v ≤ wSet w (G.outN {u} ∩ X) := by
          intro u huA
          have huX : u ∈ X := outLayer_subset_puncturedOutBall G o (by omega) le_rfl huA
          have hsub : G.outN {u} ⊆ (G.outN {u} ∩ X) ∪ (G.outN {u} ∩ L) := by
            intro y hy
            rcases Finset.mem_union.1 (hX_out u huX hy) with hyX | hyL
            · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hyX⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hy, hyL⟩)
          have hdisj : Disjoint (G.outN {u} ∩ X) (G.outN {u} ∩ L) :=
            (disjoint_puncturedOutBall_outLayer_succ G o (j - 1)).mono
              Finset.inter_subset_right
              (Finset.inter_subset_right.trans (by
                have h1 : j = (j - 1) + 1 := by omega
                simp [L, ← h1]))
          have hsum : wOutDeg G w u ≤ wSet w (G.outN {u} ∩ X) + wSet w (G.outN {u} ∩ L) := by
            unfold wOutDeg wSet; rw [← Finset.sum_union hdisj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hw_nn z
          have hL_le : wSet w (G.outN {u} ∩ L) ≤ b :=
            wSet_mono Finset.inter_subset_right fun z _ => hw_nn z
          dsimp only [v]; linarith [hdeg u]
        rcases hmarg δ hδ_half hδ_cap with ⟨hm0, hm1, hm2, hm3⟩
        have hPA_disj : Disjoint P A := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          simpa [P, A, ← h1] using disjoint_puncturedOutBall_outLayer_succ G o (j - 2)
        have hPA_union : P ∪ A = X := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          dsimp only [X]; rw [h1, puncturedOutBall_succ]; simp [P, A, ← h1]
        have hP_ne : P.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hP_ge; simp [wSet] at hP_ge
          have h1 : (1 : ℝ) ≤ ((j - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 2 by omega)
          have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
          linarith [hP_ge, hmul, hδ_pos]
        have hCP : C ⊆ P := outLayer_subset_puncturedOutBall G o (by omega) le_rfl
        have hP_nonC : ∀ u ∈ P, u ∉ C → u ∉ (∅ : Finset V) → δ ≤ wSet w (G.outN {u} ∩ P) := by
          intro u huP huC _
          have huH3 : u ∈ H3 := by
            have h1 : j - 2 = (j - 3) + 1 := by omega
            dsimp only [P] at huP; rw [h1, puncturedOutBall_succ] at huP
            exact (Finset.mem_union.1 huP).resolve_right (by simpa [C, ← h1] using huC)
          rw [Finset.inter_eq_left.2 (hH3_out u huH3)]
          exact hdeg u
        have hC_deg : ∀ u ∈ C, δ ≤ wSet w (G.outN {u} ∩ (P ∪ A)) := by
          intro u huC
          rw [hPA_union, Finset.inter_eq_left.2 (hP_out u (hCP huC))]
          exact hdeg u
        -- Split on `v`: `v ≤ v₁` (Reg 3 step-back), `v₁ < v ≤ v₂` (Reg 1 direct), `v₂ < v` (Reg 2 direct)
        by_cases hv1 : v ≤ v₁
        · -- Regime 3: `0 < v ≤ v₁`, Step-back to C with `r_p = 3`, `E = S₁ - 3`
          -- First prove `NoTrapped G P A` via `realWeighted_trap_free_diagonal`!
          have hnotrap : ∀ U : Finset V, U ⊆ A → U.Nonempty →
              ∃ u ∈ U, ∃ y ∈ (P ∪ A) \ U, G.adj u y := by
            intro U hUA hUne
            by_contra hno
            push Not at hno
            have hUdeg : ∀ u ∈ U, v ≤ wSet w (G.outN {u} ∩ U) := by
              intro u huU
              have hsub : G.outN {u} ∩ X ⊆ G.outN {u} ∩ U := by
                intro y hy
                rcases Finset.mem_inter.1 hy with ⟨hyO, hyX⟩
                refine Finset.mem_inter.2 ⟨hyO, ?_⟩
                by_contra hyU
                rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
                rw [Finset.mem_singleton] at hz
                exact hno u huU y (Finset.mem_sdiff.2 ⟨hPA_union.symm ▸ hyX, hyU⟩) (hz ▸ hzy)
              exact le_trans (hA_deg u (hUA huU)) (wSet_mono hsub fun z _ => hw_nn z)
            exact realWeighted_trap_free_diagonal G (by omega) hQ hw hδ_le_q hv_pos hA_lt
              (fun _ U' _ hU'ne hU'deg => by
                have : Nonempty {x : V // x ∈ U'} := hU'ne.to_subtype
                have hv_half : v ≤ ((q / 2 : ℕ) : ℝ) + 1 := le_trans hv1 hv1_le_half
                have hsm := realWeighted_girth_order_add_one (G.induce U') (by omega)
                  (qFree_induce hQ U') (fun x => hw x.1) hv_pos hv_half
                  (fun x => by rw [wOutDeg_induce_eq]; exact hU'deg x.1 x.2)
                rwa [totalWeight_induce_eq] at hsm) U hUA hUne hUdeg
          have hB_nn : 0 ≤ δ - S₁ := by linarith
          rcases exists_reach_prefix_weight_bound G w P A hnotrap (fun x _ => hw x) hB_nn with
            ⟨A', hA'sub, hA'nb, hAdel_w, hA'card⟩
          let P_fix : Finset V := H3 ∪ A'
          have hH3C_disj : Disjoint H3 C := by
            have h1 : j - 2 = (j - 3) + 1 := by omega
            simpa [H3, C, ← h1] using disjoint_puncturedOutBall_outLayer_succ G o (j - 3)
          have hH3C_union : H3 ∪ C = P := by
            have h1 : j - 2 = (j - 3) + 1 := by omega
            dsimp only [P]; rw [h1, puncturedOutBall_succ]; simp [H3, C, ← h1]
          have hPfix_C_disj : Disjoint P_fix C :=
            Finset.disjoint_union_left.2 ⟨hH3C_disj, (hPA_disj.symm.mono_left hA'sub).mono_right hCP⟩
          have hPfix_C_union : P_fix ∪ C = P ∪ A' := by
            dsimp only [P_fix]; rw [Finset.union_right_comm, hH3C_union]
          have hD3_sub : D3 ⊆ P_fix := by
            by_cases hj3eq : j = 3
            · simp [D3, hj3eq]
            · dsimp only [D3]; simp only [hj3eq, ↓reduceIte]
              exact (outLayer_subset_puncturedOutBall G o (by omega) le_rfl).trans
                Finset.subset_union_left
          have hPfix_ne : P_fix.Nonempty := by
            by_cases hj3eq : j = 3
            · by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              change H3 ∪ A' = ∅ at hemp
              have hA'0 : A' = ∅ := Finset.subset_empty.1 (Finset.subset_union_right.trans hemp.subset)
              rw [hA'0, Finset.sdiff_empty] at hAdel_w
              have hC_degS : ∀ u : {x : V // x ∈ C}, S₁ ≤ wOutDeg (G.induce C) (fun x => w x.1) u := by
                intro u
                rw [wOutDeg_induce_eq]
                have hsubC : G.outN {u.1} ⊆ (G.outN {u.1} ∩ C) ∪ A := by
                  intro y hy
                  have hyX : y ∈ X := hP_out u.1 (hCP u.2) hy
                  rw [← hPA_union, ← hH3C_union] at hyX
                  have hH30 : H3 = ∅ := by simp [H3, hj3eq, puncturedOutBall_zero]
                  rw [hH30, Finset.empty_union] at hyX
                  rcases Finset.mem_union.1 hyX with hyC | hyA
                  · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hyC⟩)
                  · exact Finset.mem_union_right _ hyA
                have h1 : wOutDeg G w u.1 ≤ wSet w ((G.outN {u.1} ∩ C) ∪ A) :=
                  wSet_mono hsubC fun z _ => hw_nn z
                have h2 : wSet w ((G.outN {u.1} ∩ C) ∪ A) ≤ wSet w (G.outN {u.1} ∩ C) + wSet w A := by
                  unfold wSet
                  have hiu := Finset.sum_union_inter (s₁ := G.outN {u.1} ∩ C) (s₂ := A) (f := w)
                  have hi_nn : 0 ≤ ∑ z ∈ (G.outN {u.1} ∩ C) ∩ A, w z := Finset.sum_nonneg fun z _ => hw_nn z
                  linarith
                linarith [hdeg u.1]
              have hCne : C.Nonempty := by
                have h1 : C = G.outN {o} := by simp [C, hj3eq, outLayer_one]
                by_contra hempC; rw [Finset.not_nonempty_iff_eq_empty] at hempC
                rw [h1] at hempC; have hd := hdeg o; unfold wOutDeg wSet at hd
                rw [hempC, Finset.sum_empty] at hd; linarith
              have : Nonempty {x : V // x ∈ C} := hCne.to_subtype
              have hordC := realWeighted_girth_order_add_one (G.induce C) (by omega)
                (qFree_induce hQ C) (fun x => hw x.1) (by linarith) hS1_le_half hC_degS
              rw [totalWeight_induce_eq] at hordC
              have hA_nn : 0 ≤ wSet w A := wSet_nonneg fun z _ => hw_nn z
              have hmul1 : (q : ℝ) * 3 ≤ (q : ℝ) * S₁ :=
                mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q)
              have hq_half : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
                have h1 : 2 * (q / 2) ≤ q := by omega
                have hc : 2 * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
                linarith
              have hq_r : (151 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
              linarith [hordC, hAC_lt, hA_nn, hmul1, hδ_le_q, hv1, hv1_le_half, hq_half, hq_r]
            · have hH3ne : H3.Nonempty := by
                by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
                rw [hemp] at hH3_ge; simp [wSet] at hH3_ge
                have h1 : (1 : ℝ) ≤ ((j - 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 3 by omega)
                have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
                linarith [hH3_ge, hmul, hδ_pos]
              exact hH3ne.mono Finset.subset_union_left
          have hPfix_non : ∀ u ∈ P_fix, u ∉ D3 → u ∉ A' → δ ≤ wSet w (G.outN {u} ∩ P_fix) := by
            intro u huP huD3 huA'
            have huH3 : u ∈ H3 := (Finset.mem_union.1 huP).resolve_right huA'
            have hj4 : 4 ≤ j := by
              by_contra hlt; have hj3eq : j = 3 := by omega
              dsimp only [H3] at huH3; rw [hj3eq] at huH3; simp [puncturedOutBall_zero] at huH3
            have huH4 : u ∈ puncturedOutBall G o (j - 4) := by
              have h1 : j - 3 = (j - 4) + 1 := by omega
              dsimp only [H3] at huH3; rw [h1, puncturedOutBall_succ] at huH3
              exact (Finset.mem_union.1 huH3).resolve_right (by simpa [D3, show j ≠ 3 by omega, ← h1] using huD3)
            have hsub : G.outN {u} ⊆ H3 := by
              have h1 : j - 3 = (j - 4) + 1 := by omega
              dsimp only [H3]; rw [h1]
              exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) huH4
            rw [Finset.inter_eq_left.2 (hsub.trans Finset.subset_union_left)]
            exact hdeg u
          have hD3_deg : ∀ u ∈ D3, δ ≤ wSet w (G.outN {u} ∩ (P_fix ∪ C)) := by
            intro u huD3
            have huH3 : u ∈ H3 := by
              by_cases hj3eq : j = 3
              · simp [D3, hj3eq] at huD3
              · exact outLayer_subset_puncturedOutBall G o (by omega) le_rfl (by simpa [D3, hj3eq] using huD3)
            rw [hPfix_C_union, Finset.inter_eq_left.2 ((hH3_out u huH3).trans Finset.subset_union_left)]
            exact hdeg u
          have hA'_nb' : ∀ a ∈ A', ∃ y ∈ P_fix ∪ C, G.adj a y := by
            intro a ha; rw [hPfix_C_union]; exact hA'nb a ha
          have hC_lt_3q : wSet w C < 3 * (q : ℝ) := by
            have hA_nn : 0 ≤ wSet w A := wSet_nonneg fun z _ => hw_nn z
            linarith
          rcases exists_degenerateOrder_weighted G w C (fun z _ => hw_nn z) 3 (fun S hSC hSne hdeg3 => by
            have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
            have h3 := realWeighted_girth_order_add_one (G.induce S) (by omega) (qFree_induce hQ S)
              (fun x => hw x.1) (by norm_num : (0 : ℝ) < 3)
              (by
                have : (3 : ℕ) ≤ q / 2 + 1 := by omega
                exact_mod_cast this)
              (fun x => by rw [wOutDeg_induce_eq]; exact hdeg3 x.1 x.2)
            rw [totalWeight_induce_eq] at h3
            linarith) with ⟨eC, heC⟩
          have hpeelC : ∀ i : Fin C.card, (G.outN {(eC i).1} ∩ P_fix).Nonempty ∨
              (0 < S₁ - 3 ∧ S₁ - 3 ≤ wSet w (G.outN {(eC i).1} ∩ earlierSet C eC i)) := by
            intro i
            by_cases hfix : (G.outN {(eC i).1} ∩ P_fix).Nonempty
            · exact Or.inl hfix
            · right
              refine ⟨by linarith, ?_⟩
              rw [Finset.not_nonempty_iff_eq_empty] at hfix
              have hsub : G.outN {(eC i).1} ⊆ (G.outN {(eC i).1} ∩ (P_fix ∪ C)) ∪ (A \ A') := by
                intro y hy
                have hyX : y ∈ X := hP_out (eC i).1 (hCP (eC i).2) hy
                rw [← hPA_union] at hyX
                rcases Finset.mem_union.1 hyX with hyP | hyA
                · exact Finset.mem_union_left _ (Finset.mem_inter.2
                    ⟨hy, hPfix_C_union.symm ▸ Finset.mem_union_left _ hyP⟩)
                · by_cases hyA' : y ∈ A'
                  · exact Finset.mem_union_left _ (Finset.mem_inter.2
                      ⟨hy, hPfix_C_union.symm ▸ Finset.mem_union_right _ hyA'⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hyA, hyA'⟩)
              have h1 : wOutDeg G w (eC i).1 ≤ wSet w ((G.outN {(eC i).1} ∩ (P_fix ∪ C)) ∪ (A \ A')) :=
                wSet_mono hsub fun z _ => hw_nn z
              have h2 : wSet w ((G.outN {(eC i).1} ∩ (P_fix ∪ C)) ∪ (A \ A')) ≤
                  wSet w (G.outN {(eC i).1} ∩ (P_fix ∪ C)) + wSet w (A \ A') := by
                unfold wSet
                have hiu := Finset.sum_union_inter (s₁ := G.outN {(eC i).1} ∩ (P_fix ∪ C)) (s₂ := A \ A') (f := w)
                have hi_nn : 0 ≤ ∑ z ∈ (G.outN {(eC i).1} ∩ (P_fix ∪ C)) ∩ (A \ A'), w z :=
                  Finset.sum_nonneg fun z _ => hw_nn z
                linarith
              have hS1_ge : S₁ ≤ wSet w (G.outN {(eC i).1} ∩ (P_fix ∪ C)) := by linarith [hdeg (eC i).1]
              rw [Finset.inter_union_distrib_left, hfix, Finset.empty_union,
                wSet_outN_inter_eq_earlier_add_later G w C eC i] at hS1_ge
              have hlat := heC i
              linarith
          have hbill := realWeighted_repair_sampling_bound G w hw hδ_gt1 ht3_pos ht3_le
            (le_trans hd₀_le hδ_half) (by linarith) P_fix C D3 A' hPfix_C_disj hD3_sub
            Finset.subset_union_right hPfix_ne hPfix_non hD3_deg hA'_nb' eC hpeelC
            hM3_2 hp3_lt1 hM3_rec hK3_1 hK3_2 (fun X_S _ hXSne w' hw' hdeg' => hord_D X_S hXSne w' hw' hdeg')
          have hPX_le : wSet w (P_fix ∪ C) ≤ wSet w X := by
            rw [hPfix_C_union, ← hPA_union]
            exact wSet_mono (Finset.union_subset_union_right hA'sub) fun z _ => hw_nn z
          have hm_le : (A'.card : ℝ) ≤ v₁ + S₁ + 1 := by
            have h1 : wSet w A - (δ - S₁) ≤ v₁ + S₁ := by linarith
            have h2 : max 0 (wSet w A - (δ - S₁)) ≤ v₁ + S₁ := max_le (by linarith) h1
            linarith
          have hD3_card_le : (D3.card : ℝ) ≤ 3 * δ + v₁ - wSet w C := by
            have h1 := card_le_wSet_of_one_le (S := D3) (fun z _ => hw z)
            have hA_nn : 0 ≤ wSet w A := wSet_nonneg fun z _ => hw_nn z
            linarith
          have hC_nn : 0 ≤ wSet w C := wSet_nonneg fun z _ => hw_nn z
          have hC_le : wSet w C ≤ 2 * δ + v₁ := by
            have hA_nn : 0 ≤ wSet w A := wSet_nonneg fun z _ => hw_nn z
            linarith
          have hK3_nn : 0 ≤ K₃ := le_trans (mul_nonneg (le_of_lt ht3_pos) (le_of_lt (Real.exp_pos _))) hK3_1
          have hmargin := hm3 (wSet w C) hC_nn hC_le
          have hM3_nn : 0 ≤ M₃ := by linarith
          have hmul_m : (A'.card : ℝ) * M₃ * (δ - 1) ≤ (v₁ + S₁ + 1) * M₃ * (δ - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le hM3_nn) (by linarith)
          have hmul_K : (D3.card : ℝ) * K₃ ≤ (3 * δ + v₁ - wSet w C) * K₃ :=
            mul_le_mul_of_nonneg_right hD3_card_le hK3_nn
          linarith only [hbill, hPX_le, hX_lt_q, hmul_m, hmul_K, hmargin, hv1]
        · push Not at hv1
          exact realWeighted_elim_direct G hq hQ hw hδ_gt1 hδ_le_q (le_trans hd₀_le hδ_half)
            hv1_gt2 hv1_lt_v2 hv1 hv_le ht1_pos ht1_le hM1_2 hp1_lt1 hM1_rec hK1_1 hK1_2
            ht2_pos ht2_le hM2_2 hp2_lt1 hM2_rec hK2_1 hK2_2 X P A C hPA_disj hPA_union
            hP_ne hCP hP_nonC hC_deg hA_deg hX_lt_q hA_lt hAC_lt hm1 hm2 hord_D
      have hW_pos : 0 < totalWeight w := by
        have hcard_le : (Fintype.card V : ℝ) ≤ totalWeight w := by
          simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
        have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
        linarith
      exact ⟨hball, realWeighted_order_secondMoment_of_halfRadius G (by omega) hQ
        (fun v => le_trans zero_le_one (hw v)) hW_pos hball⟩

/-- **100%-Table-Free Continuous Real-Weighted `3/4`-Window (`q ≥ 151`, `4 * δ ≤ 3 * q`, Unbounded `w_max`):**
For any nonempty finite `QFree G q` digraph with `w v ≥ 1` and `wOutDeg G w v ≥ δ` (`0 < δ`,
`4 * δ ≤ 3 * q`), every vertex satisfies `j * δ ≤ w(H_j(o))` (`1 ≤ j ≤ ⌈q/2⌉`) and
`q * δ + (∑ v, (w v)^2) / W ≤ W` (hence `q * δ + 1 ≤ W`). -/
theorem realWeighted_threeFourths_girth_bound {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 151 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (h34 : 4 * δ ≤ 3 * (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  rcases rw_const_t8_E2 with ⟨hM1_2, hp1, hM1_r, hK1_1, hK1_2⟩
  rcases rw_const_t12_E10 with ⟨hM2_2, hp2, hM2_r, hK2_1, hK2_2⟩
  rcases rw_const_t16_E11_151 with ⟨hM3_2, hp3, hM3_r, hK3_1, hK3_2⟩
  have hq_r : (151 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hS1_half : (14 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) + 1 := by
    have h1 : 14 ≤ q / 2 + 1 := by omega
    exact_mod_cast h1
  have h := realWeighted_girth_window_inductive q hq (δ_cap := (3 / 4 : ℝ) * (q : ℝ)) (d₀ := 151 / 2)
    (v₁ := 4) (v₂ := 12) (S₁ := 14) (t₁ := 8) (t₂ := 12) (t₃ := 16)
    (M₁ := 4521 / 1000) (K₁ := 368 / 125) (M₂ := 2) (K₂ := 883 / 200)
    (M₃ := 503 / 250) (K₃ := 5887 / 1000)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith [hS1_half]) (by norm_num) hS1_half
    (by norm_num) (by norm_num) hM1_2
    (by simpa only [show -((4 : ℝ) - 2) / 8 = -(2 : ℝ) / 8 by norm_num] using hp1)
    (by simpa only [show -((4 : ℝ) - 2) / 8 = -(2 : ℝ) / 8 by norm_num] using hM1_r) hK1_1 hK1_2
    (by norm_num) (by norm_num) hM2_2
    (by simpa only [show -((12 : ℝ) - 2) / 12 = -(10 : ℝ) / 12 by norm_num] using hp2)
    (by simpa only [show -((12 : ℝ) - 2) / 12 = -(10 : ℝ) / 12 by norm_num] using hM2_r) hK2_1 hK2_2
    (by norm_num) (by norm_num) hM3_2
    (by simpa only [show -((14 : ℝ) - 3) / 16 = -(11 : ℝ) / 16 by norm_num] using hp3)
    (by simpa only [show -((14 : ℝ) - 3) / 16 = -(11 : ℝ) / 16 by norm_num] using hM3_r) hK3_1 hK3_2
    (fun δ' hd_lo hd_hi =>
      rw_margins_of_endpoints (α := 3 / 4) (v₁ := 4) (v₂ := 12) (S₁ := 14)
        (t₁ := 8) (t₂ := 12) (t₃ := 16)
        (M₁ := 4521 / 1000) (K₁ := 368 / 125) (M₂ := 2) (K₂ := 883 / 200)
        (M₃ := 503 / 250) (K₃ := 5887 / 1000)
        hd_lo hd_hi (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -5 / 4) (C := 0) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 3 / 8) (B := -11 / 8) (C := 0) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -1847 / 500) (C := -5916 / 125) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 3 / 8) (B := -5041 / 1000) (C := -5916 / 125) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 3479 / 32000) (B := -85283 / 16000) (C := -10437 / 2000) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 7311 / 128000) (B := -239849 / 32000) (C := -10437 / 2000) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -3149 / 400) (C := 0) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 3 / 8) (B := -9047 / 800) (C := 0) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 6) (B := -3949 / 1200) (C := 0) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 3 / 16) (B := -3549 / 800) (C := 0) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -57389 / 2000) (C := 267 / 25) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 3 / 8) (B := -170167 / 4000) (C := 267 / 25) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1497 / 8000) (B := -91733 / 4000) (C := 34731 / 1000) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 7473 / 32000) (B := -271199 / 8000) (C := 34731 / 1000) (q₀ := 151) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith))
  exact h (Nat.ceil δ) G hQ hw hδ_pos (Nat.le_ceil δ) (by linarith) hdeg

/-- **100%-Table-Free Continuous Real-Weighted `5/6`-Window (`q ≥ 162`, `6 * δ ≤ 5 * q`, Unbounded `w_max`):** -/
theorem realWeighted_fiveSixths_girth_bound {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 162 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (h56 : 6 * δ ≤ 5 * (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  rcases rw_const_t10_E3_81 with ⟨hM1_2, hp1, hM1_r, hK1_1, hK1_2⟩
  rcases rw_const_t14_E12_81 with ⟨hM2_2, hp2, hM2_r, hK2_1, hK2_2⟩
  rcases rw_const_t16_E11_81 with ⟨hM3_2, hp3, hM3_r, hK3_1, hK3_2⟩
  have hq_r : (162 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hS1_half : (14 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) + 1 := by
    have h1 : 14 ≤ q / 2 + 1 := by omega
    exact_mod_cast h1
  have h := realWeighted_girth_window_inductive q (by omega) (δ_cap := (5 / 6 : ℝ) * (q : ℝ)) (d₀ := 81)
    (v₁ := 5) (v₂ := 14) (S₁ := 14) (t₁ := 10) (t₂ := 14) (t₃ := 16)
    (M₁ := 3859 / 1000) (K₁ := 3679 / 1000) (M₂ := 2) (K₂ := 5151 / 1000)
    (M₃ := 503 / 250) (K₃ := 5887 / 1000)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith [hS1_half]) (by norm_num) hS1_half
    (by norm_num) (by norm_num) hM1_2
    (by simpa only [show -((5 : ℝ) - 2) / 10 = -(3 : ℝ) / 10 by norm_num] using hp1)
    (by simpa only [show -((5 : ℝ) - 2) / 10 = -(3 : ℝ) / 10 by norm_num] using hM1_r) hK1_1 hK1_2
    (by norm_num) (by norm_num) hM2_2
    (by simpa only [show -((14 : ℝ) - 2) / 14 = -(12 : ℝ) / 14 by norm_num] using hp2)
    (by simpa only [show -((14 : ℝ) - 2) / 14 = -(12 : ℝ) / 14 by norm_num] using hM2_r) hK2_1 hK2_2
    (by norm_num) (by norm_num) hM3_2
    (by simpa only [show -((14 : ℝ) - 3) / 16 = -(11 : ℝ) / 16 by norm_num] using hp3)
    (by simpa only [show -((14 : ℝ) - 3) / 16 = -(11 : ℝ) / 16 by norm_num] using hM3_r) hK3_1 hK3_2
    (fun δ' hd_lo hd_hi =>
      rw_margins_of_endpoints (α := 5 / 6) (v₁ := 5) (v₂ := 14) (S₁ := 14)
        (t₁ := 10) (t₂ := 14) (t₃ := 16)
        (M₁ := 3859 / 1000) (K₁ := 3679 / 1000) (M₂ := 2) (K₂ := 5151 / 1000)
        (M₃ := 503 / 250) (K₃ := 5887 / 1000)
        hd_lo hd_hi (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -5 / 4) (C := 0) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 5 / 12) (B := -17 / 12) (C := 0) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -4429 / 1000) (C := -32753 / 500) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 5 / 12) (B := -1343 / 200) (C := -32753 / 500) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 6141 / 40000) (B := -101957 / 20000) (C := -42987 / 5000) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 2141 / 14400) (B := -31319 / 4000) (C := -42987 / 5000) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -17953 / 2000) (C := 0) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 5 / 12) (B := -17153 / 1200) (C := 0) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 5 / 28) (B := -51557 / 14000) (C := 0) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 55 / 252) (B := -15319 / 2800) (C := 0) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -59401 / 2000) (C := 1161 / 200) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 5 / 12) (B := -58601 / 1200) (C := 1161 / 200) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1497 / 8000) (B := -192017 / 8000) (C := 5739 / 160) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 697 / 2880) (B := -62939 / 1600) (C := 5739 / 160) (q₀ := 162) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith))
  exact h (Nat.ceil δ) G hQ hw hδ_pos (Nat.le_ceil δ) (by linarith) hdeg

/-- **100%-Table-Free Continuous Real-Weighted Full Diagonal Theorem (`q ≥ 185`, `0 < δ ≤ q`, Unbounded `w_max`):**
For any nonempty finite `QFree G q` digraph (`q ≥ 185`), arbitrary real vertex weights `w v ≥ 1`
(with NO upper bound on `w_max`!), and arbitrary real `0 < δ ≤ q` with `∀ v, δ ≤ wOutDeg G w v`:
1. `∀ o, ∀ j, 1 ≤ j → j ≤ ⌈q/2⌉ → j * δ ≤ w(H_j(o))`, and
2. `q * δ + (∑ v, (w v)^2) / W ≤ W` (in particular `q * δ + 1 ≤ W`). -/
theorem realWeighted_diagonal_girth_bound {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 185 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδq : δ ≤ (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  rcases rw_const_t10_E3_81 with ⟨hM1_2, hp1, hM1_r, hK1_1, hK1_2_81⟩
  rcases rw_const_t14_E12_81 with ⟨hM2_2, hp2, hM2_r, hK2_1, hK2_2_81⟩
  rcases rw_const_t18_E13_185 with ⟨hM3_2, hp3, hM3_r, hK3_1, hK3_2⟩
  have hK1_2 : (3859 / 1000 : ℝ) * (185 / 2) * Real.exp (-(185 / 2) / 10) ≤ 3679 / 1000 := by
    have ha := mul_exp_neg_div_antitone (t := 10) (d₀ := 81) (δ := 185 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    nlinarith
  have hK2_2 : (2 : ℝ) * (185 / 2) * Real.exp (-(185 / 2) / 14) ≤ 5151 / 1000 := by
    have ha := mul_exp_neg_div_antitone (t := 14) (d₀ := 81) (δ := 185 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    nlinarith
  have hq_r : (185 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hS1_half : (16 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) + 1 := by
    have h1 : 16 ≤ q / 2 + 1 := by omega
    exact_mod_cast h1
  have h := realWeighted_girth_window_inductive q (by omega) (δ_cap := (q : ℝ)) (d₀ := 185 / 2)
    (v₁ := 5) (v₂ := 14) (S₁ := 16) (t₁ := 10) (t₂ := 14) (t₃ := 18)
    (M₁ := 3859 / 1000) (K₁ := 3679 / 1000) (M₂ := 2) (K₂ := 5151 / 1000)
    (M₃ := 2) (K₃ := 3311 / 500)
    le_rfl (by linarith) (by norm_num) (by norm_num) (by linarith [hS1_half]) (by norm_num) hS1_half
    (by norm_num) (by norm_num) hM1_2
    (by simpa only [show -((5 : ℝ) - 2) / 10 = -(3 : ℝ) / 10 by norm_num] using hp1)
    (by simpa only [show -((5 : ℝ) - 2) / 10 = -(3 : ℝ) / 10 by norm_num] using hM1_r) hK1_1 hK1_2
    (by norm_num) (by norm_num) hM2_2
    (by simpa only [show -((14 : ℝ) - 2) / 14 = -(12 : ℝ) / 14 by norm_num] using hp2)
    (by simpa only [show -((14 : ℝ) - 2) / 14 = -(12 : ℝ) / 14 by norm_num] using hM2_r) hK2_1 hK2_2
    (by norm_num) (by norm_num) hM3_2
    (by simpa only [show -((16 : ℝ) - 3) / 18 = -(13 : ℝ) / 18 by norm_num] using hp3)
    (by simpa only [show -((16 : ℝ) - 3) / 18 = -(13 : ℝ) / 18 by norm_num] using hM3_r) hK3_1 hK3_2
    (fun δ' hd_lo hd_hi =>
      rw_margins_of_endpoints (α := 1) (v₁ := 5) (v₂ := 14) (S₁ := 16)
        (t₁ := 10) (t₂ := 14) (t₃ := 18)
        (M₁ := 3859 / 1000) (K₁ := 3679 / 1000) (M₂ := 2) (K₂ := 5151 / 1000)
        (M₃ := 2) (K₃ := 3311 / 500)
        hd_lo (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -5 / 4) (C := 0) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 2) (B := -3 / 2) (C := 0) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -4429 / 1000) (C := -32753 / 500) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 2) (B := -3929 / 500) (C := -32753 / 500) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 6141 / 40000) (B := -101957 / 20000) (C := -42987 / 5000) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1141 / 10000) (B := -91957 / 10000) (C := -42987 / 5000) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -17953 / 2000) (C := 0) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 2) (B := -16953 / 1000) (C := 0) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 5 / 28) (B := -51557 / 14000) (C := 0) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 3 / 14) (B := -44557 / 7000) (C := 0) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 4) (B := -32683 / 1000) (C := 589 / 100) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 1 / 2) (B := -32183 / 500) (C := 589 / 100) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 7 / 36) (B := -78683 / 3000) (C := 356 / 9) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith)
        (by have := quad_pos_of_corners (A := 5 / 18) (B := -77183 / 1500) (C := 356 / 9) (q₀ := 185) (q := q) hq_r (by norm_num) (by norm_num) (by norm_num); linarith))
  exact h (Nat.ceil δ) G hQ hw hδ_pos (Nat.le_ceil δ) hδq hdeg

end RealWeightedUpperHalfPlane

/-! ## Section 6: Sharp Layered-Power Ball Pullback -/

section LayeredPowerPullback

variable {V : Type*} [Fintype V]

/-- **Sharp Layered-Power Diagonal Ball Pullback:**
For any nonempty finite `QFree G q` digraph, step radius `t ≥ 1`, and `s = q / t ≥ 83`,
whenever `|V| ≤ s * s`, there exists a vertex `v` whose punctured `t`-step out-ball satisfies
`|H_t(v)| ≤ (|V| - 1) / s` (sharp constant `1`, removing any constant-factor slack). -/
theorem layered_power_sharp_ball_bound_diagonal [Nonempty V] (G : Digraph V) {q t : ℕ}
    (hQ : QFree G q) (hs : 83 ≤ q / t) (hn : Fintype.card V ≤ (q / t) * (q / t)) :
    ∃ v : V, (puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t) := by
  let s : ℕ := q / t
  have hs_pos : 0 < s := by omega
  rcases exists_eq_minPuncturedOutBallCard G t with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  change (outBall G v t \ {v}).card ≤ (Fintype.card V - 1) / s
  rw [hv]
  let r := minPuncturedOutBallCard G t
  change r ≤ (Fintype.card V - 1) / s
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · simp [hr0]
  · have hQpow : QFree (digraphPower G t) s := digraphPower_qFree_div G hQ
    have hdeg_r : ∀ u : V, r ≤ outDeg (digraphPower G t) u := minPuncturedOutBallCard_le_outDeg G t
    have hr_le_s : r ≤ s := by
      by_contra hgt
      have hdeg_s : ∀ u : V, s ≤ outDeg (digraphPower G t) u := fun u => le_trans (by omega) (hdeg_r u)
      have hord := (girth_diagonal_window (digraphPower G t) hs (by omega) le_rfl hQpow hdeg_s).2
      change s * s + 1 ≤ Fintype.card V at hord
      change Fintype.card V ≤ s * s at hn
      omega
    have hord := (girth_diagonal_window (digraphPower G t) hs hrpos hr_le_s hQpow hdeg_r).2
    change s * r + 1 ≤ Fintype.card V at hord
    have hmul : r * s ≤ Fintype.card V - 1 := by
      rw [Nat.mul_comm]; omega
    exact (Nat.le_div_iff_mul_le hs_pos).2 hmul

/-- **Sharp Layered-Power `5/6`-Window Ball Pullback:**
For any nonempty finite `QFree G q` digraph, step radius `t ≥ 1`, and `s = q / t ≥ 74`,
whenever `6 * (|V| - 1) ≤ 5 * s * s`, there exists a vertex `v` whose punctured `t`-step out-ball
satisfies `|H_t(v)| ≤ (|V| - 1) / s`. -/
theorem layered_power_sharp_ball_bound_fiveSixths [Nonempty V] (G : Digraph V) {q t : ℕ}
    (hQ : QFree G q) (hs : 74 ≤ q / t) (hn : 6 * (Fintype.card V - 1) ≤ 5 * (q / t) * (q / t)) :
    ∃ v : V, (puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t) := by
  let s : ℕ := q / t
  have hs_pos : 0 < s := by omega
  rcases exists_eq_minPuncturedOutBallCard G t with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  change (outBall G v t \ {v}).card ≤ (Fintype.card V - 1) / s
  rw [hv]
  let r := minPuncturedOutBallCard G t
  change r ≤ (Fintype.card V - 1) / s
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · simp [hr0]
  · have hQpow : QFree (digraphPower G t) s := digraphPower_qFree_div G hQ
    have hdeg_r : ∀ u : V, r ≤ outDeg (digraphPower G t) u := minPuncturedOutBallCard_le_outDeg G t
    let d' : ℕ := (5 * s) / 6 + 1
    have hd'56 : 6 * d' ≤ 5 * s + 6 := by omega
    have hr_lt_d' : r < d' := by
      by_contra hge
      have hdeg_d' : ∀ u : V, d' ≤ outDeg (digraphPower G t) u := fun u => le_trans (by omega) (hdeg_r u)
      have hord := (girth_fiveSixths_plus_one_window (digraphPower G t) hs (by omega) hd'56 hQpow hdeg_d').2
      change s * d' + 1 ≤ Fintype.card V at hord
      change 6 * (Fintype.card V - 1) ≤ 5 * s * s at hn
      have h6d' : 5 * s < 6 * d' := by omega
      have hmul1 : 6 * (s * d') ≤ 6 * (Fintype.card V - 1) := by omega
      have hmul2 : 5 * s * s < 6 * (s * d') := by nlinarith
      omega
    have h6r : 6 * r ≤ 5 * s := by omega
    have hord := (girth_fiveSixths_linear_window (digraphPower G t) hs hrpos h6r hQpow hdeg_r).2
    change s * r + 1 ≤ Fintype.card V at hord
    have hmul : r * s ≤ Fintype.card V - 1 := by
      rw [Nat.mul_comm]; omega
    exact (Nat.le_div_iff_mul_le hs_pos).2 hmul

end LayeredPowerPullback

end DATG.Core.RepairSampling
