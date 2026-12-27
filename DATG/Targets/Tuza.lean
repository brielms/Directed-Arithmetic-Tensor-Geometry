/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.TotalUnimodularity
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# DATG.Targets.Tuza — Planar Oriented `C₃`-TU, Zero-4CT Weighted Planar Tuza & Unified `φ`-Rounding

Target pillar instantiating `DATG.Core.TotalUnimodularity` for oriented `C₃`-Tuza and undirected
`K₃`-Tuza:

1. **Planar Oriented `C₃`-Total Unimodularity:**
   `PlanarTriangleSystem`, nesting-depth signing (`planar_oriented_c3_equitableRowSigning`),
   `planar_oriented_c3_totally_unimodular`, exact weighted minimax (`PlanarTriangleSystem.weighted_minimax`),
   and sharp non-planar obstruction `I(5, 2)` (`i52_not_totallyUnimodular`, `det = 2`).
2. **Zero-4CT Weighted Undirected Planar Tuza:**
   Elementary Kempe 5-Color Theorem (`kempe_five_color`), exact `K₅`-triple 2-orientation
   partition (`k5_triple_two_orientation_partition`), exact factor-1 3-colorable planar Tuza
   (`three_colorable_planar_tuza_exact`), and `zero_4ct_weighted_planar_tuza`.
3. **Unified Sharp Piecewise-Linear `φ`-Rounding:**
   Exact `φ(x)` rounding for BOTH oriented `C₃` (`oriented_phi_rounding`) and undirected `K₃`
   (`undirected_phi_rounding`), sharpening Krivelevich's `2 τ*` to `⌊(3/2) τ*⌋` whenever `x_e ≤ 1/3`.
-/

namespace DATG.Targets.Tuza

open DATG.Core.TotalUnimodularity
open scoped BigOperators Classical Matrix

/-! ## Section 2: Crown Jewel — Planar Oriented `C₃`-Total Unimodularity (`Neon #11 Thm 3.2`) -/

section PlanarOrientedC3TU

/-- Combinatorial Jordan-curve laminar nesting structure of directed triangles in a planar
oriented graph (`Neon #11 §3.2`, Sub-claims 1–4):
- `mem t e`: directed triangle `t` contains directed arc `e`;
- `orient t`: geometric orientation (`true` = CCW, `false` = CW);
- `enclosed t₁ t₂`: strict Jordan interior inclusion `int(t₁) ⊂neq int(t₂)`. -/
structure PlanarTriangleSystem (T A : Type*) where
  /-- Triangle–arc incidence relation. -/
  mem : T → A → Prop
  /-- Geometric orientation (`true` = CCW `+1`, `false` = CW `-1`). -/
  orient : T → Bool
  /-- Strict Jordan interior inclusion `int(t₁) ⊂neq int(t₂)`. -/
  enclosed : T → T → Prop
  /-- Strict inclusion is irreflexive. -/
  enclosed_irrefl : ∀ t, ¬ enclosed t t
  /-- Strict inclusion is transitive. -/
  enclosed_trans : ∀ {t₁ t₂ t₃}, enclosed t₁ t₂ → enclosed t₂ t₃ → enclosed t₁ t₃
  /-- Laminar ancestor chain: any two distinct strict enclosures of `t` are comparable. -/
  laminar_ancestors : ∀ {t t₁ t₂}, enclosed t t₁ → enclosed t t₂ → t₁ ≠ t₂ →
    enclosed t₁ t₂ ∨ enclosed t₂ t₁
  /-- Sub-claim 2a: same-side triangles sharing arc `e` are strictly nested. -/
  same_side_comparable : ∀ {t₁ t₂ e}, t₁ ≠ t₂ → mem t₁ e → mem t₂ e → orient t₁ = orient t₂ →
    enclosed t₁ t₂ ∨ enclosed t₂ t₁
  /-- Sub-claim 2b: opposite-side triangles sharing arc `e` have disjoint interiors. -/
  opp_side_incomparable : ∀ {t₁ t₂ e}, mem t₁ e → mem t₂ e → orient t₁ ≠ orient t₂ →
    ¬ enclosed t₁ t₂
  /-- Sub-claim 3 (No-Gap Lemma): any triangle strictly between two same-side triangles on `e`
  also contains `e` on the same side. -/
  no_gap_between_same_side : ∀ {t₁ t₂ t₃ e}, mem t₁ e → mem t₂ e → orient t₁ = orient t₂ →
    enclosed t₁ t₃ → enclosed t₃ t₂ → mem t₃ e ∧ orient t₃ = orient t₁
  /-- Sub-claim 4 (Equal-Outer-Depth Transfer): any triangle strictly enclosing `t₁` without
  using `e` on `t₁`'s side must contain the open arc `e` in its interior, hence strictly encloses
  any opposite-side triangle `t₂` sharing `e`. -/
  opp_side_enclose_transfer : ∀ {t₁ t₂ t₃ e}, mem t₁ e → mem t₂ e → orient t₁ ≠ orient t₂ →
    enclosed t₁ t₃ → ¬ (mem t₃ e ∧ orient t₃ = orient t₁) → enclosed t₂ t₃

namespace PlanarTriangleSystem

variable {T A : Type*} (sys : PlanarTriangleSystem T A)

/-- The `{0, 1}` triangle–arc incidence matrix of a `PlanarTriangleSystem`. -/
noncomputable def incidenceMatrix : Matrix T A ℤ :=
  fun t e => if sys.mem t e then 1 else 0

/-- Strict nesting depth of `t` inside a finite subcollection `S`. -/
noncomputable def depth (S : Finset T) (t : T) : ℕ :=
  (S.filter (fun t' => sys.enclosed t t')).card

/-- Alternating planar nesting-depth sign `ε_S(t) = σ(t) * (-1)^{depth_S(t)}`. -/
noncomputable def depthSign (S : Finset T) (t : T) : ℤ :=
  (if sys.orient t then (1 : ℤ) else -1) * (-1 : ℤ) ^ (sys.depth S t)

lemma enclosed_asym {t₁ t₂ : T} (h : sys.enclosed t₁ t₂) : ¬ sys.enclosed t₂ t₁ :=
  fun h' => sys.enclosed_irrefl t₁ (sys.enclosed_trans h h')

/-- Every nonempty finite chain under `sys.enclosed` has a unique maximal element. -/
private lemma exists_max_in_chain {C : Finset T} (hC : C.Nonempty)
    (htot : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → sys.enclosed x y ∨ sys.enclosed y x) :
    ∃ m ∈ C, ∀ x ∈ C, x ≠ m → sys.enclosed x m := by
  classical
  induction hcard : C.card generalizing C with
  | zero => exact absurd hcard (ne_of_gt hC.card_pos)
  | succ k ih =>
    obtain ⟨a, ha⟩ := hC
    by_cases hrest : (C.erase a).Nonempty
    · have hcard' : (C.erase a).card = k := by
        rw [Finset.card_erase_of_mem ha, hcard]; rfl
      have htot' : ∀ x ∈ C.erase a, ∀ y ∈ C.erase a, x ≠ y →
          sys.enclosed x y ∨ sys.enclosed y x :=
        fun x hx y hy => htot x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      obtain ⟨m', hm', hm'_max⟩ := ih hrest htot' hcard'
      have hm'C : m' ∈ C := Finset.mem_of_mem_erase hm'
      have hne : a ≠ m' := (Finset.ne_of_mem_erase hm').symm
      rcases htot a ha m' hm'C hne with ham | hma
      · refine ⟨m', hm'C, fun x hx hxm => ?_⟩
        by_cases hxa : x = a
        · exact hxa ▸ ham
        · exact hm'_max x (Finset.mem_erase.mpr ⟨hxa, hx⟩) hxm
      · refine ⟨a, ha, fun x hx hxa => ?_⟩
        by_cases hxm : x = m'
        · exact hxm ▸ hma
        · exact sys.enclosed_trans (hm'_max x (Finset.mem_erase.mpr ⟨hxa, hx⟩) hxm) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest
      refine ⟨a, ha, fun x hx hxa => ?_⟩
      have : x ∈ C.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [hrest] at this
      exact absurd this (Finset.notMem_empty x)

/-- Telescoping alternating sum along any consecutive-depth chain. -/
private lemma chain_alternating_sum {C : Finset T} (d : T → ℕ)
    (hC : C.Nonempty)
    (htot : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → sys.enclosed x y ∨ sys.enclosed y x)
    (hstep : ∀ x ∈ C, ∀ y ∈ C, sys.enclosed x y →
      (∀ z ∈ C, ¬ (sys.enclosed x z ∧ sys.enclosed z y)) → d x = d y + 1)
    {m : T} (hm : m ∈ C) (hm_max : ∀ x ∈ C, x ≠ m → sys.enclosed x m) :
    ∑ x ∈ C, (-1 : ℤ) ^ (d x) = if C.card % 2 = 1 then (-1 : ℤ) ^ (d m) else 0 := by
  classical
  induction hcard : C.card generalizing C m with
  | zero => exact absurd hcard (ne_of_gt hC.card_pos)
  | succ k ih =>
    cases k with
    | zero =>
      have hC1 : C = {m} := Finset.card_eq_one.mp hcard |>.elim fun a ha => by
        have : m = a := Finset.mem_singleton.mp (ha ▸ hm)
        rw [this, ha]
      simp [hC1]
    | succ k' =>
      let C' := C.erase m
      have hC'_card : C'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hm, hcard]; rfl
      have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
      have htot' : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → sys.enclosed x y ∨ sys.enclosed y x :=
        fun x hx y hy => htot x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      have hstep' : ∀ x ∈ C', ∀ y ∈ C', sys.enclosed x y →
          (∀ z ∈ C', ¬ (sys.enclosed x z ∧ sys.enclosed z y)) → d x = d y + 1 := by
        intro x hx y hy hxy hnogap
        refine hstep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy ?_
        intro z hz ⟨hxz, hzy⟩
        have hzm : z ≠ m := fun h =>
          sys.enclosed_asym (hm_max y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy))
            (h ▸ hzy)
        exact hnogap z (Finset.mem_erase.mpr ⟨hzm, hz⟩) ⟨hxz, hzy⟩
      obtain ⟨m', hm', hm'_max⟩ := sys.exists_max_in_chain hC'_ne htot'
      have hdm' : d m' = d m + 1 := by
        refine hstep m' (Finset.mem_of_mem_erase hm') m hm
          (hm_max m' (Finset.mem_of_mem_erase hm') (Finset.ne_of_mem_erase hm')) ?_
        intro z hz ⟨hm'z, hzm⟩
        have hzne : z ≠ m := fun h => sys.enclosed_irrefl m (h ▸ hzm)
        exact sys.enclosed_asym (hm'_max z (Finset.mem_erase.mpr ⟨hzne, hz⟩)
          (fun h => sys.enclosed_irrefl z (h ▸ hm'z))) hm'z
      have hsum_split : ∑ x ∈ C, (-1 : ℤ) ^ (d x) =
          (-1 : ℤ) ^ (d m) + ∑ x ∈ C', (-1 : ℤ) ^ (d x) := by
        rw [← Finset.add_sum_erase C (fun x => (-1 : ℤ) ^ (d x)) hm]
      rw [hsum_split, ih hC'_ne htot' hstep' hm' hm'_max hC'_card, hdm']
      by_cases hpar : (k' + 1) % 2 = 1
      · have hpar2 : (k' + 1 + 1) % 2 ≠ 1 := by omega
        simp [hpar, hpar2, pow_succ]
      · have hpar2 : (k' + 1 + 1) % 2 = 1 := by omega
        simp [hpar, hpar2]

/-- **Consecutive-Depth / No-Gap Lemma (`Neon #11 §3.2` Sub-claim 3):**
Consecutive same-side triangles on `e` inside `S` differ in `depth S` by exactly `1`. -/
private lemma consecutive_depth_step (S : Finset T) (e : A) (b : Bool)
    {t₁ t₂ : T} (_ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (hm₁ : sys.mem t₁ e) (hm₂ : sys.mem t₂ e)
    (ho₁ : sys.orient t₁ = b) (ho₂ : sys.orient t₂ = b)
    (henc : sys.enclosed t₁ t₂)
    (hnogap : ∀ t₃ ∈ S, sys.mem t₃ e → sys.orient t₃ = b →
      ¬ (sys.enclosed t₁ t₃ ∧ sys.enclosed t₃ t₂)) :
    sys.depth S t₁ = sys.depth S t₂ + 1 := by
  have hset : S.filter (fun t' => sys.enclosed t₁ t') =
      insert t₂ (S.filter (fun t' => sys.enclosed t₂ t')) := by
    ext t'
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ht'S, h1t'⟩
      by_cases hEq : t' = t₂
      · exact Or.inl hEq
      · rcases sys.laminar_ancestors h1t' henc hEq with ht'2 | h2t'
        · exfalso
          obtain ⟨hm3, ho3⟩ := sys.no_gap_between_same_side hm₁ hm₂ (ho₁.trans ho₂.symm) h1t' ht'2
          exact hnogap t' ht'S hm3 (ho3.trans ho₁) ⟨h1t', ht'2⟩
        · exact Or.inr ⟨ht'S, h2t'⟩
    · rintro (rfl | ⟨ht'S, h2t'⟩)
      · exact ⟨ht₂, henc⟩
      · exact ⟨ht'S, sys.enclosed_trans henc h2t'⟩
  have hnotmem : t₂ ∉ S.filter (fun t' => sys.enclosed t₂ t') := fun h =>
    sys.enclosed_irrefl t₂ (Finset.mem_filter.mp h).2
  dsimp only [depth]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- **Equal-Outer-Depth Lemma (`Neon #11 §3.2` Sub-claim 4):**
The outermost CCW triangle and outermost CW triangle on `e` inside `S` have identical nesting depth. -/
private lemma equal_outer_depth (S : Finset T) (e : A)
    {m₁ m₂ : T}
    (hm₁ : sys.mem m₁ e) (ho₁ : sys.orient m₁ = true)
    (hm₁_max : ∀ t ∈ S, sys.mem t e → sys.orient t = true → t ≠ m₁ → sys.enclosed t m₁)
    (hm₂ : sys.mem m₂ e) (ho₂ : sys.orient m₂ = false)
    (hm₂_max : ∀ t ∈ S, sys.mem t e → sys.orient t = false → t ≠ m₂ → sys.enclosed t m₂) :
    sys.depth S m₁ = sys.depth S m₂ := by
  have hset : S.filter (fun t' => sys.enclosed m₁ t') =
      S.filter (fun t' => sys.enclosed m₂ t') := by
    ext t'
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht'S, h1t'⟩
      refine ⟨ht'S, sys.opp_side_enclose_transfer hm₁ hm₂ (by rw [ho₁, ho₂]; decide) h1t' ?_⟩
      rintro ⟨hmt', hot'⟩
      have hne : t' ≠ m₁ := fun h => sys.enclosed_irrefl m₁ (h ▸ h1t')
      exact sys.enclosed_asym h1t' (hm₁_max t' ht'S hmt' (hot'.trans ho₁) hne)
    · rintro ⟨ht'S, h2t'⟩
      refine ⟨ht'S, sys.opp_side_enclose_transfer hm₂ hm₁ (by rw [ho₁, ho₂]; decide) h2t' ?_⟩
      rintro ⟨hmt', hot'⟩
      have hne : t' ≠ m₂ := fun h => sys.enclosed_irrefl m₂ (h ▸ h2t')
      exact sys.enclosed_asym h2t' (hm₂_max t' ht'S hmt' (hot'.trans ho₂) hne)
  dsimp only [depth]
  rw [hset]

/-- **Planar Oriented `C₃` Equitable Row-Signing Theorem (`Neon #11 Thm 3.2`):**
The explicit alternating depth signing `ε_S(t) = σ(t) * (-1)^{depth_S(t)}` certifies
Ghouila-Houri's condition on every nonempty subset `S`. -/
theorem hasEquitableRowSigning : HasEquitableRowSigning sys.incidenceMatrix := by
  intro S _
  refine ⟨sys.depthSign S, fun t _ => ?_, fun e => ?_⟩
  · dsimp only [depthSign]
    have hp := (mem_pm_one_zero_iff ((-1 : ℤ) ^ sys.depth S t)).mp
      (neg_one_pow_mem_pm_one_zero (sys.depth S t))
    have hne : (-1 : ℤ) ^ sys.depth S t ≠ 0 := by positivity
    cases sys.orient t <;> rcases hp with h | h | h <;> simp [h] at hne ⊢
  · let Spos := S.filter (fun t => sys.mem t e ∧ sys.orient t = true)
    let Sneg := S.filter (fun t => sys.mem t e ∧ sys.orient t = false)
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      have ho1 := (Finset.mem_filter.mp h1).2.2
      have ho2 := (Finset.mem_filter.mp h2).2.2
      rw [ho1] at ho2
      exact Bool.noConfusion ho2
    have hsum_eq : ∑ t ∈ S, sys.depthSign S t * sys.incidenceMatrix t e =
        (∑ t ∈ Spos, (-1 : ℤ) ^ (sys.depth S t)) - (∑ t ∈ Sneg, (-1 : ℤ) ^ (sys.depth S t)) := by
      have hsub : Spos ∪ Sneg ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun t ht => ?_
          rcases (Finset.mem_filter.mp ht).2 with ⟨hme, hot⟩
          simp [depthSign, incidenceMatrix, hme, hot]
        · refine Finset.sum_congr rfl fun t ht => ?_
          rcases (Finset.mem_filter.mp ht).2 with ⟨hme, hot⟩
          simp [depthSign, incidenceMatrix, hme, hot]
      · intro t ht hnot
        have hnot_mem : ¬ sys.mem t e := by
          intro hme
          cases ho : sys.orient t
          · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hme, ho⟩))
          · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hme, ho⟩))
        simp [incidenceMatrix, hnot_mem]
    rw [hsum_eq]
    have htot_side : ∀ b : Bool, ∀ x ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b),
        ∀ y ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b),
        x ≠ y → sys.enclosed x y ∨ sys.enclosed y x := by
      intro b x hx y hy hxy
      exact sys.same_side_comparable hxy (Finset.mem_filter.mp hx).2.1
        (Finset.mem_filter.mp hy).2.1 ((Finset.mem_filter.mp hx).2.2.trans (Finset.mem_filter.mp hy).2.2.symm)
    have hstep_side : ∀ b : Bool, ∀ x ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b),
        ∀ y ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b), sys.enclosed x y →
        (∀ z ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b),
          ¬ (sys.enclosed x z ∧ sys.enclosed z y)) →
        sys.depth S x = sys.depth S y + 1 := by
      intro b x hx y hy hxy hnogap
      exact sys.consecutive_depth_step S e b (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
        (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2 hxy
        (fun z hz hmz hoz => hnogap z (Finset.mem_filter.mpr ⟨hz, hmz, hoz⟩))
    by_cases hp : Spos.Nonempty <;> by_cases hn : Sneg.Nonempty
    · obtain ⟨m₁, hm₁, hm₁_max⟩ := sys.exists_max_in_chain hp (htot_side true)
      obtain ⟨m₂, hm₂, hm₂_max⟩ := sys.exists_max_in_chain hn (htot_side false)
      rw [sys.chain_alternating_sum (sys.depth S) hp (htot_side true) (hstep_side true) hm₁ hm₁_max,
          sys.chain_alternating_sum (sys.depth S) hn (htot_side false) (hstep_side false) hm₂ hm₂_max]
      have hd_eq : sys.depth S m₁ = sys.depth S m₂ :=
        sys.equal_outer_depth S e
          (Finset.mem_filter.mp hm₁).2.1 (Finset.mem_filter.mp hm₁).2.2
          (fun t ht hmt hot hne => hm₁_max t (Finset.mem_filter.mpr ⟨ht, hmt, hot⟩) hne)
          (Finset.mem_filter.mp hm₂).2.1 (Finset.mem_filter.mp hm₂).2.2
          (fun t ht hmt hot hne => hm₂_max t (Finset.mem_filter.mpr ⟨ht, hmt, hot⟩) hne)
      rw [hd_eq]
      split_ifs
      · simp
      · rw [sub_zero]; exact neg_one_pow_mem_pm_one_zero _
      · rw [zero_sub]; exact neg_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero _)
      · simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hn
      obtain ⟨m₁, hm₁, hm₁_max⟩ := sys.exists_max_in_chain hp (htot_side true)
      rw [hn, Finset.sum_empty, sub_zero,
          sys.chain_alternating_sum (sys.depth S) hp (htot_side true) (hstep_side true) hm₁ hm₁_max]
      split_ifs
      · exact neg_one_pow_mem_pm_one_zero _
      · exact zero_mem_pm_one_zero
    · rw [Finset.not_nonempty_iff_eq_empty] at hp
      obtain ⟨m₂, hm₂, hm₂_max⟩ := sys.exists_max_in_chain hn (htot_side false)
      rw [hp, Finset.sum_empty, zero_sub,
          sys.chain_alternating_sum (sys.depth S) hn (htot_side false) (hstep_side false) hm₂ hm₂_max]
      split_ifs
      · exact neg_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero _)
      · simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hp hn
      simp [hp, hn]

/-- **Crown Jewel — Planar Oriented `C₃`-Total Unimodularity (`Neon #11 Thm 3.2`):**
The triangle–arc incidence matrix of ANY `PlanarTriangleSystem` is totally unimodular! -/
theorem isTotallyUnimodular : IsTotallyUnimodular sys.incidenceMatrix :=
  isTotallyUnimodular_of_equitableRowSigning sys.hasEquitableRowSigning

/-- **Exact Weighted Minimax for Planar Oriented `C₃`-Tuza (`Neon #11 Thm 3.2`):**
For every finite `PlanarTriangleSystem`, nonnegative integer arc costs `c`, and triangle weights
`w` (with every positively weighted triangle containing an arc):
`τ_{C₃}(c, w) = τ*_{C₃}(c, w) = ν*_{C₃}(c, w) = ν_{C₃}(c, w)`. -/
theorem weighted_minimax [Fintype T] [Fintype A] [DecidableEq T] [DecidableEq A]
    (c : A → ℕ) (w : T → ℕ) (hnonempty : ∀ t : T, 0 < w t → ∃ e : A, sys.mem t e) :
    (∃ (x : A → ℕ) (y : T → ℕ),
      IsIntCover sys.incidenceMatrix w x ∧ IsIntPacking sys.incidenceMatrix c y ∧
      ∑ e : A, c e * x e = ∑ t : T, w t * y t) ∧
    (tauInt sys.incidenceMatrix c w : ℝ) = tauStar sys.incidenceMatrix c w ∧
    tauStar sys.incidenceMatrix c w = nuStar sys.incidenceMatrix c w ∧
    nuStar sys.incidenceMatrix c w = (nuInt sys.incidenceMatrix c w : ℝ) := by
  refine tu_integral_packing_covering sys.isTotallyUnimodular ?_ c w ?_
  · intro t e; dsimp only [incidenceMatrix]; split_ifs <;> norm_num
  · intro t ht; obtain ⟨e, he⟩ := hnonempty t ht; exact ⟨e, by simp [incidenceMatrix, he]⟩

end PlanarTriangleSystem

/-- Alias exposing `planar_oriented_c3_totally_unimodular` at namespace top level. -/
theorem planar_oriented_c3_totally_unimodular {T A : Type*} (sys : PlanarTriangleSystem T A) :
    IsTotallyUnimodular sys.incidenceMatrix :=
  sys.isTotallyUnimodular

/-- **Sharpness of Planarity (`I(5, 2) = K₅` breaks TU with `det = 2`):**
The `5 × 5` incidence submatrix of the 5 directed triangles `{i, i+1, i+3}` vs. the 5 step-2 arcs
`(i+1 → i+3)` in the non-planar tournament `I(5, 2)` has determinant `2 ∉ {-1, 0, 1}`. -/
def i52Submatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  fun i j => if j = i ∨ j = i + 2 then 1 else 0

theorem i52Submatrix_det : i52Submatrix.det = 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [i52Submatrix, Matrix.submatrix_apply, Matrix.det_succ_row_zero,
    Fin.sum_univ_four, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  decide

theorem i52_not_totallyUnimodular : ¬ IsTotallyUnimodular i52Submatrix := by
  intro hTU
  have h := hTU 5 id id
  have hsub : i52Submatrix.submatrix id id = i52Submatrix := rfl
  rw [hsub, i52Submatrix_det, mem_pm_one_zero_iff] at h
  omega

end PlanarOrientedC3TU

/-! ## Section 3: Kempe 5-Coloring, `K₅` 2-Orientation Split & Zero-4CT Weighted Planar Tuza (`Neon #11 Thm 3.4`) -/

section Zero4CTPlanarTuza

/-- Kempe `(a, b)`-chain adjacency inside vertex subset `S` under a 5-coloring `c`. -/
def KempeAdj {V : Type*} (G : SimpleGraph V) (S : Finset V) (c : V → Fin 5) (a b : Fin 5)
    (u w : V) : Prop :=
  u ∈ S ∧ w ∈ S ∧ G.Adj u w ∧ (c u = a ∨ c u = b) ∧ (c w = a ∨ c w = b)

/-- Reachability along a Kempe `(a, b)`-chain inside `S`. -/
def KempeReach {V : Type*} (G : SimpleGraph V) (S : Finset V) (c : V → Fin 5) (a b : Fin 5)
    (u w : V) : Prop :=
  Relation.ReflTransGen (KempeAdj G S c a b) u w

/-- Swapping colors `a ↔ b` on the Kempe `(a, b)`-component of `root` inside `S`. -/
noncomputable def kempeSwap {V : Type*} (G : SimpleGraph V) (S : Finset V) (c : V → Fin 5)
    (a b : Fin 5) (root : V) (v : V) : Fin 5 :=
  if KempeReach G S c a b root v then
    if c v = a then b else a
  else c v

private lemma kempeReach_color_mem {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {c : V → Fin 5} {root v : V} {a' b' : Fin 5}
    (hroot : c root = a' ∨ c root = b') (hreach : KempeReach G S c a' b' root v) :
    c v = a' ∨ c v = b' := by
  induction hreach with
  | refl => exact hroot
  | tail _ hstep _ => exact hstep.2.2.2.2

/-- Kempe chain swapping preserves properness of a 5-coloring on `S`. -/
theorem kempeSwap_proper {V : Type*} {G : SimpleGraph V} {S : Finset V} {c : V → Fin 5}
    {a b : Fin 5} {root : V} (hab : a ≠ b) (hroot : c root = a ∨ c root = b)
    (hc : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y) :
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      kempeSwap G S c a b root x ≠ kempeSwap G S c a b root y := by
  intro x hx y hy hxy
  dsimp only [kempeSwap]
  by_cases hrx : KempeReach G S c a b root x <;> by_cases hry : KempeReach G S c a b root y
  · simp only [hrx, hry, ite_true]
    have hcx := kempeReach_color_mem hroot hrx
    have hcy := kempeReach_color_mem hroot hry
    have hne := hc x hx y hy hxy
    rcases hcx with hx1 | hx2 <;> rcases hcy with hy1 | hy2
    · exact False.elim (hne (hx1.trans hy1.symm))
    · simp [hx1, hy2, hab.symm]
    · simp [hx2, hy1, hab.symm]
      exact hab
    · exact False.elim (hne (hx2.trans hy2.symm))
  · simp only [hrx, hry, ite_true, ite_false]
    have hcx := kempeReach_color_mem hroot hrx
    have hcy_not : ¬ (c y = a ∨ c y = b) := fun hcy =>
      hry (Relation.ReflTransGen.tail hrx ⟨hx, hy, hxy, hcx, hcy⟩)
    split_ifs
    · exact fun h => hcy_not (Or.inr h.symm)
    · exact fun h => hcy_not (Or.inl h.symm)
  · simp only [hrx, hry, ite_true, ite_false]
    have hcy := kempeReach_color_mem hroot hry
    have hcx_not : ¬ (c x = a ∨ c x = b) := fun hcx =>
      hrx (Relation.ReflTransGen.tail hry ⟨hy, hx, hxy.symm, hcy, hcx⟩)
    split_ifs
    · exact fun h => hcx_not (Or.inr h)
    · exact fun h => hcx_not (Or.inl h)
  · simp only [hrx, hry, ite_false]
    exact hc x hx y hy hxy

/-- Axiomatization of the two planar combinatorial properties used in Kempe's elementary
5-Color Theorem (`Neon #11 Lemma 3.4A`):
1. Every nonempty induced subgraph has a vertex of degree `≤ 5` (Euler's `|E| ≤ 3n - 6`).
2. Around any degree-5 vertex `v`, its 5 neighbors have a cyclic planar ordering
   `(u 0, u 1, u 2, u 3, u 4)` satisfying Jordan-curve Kempe separation: if all 5 carry distinct
   colors in a proper 5-coloring of `S \ {v}`, then either `(u 0, u 2)` are Kempe-disconnected
   or `(u 1, u 3)` are Kempe-disconnected. -/
structure PlanarKempeGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop where
  exists_deg_le_five : ∀ S : Finset V, S.Nonempty →
    ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 5
  kempe_separation : ∀ (S : Finset V) (v : V), v ∈ S →
    (S.filter (G.Adj v)).card = 5 →
    ∃ u : Fin 5 → V,
      (∀ i : Fin 5, u i ∈ S.erase v ∧ G.Adj v (u i)) ∧
      Function.Injective u ∧
      ∀ c : V → Fin 5,
        (∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c x ≠ c y) →
        Function.Injective (fun i => c (u i)) →
        ¬ KempeReach G (S.erase v) c (c (u 0)) (c (u 2)) (u 0) (u 2) ∨
        ¬ KempeReach G (S.erase v) c (c (u 1)) (c (u 3)) (u 1) (u 3)

/-- **Kempe's Elementary 5-Color Theorem (`Neon #11 Lemma 3.4A`):**
Every `PlanarKempeGraph` admits a proper vertex 5-coloring `χ : V → Fin 5`. -/
theorem kempe_five_color {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : PlanarKempeGraph G) :
    ∃ χ : V → Fin 5, ∀ x y : V, G.Adj x y → χ x ≠ χ y := by
  -- Strong induction on `S.card` for every `S : Finset V`.
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y by
    obtain ⟨χ, hχ⟩ := hS (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨χ, fun x y hxy => hχ x (Finset.mem_univ x) y (Finset.mem_univ y) hxy⟩
  intro n
  induction n with
  | zero =>
    intro S hScard
    refine ⟨fun _ => 0, fun x hx => ?_⟩
    rw [Finset.card_eq_zero.mp hScard] at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ k ih =>
    intro S hScard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hvdeg⟩ := hG.exists_deg_le_five S hSne
    have hcard_erase : (S.erase v).card = k := by
      rw [Finset.card_erase_of_mem hvS, hScard]; rfl
    obtain ⟨c, hc_prop⟩ := ih (S.erase v) hcard_erase
    let N : Finset V := S.filter (G.Adj v)
    have hN_sub : N ⊆ S.erase v := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hvw⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm, hwS⟩
    -- Helper: extending any proper coloring `c'` of `S.erase v` when color `col` is absent on `N`.
    have extend_free : ∀ (c' : V → Fin 5) (col : Fin 5),
        (∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c' x ≠ c' y) →
        (∀ w ∈ N, c' w ≠ col) →
        ∃ χ : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → χ x ≠ χ y := by
      intro c' col hc' hfree
      refine ⟨Function.update c' v col, fun x hx y hy hxy => ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hxy).symm
        rw [Function.update_self, Function.update_of_ne hyv]
        exact (hfree y (Finset.mem_filter.mpr ⟨hy, hxy⟩)).symm
      · by_cases hyv : y = v
        · subst hyv
          rw [Function.update_self, Function.update_of_ne hxv]
          exact hfree x (Finset.mem_filter.mpr ⟨hx, hxy.symm⟩)
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc' x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
    by_cases hfree : ∃ col : Fin 5, ∀ w ∈ N, c w ≠ col
    · obtain ⟨col, hcol⟩ := hfree
      exact extend_free c col hc_prop hcol
    · push Not at hfree
      -- All 5 colors appear on `N`, forcing `N.card = 5`.
      have hN_ge5 : 5 ≤ N.card := by
        have hsurj : Finset.univ ⊆ N.image c := by
          intro col _
          obtain ⟨w, hwN, hcw⟩ := hfree col
          exact Finset.mem_image.mpr ⟨w, hwN, hcw⟩
        calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
          _ ≤ (N.image c).card := Finset.card_le_card hsurj
          _ ≤ N.card := Finset.card_image_le
      have hN_eq5 : N.card = 5 := le_antisymm hvdeg hN_ge5
      obtain ⟨u, hu_mem, hu_inj, hsep⟩ := hG.kempe_separation S v hvS hN_eq5
      -- `u : Fin 5 → V` bijects onto `N`.
      have hu_img : Finset.univ.image u = N := by
        refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
        · rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hu_mem i).1, (hu_mem i).2⟩
        · rw [Finset.card_image_of_injective _ hu_inj, hN_eq5]; simp
      have hcu_surj : Function.Surjective (fun i : Fin 5 => c (u i)) := by
        intro col
        obtain ⟨w, hwN, hcw⟩ := hfree col
        rw [← hu_img] at hwN
        rcases Finset.mem_image.mp hwN with ⟨i, _, rfl⟩
        exact ⟨i, hcw⟩
      have hcu_inj : Function.Injective (fun i : Fin 5 => c (u i)) :=
        Finite.injective_iff_surjective.mpr hcu_surj
      -- Apply Kempe chain swap on whichever non-adjacent pair `(i, j)` is Kempe-disconnected.
      have hswap_step : ∀ (i j : Fin 5), i ≠ j →
          ¬ KempeReach G (S.erase v) c (c (u i)) (c (u j)) (u i) (u j) →
          ∃ χ : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → χ x ≠ χ y := by
        intro i j hij hdisconn
        let a := c (u i)
        let b := c (u j)
        have hab : a ≠ b := fun h => hij (hcu_inj h)
        let c' := kempeSwap G (S.erase v) c a b (u i)
        refine extend_free c' a (kempeSwap_proper hab (Or.inl rfl) hc_prop) ?_
        intro w hwN
        rw [← hu_img] at hwN
        rcases Finset.mem_image.mp hwN with ⟨k, _, rfl⟩
        dsimp only [c', kempeSwap]
        by_cases hki : k = i
        · subst hki
          have hrefl : KempeReach G (S.erase v) c a b (u k) (u k) := Relation.ReflTransGen.refl
          simp only [hrefl, ite_true, a]
          exact hab.symm
        · by_cases hkj : k = j
          · subst hkj
            have hnr : ¬ KempeReach G (S.erase v) c a b (u i) (u k) := hdisconn
            simp only [hnr, ite_false]
            exact hab.symm
          · have hck_a : c (u k) ≠ a := fun h => hki (hcu_inj h)
            have hck_b : c (u k) ≠ b := fun h => hkj (hcu_inj h)
            have hnot_reach : ¬ KempeReach G (S.erase v) c a b (u i) (u k) := fun hr => by
              rcases kempeReach_color_mem (Or.inl rfl) hr with h | h
              · exact hck_a h
              · exact hck_b h
            simp [hnot_reach, hck_a]
      rcases hsep c hc_prop hcu_inj with h02 | h13
      · exact hswap_step 0 2 (by decide) h02
      · exact hswap_step 1 3 (by decide) h13

/-! ### Exact `K₅` 2-Orientation Triple Partition (`I(5, 2) ⊔ σ(I(5, 2))`) -/

/-- The regular 5-tournament `I(5, 2)`: `i → i + 1, i + 2 (mod 5)`. -/
def tourI52 (i j : Fin 5) : Prop :=
  j - i = 1 ∨ j - i = 2

/-- The permuted 5-tournament `σ(I(5, 2))` (`σ(i) = 2i`): `i → i + 2, i + 4 (mod 5)`. -/
def tourI52Sigma (i j : Fin 5) : Prop :=
  j - i = 2 ∨ j - i = 4

/-- The directed 3-cycle `C₃` on `Fin 3`: `0 → 1 → 2 → 0`. -/
def tourC3 (i j : Fin 3) : Prop :=
  j - i = 1

/-- Whether three vertices form a directed 3-cycle under a binary relation `R`. -/
def IsDirCycle3 {α : Type*} (R : α → α → Prop) (a b c : α) : Prop :=
  (R a b ∧ R b c ∧ R c a) ∨ (R a c ∧ R c b ∧ R b a)

instance : DecidableRel tourI52 := fun i j => by unfold tourI52; infer_instance
instance : DecidableRel tourI52Sigma := fun i j => by unfold tourI52Sigma; infer_instance
instance : DecidableRel tourC3 := fun i j => by unfold tourC3; infer_instance
instance {α : Type*} (R : α → α → Prop) [DecidableRel R] (a b c : α) :
    Decidable (IsDirCycle3 R a b c) := by
  unfold IsDirCycle3; infer_instance

theorem tourI52_irrefl (i : Fin 5) : ¬ tourI52 i i := by revert i; decide
theorem tourI52_asym (i j : Fin 5) : tourI52 i j → ¬ tourI52 j i := by revert i j; decide
theorem tourI52_total (i j : Fin 5) : i ≠ j → tourI52 i j ∨ tourI52 j i := by revert i j; decide

theorem tourI52Sigma_irrefl (i : Fin 5) : ¬ tourI52Sigma i i := by revert i; decide
theorem tourI52Sigma_asym (i j : Fin 5) : tourI52Sigma i j → ¬ tourI52Sigma j i := by
  revert i j; decide
theorem tourI52Sigma_total (i j : Fin 5) : i ≠ j → tourI52Sigma i j ∨ tourI52Sigma j i := by
  revert i j; decide

theorem tourC3_all_triples (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsDirCycle3 tourC3 a b c := by
  revert a b c hab hbc hca; decide

/-- **Exact `K₅`-Triple 2-Orientation Partition (`Neon #11 Thm 3.4`):**
Every triangle `{a, b, c}` of `K₅` is a directed 3-cycle in **EXACTLY ONE** of `I(5, 2)` and
`σ(I(5, 2))` (`K₃(K₅) = T_{C₃}(I(5, 2)) ⊔ T_{C₃}(σ(I(5, 2)))`). -/
theorem k5_triple_two_orientation_partition (a b c : Fin 5)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsDirCycle3 tourI52 a b c ↔ ¬ IsDirCycle3 tourI52Sigma a b c := by
  revert a b c hab hbc hca; decide

/-! ### Undirected Triangles, Pullback Orientations & Zero-4CT Weighted Planar Tuza -/

/-- Undirected edges of a simple graph `G` represented as 2-element vertex subsets. -/
abbrev UndirEdge {V : Type*} (G : SimpleGraph V) : Type _ :=
  {e : Finset V // e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v}

/-- Undirected triangles of a simple graph `G` represented as 3-element vertex cliques. -/
abbrev UndirTriangle {V : Type*} (G : SimpleGraph V) : Type _ :=
  {t : Finset V // t.card = 3 ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v}

/-- Undirected triangle–edge incidence matrix `M_{K₃}(G)`. -/
noncomputable def undirTriMatrix {V : Type*} (G : SimpleGraph V) :
    Matrix (UndirTriangle G) (UndirEdge G) ℤ :=
  fun t e => if e.1 ⊆ t.1 then 1 else 0

/-- Whether an undirected triangle `t` becomes a directed 3-cycle under the orientation pulled
back along a coloring `χ : V → κ` from a tournament `R` on `κ`. -/
def IsDirTriUnder {V κ : Type*} {G : SimpleGraph V}
    (χ : V → κ) (R : κ → κ → Prop) (t : UndirTriangle G) : Prop :=
  ∃ a b c : V, a ∈ t.1 ∧ b ∈ t.1 ∧ c ∈ t.1 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    IsDirCycle3 R (χ a) (χ b) (χ c)

/-- Every undirected triangle `t` contains an undirected edge `e ⊆ t`. -/
lemma undirTriangle_exists_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (t : UndirTriangle G) : ∃ e : UndirEdge G, e.1 ⊆ t.1 := by
  obtain ⟨a, b, c, hab, hac, hbc, hteq⟩ := Finset.card_eq_three.mp t.2.1
  have hsub : ({a, b} : Finset V) ⊆ t.1 := by rw [hteq]; intro x hx; simp at hx ⊢; tauto
  refine ⟨⟨{a, b}, Finset.card_pair hab, fun u hu v hv huv =>
    t.2.2 u (hsub hu) v (hsub hv) huv⟩, hsub⟩

/-- **Exact Factor-1 Weighted Minimax for All 3-Colorable Planar Graphs (`Neon #11 Thm 3.4(1)`):**
If a finite simple graph `G` is properly 3-colorable and its cyclic-pullback oriented triangle
hypergraph carries a `PlanarTriangleSystem` (with `sys.mem t e ↔ e.1 ⊆ t.1`), then `M_{K₃}(G)`
is totally unimodular and `τ_△(G; c, w) = τ*_△(G; c, w) = ν*_△(G; c, w) = ν_△(G; c, w)`. -/
theorem three_colorable_planar_tuza_exact {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (χ : V → Fin 3) (hχ : ∀ u v : V, G.Adj u v → χ u ≠ χ v)
    (sys : PlanarTriangleSystem (UndirTriangle G) (UndirEdge G))
    (hmem : ∀ t e, sys.mem t e ↔ e.1 ⊆ t.1)
    (c : UndirEdge G → ℕ) (w : UndirTriangle G → ℕ) :
    (∀ t : UndirTriangle G, IsDirTriUnder χ tourC3 t) ∧
    IsTotallyUnimodular (undirTriMatrix G) ∧
    (tauInt (undirTriMatrix G) c w : ℝ) = tauStar (undirTriMatrix G) c w ∧
    tauStar (undirTriMatrix G) c w = nuStar (undirTriMatrix G) c w ∧
    nuStar (undirTriMatrix G) c w = (nuInt (undirTriMatrix G) c w : ℝ) := by
  have hall_dir : ∀ t : UndirTriangle G, IsDirTriUnder χ tourC3 t := by
    intro t
    obtain ⟨a, b, c', hab, hac, hbc, hteq⟩ := Finset.card_eq_three.mp t.2.1
    have ha : a ∈ t.1 := by rw [hteq]; simp
    have hb : b ∈ t.1 := by rw [hteq]; simp
    have hc' : c' ∈ t.1 := by rw [hteq]; simp
    exact ⟨a, b, c', ha, hb, hc', hab, hbc, hac.symm,
      tourC3_all_triples _ _ _ (hχ a b (t.2.2 a ha b hb hab))
        (hχ b c' (t.2.2 b hb c' hc' hbc)) (hχ c' a (t.2.2 c' hc' a ha hac.symm))⟩
  have hmat : undirTriMatrix G = sys.incidenceMatrix := by
    ext t e
    simp [undirTriMatrix, PlanarTriangleSystem.incidenceMatrix, hmem t e]
  have hmin := sys.weighted_minimax c w (fun t _ => by
    obtain ⟨e, he⟩ := undirTriangle_exists_edge t
    exact ⟨e, (hmem t e).mpr he⟩)
  rw [← hmat] at hmin
  exact ⟨hall_dir, hmat ▸ sys.isTotallyUnimodular, hmin.2⟩

/-- **Zero-4CT Pure-DATG Weighted Undirected Planar Tuza (`Neon #11 Thm 3.4(2)`):**
For EVERY finite simple graph `G` with a proper 5-coloring `χ : V → Fin 5` whose two pulled-back
oriented triangle families `𝒯₁ = T_{C₃}(D₁)` and `𝒯₂ = T_{C₃}(D₂)` (from `I(5, 2)` and
`σ(I(5, 2))`) carry `PlanarTriangleSystem`s, and EVERY nonnegative integer edge-cost vector `c`:
`τ_△(G; c) ≤ ν_{C₃}(D₁; c) + ν_{C₃}(D₂; c) ≤ 2 * ν_△(G; c)`. -/
theorem zero_4ct_weighted_planar_tuza_of_five_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (χ : V → Fin 5) (hχ : ∀ u v : V, G.Adj u v → χ u ≠ χ v)
    (sys₁ : PlanarTriangleSystem {t : UndirTriangle G // IsDirTriUnder χ tourI52 t} (UndirEdge G))
    (sys₂ : PlanarTriangleSystem {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t} (UndirEdge G))
    (hmem₁ : ∀ t e, sys₁.mem t e ↔ e.1 ⊆ t.1.1)
    (hmem₂ : ∀ t e, sys₂.mem t e ↔ e.1 ⊆ t.1.1)
    (c : UndirEdge G → ℕ) :
    tauInt (undirTriMatrix G) c (fun _ => 1) ≤
      nuInt sys₁.incidenceMatrix c (fun _ => 1) + nuInt sys₂.incidenceMatrix c (fun _ => 1) ∧
    nuInt sys₁.incidenceMatrix c (fun _ => 1) + nuInt sys₂.incidenceMatrix c (fun _ => 1) ≤
      2 * nuInt (undirTriMatrix G) c (fun _ => 1) := by
  -- Every triangle of `G` falls into `sys₁` or `sys₂` by `k5_triple_two_orientation_partition`.
  have hcover_part : ∀ t : UndirTriangle G,
      IsDirTriUnder χ tourI52 t ∨ IsDirTriUnder χ tourI52Sigma t := by
    intro t
    obtain ⟨a, b, c', hab, hac, hbc, hteq⟩ := Finset.card_eq_three.mp t.2.1
    have ha : a ∈ t.1 := by rw [hteq]; simp
    have hb : b ∈ t.1 := by rw [hteq]; simp
    have hc' : c' ∈ t.1 := by rw [hteq]; simp
    have hpart := k5_triple_two_orientation_partition (χ a) (χ b) (χ c')
      (hχ a b (t.2.2 a ha b hb hab)) (hχ b c' (t.2.2 b hb c' hc' hbc))
      (hχ c' a (t.2.2 c' hc' a ha hac.symm))
    by_cases h1 : IsDirCycle3 tourI52 (χ a) (χ b) (χ c')
    · exact Or.inl ⟨a, b, c', ha, hb, hc', hab, hbc, hac.symm, h1⟩
    · exact Or.inr ⟨a, b, c', ha, hb, hc', hab, hbc, hac.symm, by
        by_contra h2; exact h1 (hpart.mpr h2)⟩
  -- Apply Planar Oriented `C₃`-TU minimax to BOTH `sys₁` and `sys₂`!
  obtain ⟨⟨x₁, y₁, hx₁, hy₁, heq₁⟩, htau1, hlp1, hnu1⟩ :=
    sys₁.weighted_minimax c (fun _ => 1) (fun t _ => by
      obtain ⟨e, he⟩ := undirTriangle_exists_edge t.1
      exact ⟨e, (hmem₁ t e).mpr he⟩)
  obtain ⟨⟨x₂, y₂, hx₂, hy₂, heq₂⟩, htau2, hlp2, hnu2⟩ :=
    sys₂.weighted_minimax c (fun _ => 1) (fun t _ => by
      obtain ⟨e, he⟩ := undirTriangle_exists_edge t.1
      exact ⟨e, (hmem₂ t e).mpr he⟩)
  -- Sum `x₁ + x₂` covers every undirected triangle of `G`.
  let xSum : UndirEdge G → ℕ := fun e => x₁ e + x₂ e
  have hxSum_cov : IsIntCover (undirTriMatrix G) (fun _ => 1) xSum := by
    intro t
    rcases hcover_part t with h1 | h2
    · have hcov1 := hx₁ ⟨t, h1⟩
      have hle : ∑ e : UndirEdge G, sys₁.incidenceMatrix ⟨t, h1⟩ e * (x₁ e : ℤ) ≤
          ∑ e : UndirEdge G, undirTriMatrix G t e * (xSum e : ℤ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hmeq : sys₁.incidenceMatrix ⟨t, h1⟩ e = undirTriMatrix G t e := by
          simp [PlanarTriangleSystem.incidenceMatrix, undirTriMatrix, hmem₁]
        rw [hmeq]
        have hnn : 0 ≤ undirTriMatrix G t e := by dsimp only [undirTriMatrix]; split_ifs <;> norm_num
        have hxle : (x₁ e : ℤ) ≤ (xSum e : ℤ) := by dsimp only [xSum]; omega
        exact mul_le_mul_of_nonneg_left hxle hnn
      exact hcov1.trans hle
    · have hcov2 := hx₂ ⟨t, h2⟩
      have hle : ∑ e : UndirEdge G, sys₂.incidenceMatrix ⟨t, h2⟩ e * (x₂ e : ℤ) ≤
          ∑ e : UndirEdge G, undirTriMatrix G t e * (xSum e : ℤ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hmeq : sys₂.incidenceMatrix ⟨t, h2⟩ e = undirTriMatrix G t e := by
          simp [PlanarTriangleSystem.incidenceMatrix, undirTriMatrix, hmem₂]
        rw [hmeq]
        have hnn : 0 ≤ undirTriMatrix G t e := by dsimp only [undirTriMatrix]; split_ifs <;> norm_num
        have hxle : (x₂ e : ℤ) ≤ (xSum e : ℤ) := by dsimp only [xSum]; omega
        exact mul_le_mul_of_nonneg_left hxle hnn
      exact hcov2.trans hle
  have htau_le_sum : tauInt (undirTriMatrix G) c (fun _ => 1) ≤
      ∑ e : UndirEdge G, c e * x₁ e + ∑ e : UndirEdge G, c e * x₂ e := by
    have hcost : ∑ e : UndirEdge G, c e * xSum e =
        ∑ e : UndirEdge G, c e * x₁ e + ∑ e : UndirEdge G, c e * x₂ e := by
      dsimp only [xSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [← hcost]
    exact Nat.sInf_le ⟨xSum, hxSum_cov, rfl⟩
  -- Both `y₁` and `y₂` lift to valid undirected triangle packings of `G`.
  have hbdd_G : BddAbove {v : ℕ | ∃ y : UndirTriangle G → ℕ,
      IsIntPacking (undirTriMatrix G) c y ∧ ∑ t : UndirTriangle G, 1 * y t = v} := by
    refine ⟨∑ e : UndirEdge G, c e * xSum e, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := weak_packing_covering_le (isFracCover_of_isIntCover hxSum_cov)
      (isFracPacking_of_isIntPacking hy)
    have h2 : ((∑ t : UndirTriangle G, 1 * y t : ℕ) : ℝ) ≤
        ((∑ e : UndirEdge G, c e * xSum e : ℕ) : ℝ) := by simpa using h1
    exact_mod_cast h2
  have hnu1_le : ∑ t, 1 * y₁ t ≤ nuInt (undirTriMatrix G) c (fun _ => 1) := by
    let y₁' : UndirTriangle G → ℕ := fun t => if h : IsDirTriUnder χ tourI52 t then y₁ ⟨t, h⟩ else 0
    have hy₁'_pak : IsIntPacking (undirTriMatrix G) c y₁' := by
      intro e
      have hsum : ∑ t : UndirTriangle G, undirTriMatrix G t e * (y₁' t : ℤ) =
          ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52 t},
            sys₁.incidenceMatrix t e * (y₁ t : ℤ) := by
        have h1 : ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52 t},
              sys₁.incidenceMatrix t e * (y₁ t : ℤ) =
            ∑ t ∈ (Finset.univ : Finset {t : UndirTriangle G // IsDirTriUnder χ tourI52 t}).image Subtype.val,
              undirTriMatrix G t e * (y₁' t : ℤ) := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hmeq : sys₁.incidenceMatrix t e = undirTriMatrix G t.1 e := by
            dsimp only [PlanarTriangleSystem.incidenceMatrix, undirTriMatrix]
            by_cases h : e.1 ⊆ t.1.1 <;> simp [h, hmem₁ t e]
          have hyeq : y₁' t.1 = y₁ t := by
            dsimp only [y₁']
            split_ifs with h
            · rfl
            · exact False.elim (h t.2)
          rw [hmeq, hyeq]
        rw [h1]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
        dsimp only [y₁']
        split_ifs with h
        · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩)
        · simp
      rw [hsum]
      exact hy₁ e
    have hval_eq : ∑ t : UndirTriangle G, 1 * y₁' t = ∑ t, 1 * y₁ t := by
      have h1 : ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52 t}, 1 * y₁ t =
          ∑ t ∈ (Finset.univ : Finset {t : UndirTriangle G // IsDirTriUnder χ tourI52 t}).image Subtype.val,
            1 * y₁' t := by
        rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hyeq : y₁' t.1 = y₁ t := by
          dsimp only [y₁']
          split_ifs with h
          · rfl
          · exact False.elim (h t.2)
        rw [hyeq]
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
      dsimp only [y₁']
      split_ifs with h
      · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩)
      · simp
    rw [← hval_eq]
    exact le_csSup hbdd_G ⟨y₁', hy₁'_pak, rfl⟩
  have hnu2_le : ∑ t, 1 * y₂ t ≤ nuInt (undirTriMatrix G) c (fun _ => 1) := by
    let y₂' : UndirTriangle G → ℕ := fun t => if h : IsDirTriUnder χ tourI52Sigma t then y₂ ⟨t, h⟩ else 0
    have hy₂'_pak : IsIntPacking (undirTriMatrix G) c y₂' := by
      intro e
      have hsum : ∑ t : UndirTriangle G, undirTriMatrix G t e * (y₂' t : ℤ) =
          ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t},
            sys₂.incidenceMatrix t e * (y₂ t : ℤ) := by
        have h1 : ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t},
              sys₂.incidenceMatrix t e * (y₂ t : ℤ) =
            ∑ t ∈ (Finset.univ : Finset {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t}).image Subtype.val,
              undirTriMatrix G t e * (y₂' t : ℤ) := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hmeq : sys₂.incidenceMatrix t e = undirTriMatrix G t.1 e := by
            dsimp only [PlanarTriangleSystem.incidenceMatrix, undirTriMatrix]
            by_cases h : e.1 ⊆ t.1.1 <;> simp [h, hmem₂ t e]
          have hyeq : y₂' t.1 = y₂ t := by
            dsimp only [y₂']
            split_ifs with h
            · rfl
            · exact False.elim (h t.2)
          rw [hmeq, hyeq]
        rw [h1]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
        dsimp only [y₂']
        split_ifs with h
        · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩)
        · simp
      rw [hsum]
      exact hy₂ e
    have hval_eq : ∑ t : UndirTriangle G, 1 * y₂' t = ∑ t, 1 * y₂ t := by
      have h1 : ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t}, 1 * y₂ t =
          ∑ t ∈ (Finset.univ : Finset {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t}).image Subtype.val,
            1 * y₂' t := by
        rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hyeq : y₂' t.1 = y₂ t := by
          dsimp only [y₂']
          split_ifs with h
          · rfl
          · exact False.elim (h t.2)
        rw [hyeq]
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
      dsimp only [y₂']
      split_ifs with h
      · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩)
      · simp
    rw [← hval_eq]
    exact le_csSup hbdd_G ⟨y₂', hy₂'_pak, rfl⟩
  have hnu1_eq : nuInt sys₁.incidenceMatrix c (fun _ => 1) = ∑ t, 1 * y₁ t := by
    have hbdd1 : BddAbove {v : ℕ | ∃ y, IsIntPacking sys₁.incidenceMatrix c y ∧ ∑ t, 1 * y t = v} := by
      refine ⟨∑ e, c e * x₁ e, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h := weak_packing_covering_le (isFracCover_of_isIntCover hx₁) (isFracPacking_of_isIntPacking hy)
      have h' : ((∑ t, 1 * y t : ℕ) : ℝ) ≤ ((∑ e, c e * x₁ e : ℕ) : ℝ) := by simpa using h
      exact_mod_cast h'
    apply le_antisymm
    · refine csSup_le ⟨_, y₁, hy₁, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h := weak_packing_covering_le (isFracCover_of_isIntCover hx₁) (isFracPacking_of_isIntPacking hy)
      have h' : ((∑ t, 1 * y t : ℕ) : ℝ) ≤ ((∑ e, c e * x₁ e : ℕ) : ℝ) := by simpa using h
      have hnat : ∑ t, 1 * y t ≤ ∑ e, c e * x₁ e := by exact_mod_cast h'
      exact hnat.trans (le_of_eq heq₁)
    · exact le_csSup hbdd1 ⟨y₁, hy₁, rfl⟩
  have hnu2_eq : nuInt sys₂.incidenceMatrix c (fun _ => 1) = ∑ t, 1 * y₂ t := by
    have hbdd2 : BddAbove {v : ℕ | ∃ y, IsIntPacking sys₂.incidenceMatrix c y ∧ ∑ t, 1 * y t = v} := by
      refine ⟨∑ e, c e * x₂ e, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h := weak_packing_covering_le (isFracCover_of_isIntCover hx₂) (isFracPacking_of_isIntPacking hy)
      have h' : ((∑ t, 1 * y t : ℕ) : ℝ) ≤ ((∑ e, c e * x₂ e : ℕ) : ℝ) := by simpa using h
      exact_mod_cast h'
    apply le_antisymm
    · refine csSup_le ⟨_, y₂, hy₂, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h := weak_packing_covering_le (isFracCover_of_isIntCover hx₂) (isFracPacking_of_isIntPacking hy)
      have h' : ((∑ t, 1 * y t : ℕ) : ℝ) ≤ ((∑ e, c e * x₂ e : ℕ) : ℝ) := by simpa using h
      have hnat : ∑ t, 1 * y t ≤ ∑ e, c e * x₂ e := by exact_mod_cast h'
      exact hnat.trans (le_of_eq heq₂)
    · exact le_csSup hbdd2 ⟨y₂, hy₂, rfl⟩
  have _ := htau1; have _ := hlp1; have _ := hnu1
  have _ := htau2; have _ := hlp2; have _ := hnu2
  omega

/-- **Full Zero-4CT Weighted Undirected Planar Tuza Theorem (`Neon #11 Thm 3.4`):**
Combines `kempe_five_color` + `k5_triple_two_orientation_partition` +
`planar_oriented_c3_totally_unimodular` directly on any `PlanarKempeGraph` whose pulled-back
orientations support `PlanarTriangleSystem`s! -/
theorem zero_4ct_weighted_planar_tuza {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hKempe : PlanarKempeGraph G)
    (hPlanarPullback : ∀ (χ : V → Fin 5), (∀ u v : V, G.Adj u v → χ u ≠ χ v) →
      (∃ sys₁ : PlanarTriangleSystem {t : UndirTriangle G // IsDirTriUnder χ tourI52 t} (UndirEdge G),
        ∀ t e, sys₁.mem t e ↔ e.1 ⊆ t.1.1) ∧
      (∃ sys₂ : PlanarTriangleSystem {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t} (UndirEdge G),
        ∀ t e, sys₂.mem t e ↔ e.1 ⊆ t.1.1))
    (c : UndirEdge G → ℕ) :
    tauInt (undirTriMatrix G) c (fun _ => 1) ≤ 2 * nuInt (undirTriMatrix G) c (fun _ => 1) := by
  obtain ⟨χ, hχ⟩ := kempe_five_color hKempe
  obtain ⟨⟨sys₁, hmem₁⟩, ⟨sys₂, hmem₂⟩⟩ := hPlanarPullback χ hχ
  have h := zero_4ct_weighted_planar_tuza_of_five_coloring χ hχ sys₁ sys₂ hmem₁ hmem₂ c
  omega

end Zero4CTPlanarTuza

/-! ## Section 4: Unified Sharp Piecewise-Linear `φ`-Rounding (`Neon #11 Thm 3.3`) -/

section UnifiedPhiRounding

/-- The sharp piecewise-linear rounding function (`Neon #11 Eq. (3.4)`):
`φ(x) = (3/2)x` on `[0, 1/3]`, `3x - 1/2` on `[1/3, 1/2]`, and `1` on `[1/2, ∞)`. -/
noncomputable def phi (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then (3 / 2 : ℝ) * x
  else if x ≤ 1 / 2 then 3 * x - 1 / 2
  else 1

lemma phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi; split_ifs <;> linarith

lemma phi_le_one {x : ℝ} : phi x ≤ 1 := by
  unfold phi; split_ifs <;> linarith

lemma phi_le_two_mul {x : ℝ} (hx : 0 ≤ x) : phi x ≤ 2 * x := by
  unfold phi; split_ifs <;> linarith

lemma phi_eq_three_halves {x : ℝ} (hx : x ≤ 1 / 3) : phi x = (3 / 2 : ℝ) * x := by
  unfold phi; simp only [hx, ite_true]

lemma phi_eq_half_avg {x : ℝ} (_hx : 0 ≤ x) :
    (1 / 2 : ℝ) * min (3 * x) 1 + (1 / 2 : ℝ) * max 0 (min (6 * x - 2) 1) = phi x := by
  unfold phi
  by_cases h1 : x ≤ 1 / 3
  · simp only [h1, ite_true, min_eq_left (by linarith : 3 * x ≤ 1),
      min_eq_left (by linarith : 6 * x - 2 ≤ 1), max_eq_left (by linarith : 6 * x - 2 ≤ 0)]
    ring
  · simp only [h1, ite_false]
    by_cases h2 : x ≤ 1 / 2
    · simp only [h2, ite_true, min_eq_right (by linarith : 1 ≤ 3 * x),
        min_eq_left (by linarith : 6 * x - 2 ≤ 1), max_eq_right (by linarith : 0 ≤ 6 * x - 2)]
      ring
    · simp only [h2, ite_false, min_eq_right (by linarith : 1 ≤ 3 * x),
        min_eq_right (by linarith : 1 ≤ 6 * x - 2), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      ring

/-- Midpoint grid `t_k = 1/3 + (k + 1/2) / (6 N) ∈ (1/3, 1/2)`. -/
private noncomputable def tGrid (N : ℕ) (k : Fin N) : ℝ :=
  1 / 3 + ((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ))

private lemma tGrid_gt_third {N : ℕ} (hN : 0 < N) (k : Fin N) : (1 / 3 : ℝ) < tGrid N k := by
  dsimp only [tGrid]
  have hpos : (0 : ℝ) < ((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ)) := by positivity
  linarith

private lemma tGrid_lt_half {N : ℕ} (hN : 0 < N) (k : Fin N) : tGrid N k < (1 / 2 : ℝ) := by
  dsimp only [tGrid]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_le : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
  have h1 : ((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ)) < 1 / 6 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma card_filter_tGrid_lt {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ((Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card : ℝ) ≤
      (N : ℝ) * max 0 (min (6 * x - 2) 1) + 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases h1 : 6 * x - 2 ≤ 0
  · have hemp : Finset.univ.filter (fun k : Fin N => tGrid N k < x) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      linarith [tGrid_gt_third hN k]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hnn : 0 ≤ max (0 : ℝ) (min (6 * x - 2) 1) := le_max_left _ _
    nlinarith
  · by_cases h2 : 1 ≤ 6 * x - 2
    · have hmax : max (0 : ℝ) (min (6 * x - 2) 1) = 1 := by
        rw [min_eq_right h2]; norm_num
      rw [hmax, mul_one]
      have hle : (Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card ≤ N := by
        calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
          _ = N := by simp
      have hleR : ((Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hpos : 0 < 6 * x - 2 := not_le.mp h1
      have hlt1 : 6 * x - 2 < 1 := not_le.mp h2
      have hmax : max (0 : ℝ) (min (6 * x - 2) 1) = 6 * x - 2 := by
        rw [min_eq_left (le_of_lt hlt1), max_eq_right (le_of_lt hpos)]
      rw [hmax]
      let M : ℕ := Nat.ceil ((N : ℝ) * (6 * x - 2))
      have hsub : (Finset.univ.filter (fun k : Fin N => tGrid N k < x)).image Fin.val ⊆
          Finset.range M := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        have hlt := (Finset.mem_filter.mp hk).2
        dsimp only [tGrid] at hlt
        have hkR : (k.val : ℝ) < (N : ℝ) * (6 * x - 2) := by
          have hdiv : ((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ)) < x - 1 / 3 := by linarith
          have hmul := (div_lt_iff₀ (by linarith : (0 : ℝ) < 6 * (N : ℝ))).mp hdiv
          linarith
        exact Finset.mem_range.mpr (by
          have : (k.val : ℝ) < (M : ℝ) := lt_of_lt_of_le hkR (Nat.le_ceil _)
          exact_mod_cast this)
      have hcard_le : (Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card ≤ M := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (by simp)
      have hcardR : ((Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hcard_le
      have hceil : (M : ℝ) < (N : ℝ) * (6 * x - 2) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hN_pos) (le_of_lt hpos))
      linarith

private lemma card_filter_one_sub_two_tGrid_le {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card : ℝ) ≤
      (N : ℝ) * min (3 * x) 1 + 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases h1 : 1 ≤ 3 * x
  · rw [min_eq_right h1, mul_one]
    have hle : (Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card ≤ N := by
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
        _ = N := by simp
    have hleR : ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hle
    linarith
  · have hlt1 : 3 * x < 1 := not_le.mp h1
    rw [min_eq_left (le_of_lt hlt1)]
    let M : ℕ := Nat.ceil ((N : ℝ) * (3 * x))
    have hsub : (Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).image
        (fun k : Fin N => (Fin.rev k).val) ⊆ Finset.range M := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have hle := (Finset.mem_filter.mp hk).2
      dsimp only [tGrid] at hle
      have hrev : ((Fin.rev k).val : ℝ) = (N : ℝ) - 1 - (k.val : ℝ) := by
        have h1' : (Fin.rev k).val = N - (k.val + 1) := rfl
        have h2' : k.val + 1 ≤ N := k.isLt
        rw [h1', Nat.cast_sub h2', Nat.cast_add, Nat.cast_one]
        ring
      have hbound : ((Fin.rev k).val : ℝ) + 1 / 2 ≤ (N : ℝ) * (3 * x) := by
        have hdiv : 1 / 3 - x ≤ 2 * (((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ))) := by linarith
        have hmul : (1 / 3 - x) * (3 * (N : ℝ)) ≤ (k.val : ℝ) + 1 / 2 := by
          have : 2 * (((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ))) = ((k.val : ℝ) + 1 / 2) / (3 * (N : ℝ)) := by
            ring
          rw [this, le_div_iff₀ (by linarith : (0 : ℝ) < 3 * (N : ℝ))] at hdiv
          exact hdiv
        linarith
      exact Finset.mem_range.mpr (by
        have : ((Fin.rev k).val : ℝ) < (M : ℝ) :=
          lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
        exact_mod_cast this)
    have hinj : Function.Injective (fun k : Fin N => (Fin.rev k).val) :=
      Fin.val_injective.comp Fin.rev_injective
    have hcard_le : (Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card ≤ M := by
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcardR : ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hcard_le
    have hceil : (M : ℝ) < (N : ℝ) * (3 * x) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hN_pos) (by linarith))
    linarith

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp),
      Finset.filter_union_filter_not_eq]

private lemma card_perm_lt_eq_half {V : Type*} [Fintype V] [DecidableEq V]
    (e : V ≃ Fin (Fintype.card V)) {u v : V} (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun π : Equiv.Perm V => e (π u) < e (π v))).card =
      Fintype.card (Equiv.Perm V) := by
  let A := Finset.univ.filter (fun π : Equiv.Perm V => e (π u) < e (π v))
  let B := Finset.univ.filter (fun π : Equiv.Perm V => ¬ e (π u) < e (π v))
  have hsum : A.card + B.card = Fintype.card (Equiv.Perm V) := by
    rw [card_filter_add_not, Finset.card_univ]
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun π _ => π * Equiv.swap u v) (fun π hπ => ?_) (fun π₁ _ π₂ _ h => ?_) (fun π hπ => ?_)
    · have hlt := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt.mpr (le_of_lt hlt)
    · exact mul_right_cancel h
    · refine ⟨π * Equiv.swap u v, ?_, by simp⟩
      have hnot := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hne : e (π u) ≠ e (π v) := fun heq => huv (π.injective (e.injective heq))
      exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  dsimp only [A, B] at hsum hAB
  omega

private lemma card_bool_eq_eq_half {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun χ : V → Bool => χ u = χ v)).card =
      Fintype.card (V → Bool) := by
  let A := Finset.univ.filter (fun χ : V → Bool => χ u = χ v)
  let B := Finset.univ.filter (fun χ : V → Bool => ¬ χ u = χ v)
  have hsum : A.card + B.card = Fintype.card (V → Bool) := by
    rw [card_filter_add_not, Finset.card_univ]
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun χ _ => Function.update χ u (!χ u))
      (fun χ hχ => ?_) (fun χ₁ _ χ₂ _ h => ?_) (fun χ hχ => ?_)
    · have heq := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Function.update_self, Function.update_of_ne huv.symm, heq]
      cases χ v <;> decide
    · funext w
      by_cases hw : w = u
      · subst hw
        have h1 := congrFun h w
        simp only [Function.update_self] at h1
        cases hc1 : χ₁ w <;> cases hc2 : χ₂ w <;> simp [hc1, hc2] at h1 ⊢
      · have h1 := congrFun h w
        simpa [Function.update_of_ne hw] using h1
    · refine ⟨Function.update χ u (!χ u), ?_, ?_⟩
      · have hne := (Finset.mem_filter.mp hχ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Function.update_self, Function.update_of_ne huv.symm]
        cases hcu : χ u <;> cases hcv : χ v <;> simp [hcu, hcv] at hne ⊢
      · funext w
        by_cases hw : w = u
        · subst hw; simp
        · simp [Function.update_of_ne hw]
  dsimp only [A, B] at hsum hAB
  omega

/-- **Unified Oriented `C₃` Piecewise-Linear `φ`-Rounding Theorem (`Neon #11 Thm 3.3(2)`):**
For ANY finite loopless oriented graph `adj : V → V → Prop` (`∀ v, ¬ adj v v`), nonnegative
integer arc costs `c`, and fractional directed-triangle cover `x ≥ 0` (`x(u,v) + x(v,w) + x(w,u) ≥ 1`
on every directed 3-cycle), there exists an integral directed-triangle arc cover `F` with cost
`c(F) ≤ ⌊∑_a c(a) φ(x(a))⌋ ≤ 2 ∑_a c(a) x(a)`! -/
theorem oriented_phi_rounding {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hloopless : ∀ v : V, ¬ adj v v)
    (c : {a : V × V // adj a.1 a.2} → ℕ)
    (x : {a : V × V // adj a.1 a.2} → ℝ)
    (hx_nn : ∀ a, 0 ≤ x a)
    (hx_cov : ∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
      1 ≤ x ⟨(u, v), huv⟩ + x ⟨(v, w), hvw⟩ + x ⟨(w, u), hwu⟩) :
    ∃ F : Finset {a : V × V // adj a.1 a.2},
      (∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
        ⟨(u, v), huv⟩ ∈ F ∨ ⟨(v, w), hvw⟩ ∈ F ∨ ⟨(w, u), hwu⟩ ∈ F) ∧
      ((∑ a ∈ F, c a : ℕ) : ℤ) ≤ ⌊∑ a, (c a : ℝ) * phi (x a)⌋ := by
  let Arc := {a : V × V // adj a.1 a.2}
  let e := Fintype.equivFin V
  -- Define `IsHit F` and minimum cover cost `τ : ℕ`.
  let IsHit (F : Finset Arc) : Prop :=
    ∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
      ⟨(u, v), huv⟩ ∈ F ∨ ⟨(v, w), hvw⟩ ∈ F ∨ ⟨(w, u), hwu⟩ ∈ F
  have hall_hit : IsHit Finset.univ := fun _ _ _ _ _ _ => Or.inl (Finset.mem_univ _)
  let hitFinsets : Finset (Finset Arc) := Finset.univ.filter IsHit
  have hhit_ne : hitFinsets.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_hit⟩⟩
  obtain ⟨Fmin, hFmin_mem, hFmin_le⟩ := hitFinsets.exists_min_image (fun F => ∑ a ∈ F, c a) hhit_ne
  refine ⟨Fmin, (Finset.mem_filter.mp hFmin_mem).2, Int.le_floor.mpr ?_⟩
  -- Prove `(∑ a ∈ Fmin, c a : ℝ) ≤ (∑ a, c a * φ(x a)) + (∑ a, c a) / N` for every `N ≥ 1`.
  have hbound_N : ∀ N : ℕ, 0 < N →
      ((∑ a ∈ Fmin, c a : ℕ) : ℝ) ≤
        (∑ a : Arc, (c a : ℝ) * phi (x a)) + (∑ a : Arc, (c a : ℝ)) / (N : ℝ) := by
    intro N hN
    let Fof : Equiv.Perm V → Fin N → Finset Arc := fun π k =>
      Finset.univ.filter fun a =>
        (e (π a.1.1) < e (π a.1.2) ∧ tGrid N k < x a) ∨
        (¬ e (π a.1.1) < e (π a.1.2) ∧ 1 - 2 * tGrid N k ≤ x a)
    have hFof_hit : ∀ π k, IsHit (Fof π k) := by
      intro π k u v w huv hvw hwu
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨h1, h2, h3⟩
      have hnot1 : (e (π u) < e (π v) → x ⟨(u, v), huv⟩ ≤ tGrid N k) ∧
                   (e (π v) ≤ e (π u) → x ⟨(u, v), huv⟩ < 1 - 2 * tGrid N k) := by
        simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt, not_le] at h1
        exact h1
      have hnot2 : (e (π v) < e (π w) → x ⟨(v, w), hvw⟩ ≤ tGrid N k) ∧
                   (e (π w) ≤ e (π v) → x ⟨(v, w), hvw⟩ < 1 - 2 * tGrid N k) := by
        simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt, not_le] at h2
        exact h2
      have hnot3 : (e (π w) < e (π u) → x ⟨(w, u), hwu⟩ ≤ tGrid N k) ∧
                   (e (π u) ≤ e (π w) → x ⟨(w, u), hwu⟩ < 1 - 2 * tGrid N k) := by
        simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt, not_le] at h3
        exact h3
      have ht := tGrid_gt_third hN k
      have hcov := hx_cov u v w huv hvw hwu
      by_cases f1 : e (π u) < e (π v) <;> by_cases f2 : e (π v) < e (π w) <;> by_cases f3 : e (π w) < e (π u)
      · exact absurd (lt_trans (lt_trans f1 f2) f3) (lt_irrefl _)
      · linarith [hnot1.1 f1, hnot2.1 f2, hnot3.2 (not_lt.mp f3)]
      · linarith [hnot1.1 f1, hnot2.2 (not_lt.mp f2), hnot3.1 f3]
      · linarith [hnot1.1 f1, hnot2.2 (not_lt.mp f2), hnot3.2 (not_lt.mp f3)]
      · linarith [hnot1.2 (not_lt.mp f1), hnot2.1 f2, hnot3.1 f3]
      · linarith [hnot1.2 (not_lt.mp f1), hnot2.1 f2, hnot3.2 (not_lt.mp f3)]
      · linarith [hnot1.2 (not_lt.mp f1), hnot2.2 (not_lt.mp f2), hnot3.1 f3]
      · have huv_ne : u ≠ v := fun h => hloopless u (h ▸ huv)
        have hvw_ne : v ≠ w := fun h => hloopless v (h ▸ hvw)
        have hwu_ne : w ≠ u := fun h => hloopless w (h ▸ hwu)
        have g1 : e (π v) < e (π u) := lt_of_le_of_ne (not_lt.mp f1)
          (fun h => huv_ne (π.injective (e.injective h.symm)))
        have g2 : e (π w) < e (π v) := lt_of_le_of_ne (not_lt.mp f2)
          (fun h => hvw_ne (π.injective (e.injective h.symm)))
        have g3 : e (π u) < e (π w) := lt_of_le_of_ne (not_lt.mp f3)
          (fun h => hwu_ne (π.injective (e.injective h.symm)))
        exact absurd (lt_trans (lt_trans g3 g2) g1) (lt_irrefl _)
    -- Average cost over `Equiv.Perm V × Fin N`.
    let Pcard : ℝ := (Fintype.card (Equiv.Perm V) : ℝ)
    have hPpos : 0 < Pcard := Nat.cast_pos.mpr Fintype.card_pos
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmin_sum : Pcard * (N : ℝ) * ((∑ a ∈ Fmin, c a : ℕ) : ℝ) ≤
        ∑ π : Equiv.Perm V, ∑ k : Fin N, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) := by
      calc Pcard * (N : ℝ) * ((∑ a ∈ Fmin, c a : ℕ) : ℝ)
          = ∑ _π : Equiv.Perm V, ∑ _k : Fin N, ((∑ a ∈ Fmin, c a : ℕ) : ℝ) := by
              simp [Pcard, mul_assoc]
        _ ≤ ∑ π : Equiv.Perm V, ∑ k : Fin N, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k _ => ?_
              exact_mod_cast hFmin_le (Fof π k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFof_hit π k⟩)
    -- Swap sums and bound each arc `a` individually!
    have hswap_bound :
        ∑ π : Equiv.Perm V, ∑ k : Fin N, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) ≤
          ∑ a : Arc, (c a : ℝ) * (Pcard * ((N : ℝ) * phi (x a) + 1)) := by
      have hrew : ∑ π : Equiv.Perm V, ∑ k : Fin N, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) =
          ∑ a : Arc, (c a : ℝ) *
            ∑ π : Equiv.Perm V, ∑ k : Fin N, (if a ∈ Fof π k then (1 : ℝ) else 0) := by
        have h1 : ∀ π k, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) =
            ∑ a : Arc, (c a : ℝ) * (if a ∈ Fof π k then (1 : ℝ) else 0) := by
          intro π k
          simp only [Nat.cast_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
        simp_rw [h1]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => by rw [Finset.mul_sum]
      rw [hrew]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hne : a.1.1 ≠ a.1.2 := fun h => hloopless a.1.1 (h ▸ a.2)
      have hhalf := card_perm_lt_eq_half e hne
      have hhalfR : ((Finset.univ.filter (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2))).card : ℝ) =
          Pcard / 2 := by
        have hcast : (2 : ℝ) * ((Finset.univ.filter (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2))).card : ℝ) =
            (Fintype.card (Equiv.Perm V) : ℝ) := by exact_mod_cast hhalf
        dsimp only [Pcard]; linarith
      have hhalfNegR : ((Finset.univ.filter (fun π : Equiv.Perm V => ¬ e (π a.1.1) < e (π a.1.2))).card : ℝ) =
          Pcard / 2 := by
        have htot := card_filter_add_not (Finset.univ : Finset (Equiv.Perm V))
          (fun π => e (π a.1.1) < e (π a.1.2))
        have htotR : ((Finset.univ.filter (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2))).card : ℝ) +
            ((Finset.univ.filter (fun π : Equiv.Perm V => ¬ e (π a.1.1) < e (π a.1.2))).card : ℝ) =
            (Fintype.card (Equiv.Perm V) : ℝ) := by
          have : _ = Fintype.card (Equiv.Perm V) := htot.trans Finset.card_univ
          exact_mod_cast this
        dsimp only [Pcard] at hhalfR ⊢; linarith
      -- Split the sum over `π` into forward and backward permutations.
      have hsplit_π :
          ∑ π : Equiv.Perm V, ∑ k : Fin N, (if a ∈ Fof π k then (1 : ℝ) else 0) =
            (Pcard / 2) * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x a)).card : ℝ) +
            (Pcard / 2) * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x a)).card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2))]
        congr 1
        · have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2)),
              ∑ k : Fin N, (if a ∈ Fof π k then (1 : ℝ) else 0) =
                ((Finset.univ.filter (fun k : Fin N => tGrid N k < x a)).card : ℝ) := by
            intro π hπ
            have hf := (Finset.mem_filter.mp hπ).2
            simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, hf, not_true_eq_false,
              false_and, or_false, true_and]
            simp
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hhalfR]
        · have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm V => ¬ e (π a.1.1) < e (π a.1.2)),
              ∑ k : Fin N, (if a ∈ Fof π k then (1 : ℝ) else 0) =
                ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x a)).card : ℝ) := by
            intro π hπ
            have hf := (Finset.mem_filter.mp hπ).2
            simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, hf, false_and,
              not_false_eq_true, true_and, false_or]
            simp
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hhalfNegR]
      rw [hsplit_π]
      have h1 := card_filter_tGrid_lt hN (x a)
      have h2 := card_filter_one_sub_two_tGrid_le hN (hx_nn a)
      have hphi := phi_eq_half_avg (hx_nn a)
      have hPnn : 0 ≤ Pcard / 2 := by linarith
      calc Pcard / 2 * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x a)).card : ℝ) +
           Pcard / 2 * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x a)).card : ℝ)
          ≤ Pcard / 2 * ((N : ℝ) * max 0 (min (6 * x a - 2) 1) + 1) +
            Pcard / 2 * ((N : ℝ) * min (3 * x a) 1 + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hPnn) (mul_le_mul_of_nonneg_left h2 hPnn)
        _ = Pcard * ((N : ℝ) * ((1 / 2 : ℝ) * min (3 * x a) 1 + (1 / 2 : ℝ) * max 0 (min (6 * x a - 2) 1)) + 1) := by ring
        _ = Pcard * ((N : ℝ) * phi (x a) + 1) := by rw [hphi]
    have hcomb : Pcard * (N : ℝ) * ((∑ a ∈ Fmin, c a : ℕ) : ℝ) ≤
        Pcard * (N : ℝ) * ((∑ a : Arc, (c a : ℝ) * phi (x a)) + (∑ a : Arc, (c a : ℝ)) / (N : ℝ)) := by
      have hrhs : ∑ a : Arc, (c a : ℝ) * (Pcard * ((N : ℝ) * phi (x a) + 1)) =
          Pcard * (N : ℝ) * ((∑ a : Arc, (c a : ℝ) * phi (x a)) + (∑ a : Arc, (c a : ℝ)) / (N : ℝ)) := by
        have hdiv_cancel : Pcard * (N : ℝ) * ((∑ a : Arc, (c a : ℝ)) / (N : ℝ)) =
            Pcard * ∑ a : Arc, (c a : ℝ) := by
          field_simp [ne_of_gt hNpos]
        rw [mul_add, hdiv_cancel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      linarith
    exact le_of_mul_le_mul_left hcomb (mul_pos hPpos hNpos)
  -- Letting `N → ∞` eliminates the `(∑ c a) / N` slack!
  by_contra hlt
  have hgap : 0 < ((∑ a ∈ Fmin, c a : ℕ) : ℝ) - ∑ a : Arc, (c a : ℝ) * phi (x a) := by
    have : (∑ a : Arc, (c a : ℝ) * phi (x a)) < ((∑ a ∈ Fmin, c a : ℕ) : ℝ) := not_le.mp hlt
    linarith
  let Ctot : ℝ := ∑ a : Arc, (c a : ℝ)
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun a _ => Nat.cast_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (Ctot / (((∑ a ∈ Fmin, c a : ℕ) : ℝ) - ∑ a : Arc, (c a : ℝ) * phi (x a)))
  have hN1 : 0 < N + 1 := Nat.succ_pos N
  have hN1_gt : Ctot / (((∑ a ∈ Fmin, c a : ℕ) : ℝ) - ∑ a : Arc, (c a : ℝ) * phi (x a)) < (N + 1 : ℝ) := by
    linarith
  have hdiv_lt : Ctot / ((N + 1 : ℕ) : ℝ) < ((∑ a ∈ Fmin, c a : ℕ) : ℝ) - ∑ a : Arc, (c a : ℝ) * phi (x a) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
    have hmul := (div_lt_iff₀ hgap).mp hN1_gt
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    linarith
  have hstep := hbound_N (N + 1) hN1
  dsimp only [Ctot] at hdiv_lt
  linarith

/-- **Oriented `φ`-Rounding Corollaries (`≤ 2 τ*` universally, and `≤ ⌊(3/2) τ*⌋` when `x ≤ 1/3`):** -/
theorem oriented_phi_rounding_corollaries {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hloopless : ∀ v : V, ¬ adj v v)
    (c : {a : V × V // adj a.1 a.2} → ℕ)
    (x : {a : V × V // adj a.1 a.2} → ℝ)
    (hx_nn : ∀ a, 0 ≤ x a)
    (hx_cov : ∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
      1 ≤ x ⟨(u, v), huv⟩ + x ⟨(v, w), hvw⟩ + x ⟨(w, u), hwu⟩) :
    ∃ F : Finset {a : V × V // adj a.1 a.2},
      (∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
        ⟨(u, v), huv⟩ ∈ F ∨ ⟨(v, w), hvw⟩ ∈ F ∨ ⟨(w, u), hwu⟩ ∈ F) ∧
      ((∑ a ∈ F, c a : ℕ) : ℝ) ≤ 2 * ∑ a, (c a : ℝ) * x a ∧
      ((∀ a, x a ≤ 1 / 3) → ((∑ a ∈ F, c a : ℕ) : ℤ) ≤ ⌊(3 / 2 : ℝ) * ∑ a, (c a : ℝ) * x a⌋) := by
  obtain ⟨F, hF_hit, hF_phi⟩ := oriented_phi_rounding adj hloopless c x hx_nn hx_cov
  refine ⟨F, hF_hit, ?_, ?_⟩
  · have h1 : ((∑ a ∈ F, c a : ℕ) : ℝ) ≤ ∑ a, (c a : ℝ) * phi (x a) := by
      have := Int.le_floor.mp hF_phi
      exact_mod_cast this
    calc ((∑ a ∈ F, c a : ℕ) : ℝ)
        ≤ ∑ a, (c a : ℝ) * phi (x a) := h1
      _ ≤ ∑ a, (c a : ℝ) * (2 * x a) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (phi_le_two_mul (hx_nn a)) (Nat.cast_nonneg _)
      _ = 2 * ∑ a, (c a : ℝ) * x a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  · intro hle
    have heq : ∑ a, (c a : ℝ) * phi (x a) = (3 / 2 : ℝ) * ∑ a, (c a : ℝ) * x a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [phi_eq_three_halves (hle a)]; ring
    rwa [heq] at hF_phi

/-- Every undirected triangle `t` has exactly three distinct edges `{a, b}`, `{a, d}`, `{b, d}`. -/
private lemma undirTriangle_three_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : UndirTriangle G) :
    ∃ (a b d : V) (eab ead ebd : UndirEdge G),
      eab.1 = {a, b} ∧ ead.1 = {a, d} ∧ ebd.1 = {b, d} ∧
      eab ≠ ead ∧ eab ≠ ebd ∧ ead ≠ ebd ∧
      eab.1 ⊆ t.1 ∧ ead.1 ⊆ t.1 ∧ ebd.1 ⊆ t.1 ∧
      Finset.univ.filter (fun e : UndirEdge G => e.1 ⊆ t.1) = {eab, ead, ebd} := by
  obtain ⟨a, b, d, hab, had, hbd, hteq⟩ := Finset.card_eq_three.mp t.2.1
  have hsub_ab : ({a, b} : Finset V) ⊆ t.1 := by
    intro z hz; rw [hteq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  have hsub_ad : ({a, d} : Finset V) ⊆ t.1 := by
    intro z hz; rw [hteq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
  have hsub_bd : ({b, d} : Finset V) ⊆ t.1 := by
    intro z hz; rw [hteq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  let eab : UndirEdge G := ⟨{a, b}, Finset.card_pair hab,
    fun u hu v hv huv => t.2.2 u (hsub_ab hu) v (hsub_ab hv) huv⟩
  let ead : UndirEdge G := ⟨{a, d}, Finset.card_pair had,
    fun u hu v hv huv => t.2.2 u (hsub_ad hu) v (hsub_ad hv) huv⟩
  let ebd : UndirEdge G := ⟨{b, d}, Finset.card_pair hbd,
    fun u hu v hv huv => t.2.2 u (hsub_bd hu) v (hsub_bd hv) huv⟩
  have hne1 : eab ≠ ead := fun h => by
    have hv : ({a, b} : Finset V) = {a, d} := congrArg Subtype.val h
    have hd_in : d ∈ ({a, b} : Finset V) := by rw [hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with h1 | h2
    · exact had h1.symm
    · exact hbd h2.symm
  have hne2 : eab ≠ ebd := fun h => by
    have hv : ({a, b} : Finset V) = {b, d} := congrArg Subtype.val h
    have hd_in : d ∈ ({a, b} : Finset V) := by rw [hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with h1 | h2
    · exact had h1.symm
    · exact hbd h2.symm
  have hne3 : ead ≠ ebd := fun h => by
    have hv : ({a, d} : Finset V) = {b, d} := congrArg Subtype.val h
    have hb_in : b ∈ ({a, d} : Finset V) := by rw [hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
    rcases hb_in with h1 | h2
    · exact hab h1.symm
    · exact hbd h2
  refine ⟨a, b, d, eab, ead, ebd, rfl, rfl, rfl, hne1, hne2, hne3, hsub_ab, hsub_ad, hsub_bd, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hsub
    obtain ⟨u, v, huv, heeq⟩ := Finset.card_eq_two.mp e.2.1
    have hu : u ∈ t.1 := hsub (by rw [heeq]; simp)
    have hv : v ∈ t.1 := hsub (by rw [heeq]; simp)
    rw [hteq] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl (Subtype.ext heeq)
    · exact Or.inr (Or.inl (Subtype.ext heeq))
    · exact Or.inl (Subtype.ext (heeq.trans (Finset.pair_comm u v)))
    · exact absurd rfl huv
    · exact Or.inr (Or.inr (Subtype.ext heeq))
    · exact Or.inr (Or.inl (Subtype.ext (heeq.trans (Finset.pair_comm u v))))
    · exact Or.inr (Or.inr (Subtype.ext (heeq.trans (Finset.pair_comm u v))))
    · exact absurd rfl huv
  · rintro (rfl | rfl | rfl)
    · exact hsub_ab
    · exact hsub_ad
    · exact hsub_bd

/-- Whether an undirected edge `e` is monochromatic under a 2-coloring `χ : V → Bool`. -/
private def undirEdgeMono {V : Type*} {G : SimpleGraph V} (χ : V → Bool) (e : UndirEdge G) : Prop :=
  ∀ u ∈ e.1, ∀ v ∈ e.1, χ u = χ v

private lemma undirEdgeMono_pair_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (χ : V → Bool) (u v : V) (e : UndirEdge G) (he : e.1 = {u, v}) :
    undirEdgeMono χ e ↔ χ u = χ v := by
  constructor
  · intro hm; exact hm u (by rw [he]; simp) v (by rw [he]; simp)
  · intro heq x hx y hy
    rw [he] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [heq]

/-- Thresholded edge set picked by random 2-coloring `χ` and grid threshold `tGrid N k`. -/
private noncomputable def undirPhiSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : UndirEdge G → ℝ) (N : ℕ) (χ : V → Bool) (k : Fin N) :
    Finset (UndirEdge G) :=
  Finset.univ.filter fun e =>
    (undirEdgeMono χ e ∧ 1 - 2 * tGrid N k ≤ x e) ∨
    (¬ undirEdgeMono χ e ∧ tGrid N k < x e)

private lemma undirPhiSet_hits {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : UndirEdge G → ℝ) (N : ℕ) (hN : 0 < N)
    (hx_cov : ∀ t : UndirTriangle G,
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e : UndirEdge G => e.1 ⊆ t.1), x e)
    (χ : V → Bool) (k : Fin N) (t : UndirTriangle G) :
    ∃ e ∈ undirPhiSet G x N χ k, e.1 ⊆ t.1 := by
  obtain ⟨a, b, d, eab, ead, ebd, heab, head, hebd, hne1, hne2, hne3,
    hsub_ab, hsub_ad, hsub_bd, htri_edges⟩ := undirTriangle_three_edges G t
  have hcov := hx_cov t
  rw [htri_edges, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton] at hcov
  by_contra hnone
  push Not at hnone
  have hnot : ∀ e' : UndirEdge G, e'.1 ⊆ t.1 →
      (undirEdgeMono χ e' → x e' < 1 - 2 * tGrid N k) ∧
      (¬ undirEdgeMono χ e' → x e' ≤ tGrid N k) := by
    intro e' hsub
    have hm : e' ∉ undirPhiSet G x N χ k := fun h => hnone e' h hsub
    simp only [undirPhiSet, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_and, not_lt, not_le] at hm
    exact hm
  have hb_ab := hnot eab hsub_ab
  have hb_ad := hnot ead hsub_ad
  have hb_bd := hnot ebd hsub_bd
  have ht := tGrid_gt_third hN k
  have hab_iff := undirEdgeMono_pair_iff χ a b eab heab
  have had_iff := undirEdgeMono_pair_iff χ a d ead head
  have hbd_iff := undirEdgeMono_pair_iff χ b d ebd hebd
  cases hca : χ a <;> cases hcb : χ b <;> cases hcd : χ d
  · linarith [hb_ab.1 (hab_iff.mpr (by rw [hca, hcb])),
      hb_ad.1 (had_iff.mpr (by rw [hca, hcd])), hb_bd.1 (hbd_iff.mpr (by rw [hcb, hcd]))]
  · linarith [hb_ab.1 (hab_iff.mpr (by rw [hca, hcb])),
      hb_ad.2 (fun h => by have := had_iff.mp h; rw [hca, hcd] at this; exact Bool.noConfusion this),
      hb_bd.2 (fun h => by have := hbd_iff.mp h; rw [hcb, hcd] at this; exact Bool.noConfusion this)]
  · linarith [hb_ab.2 (fun h => by have := hab_iff.mp h; rw [hca, hcb] at this; exact Bool.noConfusion this),
      hb_ad.1 (had_iff.mpr (by rw [hca, hcd])),
      hb_bd.2 (fun h => by have := hbd_iff.mp h; rw [hcb, hcd] at this; exact Bool.noConfusion this)]
  · linarith [hb_ab.2 (fun h => by have := hab_iff.mp h; rw [hca, hcb] at this; exact Bool.noConfusion this),
      hb_ad.2 (fun h => by have := had_iff.mp h; rw [hca, hcd] at this; exact Bool.noConfusion this),
      hb_bd.1 (hbd_iff.mpr (by rw [hcb, hcd]))]
  · linarith [hb_ab.2 (fun h => by have := hab_iff.mp h; rw [hca, hcb] at this; exact Bool.noConfusion this),
      hb_ad.2 (fun h => by have := had_iff.mp h; rw [hca, hcd] at this; exact Bool.noConfusion this),
      hb_bd.1 (hbd_iff.mpr (by rw [hcb, hcd]))]
  · linarith [hb_ab.2 (fun h => by have := hab_iff.mp h; rw [hca, hcb] at this; exact Bool.noConfusion this),
      hb_ad.1 (had_iff.mpr (by rw [hca, hcd])),
      hb_bd.2 (fun h => by have := hbd_iff.mp h; rw [hcb, hcd] at this; exact Bool.noConfusion this)]
  · linarith [hb_ab.1 (hab_iff.mpr (by rw [hca, hcb])),
      hb_ad.2 (fun h => by have := had_iff.mp h; rw [hca, hcd] at this; exact Bool.noConfusion this),
      hb_bd.2 (fun h => by have := hbd_iff.mp h; rw [hcb, hcd] at this; exact Bool.noConfusion this)]
  · linarith [hb_ab.1 (hab_iff.mpr (by rw [hca, hcb])),
      hb_ad.1 (had_iff.mpr (by rw [hca, hcd])), hb_bd.1 (hbd_iff.mpr (by rw [hcb, hcd]))]

private lemma undirPhiSet_edge_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : UndirEdge G → ℝ) (N : ℕ) (hN : 0 < N)
    (e : UndirEdge G) (hxe : 0 ≤ x e) :
    ∑ χ : V → Bool, ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) ≤
      (Fintype.card (V → Bool) : ℝ) * ((N : ℝ) * phi (x e) + 1) := by
  let Bcard : ℝ := (Fintype.card (V → Bool) : ℝ)
  obtain ⟨u, v, huv, heeq⟩ := Finset.card_eq_two.mp e.2.1
  have hflt_eq : Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e) =
      Finset.univ.filter (fun χ : V → Bool => χ u = χ v) := by
    ext χ; simp [undirEdgeMono_pair_iff χ u v e heeq]
  have hhalfR : ((Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e)).card : ℝ) = Bcard / 2 := by
    rw [hflt_eq]
    have hcast : (2 : ℝ) * ((Finset.univ.filter (fun χ : V → Bool => χ u = χ v)).card : ℝ) =
        (Fintype.card (V → Bool) : ℝ) := by exact_mod_cast card_bool_eq_eq_half huv
    dsimp only [Bcard]; linarith
  have hhalfNegR : ((Finset.univ.filter (fun χ : V → Bool => ¬ undirEdgeMono χ e)).card : ℝ) = Bcard / 2 := by
    have htot := card_filter_add_not (Finset.univ : Finset (V → Bool)) (fun χ => undirEdgeMono χ e)
    have htotR : ((Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e)).card : ℝ) +
        ((Finset.univ.filter (fun χ : V → Bool => ¬ undirEdgeMono χ e)).card : ℝ) =
        (Fintype.card (V → Bool) : ℝ) := by
      have : _ = Fintype.card (V → Bool) := htot.trans Finset.card_univ
      exact_mod_cast this
    dsimp only [Bcard] at hhalfR ⊢; linarith
  have hpart1 :
      ∑ χ ∈ Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e),
          ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
        (Bcard / 2) * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x e)).card : ℝ) := by
    have hconst : ∀ χ ∈ Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e),
        ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x e)).card : ℝ) := by
      intro χ hχ
      have hm := (Finset.mem_filter.mp hχ).2
      have hite : ∀ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
          if 1 - 2 * tGrid N k ≤ x e then (1 : ℝ) else 0 := fun k => by
        simp only [undirPhiSet, Finset.mem_filter, Finset.mem_univ, true_and, hm,
          not_true_eq_false, false_and, or_false]
      simp_rw [hite]
      simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hhalfR]
  have hpart2 :
      ∑ χ ∈ Finset.univ.filter (fun χ : V → Bool => ¬ undirEdgeMono χ e),
          ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
        (Bcard / 2) * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x e)).card : ℝ) := by
    have hconst : ∀ χ ∈ Finset.univ.filter (fun χ : V → Bool => ¬ undirEdgeMono χ e),
        ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun k : Fin N => tGrid N k < x e)).card : ℝ) := by
      intro χ hχ
      have hm := (Finset.mem_filter.mp hχ).2
      have hite : ∀ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
          if tGrid N k < x e then (1 : ℝ) else 0 := fun k => by
        simp only [undirPhiSet, Finset.mem_filter, Finset.mem_univ, true_and, hm,
          false_and, not_false_eq_true, false_or]
      simp_rw [hite]
      simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hhalfNegR]
  have hsplit :
      ∑ χ : V → Bool, ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
        (Bcard / 2) * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x e)).card : ℝ) +
        (Bcard / 2) * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x e)).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : V → Bool => undirEdgeMono χ e),
      hpart1, hpart2]
  rw [hsplit]
  have h1 := card_filter_tGrid_lt hN (x e)
  have h2 := card_filter_one_sub_two_tGrid_le hN hxe
  have hphi := phi_eq_half_avg hxe
  have hBnn : 0 ≤ Bcard / 2 := by positivity
  calc Bcard / 2 * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x e)).card : ℝ) +
       Bcard / 2 * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x e)).card : ℝ)
      ≤ Bcard / 2 * ((N : ℝ) * min (3 * x e) 1 + 1) +
        Bcard / 2 * ((N : ℝ) * max 0 (min (6 * x e - 2) 1) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hBnn) (mul_le_mul_of_nonneg_left h1 hBnn)
    _ = Bcard * ((N : ℝ) * ((1 / 2 : ℝ) * min (3 * x e) 1 + (1 / 2 : ℝ) * max 0 (min (6 * x e - 2) 1)) + 1) := by ring
    _ = Bcard * ((N : ℝ) * phi (x e) + 1) := by rw [hphi]

/-- **Unified Undirected `K₃` Piecewise-Linear `φ`-Rounding Theorem (`Neon #11 Thm 3.3(2)`):**
For ANY finite simple undirected graph `G`, nonnegative integer edge costs `c`, and fractional
triangle cover `x ≥ 0`, random 2-coloring rounding yields an integral triangle edge cover `F` with
`c(F) ≤ ⌊∑_e c(e) φ(x(e))⌋ ≤ 2 ∑_e c(e) x(e)` (and `c(F) ≤ ⌊(3/2) ∑_e c(e) x(e)⌋` whenever
`x(e) ≤ 1/3` everywhere, strictly sharpening Krivelevich's `2 τ*`!). -/
theorem undirected_phi_rounding {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (c : UndirEdge G → ℕ) (x : UndirEdge G → ℝ)
    (hx_nn : ∀ e, 0 ≤ x e)
    (hx_cov : ∀ t : UndirTriangle G, 1 ≤ ∑ e ∈ Finset.univ.filter (fun e : UndirEdge G => e.1 ⊆ t.1), x e) :
    ∃ F : Finset (UndirEdge G),
      (∀ t : UndirTriangle G, ∃ e ∈ F, e.1 ⊆ t.1) ∧
      ((∑ e ∈ F, c e : ℕ) : ℤ) ≤ ⌊∑ e, (c e : ℝ) * phi (x e)⌋ ∧
      ((∑ e ∈ F, c e : ℕ) : ℝ) ≤ 2 * ∑ e, (c e : ℝ) * x e ∧
      ((∀ e, x e ≤ 1 / 3) → ((∑ e ∈ F, c e : ℕ) : ℤ) ≤ ⌊(3 / 2 : ℝ) * ∑ e, (c e : ℝ) * x e⌋) := by
  let IsHit (F : Finset (UndirEdge G)) : Prop := ∀ t : UndirTriangle G, ∃ e ∈ F, e.1 ⊆ t.1
  have hall_hit : IsHit Finset.univ := fun t => by
    obtain ⟨e, he⟩ := undirTriangle_exists_edge t
    exact ⟨e, Finset.mem_univ e, he⟩
  let hitFinsets : Finset (Finset (UndirEdge G)) := Finset.univ.filter IsHit
  have hhit_ne : hitFinsets.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_hit⟩⟩
  obtain ⟨Fmin, hFmin_mem, hFmin_le⟩ := hitFinsets.exists_min_image (fun F => ∑ e ∈ F, c e) hhit_ne
  have hbound_N : ∀ N : ℕ, 0 < N →
      ((∑ e ∈ Fmin, c e : ℕ) : ℝ) ≤
        (∑ e : UndirEdge G, (c e : ℝ) * phi (x e)) + (∑ e : UndirEdge G, (c e : ℝ)) / (N : ℝ) := by
    intro N hN
    let Bcard : ℝ := (Fintype.card (V → Bool) : ℝ)
    have hBpos : 0 < Bcard := Nat.cast_pos.mpr Fintype.card_pos
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmin_sum : Bcard * (N : ℝ) * ((∑ e ∈ Fmin, c e : ℕ) : ℝ) ≤
        ∑ χ : V → Bool, ∑ k : Fin N, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) := by
      calc Bcard * (N : ℝ) * ((∑ e ∈ Fmin, c e : ℕ) : ℝ)
          = ∑ _χ : V → Bool, ∑ _k : Fin N, ((∑ e ∈ Fmin, c e : ℕ) : ℝ) := by
              simp [Bcard, mul_assoc]
        _ ≤ ∑ χ : V → Bool, ∑ k : Fin N, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun k _ => ?_
              exact_mod_cast hFmin_le (undirPhiSet G x N χ k)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, undirPhiSet_hits G x N hN hx_cov χ k⟩)
    have hswap_bound :
        ∑ χ : V → Bool, ∑ k : Fin N, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) ≤
          ∑ e : UndirEdge G, (c e : ℝ) * (Bcard * ((N : ℝ) * phi (x e) + 1)) := by
      have hrew : ∑ χ : V → Bool, ∑ k : Fin N, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) =
          ∑ e : UndirEdge G, (c e : ℝ) *
            ∑ χ : V → Bool, ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) := by
        have h1 : ∀ χ k, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) =
            ∑ e : UndirEdge G, (c e : ℝ) * (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) := by
          intro χ k
          simp only [Nat.cast_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
        simp_rw [h1]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => by rw [Finset.mul_sum]
      rw [hrew]
      refine Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (undirPhiSet_edge_count G x N hN e (hx_nn e)) (Nat.cast_nonneg _)
    have hcomb : Bcard * (N : ℝ) * ((∑ e ∈ Fmin, c e : ℕ) : ℝ) ≤
        Bcard * (N : ℝ) * ((∑ e : UndirEdge G, (c e : ℝ) * phi (x e)) + (∑ e : UndirEdge G, (c e : ℝ)) / (N : ℝ)) := by
      have hrhs : ∑ e : UndirEdge G, (c e : ℝ) * (Bcard * ((N : ℝ) * phi (x e) + 1)) =
          Bcard * (N : ℝ) * ((∑ e : UndirEdge G, (c e : ℝ) * phi (x e)) + (∑ e : UndirEdge G, (c e : ℝ)) / (N : ℝ)) := by
        have hdiv_cancel : Bcard * (N : ℝ) * ((∑ e : UndirEdge G, (c e : ℝ)) / (N : ℝ)) =
            Bcard * ∑ e : UndirEdge G, (c e : ℝ) := by
          field_simp [ne_of_gt hNpos]
        rw [mul_add, hdiv_cancel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      linarith
    exact le_of_mul_le_mul_left hcomb (mul_pos hBpos hNpos)
  have hphi_le : ((∑ e ∈ Fmin, c e : ℕ) : ℝ) ≤ ∑ e : UndirEdge G, (c e : ℝ) * phi (x e) := by
    by_contra hlt
    have hgap : 0 < ((∑ e ∈ Fmin, c e : ℕ) : ℝ) - ∑ e : UndirEdge G, (c e : ℝ) * phi (x e) := by
      have := not_le.mp hlt; linarith
    let Ctot : ℝ := ∑ e : UndirEdge G, (c e : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt (Ctot / (((∑ e ∈ Fmin, c e : ℕ) : ℝ) - ∑ e : UndirEdge G, (c e : ℝ) * phi (x e)))
    have hN1 : 0 < N + 1 := Nat.succ_pos N
    have hdiv_lt : Ctot / ((N + 1 : ℕ) : ℝ) <
        ((∑ e ∈ Fmin, c e : ℕ) : ℝ) - ∑ e : UndirEdge G, (c e : ℝ) * phi (x e) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
      have hmul := (div_lt_iff₀ hgap).mp (by linarith : Ctot / _ < (N + 1 : ℝ))
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      linarith
    have hstep := hbound_N (N + 1) hN1
    dsimp only [Ctot] at hdiv_lt
    linarith
  refine ⟨Fmin, (Finset.mem_filter.mp hFmin_mem).2, Int.le_floor.mpr (by exact_mod_cast hphi_le), ?_, ?_⟩
  · calc ((∑ e ∈ Fmin, c e : ℕ) : ℝ)
        ≤ ∑ e, (c e : ℝ) * phi (x e) := hphi_le
      _ ≤ ∑ e, (c e : ℝ) * (2 * x e) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (phi_le_two_mul (hx_nn e)) (Nat.cast_nonneg _)
      _ = 2 * ∑ e, (c e : ℝ) * x e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
  · intro hle
    have heq : ∑ e, (c e : ℝ) * phi (x e) = (3 / 2 : ℝ) * ∑ e, (c e : ℝ) * x e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by rw [phi_eq_three_halves (hle e)]; ring
    rw [heq] at hphi_le
    exact Int.le_floor.mpr (by exact_mod_cast hphi_le)

end UnifiedPhiRounding


/-- Target pillar readiness sentinel for `DATG.Targets.Tuza`. -/
theorem tuza_skeleton_ready : True := trivial

end DATG.Targets.Tuza
