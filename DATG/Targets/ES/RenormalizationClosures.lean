/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage

/-!
# DATG.Targets.ES.RenormalizationClosures — ES-QK Graph-Family Coverage Closures

Target-specific `ES-QK` graph-family closures extracted from `DATG.Core.Coverage` so that
`DATG.Core` remains strictly free of conjecture-specific family closures:

1. **Semicomplete `r`-Partite Closure** (`semicomplete_rPartite_hasCovGe`, Neon #5 Thm 3.2):
   `HasCovGe D (1 / 2 + 1 / (2 * r))` on nonempty semicomplete `r`-partite digraphs.
2. **KP-Cover & Chromatic Coverage Closures** (`kp_cover_hasCovGe`, `chromatic_hasCovGe`,
   `four_colorable_hasCovGe_half`, `three_colorable_hasCovGe_two_thirds`, Neon #5 Thm 3.4).
3. **Four-Colorable (2-KP) Half-Credit Floor** (`four_colorable_hasHalfCovGe_three_eighths`,
   Neon #9 Thm 1.1(3)): `HasHalfCovGe D (3 / 8)` on every properly `4`-colorable digraph.
4. **Universal Round-Digraph Coverage & Back-Jump `π`-Cycle Closure**
   (`round_hasCovGe_half`, Neon #5 Thm 3.3; `round_hasHalfCovGe_half`, Neon #9 Thm 1.2).
-/

open Finset
open scoped Classical

namespace DATG.Targets.ES.RenormalizationClosures

open DATG.Core.Coverage
open DATG.Core.Coverage.Digraph

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := by rw [← Finset.mul_sum]
    rw [h2]
    ring
  linarith

private lemma exists_lex_max {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (g : α → ℕ) :
    ∃ x ∈ s, ∀ y ∈ s, f y < f x ∨ (f y = f x ∧ g y ≤ g x) := by
  obtain ⟨x₀, hx₀, hfmax⟩ := s.exists_max_image f hs
  let t : Finset α := s.filter fun y => f y = f x₀
  have ht : t.Nonempty := ⟨x₀, Finset.mem_filter.2 ⟨hx₀, rfl⟩⟩
  obtain ⟨x, hx, hgmax⟩ := t.exists_max_image g ht
  have hx_mem : x ∈ s := (Finset.mem_filter.1 hx).1
  have hfx : f x = f x₀ := (Finset.mem_filter.1 hx).2
  refine ⟨x, hx_mem, fun y hy => ?_⟩
  have hle : f y ≤ f x := by rw [hfx]; exact hfmax y hy
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, hgmax y (Finset.mem_filter.2 ⟨hy, heq.trans hfx⟩)⟩

section FamilyClosures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Semicomplete `r`-Partite Coverage Closure (Neon #5 Thm 3.2):**
Every nonempty semicomplete `r`-partite digraph (arbitrary cross-arcs, digons allowed) satisfies
`HasCovGe D (1 / 2 + 1 / (2 * r))`. -/
theorem semicomplete_rPartite_hasCovGe (D : Digraph V) [Nonempty V] {r : ℕ} (hr : 1 ≤ r)
    (color : V → Fin r)
    (hproper : ∀ u v : V, D.adj u v → color u ≠ color v)
    (hsemi : ∀ u v : V, color u ≠ color v → D.adj u v ∨ D.adj v u) :
    D.HasCovGe (1 / 2 + 1 / (2 * (r : ℝ))) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let part : Fin r → Finset V := fun i => Finset.univ.filter fun v => color v = i
  have hpart_ind : ∀ i : Fin r, D.IsIndep (part i) := by
    intro i u hu v hv hadj
    exact hproper u v hadj
      ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  intro f hf
  let a : Fin r → ℝ := fun i => ∑ v ∈ part i, f v
  let b : Fin r → ℝ := fun i => ∑ v ∈ D.closedIn (part i), f v
  have ha_nonneg : ∀ i : Fin r, 0 ≤ a i := fun i => Finset.sum_nonneg fun v _ => hf v
  have hsum_a : ∑ i : Fin r, a i = ∑ v : V, f v := by
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := color) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [a, part] using this
  have hpair_ge : ∀ i j : Fin r, i ≠ j →
      a i * a j ≤ (∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0) +
        (∑ x ∈ part i, ∑ u ∈ part j, if x ∈ D.closedIn (part j) then f x * f u else 0) := by
    intro i j hij
    have hmul : a i * a j = ∑ x ∈ part i, ∑ u ∈ part j, f x * f u := by
      dsimp only [a]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    rw [hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have hcol : color x ≠ color u := by
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hu).2]
      exact hij
    have hfxu : 0 ≤ f x * f u := mul_nonneg (hf x) (hf u)
    rcases hsemi x u hcol with hxu | hux
    · have hx_in : x ∈ D.closedIn (part j) := (D.mem_closedIn).2 (Or.inr ⟨u, hu, hxu⟩)
      by_cases hu_in : u ∈ D.closedIn (part i) <;> simp [hx_in, hu_in, hfxu]
    · have hu_in : u ∈ D.closedIn (part i) := (D.mem_closedIn).2 (Or.inr ⟨x, hx, hux⟩)
      by_cases hx_in : x ∈ D.closedIn (part j) <;> simp [hx_in, hu_in, hfxu]
  have hbilin : ∀ i : Fin r,
      a i * b i = (a i) ^ 2 +
        ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0 := by
    intro i
    have hb_split : b i = a i + ∑ j ∈ Finset.univ.erase i,
        ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f u else 0 := by
      have hfib : b i = ∑ j : Fin r, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f u else 0 := by
        have h1 : b i = ∑ u : V, if u ∈ D.closedIn (part i) then f u else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1]
        have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := color) (f := fun u => if u ∈ D.closedIn (part i) then f u else 0)
          (fun _ _ => Finset.mem_univ _)
        simpa [part] using this.symm
      rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      simp [D.subset_closedIn (part i) hu]
    rw [hb_split, mul_add, sq]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have h2sum : (∑ i : Fin r, a i) ^ 2 + (∑ i : Fin r, (a i) ^ 2) ≤ 2 * ∑ i : Fin r, a i * b i := by
    have hsum_ab : ∑ i : Fin r, a i * b i = (∑ i : Fin r, (a i) ^ 2) +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0 := by
      rw [Finset.sum_congr rfl fun i _ => hbilin i, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0) =
        ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if x ∈ D.closedIn (part j) then f x * f u else 0 := by
      have hrewrite : ∀ g : Fin r → Fin r → ℝ,
          (∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, g i j) =
            ∑ i : Fin r, ∑ j : Fin r, if j ≠ i then g i j else 0 := by
        intro g
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
    have hoff : ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, a i * a j ≤
        2 * ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0 := by
      rw [two_mul]
      nth_rw 2 [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      exact hpair_ge i j (Finset.ne_of_mem_erase hj).symm
    have hsq : (∑ i : Fin r, a i) ^ 2 =
        (∑ i : Fin r, (a i) ^ 2) + ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, a i * a j := by
      rw [sq, Finset.sum_mul]
      have : ∀ i : Fin r, a i * ∑ j : Fin r, a j =
          (a i) ^ 2 + ∑ j ∈ Finset.univ.erase i, a i * a j := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
    linarith
  obtain ⟨i₀, _, hlex⟩ :=
    exists_lex_max (Finset.univ : Finset (Fin r)) Finset.univ_nonempty b
      (fun i => (D.closedIn (part i)).card)
  have hbmax : ∀ i : Fin r, b i ≤ b i₀ := fun i => by
    rcases hlex i (Finset.mem_univ i) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hcov : (1 / 2 + 1 / (2 * (r : ℝ))) * (∑ v : V, f v) ≤ b i₀ := by
    rw [← hsum_a]
    have hS_nonneg : 0 ≤ ∑ i : Fin r, a i := Finset.sum_nonneg fun i _ => ha_nonneg i
    rcases eq_or_lt_of_le hS_nonneg with hzero | hpos
    · rw [← hzero, mul_zero]
      exact Finset.sum_nonneg fun v _ => hf v
    · have hcs : (∑ i : Fin r, a i) ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, (a i) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin r)) a
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hab_le : ∑ i : Fin r, a i * b i ≤ (∑ i : Fin r, a i) * b i₀ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbmax i) (ha_nonneg i)
      have hcomb : (1 / 2 + 1 / (2 * (r : ℝ))) * (∑ i : Fin r, a i) ^ 2 ≤
          (∑ i : Fin r, a i) * b i₀ := by
        have h1 : (1 / (2 * (r : ℝ))) * (∑ i : Fin r, a i) ^ 2 ≤
            (1 / 2 : ℝ) * ∑ i : Fin r, (a i) ^ 2 := by
          have h2r : (0 : ℝ) < 2 * (r : ℝ) := by positivity
          rw [one_div_mul_eq_div, div_le_iff₀ h2r]
          linarith
        linarith
      nlinarith
  refine ⟨part i₀, ⟨hpart_ind i₀, ?_⟩, hcov⟩
  apply Finset.eq_univ_iff_forall.mpr
  intro v
  by_contra hv_not2
  have hv_not1 : v ∉ D.closedIn (part i₀) :=
    fun h => hv_not2 (D.subset_closedIn _ h)
  let j : Fin r := color v
  have hvj : v ∈ part j := Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩
  have hsub : D.closedIn (part i₀) ⊆ D.closedIn (part j) := by
    intro u hu
    rcases (D.mem_closedIn).1 hu with hu0 | ⟨x, hx0, hux⟩
    · have hcol : color u ≠ color v := by
        intro heq
        have hv0 : v ∈ part i₀ := Finset.mem_filter.2
          ⟨Finset.mem_univ v, heq.symm.trans (Finset.mem_filter.1 hu0).2⟩
        exact hv_not1 (D.subset_closedIn _ hv0)
      rcases hsemi u v hcol with huv | hvu
      · exact (D.mem_closedIn).2 (Or.inr ⟨v, hvj, huv⟩)
      · exact (hv_not1 ((D.mem_closedIn).2 (Or.inr ⟨u, hu0, hvu⟩))).elim
    · by_cases hcol : color u = j
      · exact (D.mem_closedIn).2 (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ u, hcol⟩))
      · rcases hsemi u v hcol with huv | hvu
        · exact (D.mem_closedIn).2 (Or.inr ⟨v, hvj, huv⟩)
        · exact (hv_not2 ((D.mem_closedIn).2
            (Or.inr ⟨u, (D.mem_closedIn).2 (Or.inr ⟨x, hx0, hux⟩), hvu⟩))).elim
  have hcard_lt : (D.closedIn (part i₀)).card < (D.closedIn (part j)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, fun heq => hv_not1 (heq ▸ D.subset_closedIn _ hvj)⟩
  have hb_le : b i₀ ≤ b j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hf u
  rcases hlex j (Finset.mem_univ j) with hlt | ⟨_, hle⟩
  · linarith
  · omega

/-- **KP-Cover Coverage Closure (Neon #5 Thm 3.4, Part 1):**
If `V` is covered by `m ≥ 1` kernel-perfect sets, then `HasCovGe D (1 / m)`. -/
theorem kp_cover_hasCovGe (D : Digraph V) {m : ℕ} (hm : 1 ≤ m) (T : Fin m → Finset V)
    (hcover : ∀ v : V, ∃ i : Fin m, v ∈ T i) (hKP : ∀ i : Fin m, D.IsKP (T i)) :
    D.HasCovGe (1 / (m : ℝ)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro f hf
  have hsum_ge : ∑ v : V, f v ≤ ∑ i : Fin m, ∑ v ∈ T i, f v := by
    have h1 : ∀ i : Fin m, ∑ v ∈ T i, f v = ∑ v : V, if v ∈ T i then f v else 0 := fun i => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨i₀, hi₀⟩ := hcover v
    have hle : (if v ∈ T i₀ then f v else 0) ≤ ∑ i : Fin m, if v ∈ T i then f v else 0 :=
      Finset.single_le_sum (f := fun i : Fin m => if v ∈ T i then f v else 0)
        (fun i _ => by split_ifs; exact hf v; exact le_rfl) (Finset.mem_univ i₀)
    simpa [hi₀] using hle
  obtain ⟨i₀, _, hmax⟩ := (Finset.univ : Finset (Fin m)).exists_max_image
    (fun i => ∑ v ∈ T i, f v) Finset.univ_nonempty
  have hsum_le : ∑ i : Fin m, ∑ v ∈ T i, f v ≤ (m : ℝ) * ∑ v ∈ T i₀, f v := by
    calc ∑ i : Fin m, ∑ v ∈ T i, f v
        ≤ ∑ _i : Fin m, ∑ v ∈ T i₀, f v := Finset.sum_le_sum fun i _ => hmax i (Finset.mem_univ i)
      _ = (m : ℝ) * ∑ v ∈ T i₀, f v := by simp
  obtain ⟨Q, hQ, hTQ, _⟩ := D.target_lemma (hKP i₀)
  refine ⟨Q, hQ, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hT_ge : (1 / (m : ℝ)) * (∑ v : V, f v) ≤ ∑ v ∈ T i₀, f v := by
    rw [one_div_mul_eq_div, div_le_iff₀ hm_pos]
    linarith
  exact hT_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hTQ fun v _ _ => hf v)

/-- **Chromatic Coverage Closure (Neon #5 Thm 3.4, Part 2):**
Every properly `k`-colorable digraph (`k ≥ 2`, digons counted as edges) satisfies
`HasCovGe D (2 / k)`. -/
theorem chromatic_hasCovGe (D : Digraph V) {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v) :
    D.HasCovGe (2 / (k : ℝ)) := by
  let part : Fin k → Finset V := fun i => Finset.univ.filter fun v => c v = i
  have hpart_ind : ∀ i : Fin k, D.IsIndep (part i) := fun i u hu v hv hadj =>
    hproper u v hadj ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  intro f hf
  let a : Fin k → ℝ := fun i => ∑ v ∈ part i, f v
  have hsum_a : ∑ i : Fin k, a i = ∑ v : V, f v := by
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := c) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [a, part] using this
  let pairs : Finset (Fin k × Fin k) := (Finset.univ : Finset (Fin k)).offDiag
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hpairs_card : pairs.card = k * (k - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have hsub : k * k - k = k * (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    exact hsub
  have hsum_pairs : ∑ p ∈ pairs, (a p.1 + a p.2) = 2 * ((k - 1 : ℕ) : ℝ) * (∑ v : V, f v) := by
    have hfilt : pairs = (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 ≠ p.2 := by
      ext ⟨i, j⟩
      simp [pairs]
    rw [hfilt, Finset.sum_filter, Finset.sum_product]
    have hinner : ∀ i : Fin k, (∑ j : Fin k, if i ≠ j then a i + a j else 0) =
        ((k - 1 : ℕ) : ℝ) * a i + ((∑ j : Fin k, a j) - a i) := by
      intro i
      have hsub1 : (∑ j : Fin k, if i ≠ j then a i + a j else 0) =
          (∑ j : Fin k, (a i + a j)) - (a i + a i) := by
        have hadd : (∑ j : Fin k, (a i + a j)) =
            (∑ j : Fin k, if i ≠ j then a i + a j else 0) + (a i + a i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have h0 : (if i ≠ i then a i + a i else 0) = 0 := by simp
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hij]
        linarith
      rw [hsub1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hk_cast]
      ring
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_a]
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk_cast]
    ring
  obtain ⟨p₀, hp₀, hmax⟩ := pairs.exists_max_image (fun p => a p.1 + a p.2) hpairs_ne
  have hne0 : p₀.1 ≠ p₀.2 := (Finset.mem_offDiag.1 hp₀).2.2
  have hle_sum : ∑ p ∈ pairs, (a p.1 + a p.2) ≤ (pairs.card : ℝ) * (a p₀.1 + a p₀.2) := by
    calc ∑ p ∈ pairs, (a p.1 + a p.2)
        ≤ ∑ _p ∈ pairs, (a p₀.1 + a p₀.2) := Finset.sum_le_sum fun p hp => hmax p hp
      _ = (pairs.card : ℝ) * (a p₀.1 + a p₀.2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hge_pair : (2 / (k : ℝ)) * (∑ v : V, f v) ≤ a p₀.1 + a p₀.2 := by
    rw [hsum_pairs, hpairs_card, Nat.cast_mul] at hle_sum
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    nlinarith
  have hdisj : Disjoint (part p₀.1) (part p₀.2) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne0 ((Finset.mem_filter.1 hv1).2.symm.trans (Finset.mem_filter.1 hv2).2)
  have hKP : D.IsKP (part p₀.1 ∪ part p₀.2) :=
    D.isKP_of_bipartite (hpart_ind p₀.1) (hpart_ind p₀.2)
  obtain ⟨Q, hQ, hTQ, _⟩ := D.target_lemma hKP
  refine ⟨Q, hQ, ?_⟩
  have hsum_union : a p₀.1 + a p₀.2 = ∑ v ∈ part p₀.1 ∪ part p₀.2, f v := by
    rw [Finset.sum_union hdisj]
  exact (hge_pair.trans hsum_union.le).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hTQ fun v _ _ => hf v)

/-- **Four-Colorable Coverage Closure (Corollary of Neon #5 Thm 3.4):**
Every properly `4`-colorable digraph satisfies `HasCovGe D (1 / 2)`. -/
theorem four_colorable_hasCovGe_half (D : Digraph V) (c : V → Fin 4)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v) :
    D.HasCovGe (1 / 2 : ℝ) := by
  have h := chromatic_hasCovGe D (by omega : 2 ≤ 4) c hproper
  norm_num at h
  exact h

/-- **Three-Colorable Coverage Closure (Corollary of Neon #5 Thm 3.4):**
Every properly `3`-colorable digraph satisfies `HasCovGe D (2 / 3)`. -/
theorem three_colorable_hasCovGe_two_thirds (D : Digraph V) (c : V → Fin 3)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v) :
    D.HasCovGe (2 / 3 : ℝ) := by
  have h := chromatic_hasCovGe D (by omega : 2 ≤ 3) c hproper
  norm_num at h
  exact h

/-- **Four-Colorable Half-Credit Renormalization Floor (Neon #9 Thm 1.1(3)):**
Every properly `4`-colorable digraph satisfies `HasHalfCovGe D (3 / 8)` (strictly improving
the generic `1 / 3` from `η / (1 + η)`). -/
theorem four_colorable_hasHalfCovGe_three_eighths (D : Digraph V) (c : V → Fin 4)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v) :
    D.HasHalfCovGe (3 / 8 : ℝ) := by
  let part : Fin 4 → Finset V := fun i => Finset.univ.filter fun v => c v = i
  have hpart_ind : ∀ i : Fin 4, D.IsIndep (part i) := fun i u hu v hv hadj =>
    hproper u v hadj ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  let T : Fin 2 → Finset V := fun j =>
    if j.val = 0 then part 0 ∪ part 1 else part 2 ∪ part 3
  have hcover : ∀ v : V, ∃ j : Fin 2, v ∈ T j := fun v => by
    match hcv : c v with
    | ⟨0, _⟩ => exact ⟨0, by simp [T, part, hcv]⟩
    | ⟨1, _⟩ => exact ⟨0, by simp [T, part, hcv]⟩
    | ⟨2, _⟩ => exact ⟨1, by simp [T, part, hcv]⟩
    | ⟨3, _⟩ => exact ⟨1, by simp [T, part, hcv]⟩
  have hKP : ∀ j : Fin 2, D.IsKP (T j) := fun j => by
    match j with
    | ⟨0, _⟩ => exact D.isKP_of_bipartite (hpart_ind 0) (hpart_ind 1)
    | ⟨1, _⟩ => exact D.isKP_of_bipartite (hpart_ind 2) (hpart_ind 3)
  have h := D.hereditary_kp_hasHalfCovGe (by omega : 1 ≤ 2) T hcover hKP
  norm_num at h
  exact h

end FamilyClosures

section RoundDigraphs

private lemma mod_dist_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (b + n - a) % n = if a ≤ b then b - a else b + n - a := by
  split_ifs with h
  · have h1 : b + n - a = (b - a) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_add_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : a + b = (a + b - n) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma eq_of_add_mod_eq {n a b c : ℕ} (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have h1 : (a % n + b) % n = (a % n + c) % n := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact h
  have ha : a % n < n := Nat.mod_lt a (by omega)
  have hb' := mod_add_eq ha hb
  have hc' := mod_add_eq ha hc
  split_ifs at hb' hc' <;> omega

private lemma eq_of_mod_eq_of_lt_add {n a b c : ℕ} (ha : a ≤ b) (hb : b < a + n)
    (hc1 : a ≤ c) (hc2 : c < a + n) (h : b % n = c % n) : b = c := by
  have hdiff : b - a = c - a := eq_of_add_mod_eq (n := n) (a := a) (b := b - a) (c := c - a)
    (by omega) (by omega) (by rw [Nat.add_sub_cancel' ha, Nat.add_sub_cancel' hc1]; exact h)
  omega

private lemma mod_add_dist_eq {n a b : ℕ} (hb : b < n) :
    (a + (b + n - a % n) % n) % n = b := by
  rw [← Nat.mod_add_mod]
  have ha : a % n < n := Nat.mod_lt a (by omega)
  have h1 := mod_dist_eq ha hb
  rw [h1]
  split_ifs with h
  · have : a % n + (b - a % n) = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have : a % n + (b + n - a % n) = b + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- **Universal Round-Digraph 2-Coverage Theorem (Neon #5 Thm 3.3):**
Every finite round digraph satisfies `HasCovGe D (1 / 2)` (via Complementary-Kernel Lift on the
acyclic residual `V \ B(Q)`). -/
theorem round_hasCovGe_half {n : ℕ} (D : Digraph (Fin n)) (hR : D.IsRound) :
    D.HasCovGe (1 / 2 : ℝ) := by
  intro f hf
  by_cases hn : n = 0
  · subst hn
    exact ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => v.elim0⟩,
      by simp [closedIn, inN]⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨dOut, dIn, hdOut, _, hOut, _⟩ := hR
    obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
    obtain ⟨x, hxQ⟩ := D.nonempty_of_isQuasiKernel hQ
    let W : Finset (Fin n) := Finset.univ \ D.closedIn Q
    let rank : Fin n → ℕ := fun y => (y.val + n - x.val) % n
    have hdag : ∀ y ∈ W, ∀ z ∈ W, D.adj y z → rank y < rank z := by
      intro y hyW z hzW hyz
      have hy_not : y ∉ D.closedIn Q := (Finset.mem_sdiff.1 hyW).2
      have hz_not : z ∉ D.closedIn Q := (Finset.mem_sdiff.1 hzW).2
      have hyx_ne : y ≠ x := fun h => hy_not (D.subset_closedIn Q (h ▸ hxQ))
      have hzx_ne : z ≠ x := fun h => hz_not (D.subset_closedIn Q (h ▸ hxQ))
      have hyz_ne : y ≠ z := fun h => D.loopless y (h ▸ hyz)
      have hnyx : ¬ D.adj y x := fun h => hy_not ((D.mem_closedIn).2 (Or.inr ⟨x, hxQ, h⟩))
      have hry_eq : rank y = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val :=
        mod_dist_eq x.isLt y.isLt
      have hrz_eq : rank z = if x.val ≤ z.val then z.val - x.val else z.val + n - x.val :=
        mod_dist_eq x.isLt z.isLt
      have hdyz_eq : (z.val + n - y.val) % n =
          if y.val ≤ z.val then z.val - y.val else z.val + n - y.val :=
        mod_dist_eq y.isLt z.isLt
      have hdyx_eq : (x.val + n - y.val) % n =
          if y.val ≤ x.val then x.val - y.val else x.val + n - y.val :=
        mod_dist_eq y.isLt x.isLt
      have hyx_val : y.val ≠ x.val := fun h => hyx_ne (Fin.ext h)
      have hzx_val : z.val ≠ x.val := fun h => hzx_ne (Fin.ext h)
      have hyz_val : y.val ≠ z.val := fun h => hyz_ne (Fin.ext h)
      have hyz_out := (hOut y z).1 hyz
      by_contra hnotlt
      have hyx_out : 1 ≤ (x.val + n - y.val) % n ∧ (x.val + n - y.val) % n ≤ dOut y := by
        split_ifs at hry_eq hrz_eq hdyz_eq hdyx_eq <;> omega
      exact hnyx ((hOut y x).2 hyx_out)
    obtain ⟨K, hK⟩ := D.dag_has_kernel_on rank hdag
    obtain ⟨hQt_qk, hunion, _⟩ := D.complementary_kernel_lift_of_kernel hQ.1 hK
    have hsum_ge : ∑ v : Fin n, f v ≤ (∑ v ∈ D.closedIn Q, f v) +
        ∑ v ∈ D.closedIn (K ∪ (Q \ D.inN K)), f v := by
      have h1 : ∑ v : Fin n, f v = ∑ v ∈ D.closedIn Q ∪ D.closedIn (K ∪ (Q \ D.inN K)), f v := by
        rw [hunion]
      have h2 := Finset.sum_union_inter (s₁ := D.closedIn Q)
        (s₂ := D.closedIn (K ∪ (Q \ D.inN K))) (f := f)
      have h3 : 0 ≤ ∑ v ∈ D.closedIn Q ∩ D.closedIn (K ∪ (Q \ D.inN K)), f v :=
        Finset.sum_nonneg fun v _ => hf v
      linarith
    by_cases h1 : (1 / 2 : ℝ) * (∑ v : Fin n, f v) ≤ ∑ v ∈ D.closedIn Q, f v
    · exact ⟨Q, hQ, h1⟩
    · exact ⟨K ∪ (Q \ D.inN K), hQt_qk, by linarith⟩

/-- **Universal Round-Digraph Back-Jump `π`-Cycle Renormalization Closure (Neon #9 Thm 1.2):**
Every finite round digraph `D` on `Fin n` (arbitrary non-uniform degrees, digons and sinks
allowed) satisfies `HasHalfCovGe D (1 / 2)`. -/
theorem round_hasHalfCovGe_half {n : ℕ} (D : Digraph (Fin n)) (hR : D.IsRound) :
    D.HasHalfCovGe (1 / 2 : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    intro f _
    exact ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => v.elim0⟩,
      by simp [halfWeight, inN]⟩
  · have hn_pos : 0 < n := by omega
    obtain ⟨dOut, dIn, hdOut, hdIn, hOut, hIn⟩ := hR
    by_cases hkern : ∃ v : Fin n, dIn v = n - 1
    · obtain ⟨v, hv⟩ := hkern
      have hK : D.IsKernel {v} := by
        refine ⟨D.isIndep_singleton v, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
        by_cases huv : u = v
        · exact D.subset_closedIn _ (Finset.mem_singleton.2 huv)
        · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          have hd := mod_dist_eq u.isLt v.isLt
          have h1 : 1 ≤ (v.val + n - u.val) % n ∧ (v.val + n - u.val) % n ≤ dIn v := by
            split_ifs at hd <;> omega
          exact (D.mem_closedIn).2 (Or.inr ⟨v, Finset.mem_singleton_self v, (hIn u v).2 h1⟩)
      exact D.hasHalfCovGe_half_of_isKernel hK
    · push Not at hkern
      let a : Fin n → ℕ := fun v => dIn v + 1
      have ha_pos : ∀ v : Fin n, 1 ≤ a v := fun v => by dsimp only [a]; omega
      have ha_lt : ∀ v : Fin n, a v < n := fun v => by
        have h1 := hdIn v
        have h2 := hkern v
        dsimp only [a]; omega
      let π : Fin n → Fin n := fun v => ⟨(v.val + n - a v) % n, Nat.mod_lt _ hn_pos⟩
      have hπ_ne : ∀ v : Fin n, π v ≠ v := by
        intro v heq
        have hval : (v.val + n - a v) % n = v.val := congrArg Fin.val heq
        have hd := mod_dist_eq (ha_lt v) v.isLt
        have h1 := ha_pos v
        have h2 := ha_lt v
        split_ifs at hd <;> omega
      -- Extract a minimal simple directed cycle of `π`
      let seq : ℕ → Fin n := fun t => π^[t] ⟨0, hn_pos⟩
      have hseq_succ : ∀ t : ℕ, seq (t + 1) = π (seq t) := fun t => by
        simp [seq, Function.iterate_succ_apply']
      have hex_per : ∃ L : ℕ, 1 ≤ L ∧ ∃ t₀ : ℕ, seq (t₀ + L) = seq t₀ := by
        have hcard : (Finset.univ : Finset (Fin n)).card <
            (Finset.univ : Finset (Fin (n + 1))).card := by simp
        obtain ⟨i, _, j, _, hij, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
            (fun k _ => Finset.mem_univ (seq k.val))
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨j.val - i.val, by omega, i.val, by rw [Nat.add_sub_cancel' hlt.le]; exact heq.symm⟩
        · exact ⟨i.val - j.val, by omega, j.val, by rw [Nat.add_sub_cancel' hgt.le]; exact heq⟩
      let L : ℕ := Nat.find hex_per
      have hL_spec := Nat.find_spec hex_per
      have hL_pos : 1 ≤ L := hL_spec.1
      let t₀ : ℕ := hL_spec.2.choose
      have ht₀ : seq (t₀ + L) = seq t₀ := hL_spec.2.choose_spec
      have hseq_per : ∀ t : ℕ, seq (t₀ + (t + L)) = seq (t₀ + t) := by
        intro t
        induction t with
        | zero => simpa using ht₀
        | succ m ih =>
          have h1 : t₀ + (m + 1 + L) = (t₀ + (m + L)) + 1 := by omega
          have h2 : t₀ + (m + 1) = (t₀ + m) + 1 := by omega
          rw [h1, h2, hseq_succ, hseq_succ, ih]
      let z : Fin L → Fin n := fun s => seq (t₀ + s.val)
      have hseq_mod : ∀ t : ℕ, seq (t₀ + t) = z ⟨t % L, Nat.mod_lt _ (by omega)⟩ := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ m ih =>
          by_cases hm : m < L
          · simp [z, Nat.mod_eq_of_lt hm]
          · have hsub : m - L < m := by omega
            have h1 : m = (m - L) + L := by omega
            have h2 : m % L = (m - L) % L := by
              conv_lhs => rw [h1, Nat.add_mod_right]
            have h3 := ih (m - L) hsub
            nth_rw 1 [h1]
            rw [hseq_per, h3]
            congr 1
            exact Fin.ext h2.symm
      have hz_inj : Function.Injective z := by
        intro s₁ s₂ heq
        by_contra hne
        have hval : s₁.val ≠ s₂.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have h1 : s₂.val - s₁.val < L := by omega
          have hmin := Nat.find_min hex_per h1
          apply hmin
          refine ⟨by omega, t₀ + s₁.val, ?_⟩
          have : t₀ + s₁.val + (s₂.val - s₁.val) = t₀ + s₂.val := by omega
          rw [this]
          exact heq.symm
        · have h1 : s₁.val - s₂.val < L := by omega
          have hmin := Nat.find_min hex_per h1
          apply hmin
          refine ⟨by omega, t₀ + s₂.val, ?_⟩
          have : t₀ + s₂.val + (s₁.val - s₂.val) = t₀ + s₁.val := by omega
          rw [this]
          exact heq
      have hL_ge2 : 2 ≤ L := by
        by_contra hlt
        have hL1 : L = 1 := by omega
        have h0 : (0 : ℕ) < L := by omega
        have hstep := hseq_succ (t₀ + 0)
        have h1 : t₀ + 0 + 1 = t₀ + L := by omega
        rw [h1, ht₀] at hstep
        exact hπ_ne (seq (t₀ + 0)) hstep.symm
      let zNat : ℕ → Fin n := fun s => z ⟨s % L, Nat.mod_lt _ (by omega)⟩
      have hzNat_step : ∀ s : ℕ, zNat (s + 1) = π (zNat s) := fun s => by
        dsimp only [zNat]
        rw [← hseq_mod (s + 1), ← hseq_mod s]
        have : t₀ + (s + 1) = (t₀ + s) + 1 := by omega
        rw [this, hseq_succ]
      -- Lift to universal cover `x : ℕ → ℕ`
      let x : ℕ → ℕ := Nat.rec 0 fun s acc => acc + a (zNat s)
      have hx_zero : x 0 = 0 := rfl
      have hx_succ : ∀ s : ℕ, x (s + 1) = x s + a (zNat s) := fun _ => rfl
      have hx_strictMono : StrictMono x := strictMono_nat_of_lt_succ fun s => by
        rw [hx_succ]; have := ha_pos (zNat s); omega
      have hx_period : ∀ s : ℕ, x (s + L) = x s + x L := by
        intro s
        induction s with
        | zero => simp [hx_zero]
        | succ m ih =>
          have h1 : m + 1 + L = (m + L) + 1 := by omega
          rw [h1, hx_succ, hx_succ, ih]
          have hmod : zNat (m + L) = zNat m := by
            dsimp only [zNat]
            congr 1
            exact Fin.ext (Nat.add_mod_right m L)
          rw [hmod]
          omega
      have hπ_add_mod : ∀ v : Fin n, ((π v).val + a v) % n = v.val % n := fun v => by
        have h1 : (π v).val = if a v ≤ v.val then v.val - a v else v.val + n - a v :=
          mod_dist_eq (ha_lt v) v.isLt
        have h2 := ha_lt v
        have h3 := v.isLt
        split_ifs at h1
        · have : (π v).val + a v = v.val := by omega
          rw [this]
        · have : (π v).val + a v = v.val + n := by omega
          rw [this, Nat.add_mod_right]
      have hx_cong : ∀ s : ℕ, ((zNat s).val + x s) % n = (zNat 0).val % n := by
        intro s
        induction s with
        | zero => simp [hx_zero]
        | succ m ih =>
          rw [hzNat_step, hx_succ]
          have h1 : ((π (zNat m)).val + (x m + a (zNat m))) % n =
              (((π (zNat m)).val + a (zNat m)) % n + x m) % n := by
            rw [show (π (zNat m)).val + (x m + a (zNat m)) =
              ((π (zNat m)).val + a (zNat m)) + x m by omega, Nat.mod_add_mod]
          rw [h1, hπ_add_mod, Nat.mod_add_mod, ih]
      have hxL_mod : x L % n = 0 := by
        have h1 := hx_cong L
        have h2 : zNat L = zNat 0 := by
          dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_self L)
        rw [h2] at h1
        have h3 : ((zNat 0).val + x L % n) % n = ((zNat 0).val + 0) % n := by
          rw [Nat.add_mod_mod, h1, add_zero]
        exact eq_of_add_mod_eq (Nat.mod_lt (x L) hn_pos) hn_pos h3
      let w : ℕ := x L / n
      have hxL_eq : x L = w * n := by
        dsimp only [w]
        have := Nat.div_add_mod (x L) n
        rw [hxL_mod, add_zero, mul_comm] at this
        exact this.symm
      have hxL_pos : 0 < x L := by
        have h0 : x 0 < x L := hx_strictMono (show 0 < L by omega)
        omega
      have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero fun hw0 => by
        rw [hw0, zero_mul] at hxL_eq
        omega
      -- Counter-clockwise coordinate `ccw v = (z₀ - v) mod n`
      let ccw : Fin n → ℕ := fun v => ((zNat 0).val + n - v.val) % n
      have hccw_lt : ∀ v : Fin n, ccw v < n := fun v => Nat.mod_lt _ hn_pos
      have hccw_inj : Function.Injective ccw := by
        intro u v heq
        have hu := mod_dist_eq u.isLt (zNat 0).isLt
        have hv := mod_dist_eq v.isLt (zNat 0).isLt
        apply Fin.ext
        dsimp only [ccw] at heq
        split_ifs at hu hv <;> omega
      have hccw_zNat : ∀ s : ℕ, ccw (zNat s) = x s % n := by
        intro s
        have h1 := hx_cong s
        have h2 : ((zNat s).val + x s % n) % n = (zNat 0).val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.mod_eq_of_lt (zNat 0).isLt]
        have h3 := mod_add_eq (zNat s).isLt (Nat.mod_lt (x s) hn_pos)
        have h4 := mod_dist_eq (zNat s).isLt (zNat 0).isLt
        have h5 := Nat.mod_lt (x s) hn_pos
        dsimp only [ccw]
        split_ifs at h3 h4 <;> omega
      have hdist_ccw : ∀ (u v : Fin n),
          ((u.val + n - v.val) % n + ccw u) % n = ccw v := by
        intro u v
        have h1 := mod_dist_eq v.isLt u.isLt
        have h2 := mod_dist_eq u.isLt (zNat 0).isLt
        have h3 := mod_dist_eq v.isLt (zNat 0).isLt
        have h4 := mod_add_eq (Nat.mod_lt (u.val + n - v.val) hn_pos) (hccw_lt u)
        dsimp only [ccw] at h4 ⊢
        split_ifs at h1 h2 h3 h4 <;> omega
      have hclosedIn_iff : ∀ (v : Fin n) (s : ℕ),
          v ∈ D.closedIn {zNat s} ↔ ∃ y : ℕ, x s ≤ y ∧ y < x (s + 1) ∧ y % n = ccw v := by
        intro v s
        set u := zNat s with hu_def
        constructor
        · intro hv
          have hr_lt : (u.val + n - v.val) % n < a u := by
            rcases (D.mem_closedIn).1 hv with hvu | ⟨u', hu', hadj⟩
            · rw [Finset.mem_singleton] at hvu
              subst hvu
              have h0 : (u.val + n - u.val) % n = 0 := by
                rw [Nat.add_sub_cancel_left, Nat.mod_self]
              have := ha_pos u; omega
            · rw [Finset.mem_singleton] at hu'
              rw [hu'] at hadj
              have := (hIn v u).1 hadj
              dsimp only [a]; omega
          refine ⟨x s + (u.val + n - v.val) % n, by omega, by rw [hx_succ, ← hu_def]; omega, ?_⟩
          rw [← Nat.mod_add_mod, ← hccw_zNat s, ← hu_def, add_comm]
          exact hdist_ccw u v
        · rintro ⟨y, hlo, hhi, hmod⟩
          rw [hx_succ, ← hu_def] at hhi
          let r : ℕ := y - x s
          have hr_lt : r < a u := by dsimp only [r]; omega
          have hr_mod : (ccw u + r) % n = ccw v := by
            rw [hu_def, hccw_zNat s, Nat.mod_add_mod]
            have : x s + r = y := by dsimp only [r]; omega
            rw [this, hmod]
          have hr_eq : (u.val + n - v.val) % n = r := by
            have h1 : (ccw u + (u.val + n - v.val) % n) % n = (ccw u + r) % n := by
              rw [add_comm, hdist_ccw u v, hr_mod]
            exact eq_of_add_mod_eq (Nat.mod_lt _ hn_pos) (hr_lt.trans (ha_lt u)) h1
          by_cases hr0 : r = 0
          · have hvu : v = u := by
              have h1 := mod_dist_eq v.isLt u.isLt
              apply Fin.ext
              split_ifs at h1 <;> omega
            exact D.subset_closedIn _ (Finset.mem_singleton.2 hvu)
          · exact (D.mem_closedIn).2 (Or.inr ⟨u, Finset.mem_singleton_self u,
              (hIn v u).2 ⟨by omega, by dsimp only [a] at hr_lt; omega⟩⟩)
      have hadj_iff : ∀ (v : Fin n) (s : ℕ),
          D.adj v (zNat s) ↔ ∃ y : ℕ, x s < y ∧ y < x (s + 1) ∧ y % n = ccw v := by
        intro v s
        set u := zNat s with hu_def
        constructor
        · intro hadj
          have h1 := (hIn v u).1 hadj
          refine ⟨x s + (u.val + n - v.val) % n, by omega,
            by rw [hx_succ, ← hu_def]; dsimp only [a]; omega, ?_⟩
          rw [← Nat.mod_add_mod, ← hccw_zNat s, ← hu_def, add_comm]
          exact hdist_ccw u v
        · rintro ⟨y, hlo, hhi, hmod⟩
          have hcl : v ∈ D.closedIn {u} := (hclosedIn_iff v s).2 ⟨y, hlo.le, hhi, hmod⟩
          rcases (D.mem_closedIn).1 hcl with hvu | ⟨u', hu', hadj⟩
          · rw [Finset.mem_singleton] at hvu
            subst hvu
            have h1 : x s % n = y % n := (hccw_zNat s).symm.trans hmod.symm
            rw [hx_succ, ← hu_def] at hhi
            have hyn : y < x s + n := by have := ha_lt u; omega
            have := eq_of_mod_eq_of_lt_add le_rfl (by omega) hlo.le hyn h1
            omega
          · rw [Finset.mem_singleton] at hu'
            exact hu' ▸ hadj
      -- Helper: every `y < x L` lies in a unique interval `[x s, x (s + 1))`
      have hex_bucket : ∀ y : ℕ, ∃ s : ℕ, x s ≤ y ∧ y < x (s + 1) := by
        intro y
        have hex_gt : ∃ t : ℕ, y < x t := ⟨y + 1, by
          have : ∀ m : ℕ, m ≤ x m := by
            intro m; induction m with
            | zero => simp [hx_zero]
            | succ k ih => rw [hx_succ]; have := ha_pos (zNat k); omega
          have := this (y + 1); omega⟩
        let t := @Nat.find (fun m => y < x m) (Classical.decPred _) hex_gt
        have ht_gt : y < x t := @Nat.find_spec (fun m => y < x m) (Classical.decPred _) hex_gt
        have ht_pos : 1 ≤ t := by
          by_contra h0; have : t = 0 := by omega
          rw [this, hx_zero] at ht_gt; omega
        have ht_le : x (t - 1) ≤ y := by
          have := @Nat.find_min (fun m => y < x m) (Classical.decPred _) hex_gt (t - 1)
            (by omega)
          omega
        exact ⟨t - 1, ht_le, by rwa [Nat.sub_add_cancel ht_pos]⟩
      -- Split on winding number `w = 1` vs `w ≥ 2`
      by_cases hw1 : w = 1
      · -- Winding number `1`: the cycle itself is a kernel!
        have hxL_n : x L = n := by rw [hxL_eq, hw1, one_mul]
        let K : Finset (Fin n) := Finset.univ.image z
        have hK_ind : D.IsIndep K := by
          intro u hu v hv huv
          rcases Finset.mem_image.1 hu with ⟨s₁, _, rfl⟩
          rcases Finset.mem_image.1 hv with ⟨s₂, _, rfl⟩
          have hs₂_eq : z s₂ = zNat s₂.val := by
            dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s₂.isLt).symm
          rw [hs₂_eq] at huv
          obtain ⟨y, hlo, hhi, hmod⟩ := (hadj_iff (z s₁) s₂.val).1 huv
          have hs₁_eq : z s₁ = zNat s₁.val := by
            dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s₁.isLt).symm
          rw [hs₁_eq, hccw_zNat] at hmod
          have hy_lt : y < n := hhi.trans_le ((hx_strictMono.monotone (by omega : s₂.val + 1 ≤ L)).trans_eq hxL_n)
          have hxs₁_lt : x s₁.val < n := (hx_strictMono s₁.isLt).trans_eq hxL_n
          rw [Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hxs₁_lt] at hmod
          have h1 : s₂.val < s₁.val := hx_strictMono.lt_iff_lt.1 (hmod ▸ hlo)
          have h2 : s₁.val < s₂.val + 1 := hx_strictMono.lt_iff_lt.1 (hmod ▸ hhi)
          omega
        have hK_abs : D.closedIn K = Finset.univ := by
          apply Finset.eq_univ_iff_forall.mpr
          intro v
          obtain ⟨s, hlo, hhi⟩ := hex_bucket (ccw v)
          have hs_lt : s < L := by
            by_contra hge
            have : n ≤ x s := hxL_n ▸ hx_strictMono.monotone (by omega)
            have := hccw_lt v; omega
          have hvcl : v ∈ D.closedIn {zNat s} :=
            (hclosedIn_iff v s).2 ⟨ccw v, hlo, hhi, Nat.mod_eq_of_lt (hccw_lt v)⟩
          have hz_mem : zNat s ∈ K := Finset.mem_image.2 ⟨⟨s, hs_lt⟩, Finset.mem_univ _, by
            dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hs_lt).symm⟩
          exact D.closedIn_mono (Finset.singleton_subset_iff.2 hz_mem) hvcl
        exact D.hasHalfCovGe_half_of_isKernel ⟨hK_ind, hK_abs⟩
      · -- Winding number `w ≥ 2`: back-jump `π`-cycle family `{K_s}`
        have hw2 : 2 ≤ w := by omega
        have hex_j : ∀ s : ℕ, ∃ t : ℕ, x s + n ≤ x t := fun s =>
          ⟨s + L, by rw [hx_period, hxL_eq]; nlinarith⟩
        let j : ℕ → ℕ := fun s => @Nat.find (fun t => x s + n ≤ x t) (Classical.decPred _) (hex_j s)
        have hj_ge : ∀ s : ℕ, x s + n ≤ x (j s) := fun s =>
          @Nat.find_spec (fun t => x s + n ≤ x t) (Classical.decPred _) (hex_j s)
        have hj_le : ∀ s t : ℕ, x s + n ≤ x t → j s ≤ t := fun s t ht =>
          @Nat.find_min' (fun t => x s + n ≤ x t) (Classical.decPred _) (hex_j s) t ht
        have hj_ge2 : ∀ s : ℕ, s + 2 ≤ j s := fun s => by
          by_contra hlt
          have hle : j s ≤ s + 1 := by omega
          have h1 : x (j s) ≤ x (s + 1) := hx_strictMono.monotone hle
          have h2 : x (s + 1) = x s + a (zNat s) := hx_succ s
          have h3 := ha_lt (zNat s)
          have h4 := hj_ge s
          omega
        have hj_prev : ∀ s : ℕ, x (j s - 1) < x s + n := fun s => by
          have h1 := hj_ge2 s
          have hmin := @Nat.find_min (fun t => x s + n ≤ x t) (Classical.decPred _)
            (hex_j s) (j s - 1) (by dsimp only [j] at h1 ⊢; omega)
          omega
        let K : Fin L → Finset (Fin n) :=
          fun s => (Finset.Ico (s.val + 1) (j s.val)).image zNat
        -- Fact 1: Every `K s` is independent by clockwise contiguity
        have hK_ind : ∀ s : Fin L, D.IsIndep (K s) := by
          intro s u hu v hv huv
          rcases Finset.mem_image.1 hu with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_image.1 hv with ⟨t₂, ht₂, rfl⟩
          rcases Finset.mem_Ico.1 ht₁ with ⟨ht₁_lo, ht₁_hi⟩
          rcases Finset.mem_Ico.1 ht₂ with ⟨ht₂_lo, ht₂_hi⟩
          have hxt₁_lt : x t₁ < x s.val + n :=
            (hx_strictMono.monotone (by omega : t₁ ≤ j s.val - 1)).trans_lt (hj_prev s.val)
          have hxt₂_lt : x t₂ < x s.val + n :=
            (hx_strictMono.monotone (by omega : t₂ ≤ j s.val - 1)).trans_lt (hj_prev s.val)
          have hxs1_le_t₁ : x (s.val + 1) ≤ x t₁ := hx_strictMono.monotone ht₁_lo
          have hxs1_le_t₂ : x (s.val + 1) ≤ x t₂ := hx_strictMono.monotone ht₂_lo
          have hxs_lt_t₁ : x s.val < x t₁ :=
            (hx_strictMono (by omega : s.val < s.val + 1)).trans_le hxs1_le_t₁
          have hxs_lt_t₂ : x s.val < x t₂ :=
            (hx_strictMono (by omega : s.val < s.val + 1)).trans_le hxs1_le_t₂
          rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
          · -- `t₁ < t₂`: clockwise from `zNat t₁`, we reach `zNat s` strictly before `zNat t₂`
            have hxt₁_lt_t₂ : x t₁ < x t₂ := hx_strictMono h12
            -- Compute clockwise distances directly from `x t₁, x t₂, x s`
            have hcw_eq : ∀ (p q : ℕ), x p < x q → x q < x p + n →
                ((zNat p).val + n - (zNat q).val) % n = x q - x p := by
              intro p q hpq hdiff
              have h1 := hdist_ccw (zNat p) (zNat q)
              rw [hccw_zNat p, hccw_zNat q] at h1
              have h2 : (x p % n + ((zNat p).val + n - (zNat q).val) % n) % n =
                  (x p % n + (x q - x p)) % n := by
                rw [add_comm, h1, Nat.mod_add_mod, Nat.add_sub_cancel' hpq.le]
              exact eq_of_add_mod_eq (Nat.mod_lt _ hn_pos) (by omega) h2
            have hd_ts : ((zNat s.val).val + n - (zNat t₁).val) % n = x t₁ - x s.val :=
              hcw_eq s.val t₁ hxs_lt_t₁ hxt₁_lt
            have hd_t2t1 : ((zNat t₁).val + n - (zNat t₂).val) % n = x t₂ - x t₁ :=
              hcw_eq t₁ t₂ hxt₁_lt_t₂ (by omega)
            have hd_t1t2 : ((zNat t₂).val + n - (zNat t₁).val) % n = n - (x t₂ - x t₁) := by
              have hsum : ((zNat t₁).val + n - (zNat t₂).val) % n +
                  ((zNat t₂).val + n - (zNat t₁).val) % n = n := by
                have hne : (zNat t₁).val ≠ (zNat t₂).val := by
                  intro heq
                  have h0 : ((zNat t₁).val + n - (zNat t₂).val) % n = 0 := by
                    rw [heq, Nat.add_sub_cancel_left, Nat.mod_self]
                  omega
                have hm1 := mod_dist_eq (zNat t₂).isLt (zNat t₁).isLt
                have hm2 := mod_dist_eq (zNat t₁).isLt (zNat t₂).isLt
                split_ifs at hm1 hm2 <;> omega
              omega
            have hout12 := (hOut (zNat t₁) (zNat t₂)).1 huv
            have hts_adj : D.adj (zNat t₁) (zNat s.val) :=
              (hOut (zNat t₁) (zNat s.val)).2 ⟨by omega, by omega⟩
            obtain ⟨y, hylo, hyhi, hymod⟩ := (hadj_iff (zNat t₁) s.val).1 hts_adj
            rw [hccw_zNat t₁] at hymod
            have hyn : y < x s.val + n := by rw [hx_succ] at hyhi; have := ha_lt (zNat s.val); omega
            have hy_eq : x t₁ = y :=
              eq_of_mod_eq_of_lt_add hxs_lt_t₁.le hxt₁_lt hylo.le hyn hymod.symm
            omega
          · exact D.loopless _ huv
          · -- `t₂ < t₁`: `x (t₂ + 1) ≤ x t₁ < x t₂ + n`, contradicting `zNat t₁ → zNat t₂`
            obtain ⟨y, hylo, hyhi, hymod⟩ := (hadj_iff (zNat t₁) t₂).1 huv
            rw [hccw_zNat t₁] at hymod
            have hxt21_le_t1 : x (t₂ + 1) ≤ x t₁ := hx_strictMono.monotone (show t₂ + 1 ≤ t₁ by omega)
            have hxt1_lt_t2n : x t₁ < x t₂ + n := by omega
            have hyn : y < x t₂ + n := by rw [hx_succ] at hyhi; have := ha_lt (zNat t₂); omega
            have hy_eq : x t₁ = y :=
              eq_of_mod_eq_of_lt_add (by omega) hxt1_lt_t2n hylo.le hyn hymod.symm
            omega
        -- Fact 2: Coverage of `[x (s + 1), x (j s))` by `B(K s)`
        have hK_cov_interval : ∀ (s : Fin L) (v : Fin n) (y : ℕ),
            x (s.val + 1) ≤ y → y < x (j s.val) → y % n = ccw v → v ∈ D.closedIn (K s) := by
          intro s v y hlo hhi hmod
          obtain ⟨t, htlo, hthi⟩ := hex_bucket y
          have ht_ge : s.val + 1 ≤ t := by
            by_contra hlt
            have : x (t + 1) ≤ x (s.val + 1) := hx_strictMono.monotone (show t + 1 ≤ s.val + 1 by omega)
            omega
          have ht_lt : t < j s.val := by
            by_contra hge
            have : x (j s.val) ≤ x t := hx_strictMono.monotone (show j s.val ≤ t by omega)
            omega
          have hvcl : v ∈ D.closedIn {zNat t} := (hclosedIn_iff v t).2 ⟨y, htlo, hthi, hmod⟩
          have hz_mem : zNat t ∈ K s := Finset.mem_image.2 ⟨t, Finset.mem_Ico.2 ⟨ht_ge, ht_lt⟩, rfl⟩
          exact D.closedIn_mono (Finset.singleton_subset_iff.2 hz_mem) hvcl
        -- Fact 3: If some `z s ∉ D.inN (K s)`, then `insert (z s) (K s)` is a kernel!
        by_cases hex_not_in : ∃ s : Fin L, z s ∉ D.inN (K s)
        · obtain ⟨s, hs_not_in⟩ := hex_not_in
          have hzs_eq : z s = zNat s.val := by
            dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s.isLt).symm
          have hkern_ins : D.IsKernel (insert (z s) (K s)) := by
            refine ⟨?_, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
            · intro u hu v hv hadj
              rcases Finset.mem_insert.1 hu with huz | huK
              · rcases Finset.mem_insert.1 hv with hvz | hvK
                · rw [huz, hvz] at hadj; exact D.loopless _ hadj
                · rw [huz] at hadj; exact hs_not_in ((D.mem_inN).2 ⟨v, hvK, hadj⟩)
              · rcases Finset.mem_insert.1 hv with hvz | hvK
                · rw [hvz, hzs_eq] at hadj
                  rcases Finset.mem_image.1 huK with ⟨t, ht, rfl⟩
                  rcases Finset.mem_Ico.1 ht with ⟨htlo, hthi⟩
                  obtain ⟨y, hylo, hyhi, hymod⟩ := (hadj_iff (zNat t) s.val).1 hadj
                  rw [hccw_zNat t] at hymod
                  have hxt_lt : x t < x s.val + n :=
                    (hx_strictMono.monotone (show t ≤ j s.val - 1 by omega)).trans_lt (hj_prev s.val)
                  have hxs1_le : x (s.val + 1) ≤ x t := hx_strictMono.monotone htlo
                  have hxs_lt : x s.val < x t :=
                    (hx_strictMono (show s.val < s.val + 1 by omega)).trans_le hxs1_le
                  have hyn : y < x s.val + n := by
                    rw [hx_succ] at hyhi; have := ha_lt (zNat s.val); omega
                  have hy_eq : x t = y :=
                    eq_of_mod_eq_of_lt_add hxs_lt.le hxt_lt hylo.le hyn hymod.symm
                  omega
                · exact hK_ind s u huK v hvK hadj
            · -- Every `v` has a lift `y ∈ [x s, x s + n) ⊆ [x s, x (j s))`
              let y : ℕ := x s.val + ((ccw v + n - x s.val % n) % n)
              have hy_lo : x s.val ≤ y := by omega
              have hy_lt : y < x s.val + n := by
                have := Nat.mod_lt (ccw v + n - x s.val % n) hn_pos; omega
              have hy_mod : y % n = ccw v := mod_add_dist_eq (hccw_lt v)
              by_cases hy1 : y < x (s.val + 1)
              · have hvcl : v ∈ D.closedIn {zNat s.val} := (hclosedIn_iff v s.val).2 ⟨y, hy_lo, hy1, hy_mod⟩
                rw [← hzs_eq] at hvcl
                exact D.closedIn_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) hvcl
              · have hvcl : v ∈ D.closedIn (K s) :=
                  hK_cov_interval s v y (by omega) (hy_lt.trans_le (hj_ge s.val)) hy_mod
                exact D.closedIn_mono (Finset.subset_insert _ _) hvcl
          exact D.hasHalfCovGe_half_of_isKernel hkern_ins
        · -- Fact 4: `∀ s : Fin L, z s ∈ D.inN (K s)` → uniform average over `{K_s}` gives `≥ 1 / 2`!
          push Not at hex_not_in
          have hj_strict : ∀ s : Fin L, x s.val + n + 1 ≤ x (j s.val) := by
            intro s
            have hzs_eq : z s = zNat s.val := by
              dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s.isLt).symm
            rcases (D.mem_inN).1 (hex_not_in s) with ⟨u, huK, hadj⟩
            rcases Finset.mem_image.1 huK with ⟨t, ht, rfl⟩
            rcases Finset.mem_Ico.1 ht with ⟨htlo, hthi⟩
            obtain ⟨y, hylo, hyhi, hymod⟩ := (hadj_iff (z s) t).1 hadj
            rw [hzs_eq, hccw_zNat s.val] at hymod
            have hxs_lt_y : x s.val < y :=
              (hx_strictMono (show s.val < t by omega)).trans hylo
            have hy_ge_n : x s.val + n ≤ y := by
              by_contra hlt
              have hy_eq : x s.val = y :=
                eq_of_mod_eq_of_lt_add le_rfl (by omega) hxs_lt_y.le (by omega) hymod.symm
              omega
            have hle : x (t + 1) ≤ x (j s.val) := hx_strictMono.monotone (show t + 1 ≤ j s.val by omega)
            omega
          have hK_qk : ∀ s : Fin L, D.IsQuasiKernel (K s) := by
            intro s
            refine ⟨hK_ind s, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
            let y : ℕ := x s.val + ((ccw v + n - x s.val % n) % n)
            have hy_lo : x s.val ≤ y := by omega
            have hy_lt : y < x s.val + n := by
              have := Nat.mod_lt (ccw v + n - x s.val % n) hn_pos; omega
            have hy_mod : y % n = ccw v := mod_add_dist_eq (hccw_lt v)
            by_cases hy1 : y < x (s.val + 1)
            · have hvcl : v ∈ D.closedIn {zNat s.val} := (hclosedIn_iff v s.val).2 ⟨y, hy_lo, hy1, hy_mod⟩
              have hzs_eq : z s = zNat s.val := by
                dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s.isLt).symm
              rw [← hzs_eq] at hvcl
              have hzs_cl : z s ∈ D.closedIn (K s) := D.inN_subset_closedIn (K s) (hex_not_in s)
              exact D.closedIn_mono (Finset.singleton_subset_iff.2 hzs_cl) hvcl
            · exact D.subset_closedIn _
                (hK_cov_interval s v y (by omega) (hy_lt.trans_le (hj_ge s.val)) hy_mod)
          -- Universal-Cover Block-Cancellation Counting Lemma for every vertex `v : Fin n`
          have hblock_cancel : ∀ v : Fin n,
              2 * (Finset.univ.filter fun s : Fin L => v ∉ D.closedIn (K s)).card +
              (Finset.univ.filter fun s : Fin L => v ∈ K s).card ≤ L := by
            intro v
            -- Construct the `w` lifts `y k = ccw v + k * n` and their unique bucket indices `b k`
            have hbucket_lt : ∀ k : ℕ, k < w →
                ∃ s : ℕ, s < L ∧ x s ≤ ccw v + k * n ∧ ccw v + k * n < x (s + 1) := by
              intro k hk
              obtain ⟨s, hlo, hhi⟩ := hex_bucket (ccw v + k * n)
              have hs_lt : s < L := by
                by_contra hge
                have h1 : w * n ≤ x s := hxL_eq ▸ hx_strictMono.monotone (by omega)
                have h2 := hccw_lt v
                have h3 : (k + 1) * n ≤ w * n := Nat.mul_le_mul_right n (by omega)
                nlinarith
              exact ⟨s, hs_lt, hlo, hhi⟩
            choose b hb_lt hb_lo hb_hi using hbucket_lt
            -- Extended sequence `B : ℕ → ℕ` with `B k = b k` for `k < w`, `B w = b 0 + L`
            let B : ℕ → ℕ := fun k => if hk : k < w then b k hk else b 0 (by omega) + L
            have hB_lo : ∀ k : ℕ, k ≤ w → x (B k) ≤ ccw v + k * n := fun k hk => by
              dsimp only [B]
              split_ifs with hlt
              · exact hb_lo k hlt
              · have hkw : k = w := by omega
                subst hkw
                rw [hx_period, hxL_eq]
                have := hb_lo 0 (by omega); omega
            have hB_hi : ∀ k : ℕ, k ≤ w → ccw v + k * n < x (B k + 1) := fun k hk => by
              dsimp only [B]
              split_ifs with hlt
              · exact hb_hi k hlt
              · have hkw : k = w := by omega
                subst hkw
                have : b 0 (by omega) + L + 1 = (b 0 (by omega) + 1) + L := by omega
                rw [this, hx_period, hxL_eq]
                have := hb_hi 0 (by omega); omega
            have hB_strict : ∀ k : ℕ, k < w → B k < B (k + 1) := fun k hk => by
              have h1 : x (B k) ≤ ccw v + k * n := hB_lo k (by omega)
              have h2 : ccw v + (k + 1) * n < x (B (k + 1) + 1) := hB_hi (k + 1) (by omega)
              -- Check `B k < B (k + 1)` using `x (B k + 1) - x (B k) = a _ < n`
              have h3 : x (B k + 1) = x (B k) + a (zNat (B k)) := hx_succ (B k)
              have h4 : a (zNat (B k)) < n := ha_lt (zNat (B k))
              have h5 : x (B k + 1) < x (B (k + 1) + 1) := by
                have : ccw v + k * n + n = ccw v + (k + 1) * n := by ring
                omega
              have h6 : B k + 1 < B (k + 1) + 1 := by
                by_contra hge
                have := hx_strictMono.monotone (show B (k + 1) + 1 ≤ B k + 1 by omega)
                omega
              omega
            -- Define per-index cost `cost (s : ℕ) : ℕ` on `s ∈ [B 0, B w)` via `s % L`
            let sFin : ℕ → Fin L := fun s => ⟨s % L, Nat.mod_lt _ (by omega)⟩
            let cost : ℕ → ℕ := fun s =>
              (if v ∉ D.closedIn (K (sFin s)) then 2 else 0) +
              (if v ∈ K (sFin s) then 1 else 0)
            have hsum_cost : ∑ s ∈ Finset.Ico (B 0) (B w), cost s =
                2 * (Finset.univ.filter fun s : Fin L => v ∉ D.closedIn (K s)).card +
                (Finset.univ.filter fun s : Fin L => v ∈ K s).card := by
              have hBw : B w = B 0 + L := by
                dsimp only [B]
                have h0 : 0 < w := by omega
                simp [h0]
              have hbij : (Finset.Ico (B 0) (B w)).image sFin = Finset.univ := by
                ext q
                simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_univ, iff_true, sFin]
                have hqlt := q.isLt
                have hB0_lt : B 0 < L := by
                  dsimp only [B]; simp [show 0 < w by omega, hb_lt 0 (by omega)]
                by_cases hq : B 0 ≤ q.val
                · refine ⟨q.val, ⟨hq, by omega⟩, Fin.ext (Nat.mod_eq_of_lt hqlt)⟩
                · refine ⟨q.val + L, ⟨by omega, by omega⟩,
                    Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hqlt])⟩
              have hinj : Set.InjOn sFin (Finset.Ico (B 0) (B w) : Set ℕ) := by
                intro a ha b hb heq
                rcases Finset.mem_Ico.1 ha with ⟨ha1, ha2⟩
                rcases Finset.mem_Ico.1 hb with ⟨hb1, hb2⟩
                have hmod : a % L = b % L := congrArg Fin.val heq
                have hB0_lt : B 0 < L := by
                  dsimp only [B]; simp [show 0 < w by omega, hb_lt 0 (by omega)]
                have ha_eq : a % L = if a < L then a else a - L := by
                  split_ifs with h
                  · exact Nat.mod_eq_of_lt h
                  · have h1 : a = (a - L) + L := by omega
                    conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hb_eq : b % L = if b < L then b else b - L := by
                  split_ifs with h
                  · exact Nat.mod_eq_of_lt h
                  · have h1 : b = (b - L) + L := by omega
                    conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                split_ifs at ha_eq hb_eq <;> omega
              have hsum_img : ∑ s ∈ Finset.Ico (B 0) (B w), cost s =
                  ∑ q : Fin L, ((if v ∉ D.closedIn (K q) then 2 else 0) +
                    (if v ∈ K q then 1 else 0)) := by
                rw [← hbij, Finset.sum_image hinj]
              rw [hsum_img, Finset.sum_add_distrib]
              congr 1
              · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
              · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            -- Split `[B 0, B w)` into the `w` blocks `[B k, B (k + 1))`
            have hsum_blocks : ∀ m : ℕ, m ≤ w →
                ∑ s ∈ Finset.Ico (B 0) (B m), cost s =
                ∑ k ∈ Finset.range m, ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s := by
              intro m
              induction m with
              | zero => intro _; simp
              | succ r ih =>
                intro hr
                rw [Finset.sum_range_succ, ← ih (by omega)]
                have hle1 : B 0 ≤ B r := by
                  clear ih
                  induction r with
                  | zero => exact le_rfl
                  | succ r' ihr => exact ihr (by omega) |>.trans (hB_strict r' (by omega)).le
                have hle2 : B r ≤ B (r + 1) := (hB_strict r (by omega)).le
                have hdisj : Disjoint (Finset.Ico (B 0) (B r)) (Finset.Ico (B r) (B (r + 1))) := by
                  rw [Finset.disjoint_left]
                  intro s hs1 hs2
                  rcases Finset.mem_Ico.1 hs1 with ⟨_, h1⟩
                  rcases Finset.mem_Ico.1 hs2 with ⟨h2, _⟩
                  omega
                rw [← Finset.sum_union hdisj, Finset.Ico_union_Ico_eq_Ico hle1 hle2]
            -- Key properties of `sFin s` vs `s` for any `s ∈ [B k, B (k + 1))`
            have hshift_x : ∀ s : ℕ, s < 2 * L →
                x (sFin s).val + (if s < L then 0 else w * n) = x s := fun s hs => by
              dsimp only [sFin]
              split_ifs with hlt
              · rw [Nat.mod_eq_of_lt hlt, add_zero]
              · have h1 : s = (s - L) + L := by omega
                have h2 : s % L = s - L := by
                  conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h2, ← hxL_eq, ← hx_period, ← h1]
            have hshift_j : ∀ s : ℕ, s < 2 * L →
                x (j (sFin s).val) + (if s < L then 0 else w * n) = x (j s) := fun s hs => by
              dsimp only [sFin]
              split_ifs with hlt
              · rw [Nat.mod_eq_of_lt hlt, add_zero]
              · have h1 : s = (s - L) + L := by omega
                have h2 : s % L = s - L := by
                  conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h2]
                have hj_per : j ((s - L) + L) = j (s - L) + L := by
                  have hge : x ((s - L) + L) + n ≤ x (j (s - L) + L) := by
                    rw [hx_period, hx_period]; have := hj_ge (s - L); omega
                  have hle1 : j ((s - L) + L) ≤ j (s - L) + L := hj_le _ _ hge
                  have hlt_prev : x (j (s - L) + L - 1) < x ((s - L) + L) + n := by
                    have h3 := hj_ge2 (s - L)
                    have h4 : j (s - L) + L - 1 = (j (s - L) - 1) + L := by omega
                    rw [h4, hx_period, hx_period]
                    have := hj_prev (s - L); omega
                  have hge2 : j (s - L) + L ≤ j ((s - L) + L) := by
                    by_contra hlt2
                    have hle3 : j ((s - L) + L) ≤ j (s - L) + L - 1 := by omega
                    have h4 := (hx_strictMono.monotone hle3).trans_lt hlt_prev
                    have h5 := hj_ge ((s - L) + L)
                    omega
                  omega
                conv_rhs => rw [h1, hj_per, hx_period, hxL_eq]
            have hK_eq_Ico : ∀ s : ℕ, s < 2 * L →
                K (sFin s) = (Finset.Ico (s + 1) (j s)).image zNat := fun s hs => by
              dsimp only [K, sFin]
              by_cases hlt : s < L
              · simp [Nat.mod_eq_of_lt hlt]
              · have h1 : s = (s - L) + L := by omega
                have h2 : s % L = s - L := by
                  conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hj_per : j s = j (s - L) + L := by
                  have hge : x s + n ≤ x (j (s - L) + L) := by
                    nth_rw 1 [h1]
                    rw [hx_period, hx_period]; have := hj_ge (s - L); omega
                  have hle1 : j s ≤ j (s - L) + L := hj_le s _ hge
                  have hlt_prev : x (j (s - L) + L - 1) < x s + n := by
                    have h3 := hj_ge2 (s - L)
                    have h4 : j (s - L) + L - 1 = (j (s - L) - 1) + L := by omega
                    rw [h4]
                    nth_rw 2 [h1]
                    rw [hx_period, hx_period]
                    have := hj_prev (s - L); omega
                  have hge2 : j (s - L) + L ≤ j s := by
                    by_contra hlt2
                    have hle3 : j s ≤ j (s - L) + L - 1 := by omega
                    have h4 := (hx_strictMono.monotone hle3).trans_lt hlt_prev
                    have h5 := hj_ge s
                    omega
                  omega
                rw [h2, hj_per]
                ext u
                simp only [Finset.mem_image, Finset.mem_Ico]
                constructor
                · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
                  refine ⟨t + L, ⟨by omega, by omega⟩, ?_⟩
                  dsimp only [zNat]; congr 1; exact Fin.ext (Nat.add_mod_right t L)
                · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
                  refine ⟨t - L, ⟨by omega, by omega⟩, ?_⟩
                  dsimp only [zNat]; congr 1
                  exact Fin.ext (by
                    dsimp only
                    have ht_eq : t = (t - L) + L := by omega
                    conv_rhs => rw [ht_eq, Nat.add_mod_right])
            -- Check `s < 2 * L` for all `s ∈ [B 0, B w)`
            have hB_lt_2L : ∀ k : ℕ, k ≤ w → B k < 2 * L := fun k hk => by
              dsimp only [B]
              split_ifs with hlt
              · have := hb_lt k hlt; omega
              · have := hb_lt 0 (by omega); omega
            -- Gap condition in block `k`: for `B k < s < B (k + 1)`, `v ∈ D.closedIn (K (sFin s))`!
            have hno_gap_inner : ∀ (k : ℕ) (hk : k < w) (s : ℕ),
                B k < s → s < B (k + 1) → v ∈ D.closedIn (K (sFin s)) := by
              intro k hk s hlo hhi
              have hs2L : s < 2 * L := hhi.trans (hB_lt_2L (k + 1) (by omega))
              let y' : ℕ := ccw v + (k + 1) * n
              have hy'_mod : y' % n = ccw v := by
                dsimp only [y']; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hccw_lt v)]
              have h1 : x (s + 1) ≤ y' :=
                (hx_strictMono.monotone (show s + 1 ≤ B (k + 1) by omega)).trans
                  (hB_lo (k + 1) (by omega))
              have h2 : y' < x s + n := by
                have h3 : ccw v + k * n < x (B k + 1) := hB_hi k (by omega)
                have h4 : x (B k + 1) ≤ x s := hx_strictMono.monotone (show B k + 1 ≤ s by omega)
                have : y' = ccw v + k * n + n := by dsimp only [y']; ring
                omega
              have h3 : y' < x (j s) := h2.trans_le (hj_ge s)
              -- Shift down by `w * n` if `L ≤ s`
              by_cases hsL : s < L
              · have hsf : (sFin s).val = s := Nat.mod_eq_of_lt hsL
                exact hK_cov_interval (sFin s) v y' (by rwa [hsf]) (by rwa [hsf]) hy'_mod
              · have hsh2 := hshift_j s hs2L
                have hsj : x (j (sFin s).val) + w * n = x (j s) := by
                  simp [hsL] at hsh2; exact hsh2
                have hs1x : x ((sFin s).val + 1) + w * n = x (s + 1) := by
                  have h1' : s = (s - L) + L := by omega
                  have h2' : (sFin s).val = s - L := by
                    dsimp only [sFin]
                    conv_lhs => rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h2', ← hxL_eq, ← hx_period (s - L + 1)]
                  exact congrArg x (show s - L + 1 + L = s + 1 by omega)
                have hwn_le : w * n ≤ y' := by omega
                refine hK_cov_interval (sFin s) v (y' - w * n) (by omega) (by omega) ?_
                have h4 : y' = (y' - w * n) + w * n := by omega
                have h5 : y' % n = (y' - w * n) % n := by
                  conv_lhs => rw [h4, Nat.add_mul_mod_self_right]
                rw [← h5, hy'_mod]
            -- Gap condition at block start `s = B k`: if `v ∉ D.closedIn (K (sFin (B k)))`, then
            -- `B k + 2 ≤ B (k + 1)` AND `ccw v + k * n > x (B k)` (so `v ≠ zNat (B k)`!)
            have hgap_start : ∀ (k : ℕ) (hk : k < w),
                v ∉ D.closedIn (K (sFin (B k))) →
                B k + 2 ≤ B (k + 1) ∧ x (B k) < ccw v + k * n := by
              intro k hk hgap
              have hs_ltL : B k < L := by
                dsimp only [B]; simp [hk, hb_lt k hk]
              have hsf : (sFin (B k)).val = B k := Nat.mod_eq_of_lt hs_ltL
              let y' : ℕ := ccw v + (k + 1) * n
              have hy'_mod : y' % n = ccw v := by
                dsimp only [y']; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hccw_lt v)]
              have hy'_ge_s1 : x (B k + 1) ≤ y' := by
                have h1 := hB_lo k (by omega)
                have h2 := hx_succ (B k)
                have h3 := ha_lt (zNat (B k))
                have : y' = ccw v + k * n + n := by dsimp only [y']; ring
                omega
              have hy'_ge_j : x (j (B k)) ≤ y' :=
                le_of_not_gt fun hlt =>
                  hgap (hK_cov_interval (sFin (B k)) v y' (by rwa [hsf]) (by rwa [hsf]) hy'_mod)
              have hj_le_next : j (B k) ≤ B (k + 1) := by
                by_contra hgt
                have h1 : B (k + 1) + 1 ≤ j (B k) := by omega
                have h2 := (hB_hi (k + 1) (by omega)).trans_le (hx_strictMono.monotone h1)
                omega
              have h2_le : B k + 2 ≤ B (k + 1) := (hj_ge2 (B k)).trans hj_le_next
              have hstrict_y : x (B k) < ccw v + k * n := by
                have h1 : x (B k) + n + 1 ≤ x (j (B k)) := by
                  have := hj_strict (sFin (B k)); rwa [hsf] at this
                have : y' = ccw v + k * n + n := by dsimp only [y']; ring
                omega
              exact ⟨h2_le, hstrict_y⟩
            -- Membership condition in block `k`: `v ∈ K (sFin s)` for `s ∈ [B k, B (k + 1))`
            -- forces `ccw v + (k + 1) * n = x (B (k + 1))`!
            have hmem_forces_end : ∀ (k : ℕ) (hk : k < w) (s : ℕ),
                B k ≤ s → s < B (k + 1) → v ∈ K (sFin s) →
                x (B (k + 1)) = ccw v + (k + 1) * n := by
              intro k hk s hlo hhi hmem
              have hs2L : s < 2 * L := hhi.trans (hB_lt_2L (k + 1) (by omega))
              rw [hK_eq_Ico s hs2L] at hmem
              rcases Finset.mem_image.1 hmem with ⟨t, ht, hzt⟩
              rcases Finset.mem_Ico.1 ht with ⟨htlo, hthi⟩
              have hxt_lt : x t < x s + n :=
                (hx_strictMono.monotone (show t ≤ j s - 1 by omega)).trans_lt (hj_prev s)
              have hxt_mod : x t % n = ccw v := by rw [← hccw_zNat t, hzt]
              have hxt_gt_yk : ccw v + k * n < x t := by
                have h1 := hB_hi k (by omega)
                have h2 : x (B k + 1) ≤ x t := hx_strictMono.monotone (show B k + 1 ≤ t by omega)
                omega
              have hxt_lt_yk2 : x t < ccw v + (k + 2) * n := by
                have h1 : x s < x (B (k + 1)) := hx_strictMono hhi
                have h2 := hB_lo (k + 1) (by omega)
                have : ccw v + (k + 2) * n = ccw v + (k + 1) * n + n := by ring
                omega
              -- Since `ccw v + k * n < x t < ccw v + (k + 2) * n` and `x t % n = ccw v`,
              -- we must have `x t = ccw v + (k + 1) * n`!
              have hxt_eq : x t = ccw v + (k + 1) * n := by
                have hdiv : x t = n * (x t / n) + ccw v := by
                  have := Nat.div_add_mod (x t) n
                  rw [hxt_mod] at this; exact this.symm
                have hq : x t / n = k + 1 := by
                  have h1 : k * n < n * (x t / n) := by omega
                  have h2 : n * (x t / n) < (k + 2) * n := by omega
                  have h1' : k < x t / n := by nlinarith
                  have h2' : x t / n < k + 2 := by nlinarith
                  omega
                rw [hdiv, hq]; ring
              have ht_eq : t = B (k + 1) := by
                have h1 := hB_lo (k + 1) (by omega)
                have h2 := hB_hi (k + 1) (by omega)
                have hge : B (k + 1) ≤ t := by
                  by_contra hlt
                  have : x (t + 1) ≤ x (B (k + 1)) :=
                    hx_strictMono.monotone (show t + 1 ≤ B (k + 1) by omega)
                  have : x t < x (t + 1) := hx_strictMono (show t < t + 1 by omega)
                  omega
                have hle : t ≤ B (k + 1) := by
                  by_contra hgt
                  have : x (B (k + 1) + 1) ≤ x t :=
                    hx_strictMono.monotone (show B (k + 1) + 1 ≤ t by omega)
                  omega
                omega
              rw [← ht_eq, hxt_eq]
            -- Uniqueness of `k*` with `x (B k*) = ccw v + k* * n` (by injectivity of `z`!)
            have huniq_k : ∀ k₁ k₂ : ℕ, k₁ < w → k₂ < w →
                x (B k₁) = ccw v + k₁ * n → x (B k₂) = ccw v + k₂ * n → k₁ = k₂ := by
              intro k₁ k₂ hk₁ hk₂ heq₁ heq₂
              have h1 : ccw (z ⟨B k₁, by dsimp only [B]; simp [hk₁, hb_lt k₁ hk₁]⟩) = ccw v := by
                have hzn : z ⟨B k₁, by dsimp only [B]; simp [hk₁, hb_lt k₁ hk₁]⟩ = zNat (B k₁) := by
                  dsimp only [zNat]; congr 1
                  exact Fin.ext (Nat.mod_eq_of_lt (by dsimp only [B]; simp [hk₁, hb_lt k₁ hk₁])).symm
                rw [hzn, hccw_zNat, heq₁, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hccw_lt v)]
              have h2 : ccw (z ⟨B k₂, by dsimp only [B]; simp [hk₂, hb_lt k₂ hk₂]⟩) = ccw v := by
                have hzn : z ⟨B k₂, by dsimp only [B]; simp [hk₂, hb_lt k₂ hk₂]⟩ = zNat (B k₂) := by
                  dsimp only [zNat]; congr 1
                  exact Fin.ext (Nat.mod_eq_of_lt (by dsimp only [B]; simp [hk₂, hb_lt k₂ hk₂])).symm
                rw [hzn, hccw_zNat, heq₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hccw_lt v)]
              have hzeq := hz_inj (hccw_inj (h1.trans h2.symm))
              have hBeq : B k₁ = B k₂ := congrArg Fin.val hzeq
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hmono : B k₁ < B k₂ := by
                  clear heq₁ heq₂ h1 h2 hzeq hBeq hne
                  induction k₂ with
                  | zero => omega
                  | succ m ih =>
                    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h' | rfl
                    · exact (ih (by omega) h').trans (hB_strict m (by omega))
                    · exact hB_strict k₁ (by omega)
                omega
              · have hmono : B k₂ < B k₁ := by
                  clear heq₁ heq₂ h1 h2 hzeq hBeq hne
                  induction k₁ with
                  | zero => omega
                  | succ m ih =>
                    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hgt) with h' | rfl
                    · exact (ih (by omega) h').trans (hB_strict m (by omega))
                    · exact hB_strict k₂ (by omega)
                omega
            -- Per-block sum bound:
            --   Normal block: `≤ B (k + 1) - B k`
            --   Block `k*` (with `x (B k*) = ccw v + k* * n`): `= 0 ≤ (B (k* + 1) - B k*) - 1`
            --   Predecessor block `k* - 1 mod w`: `≤ (B (k + 1) - B k) + 1`
            have hblock_le_normal : ∀ (k : ℕ) (hk : k < w),
                x (B (k + 1)) ≠ ccw v + (k + 1) * n →
                ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s ≤ B (k + 1) - B k := by
              intro k hk hne
              have hlen : B k < B (k + 1) := hB_strict k hk
              rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.2 ⟨le_rfl, hlen⟩)]
              have hrest0 : ∑ s ∈ (Finset.Ico (B k) (B (k + 1))).erase (B k), cost s = 0 := by
                refine Finset.sum_eq_zero fun s hs => ?_
                rcases Finset.mem_erase.1 hs with ⟨hsne, hsI⟩
                rcases Finset.mem_Ico.1 hsI with ⟨h1, h2⟩
                have hs_gt : B k < s := by omega
                have hnogap : v ∈ D.closedIn (K (sFin s)) := hno_gap_inner k hk s hs_gt h2
                have hnomem : v ∉ K (sFin s) := fun hm =>
                  hne (hmem_forces_end k hk s h1 h2 hm)
                simp only [cost, hnogap, hnomem, not_true_eq_false, ↓reduceIte, add_zero]
              rw [hrest0, add_zero]
              by_cases hgap : v ∉ D.closedIn (K (sFin (B k)))
              · have hnomem : v ∉ K (sFin (B k)) := fun hm => hgap (D.subset_closedIn _ hm)
                have ⟨h2le, _⟩ := hgap_start k hk hgap
                simp only [cost, hgap, hnomem, not_false_eq_true, ↓reduceIte, add_zero]
                omega
              · have hgap' : v ∈ D.closedIn (K (sFin (B k))) := not_not.1 hgap
                have hnomem : v ∉ K (sFin (B k)) := fun hm =>
                  hne (hmem_forces_end k hk (B k) le_rfl hlen hm)
                simp only [cost, hgap', hnomem, not_true_eq_false, ↓reduceIte, add_zero]
                exact Nat.zero_le _
            have hblock_le_pred : ∀ (k : ℕ) (hk : k < w),
                ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s ≤ (B (k + 1) - B k) + 1 := by
              intro k hk
              have hlen : B k < B (k + 1) := hB_strict k hk
              rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.2 ⟨le_rfl, hlen⟩)]
              have hstart_le : cost (B k) ≤ 2 := by
                by_cases hgap : v ∉ D.closedIn (K (sFin (B k)))
                · have hnomem : v ∉ K (sFin (B k)) := fun hm => hgap (D.subset_closedIn _ hm)
                  simp only [cost, hgap, hnomem, not_false_eq_true, ↓reduceIte, add_zero, le_rfl]
                · have hgap' : v ∈ D.closedIn (K (sFin (B k))) := not_not.1 hgap
                  simp only [cost, hgap', not_true_eq_false, ↓reduceIte, zero_add]
                  split_ifs <;> omega
              have hrest_le : ∑ s ∈ (Finset.Ico (B k) (B (k + 1))).erase (B k), cost s ≤
                  B (k + 1) - B k - 1 := by
                have h1 : ∑ s ∈ (Finset.Ico (B k) (B (k + 1))).erase (B k), cost s ≤
                    ∑ _s ∈ (Finset.Ico (B k) (B (k + 1))).erase (B k), 1 := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  rcases Finset.mem_erase.1 hs with ⟨hsne, hsI⟩
                  rcases Finset.mem_Ico.1 hsI with ⟨h1, h2⟩
                  have hs_gt : B k < s := by omega
                  have hnogap : v ∈ D.closedIn (K (sFin s)) := hno_gap_inner k hk s hs_gt h2
                  dsimp only [cost]; simp only [hnogap, not_true_eq_false, ↓reduceIte, zero_add]
                  split_ifs <;> omega
                have hcard : ((Finset.Ico (B k) (B (k + 1))).erase (B k)).card =
                    B (k + 1) - B k - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_Ico.2 ⟨le_rfl, hlen⟩), Nat.card_Ico]
                simpa [hcard] using h1
              omega
            have hblock_zero_star : ∀ (k : ℕ) (hk : k < w),
                x (B k) = ccw v + k * n →
                ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s = 0 := by
              intro k hk heq
              have hnext_ne : x (B (k + 1)) ≠ ccw v + (k + 1) * n := by
                intro heq2
                by_cases hk1 : k + 1 < w
                · have := huniq_k k (k + 1) hk hk1 heq heq2; omega
                · have hkw : k + 1 = w := by omega
                  rw [hkw] at heq2
                  have hB0 : x (B 0) = ccw v + 0 * n := by
                    have hBw : B w = B 0 + L := by
                      dsimp only [B]; simp [show 0 < w by omega]
                    rw [hBw, hx_period, hxL_eq] at heq2
                    omega
                  have := huniq_k k 0 hk (by omega) heq hB0
                  omega
              have hlen : B k < B (k + 1) := hB_strict k hk
              refine Finset.sum_eq_zero fun s hs => ?_
              rcases Finset.mem_Ico.1 hs with ⟨h1, h2⟩
              have hnomem : v ∉ K (sFin s) := fun hm =>
                hnext_ne (hmem_forces_end k hk s h1 h2 hm)
              have hnogap : v ∈ D.closedIn (K (sFin s)) := by
                by_cases hs_eq : s = B k
                · subst hs_eq
                  by_contra hgap
                  have ⟨_, hstrict⟩ := hgap_start k hk hgap
                  omega
                · exact hno_gap_inner k hk s (by omega) h2
              simp only [cost, hnogap, hnomem, not_true_eq_false, ↓reduceIte, add_zero]
            -- Sum block bounds over `k ∈ Finset.range w`
            have hsum_len : ∑ k ∈ Finset.range w, (B (k + 1) - B k) = L := by
              have htele : ∀ m : ℕ, m ≤ w →
                  ∑ k ∈ Finset.range m, (B (k + 1) - B k) = B m - B 0 := by
                intro m
                induction m with
                | zero => intro _; simp
                | succ r ih =>
                  intro hr
                  rw [Finset.sum_range_succ, ih (by omega)]
                  have hle1 : B 0 ≤ B r := by
                    clear ih
                    induction r with
                    | zero => exact le_rfl
                    | succ r' ihr => exact ihr (by omega) |>.trans (hB_strict r' (by omega)).le
                  have hle2 : B r ≤ B (r + 1) := (hB_strict r (by omega)).le
                  omega
              rw [htele w le_rfl]
              have hBw : B w = B 0 + L := by
                dsimp only [B]; simp [show 0 < w by omega]
              omega
            rw [← hsum_cost, hsum_blocks w le_rfl]
            rcases Classical.em (∃ k : ℕ, k < w ∧ x (B k) = ccw v + k * n) with
              ⟨kstar, hkstar, hstar_eq⟩ | hex_star
            · let kpred : ℕ := if kstar = 0 then w - 1 else kstar - 1
              have hkpred_lt : kpred < w := by dsimp only [kpred]; split_ifs <;> omega
              have hkpred_ne : kpred ≠ kstar := by dsimp only [kpred]; split_ifs <;> omega
              have hother_ne : ∀ k : ℕ, k < w → k ≠ kpred →
                  x (B (k + 1)) ≠ ccw v + (k + 1) * n := by
                intro k hk hkne heq
                by_cases hk1 : k + 1 < w
                · have h1 := huniq_k (k + 1) kstar hk1 hkstar heq hstar_eq
                  dsimp only [kpred] at hkne
                  split_ifs at hkne <;> omega
                · have hkw : k + 1 = w := by omega
                  rw [hkw] at heq
                  have hB0 : x (B 0) = ccw v + 0 * n := by
                    have hBw : B w = B 0 + L := by
                      dsimp only [B]; simp [show 0 < w by omega]
                    rw [hBw, hx_period, hxL_eq] at heq; omega
                  have h1 := huniq_k 0 kstar (by omega) hkstar hB0 hstar_eq
                  dsimp only [kpred] at hkne
                  split_ifs at hkne <;> omega
              -- Split off `kstar` and `kpred` from `Finset.range w`
              have hkstar_mem : kstar ∈ Finset.range w := Finset.mem_range.2 hkstar
              have hkpred_mem : kpred ∈ (Finset.range w).erase kstar :=
                Finset.mem_erase.2 ⟨hkpred_ne, Finset.mem_range.2 hkpred_lt⟩
              rw [← Finset.add_sum_erase _ _ hkstar_mem, ← Finset.add_sum_erase _ _ hkpred_mem]
              rw [hblock_zero_star kstar hkstar hstar_eq, zero_add]
              have hpred_b := hblock_le_pred kpred hkpred_lt
              have hrest_b : ∑ k ∈ ((Finset.range w).erase kstar).erase kpred,
                  ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s ≤
                  ∑ k ∈ ((Finset.range w).erase kstar).erase kpred, (B (k + 1) - B k) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hne_p : k ≠ kpred := (Finset.mem_erase.1 hk).1
                have hk_lt : k < w := Finset.mem_range.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2
                exact hblock_le_normal k hk_lt (hother_ne k hk_lt hne_p)
              have hlen_split : L = (B (kstar + 1) - B kstar) + (B (kpred + 1) - B kpred) +
                  ∑ k ∈ ((Finset.range w).erase kstar).erase kpred, (B (k + 1) - B k) := by
                rw [← hsum_len, ← Finset.add_sum_erase _ _ hkstar_mem,
                  ← Finset.add_sum_erase _ _ hkpred_mem]
                ring
              have hkstar_len : 1 ≤ B (kstar + 1) - B kstar := by
                have := hB_strict kstar hkstar; omega
              omega
            · push Not at hex_star
              have hall_ne : ∀ k : ℕ, k < w → x (B (k + 1)) ≠ ccw v + (k + 1) * n := by
                intro k hk heq
                by_cases hk1 : k + 1 < w
                · exact hex_star (k + 1) hk1 heq
                · have hkw : k + 1 = w := by omega
                  rw [hkw] at heq
                  have hB0 : x (B 0) = ccw v + 0 * n := by
                    have hBw : B w = B 0 + L := by
                      dsimp only [B]; simp [show 0 < w by omega]
                    rw [hBw, hx_period, hxL_eq] at heq; omega
                  exact hex_star 0 (by omega) hB0
              rw [← hsum_len]
              exact Finset.sum_le_sum fun k hk =>
                hblock_le_normal k (Finset.mem_range.1 hk) (hall_ne k (Finset.mem_range.1 hk))
          -- Average `D.halfWeight f (K s)` uniformly over `s : Fin L`
          intro f hf
          have hsum_avg : (L : ℝ) * (∑ v : Fin n, f v) ≤ 2 * ∑ s : Fin L, D.halfWeight f (K s) := by
            have hpt : ∀ (s : Fin L) (v : Fin n),
                2 * ((if v ∈ D.inN (K s) then f v else 0) +
                  (1 / 2 : ℝ) * (if v ∈ K s then f v else 0)) =
                2 * f v - ((if v ∉ D.closedIn (K s) then 2 else 0) +
                  (if v ∈ K s then 1 else 0)) * f v := by
              intro s v
              by_cases hvK : v ∈ K s
              · have hvin : v ∉ D.inN (K s) := Finset.disjoint_left.1 (D.disjoint_inN_of_isIndep (hK_ind s)) hvK
                have hvcl : v ∈ D.closedIn (K s) := D.subset_closedIn _ hvK
                simp [hvK, hvin, hvcl]; ring
              · by_cases hvin : v ∈ D.inN (K s)
                · have hvcl : v ∈ D.closedIn (K s) := D.inN_subset_closedIn _ hvin
                  simp [hvK, hvin, hvcl]
                · have hvcl : v ∉ D.closedIn (K s) := by
                    simp [closedIn, hvK, hvin]
                  simp [hvK, hvin, hvcl]
            have h2hw : ∀ s : Fin L, 2 * D.halfWeight f (K s) =
                ∑ v : Fin n, (2 * f v - ((if v ∉ D.closedIn (K s) then 2 else 0) +
                  (if v ∈ K s then 1 else 0)) * f v) := by
              intro s
              rw [halfWeight]
              have h1 : ∑ v ∈ D.inN (K s), f v = ∑ v : Fin n, if v ∈ D.inN (K s) then f v else 0 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              have h2 : ∑ v ∈ K s, f v = ∑ v : Fin n, if v ∈ K s then f v else 0 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => hpt s v
            have hrhs : 2 * ∑ s : Fin L, D.halfWeight f (K s) =
                ∑ v : Fin n, ∑ s : Fin L, (2 * f v - ((if v ∉ D.closedIn (K s) then 2 else 0) +
                  (if v ∈ K s then 1 else 0)) * f v) := by
              rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => h2hw s, Finset.sum_comm]
            rw [hrhs, Finset.mul_sum]
            refine Finset.sum_le_sum fun v _ => ?_
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_add_distrib]
            have hc1 : ∑ s : Fin L, (if v ∉ D.closedIn (K s) then (2 : ℝ) else 0) =
                2 * ((Finset.univ.filter fun s : Fin L => v ∉ D.closedIn (K s)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hc2 : ∑ s : Fin L, (if v ∈ K s then (1 : ℝ) else 0) =
                ((Finset.univ.filter fun s : Fin L => v ∈ K s).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hc1, hc2]
            have hbc : 2 * ((Finset.univ.filter fun s : Fin L => v ∉ D.closedIn (K s)).card : ℝ) +
                ((Finset.univ.filter fun s : Fin L => v ∈ K s).card : ℝ) ≤ (L : ℝ) := by
              exact_mod_cast hblock_cancel v
            have hfv := hf v
            nlinarith
          have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
          obtain ⟨s₀, _, hs₀max⟩ := (Finset.univ : Finset (Fin L)).exists_max_image
            (fun s => D.halfWeight f (K s)) Finset.univ_nonempty
          have hle_max : ∑ s : Fin L, D.halfWeight f (K s) ≤ (L : ℝ) * D.halfWeight f (K s₀) := by
            calc ∑ s : Fin L, D.halfWeight f (K s)
                ≤ ∑ _s : Fin L, D.halfWeight f (K s₀) :=
                  Finset.sum_le_sum fun s _ => hs₀max s (Finset.mem_univ s)
              _ = (L : ℝ) * D.halfWeight f (K s₀) := by simp
          have hL_real_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
          exact ⟨K s₀, hK_qk s₀, by nlinarith⟩

end RoundDigraphs

/-! ## Target-Level Quadruple Strong-Prime Equivalence & Paper 2 Coupled-Polytope Wrappers -/

section StrongPrimeAndPaper2CoupledPolytope

/-- **Target-Level Localized Trimming Equivalence (`ES-QK`):**
`2 * q_2(D) ≤ n` holds for all finite sink-free digraphs if and only if `HasCovGe D (1 / 2)` holds
for all finite sink-free digraphs. -/
theorem sinkFree_hasCovGe_half_iff_q2_le_half :
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n) ↔
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.SinkFree → D.HasCovGe (1 / 2 : ℝ)) := by
  constructor
  · intro h n D hSF
    exact Digraph.sinkFree_hasCovGe_half_of_forall_q2 h D hSF
  · intro h n D hSF
    simpa using D.sinkFree_q2_le_half_of_hasCovGe_half hSF (h n D hSF)

/-- **Target-Level Quadruple Universal Strong-Prime Equivalence (`ES-QK`):**
The following four universal `ES-QK` assertions over all finite loopless digraphs are equivalent:
1. **(SF-Q2):** `2 * q_2(D) ≤ |V(D)|` for every finite sink-free digraph `D`;
2. **(COV-SC):** `HasCovGe D (1 / 2)` for every finite strongly connected digraph `D`;
3. **(HS-ALL):** `HasHalfCovGe D (1 / 2)` for every finite digraph `D` (sinks allowed);
4. **(HS-SP):** `HasHalfCovGe D (1 / 2)` for every finite strongly connected prime digraph `D`.
Derived directly from the parametric Core theorems `universal_strong_prime_affine_equivalence`,
`universal_sc_cov_equivalence`, blow-up renormalization, and localized trimming. -/
theorem quadruple_universal_strong_prime_equivalence :
    let SF_Q2 := ∀ (n : ℕ) (D : Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n
    let COV_SC := ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsStronglyConnected → D.HasCovGe (1 / 2 : ℝ)
    let HS_ALL := ∀ (n : ℕ) (D : Digraph (Fin n)), D.HasHalfCovGe (1 / 2 : ℝ)
    let HS_SP := ∀ (n : ℕ) (D : Digraph (Fin n)),
      D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe (1 / 2 : ℝ)
    (SF_Q2 ↔ COV_SC) ∧ (COV_SC ↔ HS_ALL) ∧ (HS_ALL ↔ HS_SP) := by
  intro SF_Q2 COV_SC HS_ALL HS_SP
  have hSF_to_HS : SF_Q2 → HS_ALL := by
    intro hSF n D
    apply Digraph.hasHalfCovGe_of_forall_blowup_cov D
    intro k hk
    let G := D.prodLex (Digraph.rotTournament k)
    have hGSF : G.SinkFree :=
      Digraph.prodLex_sinkFree_of_right D (Digraph.rotTournament_sinkFree hk)
    exact Digraph.sinkFree_hasCovGe_half_of_forall_q2 hSF G hGSF
  have hHS_to_COV : HS_ALL → COV_SC := fun h n D _ => D.hasCovGe_of_hasHalfCovGe (h n D)
  have hCOV_to_SF : COV_SC → SF_Q2 := by
    intro hCOV n D hSF
    have hAll : ∀ (m : ℕ) (G : Digraph (Fin m)), G.HasCovGe (1 / 2 : ℝ) :=
      (Digraph.universal_sc_cov_equivalence (θ := 1 / 2) (by norm_num)).2 hCOV
    simpa using D.sinkFree_q2_le_half_of_hasCovGe_half hSF (hAll n D)
  have hHS_iff_SP : HS_ALL ↔ HS_SP :=
    Digraph.universal_strong_prime_affine_equivalence (lam := 1 / 2) (by norm_num)
  exact ⟨⟨fun h => hHS_to_COV (hSF_to_HS h), hCOV_to_SF⟩,
    ⟨fun h => hSF_to_HS (hCOV_to_SF h), hHS_to_COV⟩,
    hHS_iff_SP⟩

/-- **Paper 2 One-Parameter Affine Coupled-Polytope Substitution Theorem (`λ ∈ [0, 1]`):**
Exact coupled-polytope equality and attainment for `γ_cov^(λ)(B[H])` on arbitrary nonempty
lexicographic substitutions `B[H]`. -/
theorem paper2_affine_coupled_polytope_substitution
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (B.lex H).gammaAffineCov lam =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' univ_sigma_nonempty fun x : Σ i, α i =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal (H x.1) lam (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal (H x.1) lam (σ x.1) x.2} ∧
    (∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
      ∀ x : Σ i, α i,
        (B.lex H).gammaAffineCov lam ≤
          baseInProb B μ x.1 +
          baseStrictProb B μ x.1 * affineMarginal (H x.1) lam (π x.1) x.2 +
          baseBypassProb B μ x.1 * affineMarginal (H x.1) lam (σ x.1) x.2) :=
  ⟨lex_gammaAffineCov_coupled_polytope_eq B H hlam0 hlam1,
    (lex_gammaAffineCov_coupled_polytope_attained B H hlam0 hlam1).1⟩

/-- **Paper 2 Full-Credit Coupled-Polytope Substitution Theorem (`λ = 1`):**
Exact coupled-polytope characterization and attainment of `γ_cov(B[H])`. -/
theorem paper2_full_cov_coupled_polytope_substitution
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) :
    (B.lex H).gammaCov =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' univ_sigma_nonempty fun x : Σ i, α i =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal (H x.1) 1 (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal (H x.1) 1 (σ x.1) x.2} ∧
    (∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
      ∀ x : Σ i, α i,
        (B.lex H).gammaCov ≤
          baseInProb B μ x.1 +
          baseStrictProb B μ x.1 * affineMarginal (H x.1) 1 (π x.1) x.2 +
          baseBypassProb B μ x.1 * affineMarginal (H x.1) 1 (σ x.1) x.2) := by
  rw [← (B.lex H).gammaAffineCov_one]
  exact paper2_affine_coupled_polytope_substitution B H zero_le_one le_rfl

/-- **Paper 2 Half-Credit Coupled-Polytope Substitution Theorem (`λ = 1 / 2`):**
Exact coupled-polytope characterization and attainment of `γ_cov^(1/2)(B[H])`, closing Paper 2's
half-self-credit coupled-polytope maximization theorem for arbitrary nonempty fiber-varying
lexicographic substitutions. -/
theorem paper2_half_cov_coupled_polytope_substitution
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) :
    (B.lex H).gammaHalfCov =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' univ_sigma_nonempty fun x : Σ i, α i =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (σ x.1) x.2} ∧
    (∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
      ∀ x : Σ i, α i,
        (B.lex H).gammaHalfCov ≤
          baseInProb B μ x.1 +
          baseStrictProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
          baseBypassProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (σ x.1) x.2) := by
  rw [← (B.lex H).gammaAffineCov_half]
  exact paper2_affine_coupled_polytope_substitution B H (by norm_num) (by norm_num)

/-- **Paper 2 Uniform Blow-Up Half-Credit Coupled-Polytope Theorem (`B.prodLex H`, `λ = 1 / 2`).** -/
theorem paper2_prodLex_half_cov_coupled_polytope_substitution
    {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W]
    (B : Digraph V) (H : Digraph W) :
    (B.prodLex H).gammaHalfCov =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : V → ProbLaw H.QKSub) (σ : V → ProbLaw H.IndepSub),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : V × W =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal H (1 / 2) (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal H (1 / 2) (σ x.1) x.2} :=
  prodLex_gammaHalfCov_coupled_polytope_eq B H

end StrongPrimeAndPaper2CoupledPolytope

/-! ## Fractional Dichromatic & Directed-Cycle Blowup `ES-QK` Transfer Closures -/

section FractionalDichromaticES

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`ES-QK` Transfer from Asymmetric Fractional Dichromatic Bound `vecChiF(D.asym) ≤ 2`:**
Every nonempty sink-free digraph `D` (digons allowed) with `D.asym.vecChiF ≤ 2` satisfies
`HasCovGe D (1 / 2)`, `1 / 2 ≤ gammaCov D`, and `2 * q_2(D) ≤ |V|`. -/
theorem es_qk_of_asym_vecChiF_le_two [Nonempty V] (D : Digraph V)
    (hsf : D.SinkFree) (hchi : D.asym.vecChiF ≤ 2) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧ 2 * D.q2 ≤ Fintype.card V := by
  have hcov : D.HasCovGe (1 / 2 : ℝ) :=
    D.hasCovGe_inv_of_asym_hasFracAcyclicCover (by norm_num)
      ((D.asym.hasFracAcyclicCover_iff_vecChiF_le 2).2 hchi)
  exact ⟨hcov, (D.hasCovGe_iff_le_gammaCov (1 / 2)).1 hcov,
    D.sinkFree_q2_le_half_of_hasCovGe_half hsf hcov⟩

/-- **`ES-QK` Transfer from `vecChiF(D) ≤ 2`.** -/
theorem es_qk_of_vecChiF_le_two [Nonempty V] (D : Digraph V)
    (hsf : D.SinkFree) (hchi : D.vecChiF ≤ 2) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧ 2 * D.q2 ≤ Fintype.card V :=
  es_qk_of_asym_vecChiF_le_two D hsf
    ((vecChiF_mono_subdigraph (D₁ := D.asym) (D₂ := D) (fun _ _ h => h.1)).trans hchi)

/-- **Directed-Cycle Blowup Coverage Transfer (`k ≥ 2`, digons & spanning subdigraphs allowed):**
If `D.asym` is a spanning subdigraph of `C_k[H_0, ..., H_{k-1}]` (`k ≥ 2`, nonempty fibers `H_i`),
then setting `T = max (max_i vecChiF(H_i), (∑_i vecChiF(H_i)) / (k - 1))`, we have
`D.asym.vecChiF ≤ T`, `D.HasCovGe (1 / T)`, and `1 / T ≤ D.gammaCov`. -/
theorem es_qk_cov_of_asym_subdigraph_dirCycle_lex {k : ℕ} (hk : 2 ≤ k)
    {α : Fin k → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (H : ∀ i : Fin k, Digraph (α i))
    (D : Digraph (Σ i : Fin k, α i))
    (hsub : ∀ x y, D.asym.adj x y → ((dirCycle k).lex H).adj x y) :
    let T : ℝ := max (Finset.univ.sup' (univ_fin_nonempty hk) (fun i => (H i).vecChiF))
      ((∑ i : Fin k, (H i).vecChiF) / ((k : ℝ) - 1))
    D.asym.vecChiF ≤ T ∧ D.HasCovGe (1 / T) ∧ 1 / T ≤ D.gammaCov := by
  have : Nonempty (Σ i : Fin k, α i) := ⟨⟨⟨0, by omega⟩, Classical.arbitrary _⟩⟩
  intro T
  have hle : D.asym.vecChiF ≤ T := by
    calc D.asym.vecChiF ≤ ((dirCycle k).lex H).vecChiF := vecChiF_mono_subdigraph hsub
      _ = T := dirCycle_lex_vecChiF_eq hk H
  have hTpos : 0 < T := lt_of_lt_of_le D.asym.vecChiF_pos hle
  have hcov : D.HasCovGe (1 / T) :=
    D.hasCovGe_inv_of_asym_hasFracAcyclicCover hTpos
      ((D.asym.hasFracAcyclicCover_iff_vecChiF_le T).2 hle)
  exact ⟨hle, hcov, (D.hasCovGe_iff_le_gammaCov (1 / T)).1 hcov⟩

/-- **`ES-QK` Directed-Cycle Blowup Closure (`k ≥ 2`, digons & spanning subdigraphs allowed):**
If `D` is sink-free, `D.asym` is a spanning subdigraph of `C_k[H_0, ..., H_{k-1}]` (`k ≥ 2`),
every fiber satisfies `vecChiF(H_i) ≤ 2`, and `∑_i vecChiF(H_i) ≤ 2 * (k - 1)`, then
`D.HasCovGe (1 / 2)`, `1 / 2 ≤ D.gammaCov`, and `2 * D.q2 ≤ |V(D)|`. -/
theorem es_qk_of_asym_subdigraph_dirCycle_lex {k : ℕ} (hk : 2 ≤ k)
    {α : Fin k → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (H : ∀ i : Fin k, Digraph (α i))
    (D : Digraph (Σ i : Fin k, α i))
    (hsf : D.SinkFree)
    (hsub : ∀ x y, D.asym.adj x y → ((dirCycle k).lex H).adj x y)
    (hfib : ∀ i : Fin k, (H i).vecChiF ≤ 2)
    (hsum : ∑ i : Fin k, (H i).vecChiF ≤ 2 * ((k : ℝ) - 1)) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧
      2 * D.q2 ≤ Fintype.card (Σ i : Fin k, α i) := by
  have : Nonempty (Σ i : Fin k, α i) := ⟨⟨⟨0, by omega⟩, Classical.arbitrary _⟩⟩
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hT_le2 :
      max (Finset.univ.sup' (univ_fin_nonempty hk) (fun i => (H i).vecChiF))
          ((∑ i : Fin k, (H i).vecChiF) / ((k : ℝ) - 1)) ≤ 2 := by
    apply max_le
    · exact Finset.sup'_le _ _ fun i _ => hfib i
    · rw [div_le_iff₀ hk1_pos]; exact hsum
  have hchi : D.asym.vecChiF ≤ 2 :=
    (es_qk_cov_of_asym_subdigraph_dirCycle_lex hk H D hsub).1.trans hT_le2
  exact es_qk_of_asym_vecChiF_le_two D hsf hchi

/-- Direct `ES-QK` closure for any directed-cycle lexicographic blowup `C_k[H_0, ..., H_{k-1}]`
(`k ≥ 2`) satisfying `vecChiF(H_i) ≤ 2` and `∑_i vecChiF(H_i) ≤ 2 * (k - 1)`. -/
theorem es_qk_of_dirCycle_lex {k : ℕ} (hk : 2 ≤ k)
    {α : Fin k → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (H : ∀ i : Fin k, Digraph (α i))
    (hfib : ∀ i : Fin k, (H i).vecChiF ≤ 2)
    (hsum : ∑ i : Fin k, (H i).vecChiF ≤ 2 * ((k : ℝ) - 1)) :
    ((dirCycle k).lex H).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ ((dirCycle k).lex H).gammaCov ∧
    2 * ((dirCycle k).lex H).q2 ≤ Fintype.card (Σ i : Fin k, α i) := by
  have hsf : ((dirCycle k).lex H).SinkFree := by
    intro ⟨i, _⟩
    obtain ⟨j, hij⟩ := dirCycle_sinkFree hk i
    exact ⟨⟨j, Classical.arbitrary (α j)⟩, Or.inl hij⟩
  exact es_qk_of_asym_subdigraph_dirCycle_lex hk H ((dirCycle k).lex H) hsf
    (fun _ _ h => h.1) hfib hsum

/-- Exact evaluation on the 5-vertex tournament `C_3[1, C_3, 1]` via `dirCycle_lex_vecChiF_eq`:
`vecChiF(C_3[1, C_3, 1]) = 7 / 4`, yielding `HasCovGe (4 / 7)` and `2 * q_2 ≤ 5`. -/
theorem cycle3_blowup_1_C3_1_vecChiF :
    let α : Fin 3 → Type := fun i => Fin (if i = 1 then 3 else 1)
    let H : ∀ i : Fin 3, Digraph (α i) := fun i =>
      if h : i = 1 then h ▸ dirCycle 3 else Digraph.empty (α i)
    let D := (dirCycle 3).lex H
    D.vecChiF = 7 / 4 ∧ D.HasCovGe (4 / 7 : ℝ) ∧ 2 * D.q2 ≤ Fintype.card (Σ i : Fin 3, α i) := by
  let α : Fin 3 → Type := fun i => Fin (if i = 1 then 3 else 1)
  have : ∀ i : Fin 3, Nonempty (α i) := fun i => ⟨⟨0, by split_ifs <;> omega⟩⟩
  let H : ∀ i : Fin 3, Digraph (α i) := fun i =>
    if h : i = 1 then h ▸ dirCycle 3 else Digraph.empty (α i)
  have hH_empty : ∀ (i : Fin 3), i ≠ 1 → (H i).vecChiF = 1 := by
    intro i hi
    apply le_antisymm
    · rw [← (H i).hasFracAcyclicCover_iff_vecChiF_le]
      let f : Finset (α i) → ℝ := fun S => if S = Finset.univ then 1 else 0
      have hf_nn : ∀ S : Finset (α i), 0 ≤ f S := fun S => by
        by_cases hS : S = Finset.univ <;> simp [f, hS]
      refine ⟨f, hf_nn, ?_, ?_, ?_⟩
      · intro S _ v _ htr
        have htr_false : ∀ a b : α i,
            Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ (H i).adj x y) a b → False := by
          intro a b h
          induction h with
          | single hab =>
            have hE : H i = Digraph.empty (α i) := by simp [H, hi]
            have hadj := hab.2.2
            rw [hE] at hadj
            exact hadj
          | tail _ _ ih => exact ih
        exact htr_false v v htr
      · dsimp only [f]
        rw [Finset.sum_ite_eq']
        simp
      · intro v
        have hmem : (Finset.univ : Finset (α i)) ∈
            Finset.univ.filter (fun S : Finset (α i) => v ∈ S) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ v⟩
        have h1 : (1 : ℝ) = f Finset.univ := by simp [f]
        rw [h1]
        exact Finset.single_le_sum (f := f) (fun S _ => hf_nn S) hmem
    · exact (H i).one_le_vecChiF
  have hH0 : (H 0).vecChiF = 1 := hH_empty 0 (by decide)
  have hH2 : (H 2).vecChiF = 1 := hH_empty 2 (by decide)
  have hH1 : (H 1).vecChiF = 3 / 2 := by
    have h1 : H 1 = dirCycle 3 := by simp [H]
    have hdir := dirCycle_vecChiF_eq (k := 3) (by omega)
    norm_num at hdir
    simpa [h1] using hdir
  have hchi : ((dirCycle 3).lex H).vecChiF = 7 / 4 := by
    rw [dirCycle_lex_vecChiF_eq (by omega) H]
    have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hsum : ∑ i : Fin 3, (H i).vecChiF = 7 / 2 := by
      rw [huniv3]
      simp [hH0, hH1, hH2]
      norm_num
    have hsup : Finset.univ.sup' (univ_fin_nonempty (k := 3) (by omega))
        (fun i : Fin 3 => (H i).vecChiF) = 3 / 2 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ => ?_
        fin_cases i
        · change (H 0).vecChiF ≤ 3 / 2; rw [hH0]; norm_num
        · change (H 1).vecChiF ≤ 3 / 2; rw [hH1]
        · change (H 2).vecChiF ≤ 3 / 2; rw [hH2]; norm_num
      · rw [← hH1]
        exact Finset.le_sup' (fun i : Fin 3 => (H i).vecChiF) (Finset.mem_univ 1)
    rw [hsum, hsup]
    norm_num
  have hcov : ((dirCycle 3).lex H).HasCovGe (4 / 7 : ℝ) := by
    have h1 := ((dirCycle 3).lex H).hasCovGe_inv_of_hasFracAcyclicCover (θ := 7 / 4) (by norm_num)
      ((((dirCycle 3).lex H).hasFracAcyclicCover_iff_vecChiF_le (7 / 4)).2 hchi.le)
    norm_num at h1
    exact h1
  have hsf : ((dirCycle 3).lex H).SinkFree := by
    intro ⟨i, _⟩
    obtain ⟨j, hij⟩ := dirCycle_sinkFree (k := 3) (by omega) i
    exact ⟨⟨j, Classical.arbitrary (α j)⟩, Or.inl hij⟩
  have hq2 : 2 * ((dirCycle 3).lex H).q2 ≤ Fintype.card (Σ i : Fin 3, α i) :=
    ((dirCycle 3).lex H).sinkFree_q2_le_half_of_hasCovGe_half hsf
      (((dirCycle 3).lex H).hasCovGe_mono hcov (by norm_num))
  exact ⟨hchi, hcov, hq2⟩

end FractionalDichromaticES

end DATG.Targets.ES.RenormalizationClosures
