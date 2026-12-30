/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.Tuza.UndirectedCapThreeAndRounding
import DATG.Targets.Tuza.UndirectedFrontier
import DATG.Core.BlossomMatching
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.K4FreeGlobalFiftyNine — Global Unconditional `K₄`-Free `59τ ≤ 153ν`, `(K₄, W₅)`-Free `22τ ≤ 57ν`, & Marked-Packing / Light-Center Covers

Lean 4.35 certification of Carbon #9 Theorems 1.1b and 1.2:

1. **Section 0 — Shared Packing-Edge Utilities, Single-Edge Rigidity, & 4-Vertex Coloring Count:**
   - `packEdges`, `packEdges_card_of_packing`, `exists_unique_owner_of_mem_packEdges`,
   - `k4Free_pairwise_intersecting_common_edge`,
   - `card_boolFn_ne_three`.
2. **Section 1 (Theorem 1.1b) — Marked-Packing Covering Lemma & Light-Center Page-Replacement Cover:**
   - `k4Free_marked_packing_cover_9_6_2` (`tauUndir G H + 6 * N.card + 2 * M.card ≤ 9 * nuUndir G H`),
   - `k4Free_light_center_base_cover` (`tauUndir G H + 2 * S₁.card ≤ 3 * nuUndir G H`).
3. **Section 2 (Lemma 1.2a) — Lexicographic Extremal `(O, A, P)` & Regional Cover Collapse:**
   - `AdmissibleTriple`, `exists_extremal_triple`,
   - `k4Free_regional_cover` (`tauUndir G (allUndirTris G) + 2 * a + u' ≤ 3 * k`),
   - `k4Free_wheelFiveFree_regional_cover` (`tauUndir G (allUndirTris G) + 2 * a + 2 * u' ≤ 3 * k`).
4. **Section 3 (Lemma 1.2b(1)–(2)) — `D₁` Greedy Grouping, Residual Cover, Boundary König Flip, & Coloring Cover:**
   - `k4Free_residual_cover` (`tauUndir ≤ 3a + 2p + 3v₂ + h + τ_vc(D₁)`),
   - `k4Free_no_oneGate_check_triangle` (`b = 0, j = 0`),
   - `k4Free_coloring_cover` (`8 * tauUndir ≤ 12k + 12a + 12p - 8h + 6u + 4μ - 8y₁ - 10y₂ - 9y₃`).
5. **Section 4 (Lemma 1.2b(3) & Theorem 1.2) — Maximum-Matching Page-Replacement Cover & Global Crown Jewels:**
   - `k4Free_maxMatching_page_cover` (`tauUndir ≤ 3a + 3p + 3v₂ - 2h - 2ν(D₁)`),
   - `k4Free_global_tuza_153_59` (`59 * tauUndir G (allUndirTris G) ≤ 153 * nuUndir G (allUndirTris G)`),
   - `k4Free_wheelFiveFree_global_tuza_57_22` (`22 * tauUndir G (allUndirTris G) ≤ 57 * nuUndir G (allUndirTris G)`).
-/

namespace DATG.Targets.Tuza.K4FreeGlobalFiftyNine

open DATG.Core.BlossomMatching
open DATG.Targets.Tuza.UndirectedFrontier
open DATG.Targets.Tuza.UndirectedCapThreeAndRounding
open scoped BigOperators Classical

/-! ## Section 0: Shared Packing-Edge Utilities, Single-Edge Rigidity, & 4-Vertex Coloring Count -/

section SharedUtilities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Union of all edges belonging to a finset of undirected triangles. -/
noncomputable def packEdges {G : SimpleGraph V} (X : Finset (UndirTri G)) : Finset (Sym2 V) :=
  X.biUnion triEdges

omit [Fintype V] in
lemma mem_packEdges {G : SimpleGraph V} {X : Finset (UndirTri G)} {e : Sym2 V} :
    e ∈ packEdges X ↔ ∃ t ∈ X, e ∈ triEdges t :=
  Finset.mem_biUnion

lemma packEdges_subset_edgeFinset {G : SimpleGraph V} (X : Finset (UndirTri G)) :
    packEdges X ⊆ G.edgeFinset :=
  Finset.biUnion_subset.mpr fun t _ => triEdges_subset_edgeFinset t

omit [Fintype V] in
lemma packEdges_mono {G : SimpleGraph V} {X Y : Finset (UndirTri G)} (hXY : X ⊆ Y) :
    packEdges X ⊆ packEdges Y :=
  Finset.biUnion_subset_biUnion_of_subset_left triEdges hXY

omit [Fintype V] in
lemma packEdges_card_of_pairwiseDisjoint {G : SimpleGraph V} {X : Finset (UndirTri G)}
    (hdisj : ∀ t₁ ∈ X, ∀ t₂ ∈ X, t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂)) :
    (packEdges X).card = 3 * X.card := by
  dsimp only [packEdges]
  rw [Finset.card_biUnion fun t₁ h1 t₂ h2 hne => hdisj t₁ h1 t₂ h2 hne]
  calc ∑ t ∈ X, (triEdges t).card = ∑ _t ∈ X, 3 := Finset.sum_congr rfl fun t _ => triEdges_card t
    _ = 3 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype V] in
lemma packEdges_card_of_packing {G : SimpleGraph V} {H X : Finset (UndirTri G)}
    (hX : IsUndirTriPacking G H X) :
    (packEdges X).card = 3 * X.card :=
  packEdges_card_of_pairwiseDisjoint hX.2

omit [Fintype V] in
lemma owner_unique_of_pairwiseDisjoint {G : SimpleGraph V} {X : Finset (UndirTri G)}
    (hdisj : ∀ t₁ ∈ X, ∀ t₂ ∈ X, t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂))
    {t₁ t₂ : UndirTri G} (h1 : t₁ ∈ X) (h2 : t₂ ∈ X) {e : Sym2 V}
    (he1 : e ∈ triEdges t₁) (he2 : e ∈ triEdges t₂) : t₁ = t₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj t₁ h1 t₂ h2 hne) he1 he2

omit [Fintype V] in
lemma triEdges_inter_packEdges_disjoint {G : SimpleGraph V} {X : Finset (UndirTri G)}
    (hdisj : ∀ t₁ ∈ X, ∀ t₂ ∈ X, t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂))
    (J : UndirTri G) :
    (triEdges J ∩ packEdges X).card = ∑ t ∈ X, (triEdges J ∩ triEdges t).card := by
  have heq : triEdges J ∩ packEdges X = X.biUnion fun t => triEdges J ∩ triEdges t := by
    ext e; simp only [Finset.mem_inter, Finset.mem_biUnion, mem_packEdges]
    constructor
    · rintro ⟨heJ, t, htX, het⟩; exact ⟨t, htX, heJ, het⟩
    · rintro ⟨t, htX, heJ, het⟩; exact ⟨heJ, t, htX, het⟩
  rw [heq, Finset.card_biUnion]
  intro t₁ h1 t₂ h2 hne
  exact (hdisj t₁ h1 t₂ h2 hne).mono Finset.inter_subset_right Finset.inter_subset_right

omit [Fintype V] in
lemma card_met_le_card_inter_packEdges {G : SimpleGraph V} {X : Finset (UndirTri G)}
    (hdisj : ∀ t₁ ∈ X, ∀ t₂ ∈ X, t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂))
    (J : UndirTri G) :
    (X.filter fun t => ¬ Disjoint (triEdges J) (triEdges t)).card ≤
      (triEdges J ∩ packEdges X).card := by
  rw [triEdges_inter_packEdges_disjoint hdisj J]
  calc (X.filter fun t => ¬ Disjoint (triEdges J) (triEdges t)).card
      = ∑ _t ∈ X.filter fun t => ¬ Disjoint (triEdges J) (triEdges t), 1 := by simp
    _ ≤ ∑ t ∈ X.filter fun t => ¬ Disjoint (triEdges J) (triEdges t), (triEdges J ∩ triEdges t).card := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hnd := (Finset.mem_filter.mp ht).2
        obtain ⟨e, heJ, het⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨heJ, het⟩⟩
    _ ≤ ∑ t ∈ X, (triEdges J ∩ triEdges t).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

omit [Fintype V] in
/-- **Single-Edge Rigidity (`K₄`-Free):** Every nonempty pairwise edge-intersecting family of
triangles in a `K₄`-free graph shares ONE single common edge `e*`. -/
lemma k4Free_pairwise_intersecting_common_edge {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {S : Finset (UndirTri G)} (hSne : S.Nonempty)
    (hinter : ∀ t₁ ∈ S, ∀ t₂ ∈ S, ¬ Disjoint (triEdges t₁) (triEdges t₂)) :
    ∃ e : Sym2 V, (∀ t ∈ S, e ∈ triEdges t) := by
  obtain ⟨t₀, ht₀⟩ := hSne
  by_cases hall : ∀ t ∈ S, t = t₀
  · obtain ⟨e, he⟩ := triEdges_nonempty t₀
    exact ⟨e, fun t ht => hall t ht ▸ he⟩
  · push Not at hall
    obtain ⟨t₁, ht₁, hne1⟩ := hall
    obtain ⟨e, he0, he1⟩ := Finset.not_disjoint_iff.mp (hinter t₀ ht₀ t₁ ht₁)
    refine ⟨e, fun t ht => ?_⟩
    by_contra henot
    exact k4Free_no_tri_avoiding_spine hk4 hne1.symm he0 he1 henot
      (hinter t ht t₀ ht₀) (hinter t ht t₁ ht₁)

omit [Fintype V] in
/-- Given two triangles `t₁ ≠ t₂` sharing edge `s(u, v)`, unpack their distinct third vertices
`w ≠ x` and prove `¬ G.Adj w x`. -/
lemma k4Free_shared_edge_unpack {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {t₁ t₂ : UndirTri G} (hne : t₁ ≠ t₂) {u v : V}
    (h1 : s(u, v) ∈ triEdges t₁) (h2 : s(u, v) ∈ triEdges t₂) :
    ∃ w x : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ≠ x ∧ v ≠ x ∧ w ≠ x ∧
      t₁.1 = {u, v, w} ∧ t₂.1 = {u, v, x} ∧
      triEdges t₁ = {s(u, v), s(v, w), s(u, w)} ∧
      triEdges t₂ = {s(u, v), s(v, x), s(u, x)} ∧
      ¬ G.Adj w x := by
  obtain ⟨w, huv, huw, hvw, ht1, hte1⟩ := undirTri_third_vertex h1
  obtain ⟨x, _, hux, hvx, ht2, hte2⟩ := undirTri_third_vertex h2
  have hwx : w ≠ x := fun h => hne (Subtype.ext (by rw [ht1, ht2, h]))
  exact ⟨w, x, huv, huw, hvw, hux, hvx, hwx, ht1, ht2, hte1, hte2,
    k4Free_opposite_edge_absent hk4 huv huw hvw hux hvx hwx ht1 ht2⟩

/-- Exact `1 / 8` count on `Bool`-colorings for a 4-vertex signature
`c a ≠ c b ∧ c a ≠ c d ∧ c a = c e` (or `c a ≠ c e`) on pairwise distinct `a, b, d, e`. -/
lemma card_boolFn_four_pattern {a b d e : V}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) (sameE : Bool) :
    8 * (Finset.univ.filter fun c : V → Bool =>
      c a ≠ c b ∧ c a ≠ c d ∧ (if sameE then c a = c e else c a ≠ c e)).card =
    2 ^ Fintype.card V := by
  let S : Finset V := {a, b, d, e}
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbd, hbe]), Finset.card_pair hde]
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hdS : d ∈ S := by simp [S]
  have heS : e ∈ S := by simp [S]
  let P : (S → Bool) → Prop := fun f =>
    f ⟨a, haS⟩ ≠ f ⟨b, hbS⟩ ∧ f ⟨a, haS⟩ ≠ f ⟨d, hdS⟩ ∧
      (if sameE then f ⟨a, haS⟩ = f ⟨e, heS⟩ else f ⟨a, haS⟩ ≠ f ⟨e, heS⟩)
  let mkF : Bool → (S → Bool) := fun val x =>
    if x.1 = a then val
    else if x.1 = e then (if sameE then val else !val)
    else !val
  have hP_card : (Finset.univ.filter P).card = 2 := by
    have heq : Finset.univ.filter P = {mkF false, mkF true} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P]
      constructor
      · rintro ⟨h1, h2, h3⟩
        cases h0 : f ⟨a, haS⟩
        · left; funext ⟨x, hx⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx | hx
          · rw [show (⟨x, _⟩ : S) = ⟨a, haS⟩ from Subtype.ext hx]; simp [mkF, h0]
          · rw [show (⟨x, _⟩ : S) = ⟨b, hbS⟩ from Subtype.ext hx]
            simp only [mkF, hab.symm, hbe, ↓reduceIte, Bool.not_false]
            cases hb : f ⟨b, hbS⟩ <;> simp_all
          · rw [show (⟨x, _⟩ : S) = ⟨d, hdS⟩ from Subtype.ext hx]
            simp only [mkF, had.symm, hde, ↓reduceIte, Bool.not_false]
            cases hd : f ⟨d, hdS⟩ <;> simp_all
          · rw [show (⟨x, _⟩ : S) = ⟨e, heS⟩ from Subtype.ext hx]
            simp only [mkF, hae.symm, ↓reduceIte]
            cases sameE <;> cases he : f ⟨e, heS⟩ <;> simp_all
        · right; funext ⟨x, hx⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx | hx
          · rw [show (⟨x, _⟩ : S) = ⟨a, haS⟩ from Subtype.ext hx]; simp [mkF, h0]
          · rw [show (⟨x, _⟩ : S) = ⟨b, hbS⟩ from Subtype.ext hx]
            simp only [mkF, hab.symm, hbe, ↓reduceIte, Bool.not_true]
            cases hb : f ⟨b, hbS⟩ <;> simp_all
          · rw [show (⟨x, _⟩ : S) = ⟨d, hdS⟩ from Subtype.ext hx]
            simp only [mkF, had.symm, hde, ↓reduceIte, Bool.not_true]
            cases hd : f ⟨d, hdS⟩ <;> simp_all
          · rw [show (⟨x, _⟩ : S) = ⟨e, heS⟩ from Subtype.ext hx]
            simp only [mkF, hae.symm, ↓reduceIte]
            cases sameE <;> cases he : f ⟨e, heS⟩ <;> simp_all
      · rintro (rfl | rfl)
        · cases sameE <;> simp [mkF, hab.symm, had.symm, hae.symm, hbe, hde]
        · cases sameE <;> simp [mkF, hab.symm, had.symm, hae.symm, hbe, hde]
    rw [heq, Finset.card_pair]
    intro h
    have := congrFun h ⟨a, haS⟩
    simp [mkF] at this
  have hmain := card_boolFn_filter_on_finset S P
  have hfilt : (Finset.univ.filter fun c : V → Bool =>
      c a ≠ c b ∧ c a ≠ c d ∧ (if sameE then c a = c e else c a ≠ c e)).card =
      (@Finset.filter (V → Bool) (fun c => P (fun x : S => c x.1))
        (fun _ => Classical.propDecidable _) Finset.univ).card := by
    congr 1; ext c; simp [P]
  have hP' : (@Finset.filter (S → Bool) P (fun _ => Classical.propDecidable _) Finset.univ).card = 2 := by
    rw [← hP_card]; congr 1; ext f; simp
  rw [hScard, hP'] at hmain
  rw [hfilt]; omega

end SharedUtilities

/-! ## Section 1 (Theorem 1.1b): Marked-Packing Covering Lemma & Light-Center `3ν - 2q₁` Cover -/

section TheoremOneOneB

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1.1b(1) — `K₄`-Free Marked-Packing Covering Lemma (`τ + 6n + 2β ≤ 9ν`):**
For every finite `K₄`-free simple graph `G`, every subfamily `H`, every packing `N ⊆ H`, and
every pairwise edge-disjoint family `ℳ ⊆ H` of triangle marks each sharing exactly one edge with
`packEdges N`, we have `tauUndir G H + 6 * N.card + 2 * ℳ.card ≤ 9 * nuUndir G H`. -/
theorem k4Free_marked_packing_cover_9_6_2 {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H N ℳ : Finset (UndirTri G)}
    (hN : IsUndirTriPacking G H N)
    (hℳ : IsUndirTriPacking G H ℳ)
    (hspine : ∀ d ∈ ℳ, (triEdges d ∩ packEdges N).card = 1) :
    tauUndir G H + 6 * N.card + 2 * ℳ.card ≤ 9 * nuUndir G H := by
  -- Admissible marked-packing pairs `(R, ℳ')` with `R` packing in `H`, `ℳ' ⊆ ℳ`, each `d ∈ ℳ'`
  -- meeting `packEdges R` in exactly one edge (and hence belonging to a unique owner in `R`).
  let IsAdm (p : Finset (UndirTri G) × Finset (UndirTri G)) : Prop :=
    IsUndirTriPacking G H p.1 ∧ p.2 ⊆ ℳ ∧
      ∀ d ∈ p.2, (triEdges d ∩ packEdges p.1).card = 1
  let score (p : Finset (UndirTri G) × Finset (UndirTri G)) : ℕ :=
    (3 * p.1.card + p.2.card) * (H.card + 1) + p.1.card
  let Adm : Finset (Finset (UndirTri G) × Finset (UndirTri G)) :=
    (H.powerset ×ˢ ℳ.powerset).filter IsAdm
  have hN_mem : (N, ℳ) ∈ Adm :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hN.1, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩,
      hN, Finset.Subset.refl _, hspine⟩
  obtain ⟨⟨R, ℳ'⟩, hRM_mem, hRM_max⟩ := Finset.exists_max_image Adm score ⟨(N, ℳ), hN_mem⟩
  obtain ⟨hR, hℳ'_sub, hℳ'_sp⟩ := (Finset.mem_filter.mp hRM_mem).2
  have hℳ'_pack : IsUndirTriPacking G H ℳ' :=
    ⟨hℳ'_sub.trans hℳ.1, fun t₁ h1 t₂ h2 hne => hℳ.2 t₁ (hℳ'_sub h1) t₂ (hℳ'_sub h2) hne⟩
  have hscore_ge : score (N, ℳ) ≤ score (R, ℳ') := hRM_max (N, ℳ) hN_mem
  have h3n_le : 3 * N.card + ℳ.card ≤ 3 * R.card + ℳ'.card := by
    have hRle : R.card ≤ H.card := Finset.card_le_card hR.1
    dsimp only [score] at hscore_ge
    nlinarith
  -- Extract the unique spine `s(d)` and unique owner `o(d) ∈ R` for each `d ∈ ℳ'`.
  have hex_so : ∀ d ∈ ℳ', ∃ e ∈ triEdges d, ∃ T ∈ R, e ∈ triEdges T ∧
      triEdges d ∩ packEdges R = {e} := fun d hd => by
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp (hℳ'_sp d hd)
    have he_mem : e ∈ triEdges d ∩ packEdges R := he_eq ▸ Finset.mem_singleton_self e
    obtain ⟨hed, heR⟩ := Finset.mem_inter.mp he_mem
    obtain ⟨T, hTR, heT⟩ := mem_packEdges.mp heR
    exact ⟨e, hed, T, hTR, heT, he_eq⟩
  -- For each `T ∈ R`, let `marksOf T` be the marks in `ℳ'` meeting `T`.
  let marksOf (T : UndirTri G) : Finset (UndirTri G) :=
    ℳ'.filter fun d => ¬ Disjoint (triEdges d) (triEdges T)
  have hmark_disj_other : ∀ {d : UndirTri G}, d ∈ ℳ' → ∀ {T : UndirTri G}, T ∈ R →
      ¬ Disjoint (triEdges d) (triEdges T) →
      ∀ T' ∈ R, T' ≠ T → Disjoint (triEdges d) (triEdges T') := by
    intro d hd T hTR hnd T' hT'R hne
    obtain ⟨e, _, T0, hT0R, heT0, heq⟩ := hex_so d hd
    obtain ⟨e₁, he1d, he1T⟩ := Finset.not_disjoint_iff.mp hnd
    have he1_eq : e₁ = e := Finset.mem_singleton.mp
      (heq ▸ Finset.mem_inter.mpr ⟨he1d, mem_packEdges.mpr ⟨T, hTR, he1T⟩⟩)
    have hT_eq : T = T0 := owner_unique_of_pairwiseDisjoint hR.2 hTR hT0R (he1_eq ▸ he1T) heT0
    rw [Finset.disjoint_left]; intro e₂ he2d he2T'
    have he2_eq : e₂ = e := Finset.mem_singleton.mp
      (heq ▸ Finset.mem_inter.mpr ⟨he2d, mem_packEdges.mpr ⟨T', hT'R, he2T'⟩⟩)
    exact hne (owner_unique_of_pairwiseDisjoint hR.2 hT'R hT0R (he2_eq ▸ he2T') heT0 |>.trans hT_eq.symm)
  -- Step 1: Every `T ∈ R` owns at most ONE mark (`(marksOf T).card ≤ 1`)!
  have hone_mark : ∀ T ∈ R, (marksOf T).card ≤ 1 := by
    intro T hTR
    by_contra hgt; push Not at hgt
    obtain ⟨d₁, hd1, d₂, hd2, hd12⟩ := Finset.one_lt_card.mp hgt
    have hd1ℳ : d₁ ∈ ℳ' := (Finset.mem_filter.mp hd1).1
    have hd2ℳ : d₂ ∈ ℳ' := (Finset.mem_filter.mp hd2).1
    let R' : Finset (UndirTri G) := insert d₁ (insert d₂ (R.erase T))
    have hd1_not_R : d₁ ∉ R.erase T := fun h => by
      have hne := (Finset.mem_erase.mp h).1
      have hmem := (Finset.mem_erase.mp h).2
      have hdisj := hmark_disj_other hd1ℳ hTR (Finset.mem_filter.mp hd1).2 d₁ hmem hne
      obtain ⟨e, he⟩ := triEdges_nonempty d₁
      exact Finset.disjoint_left.mp hdisj he he
    have hd2_not_R : d₂ ∉ R.erase T := fun h => by
      have hne := (Finset.mem_erase.mp h).1
      have hmem := (Finset.mem_erase.mp h).2
      have hdisj := hmark_disj_other hd2ℳ hTR (Finset.mem_filter.mp hd2).2 d₂ hmem hne
      obtain ⟨e, he⟩ := triEdges_nonempty d₂
      exact Finset.disjoint_left.mp hdisj he he
    have hR'_pack : IsUndirTriPacking G H R' := by
      refine ⟨Finset.insert_subset (hℳ'_pack.1 hd1ℳ)
        (Finset.insert_subset (hℳ'_pack.1 hd2ℳ) ((Finset.erase_subset T R).trans hR.1)), ?_⟩
      intro x hx y hy hxy
      simp only [R', Finset.mem_insert, Finset.mem_erase] at hx hy
      rcases hx with rfl | rfl | ⟨hxT, hxR⟩ <;> rcases hy with rfl | rfl | ⟨hyT, hyR⟩
      · exact (hxy rfl).elim
      · exact hℳ'_pack.2 _ hd1ℳ _ hd2ℳ hd12
      · exact hmark_disj_other hd1ℳ hTR (Finset.mem_filter.mp hd1).2 y hyR hyT
      · exact (hℳ'_pack.2 _ hd1ℳ _ hd2ℳ hd12).symm
      · exact (hxy rfl).elim
      · exact hmark_disj_other hd2ℳ hTR (Finset.mem_filter.mp hd2).2 y hyR hyT
      · exact (hmark_disj_other hd1ℳ hTR (Finset.mem_filter.mp hd1).2 x hxR hxT).symm
      · exact (hmark_disj_other hd2ℳ hTR (Finset.mem_filter.mp hd2).2 x hxR hxT).symm
      · exact hR.2 x hxR y hyR hxy
    have hR'_card : R'.card = R.card + 1 := by
      dsimp only [R']
      rw [Finset.card_insert_of_notMem (by simp [hd12, hd1_not_R]),
        Finset.card_insert_of_notMem hd2_not_R, Finset.card_erase_of_mem hTR]
      have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨T, hTR⟩
      omega
    let ℳ'' : Finset (UndirTri G) := ℳ' \ marksOf T
    have hℳ''_adm : IsAdm (R', ℳ'') := by
      refine ⟨hR'_pack, Finset.sdiff_subset.trans hℳ'_sub, fun d hd => ?_⟩
      obtain ⟨hdℳ, hdnot⟩ := Finset.mem_sdiff.mp hd
      have hdisjT : Disjoint (triEdges d) (triEdges T) := by
        by_contra hnd; exact hdnot (Finset.mem_filter.mpr ⟨hdℳ, hnd⟩)
      have hne1 : d ≠ d₁ := fun h => by subst h; exact hdnot hd1
      have hne2 : d ≠ d₂ := fun h => by subst h; exact hdnot hd2
      have hdisj1 : Disjoint (triEdges d) (triEdges d₁) := hℳ'_pack.2 d hdℳ d₁ hd1ℳ hne1
      have hdisj2 : Disjoint (triEdges d) (triEdges d₂) := hℳ'_pack.2 d hdℳ d₂ hd2ℳ hne2
      have heq : triEdges d ∩ packEdges R' = triEdges d ∩ packEdges R := by
        ext e; simp only [Finset.mem_inter, mem_packEdges, R', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hed, t, rfl | rfl | ⟨_, htR⟩, het⟩
          · exact (Finset.disjoint_left.mp hdisj1 hed het).elim
          · exact (Finset.disjoint_left.mp hdisj2 hed het).elim
          · exact ⟨hed, t, htR, het⟩
        · rintro ⟨hed, t, htR, het⟩
          refine ⟨hed, t, Or.inr (Or.inr ⟨?_, htR⟩), het⟩
          rintro rfl; exact Finset.disjoint_left.mp hdisjT hed het
      rw [heq]; exact hℳ'_sp d hdℳ
    have hmarks_le3 : (marksOf T).card ≤ 3 := by
      have h1 := card_met_le_card_inter_packEdges hℳ'_pack.2 T
      have hsub : marksOf T ⊆ ℳ'.filter fun d => ¬ Disjoint (triEdges T) (triEdges d) := fun d hd =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, fun h => (Finset.mem_filter.mp hd).2 h.symm⟩
      calc (marksOf T).card ≤ (ℳ'.filter fun d => ¬ Disjoint (triEdges T) (triEdges d)).card :=
            Finset.card_le_card hsub
        _ ≤ (triEdges T ∩ packEdges ℳ').card := h1
        _ ≤ (triEdges T).card := Finset.card_le_card Finset.inter_subset_left
        _ = 3 := triEdges_card T
    have hℳ''_card : ℳ'.card ≤ ℳ''.card + 3 := by
      have h1 : ℳ''.card + (marksOf T).card = ℳ'.card := by
        have hsub : marksOf T ⊆ ℳ' := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub]
        have := Finset.card_le_card hsub; omega
      omega
    have hmem' : (R', ℳ'') ∈ Adm :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hR'_pack.1, Finset.mem_powerset.mpr hℳ''_adm.2.1⟩, hℳ''_adm⟩
    have hle := hRM_max (R', ℳ'') hmem'
    dsimp only [score] at hle
    have hRle : R.card ≤ H.card := Finset.card_le_card hR.1
    nlinarith
  -- Step 2: Partition `R` into marked owners `R_mark` (`|R_mark| = |ℳ'|`) and unmarked `R \ R_mark`.
  let R_mark : Finset (UndirTri G) := R.filter fun T => (marksOf T).Nonempty
  have hRmark_card : R_mark.card = ℳ'.card := by
    refine Finset.card_bij
      (fun T hT => (Finset.mem_filter.mp hT).2.choose)
      (fun T hT => (Finset.mem_filter.mp (Finset.mem_filter.mp hT).2.choose_spec).1)
      (fun T₁ h1 T₂ h2 heq => by
        have hd1 := (Finset.mem_filter.mp h1).2.choose_spec
        have hd2 := (Finset.mem_filter.mp h2).2.choose_spec
        rw [← heq] at hd2
        by_contra hne
        exact (Finset.mem_filter.mp hd2).2
          (hmark_disj_other (Finset.mem_filter.mp hd1).1 (Finset.mem_filter.mp h1).1
            (Finset.mem_filter.mp hd1).2 T₂ (Finset.mem_filter.mp h2).1 (Ne.symm hne)))
      (fun d hd => by
        obtain ⟨e, hed, T, hTR, heT, _⟩ := hex_so d hd
        have hdT : d ∈ marksOf T := Finset.mem_filter.mpr ⟨hd, Finset.not_disjoint_iff.mpr ⟨e, hed, heT⟩⟩
        have hTm : T ∈ R_mark := Finset.mem_filter.mpr ⟨hTR, ⟨d, hdT⟩⟩
        refine ⟨T, hTm, Finset.card_le_one.mp (hone_mark T hTR) _ (Finset.mem_filter.mp hTm).2.choose_spec _ hdT⟩)
  -- Define the candidate cover `C := packEdges (R \ R_mark) ∪ (packEdges ℳ' ∩ packEdges R)`.
  let spines : Finset (Sym2 V) := packEdges ℳ' ∩ packEdges R
  let C : Finset (Sym2 V) := packEdges (R \ R_mark) ∪ spines
  have hspines_card : spines.card = ℳ'.card := by
    have heq : spines = ℳ'.biUnion fun d => triEdges d ∩ packEdges R := by
      ext e; simp only [spines, Finset.mem_inter, Finset.mem_biUnion, mem_packEdges]
      constructor
      · rintro ⟨⟨d, hd, hed⟩, heR⟩; exact ⟨d, hd, hed, heR⟩
      · rintro ⟨d, hd, hed, heR⟩; exact ⟨⟨d, hd, hed⟩, heR⟩
    rw [heq, Finset.card_biUnion]
    · calc ∑ d ∈ ℳ', (triEdges d ∩ packEdges R).card
          = ∑ _d ∈ ℳ', 1 := Finset.sum_congr rfl fun d hd => hℳ'_sp d hd
        _ = ℳ'.card := by simp
    · intro d₁ h1 d₂ h2 hne
      exact (hℳ'_pack.2 d₁ h1 d₂ h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hC_card : C.card ≤ 3 * R.card - 2 * ℳ'.card := by
    have hRsub : R_mark ⊆ R := Finset.filter_subset _ _
    have hRdiff_pack : ∀ t₁ ∈ R \ R_mark, ∀ t₂ ∈ R \ R_mark, t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂) :=
      fun t₁ h1 t₂ h2 hne => hR.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne
    have hdiff_c : (packEdges (R \ R_mark)).card = 3 * (R.card - ℳ'.card) := by
      rw [packEdges_card_of_pairwiseDisjoint hRdiff_pack, Finset.card_sdiff_of_subset hRsub, hRmark_card]
    have hle := Finset.card_union_le (packEdges (R \ R_mark)) spines
    have hm_le : ℳ'.card ≤ R.card := by rw [← hRmark_card]; exact Finset.card_le_card hRsub
    dsimp only [C]; omega
  -- Step 3: Prove `C` covers `H`!
  have hC_cov : IsUndirTriCover G H C := by
    refine ⟨Finset.union_subset (packEdges_subset_edgeFinset _)
      (Finset.inter_subset_right.trans (packEdges_subset_edgeFinset _)), fun J hJH => ?_⟩
    by_contra huncov; push Not at huncov
    let X : Finset (UndirTri G) := R.filter fun T => ¬ Disjoint (triEdges J) (triEdges T)
    -- Every `T ∈ X` must be in `R_mark` (else `triEdges T ⊆ C`).
    have hX_mark : X ⊆ R_mark := fun T hTX => by
      obtain ⟨hTR, hnd⟩ := Finset.mem_filter.mp hTX
      by_contra hnot
      obtain ⟨e, heJ, heT⟩ := Finset.not_disjoint_iff.mp hnd
      exact huncov e (Finset.mem_union_left _ (mem_packEdges.mpr ⟨T, Finset.mem_sdiff.mpr ⟨hTR, hnot⟩, heT⟩)) heJ
    -- Let `markOf T` be the unique mark of `T ∈ X`, and `D_X := X.image markOf`.
    let markOf (T : UndirTri G) (hT : T ∈ X) : UndirTri G := (Finset.mem_filter.mp (hX_mark hT)).2.choose
    have hmarkOf_spec : ∀ T (hT : T ∈ X), markOf T hT ∈ marksOf T :=
      fun T hT => (Finset.mem_filter.mp (hX_mark hT)).2.choose_spec
    -- By `k4Free_no_tri_avoiding_spine`, `J` is edge-disjoint from `markOf T hT` for every `T ∈ X`!
    have hJ_disj_mark : ∀ T (hT : T ∈ X), Disjoint (triEdges J) (triEdges (markOf T hT)) := by
      intro T hTX
      have hd_m := hmarkOf_spec T hTX
      have hdℳ : markOf T hTX ∈ ℳ' := (Finset.mem_filter.mp hd_m).1
      obtain ⟨e, hed, T0, hT0R, heT0, heq⟩ := hex_so (markOf T hTX) hdℳ
      obtain ⟨e₁, he1d, he1T⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hd_m).2
      have hTR : T ∈ R := (Finset.mem_filter.mp hTX).1
      have he1_eq : e₁ = e := Finset.mem_singleton.mp
        (heq ▸ Finset.mem_inter.mpr ⟨he1d, mem_packEdges.mpr ⟨T, hTR, he1T⟩⟩)
      have heT : e ∈ triEdges T := he1_eq ▸ he1T
      have he_sp : e ∈ spines :=
        Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨markOf T hTX, hdℳ, hed⟩, mem_packEdges.mpr ⟨T, hTR, heT⟩⟩
      have henotJ : e ∉ triEdges J := fun h => huncov e (Finset.mem_union_right _ he_sp) h
      have hne_dT : markOf T hTX ≠ T := fun h => by
        have hc := hℳ'_sp (markOf T hTX) hdℳ
        dsimp only at hc
        have hsub : triEdges T ⊆ triEdges (markOf T hTX) ∩ packEdges R := fun f hf =>
          Finset.mem_inter.mpr ⟨h.symm ▸ hf, mem_packEdges.mpr ⟨T, hTR, hf⟩⟩
        have := (triEdges_card T).symm.le.trans (Finset.card_le_card hsub)
        omega
      by_contra hnd
      exact k4Free_no_tri_avoiding_spine hk4 hne_dT hed heT henotJ hnd (Finset.mem_filter.mp hTX).2
    let DX : Finset (UndirTri G) := X.attach.image fun T => markOf T.1 T.2
    have hDX_card : DX.card = X.card := by
      rw [Finset.card_image_of_injOn, Finset.card_attach]
      intro T₁ _ T₂ _ heq
      by_contra hne
      have h1 := hmarkOf_spec T₁.1 T₁.2
      have h2 := hmarkOf_spec T₂.1 T₂.2
      dsimp only at heq
      rw [← heq] at h2
      exact (Finset.mem_filter.mp h2).2
        (hmark_disj_other (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp T₁.2).1
          (Finset.mem_filter.mp h1).2 T₂.1 (Finset.mem_filter.mp T₂.2).1
          fun h => hne (Subtype.ext h.symm))
    have hDX_sub : DX ⊆ ℳ' := fun d hd => by
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp (hmarkOf_spec T.1 T.2)).1
    have hJ_not_DX : J ∉ DX := fun h => by
      obtain ⟨T, _, hEq⟩ := Finset.mem_image.mp h
      obtain ⟨e, he⟩ := triEdges_nonempty J
      exact Finset.disjoint_left.mp (hJ_disj_mark T.1 T.2) he (hEq ▸ he)
    have hJ_not_Rdiff : J ∉ R \ X := fun h => by
      obtain ⟨hJR, hnotX⟩ := Finset.mem_sdiff.mp h
      obtain ⟨e, he⟩ := triEdges_nonempty J
      exact hnotX (Finset.mem_filter.mpr ⟨hJR, Finset.not_disjoint_iff.mpr ⟨e, he, he⟩⟩)
    have hDX_disj_Rdiff : Disjoint DX (R \ X) := Finset.disjoint_left.mpr fun d hd1 hd2 => by
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hd1
      obtain ⟨hdR, hdnotX⟩ := Finset.mem_sdiff.mp hd2
      have hne : markOf T.1 T.2 ≠ T.1 := fun h => hdnotX (h.symm ▸ T.2)
      have hdisj := hmark_disj_other (Finset.mem_filter.mp (hmarkOf_spec T.1 T.2)).1
        (Finset.mem_filter.mp T.2).1 (Finset.mem_filter.mp (hmarkOf_spec T.1 T.2)).2 _ hdR hne
      obtain ⟨e, he⟩ := triEdges_nonempty (markOf T.1 T.2)
      exact Finset.disjoint_left.mp hdisj he he
    let R' : Finset (UndirTri G) := insert J ((R \ X) ∪ DX)
    have hR'_card : R'.card = R.card + 1 := by
      have hX_sub : X ⊆ R := Finset.filter_subset _ _
      dsimp only [R']
      rw [Finset.card_insert_of_notMem (by simp [hJ_not_Rdiff, hJ_not_DX]),
        Finset.card_union_of_disjoint hDX_disj_Rdiff.symm, Finset.card_sdiff_of_subset hX_sub, hDX_card]
      have := Finset.card_le_card hX_sub; omega
    have hR'_pack : IsUndirTriPacking G H R' := by
      refine ⟨Finset.insert_subset hJH (Finset.union_subset (Finset.sdiff_subset.trans hR.1)
        (hDX_sub.trans hℳ'_pack.1)), fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [R', Finset.mem_insert, Finset.mem_union] at h1 h2
      rcases h1 with rfl | h1 | h1 <;> rcases h2 with rfl | h2 | h2
      · exact (hne rfl).elim
      · by_contra hnd; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h2).1, hnd⟩)
      · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2; exact hJ_disj_mark T.1 T.2
      · by_contra hnd; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun h => hnd h.symm⟩)
      · exact hR.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne
      · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
        have hneT : t₁ ≠ T.1 := fun h => (Finset.mem_sdiff.mp h1).2 (h ▸ T.2)
        exact (hmark_disj_other (Finset.mem_filter.mp (hmarkOf_spec T.1 T.2)).1
          (Finset.mem_filter.mp T.2).1 (Finset.mem_filter.mp (hmarkOf_spec T.1 T.2)).2
          t₁ (Finset.mem_sdiff.mp h1).1 hneT).symm
      · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h1; exact (hJ_disj_mark T.1 T.2).symm
      · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h1
        have hneT : t₂ ≠ T.1 := fun h => (Finset.mem_sdiff.mp h2).2 (h ▸ T.2)
        exact hmark_disj_other (Finset.mem_filter.mp (hmarkOf_spec T.1 T.2)).1
          (Finset.mem_filter.mp T.2).1 (Finset.mem_filter.mp (hmarkOf_spec T.1 T.2)).2
          t₂ (Finset.mem_sdiff.mp h2).1 hneT
      · exact hℳ'_pack.2 t₁ (hDX_sub h1) t₂ (hDX_sub h2) hne
    -- Keep every mark `d ∈ ℳ' \ DX` that is edge-disjoint from `J`!
    let hitJ : Finset (UndirTri G) := (ℳ' \ DX).filter fun d => ¬ Disjoint (triEdges d) (triEdges J)
    let ℳ'' : Finset (UndirTri G) := (ℳ' \ DX) \ hitJ
    -- Count discarded marks: `|DX| + |hitJ| ≤ 3`!
    have hdisc_le3 : DX.card + hitJ.card ≤ 3 := by
      -- `J` has `≥ |X|` edges in `packEdges R`, so `≤ 3 - |X|` edges outside `packEdges R`.
      -- Every `d ∈ hitJ` meets `J` on an edge OUTSIDE `packEdges R` (since `d`'s single edge in `packEdges R` is in `spines ⊆ C`, avoided by `J`!).
      have hJ_inR : X.card ≤ (triEdges J ∩ packEdges R).card := card_met_le_card_inter_packEdges hR.2 J
      have hhit_out : hitJ.card ≤ (triEdges J \ packEdges R).card := by
        have hle1 := card_met_le_card_inter_packEdges hℳ'_pack.2 J
        -- Even simpler: map each `d ∈ hitJ` to an edge in `triEdges d ∩ (triEdges J \ packEdges R)`!
        have hex_e : ∀ d ∈ hitJ, ∃ e ∈ triEdges J \ packEdges R, e ∈ triEdges d := fun d hd => by
          obtain ⟨hd1, hnd⟩ := Finset.mem_filter.mp hd
          obtain ⟨e, hed, heJ⟩ := Finset.not_disjoint_iff.mp hnd
          have henotR : e ∉ packEdges R := fun heR =>
            huncov e (Finset.mem_union_right _ (Finset.mem_inter.mpr
              ⟨mem_packEdges.mpr ⟨d, (Finset.mem_sdiff.mp hd1).1, hed⟩, heR⟩)) heJ
          exact ⟨e, Finset.mem_sdiff.mpr ⟨heJ, henotR⟩, hed⟩
        choose f hf_mem hf_d using hex_e
        refine Finset.card_le_card_of_injOn (fun d => if h : d ∈ hitJ then f d h else (triEdges_nonempty J).choose)
          (fun d hd => by
            have hd' : d ∈ hitJ := Finset.mem_coe.mp hd
            simp only [hd', ↓reduceDIte, Finset.mem_coe]; exact hf_mem d hd')
          (fun d₁ h1 d₂ h2 heq => by
            have h1' : d₁ ∈ hitJ := Finset.mem_coe.mp h1
            have h2' : d₂ ∈ hitJ := Finset.mem_coe.mp h2
            simp only [h1', h2', ↓reduceDIte] at heq
            exact owner_unique_of_pairwiseDisjoint hℳ'_pack.2
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1').1).1
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2').1).1
              (hf_d d₁ h1') (heq ▸ hf_d d₂ h2'))
      have hsplit := Finset.card_sdiff_add_card_inter (triEdges J) (packEdges R)
      rw [triEdges_card J] at hsplit
      omega
    have hℳ''_card : ℳ'.card ≤ ℳ''.card + 3 := by
      have h1 : (ℳ' \ DX).card + DX.card = ℳ'.card := by
        rw [Finset.card_sdiff_of_subset hDX_sub]
        have := Finset.card_le_card hDX_sub; omega
      have h2 : ℳ''.card + hitJ.card = (ℳ' \ DX).card := by
        have hsub : hitJ ⊆ ℳ' \ DX := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub]
        have := Finset.card_le_card hsub; omega
      omega
    have hℳ''_adm : IsAdm (R', ℳ'') := by
      refine ⟨hR'_pack, (Finset.sdiff_subset.trans Finset.sdiff_subset).trans hℳ'_sub, fun d hd => ?_⟩
      obtain ⟨hd1, hd_notHit⟩ := Finset.mem_sdiff.mp hd
      obtain ⟨hdℳ, hd_notDX⟩ := Finset.mem_sdiff.mp hd1
      have hdisjJ : Disjoint (triEdges d) (triEdges J) := by
        by_contra hnd; exact hd_notHit (Finset.mem_filter.mpr ⟨hd1, hnd⟩)
      have hdisjDX : ∀ d' ∈ DX, Disjoint (triEdges d) (triEdges d') := fun d' hd' =>
        hℳ'_pack.2 d hdℳ d' (hDX_sub hd') fun h => hd_notDX (h ▸ hd')
      have hdisjX : ∀ T ∈ X, Disjoint (triEdges d) (triEdges T) := fun T hTX => by
        by_contra hnd
        have hd_m : d ∈ marksOf T := Finset.mem_filter.mpr ⟨hdℳ, hnd⟩
        have heq : d = markOf T hTX :=
          Finset.card_le_one.mp (hone_mark T (Finset.mem_filter.mp hTX).1) _ hd_m _ (hmarkOf_spec T hTX)
        exact hd_notDX (Finset.mem_image.mpr ⟨⟨T, hTX⟩, Finset.mem_attach _ _, heq.symm⟩)
      have heq : triEdges d ∩ packEdges R' = triEdges d ∩ packEdges R := by
        ext e; simp only [Finset.mem_inter, mem_packEdges, R', Finset.mem_insert, Finset.mem_union,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨hed, t, rfl | ⟨htR, _⟩ | htDX, het⟩
          · exact (Finset.disjoint_left.mp hdisjJ hed het).elim
          · exact ⟨hed, t, htR, het⟩
          · exact (Finset.disjoint_left.mp (hdisjDX t htDX) hed het).elim
        · rintro ⟨hed, t, htR, het⟩
          refine ⟨hed, t, Or.inr (Or.inl ⟨htR, fun htX => ?_⟩), het⟩
          exact Finset.disjoint_left.mp (hdisjX t htX) hed het
      rw [heq]; exact hℳ'_sp d hdℳ
    have hmem' : (R', ℳ'') ∈ Adm :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hR'_pack.1, Finset.mem_powerset.mpr hℳ''_adm.2.1⟩, hℳ''_adm⟩
    have hle := hRM_max (R', ℳ'') hmem'
    dsimp only [score] at hle
    have hRle : R.card ≤ H.card := Finset.card_le_card hR.1
    nlinarith
  have htau_le : tauUndir G H ≤ 3 * R.card - 2 * ℳ'.card := (tauUndir_le_card hC_cov).trans hC_card
  have hR_le_nu : R.card ≤ nuUndir G H := card_le_nuUndir hR
  have hℳ'_le_R : ℳ'.card ≤ R.card := by
    rw [← hRmark_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- **Theorem 1.1b(2) — `K₄`-Free Light-Center `3ν - 2q₁` Page-Replacement Cover:**
For any maximum packing `M` of `H`, any subset `S₁ ⊆ M` of light centers (each having a unique
private competitor `X_I ∈ H \ M` meeting `packEdges M` only in `triEdges I`), and any pairwise
edge-disjoint packing `{X_I : I ∈ S₁}` of their private pages, `tauUndir G H + 2 * S₁.card ≤ 3 * nuUndir G H`. -/
theorem k4Free_light_center_base_cover {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H M S₁ : Finset (UndirTri G)}
    (hM : IsUndirTriPacking G H M) (hM_max : M.card = nuUndir G H)
    (hS₁ : S₁ ⊆ M)
    (priv : UndirTri G → UndirTri G)
    (hpriv_H : ∀ I ∈ S₁, priv I ∈ H)
    (hpriv_ne : ∀ I ∈ S₁, priv I ≠ I)
    (hpriv_hit : ∀ I ∈ S₁, ¬ Disjoint (triEdges (priv I)) (triEdges I))
    (hpriv_only : ∀ I ∈ S₁, ∀ J ∈ M, J ≠ I → Disjoint (triEdges (priv I)) (triEdges J))
    (hpriv_uniq : ∀ I ∈ S₁, ∀ T ∈ H, T ∉ M → ¬ Disjoint (triEdges T) (triEdges I) →
      (∀ J ∈ M, J ≠ I → Disjoint (triEdges T) (triEdges J)) → T = priv I)
    (hpriv_disj : ∀ I₁ ∈ S₁, ∀ I₂ ∈ S₁, I₁ ≠ I₂ → Disjoint (triEdges (priv I₁)) (triEdges (priv I₂))) :
    tauUndir G H + 2 * S₁.card ≤ 3 * nuUndir G H := by
  -- Pick one anchor edge `e_I ∈ triEdges I ∩ triEdges (priv I)` for each `I ∈ S₁`.
  have hex_anc : ∀ I ∈ S₁, ∃ e, e ∈ triEdges I ∧ e ∈ triEdges (priv I) := fun I hI =>
    Finset.not_disjoint_iff.mp (fun h => hpriv_hit I hI h.symm)
  choose anc hanc_I hanc_p using hex_anc
  let ancSet : Finset (Sym2 V) := S₁.attach.image fun I => anc I.1 I.2
  let C_base : Finset (Sym2 V) := packEdges (M \ S₁) ∪ ancSet
  have hC_card : C_base.card ≤ 3 * M.card - 2 * S₁.card := by
    have hdiff_c : (packEdges (M \ S₁)).card = 3 * (M.card - S₁.card) := by
      rw [packEdges_card_of_pairwiseDisjoint
        (fun t₁ h1 t₂ h2 hne => hM.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne),
        Finset.card_sdiff_of_subset hS₁]
    have hanc_c : ancSet.card ≤ S₁.card := (Finset.card_image_le).trans (by rw [Finset.card_attach])
    have hle := Finset.card_union_le (packEdges (M \ S₁)) ancSet
    have hS_le : S₁.card ≤ M.card := Finset.card_le_card hS₁
    dsimp only [C_base]; omega
  -- Prove `M' := (M \ S₁) ∪ S₁.image priv` is also a maximum packing of size `M.card`.
  let Q₁ : Finset (UndirTri G) := S₁.image priv
  have hpriv_inj : Set.InjOn priv S₁ := fun I₁ h1 I₂ h2 heq => by
    by_contra hne
    obtain ⟨e, he⟩ := triEdges_nonempty (priv I₁)
    exact Finset.disjoint_left.mp (hpriv_disj I₁ h1 I₂ h2 hne) he (heq ▸ he)
  have hQ₁_disj_Mdiff : Disjoint Q₁ (M \ S₁) := Finset.disjoint_left.mpr fun T h1 h2 => by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨hM', hnotS⟩ := Finset.mem_sdiff.mp h2
    have hne : priv I ≠ I := hpriv_ne I hI
    obtain ⟨e, he⟩ := triEdges_nonempty (priv I)
    exact Finset.disjoint_left.mp (hpriv_only I hI (priv I) hM' hne) he he
  let M' : Finset (UndirTri G) := (M \ S₁) ∪ Q₁
  have hM'_pack : IsUndirTriPacking G H M' := by
    refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hM.1)
      (Finset.image_subset_iff.mpr hpriv_H), fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact hM.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne
    · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h2
      exact (hpriv_only I hI t₁ (Finset.mem_sdiff.mp h1).1
        fun h => (Finset.mem_sdiff.mp h1).2 (h ▸ hI)).symm
    · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h1
      exact hpriv_only I hI t₂ (Finset.mem_sdiff.mp h2).1
        fun h => (Finset.mem_sdiff.mp h2).2 (h ▸ hI)
    · obtain ⟨I₁, hI1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨I₂, hI2, rfl⟩ := Finset.mem_image.mp h2
      exact hpriv_disj I₁ hI1 I₂ hI2 fun h => hne (by rw [h])
  have hM'_card : M'.card = M.card := by
    rw [Finset.card_union_of_disjoint hQ₁_disj_Mdiff.symm, Finset.card_sdiff_of_subset hS₁,
      Finset.card_image_of_injOn hpriv_inj]
    have := Finset.card_le_card hS₁; omega
  -- Prove `C_base` covers `H`!
  have hC_cov : IsUndirTriCover G H C_base := by
    refine ⟨Finset.union_subset (packEdges_subset_edgeFinset _) (fun e he => by
      obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp he
      exact triEdges_subset_edgeFinset I.1 (hanc_I I.1 I.2)), fun R₁ hR1H => ?_⟩
    by_contra huncov; push Not at huncov
    have hR1_not_M : R₁ ∉ M := fun hR1M => by
      by_cases hS : R₁ ∈ S₁
      · exact huncov (anc R₁ hS) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨R₁, hS⟩, Finset.mem_attach _ _, rfl⟩))
          (hanc_I R₁ hS)
      · obtain ⟨e, he⟩ := triEdges_nonempty R₁
        exact huncov e (Finset.mem_union_left _ (mem_packEdges.mpr ⟨R₁, Finset.mem_sdiff.mpr ⟨hR1M, hS⟩, he⟩)) he
    -- `R₁` must meet `M` (by maximality of `M`) and can only meet `S₁` (else covered by `packEdges (M \ S₁)`).
    have hhit_S1 : ∃ I₁ ∈ S₁, ¬ Disjoint (triEdges R₁) (triEdges I₁) := by
      by_contra hno; push Not at hno
      have hdisjM : ∀ J ∈ M, Disjoint (triEdges R₁) (triEdges J) := fun J hJM => by
        by_cases hJS : J ∈ S₁
        · exact hno J hJS
        · rw [Finset.disjoint_left]; intro e heR heJ
          exact huncov e (Finset.mem_union_left _ (mem_packEdges.mpr ⟨J, Finset.mem_sdiff.mpr ⟨hJM, hJS⟩, heJ⟩)) heR
      have hpack1 : IsUndirTriPacking G H (insert R₁ M) := by
        refine ⟨Finset.insert_subset hR1H hM.1, fun t₁ h1 t₂ h2 hne => ?_⟩
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact (hne rfl).elim
        · exact hdisjM t₂ h2'
        · exact (hdisjM t₁ h1').symm
        · exact hM.2 t₁ h1' t₂ h2' hne
      have hle := card_le_nuUndir hpack1
      rw [Finset.card_insert_of_notMem hR1_not_M, hM_max] at hle; omega
    obtain ⟨I₁, hI1, hR1_I1⟩ := hhit_S1
    -- `R₁` cannot meet ONLY `I₁` in `M` (else `R₁ = priv I₁` contains `anc I₁ ∈ C_base`).
    have hhit_I2 : ∃ I₂ ∈ S₁, I₂ ≠ I₁ ∧ ¬ Disjoint (triEdges R₁) (triEdges I₂) := by
      by_contra hno; push Not at hno
      have honly : ∀ J ∈ M, J ≠ I₁ → Disjoint (triEdges R₁) (triEdges J) := fun J hJM hne => by
        by_cases hJS : J ∈ S₁
        · exact hno J hJS hne
        · rw [Finset.disjoint_left]; intro e heR heJ
          exact huncov e (Finset.mem_union_left _ (mem_packEdges.mpr ⟨J, Finset.mem_sdiff.mpr ⟨hJM, hJS⟩, heJ⟩)) heR
      have hEq : R₁ = priv I₁ := hpriv_uniq I₁ hI1 R₁ hR1H hR1_not_M hR1_I1 honly
      exact huncov (anc I₁ hI1) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨I₁, hI1⟩, Finset.mem_attach _ _, rfl⟩)) (hEq ▸ hanc_p I₁ hI1)
    obtain ⟨I₂, hI2, hI12, hR1_I2⟩ := hhit_I2
    -- `R₁` must also meet `M'` (by maximality of `M'`), hence meets some `priv K₁` (`K₁ ∈ S₁`).
    have hR1_not_M' : R₁ ∉ M' := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hR1_not_M (Finset.mem_sdiff.mp h1).1
      · obtain ⟨K, hK, hEq⟩ := Finset.mem_image.mp h2
        exact huncov (anc K hK) (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨K, hK⟩, Finset.mem_attach _ _, rfl⟩)) (hEq ▸ hanc_p K hK)
    have hhit_Q1 : ∃ K₁ ∈ S₁, ¬ Disjoint (triEdges R₁) (triEdges (priv K₁)) := by
      by_contra hno; push Not at hno
      have hdisjM' : ∀ J ∈ M', Disjoint (triEdges R₁) (triEdges J) := fun J hJM' => by
        rcases Finset.mem_union.mp hJM' with h1 | h2
        · rw [Finset.disjoint_left]; intro e heR heJ
          exact huncov e (Finset.mem_union_left _ (mem_packEdges.mpr ⟨J, h1, heJ⟩)) heR
        · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h2; exact hno K hK
      have hpack1 : IsUndirTriPacking G H (insert R₁ M') := by
        refine ⟨Finset.insert_subset hR1H hM'_pack.1, fun t₁ h1 t₂ h2 hne => ?_⟩
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact (hne rfl).elim
        · exact hdisjM' t₂ h2'
        · exact (hdisjM' t₁ h1').symm
        · exact hM'_pack.2 t₁ h1' t₂ h2' hne
      have hle := card_le_nuUndir hpack1
      rw [Finset.card_insert_of_notMem hR1_not_M', hM'_card, hM_max] at hle; omega
    obtain ⟨K₁, hK1, hR1_pK1⟩ := hhit_Q1
    -- `R₁` has edge `f₁ ∈ triEdges I₁`, `f₂ ∈ triEdges I₂`, and `f₃ ∈ triEdges (priv K₁) \ packEdges M`,
    -- which are 3 pairwise distinct edges, hence `triEdges R₁ = {f₁, f₂, f₃}`!
    obtain ⟨f₁, hf1R, hf1I1⟩ := Finset.not_disjoint_iff.mp hR1_I1
    obtain ⟨f₂, hf2R, hf2I2⟩ := Finset.not_disjoint_iff.mp hR1_I2
    obtain ⟨f₃, hf3R, hf3pK⟩ := Finset.not_disjoint_iff.mp hR1_pK1
    have hf3_not_M : f₃ ∉ packEdges M := fun hM3 => by
      obtain ⟨J, hJM, hf3J⟩ := mem_packEdges.mp hM3
      have hJK : J = K₁ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hpriv_only K₁ hK1 J hJM hne) hf3pK hf3J
      subst J
      have hf3_eq : f₃ = anc K₁ hK1 := by
        by_contra hne
        exact hpriv_ne K₁ hK1 (undirTri_unique_of_two_edges hne hf3pK (hanc_p K₁ hK1) hf3J (hanc_I K₁ hK1))
      exact huncov (anc K₁ hK1) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨K₁, hK1⟩, Finset.mem_attach _ _, rfl⟩)) (hf3_eq ▸ hf3R)
    have hf12 : f₁ ≠ f₂ := fun h =>
      Finset.disjoint_left.mp (hM.2 I₁ (hS₁ hI1) I₂ (hS₁ hI2) hI12.symm) hf1I1 (h ▸ hf2I2)
    have hf13 : f₁ ≠ f₃ := fun h => hf3_not_M (h ▸ mem_packEdges.mpr ⟨I₁, hS₁ hI1, hf1I1⟩)
    have hf23 : f₂ ≠ f₃ := fun h => hf3_not_M (h ▸ mem_packEdges.mpr ⟨I₂, hS₁ hI2, hf2I2⟩)
    have hR1_edges : triEdges R₁ = {f₁, f₂, f₃} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      · rw [triEdges_card R₁, Finset.card_insert_of_notMem (by simp [hf12, hf13]), Finset.card_pair hf23]
    -- `R₁` avoids `M \ {I₁, I₂}` (its only edges in `packEdges M` are `f₁ ∈ I₁` and `f₂ ∈ I₂`).
    have hR1_disj_Mrest : ∀ J ∈ M, J ≠ I₁ → J ≠ I₂ → Disjoint (triEdges R₁) (triEdges J) :=
      fun J hJM hJ1 hJ2 => Finset.disjoint_left.mpr fun e heR heJ => by
        rw [hR1_edges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heR
        rcases heR with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (hM.2 I₁ (hS₁ hI1) J hJM hJ1.symm) hf1I1 heJ
        · exact Finset.disjoint_left.mp (hM.2 I₂ (hS₁ hI2) J hJM hJ2.symm) hf2I2 heJ
        · exact hf3_not_M (mem_packEdges.mpr ⟨J, hJM, heJ⟩)
    -- By `k4Free_no_tri_avoiding_spine`, `R₁` is edge-disjoint from BOTH `priv I₁` and `priv I₂`!
    have hR1_disj_pI1 : Disjoint (triEdges R₁) (triEdges (priv I₁)) := by
      by_contra hnd
      exact k4Free_no_tri_avoiding_spine hk4 (hpriv_ne I₁ hI1).symm (hanc_I I₁ hI1) (hanc_p I₁ hI1)
        (fun h => huncov (anc I₁ hI1) (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨I₁, hI1⟩, Finset.mem_attach _ _, rfl⟩)) h) hR1_I1 hnd
    have hR1_disj_pI2 : Disjoint (triEdges R₁) (triEdges (priv I₂)) := by
      by_contra hnd
      exact k4Free_no_tri_avoiding_spine hk4 (hpriv_ne I₂ hI2).symm (hanc_I I₂ hI2) (hanc_p I₂ hI2)
        (fun h => huncov (anc I₂ hI2) (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨I₂, hI2⟩, Finset.mem_attach _ _, rfl⟩)) h) hR1_I2 hnd
    -- Hence `(M \ {I₁, I₂}) ∪ {priv I₁, priv I₂, R₁}` is a packing of size `M.card + 1`!
    let Mrest : Finset (UndirTri G) := (M.erase I₁).erase I₂
    let Mplus : Finset (UndirTri G) := insert R₁ (insert (priv I₁) (insert (priv I₂) Mrest))
    have hR1_ne_p1 : R₁ ≠ priv I₁ := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty R₁; exact Finset.disjoint_left.mp hR1_disj_pI1 he (h ▸ he)
    have hR1_ne_p2 : R₁ ≠ priv I₂ := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty R₁; exact Finset.disjoint_left.mp hR1_disj_pI2 he (h ▸ he)
    have hp1_ne_p2 : priv I₁ ≠ priv I₂ := fun h => hI12 (hpriv_inj hI1 hI2 h).symm
    have hp1_not_rest : priv I₁ ∉ Mrest := fun h => by
      have hM1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
      obtain ⟨e, he⟩ := triEdges_nonempty (priv I₁)
      exact Finset.disjoint_left.mp (hpriv_only I₁ hI1 _ hM1 (hpriv_ne I₁ hI1)) he he
    have hp2_not_rest : priv I₂ ∉ Mrest := fun h => by
      have hM2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
      obtain ⟨e, he⟩ := triEdges_nonempty (priv I₂)
      exact Finset.disjoint_left.mp (hpriv_only I₂ hI2 _ hM2 (hpriv_ne I₂ hI2)) he he
    have hR1_not_rest : R₁ ∉ Mrest := fun h => hR1_not_M (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hMplus_pack : IsUndirTriPacking G H Mplus := by
      refine ⟨Finset.insert_subset hR1H (Finset.insert_subset (hpriv_H I₁ hI1)
        (Finset.insert_subset (hpriv_H I₂ hI2) ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hM.1)))),
        fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [Mplus, Mrest, Finset.mem_insert, Finset.mem_erase] at h1 h2
      rcases h1 with rfl | rfl | rfl | ⟨h12, h11, h1M⟩ <;>
        rcases h2 with rfl | rfl | rfl | ⟨h22, h21, h2M⟩
      all_goals
        first
        | exact (hne rfl).elim
        | exact hR1_disj_pI1 | exact hR1_disj_pI1.symm
        | exact hR1_disj_pI2 | exact hR1_disj_pI2.symm
        | exact hpriv_disj I₁ hI1 I₂ hI2 hI12.symm | exact (hpriv_disj I₁ hI1 I₂ hI2 hI12.symm).symm
        | exact hR1_disj_Mrest _ h2M h21 h22 | exact (hR1_disj_Mrest _ h1M h11 h12).symm
        | exact hpriv_only I₁ hI1 _ h2M h21 | exact (hpriv_only I₁ hI1 _ h1M h11).symm
        | exact hpriv_only I₂ hI2 _ h2M h22 | exact (hpriv_only I₂ hI2 _ h1M h12).symm
        | exact hM.2 _ h1M _ h2M hne
    have hMplus_card : Mplus.card = M.card + 1 := by
      dsimp only [Mplus]
      rw [Finset.card_insert_of_notMem (by simp [hR1_ne_p1, hR1_ne_p2, hR1_not_rest]),
        Finset.card_insert_of_notMem (by simp [hp1_ne_p2, hp1_not_rest]),
        Finset.card_insert_of_notMem hp2_not_rest]
      dsimp only [Mrest]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hI12, hS₁ hI2⟩),
        Finset.card_erase_of_mem (hS₁ hI1)]
      have h2 : 2 ≤ M.card := by
        have hsub : ({I₁, I₂} : Finset (UndirTri G)) ⊆ M :=
          Finset.insert_subset (hS₁ hI1) (Finset.singleton_subset_iff.mpr (hS₁ hI2))
        exact (Finset.card_pair hI12.symm).symm.le.trans (Finset.card_le_card hsub)
      omega
    have hle := card_le_nuUndir hMplus_pack
    rw [hMplus_card, hM_max] at hle; omega
  have htau := (tauUndir_le_card hC_cov).trans hC_card
  have hS_le : S₁.card ≤ M.card := Finset.card_le_card hS₁
  omega

end TheoremOneOneB

/-! ## Section 2 (Lemma 1.2a): Lexicographic Extremal `(O, A, P)` & Regional Cover Collapse -/

section RegionalCoverCollapse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A triangle is one-blue with respect to root packing `O` if it shares exactly one edge with `packEdges O`. -/
def IsOneBlue {G : SimpleGraph V} (O : Finset (UndirTri G)) (t : UndirTri G) : Prop :=
  (triEdges t ∩ packEdges O).card = 1

/-- A triangle is one-red with respect to root packing `O` if it shares exactly two edges with `packEdges O`. -/
def IsOneRed {G : SimpleGraph V} (O : Finset (UndirTri G)) (t : UndirTri G) : Prop :=
  (triEdges t ∩ packEdges O).card = 2

/-- A triangle is all-blue with respect to root packing `O` if all three of its edges lie in `packEdges O`. -/
def IsAllBlue {G : SimpleGraph V} (O : Finset (UndirTri G)) (t : UndirTri G) : Prop :=
  (triEdges t ∩ packEdges O).card = 3

/-- A triangle is all-red with respect to root packing `O` if it is edge-disjoint from `packEdges O`. -/
def IsAllRed {G : SimpleGraph V} (O : Finset (UndirTri G)) (t : UndirTri G) : Prop :=
  Disjoint (triEdges t) (packEdges O)

/-- An admissible `(O, A, P)` triple on `G`:
`O` is a triangle packing, `A` is a packing of one-blue triangles wrt `O`, and `P` is a packing
in `H := G - packEdges A`. -/
def IsAdmTriple {G : SimpleGraph V} (O A P : Finset (UndirTri G)) : Prop :=
  IsUndirTriPacking G (allUndirTris G) O ∧
  IsUndirTriPacking G (allUndirTris G) A ∧
  (∀ α ∈ A, IsOneBlue O α) ∧
  IsUndirTriPacking G (allUndirTris G) P ∧
  (∀ t ∈ P, Disjoint (triEdges t) (packEdges A))

/-- Sources `Q(O, P)`: the one-red triangles in `P` with respect to `O`. -/
noncomputable def sourcesOf {G : SimpleGraph V} (O P : Finset (UndirTri G)) : Finset (UndirTri G) :=
  P.filter (IsOneRed O)

/-- Lexicographic extremal triple `(O, A, P)` maximizing `(|O|, |A|, |Q(O, P)|, |P|)`. -/
def IsExtremalTriple {G : SimpleGraph V} (O A P : Finset (UndirTri G)) : Prop :=
  IsAdmTriple O A P ∧
  O.card = nuUndir G (allUndirTris G) ∧
  (∀ O' A' : Finset (UndirTri G), IsAdmTriple O' A' ∅ → O'.card = O.card → A'.card ≤ A.card) ∧
  (∀ O' A' P' : Finset (UndirTri G), IsAdmTriple O' A' P' → O'.card = O.card → A'.card = A.card →
    (sourcesOf O' P').card ≤ (sourcesOf O P).card) ∧
  (∀ P' : Finset (UndirTri G), IsAdmTriple O A P' → (sourcesOf O P').card = (sourcesOf O P).card → P'.card ≤ P.card)

/-- Existence of a lexicographic extremal triple `(O, A, P)` for every finite simple graph `G`. -/
lemma exists_extremal_triple (G : SimpleGraph V) :
    ∃ O A P : Finset (UndirTri G), IsExtremalTriple O A P := by
  let U := allUndirTris G
  let M : ℕ := U.card + 1
  let score (x : Finset (UndirTri G) × Finset (UndirTri G) × Finset (UndirTri G)) : ℕ :=
    x.1.card * M ^ 3 + x.2.1.card * M ^ 2 + (sourcesOf x.1 x.2.2).card * M + x.2.2.card
  let S : Finset (Finset (UndirTri G) × Finset (UndirTri G) × Finset (UndirTri G)) :=
    (U.powerset ×ˢ (U.powerset ×ˢ U.powerset)).filter fun x => IsAdmTriple x.1 x.2.1 x.2.2
  have hS_ne : S.Nonempty := by
    refine ⟨(∅, ∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩,
      ⟨Finset.empty_subset _, by simp⟩, ⟨Finset.empty_subset _, by simp⟩, by simp,
      ⟨Finset.empty_subset _, by simp⟩, by simp⟩⟩
  obtain ⟨⟨O, A, P⟩, hOAP_mem, hOAP_max⟩ := Finset.exists_max_image S score hS_ne
  have hAdm : IsAdmTriple O A P := (Finset.mem_filter.mp hOAP_mem).2
  have hmemS : ∀ {O' A' P'}, IsAdmTriple O' A' P' → (O', A', P') ∈ S := fun h =>
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr h.1.1, Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr h.2.1.1, Finset.mem_powerset.mpr h.2.2.2.1.1⟩⟩, h⟩
  have hltM : ∀ X : Finset (UndirTri G), X.card < M := fun X => by
    have : X.card ≤ U.card := Finset.card_le_card (Finset.subset_univ _)
    omega
  have hO_max : O.card = nuUndir G U := by
    apply le_antisymm (card_le_nuUndir hAdm.1)
    obtain ⟨O', hO', hO'c⟩ := exists_max_undirTriPacking G U
    have hA' : IsAdmTriple O' ∅ ∅ :=
      ⟨hO', ⟨Finset.empty_subset _, by simp⟩, by simp, ⟨Finset.empty_subset _, by simp⟩, by simp⟩
    have hle := hOAP_max (O', ∅, ∅) (hmemS hA')
    dsimp only [score] at hle
    have hse : sourcesOf O' ∅ = ∅ := by simp [sourcesOf]
    simp only [hse, Finset.card_empty, zero_mul, add_zero] at hle
    have h1 : A.card + 1 ≤ M := hltM A
    have h2 : (sourcesOf O P).card + 1 ≤ M := hltM (sourcesOf O P)
    have h3 : P.card + 1 ≤ M := hltM P
    have hbound : A.card * M ^ 2 + (sourcesOf O P).card * M + P.card < M ^ 3 := by nlinarith
    rw [← hO'c]
    by_contra hlt; push Not at hlt
    have hmul : (O.card + 1) * M ^ 3 ≤ O'.card * M ^ 3 := Nat.mul_le_mul_right _ hlt
    nlinarith
  refine ⟨O, A, P, hAdm, hO_max, ?_, ?_, ?_⟩
  · intro O' A' hA' hOeq
    have hle := hOAP_max (O', A', ∅) (hmemS hA')
    dsimp only [score] at hle
    have hse : sourcesOf O' ∅ = ∅ := by simp [sourcesOf]
    simp only [hse, Finset.card_empty, zero_mul, add_zero] at hle
    have h2 : (sourcesOf O P).card + 1 ≤ M := hltM (sourcesOf O P)
    have h3 : P.card + 1 ≤ M := hltM P
    have hbound : (sourcesOf O P).card * M + P.card < M ^ 2 := by nlinarith
    rw [hOeq] at hle
    by_contra hlt; push Not at hlt
    have hmul : (A.card + 1) * M ^ 2 ≤ A'.card * M ^ 2 := Nat.mul_le_mul_right _ hlt
    nlinarith
  · intro O' A' P' hA' hOeq hAeq
    have hle := hOAP_max (O', A', P') (hmemS hA')
    dsimp only [score] at hle
    have h3 := hltM P
    rw [hOeq, hAeq] at hle; nlinarith
  · intro P' hA' hQeq
    have hle := hOAP_max (O, A, P') (hmemS hA')
    dsimp only [score] at hle
    rw [hQeq] at hle; omega

/-- Every triangle `t` avoiding `packEdges O` cannot exist when `|O| = ν(G)`. -/
lemma no_allRed_of_maxO {G : SimpleGraph V} {O : Finset (UndirTri G)}
    (hO : IsUndirTriPacking G (allUndirTris G) O) (hO_max : O.card = nuUndir G (allUndirTris G))
    (t : UndirTri G) : ¬ IsAllRed O t := by
  intro hall
  have ht_not : t ∉ O := fun h => by
    obtain ⟨e, he⟩ := triEdges_nonempty t
    exact Finset.disjoint_left.mp hall he (mem_packEdges.mpr ⟨t, h, he⟩)
  have hpack : IsUndirTriPacking G (allUndirTris G) (insert t O) := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact (hne rfl).elim
    · exact hall.mono_right (fun e he => mem_packEdges.mpr ⟨t₂, h2', he⟩)
    · exact (hall.mono_right (fun e he => mem_packEdges.mpr ⟨t₁, h1', he⟩)).symm
    · exact hO.2 t₁ h1' t₂ h2' hne
  have hle := card_le_nuUndir hpack
  rw [Finset.card_insert_of_notMem ht_not, hO_max] at hle; omega

/-- No one-blue triangle exists in `H = G - packEdges A` when `A` has maximum size at `|O| = ν(G)`. -/
lemma no_oneBlue_in_H_of_maxA {G : SimpleGraph V} {O A : Finset (UndirTri G)}
    (hO : IsUndirTriPacking G (allUndirTris G) O)
    (hA : IsUndirTriPacking G (allUndirTris G) A)
    (hA_ob : ∀ α ∈ A, IsOneBlue O α)
    (hA_max : ∀ O' A' : Finset (UndirTri G), IsAdmTriple O' A' ∅ → O'.card = O.card → A'.card ≤ A.card)
    {t : UndirTri G} (ht_H : Disjoint (triEdges t) (packEdges A)) :
    ¬ IsOneBlue O t := by
  intro hob
  have ht_not : t ∉ A := fun h => by
    obtain ⟨e, he⟩ := triEdges_nonempty t
    exact Finset.disjoint_left.mp ht_H he (mem_packEdges.mpr ⟨t, h, he⟩)
  have hA' : IsUndirTriPacking G (allUndirTris G) (insert t A) := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact (hne rfl).elim
    · exact ht_H.mono_right (fun e he => mem_packEdges.mpr ⟨t₂, h2', he⟩)
    · exact (ht_H.mono_right (fun e he => mem_packEdges.mpr ⟨t₁, h1', he⟩)).symm
    · exact hA.2 t₁ h1' t₂ h2' hne
  have hadm : IsAdmTriple O (insert t A) ∅ :=
    ⟨hO, hA', fun α hα => by rcases Finset.mem_insert.mp hα with rfl | hα; exact hob; exact hA_ob α hα,
      ⟨Finset.empty_subset _, by simp⟩, by simp⟩
  have hle := hA_max O (insert t A) hadm rfl
  rw [Finset.card_insert_of_notMem ht_not] at hle; omega

/-- Helper: every triangle in `H = G - packEdges A` at extremal `(O, A)` is either one-red or all-blue. -/
lemma in_H_oneRed_or_allBlue {G : SimpleGraph V} {O A : Finset (UndirTri G)}
    (hO : IsUndirTriPacking G (allUndirTris G) O) (hO_max : O.card = nuUndir G (allUndirTris G))
    (hA : IsUndirTriPacking G (allUndirTris G) A) (hA_ob : ∀ α ∈ A, IsOneBlue O α)
    (hA_max : ∀ O' A' : Finset (UndirTri G), IsAdmTriple O' A' ∅ → O'.card = O.card → A'.card ≤ A.card)
    {t : UndirTri G} (ht_H : Disjoint (triEdges t) (packEdges A)) :
    IsOneRed O t ∨ IsAllBlue O t := by
  have hle3 : (triEdges t ∩ packEdges O).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (triEdges_card t))
  have hne0 : (triEdges t ∩ packEdges O).card ≠ 0 := fun h0 =>
    no_allRed_of_maxO hO hO_max t (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0))
  have hne1 : (triEdges t ∩ packEdges O).card ≠ 1 :=
    no_oneBlue_in_H_of_maxA hO hA hA_ob hA_max ht_H
  dsimp only [IsOneRed, IsAllBlue]; omega

private lemma k4Free_fourFace_local_cover {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {T1 T2 T3 T4 : UndirTri G}
    (hT12_ne : T1 ≠ T2) (hT23_ne : T2 ≠ T3) (hT34_ne : T3 ≠ T4)
    (hT13_disj : Disjoint (triEdges T1) (triEdges T3))
    (hT14_disj : Disjoint (triEdges T1) (triEdges T4))
    (hT24_disj : Disjoint (triEdges T2) (triEdges T4))
    {s1 : Sym2 V} (hs1_T1 : s1 ∈ triEdges T1) (hs1_T2 : s1 ∈ triEdges T2)
    (h23_nd : ¬ Disjoint (triEdges T3) (triEdges T2))
    (h34_nd : ¬ Disjoint (triEdges T3) (triEdges T4)) :
    ∃ C4 : Finset (Sym2 V),
      C4 ⊆ G.edgeFinset ∧ C4.card ≤ 3 ∧ (W5Free G (allUndirTris G) → C4.card ≤ 2) ∧
      ∀ J : UndirTri G,
        (¬ Disjoint (triEdges J) (triEdges T1) ∨ ¬ Disjoint (triEdges J) (triEdges T3)) →
        (¬ Disjoint (triEdges J) (triEdges T1) ∨ ¬ Disjoint (triEdges J) (triEdges T4)) →
        (¬ Disjoint (triEdges J) (triEdges T2) ∨ ¬ Disjoint (triEdges J) (triEdges T4)) →
        ∃ e ∈ C4, e ∈ triEdges J := by
  obtain ⟨g, hg3, hg2⟩ := Finset.not_disjoint_iff.mp h23_nd
  induction g using Sym2.ind with | h v w =>
  obtain ⟨c, hvw, hvc, hwc, hT2v, hT2e⟩ := undirTri_third_vertex hg2
  obtain ⟨d, _, hvd, hwd, hT3v, hT3e⟩ := undirTri_third_vertex hg3
  have hcd : c ≠ d := fun h => hT23_ne (Subtype.ext (by rw [hT2v, hT3v, h]))
  have hs1_ne_g : s1 ≠ s(v, w) := fun h => Finset.disjoint_left.mp hT13_disj hs1_T1 (h ▸ hg3)
  obtain ⟨s2, hs2_T3, hs2_T4⟩ := Finset.not_disjoint_iff.mp h34_nd
  have hs2_ne_g : s2 ≠ s(v, w) := fun h => Finset.disjoint_left.mp hT24_disj hg2 (h ▸ hs2_T4)
  have hmust_14 : ∀ J : UndirTri G, s1 ∉ triEdges J → s2 ∉ triEdges J →
      (¬ Disjoint (triEdges J) (triEdges T1) ∨ ¬ Disjoint (triEdges J) (triEdges T3)) →
      (¬ Disjoint (triEdges J) (triEdges T1) ∨ ¬ Disjoint (triEdges J) (triEdges T4)) →
      (¬ Disjoint (triEdges J) (triEdges T2) ∨ ¬ Disjoint (triEdges J) (triEdges T4)) →
      ¬ Disjoint (triEdges J) (triEdges T1) ∧ ¬ Disjoint (triEdges J) (triEdges T4) := by
    intro J hs1J hs2J h13 h14 h24
    rcases h14 with h1 | h4
    · refine ⟨h1, ?_⟩
      rcases h24 with h2 | h4
      · exact (k4Free_no_tri_avoiding_spine hk4 hT12_ne hs1_T1 hs1_T2 hs1J h1 h2).elim
      · exact h4
    · refine ⟨?_, h4⟩
      rcases h13 with h1 | h3
      · exact h1
      · exact (k4Free_no_tri_avoiding_spine hk4 hT34_ne hs2_T3 hs2_T4 hs2J h3 h4).elim
  have hdisj_case : ∀ (v' w' : V), v' ≠ w' → v' ≠ c → w' ≠ c → v' ≠ d → w' ≠ d →
      T2.1 = {v', w', c} → T3.1 = {v', w', d} →
      s1 = s(v', c) → s2 = s(w', d) →
      ∃ C4 : Finset (Sym2 V), C4 ⊆ G.edgeFinset ∧ C4.card ≤ 2 ∧
        ∀ J : UndirTri G, s1 ∉ triEdges J → s2 ∉ triEdges J →
          ¬ Disjoint (triEdges J) (triEdges T1) → ¬ Disjoint (triEdges J) (triEdges T4) → False := by
    intro v' w' hvw' hv'c hw'c hv'd hw'd h2v h3v hs1eq hs2eq
    obtain ⟨x, _, hv'x, hcx, hT1v, _⟩ := undirTri_third_vertex (hs1eq ▸ hs1_T1)
    obtain ⟨z, _, hw'z, hdz, hT4v, _⟩ := undirTri_third_vertex (hs2eq ▸ hs2_T4)
    have hxw' : x ≠ w' := fun h => hT12_ne (Subtype.ext (by rw [hT1v, h2v, h, Finset.pair_comm c w']))
    have hxd : x ≠ d := fun h => Finset.disjoint_left.mp hT13_disj
      (mem_triEdges_iff.mpr ⟨hv'd, by rw [hT1v]; simp, by rw [hT1v, h]; simp⟩)
      (mem_triEdges_iff.mpr ⟨hv'd, by rw [h3v]; simp, by rw [h3v]; simp⟩)
    have hzv' : z ≠ v' := fun h => hT34_ne (Subtype.ext (by rw [hT4v, h3v, h, Finset.pair_comm d v', Finset.insert_comm w' v']))
    have hzc : z ≠ c := fun h => Finset.disjoint_left.mp hT24_disj
      (mem_triEdges_iff.mpr ⟨hw'c, by rw [h2v]; simp, by rw [h2v]; simp⟩)
      (mem_triEdges_iff.mpr ⟨hw'c, by rw [hT4v]; simp, by rw [hT4v, h]; simp⟩)
    have hxz : x ≠ z := fun h => k4Free_contra_four hk4 hvw' hv'c hv'x hw'c hxw'.symm hcx
      (T2.2.2 v' (by rw [h2v]; simp) w' (by rw [h2v]; simp) hvw')
      (T2.2.2 v' (by rw [h2v]; simp) c (by rw [h2v]; simp) hv'c)
      (T1.2.2 v' (by rw [hT1v]; simp) x (by rw [hT1v]; simp) hv'x)
      (T2.2.2 w' (by rw [h2v]; simp) c (by rw [h2v]; simp) hw'c)
      (T4.2.2 w' (by rw [hT4v]; simp) x (by rw [hT4v, h]; simp) hxw'.symm)
      (T1.2.2 c (by rw [hT1v]; simp) x (by rw [hT1v]; simp) hcx)
    refine ⟨{s1, s2}, Finset.insert_subset (triEdges_subset_edgeFinset T1 hs1_T1)
      (Finset.singleton_subset_iff.mpr (triEdges_subset_edgeFinset T4 hs2_T4)),
      Finset.card_insert_le _ _, fun J _ _ hJ1 hJ4 => ?_⟩
    obtain ⟨e1, he1J, he1T1⟩ := Finset.not_disjoint_iff.mp hJ1
    obtain ⟨e4, he4J, he4T4⟩ := Finset.not_disjoint_iff.mp hJ4
    induction e1 using Sym2.ind with | h a1 b1 =>
    induction e4 using Sym2.ind with | h a4 b4 =>
    obtain ⟨hab1, ha1J, hb1J⟩ := mem_triEdges_iff.mp he1J
    obtain ⟨hab4, ha4J, hb4J⟩ := mem_triEdges_iff.mp he4J
    have ha1 : a1 ∈ ({v', c, x} : Finset V) := hT1v ▸ (mem_triEdges_iff.mp he1T1).2.1
    have hb1 : b1 ∈ ({v', c, x} : Finset V) := hT1v ▸ (mem_triEdges_iff.mp he1T1).2.2
    have ha4 : a4 ∈ ({w', d, z} : Finset V) := hT4v ▸ (mem_triEdges_iff.mp he4T4).2.1
    have hb4 : b4 ∈ ({w', d, z} : Finset V) := hT4v ▸ (mem_triEdges_iff.mp he4T4).2.2
    have hdisj_V : Disjoint ({v', c, x} : Finset V) {w', d, z} := by
      rw [Finset.disjoint_left]; intro u h1 h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h4
      rcases h1 with rfl | rfl | rfl <;> rcases h4 with h | h | h
      all_goals
        first | exact hvw' h | exact hv'd h | exact hzv' h.symm
              | exact hw'c h.symm | exact hcd h | exact hzc h.symm
              | exact hxw' h | exact hxd h | exact hxz h
    have h4sub : ({a1, b1, a4, b4} : Finset V) ⊆ J.1 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have h4c : ({a1, b1, a4, b4} : Finset V).card = 4 := by
      have hne14 : a1 ≠ a4 := fun h => Finset.disjoint_left.mp hdisj_V ha1 (h ▸ ha4)
      have hne14b : a1 ≠ b4 := fun h => Finset.disjoint_left.mp hdisj_V ha1 (h ▸ hb4)
      have hne24 : b1 ≠ a4 := fun h => Finset.disjoint_left.mp hdisj_V hb1 (h ▸ ha4)
      have hne24b : b1 ≠ b4 := fun h => Finset.disjoint_left.mp hdisj_V hb1 (h ▸ hb4)
      rw [Finset.card_insert_of_notMem (by simp [hab1, hne14, hne14b]),
        Finset.card_insert_of_notMem (by simp [hne24, hne24b]), Finset.card_pair hab4]
    have hle := Finset.card_le_card h4sub
    rw [h4c, J.2.1] at hle; omega
  have hfan_case : ∀ (v' w' : V), v' ≠ w' → v' ≠ c → w' ≠ c → v' ≠ d → w' ≠ d →
      T2.1 = {v', w', c} → T3.1 = {v', w', d} →
      s1 = s(v', c) → s2 = s(v', d) →
      ∃ C4 : Finset (Sym2 V), C4 ⊆ G.edgeFinset ∧ C4.card ≤ 3 ∧
        (W5Free G (allUndirTris G) → C4.card ≤ 2) ∧
        ∀ J : UndirTri G,
          (¬ Disjoint (triEdges J) (triEdges T1) ∨ ¬ Disjoint (triEdges J) (triEdges T3)) →
          (¬ Disjoint (triEdges J) (triEdges T1) ∨ ¬ Disjoint (triEdges J) (triEdges T4)) →
          (¬ Disjoint (triEdges J) (triEdges T2) ∨ ¬ Disjoint (triEdges J) (triEdges T4)) →
          ∃ e ∈ C4, e ∈ triEdges J := by
    intro v' w' hvw' hv'c hw'c hv'd hw'd h2v h3v hs1eq hs2eq
    obtain ⟨x, _, hv'x, hcx, hT1v, hT1e⟩ := undirTri_third_vertex (hs1eq ▸ hs1_T1)
    obtain ⟨z, _, hv'z, hdz, hT4v, hT4e⟩ := undirTri_third_vertex (hs2eq ▸ hs2_T4)
    have hxw' : x ≠ w' := fun h => hT12_ne (Subtype.ext (by rw [hT1v, h2v, h, Finset.pair_comm c w']))
    have hxd : x ≠ d := fun h => Finset.disjoint_left.mp hT13_disj
      (mem_triEdges_iff.mpr ⟨hv'd, by rw [hT1v]; simp, by rw [hT1v, h]; simp⟩)
      (mem_triEdges_iff.mpr ⟨hv'd, by rw [h3v]; simp, by rw [h3v]; simp⟩)
    have hzw' : z ≠ w' := fun h => hT34_ne (Subtype.ext (by rw [hT4v, h3v, h, Finset.pair_comm d w']))
    have hzc : z ≠ c := fun h => Finset.disjoint_left.mp hT24_disj
      (mem_triEdges_iff.mpr ⟨hv'c, by rw [h2v]; simp, by rw [h2v]; simp⟩)
      (mem_triEdges_iff.mpr ⟨hv'c, by rw [hT4v]; simp, by rw [hT4v, h]; simp⟩)
    have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hT14_disj
      (mem_triEdges_iff.mpr ⟨hv'x, by rw [hT1v]; simp, by rw [hT1v]; simp⟩)
      (mem_triEdges_iff.mpr ⟨hv'x, by rw [hT4v]; simp, by rw [hT4v, ← h]; simp⟩)
    have hJ_xz : ∀ J : UndirTri G, s1 ∉ triEdges J → s2 ∉ triEdges J →
        ¬ Disjoint (triEdges J) (triEdges T1) → ¬ Disjoint (triEdges J) (triEdges T4) →
        s(x, z) ∈ triEdges J ∧ J.1 = {v', x, z} := by
      intro J hs1J hs2J hJ1 hJ4
      obtain ⟨e1, he1J, he1T1⟩ := Finset.not_disjoint_iff.mp hJ1
      obtain ⟨e4, he4J, he4T4⟩ := Finset.not_disjoint_iff.mp hJ4
      rw [hT1e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he1T1
      rw [hT4e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he4T4
      have he1' : e1 = s(c, x) ∨ e1 = s(v', x) := by
        rcases he1T1 with rfl | rfl | rfl
        · exact (hs1J (hs1eq.symm ▸ he1J)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have he4' : e4 = s(d, z) ∨ e4 = s(v', z) := by
        rcases he4T4 with rfl | rfl | rfl
        · exact (hs2J (hs2eq.symm ▸ he4J)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h3v_contra : ∀ a b p q : V, a ≠ b → p ≠ q → a ≠ p → a ≠ q → b ≠ p → b ≠ q →
          s(a, b) ∈ triEdges J → s(p, q) ∈ triEdges J → False := by
        intro a b p q hab hpq hap haq hbp hbq h1 h2
        have hsub : ({a, b, p, q} : Finset V) ⊆ J.1 := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact (mem_triEdges_iff.mp h1).2.1
          · exact (mem_triEdges_iff.mp h1).2.2
          · exact (mem_triEdges_iff.mp h2).2.1
          · exact (mem_triEdges_iff.mp h2).2.2
        have h4c : ({a, b, p, q} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hap, haq]),
            Finset.card_insert_of_notMem (by simp [hbp, hbq]), Finset.card_pair hpq]
        have hle := Finset.card_le_card hsub; rw [h4c, J.2.1] at hle; omega
      rcases he1' with rfl | rfl <;> rcases he4' with rfl | rfl
      · exact (h3v_contra c x d z hcx hdz hcd hzc.symm hxd hxz he1J he4J).elim
      · exact (h3v_contra c x v' z hcx hv'z hv'c.symm hzc.symm hv'x.symm hxz he1J he4J).elim
      · exact (h3v_contra v' x d z hv'x hdz hv'd hv'z hxd hxz he1J he4J).elim
      · have hvJ : v' ∈ J.1 := (mem_triEdges_iff.mp he1J).2.1
        have hxJ : x ∈ J.1 := (mem_triEdges_iff.mp he1J).2.2
        have hzJ : z ∈ J.1 := (mem_triEdges_iff.mp he4J).2.2
        have hJeq : J.1 = {v', x, z} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · rw [J.2.1, Finset.card_insert_of_notMem (by simp [hv'x, hv'z]), Finset.card_pair hxz]
        exact ⟨mem_triEdges_iff.mpr ⟨hxz, hxJ, hzJ⟩, hJeq⟩
    let C4 : Finset (Sym2 V) := if G.Adj x z then {s1, s2, s(x, z)} else {s1, s2}
    refine ⟨C4, ?_, ?_, ?_, fun J h13 h14 h24 => ?_⟩
    · dsimp only [C4]; split_ifs with hxz_adj
      · exact Finset.insert_subset (triEdges_subset_edgeFinset T1 hs1_T1)
          (Finset.insert_subset (triEdges_subset_edgeFinset T4 hs2_T4)
            (Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr hxz_adj)))
      · exact Finset.insert_subset (triEdges_subset_edgeFinset T1 hs1_T1)
          (Finset.singleton_subset_iff.mpr (triEdges_subset_edgeFinset T4 hs2_T4))
    · dsimp only [C4]; split_ifs
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      · have hle := Finset.card_insert_le s1 ({s2} : Finset (Sym2 V))
        rw [Finset.card_singleton] at hle; omega
    · intro hw5
      have hnot_xz : ¬ G.Adj x z := by
        intro hxz_adj
        let rim : Fin 5 → V := ![x, c, w', d, z]
        have hrim_inj : Function.Injective rim := fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp [rim] at hij ⊢
          all_goals
            first
            | exact (hcx hij.symm).elim | exact (hcx hij).elim
            | exact (hxw' hij).elim | exact (hxw' hij.symm).elim
            | exact (hxd hij).elim | exact (hxd hij.symm).elim
            | exact (hxz hij).elim | exact (hxz hij.symm).elim
            | exact (hw'c hij.symm).elim | exact (hw'c hij).elim
            | exact (hcd hij).elim | exact (hcd hij.symm).elim
            | exact (hzc hij.symm).elim | exact (hzc hij).elim
            | exact (hw'd hij).elim | exact (hw'd hij.symm).elim
            | exact (hzw' hij.symm).elim | exact (hzw' hij).elim
            | exact (hdz hij).elim | exact (hdz hij.symm).elim
        have hrim_ne : ∀ i : Fin 5, rim i ≠ v' := fun i => by
          fin_cases i <;> simp [rim, hv'x.symm, hv'c.symm, hvw'.symm, hv'd.symm, hv'z.symm]
        let T5 : UndirTri G := ⟨{v', z, x}, ⟨by
          rw [Finset.card_insert_of_notMem (by simp [hv'z, hv'x]), Finset.card_pair hxz.symm],
          fun p hp q hq hpq => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
            have hvz := T4.2.2 v' (by rw [hT4v]; simp) z (by rw [hT4v]; simp) hv'z
            have hvx := T1.2.2 v' (by rw [hT1v]; simp) x (by rw [hT1v]; simp) hv'x
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            all_goals
              first | exact (hpq rfl).elim | exact hvz | exact hvz.symm
                    | exact hvx | exact hvx.symm | exact hxz_adj | exact hxz_adj.symm⟩⟩
        refine hw5 ⟨v', rim, hrim_inj, hrim_ne, fun i => ?_⟩
        fin_cases i
        · exact ⟨T1, Finset.mem_univ _, by rw [hT1v]; change ({v', c, x} : Finset V) = {v', x, c}; rw [Finset.pair_comm c x]⟩
        · exact ⟨T2, Finset.mem_univ _, by rw [h2v]; change ({v', w', c} : Finset V) = {v', c, w'}; rw [Finset.pair_comm w' c]⟩
        · exact ⟨T3, Finset.mem_univ _, by rw [h3v]; rfl⟩
        · exact ⟨T4, Finset.mem_univ _, by rw [hT4v]; rfl⟩
        · exact ⟨T5, Finset.mem_univ _, rfl⟩
      dsimp only [C4]; simp only [hnot_xz, ↓reduceIte]; exact Finset.card_insert_le _ _
    · by_cases hs1J : s1 ∈ triEdges J
      · exact ⟨s1, by dsimp only [C4]; split_ifs <;> simp, hs1J⟩
      · by_cases hs2J : s2 ∈ triEdges J
        · exact ⟨s2, by dsimp only [C4]; split_ifs <;> simp, hs2J⟩
        · obtain ⟨hJ1, hJ4⟩ := hmust_14 J hs1J hs2J h13 h14 h24
          obtain ⟨hxzJ, _⟩ := hJ_xz J hs1J hs2J hJ1 hJ4
          have hxz_adj : G.Adj x z := SimpleGraph.mem_edgeFinset.mp (triEdges_subset_edgeFinset J hxzJ)
          exact ⟨s(x, z), by dsimp only [C4]; simp [hxz_adj], hxzJ⟩
  have hs1_or : s1 = s(v, c) ∨ s1 = s(w, c) := by
    have h := hs1_T2; rw [hT2e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact (hs1_ne_g h).elim
    · exact Or.inr h
    · exact Or.inl h
  have hs2_or : s2 = s(v, d) ∨ s2 = s(w, d) := by
    have h := hs2_T3; rw [hT3e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact (hs2_ne_g h).elim
    · exact Or.inr h
    · exact Or.inl h
  rcases hs1_or with hs1eq | hs1eq <;> rcases hs2_or with hs2eq | hs2eq
  · exact hfan_case v w hvw hvc hwc hvd hwd hT2v hT3v hs1eq hs2eq
  · obtain ⟨_, _, _, hno⟩ := hdisj_case v w hvw hvc hwc hvd hwd hT2v hT3v hs1eq hs2eq
    refine ⟨{s1, s2}, Finset.insert_subset (triEdges_subset_edgeFinset T1 hs1_T1)
      (Finset.singleton_subset_iff.mpr (triEdges_subset_edgeFinset T4 hs2_T4)),
      by have hle := Finset.card_insert_le s1 ({s2} : Finset (Sym2 V)); rw [Finset.card_singleton] at hle; omega,
      fun _ => Finset.card_insert_le _ _,
      fun J h13 h14 h24 => ?_⟩
    by_cases hs1J : s1 ∈ triEdges J
    · exact ⟨s1, by simp, hs1J⟩
    · by_cases hs2J : s2 ∈ triEdges J
      · exact ⟨s2, by simp, hs2J⟩
      · obtain ⟨hJ1, hJ4⟩ := hmust_14 J hs1J hs2J h13 h14 h24
        exact (hno J hs1J hs2J hJ1 hJ4).elim
  · have h2v' : T2.1 = {w, v, c} := by rw [hT2v, Finset.insert_comm v w]
    have h3v' : T3.1 = {w, v, d} := by rw [hT3v, Finset.insert_comm v w]
    obtain ⟨_, _, _, hno⟩ := hdisj_case w v hvw.symm hwc hvc hwd hvd h2v' h3v' hs1eq hs2eq
    refine ⟨{s1, s2}, Finset.insert_subset (triEdges_subset_edgeFinset T1 hs1_T1)
      (Finset.singleton_subset_iff.mpr (triEdges_subset_edgeFinset T4 hs2_T4)),
      by have hle := Finset.card_insert_le s1 ({s2} : Finset (Sym2 V)); rw [Finset.card_singleton] at hle; omega,
      fun _ => Finset.card_insert_le _ _,
      fun J h13 h14 h24 => ?_⟩
    by_cases hs1J : s1 ∈ triEdges J
    · exact ⟨s1, by simp, hs1J⟩
    · by_cases hs2J : s2 ∈ triEdges J
      · exact ⟨s2, by simp, hs2J⟩
      · obtain ⟨hJ1, hJ4⟩ := hmust_14 J hs1J hs2J h13 h14 h24
        exact (hno J hs1J hs2J hJ1 hJ4).elim
  · have h2v' : T2.1 = {w, v, c} := by rw [hT2v, Finset.insert_comm v w]
    have h3v' : T3.1 = {w, v, d} := by rw [hT3v, Finset.insert_comm v w]
    exact hfan_case w v hvw.symm hwc hvc hwd hvd h2v' h3v' hs1eq hs2eq

/-- For any `(O', A', Q')` with `|O'| = ν(G)`, `|A'|` maximal at `|O'|`, and `Q'` a packing of
one-red triangles in `G - packEdges A'`, define the paired roots `O_A`, touched paired roots `O_T`,
and prove **Lemma 1.2a (Regional Cover Collapse)**:
1. `K₄`-free: `tauUndir G (allUndirTris G) + 2 * A'.card + u' ≤ 3 * O'.card`;
2. `(K₄, W₅)`-free: `tauUndir G (allUndirTris G) + 2 * A'.card + 2 * u' ≤ 3 * O'.card`. -/
theorem k4Free_regional_cover_general {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O' A' Q' : Finset (UndirTri G)}
    (hO' : IsUndirTriPacking G (allUndirTris G) O')
    (hO'_max : O'.card = nuUndir G (allUndirTris G))
    (hA' : IsUndirTriPacking G (allUndirTris G) A')
    (hA'_ob : ∀ α ∈ A', IsOneBlue O' α)
    (hA'_max : ∀ O'' A'' : Finset (UndirTri G), IsAdmTriple O'' A'' ∅ → O''.card = O'.card → A''.card ≤ A'.card)
    (hQ' : IsUndirTriPacking G (allUndirTris G) Q')
    (hQ'_H : ∀ q ∈ Q', Disjoint (triEdges q) (packEdges A'))
    (hQ'_or : ∀ q ∈ Q', IsOneRed O' q) :
    let pairedRoots := O'.filter fun r => ∃ α ∈ A', ¬ Disjoint (triEdges r) (triEdges α)
    let touchedPaired := pairedRoots.filter fun r => ∃ q ∈ Q', ¬ Disjoint (triEdges r) (triEdges q)
    tauUndir G (allUndirTris G) + 2 * A'.card + touchedPaired.card ≤ 3 * O'.card ∧
    (W5Free G (allUndirTris G) →
      tauUndir G (allUndirTris G) + 2 * A'.card + 2 * touchedPaired.card ≤ 3 * O'.card) := by
  intro pairedRoots touchedPaired
  -- Step 1: Each `α ∈ A'` meets a unique root `r(α) ∈ O'` on spine `s(α)`, and `α ↦ r(α)` is injective.
  have hex_rA : ∀ α ∈ A', ∃ r ∈ O', ∃ e, e ∈ triEdges α ∧ e ∈ triEdges r ∧
      triEdges α ∩ packEdges O' = {e} := fun α hα => by
    obtain ⟨e, heq⟩ := Finset.card_eq_one.mp (hA'_ob α hα)
    have hm : e ∈ triEdges α ∩ packEdges O' := heq ▸ Finset.mem_singleton_self e
    obtain ⟨heα, heO⟩ := Finset.mem_inter.mp hm
    obtain ⟨r, hrO, her⟩ := mem_packEdges.mp heO
    exact ⟨r, hrO, e, heα, her, heq⟩
  choose rootOf hrootO spineOf hspA hspR hspEq using hex_rA
  have hα_disj_other : ∀ α (hα : α ∈ A'), ∀ r ∈ O', r ≠ rootOf α hα → Disjoint (triEdges α) (triEdges r) := by
    intro α hα r hrO hne
    rw [Finset.disjoint_left]; intro e heα her
    have heq : e = spineOf α hα := Finset.mem_singleton.mp
      (hspEq α hα ▸ Finset.mem_inter.mpr ⟨heα, mem_packEdges.mpr ⟨r, hrO, her⟩⟩)
    exact hne (owner_unique_of_pairwiseDisjoint hO'.2 hrO (hrootO α hα) (heq ▸ her) (hspR α hα))
  have hα_ne_root : ∀ α (hα : α ∈ A'), α ≠ rootOf α hα := fun α hα hEq => by
    have h1 := hA'_ob α hα; dsimp only [IsOneBlue] at h1
    have hsub : triEdges α ⊆ triEdges α ∩ packEdges O' := fun e he =>
      Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨rootOf α hα, hrootO α hα, hEq ▸ he⟩⟩
    have := (triEdges_card α).symm.le.trans (Finset.card_le_card hsub)
    omega
  have hroot_inj : ∀ α₁ (h1 : α₁ ∈ A') α₂ (h2 : α₂ ∈ A'), rootOf α₁ h1 = rootOf α₂ h2 → α₁ = α₂ := by
    intro α₁ h1 α₂ h2 heq
    by_contra hne
    let r := rootOf α₁ h1
    have hrO : r ∈ O' := hrootO α₁ h1
    have h1not : α₁ ∉ O'.erase r := fun h => by
      have hne' := (Finset.mem_erase.mp h).1; have hO1 := (Finset.mem_erase.mp h).2
      obtain ⟨e, he⟩ := triEdges_nonempty α₁
      exact Finset.disjoint_left.mp (hα_disj_other α₁ h1 α₁ hO1 hne') he he
    have h2not : α₂ ∉ O'.erase r := fun h => by
      have hne' := (Finset.mem_erase.mp h).1; have hO2 := (Finset.mem_erase.mp h).2
      obtain ⟨e, he⟩ := triEdges_nonempty α₂
      exact Finset.disjoint_left.mp (hα_disj_other α₂ h2 α₂ hO2 (heq ▸ hne')) he he
    have hpack : IsUndirTriPacking G (allUndirTris G) (insert α₁ (insert α₂ (O'.erase r))) := by
      refine ⟨Finset.subset_univ _, fun t₁ ht1 t₂ ht2 htne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_erase] at ht1 ht2
      rcases ht1 with h1' | h1' | ⟨h1r, h1O⟩ <;> rcases ht2 with h2' | h2' | ⟨h2r, h2O⟩
      all_goals try subst t₁
      all_goals try subst t₂
      all_goals
        first
        | exact (htne rfl).elim
        | exact hA'.2 _ h1 _ h2 hne | exact (hA'.2 _ h1 _ h2 hne).symm
        | exact hα_disj_other α₁ h1 _ h2O h2r | exact (hα_disj_other α₁ h1 _ h1O h1r).symm
        | exact hα_disj_other α₂ h2 _ h2O (heq ▸ h2r) | exact (hα_disj_other α₂ h2 _ h1O (heq ▸ h1r)).symm
        | exact hO'.2 _ h1O _ h2O htne
    have hle := card_le_nuUndir hpack
    rw [Finset.card_insert_of_notMem (by simp [hne, h1not]), Finset.card_insert_of_notMem h2not,
      Finset.card_erase_of_mem hrO, hO'_max] at hle
    have hpos : 1 ≤ O'.card := Finset.card_pos.mpr ⟨r, hrO⟩
    omega
  -- Every `q ∈ Q'` meets TWO distinct roots `r₁ ≠ r₂ ∈ O'` (since `|E(q) ∩ packEdges O'| = 2`,
  -- and two edges in the same root `r` would force `q = r`, contradicting `IsOneRed O' q`).
  have hq_two_roots : ∀ q ∈ Q', ∃ r₁ ∈ O', ∃ r₂ ∈ O', r₁ ≠ r₂ ∧
      (∃ e₁, e₁ ∈ triEdges q ∧ e₁ ∈ triEdges r₁) ∧
      (∃ e₂, e₂ ∈ triEdges q ∧ e₂ ∈ triEdges r₂) ∧
      (∀ r ∈ O', r ≠ r₁ → r ≠ r₂ → Disjoint (triEdges q) (triEdges r)) := by
    intro q hq
    obtain ⟨e₁, e₂, he12, heq⟩ := Finset.card_eq_two.mp (hQ'_or q hq)
    have h1m : e₁ ∈ triEdges q ∩ packEdges O' := heq ▸ by simp
    have h2m : e₂ ∈ triEdges q ∩ packEdges O' := heq ▸ by simp
    obtain ⟨r₁, hr1O, he1r1⟩ := mem_packEdges.mp (Finset.mem_inter.mp h1m).2
    obtain ⟨r₂, hr2O, he2r2⟩ := mem_packEdges.mp (Finset.mem_inter.mp h2m).2
    have hr12 : r₁ ≠ r₂ := fun h => by
      subst h
      have hqr : q = r₁ := undirTri_unique_of_two_edges he12
        (Finset.mem_inter.mp h1m).1 (Finset.mem_inter.mp h2m).1 he1r1 he2r2
      have h3 := triEdges_card q
      have hsub : triEdges q ⊆ triEdges q ∩ packEdges O' := fun e he =>
        Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r₁, hr1O, hqr ▸ he⟩⟩
      have h2 := hQ'_or q hq; dsimp only [IsOneRed] at h2
      have := h3.symm.le.trans (Finset.card_le_card hsub); omega
    refine ⟨r₁, hr1O, r₂, hr2O, hr12, ⟨e₁, (Finset.mem_inter.mp h1m).1, he1r1⟩,
      ⟨e₂, (Finset.mem_inter.mp h2m).1, he2r2⟩, fun r hrO hne1 hne2 => Finset.disjoint_left.mpr fun e heq' her => ?_⟩
    have hm : e ∈ ({e₁, e₂} : Finset (Sym2 V)) :=
      heq ▸ Finset.mem_inter.mpr ⟨heq', mem_packEdges.mpr ⟨r, hrO, her⟩⟩
    rcases Finset.mem_insert.mp hm with rfl | hm2
    · exact hne1 (owner_unique_of_pairwiseDisjoint hO'.2 hrO hr1O her he1r1)
    · exact hne2 (owner_unique_of_pairwiseDisjoint hO'.2 hrO hr2O her (Finset.mem_singleton.mp hm2 ▸ he2r2))
  -- (R2) No `q ∈ Q'` touches two paired roots!
  have hno_two_paired : ∀ q ∈ Q', ∀ α₁ (h1 : α₁ ∈ A') α₂ (h2 : α₂ ∈ A'),
      α₁ ≠ α₂ → ¬ Disjoint (triEdges q) (triEdges (rootOf α₁ h1)) →
      Disjoint (triEdges q) (triEdges (rootOf α₂ h2)) := by
    intro q hq α₁ h1 α₂ h2 hne hnd1
    by_contra hnd2
    let r₁ := rootOf α₁ h1; let r₂ := rootOf α₂ h2
    have hr12 : r₁ ≠ r₂ := fun h => hne (hroot_inj α₁ h1 α₂ h2 h)
    obtain ⟨ra, hraO, rb, hrbO, hrab, ⟨ea, hea_q, hea_r⟩, ⟨eb, heb_q, heb_r⟩, hq_only⟩ := hq_two_roots q hq
    have hr1_mem : r₁ = ra ∨ r₁ = rb := by
      by_contra hno; push Not at hno; exact hnd1 (hq_only r₁ (hrootO α₁ h1) hno.1 hno.2)
    have hr2_mem : r₂ = ra ∨ r₂ = rb := by
      by_contra hno; push Not at hno; exact hnd2 (hq_only r₂ (hrootO α₂ h2) hno.1 hno.2)
    have hq_disj_rest : ∀ r ∈ O', r ≠ r₁ → r ≠ r₂ → Disjoint (triEdges q) (triEdges r) := fun r hrO h1r h2r => by
      apply hq_only r hrO <;> rintro rfl <;> rcases hr1_mem with h | h <;> rcases hr2_mem with h' | h' <;>
        first | exact h1r h.symm | exact h2r h'.symm | exact hr12 (h.trans h'.symm)
    let Orest := (O'.erase r₁).erase r₂
    have hnot1 : α₁ ∉ Orest := fun h => by
      have hne' := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
      have hO'1 := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
      obtain ⟨e, he⟩ := triEdges_nonempty α₁
      exact Finset.disjoint_left.mp (hα_disj_other α₁ h1 α₁ hO'1 hne') he he
    have hnot2 : α₂ ∉ Orest := fun h => by
      have hne' := (Finset.mem_erase.mp h).1
      have hO'2 := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
      obtain ⟨e, he⟩ := triEdges_nonempty α₂
      exact Finset.disjoint_left.mp (hα_disj_other α₂ h2 α₂ hO'2 hne') he he
    have hnotq : q ∉ Orest := fun h => by
      have hq2 := (Finset.mem_erase.mp h).1
      have hq1 := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
      have hqO := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
      obtain ⟨e, he⟩ := triEdges_nonempty q
      exact Finset.disjoint_left.mp (hq_disj_rest q hqO hq1 hq2) he he
    have hq_ne1 : q ≠ α₁ := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty q
      exact Finset.disjoint_left.mp (hQ'_H q hq) he (mem_packEdges.mpr ⟨α₁, h1, h ▸ he⟩)
    have hq_ne2 : q ≠ α₂ := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty q
      exact Finset.disjoint_left.mp (hQ'_H q hq) he (mem_packEdges.mpr ⟨α₂, h2, h ▸ he⟩)
    have hpack : IsUndirTriPacking G (allUndirTris G) (insert q (insert α₁ (insert α₂ Orest))) := by
      refine ⟨Finset.subset_univ _, fun t₁ ht1 t₂ ht2 htne => ?_⟩
      simp only [Orest, Finset.mem_insert, Finset.mem_erase] at ht1 ht2
      rcases ht1 with h1' | h1' | h1' | ⟨h1r2, h1r1, h1O⟩ <;>
        rcases ht2 with h2' | h2' | h2' | ⟨h2r2, h2r1, h2O⟩
      all_goals try subst t₁
      all_goals try subst t₂
      all_goals
        first
        | exact (htne rfl).elim
        | exact (hQ'_H q hq).mono_right (fun e he => mem_packEdges.mpr ⟨α₁, h1, he⟩)
        | exact ((hQ'_H q hq).mono_right (fun e he => mem_packEdges.mpr ⟨α₁, h1, he⟩)).symm
        | exact (hQ'_H q hq).mono_right (fun e he => mem_packEdges.mpr ⟨α₂, h2, he⟩)
        | exact ((hQ'_H q hq).mono_right (fun e he => mem_packEdges.mpr ⟨α₂, h2, he⟩)).symm
        | exact hA'.2 _ h1 _ h2 hne | exact (hA'.2 _ h1 _ h2 hne).symm
        | exact hq_disj_rest _ h2O h2r1 h2r2 | exact (hq_disj_rest _ h1O h1r1 h1r2).symm
        | exact hα_disj_other α₁ h1 _ h2O h2r1 | exact (hα_disj_other α₁ h1 _ h1O h1r1).symm
        | exact hα_disj_other α₂ h2 _ h2O h2r2 | exact (hα_disj_other α₂ h2 _ h1O h1r2).symm
        | exact hO'.2 _ h1O _ h2O htne
    have hle := card_le_nuUndir hpack
    rw [Finset.card_insert_of_notMem (by simp [hq_ne1, hq_ne2, hnotq]),
      Finset.card_insert_of_notMem (by simp [hne, hnot1]),
      Finset.card_insert_of_notMem hnot2,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, hrootO α₂ h2⟩),
      Finset.card_erase_of_mem (hrootO α₁ h1), hO'_max] at hle
    have h2O : 2 ≤ O'.card := by
      have hsub : ({r₁, r₂} : Finset (UndirTri G)) ⊆ O' :=
        Finset.insert_subset (hrootO α₁ h1) (Finset.singleton_subset_iff.mpr (hrootO α₂ h2))
      exact (Finset.card_pair hr12).symm.le.trans (Finset.card_le_card hsub)
    omega
  -- (R3) Each paired root `r(α)` is met by AT MOST ONE source `q ∈ Q'`!
  have hone_q_per_paired : ∀ α (hα : α ∈ A'), ∀ q₁ ∈ Q', ∀ q₂ ∈ Q',
      ¬ Disjoint (triEdges q₁) (triEdges (rootOf α hα)) →
      ¬ Disjoint (triEdges q₂) (triEdges (rootOf α hα)) → q₁ = q₂ := by
    intro α hα q₁ hq1 q₂ hq2 hnd1 hnd2
    by_contra hne
    let r := rootOf α hα
    -- Flip `O'' := (O' \ {r}) ∪ {α}` (`|O''| = k`), `A'' := (A' \ {α}) ∪ {q₁, q₂}` (`|A''| = a + 1`)!
    let O'' : Finset (UndirTri G) := insert α (O'.erase r)
    have hα_not_O : α ∉ O'.erase r := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty α
      exact Finset.disjoint_left.mp (hα_disj_other α hα α (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) he he
    have hO''_pack : IsUndirTriPacking G (allUndirTris G) O'' := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 htne => ?_⟩
      simp only [O'', Finset.mem_insert, Finset.mem_erase] at h1 h2
      rcases h1 with h1' | ⟨h1r, h1O⟩ <;> rcases h2 with h2' | ⟨h2r, h2O⟩
      all_goals try subst t₁
      all_goals try subst t₂
      · exact (htne rfl).elim
      · exact hα_disj_other α hα _ h2O h2r
      · exact (hα_disj_other α hα _ h1O h1r).symm
      · exact hO'.2 _ h1O _ h2O htne
    have hO''_card : O''.card = O'.card := by
      dsimp only [O'']; rw [Finset.card_insert_of_notMem hα_not_O, Finset.card_erase_of_mem (hrootO α hα)]
      have hpos : 1 ≤ O'.card := Finset.card_pos.mpr ⟨r, hrootO α hα⟩; omega
    let A'' : Finset (UndirTri G) := insert q₁ (insert q₂ (A'.erase α))
    have hq1_not_A : q₁ ∉ A'.erase α := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty q₁
      exact Finset.disjoint_left.mp (hQ'_H q₁ hq1) he (mem_packEdges.mpr ⟨q₁, (Finset.mem_erase.mp h).2, he⟩)
    have hq2_not_A : q₂ ∉ A'.erase α := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty q₂
      exact Finset.disjoint_left.mp (hQ'_H q₂ hq2) he (mem_packEdges.mpr ⟨q₂, (Finset.mem_erase.mp h).2, he⟩)
    have hA''_pack : IsUndirTriPacking G (allUndirTris G) A'' := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 htne => ?_⟩
      simp only [A'', Finset.mem_insert, Finset.mem_erase] at h1 h2
      rcases h1 with h1' | h1' | ⟨_, h1A⟩ <;> rcases h2 with h2' | h2' | ⟨_, h2A⟩
      all_goals try subst t₁
      all_goals try subst t₂
      all_goals
        first
        | exact (htne rfl).elim
        | exact hQ'.2 _ hq1 _ hq2 hne | exact (hQ'.2 _ hq1 _ hq2 hne).symm
        | exact (hQ'_H q₁ hq1).mono_right (fun e he => mem_packEdges.mpr ⟨_, h2A, he⟩)
        | exact ((hQ'_H q₁ hq1).mono_right (fun e he => mem_packEdges.mpr ⟨_, h1A, he⟩)).symm
        | exact (hQ'_H q₂ hq2).mono_right (fun e he => mem_packEdges.mpr ⟨_, h2A, he⟩)
        | exact ((hQ'_H q₂ hq2).mono_right (fun e he => mem_packEdges.mpr ⟨_, h1A, he⟩)).symm
        | exact hA'.2 _ h1A _ h2A htne
    have hq_ob : ∀ q ∈ Q', ¬ Disjoint (triEdges q) (triEdges r) → IsOneBlue O'' q := fun q hq hnd => by
      obtain ⟨ra, hraO, rb, hrbO, hrab, ⟨ea, hea_q, hea_r⟩, ⟨eb, heb_q, heb_r⟩, hq_only⟩ := hq_two_roots q hq
      have hdisjα : Disjoint (triEdges q) (triEdges α) :=
        (hQ'_H q hq).mono_right (fun e he => mem_packEdges.mpr ⟨α, hα, he⟩)
      have heq_inter : triEdges q ∩ packEdges O'' = (triEdges q ∩ packEdges O') \ triEdges r := by
        ext e; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_packEdges, O'', Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨heq', t, rfl | ⟨htr, htO⟩, het⟩
          · exact (Finset.disjoint_left.mp hdisjα heq' het).elim
          · refine ⟨⟨heq', t, htO, het⟩, fun her => htr (owner_unique_of_pairwiseDisjoint hO'.2 htO (hrootO α hα) het her)⟩
        · rintro ⟨⟨heq', t, htO, het⟩, hnotr⟩
          exact ⟨heq', t, Or.inr ⟨fun h => hnotr (h ▸ het), htO⟩, het⟩
      -- `triEdges q ∩ triEdges r` has card 1 (since `q ≠ r` and `¬ Disjoint q r`)!
      have hqr_ne : q ≠ r := fun h => by
        have h1 := hQ'_or q hq; dsimp only [IsOneRed] at h1
        have hsub : triEdges q ⊆ triEdges q ∩ packEdges O' := fun e he =>
          Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r, hrootO α hα, h ▸ he⟩⟩
        have := (triEdges_card q).symm.le.trans (Finset.card_le_card hsub); omega
      have hqr_c1 : (triEdges q ∩ triEdges r).card = 1 := by
        apply le_antisymm (card_inter_triEdges_le_one hqr_ne)
        obtain ⟨e, h1, h2⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
      have hsub_r : triEdges q ∩ triEdges r ⊆ triEdges q ∩ packEdges O' :=
        Finset.inter_subset_inter_left fun e he => mem_packEdges.mpr ⟨r, hrootO α hα, he⟩
      have hrew : (triEdges q ∩ packEdges O') \ triEdges r =
          (triEdges q ∩ packEdges O') \ (triEdges q ∩ triEdges r) := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      dsimp only [IsOneBlue]
      rw [heq_inter, hrew, Finset.card_sdiff_of_subset hsub_r, hqr_c1, hQ'_or q hq]
    have hA''_ob : ∀ β ∈ A'', IsOneBlue O'' β := fun β hβ => by
      simp only [A'', Finset.mem_insert, Finset.mem_erase] at hβ
      rcases hβ with hβ' | hβ' | ⟨hβα, hβA⟩
      · subst β; exact hq_ob q₁ hq1 hnd1
      · subst β; exact hq_ob q₂ hq2 hnd2
      · have hne_r : rootOf β hβA ≠ r := fun h => hβα (hroot_inj β hβA α hα h)
        have heq_inter : triEdges β ∩ packEdges O'' = triEdges β ∩ packEdges O' := by
          ext e; simp only [Finset.mem_inter, mem_packEdges, O'', Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨heβ, t, htα | ⟨_, htO⟩, het⟩
            · subst t; exact (Finset.disjoint_left.mp (hA'.2 β hβA α hα hβα) heβ het).elim
            · exact ⟨heβ, t, htO, het⟩
          · rintro ⟨heβ, t, htO, het⟩
            refine ⟨heβ, t, Or.inr ⟨?_, htO⟩, het⟩
            rintro rfl
            exact Finset.disjoint_left.mp (hα_disj_other β hβA r (hrootO α hα) hne_r.symm) heβ het
        dsimp only [IsOneBlue]; rw [heq_inter]; exact hA'_ob β hβA
    have hle := hA'_max O'' A'' ⟨hO''_pack, hA''_pack, hA''_ob, ⟨Finset.empty_subset _, by simp⟩, by simp⟩ hO''_card
    dsimp only [A''] at hle
    rw [Finset.card_insert_of_notMem (by simp [hne, hq1_not_A]), Finset.card_insert_of_notMem hq2_not_A,
      Finset.card_erase_of_mem hα] at hle
    have hpos : 1 ≤ A'.card := Finset.card_pos.mpr ⟨α, hα⟩
    omega
  -- (R4) No two paired-root-touching sources `q₁ ≠ q₂ ∈ Q'` share the same unpaired root `r'`!
  have hno_shared_unpaired : ∀ α₁ (h1 : α₁ ∈ A') α₂ (h2 : α₂ ∈ A') q₁ (hq1 : q₁ ∈ Q') q₂ (hq2 : q₂ ∈ Q'),
      q₁ ≠ q₂ →
      ¬ Disjoint (triEdges q₁) (triEdges (rootOf α₁ h1)) →
      ¬ Disjoint (triEdges q₂) (triEdges (rootOf α₂ h2)) →
      ∀ r' ∈ O', r' ≠ rootOf α₁ h1 → r' ≠ rootOf α₂ h2 →
      ¬ Disjoint (triEdges q₁) (triEdges r') →
      Disjoint (triEdges q₂) (triEdges r') := by
    intro α₁ h1 α₂ h2 q₁ hq1 q₂ hq2 hqne hnd1 hnd2 r' hr'O hr'1 hr'2 hq1r'
    by_contra hq2r'
    have hαne : α₁ ≠ α₂ := fun h => by
      subst h; exact hqne (hone_q_per_paired α₁ h1 q₁ hq1 q₂ hq2 hnd1 hnd2)
    let r₁ := rootOf α₁ h1; let r₂ := rootOf α₂ h2
    have hr12 : r₁ ≠ r₂ := fun h => hαne (hroot_inj α₁ h1 α₂ h2 h)
    have hq_only_pair : ∀ (q : UndirTri G) (hq : q ∈ Q') (ra rb : UndirTri G),
        ra ∈ O' → rb ∈ O' → ra ≠ rb →
        ¬ Disjoint (triEdges q) (triEdges ra) → ¬ Disjoint (triEdges q) (triEdges rb) →
        ∀ r ∈ O', r ≠ ra → r ≠ rb → Disjoint (triEdges q) (triEdges r) := by
      intro q hq ra rb hra hrb hrab hnda hndb r hrO h1' h2'
      obtain ⟨u, hu, v, hv, huv, _, _, honly⟩ := hq_two_roots q hq
      have hma : ra = u ∨ ra = v := by by_contra h; push Not at h; exact hnda (honly ra hra h.1 h.2)
      have hmb : rb = u ∨ rb = v := by by_contra h; push Not at h; exact hndb (honly rb hrb h.1 h.2)
      apply honly r hrO <;> rintro rfl <;> rcases hma with h | h <;> rcases hmb with h' | h' <;>
        first | exact h1' h.symm | exact h2' h'.symm | exact hrab (h.trans h'.symm)
    have hq1_rest := hq_only_pair q₁ hq1 r₁ r' (hrootO α₁ h1) hr'O hr'1.symm hnd1 hq1r'
    have hq2_rest := hq_only_pair q₂ hq2 r₂ r' (hrootO α₂ h2) hr'O hr'2.symm hnd2 hq2r'
    let Orest := ((O'.erase r₁).erase r₂).erase r'
    let Oplus : Finset (UndirTri G) := insert q₁ (insert q₂ (insert α₁ (insert α₂ Orest)))
    have hdisj_all : ∀ x ∈ ({q₁, q₂, α₁, α₂} : Finset (UndirTri G)), ∀ r ∈ Orest, Disjoint (triEdges x) (triEdges r) := by
      intro x hx r hr
      simp only [Orest, Finset.mem_erase] at hr
      obtain ⟨hrr', hrr2, hrr1, hrO⟩ := hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx' | hx' | hx' | hx'
      · subst x; exact hq1_rest r hrO hrr1 hrr'
      · subst x; exact hq2_rest r hrO hrr2 hrr'
      · subst x; exact hα_disj_other α₁ h1 r hrO hrr1
      · subst x; exact hα_disj_other α₂ h2 r hrO hrr2
    have hnotO : ∀ x ∈ ({q₁, q₂, α₁, α₂} : Finset (UndirTri G)), x ∉ Orest := fun x hx hmem => by
      obtain ⟨e, he⟩ := triEdges_nonempty x
      exact Finset.disjoint_left.mp (hdisj_all x hx x hmem) he he
    have hq_ne_α : ∀ q ∈ Q', ∀ α ∈ A', q ≠ α := fun q hq α hα h => by
      obtain ⟨e, he⟩ := triEdges_nonempty q
      exact Finset.disjoint_left.mp (hQ'_H q hq) he (mem_packEdges.mpr ⟨α, hα, h ▸ he⟩)
    have hpack : IsUndirTriPacking G (allUndirTris G) Oplus := by
      refine ⟨Finset.subset_univ _, fun t₁ ht1 t₂ ht2 htne => ?_⟩
      simp only [Oplus, Finset.mem_insert] at ht1 ht2
      rcases ht1 with h1' | h1' | h1' | h1' | h1O <;> rcases ht2 with h2' | h2' | h2' | h2' | h2O
      all_goals try subst t₁
      all_goals try subst t₂
      all_goals
        first
        | exact (htne rfl).elim
        | exact hQ'.2 _ hq1 _ hq2 hqne | exact (hQ'.2 _ hq1 _ hq2 hqne).symm
        | exact hA'.2 _ h1 _ h2 hαne | exact (hA'.2 _ h1 _ h2 hαne).symm
        | exact (hQ'_H q₁ hq1).mono_right (fun e he => mem_packEdges.mpr ⟨α₁, h1, he⟩)
        | exact ((hQ'_H q₁ hq1).mono_right (fun e he => mem_packEdges.mpr ⟨α₁, h1, he⟩)).symm
        | exact (hQ'_H q₁ hq1).mono_right (fun e he => mem_packEdges.mpr ⟨α₂, h2, he⟩)
        | exact ((hQ'_H q₁ hq1).mono_right (fun e he => mem_packEdges.mpr ⟨α₂, h2, he⟩)).symm
        | exact (hQ'_H q₂ hq2).mono_right (fun e he => mem_packEdges.mpr ⟨α₁, h1, he⟩)
        | exact ((hQ'_H q₂ hq2).mono_right (fun e he => mem_packEdges.mpr ⟨α₁, h1, he⟩)).symm
        | exact (hQ'_H q₂ hq2).mono_right (fun e he => mem_packEdges.mpr ⟨α₂, h2, he⟩)
        | exact ((hQ'_H q₂ hq2).mono_right (fun e he => mem_packEdges.mpr ⟨α₂, h2, he⟩)).symm
        | exact hO'.2 _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1O)))
            _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2O))) htne
        | exact hdisj_all _ (by simp) _ h2O | exact (hdisj_all _ (by simp) _ h1O).symm
    have hOplus_card : Oplus.card = O'.card + 1 := by
      dsimp only [Oplus]
      rw [Finset.card_insert_of_notMem (by simp [hqne, hq_ne_α q₁ hq1 α₁ h1, hq_ne_α q₁ hq1 α₂ h2, hnotO q₁ (by simp)]),
        Finset.card_insert_of_notMem (by simp [hq_ne_α q₂ hq2 α₁ h1, hq_ne_α q₂ hq2 α₂ h2, hnotO q₂ (by simp)]),
        Finset.card_insert_of_notMem (by simp [hαne, hnotO α₁ (by simp)]),
        Finset.card_insert_of_notMem (hnotO α₂ (by simp))]
      dsimp only [Orest]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr'2, Finset.mem_erase.mpr ⟨hr'1, hr'O⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, hrootO α₂ h2⟩),
        Finset.card_erase_of_mem (hrootO α₁ h1)]
      have h3O : 3 ≤ O'.card := by
        have hsub : ({r₁, r₂, r'} : Finset (UndirTri G)) ⊆ O' :=
          Finset.insert_subset (hrootO α₁ h1) (Finset.insert_subset (hrootO α₂ h2) (Finset.singleton_subset_iff.mpr hr'O))
        have hr1_ne' : r₁ ≠ r' := hr'1.symm
        have hr2_ne' : r₂ ≠ r' := hr'2.symm
        have hc3 : ({r₁, r₂, r'} : Finset (UndirTri G)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hr12, hr1_ne']), Finset.card_pair hr2_ne']
        exact hc3.symm.le.trans (Finset.card_le_card hsub)
      omega
    have hle := card_le_nuUndir hpack
    rw [hOplus_card, hO'_max] at hle; omega
  -- Step 2: Decompose `A'` into `A_touched` (4-face regions) and `A_untouched` (2-face regions)!
  let A_touched : Finset (UndirTri G) := A'.filter fun α =>
    ∃ hα : α ∈ A', ∃ q ∈ Q', ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))
  let A_untouched : Finset (UndirTri G) := A' \ A_touched
  have hAtouch_card : A_touched.card = touchedPaired.card := by
    refine Finset.card_bij
      (fun α hα => rootOf α (Finset.mem_filter.mp hα).1)
      (fun α hα => by
        obtain ⟨hαA, _, q, hq, hnd⟩ := Finset.mem_filter.mp hα
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrootO α hαA, α, hαA,
          Finset.not_disjoint_iff.mpr ⟨spineOf α hαA, hspR α hαA, hspA α hαA⟩⟩, q, hq, fun h => hnd h.symm⟩)
      (fun α₁ h1 α₂ h2 heq => hroot_inj α₁ (Finset.mem_filter.mp h1).1 α₂ (Finset.mem_filter.mp h2).1 heq)
      (fun r hr => by
        obtain ⟨hrp, q, hq, hnd⟩ := Finset.mem_filter.mp hr
        obtain ⟨hrO, α, hαA, hndα⟩ := Finset.mem_filter.mp hrp
        have hr_eq : r = rootOf α hαA := by
          by_contra hne; exact hndα (hα_disj_other α hαA r hrO hne).symm
        exact ⟨α, Finset.mem_filter.mpr ⟨hαA, hαA, q, hq, fun h => hnd (hr_eq ▸ h.symm)⟩, hr_eq.symm⟩)
  -- For each `α ∈ A_touched`, pick its unique `(q(α), r'(α), s₂(α))` forming the 4-face `(α, r(α), q(α), r'(α))`!
  have hex_4face : ∀ α (hαT : α ∈ A_touched), ∃ q ∈ Q', ∃ r' ∈ O',
      r' ∉ pairedRoots ∧
      ¬ Disjoint (triEdges q) (triEdges (rootOf α (Finset.mem_filter.mp hαT).1)) ∧
      ¬ Disjoint (triEdges q) (triEdges r') ∧
      (∀ r ∈ O', r ≠ rootOf α (Finset.mem_filter.mp hαT).1 → r ≠ r' → Disjoint (triEdges q) (triEdges r)) := by
    intro α hαT
    obtain ⟨hαA, _, q, hq, hnd⟩ := Finset.mem_filter.mp hαT
    obtain ⟨ra, hraO, rb, hrbO, hrab, ⟨ea, hea_q, hea_r⟩, ⟨eb, heb_q, heb_r⟩, honly⟩ := hq_two_roots q hq
    let r₁ := rootOf α hαA
    have hmem : r₁ = ra ∨ r₁ = rb := by
      by_contra h; push Not at h; exact hnd (honly r₁ (hrootO α hαA) h.1 h.2)
    have hpick : ∃ r' ∈ O', r' ≠ r₁ ∧ ¬ Disjoint (triEdges q) (triEdges r') ∧
        ∀ r ∈ O', r ≠ r₁ → r ≠ r' → Disjoint (triEdges q) (triEdges r) := by
      rcases hmem with rfl | rfl
      · exact ⟨rb, hrbO, hrab.symm, Finset.not_disjoint_iff.mpr ⟨eb, heb_q, heb_r⟩, honly⟩
      · exact ⟨ra, hraO, hrab, Finset.not_disjoint_iff.mpr ⟨ea, hea_q, hea_r⟩, fun r hr h1 h2 => honly r hr h2 h1⟩
    obtain ⟨r', hr'O, hr'ne, hqr', hq_only'⟩ := hpick
    have hr'_unp : r' ∉ pairedRoots := fun hr'p => by
      obtain ⟨_, β, hβA, hndβ⟩ := Finset.mem_filter.mp hr'p
      have hr'_eq : r' = rootOf β hβA := by
        by_contra hne; exact hndβ (hα_disj_other β hβA r' hr'O hne).symm
      have hαβ : α ≠ β := fun h => hr'ne (hr'_eq.trans (by subst h; rfl))
      exact hqr' (hr'_eq ▸ hno_two_paired q hq α hαA β hβA hαβ hnd)
    exact ⟨q, hq, r', hr'O, hr'_unp, hnd, hqr', hq_only'⟩
  choose qOf hqOf_Q r2Of hr2Of_O hr2Of_unp hqOf_r1 hqOf_r2 hqOf_only using hex_4face
  -- Define the 4-face local cover `C_4(α)` of size `≤ 3` (and `≤ 2` if `W5Free`)!
  have hex_4cov : ∀ α (hαT : α ∈ A_touched), ∃ C4 : Finset (Sym2 V),
      C4 ⊆ G.edgeFinset ∧ C4.card ≤ 3 ∧ (W5Free G (allUndirTris G) → C4.card ≤ 2) ∧
      ∀ J : UndirTri G,
        (¬ Disjoint (triEdges J) (triEdges α) ∨ ¬ Disjoint (triEdges J) (triEdges (qOf α hαT))) →
        (¬ Disjoint (triEdges J) (triEdges α) ∨ ¬ Disjoint (triEdges J) (triEdges (r2Of α hαT))) →
        (¬ Disjoint (triEdges J) (triEdges (rootOf α (Finset.mem_filter.mp hαT).1)) ∨
          ¬ Disjoint (triEdges J) (triEdges (r2Of α hαT))) →
        ∃ e ∈ C4, e ∈ triEdges J := by
    intro α hαT
    have hαA : α ∈ A' := (Finset.mem_filter.mp hαT).1
    let T1 := α
    let T2 := rootOf α hαA
    let T3 := qOf α hαT
    let T4 := r2Of α hαT
    have hT2O : T2 ∈ O' := hrootO α hαA
    have hT3Q : T3 ∈ Q' := hqOf_Q α hαT
    have hT4O : T4 ∈ O' := hr2Of_O α hαT
    have hT24_ne : T2 ≠ T4 := fun h => by
      have h' : rootOf α hαA = r2Of α hαT := h
      exact hr2Of_unp α hαT (h' ▸ Finset.mem_filter.mpr ⟨hT2O, α, hαA,
        Finset.not_disjoint_iff.mpr ⟨spineOf α hαA, hspR α hαA, hspA α hαA⟩⟩)
    have hT12_ne : T1 ≠ T2 := hα_ne_root α hαA
    have hT23_ne : T2 ≠ T3 := fun h => by
      have h1 := hQ'_or T3 hT3Q; dsimp only [IsOneRed] at h1
      have hsub : triEdges T3 ⊆ triEdges T3 ∩ packEdges O' := fun e he =>
        Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨T2, hT2O, h ▸ he⟩⟩
      have := (triEdges_card T3).symm.le.trans (Finset.card_le_card hsub); omega
    have hT34_ne : T3 ≠ T4 := fun h => by
      have h1 := hQ'_or T3 hT3Q; dsimp only [IsOneRed] at h1
      have hsub : triEdges T3 ⊆ triEdges T3 ∩ packEdges O' := fun e he =>
        Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨T4, hT4O, h ▸ he⟩⟩
      have := (triEdges_card T3).symm.le.trans (Finset.card_le_card hsub); omega
    have hT13_disj : Disjoint (triEdges T1) (triEdges T3) :=
      ((hQ'_H T3 hT3Q).mono_right (fun e he => mem_packEdges.mpr ⟨α, hαA, he⟩)).symm
    have hT14_disj : Disjoint (triEdges T1) (triEdges T4) := hα_disj_other α hαA T4 hT4O hT24_ne.symm
    have hT24_disj : Disjoint (triEdges T2) (triEdges T4) := hO'.2 T2 hT2O T4 hT4O hT24_ne
    exact k4Free_fourFace_local_cover hk4 hT12_ne hT23_ne hT34_ne hT13_disj hT14_disj hT24_disj
      (hspA α hαA) (hspR α hαA) (hqOf_r1 α hαT) (hqOf_r2 α hαT)
  choose cov4 hcov4_sub hcov4_c3 hcov4_w5 hcov4_hit using hex_4cov
  -- Step 3: Assemble the global regional cover `C_reg` across standalone roots, 2-faces, and 4-faces!
  let R4_used : Finset (UndirTri G) :=
    (A_touched.attach.image fun α => rootOf α.1 (Finset.mem_filter.mp α.2).1) ∪
    (A_touched.attach.image fun α => r2Of α.1 α.2)
  let R2_used : Finset (UndirTri G) :=
    A_untouched.attach.image fun α => rootOf α.1 (Finset.mem_sdiff.mp α.2).1
  let R_stand : Finset (UndirTri G) := O' \ (R4_used ∪ R2_used)
  let C_reg : Finset (Sym2 V) :=
    packEdges R_stand ∪
    (A_untouched.attach.image fun α => spineOf α.1 (Finset.mem_sdiff.mp α.2).1) ∪
    (A_touched.attach.biUnion fun α => cov4 α.1 α.2)
  -- Check exact count of `R_stand`: `|R_stand| = |O'| - |A'| - |A_touched|`!
  have hR4_card : R4_used.card = 2 * A_touched.card := by
    have hdisj : Disjoint (A_touched.attach.image fun α => rootOf α.1 (Finset.mem_filter.mp α.2).1)
        (A_touched.attach.image fun α => r2Of α.1 α.2) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      obtain ⟨α₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨α₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hr2Of_unp α₂.1 α₂.2 (heq ▸ Finset.mem_filter.mpr ⟨hrootO α₁.1 (Finset.mem_filter.mp α₁.2).1,
        α₁.1, (Finset.mem_filter.mp α₁.2).1,
        Finset.not_disjoint_iff.mpr ⟨spineOf α₁.1 _, hspR α₁.1 _, hspA α₁.1 _⟩⟩)
    have hc1 : (A_touched.attach.image fun α => rootOf α.1 (Finset.mem_filter.mp α.2).1).card = A_touched.card := by
      rw [Finset.card_image_of_injOn (fun a _ b _ h => Subtype.ext (hroot_inj a.1 _ b.1 _ h)), Finset.card_attach]
    have hc2 : (A_touched.attach.image fun α => r2Of α.1 α.2).card = A_touched.card := by
      rw [Finset.card_image_of_injOn, Finset.card_attach]
      intro a _ b _ heq
      by_contra hne
      have hab : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      have haA : a.1 ∈ A' := (Finset.mem_filter.mp a.2).1
      have hbA : b.1 ∈ A' := (Finset.mem_filter.mp b.2).1
      have hqne : qOf a.1 a.2 ≠ qOf b.1 b.2 := fun h =>
        (hqOf_r1 b.1 b.2) (h ▸ hno_two_paired (qOf a.1 a.2) (hqOf_Q a.1 a.2) a.1 haA b.1 hbA hab (hqOf_r1 a.1 a.2))
      have hr2_ne1 : r2Of a.1 a.2 ≠ rootOf a.1 haA := fun h => hr2Of_unp a.1 a.2
        (h ▸ Finset.mem_filter.mpr ⟨hrootO a.1 haA, a.1, haA,
          Finset.not_disjoint_iff.mpr ⟨spineOf a.1 haA, hspR a.1 haA, hspA a.1 haA⟩⟩)
      have hr2_ne2 : r2Of a.1 a.2 ≠ rootOf b.1 hbA := fun h => hr2Of_unp a.1 a.2
        (h ▸ Finset.mem_filter.mpr ⟨hrootO b.1 hbA, b.1, hbA,
          Finset.not_disjoint_iff.mpr ⟨spineOf b.1 hbA, hspR b.1 hbA, hspA b.1 hbA⟩⟩)
      have heq' : r2Of a.1 a.2 = r2Of b.1 b.2 := heq
      exact (hqOf_r2 b.1 b.2) (heq' ▸ hno_shared_unpaired a.1 haA b.1 hbA (qOf a.1 a.2) (hqOf_Q a.1 a.2)
        (qOf b.1 b.2) (hqOf_Q b.1 b.2) hqne (hqOf_r1 a.1 a.2) (hqOf_r1 b.1 b.2)
        (r2Of a.1 a.2) (hr2Of_O a.1 a.2) hr2_ne1 hr2_ne2 (hqOf_r2 a.1 a.2))
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
  have hR2_card : R2_used.card = A_untouched.card := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => Subtype.ext (hroot_inj a.1 _ b.1 _ h)), Finset.card_attach]
  have hR4_disj_R2 : Disjoint R4_used R2_used := by
    rw [Finset.disjoint_left]; intro r h1 h2
    obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · obtain ⟨α, _, heq⟩ := Finset.mem_image.mp h1a
      have hαβ : α.1 = β.1 := hroot_inj α.1 _ β.1 _ heq
      exact (Finset.mem_sdiff.mp β.2).2 (hαβ ▸ α.2)
    · obtain ⟨α, _, heq⟩ := Finset.mem_image.mp h1b
      exact hr2Of_unp α.1 α.2 (heq ▸ Finset.mem_filter.mpr ⟨hrootO β.1 _, β.1, (Finset.mem_sdiff.mp β.2).1,
        Finset.not_disjoint_iff.mpr ⟨spineOf β.1 _, hspR β.1 _, hspA β.1 _⟩⟩)
  have hRused_sub : R4_used ∪ R2_used ⊆ O' := Finset.union_subset
    (Finset.union_subset
      (Finset.image_subset_iff.mpr fun α _ => hrootO α.1 _)
      (Finset.image_subset_iff.mpr fun α _ => hr2Of_O α.1 α.2))
    (Finset.image_subset_iff.mpr fun α _ => hrootO α.1 _)
  have hA_split : A_untouched.card + A_touched.card = A'.card := by
    have hsub : A_touched ⊆ A' := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub; omega
  have hRstand_card : R_stand.card + A'.card + A_touched.card = O'.card := by
    have h1 := Finset.card_sdiff_of_subset hRused_sub
    have h2 := Finset.card_le_card hRused_sub
    rw [Finset.card_union_of_disjoint hR4_disj_R2, hR4_card, hR2_card] at h1 h2
    dsimp only [R_stand]; omega
  -- Step 4: Prove `C_reg` covers ALL of `allUndirTris G`!
  have hC_cov : IsUndirTriCover G (allUndirTris G) C_reg := by
    refine ⟨Finset.union_subset (Finset.union_subset (packEdges_subset_edgeFinset _)
      (Finset.image_subset_iff.mpr fun α _ => triEdges_subset_edgeFinset α.1 (hspA α.1 _)))
      (Finset.biUnion_subset.mpr fun α _ => hcov4_sub α.1 α.2), fun J _ => ?_⟩
    by_contra huncov; push Not at huncov
    -- `J` avoids all `R_stand`, avoids one of `{α, r(α)}` in every 2-face, and avoids one of the
    -- 3 two-triangle options in every 4-face -> assemble a packing of size `|O'| + 1`!
    have hJ_stand : ∀ r ∈ R_stand, Disjoint (triEdges J) (triEdges r) := fun r hr =>
      Finset.disjoint_left.mpr fun e heJ her =>
        huncov e (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_packEdges.mpr ⟨r, hr, her⟩))) heJ
    have hJ_2face : ∀ α (hαU : α ∈ A_untouched),
        ∃ t : UndirTri G, (t = α ∨ t = rootOf α (Finset.mem_sdiff.mp hαU).1) ∧ Disjoint (triEdges J) (triEdges t) := by
      intro α hαU
      have hαA : α ∈ A' := (Finset.mem_sdiff.mp hαU).1
      have hsp_not : spineOf α hαA ∉ triEdges J := fun h =>
        huncov _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨α, hαU⟩, Finset.mem_attach _ _, rfl⟩))) h
      by_cases h1 : Disjoint (triEdges J) (triEdges α)
      · exact ⟨α, Or.inl rfl, h1⟩
      · refine ⟨rootOf α hαA, Or.inr rfl, ?_⟩
        by_contra h2
        exact k4Free_no_tri_avoiding_spine hk4 (hα_ne_root α hαA) (hspA α hαA) (hspR α hαA) hsp_not h1 h2
    have hJ_4face : ∀ α (hαT : α ∈ A_touched),
        ∃ t₁ t₂ : UndirTri G, t₁ ≠ t₂ ∧
          ((t₁ = α ∧ t₂ = qOf α hαT) ∨ (t₁ = α ∧ t₂ = r2Of α hαT) ∨
            (t₁ = rootOf α (Finset.mem_filter.mp hαT).1 ∧ t₂ = r2Of α hαT)) ∧
          Disjoint (triEdges J) (triEdges t₁) ∧ Disjoint (triEdges J) (triEdges t₂) := by
      intro α hαT
      have hαA : α ∈ A' := (Finset.mem_filter.mp hαT).1
      have hnot4 : ¬ ((¬ Disjoint (triEdges J) (triEdges α) ∨ ¬ Disjoint (triEdges J) (triEdges (qOf α hαT))) ∧
          (¬ Disjoint (triEdges J) (triEdges α) ∨ ¬ Disjoint (triEdges J) (triEdges (r2Of α hαT))) ∧
          (¬ Disjoint (triEdges J) (triEdges (rootOf α hαA)) ∨ ¬ Disjoint (triEdges J) (triEdges (r2Of α hαT)))) := by
        rintro ⟨h1, h2, h3⟩
        obtain ⟨e, heC, heJ⟩ := hcov4_hit α hαT J h1 h2 h3
        exact huncov e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨α, hαT⟩, Finset.mem_attach _ _, heC⟩)) heJ
      have hne_aq : α ≠ qOf α hαT := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty α
        exact Finset.disjoint_left.mp (hQ'_H (qOf α hαT) (hqOf_Q α hαT)) (h ▸ he) (mem_packEdges.mpr ⟨α, hαA, he⟩)
      have hne_ar2 : α ≠ r2Of α hαT := fun h => by
        have hr2_ne : r2Of α hαT ≠ rootOf α hαA := fun h' => hr2Of_unp α hαT
          (h' ▸ Finset.mem_filter.mpr ⟨hrootO α hαA, α, hαA,
            Finset.not_disjoint_iff.mpr ⟨spineOf α hαA, hspR α hαA, hspA α hαA⟩⟩)
        obtain ⟨e, he⟩ := triEdges_nonempty α
        exact Finset.disjoint_left.mp (hα_disj_other α hαA (r2Of α hαT) (hr2Of_O α hαT) hr2_ne) he (h ▸ he)
      have hne_r1r2 : rootOf α hαA ≠ r2Of α hαT := fun h => hr2Of_unp α hαT
        (h ▸ Finset.mem_filter.mpr ⟨hrootO α hαA, α, hαA,
          Finset.not_disjoint_iff.mpr ⟨spineOf α hαA, hspR α hαA, hspA α hαA⟩⟩)
      by_cases d1 : Disjoint (triEdges J) (triEdges α)
      · by_cases d3 : Disjoint (triEdges J) (triEdges (qOf α hαT))
        · exact ⟨α, qOf α hαT, hne_aq, Or.inl ⟨rfl, rfl⟩, d1, d3⟩
        · by_cases d4 : Disjoint (triEdges J) (triEdges (r2Of α hαT))
          · exact ⟨α, r2Of α hαT, hne_ar2, Or.inr (Or.inl ⟨rfl, rfl⟩), d1, d4⟩
          · by_cases d2 : Disjoint (triEdges J) (triEdges (rootOf α hαA))
            · exact (hnot4 ⟨Or.inr d3, Or.inr d4, Or.inr d4⟩).elim
            · exact (hnot4 ⟨Or.inr d3, Or.inr d4, Or.inl d2⟩).elim
      · by_cases d2 : Disjoint (triEdges J) (triEdges (rootOf α hαA))
        · by_cases d4 : Disjoint (triEdges J) (triEdges (r2Of α hαT))
          · exact ⟨rootOf α hαA, r2Of α hαT, hne_r1r2, Or.inr (Or.inr ⟨rfl, rfl⟩), d2, d4⟩
          · exact (hnot4 ⟨Or.inl d1, Or.inl d1, Or.inr d4⟩).elim
        · exact (hnot4 ⟨Or.inl d1, Or.inl d1, Or.inl d2⟩).elim
    choose pick2 hpick2_opt hpick2_J using hJ_2face
    choose pick4a pick4b hpick4_ne hpick4_opt hpick4a_J hpick4b_J using hJ_4face
    -- Define the region sets: `R_stand`, `{pick2 α}` (`α ∈ A_untouched`), `{pick4a α, pick4b α}` (`α ∈ A_touched`), and `{J}`!
    let P2 : Finset (UndirTri G) := A_untouched.attach.image fun α => pick2 α.1 α.2
    let P4 : Finset (UndirTri G) := A_touched.attach.biUnion fun α => {pick4a α.1 α.2, pick4b α.1 α.2}
    -- Every chosen triangle in any region is pairwise edge-disjoint from every chosen triangle in any OTHER region!
    have hopt_disj : ∀ (t₁ t₂ : UndirTri G),
        (t₁ ∈ R_stand ∨ (∃ α : {x // x ∈ A_untouched}, t₁ = pick2 α.1 α.2) ∨
          (∃ α : {x // x ∈ A_touched}, t₁ = pick4a α.1 α.2 ∨ t₁ = pick4b α.1 α.2)) →
        (t₂ ∈ R_stand ∨ (∃ α : {x // x ∈ A_untouched}, t₂ = pick2 α.1 α.2) ∨
          (∃ α : {x // x ∈ A_touched}, t₂ = pick4a α.1 α.2 ∨ t₂ = pick4b α.1 α.2)) →
        t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂) := by
      -- Every chosen triangle lies in `O' ∪ A' ∪ Q'`, and any pair of distinct chosen triangles across
      -- (or within!) regions is disjoint because each region owns disjoint roots in `O'` and `A'` and `Q'`!
      have hregion_disj : ∀ (t₁ t₂ : UndirTri G),
          (t₁ ∈ O' → t₂ ∈ O' → t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂)) →
          True := fun _ _ _ => trivial
      -- Classify each chosen triangle by its region tag `Sum Unit (Sum A_untouched A_touched)`!
      -- Even simpler: check pairwise disjointness directly on the 3 × 3 membership types!
      have hmem_case : ∀ t : UndirTri G,
          (t ∈ R_stand ∨ (∃ α : {x // x ∈ A_untouched}, t = pick2 α.1 α.2) ∨
            (∃ α : {x // x ∈ A_touched}, t = pick4a α.1 α.2 ∨ t = pick4b α.1 α.2)) →
          (t ∈ O' ∧ (t ∈ R_stand ∨ (∃ α : {x // x ∈ A_untouched}, t = rootOf α.1 (Finset.mem_sdiff.mp α.2).1) ∨
              (∃ α : {x // x ∈ A_touched}, t = rootOf α.1 (Finset.mem_filter.mp α.2).1 ∨ t = r2Of α.1 α.2))) ∨
          (∃ α ∈ A', t = α) ∨
          (∃ α : {x // x ∈ A_touched}, t = qOf α.1 α.2) := by
        intro t ht
        rcases ht with hS | ⟨α, rfl⟩ | ⟨α, rfl | rfl⟩
        · exact Or.inl ⟨(Finset.mem_sdiff.mp hS).1, Or.inl hS⟩
        · rcases hpick2_opt α.1 α.2 with h | h
          · exact Or.inr (Or.inl ⟨α.1, (Finset.mem_sdiff.mp α.2).1, h⟩)
          · exact Or.inl ⟨h ▸ hrootO α.1 _, Or.inr (Or.inl ⟨α, h⟩)⟩
        · rcases hpick4_opt α.1 α.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr (Or.inl ⟨α.1, (Finset.mem_filter.mp α.2).1, h⟩)
          · exact Or.inr (Or.inl ⟨α.1, (Finset.mem_filter.mp α.2).1, h⟩)
          · exact Or.inl ⟨h ▸ hrootO α.1 _, Or.inr (Or.inr ⟨α, Or.inl h⟩)⟩
        · rcases hpick4_opt α.1 α.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inr (Or.inr ⟨α, h⟩)
          · exact Or.inl ⟨h ▸ hr2Of_O α.1 α.2, Or.inr (Or.inr ⟨α, Or.inr h⟩)⟩
          · exact Or.inl ⟨h ▸ hr2Of_O α.1 α.2, Or.inr (Or.inr ⟨α, Or.inr h⟩)⟩
      -- Note: the ONLY non-disjoint pairs in `O' ∪ A' ∪ Q'` are `(α, rootOf α)` and `(qOf α, rootOf α)` and `(qOf α, r2Of α)`.
      -- And in every 2-face we pick AT MOST ONE of `{α, rootOf α}`; in every 4-face we pick a disjoint pair from
      -- `{(α, qOf α), (α, r2Of α), (rootOf α, r2Of α)}`!
      have hroot_never_co : ∀ α (hαA : α ∈ A'),
          (α ∈ R_stand ∨ (∃ β : {x // x ∈ A_untouched}, α = pick2 β.1 β.2) ∨
            (∃ β : {x // x ∈ A_touched}, α = pick4a β.1 β.2 ∨ α = pick4b β.1 β.2)) →
          (rootOf α hαA ∈ R_stand ∨ (∃ β : {x // x ∈ A_untouched}, rootOf α hαA = pick2 β.1 β.2) ∨
            (∃ β : {x // x ∈ A_touched}, rootOf α hαA = pick4a β.1 β.2 ∨ rootOf α hαA = pick4b β.1 β.2)) → False := by
        intro α hαA hα_ch hr_ch
        -- Where can `rootOf α hαA` come from? Since `rootOf α hαA ∈ pairedRoots ⊆ R4_used ∪ R2_used`, it is NOT in `R_stand`,
        -- NOT in `A'` (as `A' ∩ O' = ∅`), and NOT in `Q'` (as `Q' ∩ O' = ∅`)!
        have hr_not_A : ∀ β ∈ A', rootOf α hαA ≠ β := fun β hβ hEq => by
          have h1 := hA'_ob β hβ; dsimp only [IsOneBlue] at h1
          have hsub : triEdges β ⊆ triEdges β ∩ packEdges O' := fun e he =>
            Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨rootOf α hαA, hrootO α hαA, hEq ▸ he⟩⟩
          have := (triEdges_card β).symm.le.trans (Finset.card_le_card hsub); omega
        have hr_not_Q : ∀ q ∈ Q', rootOf α hαA ≠ q := fun q hq hEq => by
          have h1 := hQ'_or q hq; dsimp only [IsOneRed] at h1
          have hsub : triEdges q ⊆ triEdges q ∩ packEdges O' := fun e he =>
            Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨rootOf α hαA, hrootO α hαA, hEq ▸ he⟩⟩
          have := (triEdges_card q).symm.le.trans (Finset.card_le_card hsub); omega
        have hr_not_r2 : ∀ β : {x // x ∈ A_touched}, rootOf α hαA ≠ r2Of β.1 β.2 := fun β hEq =>
          hr2Of_unp β.1 β.2 (hEq ▸ Finset.mem_filter.mpr ⟨hrootO α hαA, α, hαA,
            Finset.not_disjoint_iff.mpr ⟨spineOf α hαA, hspR α hαA, hspA α hαA⟩⟩)
        have hα_not_O : ∀ r ∈ O', α ≠ r := fun r hr hEq => by
          have h1 := hA'_ob α hαA; dsimp only [IsOneBlue] at h1
          have hsub : triEdges α ⊆ triEdges α ∩ packEdges O' := fun e he =>
            Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r, hr, hEq ▸ he⟩⟩
          have := (triEdges_card α).symm.le.trans (Finset.card_le_card hsub); omega
        have hα_not_Q : ∀ q ∈ Q', α ≠ q := fun q hq hEq => by
          obtain ⟨e, he⟩ := triEdges_nonempty α
          exact Finset.disjoint_left.mp (hQ'_H q hq) (hEq ▸ he) (mem_packEdges.mpr ⟨α, hαA, he⟩)
        -- Identify which region picked `α` AND which region picked `rootOf α hαA`!
        rcases hα_ch with hS | ⟨β₁, hβ1⟩ | ⟨β₁, hβ1 | hβ1⟩
        · exact hα_not_O _ (Finset.mem_sdiff.mp hS).1 rfl
        · have hα_eq : α = β₁.1 := by
            rcases hpick2_opt β₁.1 β₁.2 with h | h
            · exact hβ1.trans h
            · exact (hα_not_O _ (hrootO β₁.1 _) (hβ1.trans h)).elim
          -- So `α ∈ A_untouched` and `pick2 β₁ = β₁.1`! Now check `hr_ch`:
          rcases hr_ch with hS' | ⟨β₂, hβ2⟩ | ⟨β₂, hβ2 | hβ2⟩
          · exact (Finset.mem_sdiff.mp hS').2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨β₁, Finset.mem_attach _ _, by subst hα_eq; rfl⟩))
          · rcases hpick2_opt β₂.1 β₂.2 with h | h
            · exact hr_not_A β₂.1 (Finset.mem_sdiff.mp β₂.2).1 (hβ2.trans h)
            · have hβ12 : α = β₂.1 := hroot_inj α hαA β₂.1 _ (hβ2.trans h)
              have hsub_eq : β₁ = β₂ := Subtype.ext (hα_eq.symm.trans hβ12)
              subst hsub_eq
              exact hα_ne_root α hαA (hβ1.trans hβ2.symm)
          · rcases hpick4_opt β₂.1 β₂.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact hr_not_A β₂.1 (Finset.mem_filter.mp β₂.2).1 (hβ2.trans h)
            · exact hr_not_A β₂.1 (Finset.mem_filter.mp β₂.2).1 (hβ2.trans h)
            · have hβ12 : α = β₂.1 := hroot_inj α hαA β₂.1 _ (hβ2.trans h)
              exact (Finset.mem_sdiff.mp β₁.2).2 (hα_eq ▸ hβ12 ▸ β₂.2)
          · rcases hpick4_opt β₂.1 β₂.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · exact hr_not_Q _ (hqOf_Q β₂.1 β₂.2) (hβ2.trans h)
            · exact hr_not_r2 β₂ (hβ2.trans h)
            · exact hr_not_r2 β₂ (hβ2.trans h)
        · have hα_eq : α = β₁.1 := by
            rcases hpick4_opt β₁.1 β₁.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact hβ1.trans h
            · exact hβ1.trans h
            · exact (hα_not_O _ (hrootO β₁.1 _) (hβ1.trans h)).elim
          rcases hr_ch with hS' | ⟨β₂, hβ2⟩ | ⟨β₂, hβ2 | hβ2⟩
          · exact (Finset.mem_sdiff.mp hS').2 (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨β₁, Finset.mem_attach _ _, by subst hα_eq; rfl⟩)))
          · rcases hpick2_opt β₂.1 β₂.2 with h | h
            · exact hr_not_A β₂.1 (Finset.mem_sdiff.mp β₂.2).1 (hβ2.trans h)
            · have hβ12 : α = β₂.1 := hroot_inj α hαA β₂.1 _ (hβ2.trans h)
              exact (Finset.mem_sdiff.mp β₂.2).2 (hβ12 ▸ hα_eq ▸ β₁.2)
          · rcases hpick4_opt β₂.1 β₂.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact hr_not_A β₂.1 (Finset.mem_filter.mp β₂.2).1 (hβ2.trans h)
            · exact hr_not_A β₂.1 (Finset.mem_filter.mp β₂.2).1 (hβ2.trans h)
            · have hβ12 : α = β₂.1 := hroot_inj α hαA β₂.1 _ (hβ2.trans h)
              have hsub_eq : β₁ = β₂ := Subtype.ext (hα_eq.symm.trans hβ12)
              subst hsub_eq
              exact hα_ne_root α hαA (hβ1.trans hβ2.symm)
          · rcases hpick4_opt β₂.1 β₂.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · exact hr_not_Q _ (hqOf_Q β₂.1 β₂.2) (hβ2.trans h)
            · exact hr_not_r2 β₂ (hβ2.trans h)
            · exact hr_not_r2 β₂ (hβ2.trans h)
        · rcases hpick4_opt β₁.1 β₁.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact hα_not_Q _ (hqOf_Q β₁.1 β₁.2) (hβ1.trans h)
          · exact hα_not_O _ (hr2Of_O β₁.1 β₁.2) (hβ1.trans h)
          · exact hα_not_O _ (hr2Of_O β₁.1 β₁.2) (hβ1.trans h)
      have hq_never_co : ∀ (α : {x // x ∈ A_touched}) (r : UndirTri G),
          (r = rootOf α.1 (Finset.mem_filter.mp α.2).1 ∨ r = r2Of α.1 α.2) →
          (qOf α.1 α.2 ∈ R_stand ∨ (∃ β : {x // x ∈ A_untouched}, qOf α.1 α.2 = pick2 β.1 β.2) ∨
            (∃ β : {x // x ∈ A_touched}, qOf α.1 α.2 = pick4a β.1 β.2 ∨ qOf α.1 α.2 = pick4b β.1 β.2)) →
          (r ∈ R_stand ∨ (∃ β : {x // x ∈ A_untouched}, r = pick2 β.1 β.2) ∨
            (∃ β : {x // x ∈ A_touched}, r = pick4a β.1 β.2 ∨ r = pick4b β.1 β.2)) → False := by
        intro α r hr_eq hq_ch hr_ch
        have hq_not_O : ∀ r' ∈ O', qOf α.1 α.2 ≠ r' := fun r' hr' h => by
          have h1 := hQ'_or _ (hqOf_Q α.1 α.2); dsimp only [IsOneRed] at h1
          have hsub : triEdges (qOf α.1 α.2) ⊆ triEdges (qOf α.1 α.2) ∩ packEdges O' := fun e he =>
            Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r', hr', h ▸ he⟩⟩
          have := (triEdges_card _).symm.le.trans (Finset.card_le_card hsub); omega
        have hq_not_A : ∀ β ∈ A', qOf α.1 α.2 ≠ β := fun β hβ h => by
          obtain ⟨e, he⟩ := triEdges_nonempty (qOf α.1 α.2)
          exact Finset.disjoint_left.mp (hQ'_H _ (hqOf_Q α.1 α.2)) he (mem_packEdges.mpr ⟨β, hβ, h ▸ he⟩)
        have hq_inj : ∀ β : {x // x ∈ A_touched}, qOf α.1 α.2 = qOf β.1 β.2 → α = β := fun β h => by
          by_contra hne
          exact (hqOf_r1 β.1 β.2) (h ▸ hno_two_paired (qOf α.1 α.2) (hqOf_Q α.1 α.2) α.1 (Finset.mem_filter.mp α.2).1
            β.1 (Finset.mem_filter.mp β.2).1 (fun h' => hne (Subtype.ext h')) (hqOf_r1 α.1 α.2))
        -- `qOf α` can ONLY appear as `pick4b α` in option 1 `(α, qOf α)`!
        have hopt1 : pick4a α.1 α.2 = α.1 ∧ pick4b α.1 α.2 = qOf α.1 α.2 := by
          rcases hq_ch with hS | ⟨β, hβ⟩ | ⟨β, hβ | hβ⟩
          · exact (hq_not_O _ (Finset.mem_sdiff.mp hS).1 rfl).elim
          · rcases hpick2_opt β.1 β.2 with h | h
            · exact (hq_not_A β.1 (Finset.mem_sdiff.mp β.2).1 (hβ.trans h)).elim
            · exact (hq_not_O _ (hrootO β.1 _) (hβ.trans h)).elim
          · rcases hpick4_opt β.1 β.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact (hq_not_A β.1 (Finset.mem_filter.mp β.2).1 (hβ.trans h)).elim
            · exact (hq_not_A β.1 (Finset.mem_filter.mp β.2).1 (hβ.trans h)).elim
            · exact (hq_not_O _ (hrootO β.1 _) (hβ.trans h)).elim
          · rcases hpick4_opt β.1 β.2 with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · have hαβ : α = β := hq_inj β (hβ.trans h2); subst hαβ; exact ⟨h1, h2⟩
            · exact (hq_not_O _ (hr2Of_O β.1 β.2) (hβ.trans h2)).elim
            · exact (hq_not_O _ (hr2Of_O β.1 β.2) (hβ.trans h2)).elim
        -- Now check `hr_ch`: since `r ∈ R4_used`, `r ∉ R_stand`, `r ∉ A'`, `r ∉ Q'`, and `r` can ONLY be picked by region `α`!
        have hrO : r ∈ O' := by rcases hr_eq with rfl | rfl; exact hrootO α.1 _; exact hr2Of_O α.1 α.2
        have hr_in_R4 : r ∈ R4_used := by
          rcases hr_eq with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩)
        have hr_not_A : ∀ β ∈ A', r ≠ β := fun β hβ h => by
          have h1 := hA'_ob β hβ; dsimp only [IsOneBlue] at h1
          have hsub : triEdges β ⊆ triEdges β ∩ packEdges O' := fun e he =>
            Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r, hrO, h ▸ he⟩⟩
          have := (triEdges_card β).symm.le.trans (Finset.card_le_card hsub); omega
        have hr_not_Q : ∀ q ∈ Q', r ≠ q := fun q hq h => by
          have h1 := hQ'_or q hq; dsimp only [IsOneRed] at h1
          have hsub : triEdges q ⊆ triEdges q ∩ packEdges O' := fun e he =>
            Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r, hrO, h ▸ he⟩⟩
          have := (triEdges_card q).symm.le.trans (Finset.card_le_card hsub); omega
        rcases hr_ch with hS | ⟨β, hβ⟩ | ⟨β, hβ | hβ⟩
        · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_left _ hr_in_R4)
        · rcases hpick2_opt β.1 β.2 with h | h
          · exact hr_not_A β.1 (Finset.mem_sdiff.mp β.2).1 (hβ.trans h)
          · exact Finset.disjoint_left.mp hR4_disj_R2 hr_in_R4
              (Finset.mem_image.mpr ⟨β, Finset.mem_attach _ _, (hβ.trans h).symm⟩)
        · rcases hpick4_opt β.1 β.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hr_not_A β.1 (Finset.mem_filter.mp β.2).1 (hβ.trans h)
          · exact hr_not_A β.1 (Finset.mem_filter.mp β.2).1 (hβ.trans h)
          · rcases hr_eq with rfl | rfl
            · have hαβ : α = β := Subtype.ext (hroot_inj α.1 _ β.1 _ (hβ.trans h))
              subst hαβ; exact hr_not_A α.1 (Finset.mem_filter.mp α.2).1 (hβ.trans hopt1.1)
            · exact hr2Of_unp α.1 α.2 ((hβ.trans h) ▸ Finset.mem_filter.mpr ⟨hrootO β.1 _, β.1,
                (Finset.mem_filter.mp β.2).1,
                Finset.not_disjoint_iff.mpr ⟨spineOf β.1 _, hspR β.1 _, hspA β.1 _⟩⟩)
        · rcases hpick4_opt β.1 β.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact hr_not_Q _ (hqOf_Q β.1 β.2) (hβ.trans h)
          · rcases hr_eq with rfl | rfl
            · exact hr2Of_unp β.1 β.2 ((hβ.trans h).symm ▸ Finset.mem_filter.mpr ⟨hrootO α.1 _, α.1,
                (Finset.mem_filter.mp α.2).1,
                Finset.not_disjoint_iff.mpr ⟨spineOf α.1 _, hspR α.1 _, hspA α.1 _⟩⟩)
            · by_cases hαβ : α = β
              · subst hαβ; exact hr_not_Q _ (hqOf_Q α.1 α.2) (hβ.trans hopt1.2)
              · have hqne : qOf α.1 α.2 ≠ qOf β.1 β.2 := fun h' => hαβ (hq_inj β h')
                have hr2_ne1 : r2Of α.1 α.2 ≠ rootOf α.1 (Finset.mem_filter.mp α.2).1 := fun h' =>
                  hr2Of_unp α.1 α.2 (h' ▸ Finset.mem_filter.mpr ⟨hrootO α.1 _, α.1, (Finset.mem_filter.mp α.2).1,
                    Finset.not_disjoint_iff.mpr ⟨spineOf α.1 _, hspR α.1 _, hspA α.1 _⟩⟩)
                have hr2_ne2 : r2Of α.1 α.2 ≠ rootOf β.1 (Finset.mem_filter.mp β.2).1 := fun h' =>
                  hr2Of_unp α.1 α.2 (h' ▸ Finset.mem_filter.mpr ⟨hrootO β.1 _, β.1, (Finset.mem_filter.mp β.2).1,
                    Finset.not_disjoint_iff.mpr ⟨spineOf β.1 _, hspR β.1 _, hspA β.1 _⟩⟩)
                exact (hqOf_r2 β.1 β.2) ((hβ.trans h) ▸ hno_shared_unpaired α.1 _ β.1 _ _ (hqOf_Q α.1 α.2)
                  _ (hqOf_Q β.1 β.2) hqne (hqOf_r1 α.1 α.2) (hqOf_r1 β.1 β.2) _ (hr2Of_O α.1 α.2)
                  hr2_ne1 hr2_ne2 (hqOf_r2 α.1 α.2))
          · rcases hr_eq with rfl | rfl
            · exact hr2Of_unp β.1 β.2 ((hβ.trans h).symm ▸ Finset.mem_filter.mpr ⟨hrootO α.1 _, α.1,
                (Finset.mem_filter.mp α.2).1,
                Finset.not_disjoint_iff.mpr ⟨spineOf α.1 _, hspR α.1 _, hspA α.1 _⟩⟩)
            · by_cases hαβ : α = β
              · subst hαβ; exact hr_not_Q _ (hqOf_Q α.1 α.2) (hβ.trans hopt1.2)
              · have hqne : qOf α.1 α.2 ≠ qOf β.1 β.2 := fun h' => hαβ (hq_inj β h')
                have hr2_ne1 : r2Of α.1 α.2 ≠ rootOf α.1 (Finset.mem_filter.mp α.2).1 := fun h' =>
                  hr2Of_unp α.1 α.2 (h' ▸ Finset.mem_filter.mpr ⟨hrootO α.1 _, α.1, (Finset.mem_filter.mp α.2).1,
                    Finset.not_disjoint_iff.mpr ⟨spineOf α.1 _, hspR α.1 _, hspA α.1 _⟩⟩)
                have hr2_ne2 : r2Of α.1 α.2 ≠ rootOf β.1 (Finset.mem_filter.mp β.2).1 := fun h' =>
                  hr2Of_unp α.1 α.2 (h' ▸ Finset.mem_filter.mpr ⟨hrootO β.1 _, β.1, (Finset.mem_filter.mp β.2).1,
                    Finset.not_disjoint_iff.mpr ⟨spineOf β.1 _, hspR β.1 _, hspA β.1 _⟩⟩)
                exact (hqOf_r2 β.1 β.2) ((hβ.trans h) ▸ hno_shared_unpaired α.1 _ β.1 _ _ (hqOf_Q α.1 α.2)
                  _ (hqOf_Q β.1 β.2) hqne (hqOf_r1 α.1 α.2) (hqOf_r1 β.1 β.2) _ (hr2Of_O α.1 α.2)
                  hr2_ne1 hr2_ne2 (hqOf_r2 α.1 α.2))
      intro t₁ t₂ ht1 ht2 hne
      rcases hmem_case t₁ ht1 with ⟨h1O, _⟩ | ⟨α₁, hα1, h1eq⟩ | ⟨α₁, h1eq⟩ <;>
        rcases hmem_case t₂ ht2 with ⟨h2O, _⟩ | ⟨α₂, hα2, h2eq⟩ | ⟨α₂, h2eq⟩
      · exact hO'.2 t₁ h1O t₂ h2O hne
      · subst t₂; exact (hα_disj_other α₂ hα2 t₁ h1O fun h => hroot_never_co α₂ hα2 ht2 (h ▸ ht1)).symm
      · subst t₂; exact (hqOf_only α₂.1 α₂.2 t₁ h1O
          (fun h => hq_never_co α₂ t₁ (Or.inl h) ht2 ht1)
          (fun h => hq_never_co α₂ t₁ (Or.inr h) ht2 ht1)).symm
      · subst t₁; exact hα_disj_other α₁ hα1 t₂ h2O fun h => hroot_never_co α₁ hα1 ht1 (h ▸ ht2)
      · subst t₁; subst t₂; exact hA'.2 α₁ hα1 α₂ hα2 hne
      · subst t₁; subst t₂; exact ((hQ'_H _ (hqOf_Q α₂.1 α₂.2)).mono_right (fun e he => mem_packEdges.mpr ⟨α₁, hα1, he⟩)).symm
      · subst t₁; exact hqOf_only α₁.1 α₁.2 t₂ h2O
          (fun h => hq_never_co α₁ t₂ (Or.inl h) ht1 ht2)
          (fun h => hq_never_co α₁ t₂ (Or.inr h) ht1 ht2)
      · subst t₁; subst t₂; exact (hQ'_H _ (hqOf_Q α₁.1 α₁.2)).mono_right (fun e he => mem_packEdges.mpr ⟨α₂, hα2, he⟩)
      · subst t₁; subst t₂; exact hQ'.2 _ (hqOf_Q α₁.1 α₁.2) _ (hqOf_Q α₂.1 α₂.2) hne
    -- Assemble `P_big := insert J (R_stand ∪ P2 ∪ P4)` and check `P_big.card = O'.card + 1`!
    let P_base : Finset (UndirTri G) := R_stand ∪ P2 ∪ P4
    have hPbase_mem : ∀ t ∈ P_base,
        t ∈ R_stand ∨ (∃ α : {x // x ∈ A_untouched}, t = pick2 α.1 α.2) ∨
        (∃ α : {x // x ∈ A_touched}, t = pick4a α.1 α.2 ∨ t = pick4b α.1 α.2) := by
      intro t ht
      rcases Finset.mem_union.mp ht with h12 | h4
      · rcases Finset.mem_union.mp h12 with hS | h2
        · exact Or.inl hS
        · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr (Or.inl ⟨α, rfl⟩)
      · obtain ⟨α, _, ht4⟩ := Finset.mem_biUnion.mp h4
        rw [Finset.mem_insert, Finset.mem_singleton] at ht4
        exact Or.inr (Or.inr ⟨α, ht4⟩)
    have hJ_disj_base : ∀ t ∈ P_base, Disjoint (triEdges J) (triEdges t) := fun t ht => by
      rcases hPbase_mem t ht with hS | ⟨α, rfl⟩ | ⟨α, rfl | rfl⟩
      · exact hJ_stand t hS
      · exact hpick2_J α.1 α.2
      · exact hpick4a_J α.1 α.2
      · exact hpick4b_J α.1 α.2
    have hJ_not_base : J ∉ P_base := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty J
      exact Finset.disjoint_left.mp (hJ_disj_base J h) he he
    have hPbig_pack : IsUndirTriPacking G (allUndirTris G) (insert J P_base) := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_insert.mp h1 with h1' | h1' <;> rcases Finset.mem_insert.mp h2 with h2' | h2'
      · subst t₁; subst t₂; exact (hne rfl).elim
      · subst t₁; exact hJ_disj_base t₂ h2'
      · subst t₂; exact (hJ_disj_base t₁ h1').symm
      · exact hopt_disj t₁ t₂ (hPbase_mem t₁ h1') (hPbase_mem t₂ h2') hne
    -- Cardinalities of `P2`, `P4`, and disjointness between `R_stand`, `P2`, `P4`!
    have hdisj_elem : ∀ {t₁ t₂ : UndirTri G},
        (t₁ ∈ R_stand ∨ (∃ α : {x // x ∈ A_untouched}, t₁ = pick2 α.1 α.2) ∨
          (∃ α : {x // x ∈ A_touched}, t₁ = pick4a α.1 α.2 ∨ t₁ = pick4b α.1 α.2)) →
        (t₂ ∈ R_stand ∨ (∃ α : {x // x ∈ A_untouched}, t₂ = pick2 α.1 α.2) ∨
          (∃ α : {x // x ∈ A_touched}, t₂ = pick4a α.1 α.2 ∨ t₂ = pick4b α.1 α.2)) →
        t₁ = t₂ → True := fun _ _ _ => trivial
    have hP2_card : P2.card = A_untouched.card := by
      rw [Finset.card_image_of_injOn, Finset.card_attach]
      intro α₁ _ α₂ _ heq
      by_contra hne
      have hne12 : α₁.1 ≠ α₂.1 := fun h => hne (Subtype.ext h)
      rcases hpick2_opt α₁.1 α₁.2 with h1 | h1 <;> rcases hpick2_opt α₂.1 α₂.2 with h2 | h2
      · exact hne12 (h1.symm.trans (heq.trans h2))
      · have hOb := hA'_ob α₁.1 (Finset.mem_sdiff.mp α₁.2).1; dsimp only [IsOneBlue] at hOb
        have hsub : triEdges α₁.1 ⊆ triEdges α₁.1 ∩ packEdges O' := fun e he =>
          Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨rootOf α₂.1 _, hrootO α₂.1 _, (h1.symm.trans (heq.trans h2)) ▸ he⟩⟩
        have := (triEdges_card α₁.1).symm.le.trans (Finset.card_le_card hsub); omega
      · have hOb := hA'_ob α₂.1 (Finset.mem_sdiff.mp α₂.2).1; dsimp only [IsOneBlue] at hOb
        have hsub : triEdges α₂.1 ⊆ triEdges α₂.1 ∩ packEdges O' := fun e he =>
          Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨rootOf α₁.1 _, hrootO α₁.1 _, (h2.symm.trans (heq.symm.trans h1)) ▸ he⟩⟩
        have := (triEdges_card α₂.1).symm.le.trans (Finset.card_le_card hsub); omega
      · exact hne12 (hroot_inj α₁.1 _ α₂.1 _ (h1.symm.trans (heq.trans h2)))
    -- Disjointness between `R_stand`, `P2`, `P4`, and between distinct 4-faces!
    have hA_disj_O : ∀ α ∈ A', ∀ r ∈ O', α ≠ r := fun α hα r hr h => by
      have h1 := hA'_ob α hα; dsimp only [IsOneBlue] at h1
      have hsub : triEdges α ⊆ triEdges α ∩ packEdges O' := fun e he =>
        Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r, hr, h ▸ he⟩⟩
      have := (triEdges_card α).symm.le.trans (Finset.card_le_card hsub); omega
    have hQ_disj_O : ∀ q ∈ Q', ∀ r ∈ O', q ≠ r := fun q hq r hr h => by
      have h1 := hQ'_or q hq; dsimp only [IsOneRed] at h1
      have hsub : triEdges q ⊆ triEdges q ∩ packEdges O' := fun e he =>
        Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r, hr, h ▸ he⟩⟩
      have := (triEdges_card q).symm.le.trans (Finset.card_le_card hsub); omega
    have hQ_disj_A : ∀ q ∈ Q', ∀ α ∈ A', q ≠ α := fun q hq α hα h => by
      obtain ⟨e, he⟩ := triEdges_nonempty q
      exact Finset.disjoint_left.mp (hQ'_H q hq) he (mem_packEdges.mpr ⟨α, hα, h ▸ he⟩)
    have hP4_card : P4.card = 2 * A_touched.card := by
      dsimp only [P4]
      rw [Finset.card_biUnion]
      · calc ∑ α ∈ A_touched.attach, ({pick4a α.1 α.2, pick4b α.1 α.2} : Finset (UndirTri G)).card
            = ∑ _α ∈ A_touched.attach, 2 := Finset.sum_congr rfl fun α _ => Finset.card_pair (hpick4_ne α.1 α.2)
          _ = 2 * A_touched.card := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
      · intro α₁ _ α₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro t h1 h2
        have h1' : t = α₁.1 ∨ t = rootOf α₁.1 (Finset.mem_filter.mp α₁.2).1 ∨ t = qOf α₁.1 α₁.2 ∨ t = r2Of α₁.1 α₁.2 := by
          rw [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases hpick4_opt α₁.1 α₁.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h1 with rfl | rfl <;>
            simp only [ha, hb, true_or, or_true]
        have h2' : t = α₂.1 ∨ t = rootOf α₂.1 (Finset.mem_filter.mp α₂.2).1 ∨ t = qOf α₂.1 α₂.2 ∨ t = r2Of α₂.1 α₂.2 := by
          rw [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases hpick4_opt α₂.1 α₂.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with rfl | rfl <;>
            simp only [ha, hb, true_or, or_true]
        have hab : α₁.1 ≠ α₂.1 := fun h => hne (Subtype.ext h)
        have hqne : qOf α₁.1 α₁.2 ≠ qOf α₂.1 α₂.2 := fun h =>
          (hqOf_r1 α₂.1 α₂.2) (h ▸ hno_two_paired _ (hqOf_Q α₁.1 α₁.2) α₁.1 (Finset.mem_filter.mp α₁.2).1 α₂.1 (Finset.mem_filter.mp α₂.2).1
            hab (hqOf_r1 α₁.1 α₁.2))
        have hr2ne : r2Of α₁.1 α₁.2 ≠ r2Of α₂.1 α₂.2 := fun h => by
          have hr2_ne1 : r2Of α₁.1 α₁.2 ≠ rootOf α₁.1 (Finset.mem_filter.mp α₁.2).1 := fun h' =>
            hr2Of_unp α₁.1 α₁.2 (h' ▸ Finset.mem_filter.mpr ⟨hrootO α₁.1 _, α₁.1, (Finset.mem_filter.mp α₁.2).1,
              Finset.not_disjoint_iff.mpr ⟨spineOf α₁.1 _, hspR α₁.1 _, hspA α₁.1 _⟩⟩)
          have hr2_ne2 : r2Of α₁.1 α₁.2 ≠ rootOf α₂.1 (Finset.mem_filter.mp α₂.2).1 := fun h' =>
            hr2Of_unp α₁.1 α₁.2 (h' ▸ Finset.mem_filter.mpr ⟨hrootO α₂.1 _, α₂.1, (Finset.mem_filter.mp α₂.2).1,
              Finset.not_disjoint_iff.mpr ⟨spineOf α₂.1 _, hspR α₂.1 _, hspA α₂.1 _⟩⟩)
          exact (hqOf_r2 α₂.1 α₂.2) (h ▸ hno_shared_unpaired α₁.1 _ α₂.1 _ _ (hqOf_Q α₁.1 α₁.2)
            _ (hqOf_Q α₂.1 α₂.2) hqne (hqOf_r1 α₁.1 α₁.2) (hqOf_r1 α₂.1 α₂.2) _ (hr2Of_O α₁.1 α₁.2)
            hr2_ne1 hr2_ne2 (hqOf_r2 α₁.1 α₁.2))
        rcases h1' with rfl | rfl | rfl | rfl <;> rcases h2' with h | h | h | h
        all_goals
          first
          | exact hab h
          | exact hA_disj_O _ (Finset.mem_filter.mp α₁.2).1 _ (hrootO α₂.1 _) h
          | exact (hQ_disj_A _ (hqOf_Q α₂.1 α₂.2) _ (Finset.mem_filter.mp α₁.2).1 h.symm)
          | exact hA_disj_O _ (Finset.mem_filter.mp α₁.2).1 _ (hr2Of_O α₂.1 α₂.2) h
          | exact (hA_disj_O _ (Finset.mem_filter.mp α₂.2).1 _ (hrootO α₁.1 _) h.symm)
          | exact hab (hroot_inj α₁.1 _ α₂.1 _ h)
          | exact (hQ_disj_O _ (hqOf_Q α₂.1 α₂.2) _ (hrootO α₁.1 _) h.symm)
          | exact hr2Of_unp α₂.1 α₂.2 (h ▸ Finset.mem_filter.mpr ⟨hrootO α₁.1 _, α₁.1, (Finset.mem_filter.mp α₁.2).1,
              Finset.not_disjoint_iff.mpr ⟨spineOf α₁.1 _, hspR α₁.1 _, hspA α₁.1 _⟩⟩)
          | exact hQ_disj_A _ (hqOf_Q α₁.1 α₁.2) _ (Finset.mem_filter.mp α₂.2).1 h
          | exact hQ_disj_O _ (hqOf_Q α₁.1 α₁.2) _ (hrootO α₂.1 _) h
          | exact hqne h
          | exact hQ_disj_O _ (hqOf_Q α₁.1 α₁.2) _ (hr2Of_O α₂.1 α₂.2) h
          | exact (hA_disj_O _ (Finset.mem_filter.mp α₂.2).1 _ (hr2Of_O α₁.1 α₁.2) h.symm)
          | exact hr2Of_unp α₁.1 α₁.2 (h ▸ Finset.mem_filter.mpr ⟨hrootO α₂.1 _, α₂.1, (Finset.mem_filter.mp α₂.2).1,
              Finset.not_disjoint_iff.mpr ⟨spineOf α₂.1 _, hspR α₂.1 _, hspA α₂.1 _⟩⟩)
          | exact (hQ_disj_O _ (hqOf_Q α₂.1 α₂.2) _ (hr2Of_O α₁.1 α₁.2) h.symm)
          | exact hr2ne h
    have hdisj_S_P2 : Disjoint R_stand P2 := Finset.disjoint_left.mpr fun t h1 h2 => by
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp h2
      rcases hpick2_opt α.1 α.2 with h | h
      · exact hA_disj_O α.1 (Finset.mem_sdiff.mp α.2).1 _ (Finset.mem_sdiff.mp h1).1 h.symm
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, h.symm⟩))
    have hdisj_S2_P4 : Disjoint (R_stand ∪ P2) P4 := Finset.disjoint_left.mpr fun t h12 h4 => by
      obtain ⟨α, _, ht4⟩ := Finset.mem_biUnion.mp h4
      have h4' : t = α.1 ∨ t = rootOf α.1 (Finset.mem_filter.mp α.2).1 ∨ t = qOf α.1 α.2 ∨ t = r2Of α.1 α.2 := by
        rw [Finset.mem_insert, Finset.mem_singleton] at ht4
        rcases hpick4_opt α.1 α.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases ht4 with rfl | rfl <;>
          simp only [ha, hb, true_or, or_true]
      rcases Finset.mem_union.mp h12 with hS | h2
      · rcases h4' with rfl | rfl | rfl | rfl
        · exact hA_disj_O α.1 (Finset.mem_filter.mp α.2).1 _ (Finset.mem_sdiff.mp hS).1 rfl
        · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩)))
        · exact hQ_disj_O _ (hqOf_Q α.1 α.2) _ (Finset.mem_sdiff.mp hS).1 rfl
        · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩)))
      · obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp h2
        rcases hpick2_opt β.1 β.2 with h | h <;> rcases h4' with h' | h' | h' | h'
        · exact (Finset.mem_sdiff.mp β.2).2 ((h.symm.trans h') ▸ α.2)
        · exact hA_disj_O β.1 (Finset.mem_sdiff.mp β.2).1 _ (hrootO α.1 _) (h.symm.trans h')
        · exact hQ_disj_A _ (hqOf_Q α.1 α.2) β.1 (Finset.mem_sdiff.mp β.2).1 (h'.symm.trans h)
        · exact hA_disj_O β.1 (Finset.mem_sdiff.mp β.2).1 _ (hr2Of_O α.1 α.2) (h.symm.trans h')
        · exact hA_disj_O α.1 (Finset.mem_filter.mp α.2).1 _ (hrootO β.1 _) (h'.symm.trans h)
        · exact (Finset.mem_sdiff.mp β.2).2 ((hroot_inj β.1 _ α.1 _ (h.symm.trans h')) ▸ α.2)
        · exact hQ_disj_O _ (hqOf_Q α.1 α.2) _ (hrootO β.1 _) (h'.symm.trans h)
        · exact hr2Of_unp α.1 α.2 ((h.symm.trans h') ▸ Finset.mem_filter.mpr ⟨hrootO β.1 _, β.1,
            (Finset.mem_sdiff.mp β.2).1,
            Finset.not_disjoint_iff.mpr ⟨spineOf β.1 _, hspR β.1 _, hspA β.1 _⟩⟩)
    have hPbig_card : (insert J P_base).card = O'.card + 1 := by
      rw [Finset.card_insert_of_notMem hJ_not_base,
        Finset.card_union_of_disjoint hdisj_S2_P4, Finset.card_union_of_disjoint hdisj_S_P2,
        hP2_card, hP4_card]
      omega
    have hle := card_le_nuUndir hPbig_pack
    rw [hPbig_card, hO'_max] at hle; omega
  -- Step 5: Bound `C_reg.card` in both `K₄`-free and `(K₄, W₅)`-free cases!
  have hstand_edges : (packEdges R_stand).card = 3 * R_stand.card :=
    packEdges_card_of_pairwiseDisjoint fun t₁ h1 t₂ h2 hne =>
      hO'.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne
  have hsp2_le : (A_untouched.attach.image fun α => spineOf α.1 (Finset.mem_sdiff.mp α.2).1).card ≤ A_untouched.card :=
    Finset.card_image_le.trans (by rw [Finset.card_attach])
  have hCreg_le : C_reg.card ≤ 3 * R_stand.card + A_untouched.card + ∑ α ∈ A_touched.attach, (cov4 α.1 α.2).card := by
    dsimp only [C_reg]
    calc _ ≤ (packEdges R_stand ∪ A_untouched.attach.image fun α => spineOf α.1 (Finset.mem_sdiff.mp α.2).1).card +
            (A_touched.attach.biUnion fun α => cov4 α.1 α.2).card := Finset.card_union_le _ _
      _ ≤ (packEdges R_stand).card + (A_untouched.attach.image fun α => spineOf α.1 (Finset.mem_sdiff.mp α.2).1).card +
            ∑ α ∈ A_touched.attach, (cov4 α.1 α.2).card :=
            Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
      _ ≤ 3 * R_stand.card + A_untouched.card + ∑ α ∈ A_touched.attach, (cov4 α.1 α.2).card := by omega
  have htau := tauUndir_le_card hC_cov
  refine ⟨?_, fun hw5 => ?_⟩
  · have hsum4 : ∑ α ∈ A_touched.attach, (cov4 α.1 α.2).card ≤ 3 * A_touched.card := by
      calc _ ≤ ∑ _α ∈ A_touched.attach, 3 := Finset.sum_le_sum fun α _ => hcov4_c3 α.1 α.2
        _ = 3 * A_touched.card := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
    omega
  · have hsum4 : ∑ α ∈ A_touched.attach, (cov4 α.1 α.2).card ≤ 2 * A_touched.card := by
      calc _ ≤ ∑ _α ∈ A_touched.attach, 2 := Finset.sum_le_sum fun α _ => hcov4_w5 α.1 α.2 hw5
        _ = 2 * A_touched.card := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
    omega

end RegionalCoverCollapse

/-! ## Section 3 (Lemma 1.2b(1)–(2)): Greedy Grouping of `D₁`, Residual Cover, Boundary Flip, & Coloring Cover -/

section GreedyGroupingAndResidual

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Greedy Maximum-Degree Edge Grouping of Any Finite Simple Graph `D`:**
Iteratively removing a maximum-degree vertex together with all its remaining incident edges
partitions `D.edgeFinset` into nonempty star groups `(v_i, E_i)` (`i = 0, …, y - 1`) such that:
1. `E_i` pairwise partition `D.edgeFinset` with `∀ e ∈ E_i, v_i ∈ e`,
2. for every `i`, every `e ∈ E_i`, and every `w ∈ e` (`w ≠ v_i`), at most `|E_i| - 1` later edges
   in `⋃_{j > i} E_j` contain `w`,
3. there exists a vertex cover `U*` of `D` with `|U*| ≤ y₁ + y₂ + y₃` and `|U*| ≤ 2 * matchingNumber D`,
4. `y₁ ≤ matchingNumber D` (where `y₁, y₂, y₃` count groups of size `1`, `2`, and `≥ 3`). -/
lemma greedy_maxDeg_grouping (D : SimpleGraph W) :
    ∃ (Gs : List (W × Finset (Sym2 W))) (Ustar : Finset W),
      (∀ g ∈ Gs, g.2 ⊆ D.edgeFinset ∧ g.2.Nonempty ∧ ∀ e ∈ g.2, g.1 ∈ e) ∧
      (∀ i j : Fin Gs.length, i ≠ j → Disjoint (Gs.get i).2 (Gs.get j).2) ∧
      (∀ e ∈ D.edgeFinset, ∃ i : Fin Gs.length, e ∈ (Gs.get i).2) ∧
      (∀ i j : Fin Gs.length, i.val < j.val → ∀ e' ∈ (Gs.get j).2, (Gs.get i).1 ∉ e') ∧
      (∀ (i : Fin Gs.length) (e : Sym2 W), e ∈ (Gs.get i).2 → ∀ w ∈ e, w ≠ (Gs.get i).1 →
        ((Finset.univ.filter fun j : Fin Gs.length => i.val < j.val).biUnion (fun j => (Gs.get j).2)
          |>.filter fun e' => w ∈ e').card ≤ (Gs.get i).2.card - 1) ∧
      (∀ e ∈ D.edgeFinset, ∃ v ∈ Ustar, v ∈ e) ∧
      Ustar.card ≤ (Gs.filter fun g => g.2.card = 1).length +
        (Gs.filter fun g => g.2.card = 2).length +
        (Gs.filter fun g => 3 ≤ g.2.card).length ∧
      Ustar.card ≤ 2 * matchingNumber D ∧
      (Gs.filter fun g => g.2.card = 1).length ≤ matchingNumber D ∧
      D.edgeFinset.card = (Gs.map fun g => g.2.card).sum := by
  -- Step 1: Build the greedy list `Gs` by strong induction on `D.edgeFinset.card`.
  have hbuild : ∀ (m : ℕ) (H : SimpleGraph W), H.edgeFinset.card = m →
      ∃ Gs : List (W × Finset (Sym2 W)),
        (∀ g ∈ Gs, g.2 ⊆ H.edgeFinset ∧ g.2.Nonempty ∧ ∀ e ∈ g.2, g.1 ∈ e) ∧
        (∀ i j : Fin Gs.length, i ≠ j → Disjoint (Gs.get i).2 (Gs.get j).2) ∧
        (∀ e ∈ H.edgeFinset, ∃ i : Fin Gs.length, e ∈ (Gs.get i).2) ∧
        (∀ i j : Fin Gs.length, i.val < j.val → ∀ e' ∈ (Gs.get j).2, (Gs.get i).1 ∉ e') ∧
        (∀ (i : Fin Gs.length) (e : Sym2 W), e ∈ (Gs.get i).2 → ∀ w ∈ e, w ≠ (Gs.get i).1 →
          ((Finset.univ.filter fun j : Fin Gs.length => i.val < j.val).biUnion (fun j => (Gs.get j).2)
            |>.filter fun e' => w ∈ e').card ≤ (Gs.get i).2.card - 1) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro H hm
      by_cases hemp : H.edgeFinset = ∅
      · exact ⟨[], by simp, fun i => (Fin.elim0 i), fun e he => by rw [hemp] at he; simp at he,
          fun i => (Fin.elim0 i), fun i => (Fin.elim0 i)⟩
      · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hVne : (Finset.univ : Finset W).Nonempty := by
          induction e₀ using Sym2.ind with | h a _ => exact ⟨a, Finset.mem_univ a⟩
        let inc (v : W) : Finset (Sym2 W) := H.edgeFinset.filter fun e => v ∈ e
        obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset W) (fun u => (inc u).card) hVne
        have hv_ne : (inc v).Nonempty := by
          induction e₀ using Sym2.ind with | h a b =>
          have hpos : 0 < (inc a).card := Finset.card_pos.mpr ⟨s(a, b), Finset.mem_filter.mpr ⟨he₀, Sym2.mem_mk_left _ _⟩⟩
          exact Finset.card_pos.mp (lt_of_lt_of_le hpos (hv_max a (Finset.mem_univ a)))
        let H'_raw : SimpleGraph W :=
          { Adj := fun a b => H.Adj a b ∧ s(a, b) ∉ inc v
            symm := ⟨fun a b ⟨hab, hnot⟩ => ⟨hab.symm, by rwa [Sym2.eq_swap]⟩⟩
            loopless := ⟨fun a ⟨ha, _⟩ => H.loopless.irrefl a ha⟩ }
        have hH'_adj : ∀ a b, H'_raw.Adj a b ↔ H.Adj a b ∧ s(a, b) ∉ inc v := fun _ _ => Iff.rfl
        generalize hH'_def : H'_raw = H' at hH'_adj
        have hH'_edges : H'.edgeFinset = H.edgeFinset \ inc v := by
          ext e; induction e using Sym2.ind with | h a b =>
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeSet, hH'_adj]
        have hH'_lt : H'.edgeFinset.card < m := by
          rw [hH'_edges, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hm]
          have hpos : 0 < (inc v).card := Finset.card_pos.mpr hv_ne
          have hle : (inc v).card ≤ m := hm ▸ Finset.card_le_card (Finset.filter_subset _ _)
          dsimp only [inc] at hpos hle ⊢; omega
        obtain ⟨Gs', hG'_sub, hG'_disj, hG'_cov, hG'_ctr, hG'_deg⟩ := ih H'.edgeFinset.card hH'_lt H' rfl
        let Gs := (v, inc v) :: Gs'
        have hsub_all : ∀ g ∈ Gs, g.2 ⊆ H.edgeFinset ∧ g.2.Nonempty ∧ ∀ e ∈ g.2, g.1 ∈ e := by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨Finset.filter_subset _ _, hv_ne, fun e he => (Finset.mem_filter.mp he).2⟩
          · obtain ⟨hs, hne, hmem⟩ := hG'_sub g hg'
            exact ⟨hs.trans (hH'_edges ▸ Finset.sdiff_subset), hne, hmem⟩
        have hdisj_all : ∀ i j : Fin Gs.length, i ≠ j → Disjoint (Gs.get i).2 (Gs.get j).2 := by
          intro i j hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j' =>
              have hs := (hG'_sub (Gs'.get j') (List.get_mem _ _)).1
              rw [hH'_edges] at hs
              exact Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hs h2)).2 h1
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              have hs := (hG'_sub (Gs'.get i') (List.get_mem _ _)).1
              rw [hH'_edges] at hs
              exact (Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hs h2)).2 h1).symm
            | succ j' =>
              exact hG'_disj i' j' fun h => hij (congrArg Fin.succ h)
        have hcov_all : ∀ e ∈ H.edgeFinset, ∃ i : Fin Gs.length, e ∈ (Gs.get i).2 := by
          intro e he
          by_cases hv_e : v ∈ e
          · exact ⟨⟨0, by simp [Gs]⟩, Finset.mem_filter.mpr ⟨he, hv_e⟩⟩
          · have he' : e ∈ H'.edgeFinset := by
              rw [hH'_edges]; exact Finset.mem_sdiff.mpr ⟨he, fun h => hv_e (Finset.mem_filter.mp h).2⟩
            obtain ⟨i', hi'⟩ := hG'_cov e he'
            exact ⟨i'.succ, hi'⟩
        have hctr_all : ∀ i j : Fin Gs.length, i.val < j.val → ∀ e' ∈ (Gs.get j).2, (Gs.get i).1 ∉ e' := by
          intro i j hij e' he' hmem
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
              have he'H' := (hG'_sub (Gs'.get j') (List.get_mem _ _)).1 he'
              rw [hH'_edges] at he'H'
              exact (Finset.mem_sdiff.mp he'H').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he'H').1, hmem⟩)
          | succ i' =>
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' => exact hG'_ctr i' j' (Nat.succ_lt_succ_iff.mp hij) e' he' hmem
        have hdeg_all : ∀ (i : Fin Gs.length) (e : Sym2 W), e ∈ (Gs.get i).2 → ∀ w ∈ e, w ≠ (Gs.get i).1 →
            ((Finset.univ.filter fun j : Fin Gs.length => i.val < j.val).biUnion (fun j => (Gs.get j).2)
              |>.filter fun e' => w ∈ e').card ≤ (Gs.get i).2.card - 1 := by
          intro i e he w hw hne
          cases i using Fin.cases with
          | zero =>
            have hsub : ((Finset.univ.filter fun j : Fin Gs.length => (0 : Fin Gs.length).val < j.val).biUnion
                (fun j => (Gs.get j).2) |>.filter fun e' => w ∈ e') ⊆ (inc w).erase e := by
              intro e' he'
              obtain ⟨he'_u, hwe'⟩ := Finset.mem_filter.mp he'
              obtain ⟨j, hj, he'j⟩ := Finset.mem_biUnion.mp he'_u
              have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
              cases j using Fin.cases with
              | zero => simp at hjpos
              | succ j' =>
                have he'H' : e' ∈ H'.edgeFinset := (hG'_sub (Gs'.get j') (List.get_mem _ _)).1 he'j
                rw [hH'_edges] at he'H'
                obtain ⟨he'H, he'not⟩ := Finset.mem_sdiff.mp he'H'
                exact Finset.mem_erase.mpr ⟨fun h => he'not (h ▸ he), Finset.mem_filter.mpr ⟨he'H, hwe'⟩⟩
            have he_incw : e ∈ inc w := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hw⟩
            have hle1 : ((inc w).erase e).card = (inc w).card - 1 := Finset.card_erase_of_mem he_incw
            have hle2 : (inc w).card ≤ (inc v).card := hv_max w (Finset.mem_univ w)
            calc _ ≤ ((inc w).erase e).card := Finset.card_le_card hsub
              _ = (inc w).card - 1 := hle1
              _ ≤ (inc v).card - 1 := Nat.sub_le_sub_right hle2 1
          | succ i' =>
            have h1 := hG'_deg i' e he w hw hne
            have hbi_eq : ((Finset.univ.filter fun j : Fin Gs.length => (i'.succ).val < j.val).biUnion
                (fun j => (Gs.get j).2)) =
                ((Finset.univ.filter fun j : Fin Gs'.length => i'.val < j.val).biUnion (fun j => (Gs'.get j).2)) := by
              ext e'; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, hj, he'j⟩
                cases j using Fin.cases with
                | zero => simp at hj
                | succ j' => exact ⟨j', Nat.succ_lt_succ_iff.mp hj, he'j⟩
              · rintro ⟨j', hj', he'j⟩
                exact ⟨j'.succ, Nat.succ_lt_succ_iff.mpr hj', he'j⟩
            rw [hbi_eq]; exact h1
        exact ⟨Gs, hsub_all, hdisj_all, hcov_all, hctr_all, hdeg_all⟩
  obtain ⟨Gs, hGs_sub, hGs_disj, hGs_cov, hGs_ctr, hGs_deg⟩ := hbuild D.edgeFinset.card D rfl
  -- Step 2: Check `D.edgeFinset.card = (Gs.map fun g => g.2.card).sum`!
  have hpart : D.edgeFinset = (Finset.univ : Finset (Fin Gs.length)).biUnion fun i => (Gs.get i).2 := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨hGs_cov e, fun ⟨i, hi⟩ => (hGs_sub (Gs.get i) (List.get_mem _ _)).1 hi⟩
  have hsum_card : D.edgeFinset.card = (Gs.map fun g => g.2.card).sum := by
    rw [hpart, Finset.card_biUnion fun i _ j _ hne => hGs_disj i j hne]
    rw [← List.sum_ofFn (f := fun i : Fin Gs.length => (Gs.get i).2.card)]
    congr 1; apply List.ext_get (by simp)
    intro n h1 h2; simp
  -- Step 3: `Gs.length = y₁ + y₂ + y₃` (every group is nonempty, hence has card `1`, `2`, or `≥ 3`).
  have hlen_split : Gs.length = (Gs.filter fun g => g.2.card = 1).length +
      (Gs.filter fun g => g.2.card = 2).length + (Gs.filter fun g => 3 ≤ g.2.card).length := by
    have haux : ∀ L : List (W × Finset (Sym2 W)), (∀ g ∈ L, g.2.Nonempty) →
        L.length = (L.filter fun g => g.2.card = 1).length +
          (L.filter fun g => g.2.card = 2).length + (L.filter fun g => 3 ≤ g.2.card).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons g rest ih =>
        have hpos : 1 ≤ g.2.card := Finset.card_pos.mpr (hL g List.mem_cons_self)
        have hrest := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        simp only [List.length_cons, List.filter_cons]
        by_cases h1 : g.2.card = 1
        · have h2 : ¬ (g.2.card = 2) := by omega
          have h3 : ¬ (3 ≤ g.2.card) := by omega
          simp [h1]; omega
        · by_cases h2 : g.2.card = 2
          · have h3 : ¬ (3 ≤ g.2.card) := by omega
            simp [h2]; omega
          · have h3 : 3 ≤ g.2.card := by omega
            simp [h1, h2, h3]; omega
    exact haux Gs fun g hg => (hGs_sub g hg).2.1
  -- Step 4: Two vertex covers of `D`: centers `U₁` (`|U₁| ≤ Gs.length`) and max-matching endpoints `U₂` (`|U₂| ≤ 2 * ν(D)`).
  let U₁ : Finset W := (Gs.map Prod.fst).toFinset
  have hU₁_cov : ∀ e ∈ D.edgeFinset, ∃ v ∈ U₁, v ∈ e := fun e he => by
    obtain ⟨i, hi⟩ := hGs_cov e he
    exact ⟨(Gs.get i).1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨Gs.get i, List.get_mem _ _, rfl⟩),
      (hGs_sub (Gs.get i) (List.get_mem _ _)).2.2 e hi⟩
  have hU₁_card : U₁.card ≤ Gs.length :=
    (List.toFinset_card_le _).trans (by simp)
  have hMne : (D.edgeFinset.powerset.filter (IsMatching D)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), IsMatching.empty D⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_mem_eq_sup _ hMne Finset.card
  have hM : IsMatching D M := (Finset.mem_filter.mp hM_mem).2
  have hM_card : M.card = matchingNumber D := hM_max.symm
  let U₂ : Finset W := Finset.univ.filter (IsCovered M)
  have hU₂_cov : ∀ e ∈ D.edgeFinset, ∃ v ∈ U₂, v ∈ e := fun e he => by
    by_contra hno; push Not at hno
    induction e using Sym2.ind with | h a b =>
    have hnot_a : ¬ IsCovered M a := fun h => hno a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) (Sym2.mem_mk_left _ _)
    have hnot_b : ¬ IsCovered M b := fun h => hno b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) (Sym2.mem_mk_right _ _)
    have hM1 : IsMatching D (insert s(a, b) M) := by
      refine ⟨Finset.insert_subset he hM.1, fun w => ?_⟩
      by_cases hw : w = a ∨ w = b
      · have h0 : (M.filter fun f => w ∈ f).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
            rcases hw with rfl | rfl
            · exact hnot_a ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩
            · exact hnot_b ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩)
        rw [Finset.filter_insert]; split_ifs
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · omega
      · push Not at hw
        have hnotin : w ∉ s(a, b) := fun h => by rcases Sym2.mem_iff.mp h with rfl | rfl <;> tauto
        rw [Finset.filter_insert]; simp only [hnotin, ↓reduceIte]; exact hM.2 w
    have hnotM : s(a, b) ∉ M := fun hm => hnot_a ⟨s(a, b), hm, Sym2.mem_mk_left _ _⟩
    have hle : (insert s(a, b) M).card ≤ matchingNumber D :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM1.1, hM1⟩)
    rw [Finset.card_insert_of_notMem hnotM, ← hM_card] at hle; omega
  have hU₂_card : U₂.card ≤ 2 * matchingNumber D := by
    rw [← hM_card]
    have hsub : U₂ ⊆ M.biUnion fun e => Finset.univ.filter fun w => w ∈ e := fun w hw => by
      obtain ⟨e, heM, hwe⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_biUnion.mpr ⟨e, heM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwe⟩⟩
    calc U₂.card ≤ (M.biUnion fun e => Finset.univ.filter fun w => w ∈ e).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ M, (Finset.univ.filter fun w => w ∈ e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum fun e _ => by
          induction e using Sym2.ind with | h a b =>
          have hs : (Finset.univ.filter fun w : W => w ∈ s(a, b)) ⊆ {a, b} := fun w hw => by
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hw).2 with rfl | rfl <;> simp
          exact (Finset.card_le_card hs).trans (Finset.card_insert_le a {b})
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 5: Singleton groups form a matching of size `y₁ ≤ matchingNumber D`!
  let singIdx : Finset (Fin Gs.length) := Finset.univ.filter fun i => (Gs.get i).2.card = 1
  have hsing_card : singIdx.card = (Gs.filter fun g => g.2.card = 1).length := by
    have hbij : singIdx.card = (List.finRange Gs.length |>.filter fun i => (Gs.get i).2.card = 1).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp [singIdx]
    rw [hbij]
    have hmap : (List.finRange Gs.length |>.filter fun i => (Gs.get i).2.card = 1).map Gs.get =
        Gs.filter fun g => g.2.card = 1 := by
      conv_rhs => rw [← List.map_get_finRange (l := Gs), List.filter_map]
      rfl
    rw [← List.length_map Gs.get, hmap]
  let M_sing : Finset (Sym2 W) := singIdx.biUnion fun i => (Gs.get i).2
  have hMsing_card : M_sing.card = singIdx.card := by
    rw [Finset.card_biUnion fun i _ j _ hne => hGs_disj i j hne]
    calc ∑ i ∈ singIdx, (Gs.get i).2.card = ∑ _i ∈ singIdx, 1 :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      _ = singIdx.card := by simp
  have hMsing_match : IsMatching D M_sing := by
    refine ⟨Finset.biUnion_subset.mpr fun i _ => (hGs_sub (Gs.get i) (List.get_mem _ _)).1, fun u => ?_⟩
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    obtain ⟨he1M, hu1⟩ := Finset.mem_filter.mp h1
    obtain ⟨he2M, hu2⟩ := Finset.mem_filter.mp h2
    obtain ⟨i₁, hi1, he1i⟩ := Finset.mem_biUnion.mp he1M
    obtain ⟨i₂, hi2, he2i⟩ := Finset.mem_biUnion.mp he2M
    by_contra hne_e
    have hi12 : i₁ ≠ i₂ := fun h => by
      subst h
      have hc1 : (Gs.get i₁).2.card = 1 := (Finset.mem_filter.mp hi1).2
      exact hne_e (Finset.card_le_one.mp (le_of_eq hc1) e₁ he1i e₂ he2i)
    -- WLOG `i₁.val < i₂.val`!
    have hcontra : ∀ (ia ib : Fin Gs.length) (ea eb : Sym2 W),
        ia ∈ singIdx → ib ∈ singIdx → ia.val < ib.val →
        ea ∈ (Gs.get ia).2 → eb ∈ (Gs.get ib).2 → u ∈ ea → u ∈ eb → False := by
      intro ia ib ea eb hia _ hlt hea heb hua hub
      have hc1 : (Gs.get ia).2.card = 1 := (Finset.mem_filter.mp hia).2
      by_cases hu_ctr : u = (Gs.get ia).1
      · exact hGs_ctr ia ib hlt eb heb (hu_ctr ▸ hub)
      · have h0 := hGs_deg ia ea hea u hua hu_ctr
        rw [hc1] at h0
        have hpos : 0 < ((Finset.univ.filter fun j : Fin Gs.length => ia.val < j.val).biUnion
            (fun j => (Gs.get j).2) |>.filter fun e' => u ∈ e').card :=
          Finset.card_pos.mpr ⟨eb, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
            ⟨ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, heb⟩, hub⟩⟩
        omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi12) with hlt | hgt
    · exact hcontra i₁ i₂ e₁ e₂ hi1 hi2 hlt he1i he2i hu1 hu2
    · exact hcontra i₂ i₁ e₂ e₁ hi2 hi1 hgt he2i he1i hu2 hu1
  have hy1_le : (Gs.filter fun g => g.2.card = 1).length ≤ matchingNumber D := by
    rw [← hsing_card, ← hMsing_card]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMsing_match.1, hMsing_match⟩)
  -- Pick `Ustar := if U₁.card ≤ U₂.card then U₁ else U₂`!
  let Ustar : Finset W := if U₁.card ≤ U₂.card then U₁ else U₂
  refine ⟨Gs, Ustar, hGs_sub, hGs_disj, hGs_cov, hGs_ctr, hGs_deg, ?_, ?_, ?_, hy1_le, hsum_card⟩
  · dsimp only [Ustar]; split_ifs
    · exact hU₁_cov
    · exact hU₂_cov
  · dsimp only [Ustar]; split_ifs <;> omega
  · dsimp only [Ustar]; split_ifs <;> omega

end GreedyGroupingAndResidual

section ExtremalDataAndResidualAndPageCovers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Red edges of a triangle `t` with respect to root packing `O`. -/
noncomputable def redEdgesOf {G : SimpleGraph V} (O : Finset (UndirTri G)) (t : UndirTri G) :
    Finset (Sym2 V) :=
  triEdges t \ packEdges O

/-- Blue edges of a triangle `t` with respect to root packing `O`. -/
noncomputable def blueEdgesOf {G : SimpleGraph V} (O : Finset (UndirTri G)) (t : UndirTri G) :
    Finset (Sym2 V) :=
  triEdges t ∩ packEdges O

/-- Unique red base edge of a one-red triangle `q` with respect to `O`. -/
noncomputable def baseOf {G : SimpleGraph V} (O : Finset (UndirTri G)) (q : UndirTri G) : Sym2 V :=
  if h : (redEdgesOf O q).Nonempty then h.choose else (triEdges_nonempty q).choose

omit [Fintype V] in
lemma redEdgesOf_card_of_isOneRed {G : SimpleGraph V} {O : Finset (UndirTri G)} {q : UndirTri G}
    (hq : IsOneRed O q) : (redEdgesOf O q).card = 1 := by
  have hsplit := Finset.card_sdiff_add_card_inter (triEdges q) (packEdges O)
  rw [triEdges_card q] at hsplit; dsimp only [IsOneRed] at hq
  dsimp only [redEdgesOf]; omega

omit [Fintype V] in
lemma baseOf_mem_red {G : SimpleGraph V} {O : Finset (UndirTri G)} {q : UndirTri G}
    (hq : IsOneRed O q) : baseOf O q ∈ redEdgesOf O q := by
  have hne : (redEdgesOf O q).Nonempty := Finset.card_pos.mp (by rw [redEdgesOf_card_of_isOneRed hq]; omega)
  dsimp only [baseOf]; simp only [hne, ↓reduceDIte]; exact hne.choose_spec

omit [Fintype V] in
lemma redEdgesOf_eq_singleton {G : SimpleGraph V} {O : Finset (UndirTri G)} {q : UndirTri G}
    (hq : IsOneRed O q) : redEdgesOf O q = {baseOf O q} := by
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp (redEdgesOf_card_of_isOneRed hq)
  have hm : baseOf O q ∈ ({e} : Finset (Sym2 V)) := heq ▸ baseOf_mem_red hq
  rw [Finset.mem_singleton.mp hm]; exact heq

omit [Fintype V] in
lemma baseOf_mem_triEdges {G : SimpleGraph V} {O : Finset (UndirTri G)} {q : UndirTri G}
    (hq : IsOneRed O q) : baseOf O q ∈ triEdges q :=
  (Finset.mem_sdiff.mp (baseOf_mem_red hq)).1

omit [Fintype V] in
lemma baseOf_notMem_packEdges {G : SimpleGraph V} {O : Finset (UndirTri G)} {q : UndirTri G}
    (hq : IsOneRed O q) : baseOf O q ∉ packEdges O :=
  (Finset.mem_sdiff.mp (baseOf_mem_red hq)).2

omit [Fintype V] in
lemma blueEdgesOf_eq_erase {G : SimpleGraph V} {O : Finset (UndirTri G)} {q : UndirTri G}
    (hq : IsOneRed O q) : blueEdgesOf O q = (triEdges q).erase (baseOf O q) := by
  ext e; simp only [blueEdgesOf, Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨heq, heO⟩; exact ⟨fun h => baseOf_notMem_packEdges hq (h ▸ heO), heq⟩
  · rintro ⟨hne, heq⟩
    refine ⟨heq, ?_⟩
    by_contra hnotO
    have hmem : e ∈ redEdgesOf O q := Finset.mem_sdiff.mpr ⟨heq, hnotO⟩
    rw [redEdgesOf_eq_singleton hq, Finset.mem_singleton] at hmem
    exact hne hmem

omit [Fintype V] in
lemma unpack_oneRed {G : SimpleGraph V} {O : Finset (UndirTri G)} {q : UndirTri G}
    (hq : IsOneRed O q) :
    ∃ a b z : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
      baseOf O q = s(a, b) ∧
      q.1 = {a, b, z} ∧
      triEdges q = {s(a, b), s(b, z), s(a, z)} ∧
      blueEdgesOf O q = {s(b, z), s(a, z)} := by
  have hb := baseOf_mem_triEdges hq
  generalize hbe : baseOf O q = e at hb ⊢
  induction e using Sym2.ind with | h a b =>
  obtain ⟨z, hab, haz, hbz, hqv, hqe⟩ := undirTri_third_vertex hb
  refine ⟨a, b, z, hab, haz, hbz, rfl, hqv, hqe, ?_⟩
  rw [blueEdgesOf_eq_erase hq, hbe, hqe]
  have hne1 : s(a, b) ≠ s(b, z) := fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab h1; exact haz h1]
  have hne2 : s(a, b) ≠ s(a, z) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hbz h2; exact haz h1]
  ext f; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hne1.symm, Or.inr (Or.inl rfl)⟩
    · exact ⟨hne2.symm, Or.inr (Or.inr rfl)⟩

/-- Free pages of a source `q ∈ Q`: triangles `f ≠ q` in `H = G - packEdges A` containing `baseOf O q`
whose two other edges lie in `packEdges O \ packEdges (A ∪ P)`. -/
noncomputable def freePages {G : SimpleGraph V} (O A P : Finset (UndirTri G)) (q : UndirTri G) :
    Finset (UndirTri G) :=
  (allUndirTris G).filter fun f =>
    f ≠ q ∧ Disjoint (triEdges f) (packEdges A) ∧ baseOf O q ∈ triEdges f ∧
    (triEdges f).erase (baseOf O q) ⊆ packEdges O \ packEdges (A ∪ P)

/-- Repeated sources (`≥ 2` free pages). -/
noncomputable def qRep {G : SimpleGraph V} (O A P : Finset (UndirTri G)) : Finset (UndirTri G) :=
  (sourcesOf O P).filter fun q => 2 ≤ (freePages O A P q).card

/-- Single sources (exactly `1` free page). -/
noncomputable def qSingle {G : SimpleGraph V} (O A P : Finset (UndirTri G)) : Finset (UndirTri G) :=
  (sourcesOf O P).filter fun q => (freePages O A P q).card = 1

/-- Free-page-less sources (`0` free pages). -/
noncomputable def qZero {G : SimpleGraph V} (O A P : Finset (UndirTri G)) : Finset (UndirTri G) :=
  (sourcesOf O P).filter fun q => (freePages O A P q).card = 0

/-- The simple graph `D₁` on `Sym2 V` whose edges are the pairs of free blue sides of the unique
free pages of single sources `q ∈ qSingle O A P`. -/
noncomputable def singlePageGraph {G : SimpleGraph V} (O A P : Finset (UndirTri G)) :
    SimpleGraph (Sym2 V) where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ q ∈ qSingle O A P, ∃ f ∈ freePages O A P q,
    e₁ ∈ (triEdges f).erase (baseOf O q) ∧ e₂ ∈ (triEdges f).erase (baseOf O q)
  symm := ⟨fun _ _ ⟨hne, q, hq, f, hf, h1, h2⟩ => ⟨hne.symm, q, hq, f, hf, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

lemma freePage_isOneRed {G : SimpleGraph V} {O A P : Finset (UndirTri G)} {q f : UndirTri G}
    (hq : IsOneRed O q) (hf : f ∈ freePages O A P q) :
    IsOneRed O f ∧ baseOf O f = baseOf O q ∧ blueEdgesOf O f = (triEdges f).erase (baseOf O q) := by
  obtain ⟨_, _, _, hbf, hsub⟩ := Finset.mem_filter.mp hf
  have hblue : blueEdgesOf O f = (triEdges f).erase (baseOf O q) := by
    ext e; simp only [blueEdgesOf, Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hef, heO⟩; exact ⟨fun h => baseOf_notMem_packEdges hq (h ▸ heO), hef⟩
    · rintro ⟨hne, hef⟩; exact ⟨hef, (Finset.mem_sdiff.mp (hsub (Finset.mem_erase.mpr ⟨hne, hef⟩))).1⟩
  have hcard : (blueEdgesOf O f).card = 2 := by
    rw [hblue, Finset.card_erase_of_mem hbf, triEdges_card f]
  have hbase : baseOf O f = baseOf O q := by
    have hmem : baseOf O q ∈ redEdgesOf O f := Finset.mem_sdiff.mpr ⟨hbf, baseOf_notMem_packEdges hq⟩
    rw [redEdgesOf_eq_singleton hcard, Finset.mem_singleton] at hmem
    exact hmem.symm
  exact ⟨hcard, hbase, hblue⟩

lemma freePage_disjoint_other_P {G : SimpleGraph V} {O A P : Finset (UndirTri G)}
    (hAdm : IsAdmTriple O A P) {q f : UndirTri G}
    (hq : q ∈ sourcesOf O P) (hf : f ∈ freePages O A P q)
    {t : UndirTri G} (htP : t ∈ P) (htq : t ≠ q) :
    Disjoint (triEdges f) (triEdges t) := by
  obtain ⟨_, _, _, hbf, hsub⟩ := Finset.mem_filter.mp hf
  have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
  have hq_or : IsOneRed O q := (Finset.mem_filter.mp hq).2
  rw [Finset.disjoint_left]; intro e hef het
  by_cases heb : e = baseOf O q
  · exact Finset.disjoint_left.mp (hAdm.2.2.2.1.2 q hqP t htP htq.symm) (baseOf_mem_triEdges hq_or) (heb ▸ het)
  · exact (Finset.mem_sdiff.mp (hsub (Finset.mem_erase.mpr ⟨heb, hef⟩))).2
      (mem_packEdges.mpr ⟨t, Finset.mem_union_right _ htP, het⟩)

lemma sources_partition_card {G : SimpleGraph V} (O A P : Finset (UndirTri G)) :
    (qRep O A P).card + (qSingle O A P).card + (qZero O A P).card = (sourcesOf O P).card := by
  have hd12 : Disjoint (qRep O A P) (qSingle O A P) :=
    Finset.disjoint_left.mpr fun q h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd123 : Disjoint (qRep O A P ∪ qSingle O A P) (qZero O A P) :=
    Finset.disjoint_left.mpr fun q h12 h3 => by
      have h0 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
  have hun : (qRep O A P ∪ qSingle O A P) ∪ qZero O A P = sourcesOf O P := by
    ext q; simp only [Finset.mem_union, qRep, qSingle, qZero, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h0 : (freePages O A P q).card = 0
      · exact Or.inr ⟨h, h0⟩
      · by_cases h1 : (freePages O A P q).card = 1
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · exact Or.inl (Or.inl ⟨h, by omega⟩)
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hun]

lemma singlePageGraph_edge_card {G : SimpleGraph V} {O A P : Finset (UndirTri G)}
    (hAdm : IsAdmTriple O A P) :
    (singlePageGraph O A P).edgeFinset.card = (qSingle O A P).card := by
  -- Map each `q ∈ qSingle` to the unique pair `{e₁, e₂}` of blue sides of its unique free page `f_q`!
  have hex_e : ∀ q ∈ qSingle O A P, ∃ f ∈ freePages O A P q, ∃ e₁ e₂ : Sym2 V,
      e₁ ≠ e₂ ∧ (triEdges f).erase (baseOf O q) = {e₁, e₂} := fun q hq => by
    obtain ⟨f, hfeq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hq).2
    have hfm : f ∈ freePages O A P q := hfeq ▸ Finset.mem_singleton_self f
    have hc2 : ((triEdges f).erase (baseOf O q)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hfm).2.2.2.1, triEdges_card f]
    obtain ⟨e₁, e₂, hne, heq⟩ := Finset.card_eq_two.mp hc2
    exact ⟨f, hfm, e₁, e₂, hne, heq⟩
  choose fp hfp_mem e1Of e2Of he12 heq12 using hex_e
  symm
  refine Finset.card_bij
    (fun q hq => s(e1Of q hq, e2Of q hq))
    (fun q hq => SimpleGraph.mem_edgeFinset.mpr ⟨he12 q hq, q, hq, fp q hq, hfp_mem q hq,
      by rw [heq12 q hq]; simp, by rw [heq12 q hq]; simp⟩)
    (fun q₁ h1 q₂ h2 heq => by
      have hf12 : fp q₁ h1 = fp q₂ h2 := by
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact undirTri_unique_of_two_edges (he12 q₁ h1)
            (Finset.mem_of_mem_erase (by rw [heq12 q₁ h1]; simp))
            (Finset.mem_of_mem_erase (by rw [heq12 q₁ h1]; simp))
            (Finset.mem_of_mem_erase (by rw [heq12 q₂ h2, ← ha]; simp))
            (Finset.mem_of_mem_erase (by rw [heq12 q₂ h2, ← hb]; simp))
        · exact undirTri_unique_of_two_edges (he12 q₁ h1)
            (Finset.mem_of_mem_erase (by rw [heq12 q₁ h1]; simp))
            (Finset.mem_of_mem_erase (by rw [heq12 q₁ h1]; simp))
            (Finset.mem_of_mem_erase (by rw [heq12 q₂ h2, ← ha]; simp))
            (Finset.mem_of_mem_erase (by rw [heq12 q₂ h2, ← hb]; simp))
      have hb1 := (freePage_isOneRed (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (hfp_mem q₁ h1)).2.1
      have hb2 := (freePage_isOneRed (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (hfp_mem q₂ h2)).2.1
      have hbeq : baseOf O q₁ = baseOf O q₂ := hb1.symm.trans (congrArg (baseOf O) hf12 |>.trans hb2)
      exact owner_unique_of_pairwiseDisjoint hAdm.2.2.2.1.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
        (baseOf_mem_triEdges (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2)
        (hbeq ▸ baseOf_mem_triEdges (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2))
    (fun e he => by
      induction e using Sym2.ind with | h a b =>
      obtain ⟨hab, q, hq, f, hf, ha, hb⟩ := SimpleGraph.mem_edgeFinset.mp he
      have hf_eq : f = fp q hq :=
        Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp hq).2) f hf (fp q hq) (hfp_mem q hq)
      rw [hf_eq, heq12 q hq] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      refine ⟨q, hq, ?_⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab rfl).elim)

/-- Packing-size bound `|A| + |P| ≤ |O|` for any extremal triple `(O, A, P)` (equivalently
`a + p + v₂ ≤ k`, since `K = A ∪ P` is a packing in `G`!). -/
lemma extremal_pack_le_O {G : SimpleGraph V} {O A P : Finset (UndirTri G)}
    (hExt : IsExtremalTriple O A P) :
    A.card + (sourcesOf O P).card + (P \ sourcesOf O P).card ≤ O.card := by
  have hAdm := hExt.1
  have hdisj : Disjoint A P := Finset.disjoint_left.mpr fun t htA htP => by
    obtain ⟨e, he⟩ := triEdges_nonempty t
    exact Finset.disjoint_left.mp (hAdm.2.2.2.2 t htP) he (mem_packEdges.mpr ⟨t, htA, he⟩)
  have hK_pack : IsUndirTriPacking G (allUndirTris G) (A ∪ P) := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact hAdm.2.1.2 t₁ h1 t₂ h2 hne
    · exact ((hAdm.2.2.2.2 t₂ h2).mono_right (fun e he => mem_packEdges.mpr ⟨t₁, h1, he⟩)).symm
    · exact (hAdm.2.2.2.2 t₁ h1).mono_right (fun e he => mem_packEdges.mpr ⟨t₂, h2, he⟩)
    · exact hAdm.2.2.2.1.2 t₁ h1 t₂ h2 hne
  have hle := card_le_nuUndir hK_pack
  rw [← hExt.2.1, Finset.card_union_of_disjoint hdisj] at hle
  have hQsub : sourcesOf O P ⊆ P := Finset.filter_subset _ _
  have hPsplit : (sourcesOf O P).card + (P \ sourcesOf O P).card = P.card := by
    rw [Finset.card_sdiff_of_subset hQsub]
    have := Finset.card_le_card hQsub; omega
  omega

/-- **Lemma 1.2b(1) — Residual Cover (Eq. 1.5):**
For every extremal triple `(O, A, P)` and every vertex cover `U*` of `D₁ = singlePageGraph O A P`,
`tauUndir G (allUndirTris G) ≤ 3*a + 2*p + 3*v₂ + h + |U*|`. -/
theorem k4Free_residual_cover {G : SimpleGraph V} {O A P : Finset (UndirTri G)}
    (hExt : IsExtremalTriple O A P)
    {Ustar : Finset (Sym2 V)}
    (hU_cov : ∀ e ∈ (singlePageGraph O A P).edgeFinset, ∃ v ∈ Ustar, v ∈ e) :
    tauUndir G (allUndirTris G) ≤
      3 * A.card + 2 * (sourcesOf O P).card + 3 * (P \ sourcesOf O P).card +
        (qRep O A P).card + Ustar.card := by
  have hAdm := hExt.1
  let Q := sourcesOf O P
  let P_blue := P \ Q
  let C_res : Finset (Sym2 V) :=
    packEdges A ∪ (packEdges P ∩ packEdges O) ∪ ((qRep O A P).image (baseOf O)) ∪ (Ustar ∩ G.edgeFinset)
  -- Bound `(packEdges P ∩ packEdges O).card ≤ 2 * Q.card + 3 * P_blue.card`:
  have hBP_card : (packEdges P ∩ packEdges O).card = 2 * Q.card + 3 * P_blue.card := by
    have heq : packEdges P ∩ packEdges O = P.biUnion fun t => blueEdgesOf O t := by
      ext e; simp only [Finset.mem_inter, Finset.mem_biUnion, mem_packEdges, blueEdgesOf]
      constructor
      · rintro ⟨⟨t, htP, het⟩, heO⟩; exact ⟨t, htP, het, heO⟩
      · rintro ⟨t, htP, het, heO⟩; exact ⟨⟨t, htP, het⟩, heO⟩
    have hdisj_b : ∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (blueEdgesOf O t₁) (blueEdgesOf O t₂) :=
      fun t₁ h1 t₂ h2 hne => (hAdm.2.2.2.1.2 t₁ h1 t₂ h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [heq, Finset.card_biUnion hdisj_b]
    have hQsub : Q ⊆ P := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hQsub]
    have hsumQ : ∑ t ∈ Q, (blueEdgesOf O t).card = 2 * Q.card := by
      calc _ = ∑ _t ∈ Q, 2 := Finset.sum_congr rfl fun t ht => (Finset.mem_filter.mp ht).2
        _ = 2 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumB : ∑ t ∈ P_blue, (blueEdgesOf O t).card = 3 * P_blue.card := by
      calc _ = ∑ _t ∈ P_blue, 3 := Finset.sum_congr rfl fun t ht => by
            obtain ⟨htP, htnotQ⟩ := Finset.mem_sdiff.mp ht
            rcases in_H_oneRed_or_allBlue hAdm.1 hExt.2.1 hAdm.2.1 hAdm.2.2.1 hExt.2.2.1
              (hAdm.2.2.2.2 t htP) with hor | hab
            · exact (htnotQ (Finset.mem_filter.mpr ⟨htP, hor⟩)).elim
            · exact hab
        _ = 3 * P_blue.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsumQ, hsumB]; omega
  -- Prove `C_res` covers ALL of `allUndirTris G`!
  have hC_cov : IsUndirTriCover G (allUndirTris G) C_res := by
    refine ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset
      (packEdges_subset_edgeFinset A)
      (Finset.inter_subset_left.trans (packEdges_subset_edgeFinset P)))
      (Finset.image_subset_iff.mpr fun q hq =>
        triEdges_subset_edgeFinset q (baseOf_mem_triEdges (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)))
      Finset.inter_subset_right, fun J _ => ?_⟩
    by_contra huncov; push Not at huncov
    have hJ_H : Disjoint (triEdges J) (packEdges A) := Finset.disjoint_left.mpr fun e heJ heA =>
      huncov e (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ heA))) heJ
    have hJ_noBP : Disjoint (triEdges J) (packEdges P ∩ packEdges O) := Finset.disjoint_left.mpr fun e heJ heBP =>
      huncov e (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ heBP))) heJ
    rcases in_H_oneRed_or_allBlue hAdm.1 hExt.2.1 hAdm.2.1 hAdm.2.2.1 hExt.2.2.1 hJ_H with hJ_or | hJ_ab
    · -- `J` is one-red in `H`! Its two blue edges avoid `packEdges (A ∪ P)`!
      have hJ_blue_free : (triEdges J).erase (baseOf O J) ⊆ packEdges O \ packEdges (A ∪ P) := by
        rw [← blueEdgesOf_eq_erase hJ_or]
        intro e he
        obtain ⟨heJ, heO⟩ := Finset.mem_inter.mp he
        refine Finset.mem_sdiff.mpr ⟨heO, fun heK => ?_⟩
        obtain ⟨t, htK, het⟩ := mem_packEdges.mp heK
        rcases Finset.mem_union.mp htK with htA | htP
        · exact Finset.disjoint_left.mp hJ_H heJ (mem_packEdges.mpr ⟨t, htA, het⟩)
        · exact Finset.disjoint_left.mp hJ_noBP heJ (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨t, htP, het⟩, heO⟩)
      -- Does `baseOf O J` meet `packEdges P`?
      by_cases hbP : baseOf O J ∈ packEdges P
      · obtain ⟨q, hqP, hbq⟩ := mem_packEdges.mp hbP
        have hqQ : q ∈ Q := by
          refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
          rcases in_H_oneRed_or_allBlue hAdm.1 hExt.2.1 hAdm.2.1 hAdm.2.2.1 hExt.2.2.1
            (hAdm.2.2.2.2 q hqP) with hor | hab
          · exact hor
          · exfalso
            have hsub : triEdges q ⊆ packEdges O := by
              have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                (by rw [triEdges_card q]; exact le_of_eq hab.symm)
              intro e he; exact (Finset.mem_inter.mp (h1 ▸ he)).2
            exact baseOf_notMem_packEdges hJ_or (hsub hbq)
        have hq_or : IsOneRed O q := (Finset.mem_filter.mp hqQ).2
        have hbq_eq : baseOf O q = baseOf O J := by
          have hm : baseOf O J ∈ redEdgesOf O q := Finset.mem_sdiff.mpr ⟨hbq, baseOf_notMem_packEdges hJ_or⟩
          rw [redEdgesOf_eq_singleton hq_or, Finset.mem_singleton] at hm; exact hm.symm
        have hJq : J ≠ q := fun h => by
          subst h
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by dsimp only [IsOneRed] at hJ_or; dsimp only [blueEdgesOf]; rw [hJ_or]; omega : 0 < (blueEdgesOf O J).card)
          exact Finset.disjoint_left.mp hJ_noBP (Finset.mem_inter.mp he).1
            (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨J, hqP, (Finset.mem_inter.mp he).1⟩, (Finset.mem_inter.mp he).2⟩)
        have hJ_fp : J ∈ freePages O A P q := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hJq, hJ_H, hbq_eq ▸ baseOf_mem_triEdges hJ_or, hbq_eq ▸ hJ_blue_free⟩
        have hfp_pos : 1 ≤ (freePages O A P q).card := Finset.card_pos.mpr ⟨J, hJ_fp⟩
        by_cases hrep : 2 ≤ (freePages O A P q).card
        · exact huncov (baseOf O q) (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqQ, hrep⟩))))
            (hbq_eq ▸ baseOf_mem_triEdges hJ_or)
        · have hsing : q ∈ qSingle O A P := Finset.mem_filter.mpr ⟨hqQ, by omega⟩
          have hc2 : ((triEdges J).erase (baseOf O q)).card = 2 := by
            rw [hbq_eq, Finset.card_erase_of_mem (baseOf_mem_triEdges hJ_or), triEdges_card J]
          obtain ⟨e₁, e₂, he12, heq12⟩ := Finset.card_eq_two.mp hc2
          have hadj : s(e₁, e₂) ∈ (singlePageGraph O A P).edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr ⟨he12, q, hsing, J, hJ_fp,
              by rw [heq12]; simp, by rw [heq12]; simp⟩
          obtain ⟨v, hvU, hv_mem⟩ := hU_cov s(e₁, e₂) hadj
          have hvJ : v ∈ triEdges J := by
            rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
            · exact Finset.mem_of_mem_erase (by rw [heq12]; simp)
            · exact Finset.mem_of_mem_erase (by rw [heq12]; simp)
          exact huncov v (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvU, triEdges_subset_edgeFinset J hvJ⟩)) hvJ
      · -- `J` is completely edge-disjoint from `P` -> `insert J P` has `|Q'| = |Q| + 1`, violating `(E3)`!
        have hJ_disjP : ∀ t ∈ P, Disjoint (triEdges J) (triEdges t) := fun t htP =>
          Finset.disjoint_left.mpr fun e heJ het => by
            by_cases heb : e = baseOf O J
            · exact hbP (heb ▸ mem_packEdges.mpr ⟨t, htP, het⟩)
            · exact (Finset.mem_sdiff.mp (hJ_blue_free (Finset.mem_erase.mpr ⟨heb, heJ⟩))).2
                (mem_packEdges.mpr ⟨t, Finset.mem_union_right _ htP, het⟩)
        have hJ_notP : J ∉ P := fun h => by
          obtain ⟨e, he⟩ := triEdges_nonempty J; exact Finset.disjoint_left.mp (hJ_disjP J h) he he
        have hP'_pack : IsUndirTriPacking G (allUndirTris G) (insert J P) := by
          refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · exact hJ_disjP t₂ h2'
          · exact (hJ_disjP t₁ h1').symm
          · exact hAdm.2.2.2.1.2 t₁ h1' t₂ h2' hne
        have hadm' : IsAdmTriple O A (insert J P) :=
          ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hP'_pack, fun t ht => by
            rcases Finset.mem_insert.mp ht with rfl | ht; exact hJ_H; exact hAdm.2.2.2.2 t ht⟩
        have hQ'_card : (sourcesOf O (insert J P)).card = Q.card + 1 := by
          dsimp only [sourcesOf]
          rw [Finset.filter_insert]; simp only [hJ_or, ↓reduceIte]
          exact Finset.card_insert_of_notMem fun h => hJ_notP (Finset.mem_filter.mp h).1
        have hle := hExt.2.2.2.1 O A (insert J P) hadm' rfl rfl
        dsimp only [Q] at hQ'_card; rw [hQ'_card] at hle; omega
    · -- `J` is all-blue in `H`, hence `triEdges J ⊆ packEdges O`, so `J` avoids `P` -> `insert J P` violates `(E4)`!
      have hJ_subO : triEdges J ⊆ packEdges O := by
        have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [triEdges_card J]; exact le_of_eq hJ_ab.symm)
        intro e he; exact (Finset.mem_inter.mp (h1 ▸ he)).2
      have hJ_disjP : ∀ t ∈ P, Disjoint (triEdges J) (triEdges t) := fun t htP =>
        Finset.disjoint_left.mpr fun e heJ het =>
          Finset.disjoint_left.mp hJ_noBP heJ (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨t, htP, het⟩, hJ_subO heJ⟩)
      have hJ_notP : J ∉ P := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty J; exact Finset.disjoint_left.mp (hJ_disjP J h) he he
      have hP'_pack : IsUndirTriPacking G (allUndirTris G) (insert J P) := by
        refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact (hne rfl).elim
        · exact hJ_disjP t₂ h2'
        · exact (hJ_disjP t₁ h1').symm
        · exact hAdm.2.2.2.1.2 t₁ h1' t₂ h2' hne
      have hadm' : IsAdmTriple O A (insert J P) :=
        ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hP'_pack, fun t ht => by
          rcases Finset.mem_insert.mp ht with rfl | ht; exact hJ_H; exact hAdm.2.2.2.2 t ht⟩
      have hJ_not_or : ¬ IsOneRed O J := by dsimp only [IsOneRed, IsAllBlue] at hJ_ab ⊢; omega
      have hQ'_eq : sourcesOf O (insert J P) = Q := by
        dsimp only [sourcesOf, Q]; rw [Finset.filter_insert]; simp only [hJ_not_or, ↓reduceIte]
      have hle := hExt.2.2.2.2 (insert J P) hadm' (congrArg Finset.card hQ'_eq)
      rw [Finset.card_insert_of_notMem hJ_notP] at hle; omega
  -- Bound `C_res.card`:
  have hC_card : C_res.card ≤ 3 * A.card + 2 * Q.card + 3 * P_blue.card + (qRep O A P).card + Ustar.card := by
    have hA_c : (packEdges A).card = 3 * A.card := packEdges_card_of_packing hAdm.2.1
    have hrep_c : ((qRep O A P).image (baseOf O)).card ≤ (qRep O A P).card := Finset.card_image_le
    have hU_c : (Ustar ∩ G.edgeFinset).card ≤ Ustar.card := Finset.card_le_card Finset.inter_subset_left
    dsimp only [C_res]
    calc _ ≤ (packEdges A ∪ (packEdges P ∩ packEdges O) ∪ (qRep O A P).image (baseOf O)).card +
            (Ustar ∩ G.edgeFinset).card := Finset.card_union_le _ _
      _ ≤ (packEdges A ∪ (packEdges P ∩ packEdges O)).card +
            ((qRep O A P).image (baseOf O)).card + (Ustar ∩ G.edgeFinset).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (packEdges A).card + (packEdges P ∩ packEdges O).card +
            ((qRep O A P).image (baseOf O)).card + (Ustar ∩ G.edgeFinset).card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ _ := by omega
  exact (tauUndir_le_card hC_cov).trans hC_card

/-- **Key `K₄`-Free Free-Page Collision Theorem:**
Let `q₁ ≠ q₂ ∈ Q` be two distinct sources (`q₁ = {a₁, b₁, z₁}` with gate `g₁ = s(a₁, z₁)`,
`q₂ = {a₂, b₂, z₂}` with gate `g₂ = s(a₂, z₂)`) such that `g₁` and `g₂` are TWO DISTINCT EDGES
of a common triangle `J` (`g₁, g₂ ∈ triEdges J`). Let `f₁ = {a₁, b₁, y₁}` be a free page of `q₁`
and `f₂ = {a₂, b₂, y₂}` be a free page of `q₂`. Then:
1. `Disjoint (triEdges J) (triEdges f₁)` ALWAYS (whenever `baseOf O q₁ ∉ triEdges J`), and
2. `¬ Disjoint (triEdges f₁) (triEdges f₂)` implies **`a₁ = a₂ ∧ y₁ = y₂`** (ONLY common-tail
   collisions exist — ZERO head-to-tail and ZERO common-head collisions on `K₄`-free graphs!). -/
lemma k4Free_freePage_disj_J_and_collision {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hAdm : IsAdmTriple O A P)
    {q₁ q₂ : UndirTri G} (hq1 : q₁ ∈ sourcesOf O P) (hq2 : q₂ ∈ sourcesOf O P) (hq12 : q₁ ≠ q₂)
    {a₁ b₁ z₁ a₂ b₂ z₂ : V}
    (ha1b1 : a₁ ≠ b₁) (ha1z1 : a₁ ≠ z₁) (hb1z1 : b₁ ≠ z₁)
    (ha2b2 : a₂ ≠ b₂) (ha2z2 : a₂ ≠ z₂) (hb2z2 : b₂ ≠ z₂)
    (hb1_eq : baseOf O q₁ = s(a₁, b₁)) (hq1v : q₁.1 = {a₁, b₁, z₁})
    (hb2_eq : baseOf O q₂ = s(a₂, b₂)) (hq2v : q₂.1 = {a₂, b₂, z₂})
    {J : UndirTri G} (hg1J : s(a₁, z₁) ∈ triEdges J) (hg2J : s(a₂, z₂) ∈ triEdges J)
    (hnb1J : s(a₁, b₁) ∉ triEdges J)
    {f₁ f₂ : UndirTri G} (hf1 : f₁ ∈ freePages O A P q₁) (hf2 : f₂ ∈ freePages O A P q₂)
    {y₁ y₂ : V} (hf1v : f₁.1 = {a₁, b₁, y₁}) (hf2v : f₂.1 = {a₂, b₂, y₂}) :
    Disjoint (triEdges J) (triEdges f₁) ∧
    (¬ Disjoint (triEdges f₁) (triEdges f₂) → a₁ = a₂ ∧ y₁ = y₂) := by
  have hq1P : q₁ ∈ P := (Finset.mem_filter.mp hq1).1
  have hq2P : q₂ ∈ P := (Finset.mem_filter.mp hq2).1
  have hq1_or : IsOneRed O q₁ := (Finset.mem_filter.mp hq1).2
  have hq2_or : IsOneRed O q₂ := (Finset.mem_filter.mp hq2).2
  have hq1_disj_q2 : Disjoint (triEdges q₁) (triEdges q₂) := hAdm.2.2.2.1.2 q₁ hq1P q₂ hq2P hq12
  have hf1_ne : f₁ ≠ q₁ := (Finset.mem_filter.mp hf1).2.1
  have hf2_ne : f₂ ≠ q₂ := (Finset.mem_filter.mp hf2).2.1
  have hy1z1 : y₁ ≠ z₁ := fun h => hf1_ne (Subtype.ext (by rw [hf1v, hq1v, h]))
  have hy2z2 : y₂ ≠ z₂ := fun h => hf2_ne (Subtype.ext (by rw [hf2v, hq2v, h]))
  have ha1y1 : a₁ ≠ y₁ := fun h => by
    have hc := f₁.2.1
    have h2 : ({y₁, b₁, y₁} : Finset V) = {b₁, y₁} := Finset.insert_eq_of_mem (by simp)
    rw [hf1v, h, h2] at hc; have hle := Finset.card_insert_le b₁ ({y₁} : Finset V); rw [Finset.card_singleton] at hle; omega
  have hb1y1 : b₁ ≠ y₁ := fun h => by
    have hc := f₁.2.1
    have h2 : ({a₁, y₁, y₁} : Finset V) = {a₁, y₁} := by rw [Finset.insert_comm a₁ y₁, Finset.insert_eq_of_mem (by simp), Finset.pair_comm]
    rw [hf1v, h, h2] at hc; have hle := Finset.card_insert_le a₁ ({y₁} : Finset V); rw [Finset.card_singleton] at hle; omega
  have ha2y2 : a₂ ≠ y₂ := fun h => by
    have hc := f₂.2.1
    have h2 : ({y₂, b₂, y₂} : Finset V) = {b₂, y₂} := Finset.insert_eq_of_mem (by simp)
    rw [hf2v, h, h2] at hc; have hle := Finset.card_insert_le b₂ ({y₂} : Finset V); rw [Finset.card_singleton] at hle; omega
  have hb2y2 : b₂ ≠ y₂ := fun h => by
    have hc := f₂.2.1
    have h2 : ({a₂, y₂, y₂} : Finset V) = {a₂, y₂} := by rw [Finset.insert_comm a₂ y₂, Finset.insert_eq_of_mem (by simp), Finset.pair_comm]
    rw [hf2v, h, h2] at hc; have hle := Finset.card_insert_le a₂ ({y₂} : Finset V); rw [Finset.card_singleton] at hle; omega
  have hno_z1y1 : ¬ G.Adj z₁ y₁ := k4Free_opposite_edge_absent hk4 ha1b1 ha1z1 hb1z1 ha1y1 hb1y1 hy1z1.symm hq1v hf1v
  have hno_z2y2 : ¬ G.Adj z₂ y₂ := k4Free_opposite_edge_absent hk4 ha2b2 ha2z2 hb2z2 ha2y2 hb2y2 hy2z2.symm hq2v hf2v
  have hf1e := triEdges_eq_of_verts ha1b1 ha1y1 hb1y1 hf1v
  have hf2e := triEdges_eq_of_verts ha2b2 ha2y2 hb2y2 hf2v
  have hq1e := triEdges_eq_of_verts ha1b1 ha1z1 hb1z1 hq1v
  have hq2e := triEdges_eq_of_verts ha2b2 ha2z2 hb2z2 hq2v
  -- Part 1: `Disjoint (triEdges J) (triEdges f₁)`.
  have hJ_disj_f1 : Disjoint (triEdges J) (triEdges f₁) := by
    rw [Finset.disjoint_left]; intro e heJ hef1
    rw [hf1e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hef1
    rcases hef1 with rfl | rfl | rfl
    · exact hnb1J heJ
    · -- `s(b₁, y₁) ∈ triEdges J` AND `s(a₁, z₁) ∈ triEdges J`: 4 distinct vertices in `J`!
      have hsub : ({a₁, z₁, b₁, y₁} : Finset V) ⊆ J.1 := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact (mem_triEdges_iff.mp hg1J).2.1
        · exact (mem_triEdges_iff.mp hg1J).2.2
        · exact (mem_triEdges_iff.mp heJ).2.1
        · exact (mem_triEdges_iff.mp heJ).2.2
      have hc4 : ({a₁, z₁, b₁, y₁} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [ha1z1, ha1b1, ha1y1]),
          Finset.card_insert_of_notMem (by simp [hb1z1.symm, hy1z1.symm]), Finset.card_pair hb1y1]
      have hle := Finset.card_le_card hsub; rw [hc4, J.2.1] at hle; omega
    · -- `s(a₁, y₁) ∈ triEdges J` AND `s(a₁, z₁) ∈ triEdges J` -> `z₁, y₁ ∈ J.1` -> `G.Adj z₁ y₁`!
      exact hno_z1y1 (J.2.2 z₁ (mem_triEdges_iff.mp hg1J).2.2 y₁ (mem_triEdges_iff.mp heJ).2.2 hy1z1.symm)
  refine ⟨hJ_disj_f1, fun hcoll => ?_⟩
  -- Part 2: Suppose `f₁` and `f₂` share an edge `e`!
  obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hcoll
  -- Neither `s(a₁, b₁)` nor `s(a₂, b₂)` can be `e` (bases are RED, blue sides are BLUE, and bases are distinct!).
  have hblue1 := (freePage_isOneRed hq1_or hf1).2.2
  have hblue2 := (freePage_isOneRed hq2_or hf2).2.2
  have hne_b1 : e ≠ s(a₁, b₁) := fun h => by
    subst h
    have he_notO : s(a₁, b₁) ∉ packEdges O := hb1_eq ▸ baseOf_notMem_packEdges hq1_or
    have he_r2 : s(a₁, b₁) ∈ redEdgesOf O f₂ := Finset.mem_sdiff.mpr ⟨he2, he_notO⟩
    have hf2_or := (freePage_isOneRed hq2_or hf2).1
    have hf2_b := (freePage_isOneRed hq2_or hf2).2.1
    rw [redEdgesOf_eq_singleton hf2_or, hf2_b, hb2_eq, Finset.mem_singleton] at he_r2
    have h1m : s(a₁, b₁) ∈ triEdges q₁ := by rw [hq1e]; simp
    exact Finset.disjoint_left.mp hq1_disj_q2 h1m (by rw [he_r2, hq2e]; simp)
  have hne_b2 : e ≠ s(a₂, b₂) := fun h => by
    subst h
    have he_notO : s(a₂, b₂) ∉ packEdges O := hb2_eq ▸ baseOf_notMem_packEdges hq2_or
    have he_r1 : s(a₂, b₂) ∈ redEdgesOf O f₁ := Finset.mem_sdiff.mpr ⟨he1, he_notO⟩
    have hf1_or := (freePage_isOneRed hq1_or hf1).1
    have hf1_b := (freePage_isOneRed hq1_or hf1).2.1
    rw [redEdgesOf_eq_singleton hf1_or, hf1_b, hb1_eq, Finset.mem_singleton] at he_r1
    have h2m : s(a₂, b₂) ∈ triEdges q₂ := by rw [hq2e]; simp
    exact Finset.disjoint_left.mp hq1_disj_q2 (by rw [he_r1, hq1e]; simp) h2m
  -- So `e ∈ {s(b₁, y₁), s(a₁, y₁)} ∩ {s(b₂, y₂), s(a₂, y₂)}`!
  rw [hf1e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he1
  rw [hf2e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he2
  have he1' : e = s(b₁, y₁) ∨ e = s(a₁, y₁) := by
    rcases he1 with h | h | h
    · exact (hne_b1 h).elim
    · exact Or.inl h
    · exact Or.inr h
  have he2' : e = s(b₂, y₂) ∨ e = s(a₂, y₂) := by
    rcases he2 with h | h | h
    · exact (hne_b2 h).elim
    · exact Or.inl h
    · exact Or.inr h
  -- Note `e` is BLUE (`e ∈ packEdges O \ packEdges (A ∪ P)`), so `e ∉ triEdges q₁` and `e ∉ triEdges q₂`!
  have he_blue : e ∈ packEdges O := by
    have hmem : e ∈ (triEdges f₁).erase (baseOf O q₁) :=
      Finset.mem_erase.mpr ⟨hb1_eq ▸ hne_b1, by rcases he1' with rfl | rfl <;> rw [hf1e] <;> simp⟩
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hf1).2.2.2.2 hmem)).1
  have he_not_K : e ∉ packEdges (A ∪ P) := by
    have hmem : e ∈ (triEdges f₁).erase (baseOf O q₁) :=
      Finset.mem_erase.mpr ⟨hb1_eq ▸ hne_b1, by rcases he1' with rfl | rfl <;> rw [hf1e] <;> simp⟩
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hf1).2.2.2.2 hmem)).2
  -- Also `g₁ = s(a₁, z₁)` and `g₂ = s(a₂, z₂)` are TWO DISTINCT edges of `J`, so `{a₁, z₁} ∩ {a₂, z₂} ≠ ∅`!
  have hg12_ne : s(a₁, z₁) ≠ s(a₂, z₂) := fun h => by
    have h1m : s(a₁, z₁) ∈ triEdges q₁ := by rw [hq1e]; simp
    exact Finset.disjoint_left.mp hq1_disj_q2 h1m (by rw [h, hq2e]; simp)
  have hshare : a₁ = a₂ ∨ a₁ = z₂ ∨ z₁ = a₂ ∨ z₁ = z₂ := by
    by_contra hno; push Not at hno
    have hsub : ({a₁, z₁, a₂, z₂} : Finset V) ⊆ J.1 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact (mem_triEdges_iff.mp hg1J).2.1
      · exact (mem_triEdges_iff.mp hg1J).2.2
      · exact (mem_triEdges_iff.mp hg2J).2.1
      · exact (mem_triEdges_iff.mp hg2J).2.2
    have hc4 : ({a₁, z₁, a₂, z₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [ha1z1, hno.1, hno.2.1]),
        Finset.card_insert_of_notMem (by simp [hno.2.2.1, hno.2.2.2]), Finset.card_pair ha2z2]
    have hle := Finset.card_le_card hsub; rw [hc4, J.2.1] at hle; omega
  -- Helper: `s(x, z₁) ∈ triEdges q₁` for `x ∈ {a₁, b₁}`, and `s(x, z₂) ∈ triEdges q₂` for `x ∈ {a₂, b₂}`.
  -- Dispatch on the 4 cases of `hshare`!
  rcases hshare with haa | haz | hza | hzz
  · -- Case 1: `a₁ = a₂`!
    subst haa
    refine ⟨rfl, ?_⟩
    rcases he1' with rfl | rfl <;> rcases he2' with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (Finset.disjoint_left.mp hq1_disj_q2
          (mem_triEdges_iff.mpr ⟨ha1b1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩)
          (mem_triEdges_iff.mpr ⟨ha1b1, by rw [hq2v]; simp, by rw [hq2v, h1]; simp⟩)).elim
      · exfalso
        have hred : s(a₁, b₁) ∉ packEdges O := hb1_eq ▸ baseOf_notMem_packEdges hq1_or
        have hmem_f2 : s(a₁, b₁) ∈ (triEdges f₂).erase (baseOf O q₂) := by
          refine Finset.mem_erase.mpr ⟨?_, mem_triEdges_iff.mpr ⟨ha1b1, by rw [hf2v]; simp, by rw [hf2v, h1]; simp⟩⟩
          intro hEq; rw [hb2_eq] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hb2y2 (h'.symm.trans h1)
          · exact ha2b2 h'
        exact hred (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hf2).2.2.2.2 hmem_f2)).1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (ha1b1 h1.symm).elim
      · exact (ha1y1 h2.symm).elim
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (ha2b2 h1).elim
      · exact (ha2y2 h1).elim
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact (ha1y1 h2.symm).elim
  · -- Case 2: `a₁ = z₂` -> IMPOSSIBLE! (`G.Adj a₂ z₁` from `J = {z₂, z₁, a₂}`!)
    subst haz; exfalso
    have ha2z1_adj : G.Adj a₂ z₁ := by
      have ha2z1_ne : a₂ ≠ z₁ := fun h => by
        subst h; exact hg12_ne Sym2.eq_swap
      exact J.2.2 a₂ (mem_triEdges_iff.mp hg2J).2.1 z₁ (mem_triEdges_iff.mp hg1J).2.2 ha2z1_ne
    rcases he1' with rfl | rfl <;> rcases he2' with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Finset.disjoint_left.mp hq1_disj_q2
          (mem_triEdges_iff.mpr ⟨hb2z2, by rw [hq1v, h1]; simp, by rw [hq1v]; simp⟩)
          (mem_triEdges_iff.mpr ⟨hb2z2, by rw [hq2v]; simp, by rw [hq2v]; simp⟩)
      · exact hno_z2y2 (q₁.2.2 a₁ (by rw [hq1v]; simp) y₂ (by rw [hq1v, ← h1]; simp) hy2z2.symm)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hq1_disj_q2
          (mem_triEdges_iff.mpr ⟨ha2z2, by rw [hq1v, h1]; simp, by rw [hq1v]; simp⟩)
          (mem_triEdges_iff.mpr ⟨ha2z2, by rw [hq2v]; simp, by rw [hq2v]; simp⟩)
      · exact hno_z1y1 (h2 ▸ ha2z1_adj.symm)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hb2z2 h1.symm
      · exact hy2z2 h1.symm
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha2z2 h1.symm
      · exact hy2z2 h1.symm
  · -- Case 3: `z₁ = a₂` -> symmetric to Case 2, IMPOSSIBLE! (`G.Adj a₁ z₂` from `J = {a₁, a₂, z₂}`!)
    subst hza; exfalso
    have ha1z2_adj : G.Adj a₁ z₂ := by
      have ha1z2_ne : a₁ ≠ z₂ := fun h => by
        subst h; exact hg12_ne Sym2.eq_swap
      exact J.2.2 a₁ (mem_triEdges_iff.mp hg1J).2.1 z₂ (mem_triEdges_iff.mp hg2J).2.2 ha1z2_ne
    rcases he1' with rfl | rfl <;> rcases he2' with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hq1_disj_q2
          (mem_triEdges_iff.mpr ⟨hb1z1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩)
          (mem_triEdges_iff.mpr ⟨hb1z1, by rw [hq2v, h1]; simp, by rw [hq2v]; simp⟩)
      · exact hno_z1y1 (q₂.2.2 z₁ (by rw [hq2v]; simp) y₁ (by rw [hq2v, h2]; simp) hy1z1.symm)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hb1z1 h1
      · exact hy1z1 h2
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Finset.disjoint_left.mp hq1_disj_q2
          (mem_triEdges_iff.mpr ⟨ha1z1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩)
          (mem_triEdges_iff.mpr ⟨ha1z1, by rw [hq2v, h1]; simp, by rw [hq2v]; simp⟩)
      · exact hno_z2y2 (h1 ▸ ha1z2_adj.symm)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ha1z1 h1
      · exact hy1z1 h2
  · -- Case 4: `z₁ = z₂` (Common head!) -> IMPOSSIBLE!
    subst hzz; exfalso
    rcases he1' with rfl | rfl <;> rcases he2' with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hq1_disj_q2
          (mem_triEdges_iff.mpr ⟨hb1z1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩)
          (mem_triEdges_iff.mpr ⟨hb1z1, by rw [hq2v, h1]; simp, by rw [hq2v]; simp⟩)
      · exact hno_z1y1 (q₂.2.2 z₁ (by rw [hq2v]; simp) y₁ (by rw [hq2v, h2]; simp) hy1z1.symm)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hq1_disj_q2
          (mem_triEdges_iff.mpr ⟨hb1z1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩)
          (mem_triEdges_iff.mpr ⟨hb1z1, by rw [hq2v, h1]; simp, by rw [hq2v]; simp⟩)
      · exact hno_z1y1 (q₂.2.2 z₁ (by rw [hq2v]; simp) y₁ (by rw [hq2v, h2]; simp) hy1z1.symm)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hq1_disj_q2
          (mem_triEdges_iff.mpr ⟨ha1z1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩)
          (mem_triEdges_iff.mpr ⟨ha1z1, by rw [hq2v, h1]; simp, by rw [hq2v]; simp⟩)
      · exact hno_z1y1 (q₂.2.2 z₁ (by rw [hq2v]; simp) y₁ (by rw [hq2v, h2]; simp) hy1z1.symm)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hg12_ne (by rw [h1])
      · exact hno_z1y1 (q₂.2.2 z₁ (by rw [hq2v]; simp) y₁ (by rw [hq2v, h2]; simp) hy1z1.symm)

/-- **Lemma 1.2b(3) — Maximum-Matching Page-Replacement Cover (Eq. 1.7):**
For every finite `K₄`-free simple graph `G` and extremal triple `(O, A, P)`,
`tauUndir G (allUndirTris G) + 2 * (qRep O A P).card + 2 * matchingNumber (singlePageGraph O A P) ≤
  3 * A.card + 3 * (sourcesOf O P).card + 3 * (P \ sourcesOf O P).card`. -/
theorem k4Free_maxMatching_page_cover {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P) :
    tauUndir G (allUndirTris G) + 2 * (qRep O A P).card +
        2 * matchingNumber (singlePageGraph O A P) ≤
      3 * A.card + 3 * (sourcesOf O P).card + 3 * (P \ sourcesOf O P).card := by
  have hAdm := hExt.1
  let Q := sourcesOf O P
  let D1 := singlePageGraph O A P
  -- Pick a maximum matching `M₁` of `D₁` (`|M₁| = matchingNumber D1`) and its corresponding single sources `S₁ ⊆ qSingle`.
  have hMne : (D1.edgeFinset.powerset.filter (IsMatching D1)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), IsMatching.empty D1⟩⟩
  obtain ⟨M1, hM1_mem, hM1_max⟩ := Finset.exists_mem_eq_sup _ hMne Finset.card
  have hM1 : IsMatching D1 M1 := (Finset.mem_filter.mp hM1_mem).2
  have hM1_card : M1.card = matchingNumber D1 := hM1_max.symm
  -- Map each edge `e ∈ M1` to its unique `q ∈ qSingle O A P`!
  have hex_qM : ∀ e ∈ M1, ∃ q ∈ qSingle O A P, ∃ f ∈ freePages O A P q,
      ∀ x ∈ e, x ∈ (triEdges f).erase (baseOf O q) := fun e he => by
    induction e using Sym2.ind with | h e₁ e₂ =>
    obtain ⟨_, q, hq, f, hf, h1, h2⟩ := SimpleGraph.mem_edgeFinset.mp (hM1.1 he)
    exact ⟨q, hq, f, hf, fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
  choose qOfM hqOfM_sing fOfM hfOfM_fp hqOfM_inc using hex_qM
  let S1 : Finset (UndirTri G) := M1.attach.image fun e => qOfM e.1 e.2
  have hS1_sub : S1 ⊆ qSingle O A P := Finset.image_subset_iff.mpr fun e _ => hqOfM_sing e.1 e.2
  have hS1_card : S1.card = M1.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro e₁ _ e₂ _ heq
    dsimp only at heq
    have hq1 := hqOfM_sing e₁.1 e₁.2
    have hfeq : fOfM e₁.1 e₁.2 = fOfM e₂.1 e₂.2 :=
      Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp hq1).2) _ (hfOfM_fp e₁.1 e₁.2) _ (heq ▸ hfOfM_fp e₂.1 e₂.2)
    have h1 := hqOfM_inc e₁.1 e₁.2
    have h2 := hqOfM_inc e₂.1 e₂.2
    rw [← hfeq, ← heq] at h2
    have hc2 : ((triEdges (fOfM e₁.1 e₁.2)).erase (baseOf O (qOfM e₁.1 e₁.2))).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (hfOfM_fp e₁.1 e₁.2)).2.2.2.1, triEdges_card]
    obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hc2
    apply Subtype.ext
    rcases e₁ with ⟨e₁, he1M⟩; rcases e₂ with ⟨e₂, he2M⟩
    induction e₁ using Sym2.ind with | h a₁ b₁ =>
    induction e₂ using Sym2.ind with | h a₂ b₂ =>
    have hab1 : a₁ ≠ b₁ := D1.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hM1.1 he1M))
    have hab2 : a₂ ≠ b₂ := D1.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hM1.1 he2M))
    have ha1 := h1 a₁ (Sym2.mem_mk_left _ _); have hb1 := h1 b₁ (Sym2.mem_mk_right _ _)
    have ha2 := h2 a₂ (Sym2.mem_mk_left _ _); have hb2 := h2 b₂ (Sym2.mem_mk_right _ _)
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at ha1 hb1 ha2 hb2
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
    all_goals first | exact (hab1 rfl).elim | exact (hab2 rfl).elim | rfl | exact Sym2.eq_swap
  -- Key property of `S1`: free pages of distinct `q₁ ≠ q₂ ∈ S1` are PAIRWISE EDGE-DISJOINT!
  have hS1_fp_disj : ∀ q₁ ∈ S1, ∀ q₂ ∈ S1, q₁ ≠ q₂ →
      ∀ f₁ ∈ freePages O A P q₁, ∀ f₂ ∈ freePages O A P q₂, Disjoint (triEdges f₁) (triEdges f₂) := by
    intro q₁ hq1 q₂ hq2 hq12 f₁ hf1 f₂ hf2
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hq2
    have he12 : e₁.1 ≠ e₂.1 := fun h => hq12 (by have : e₁ = e₂ := Subtype.ext h; subst this; rfl)
    have hf1_eq : f₁ = fOfM e₁.1 e₁.2 :=
      Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (hqOfM_sing e₁.1 e₁.2)).2) _ hf1 _ (hfOfM_fp e₁.1 e₁.2)
    have hf2_eq : f₂ = fOfM e₂.1 e₂.2 :=
      Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (hqOfM_sing e₂.1 e₂.2)).2) _ hf2 _ (hfOfM_fp e₂.1 e₂.2)
    subst hf1_eq; subst hf2_eq
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hq1_or : IsOneRed O (qOfM e₁.1 e₁.2) := (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfM_sing e₁.1 e₁.2)).1).2
    have hq2_or : IsOneRed O (qOfM e₂.1 e₂.2) := (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfM_sing e₂.1 e₂.2)).1).2
    have hne_b1 : x ≠ baseOf O (qOfM e₁.1 e₁.2) := fun h => by
      subst h
      have hnotO := baseOf_notMem_packEdges hq1_or
      have hm : baseOf O (qOfM e₁.1 e₁.2) ∈ redEdgesOf O (fOfM e₂.1 e₂.2) := Finset.mem_sdiff.mpr ⟨hx2, hnotO⟩
      have hf2p := freePage_isOneRed hq2_or (hfOfM_fp e₂.1 e₂.2)
      rw [redEdgesOf_eq_singleton hf2p.1, hf2p.2.1, Finset.mem_singleton] at hm
      exact hq12 (owner_unique_of_pairwiseDisjoint hAdm.2.2.2.1.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfM_sing e₁.1 e₁.2)).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfM_sing e₂.1 e₂.2)).1).1
        (baseOf_mem_triEdges hq1_or) (hm ▸ baseOf_mem_triEdges hq2_or))
    have hne_b2 : x ≠ baseOf O (qOfM e₂.1 e₂.2) := fun h => by
      subst h
      have hnotO := baseOf_notMem_packEdges hq2_or
      have hm : baseOf O (qOfM e₂.1 e₂.2) ∈ redEdgesOf O (fOfM e₁.1 e₁.2) := Finset.mem_sdiff.mpr ⟨hx1, hnotO⟩
      have hf1p := freePage_isOneRed hq1_or (hfOfM_fp e₁.1 e₁.2)
      rw [redEdgesOf_eq_singleton hf1p.1, hf1p.2.1, Finset.mem_singleton] at hm
      exact hq12 (owner_unique_of_pairwiseDisjoint hAdm.2.2.2.1.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfM_sing e₁.1 e₁.2)).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfM_sing e₂.1 e₂.2)).1).1
        (hm ▸ baseOf_mem_triEdges hq1_or) (baseOf_mem_triEdges hq2_or))
    -- Then `x ∈ e₁.1` AND `x ∈ e₂.1` (since `e₁.1` consists of the 2 elements of `(triEdges fOfM e₁).erase base`)!
    have hmem_e : ∀ (e : {e // e ∈ M1}) (z : Sym2 V),
        z ∈ (triEdges (fOfM e.1 e.2)).erase (baseOf O (qOfM e.1 e.2)) → z ∈ e.1 := by
      intro e z hz
      rcases e with ⟨e0, he0⟩
      induction e0 using Sym2.ind with | h u v =>
      have huv : u ≠ v := D1.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hM1.1 he0))
      have hc2 : ((triEdges (fOfM s(u, v) he0)).erase (baseOf O (qOfM s(u, v) he0))).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (hfOfM_fp s(u, v) he0)).2.2.2.1, triEdges_card]
      have hsub : ({u, v} : Finset (Sym2 V)) ⊆ (triEdges (fOfM s(u, v) he0)).erase (baseOf O (qOfM s(u, v) he0)) :=
        Finset.insert_subset (hqOfM_inc s(u, v) he0 u (Sym2.mem_mk_left _ _))
          (Finset.singleton_subset_iff.mpr (hqOfM_inc s(u, v) he0 v (Sym2.mem_mk_right _ _)))
      have heq : ({u, v} : Finset (Sym2 V)) = (triEdges (fOfM s(u, v) he0)).erase (baseOf O (qOfM s(u, v) he0)) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hc2, Finset.card_pair huv])
      rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> [exact Sym2.mem_mk_left _ _; exact Sym2.mem_mk_right _ _]
    exact he12 (hM1.edge_unique e₁.2 e₂.2
      (hmem_e e₁ x (Finset.mem_erase.mpr ⟨hne_b1, hx1⟩))
      (hmem_e e₂ x (Finset.mem_erase.mpr ⟨hne_b2, hx2⟩)))
  -- Define `Om := S1 ∪ qRep O A P` (omitted-gate sources) and `C_page := packEdges (A ∪ P) \ Om.biUnion (blueEdgesOf O)`!
  let Om : Finset (UndirTri G) := S1 ∪ qRep O A P
  have hS1_disj_rep : Disjoint S1 (qRep O A P) := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp (hS1_sub h1)).2; have := (Finset.mem_filter.mp h2).2; omega
  have hOm_sub_Q : Om ⊆ Q := Finset.union_subset
    (hS1_sub.trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have hOm_sub_P : Om ⊆ P := hOm_sub_Q.trans (Finset.filter_subset _ _)
  let omGates : Finset (Sym2 V) := Om.biUnion (blueEdgesOf O)
  let C_page : Finset (Sym2 V) := packEdges (A ∪ P) \ omGates
  -- Check `C_page.card = 3 * A.card + 3 * P.card - 2 * Om.card`!
  have hAP_disj : Disjoint A P := Finset.disjoint_left.mpr fun t htA htP => by
    obtain ⟨e, he⟩ := triEdges_nonempty t
    exact Finset.disjoint_left.mp (hAdm.2.2.2.2 t htP) he (mem_packEdges.mpr ⟨t, htA, he⟩)
  have hK_edges_card : (packEdges (A ∪ P)).card = 3 * A.card + 3 * P.card := by
    have hdisj : ∀ t₁ ∈ A ∪ P, ∀ t₂ ∈ A ∪ P, t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂) := by
      intro t₁ h1 t₂ h2 hne
      rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
      · exact hAdm.2.1.2 t₁ h1 t₂ h2 hne
      · exact ((hAdm.2.2.2.2 t₂ h2).mono_right (fun e he => mem_packEdges.mpr ⟨t₁, h1, he⟩)).symm
      · exact (hAdm.2.2.2.2 t₁ h1).mono_right (fun e he => mem_packEdges.mpr ⟨t₂, h2, he⟩)
      · exact hAdm.2.2.2.1.2 t₁ h1 t₂ h2 hne
    rw [packEdges_card_of_pairwiseDisjoint hdisj, Finset.card_union_of_disjoint hAP_disj]; ring
  have homGates_sub : omGates ⊆ packEdges (A ∪ P) :=
    Finset.biUnion_subset.mpr fun q hq e he =>
      mem_packEdges.mpr ⟨q, Finset.mem_union_right _ (hOm_sub_P hq), (Finset.mem_inter.mp he).1⟩
  have homGates_card : omGates.card = 2 * Om.card := by
    dsimp only [omGates]
    have hdisj_b : ∀ q₁ ∈ Om, ∀ q₂ ∈ Om, q₁ ≠ q₂ → Disjoint (blueEdgesOf O q₁) (blueEdgesOf O q₂) :=
      fun q₁ h1 q₂ h2 hne => (hAdm.2.2.2.1.2 q₁ (hOm_sub_P h1) q₂ (hOm_sub_P h2) hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [Finset.card_biUnion hdisj_b]
    calc ∑ q ∈ Om, (blueEdgesOf O q).card = ∑ _q ∈ Om, 2 :=
          Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp (hOm_sub_Q hq)).2
      _ = 2 * Om.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hC_card : C_page.card = 3 * A.card + 3 * P.card - 2 * Om.card := by
    dsimp only [C_page]; rw [Finset.card_sdiff_of_subset homGates_sub, hK_edges_card, homGates_card]
  -- Prove `C_page` covers ALL of `allUndirTris G`!
  have hC_cov : IsUndirTriCover G (allUndirTris G) C_page := by
    refine ⟨Finset.sdiff_subset.trans (packEdges_subset_edgeFinset _), fun J _ => ?_⟩
    by_contra huncov; push Not at huncov
    -- `packEdges A ⊆ C_page` (because `omGates ⊆ packEdges P` is disjoint from `packEdges A`!), so `J ∈ H`!
    have hA_sub_C : packEdges A ⊆ C_page := fun e heA => Finset.mem_sdiff.mpr
      ⟨mem_packEdges.mpr (by obtain ⟨α, hα, he⟩ := mem_packEdges.mp heA; exact ⟨α, Finset.mem_union_left _ hα, he⟩),
       fun heG => by
         obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.mp heG
         exact Finset.disjoint_left.mp (hAdm.2.2.2.2 q (hOm_sub_P hq)) (Finset.mem_inter.mp heq).1 heA⟩
    have hJ_H : Disjoint (triEdges J) (packEdges A) := Finset.disjoint_left.mpr fun e heJ heA =>
      huncov e (hA_sub_C heA) heJ
    -- Let `MJ := {q ∈ P | ¬ Disjoint (triEdges J) (triEdges q)}`. Every `q ∈ MJ` lies in `Om`, meets `J` on an omitted gate,
    -- and avoids `baseOf O q`!
    let MJ : Finset (UndirTri G) := P.filter fun t => ¬ Disjoint (triEdges J) (triEdges t)
    have hMJ_Om : ∀ t ∈ MJ, t ∈ Om ∧ baseOf O t ∉ triEdges J ∧
        ∃ e ∈ triEdges J, e ∈ blueEdgesOf O t := by
      intro t ht
      obtain ⟨htP, hnd⟩ := Finset.mem_filter.mp ht
      obtain ⟨e, heJ, het⟩ := Finset.not_disjoint_iff.mp hnd
      have heG : e ∈ omGates := by
        by_contra hnotG
        exact huncov e (Finset.mem_sdiff.mpr ⟨mem_packEdges.mpr ⟨t, Finset.mem_union_right _ htP, het⟩, hnotG⟩) heJ
      obtain ⟨q, hqOm, heq⟩ := Finset.mem_biUnion.mp heG
      have htq : t = q := owner_unique_of_pairwiseDisjoint hAdm.2.2.2.1.2 htP (hOm_sub_P hqOm) het (Finset.mem_inter.mp heq).1
      subst htq
      have hnb : baseOf O t ∉ triEdges J := fun hbJ => by
        have hnotG : baseOf O t ∉ omGates := fun h => by
          obtain ⟨q', hq', hbq'⟩ := Finset.mem_biUnion.mp h
          exact baseOf_notMem_packEdges (Finset.mem_filter.mp (hOm_sub_Q hqOm)).2 (Finset.mem_inter.mp hbq').2
        exact huncov (baseOf O t) (Finset.mem_sdiff.mpr
          ⟨mem_packEdges.mpr ⟨t, Finset.mem_union_right _ htP, baseOf_mem_triEdges (Finset.mem_filter.mp (hOm_sub_Q hqOm)).2⟩,
           hnotG⟩) hbJ
      exact ⟨hqOm, hnb, e, heJ, heq⟩
    -- For each `q ∈ MJ`, pick its gate `g(q) = s(a(q), z(q)) ∈ triEdges J ∩ blueEdgesOf O q`, where `baseOf O q = s(a(q), b(q))`!
    have hex_gate : ∀ q ∈ MJ, ∃ a b z : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
        baseOf O q = s(a, b) ∧ q.1 = {a, b, z} ∧ s(a, z) ∈ triEdges J := fun q hq => by
      obtain ⟨hqOm, _, e, heJ, heB⟩ := hMJ_Om q hq
      obtain ⟨a, b, z, hab, haz, hbz, hbq, hqv, _, hblue⟩ := unpack_oneRed (Finset.mem_filter.mp (hOm_sub_Q hqOm)).2
      rw [hblue, Finset.mem_insert, Finset.mem_singleton] at heB
      rcases heB with rfl | rfl
      · exact ⟨b, a, z, hab.symm, hbz, haz, hbq.trans Sym2.eq_swap, by rw [hqv]; ext u; simp; tauto, heJ⟩
      · exact ⟨a, b, z, hab, haz, hbz, hbq, hqv, heJ⟩
    choose aOf bOf zOf habOf hazOf hbzOf hbaseOf hqvOf hgateJ using hex_gate
    -- Pick a non-colliding replacement free page `rep q ∈ freePages O A P q` for EVERY `q ∈ MJ`!
    -- Since `q ↦ s(aOf q, zOf q)` is injective into `triEdges J` (`|triEdges J| = 3`), `MJ.card ≤ 3`,
    -- and at most ONE pair `{q₁, q₂} ⊆ MJ` shares `aOf q₁ = aOf q₂`!
    have hgate_inj : ∀ q₁ (h1 : q₁ ∈ MJ) q₂ (h2 : q₂ ∈ MJ),
        s(aOf q₁ h1, zOf q₁ h1) = s(aOf q₂ h2, zOf q₂ h2) → q₁ = q₂ := by
      intro q₁ h1 q₂ h2 heq
      have h1_in : s(aOf q₁ h1, zOf q₁ h1) ∈ triEdges q₁ :=
        mem_triEdges_iff.mpr ⟨hazOf q₁ h1, by rw [hqvOf q₁ h1]; simp, by rw [hqvOf q₁ h1]; simp⟩
      have h2_in : s(aOf q₂ h2, zOf q₂ h2) ∈ triEdges q₂ :=
        mem_triEdges_iff.mpr ⟨hazOf q₂ h2, by rw [hqvOf q₂ h2]; simp, by rw [hqvOf q₂ h2]; simp⟩
      exact owner_unique_of_pairwiseDisjoint hAdm.2.2.2.1.2
        (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h1_in (heq ▸ h2_in)
    -- Every `q ∈ MJ` has a nonempty `freePages O A P q` (`≥ 1`), and any two `q₁ ≠ q₂ ∈ MJ` with `aOf q₁ ≠ aOf q₂`
    -- have ZERO collisions between ANY of their free pages!
    have hfp_ne : ∀ q (hq : q ∈ MJ), (freePages O A P q).Nonempty := fun q hq => by
      rcases Finset.mem_union.mp (hMJ_Om q hq).1 with h1 | h2
      · exact Finset.card_pos.mp (by rw [(Finset.mem_filter.mp (hS1_sub h1)).2]; omega)
      · exact Finset.card_pos.mp (by have := (Finset.mem_filter.mp h2).2; omega)
    have hfp_disj_J : ∀ q (hq : q ∈ MJ) f (hf : f ∈ freePages O A P q), Disjoint (triEdges J) (triEdges f) := by
      intro q hq f hf
      have hqOm := (hMJ_Om q hq).1
      have hbf : s(aOf q hq, bOf q hq) ∈ triEdges f := hbaseOf q hq ▸ (Finset.mem_filter.mp hf).2.2.2.1
      obtain ⟨y, _, hay, hby, hfv, hfe⟩ := undirTri_third_vertex hbf
      have hyz : y ≠ zOf q hq := fun h => (Finset.mem_filter.mp hf).2.1 (Subtype.ext (by rw [hfv, hqvOf q hq, h]))
      have hno_zy := k4Free_opposite_edge_absent hk4 (habOf q hq) (hazOf q hq) (hbzOf q hq) hay hby hyz.symm (hqvOf q hq) hfv
      rw [Finset.disjoint_left]; intro e heJ hef
      rw [hfe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hef
      rcases hef with rfl | rfl | rfl
      · exact (hMJ_Om q hq).2.1 (hbaseOf q hq ▸ heJ)
      · have hsub : ({aOf q hq, zOf q hq, bOf q hq, y} : Finset V) ⊆ J.1 := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact (mem_triEdges_iff.mp (hgateJ q hq)).2.1
          · exact (mem_triEdges_iff.mp (hgateJ q hq)).2.2
          · exact (mem_triEdges_iff.mp heJ).2.1
          · exact (mem_triEdges_iff.mp heJ).2.2
        have hc4 : ({aOf q hq, zOf q hq, bOf q hq, y} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hazOf q hq, habOf q hq, hay]),
            Finset.card_insert_of_notMem (by simp [(hbzOf q hq).symm, hyz.symm]), Finset.card_pair hby]
        have hle := Finset.card_le_card hsub; rw [hc4, J.2.1] at hle; omega
      · exact hno_zy (J.2.2 (zOf q hq) (mem_triEdges_iff.mp (hgateJ q hq)).2.2 y (mem_triEdges_iff.mp heJ).2.2 hyz.symm)
    -- Choose `rep : {q // q ∈ MJ} → UndirTri G` pairwise edge-disjoint!
    have hex_rep : ∃ rep : {q // q ∈ MJ} → UndirTri G,
        (∀ q, rep q ∈ freePages O A P q.1) ∧
        (∀ q₁ q₂, q₁ ≠ q₂ → Disjoint (triEdges (rep q₁)) (triEdges (rep q₂))) := by
      -- Check whether there exists a common-tail pair `q₁ ≠ q₂` in `MJ` (`aOf q₁ = aOf q₂`)!
      by_cases hpair : ∃ (q₁ q₂ : {q // q ∈ MJ}), q₁ ≠ q₂ ∧ aOf q₁.1 q₁.2 = aOf q₂.1 q₂.2
      · obtain ⟨q₁, q₂, hq12, ha12⟩ := hpair
        -- First check NO third `q₃ ∈ MJ` can share `aOf` with `q₁` (else 3 distinct edges of `J` share vertex `aOf q₁`!)
        -- nor can ANY other pair in `MJ` share `aOf` (since `MJ.card ≤ 3`, so `MJ ⊆ {q₁, q₂, q₃}` and if `q₃` shared `aOf`
        -- with `q₁` or `q₂` that would put 3 distinct edges of `J` at vertex `aOf q₁`!)!
        have hno_third_a : ∀ q₃ : {q // q ∈ MJ}, q₃ ≠ q₁ → q₃ ≠ q₂ →
            aOf q₃.1 q₃.2 ≠ aOf q₁.1 q₁.2 := fun q₃ h31 h32 ha31 => by
          -- Three distinct edges `s(a, z₁), s(a, z₂), s(a, z₃) ∈ triEdges J` give 4 distinct vertices `{a, z₁, z₂, z₃} ⊆ J.1`!
          have hz12 : zOf q₁.1 q₁.2 ≠ zOf q₂.1 q₂.2 := fun h =>
            hq12 (Subtype.ext (hgate_inj q₁.1 q₁.2 q₂.1 q₂.2 (by rw [ha12, h])))
          have hz13 : zOf q₁.1 q₁.2 ≠ zOf q₃.1 q₃.2 := fun h =>
            h31 (Subtype.ext (hgate_inj q₃.1 q₃.2 q₁.1 q₁.2 (by rw [ha31, h])))
          have hz23 : zOf q₂.1 q₂.2 ≠ zOf q₃.1 q₃.2 := fun h =>
            h32 (Subtype.ext (hgate_inj q₃.1 q₃.2 q₂.1 q₂.2 (by rw [ha31, ha12, h])))
          have hsub : ({aOf q₁.1 q₁.2, zOf q₁.1 q₁.2, zOf q₂.1 q₂.2, zOf q₃.1 q₃.2} : Finset V) ⊆ J.1 := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact (mem_triEdges_iff.mp (hgateJ q₁.1 q₁.2)).2.1
            · exact (mem_triEdges_iff.mp (hgateJ q₁.1 q₁.2)).2.2
            · exact (mem_triEdges_iff.mp (hgateJ q₂.1 q₂.2)).2.2
            · exact (mem_triEdges_iff.mp (hgateJ q₃.1 q₃.2)).2.2
          have hc4 : ({aOf q₁.1 q₁.2, zOf q₁.1 q₁.2, zOf q₂.1 q₂.2, zOf q₃.1 q₃.2} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hazOf q₁.1 q₁.2, ha12 ▸ hazOf q₂.1 q₂.2, ha31 ▸ hazOf q₃.1 q₃.2]),
              Finset.card_insert_of_notMem (by simp [hz12, hz13]), Finset.card_pair hz23]
          have hle := Finset.card_le_card hsub; rw [hc4, J.2.1] at hle; omega
        have hMJ_le3 : MJ.card ≤ 3 := by
          have hinj : MJ.card ≤ (triEdges J).card :=
            Finset.card_le_card_of_injOn (fun q => if h : q ∈ MJ then s(aOf q h, zOf q h) else (triEdges_nonempty J).choose)
              (fun q hq => by have hq' : q ∈ MJ := Finset.mem_coe.mp hq; simp only [hq', ↓reduceDIte, Finset.mem_coe]; exact hgateJ q hq')
              (fun x hx y hy heq => by
                have hx' : x ∈ MJ := Finset.mem_coe.mp hx; have hy' : y ∈ MJ := Finset.mem_coe.mp hy
                simp only [hx', hy', ↓reduceDIte] at heq; exact hgate_inj x hx' y hy' heq)
          rw [triEdges_card J] at hinj; exact hinj
        have hno_other_pair : ∀ (x y : {q // q ∈ MJ}), x ≠ y → aOf x.1 x.2 = aOf y.1 y.2 →
            (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁) := by
          intro x y hxy haxy
          by_contra hnot
          have hcard4 : ∀ (u v : {q // q ∈ MJ}), u ≠ q₁ → u ≠ q₂ → v ≠ q₁ → v ≠ q₂ → u = v := by
            intro u v hu1 hu2 hv1 hv2
            by_contra huv
            have hsub : ({q₁.1, q₂.1, u.1, v.1} : Finset (UndirTri G)) ⊆ MJ := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl <;> exact Subtype.property _
            have hc4 : ({q₁.1, q₂.1, u.1, v.1} : Finset (UndirTri G)).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr hq12, Subtype.coe_ne_coe.mpr hu1.symm, Subtype.coe_ne_coe.mpr hv1.symm]),
                Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr hu2.symm, Subtype.coe_ne_coe.mpr hv2.symm]),
                Finset.card_pair (Subtype.coe_ne_coe.mpr huv)]
            have hle := Finset.card_le_card hsub; rw [hc4] at hle; omega
          by_cases hx1 : x = q₁
          · subst hx1; have hy2 : y ≠ q₂ := fun h => hnot (Or.inl ⟨rfl, h⟩)
            exact hno_third_a y hxy.symm hy2 haxy.symm
          · by_cases hx2 : x = q₂
            · subst hx2; have hy1 : y ≠ q₁ := fun h => hnot (Or.inr ⟨rfl, h⟩)
              exact hno_third_a y hy1 hxy.symm (haxy.symm.trans ha12.symm)
            · by_cases hy1 : y = q₁
              · subst hy1; exact hno_third_a x hx1 hx2 haxy
              · by_cases hy2 : y = q₂
                · subst hy2; exact hno_third_a x hx1 hx2 (haxy.trans ha12.symm)
                · exact hxy (hcard4 x y hx1 hx2 hy1 hy2)
        -- Pick non-colliding `(f₁, f₂)` for `(q₁, q₂)`:
        have hex_pair_fp : ∃ f₁ ∈ freePages O A P q₁.1, ∃ f₂ ∈ freePages O A P q₂.1,
            Disjoint (triEdges f₁) (triEdges f₂) := by
          by_cases h1rep : q₁.1 ∈ qRep O A P
          · obtain ⟨f₂, hf2⟩ := hfp_ne q₂.1 q₂.2
            obtain ⟨y₂, _, _, _, hf2v, _⟩ := undirTri_third_vertex (hbaseOf q₂.1 q₂.2 ▸ (Finset.mem_filter.mp hf2).2.2.2.1)
            obtain ⟨fa, hfa, fb, hfb, hfab⟩ := Finset.one_lt_card.mp (by dsimp only [qRep] at h1rep; have := (Finset.mem_filter.mp h1rep).2; omega : 1 < (freePages O A P q₁.1).card)
            obtain ⟨ya, _, _, _, hfav, _⟩ := undirTri_third_vertex (hbaseOf q₁.1 q₁.2 ▸ (Finset.mem_filter.mp hfa).2.2.2.1)
            obtain ⟨yb, _, _, _, hfbv, _⟩ := undirTri_third_vertex (hbaseOf q₁.1 q₁.2 ▸ (Finset.mem_filter.mp hfb).2.2.2.1)
            have hyab : ya ≠ yb := fun h => hfab (Subtype.ext (by rw [hfav, hfbv, h]))
            by_cases hya2 : ya ≠ y₂
            · refine ⟨fa, hfa, f₂, hf2, ?_⟩
              by_contra hnd
              have := (k4Free_freePage_disj_J_and_collision hk4 hAdm
                (hOm_sub_Q (hMJ_Om q₁.1 q₁.2).1) (hOm_sub_Q (hMJ_Om q₂.1 q₂.2).1) (Subtype.coe_ne_coe.mpr hq12)
                (habOf q₁.1 q₁.2) (hazOf q₁.1 q₁.2) (hbzOf q₁.1 q₁.2)
                (habOf q₂.1 q₂.2) (hazOf q₂.1 q₂.2) (hbzOf q₂.1 q₂.2)
                (hbaseOf q₁.1 q₁.2) (hqvOf q₁.1 q₁.2) (hbaseOf q₂.1 q₂.2) (hqvOf q₂.1 q₂.2)
                (hgateJ q₁.1 q₁.2) (hgateJ q₂.1 q₂.2) (hbaseOf q₁.1 q₁.2 ▸ (hMJ_Om q₁.1 q₁.2).2.1)
                hfa hf2 hfav hf2v).2 hnd
              exact hya2 this.2
            · push Not at hya2
              refine ⟨fb, hfb, f₂, hf2, ?_⟩
              by_contra hnd
              have := (k4Free_freePage_disj_J_and_collision hk4 hAdm
                (hOm_sub_Q (hMJ_Om q₁.1 q₁.2).1) (hOm_sub_Q (hMJ_Om q₂.1 q₂.2).1) (Subtype.coe_ne_coe.mpr hq12)
                (habOf q₁.1 q₁.2) (hazOf q₁.1 q₁.2) (hbzOf q₁.1 q₁.2)
                (habOf q₂.1 q₂.2) (hazOf q₂.1 q₂.2) (hbzOf q₂.1 q₂.2)
                (hbaseOf q₁.1 q₁.2) (hqvOf q₁.1 q₁.2) (hbaseOf q₂.1 q₂.2) (hqvOf q₂.1 q₂.2)
                (hgateJ q₁.1 q₁.2) (hgateJ q₂.1 q₂.2) (hbaseOf q₁.1 q₁.2 ▸ (hMJ_Om q₁.1 q₁.2).2.1)
                hfb hf2 hfbv hf2v).2 hnd
              exact hyab (hya2.trans this.2.symm)
          · by_cases h2rep : q₂.1 ∈ qRep O A P
            · obtain ⟨f₁, hf1⟩ := hfp_ne q₁.1 q₁.2
              obtain ⟨y₁, _, _, _, hf1v, _⟩ := undirTri_third_vertex (hbaseOf q₁.1 q₁.2 ▸ (Finset.mem_filter.mp hf1).2.2.2.1)
              obtain ⟨fa, hfa, fb, hfb, hfab⟩ := Finset.one_lt_card.mp (by dsimp only [qRep] at h2rep; have := (Finset.mem_filter.mp h2rep).2; omega : 1 < (freePages O A P q₂.1).card)
              obtain ⟨ya, _, _, _, hfav, _⟩ := undirTri_third_vertex (hbaseOf q₂.1 q₂.2 ▸ (Finset.mem_filter.mp hfa).2.2.2.1)
              obtain ⟨yb, _, _, _, hfbv, _⟩ := undirTri_third_vertex (hbaseOf q₂.1 q₂.2 ▸ (Finset.mem_filter.mp hfb).2.2.2.1)
              have hyab : ya ≠ yb := fun h => hfab (Subtype.ext (by rw [hfav, hfbv, h]))
              by_cases hya1 : y₁ ≠ ya
              · refine ⟨f₁, hf1, fa, hfa, ?_⟩
                by_contra hnd
                have := (k4Free_freePage_disj_J_and_collision hk4 hAdm
                  (hOm_sub_Q (hMJ_Om q₁.1 q₁.2).1) (hOm_sub_Q (hMJ_Om q₂.1 q₂.2).1) (Subtype.coe_ne_coe.mpr hq12)
                  (habOf q₁.1 q₁.2) (hazOf q₁.1 q₁.2) (hbzOf q₁.1 q₁.2)
                  (habOf q₂.1 q₂.2) (hazOf q₂.1 q₂.2) (hbzOf q₂.1 q₂.2)
                  (hbaseOf q₁.1 q₁.2) (hqvOf q₁.1 q₁.2) (hbaseOf q₂.1 q₂.2) (hqvOf q₂.1 q₂.2)
                  (hgateJ q₁.1 q₁.2) (hgateJ q₂.1 q₂.2) (hbaseOf q₁.1 q₁.2 ▸ (hMJ_Om q₁.1 q₁.2).2.1)
                  hf1 hfa hf1v hfav).2 hnd
                exact hya1 this.2
              · push Not at hya1
                refine ⟨f₁, hf1, fb, hfb, ?_⟩
                by_contra hnd
                have := (k4Free_freePage_disj_J_and_collision hk4 hAdm
                  (hOm_sub_Q (hMJ_Om q₁.1 q₁.2).1) (hOm_sub_Q (hMJ_Om q₂.1 q₂.2).1) (Subtype.coe_ne_coe.mpr hq12)
                  (habOf q₁.1 q₁.2) (hazOf q₁.1 q₁.2) (hbzOf q₁.1 q₁.2)
                  (habOf q₂.1 q₂.2) (hazOf q₂.1 q₂.2) (hbzOf q₂.1 q₂.2)
                  (hbaseOf q₁.1 q₁.2) (hqvOf q₁.1 q₁.2) (hbaseOf q₂.1 q₂.2) (hqvOf q₂.1 q₂.2)
                  (hgateJ q₁.1 q₁.2) (hgateJ q₂.1 q₂.2) (hbaseOf q₁.1 q₁.2 ▸ (hMJ_Om q₁.1 q₁.2).2.1)
                  hf1 hfb hf1v hfbv).2 hnd
                exact hyab (hya1.symm.trans this.2)
            · have h1S1 : q₁.1 ∈ S1 := (Finset.mem_union.mp (hMJ_Om q₁.1 q₁.2).1).resolve_right h1rep
              have h2S1 : q₂.1 ∈ S1 := (Finset.mem_union.mp (hMJ_Om q₂.1 q₂.2).1).resolve_right h2rep
              obtain ⟨f₁, hf1⟩ := hfp_ne q₁.1 q₁.2
              obtain ⟨f₂, hf2⟩ := hfp_ne q₂.1 q₂.2
              exact ⟨f₁, hf1, f₂, hf2, hS1_fp_disj q₁.1 h1S1 q₂.1 h2S1 (Subtype.coe_ne_coe.mpr hq12) f₁ hf1 f₂ hf2⟩
        obtain ⟨f₁, hf1, f₂, hf2, hf12_disj⟩ := hex_pair_fp
        let rep : {q // q ∈ MJ} → UndirTri G := fun q =>
          if q = q₁ then f₁ else if q = q₂ then f₂ else (hfp_ne q.1 q.2).choose
        refine ⟨rep, fun q => ?_, fun x y hxy => ?_⟩
        · dsimp only [rep]; split_ifs with h1 h2
          · exact h1 ▸ hf1
          · exact h2 ▸ hf2
          · exact (hfp_ne q.1 q.2).choose_spec
        · by_cases hx1 : x = q₁ ∧ y = q₂
          · rcases hx1 with ⟨rfl, rfl⟩; simp only [rep, ↓reduceIte, hq12.symm]; exact hf12_disj
          · by_cases hx2 : x = q₂ ∧ y = q₁
            · rcases hx2 with ⟨rfl, rfl⟩; simp only [rep, ↓reduceIte, hq12.symm]; exact hf12_disj.symm
            · have hane : aOf x.1 x.2 ≠ aOf y.1 y.2 := fun h => by
                rcases hno_other_pair x y hxy h with hc | hc <;> [exact hx1 hc; exact hx2 hc]
              have hfx : rep x ∈ freePages O A P x.1 := by
                dsimp only [rep]; split_ifs with h1 h2
                · exact h1 ▸ hf1
                · exact h2 ▸ hf2
                · exact (hfp_ne x.1 x.2).choose_spec
              have hfy : rep y ∈ freePages O A P y.1 := by
                dsimp only [rep]; split_ifs with h1 h2
                · exact h1 ▸ hf1
                · exact h2 ▸ hf2
                · exact (hfp_ne y.1 y.2).choose_spec
              obtain ⟨yx, _, _, _, hfxv, _⟩ := undirTri_third_vertex (hbaseOf x.1 x.2 ▸ (Finset.mem_filter.mp hfx).2.2.2.1)
              obtain ⟨yy, _, _, _, hfyv, _⟩ := undirTri_third_vertex (hbaseOf y.1 y.2 ▸ (Finset.mem_filter.mp hfy).2.2.2.1)
              by_contra hnd
              have hres := (k4Free_freePage_disj_J_and_collision hk4 hAdm
                (hOm_sub_Q (hMJ_Om x.1 x.2).1) (hOm_sub_Q (hMJ_Om y.1 y.2).1) (Subtype.coe_ne_coe.mpr hxy)
                (habOf x.1 x.2) (hazOf x.1 x.2) (hbzOf x.1 x.2)
                (habOf y.1 y.2) (hazOf y.1 y.2) (hbzOf y.1 y.2)
                (hbaseOf x.1 x.2) (hqvOf x.1 x.2) (hbaseOf y.1 y.2) (hqvOf y.1 y.2)
                (hgateJ x.1 x.2) (hgateJ y.1 y.2) (hbaseOf x.1 x.2 ▸ (hMJ_Om x.1 x.2).2.1)
                hfx hfy hfxv hfyv).2 hnd
              exact hane hres.1
      · -- Zero common-tail pairs in `MJ`: ANY choice of free pages is pairwise edge-disjoint!
        push Not at hpair
        let rep : {q // q ∈ MJ} → UndirTri G := fun q => (hfp_ne q.1 q.2).choose
        refine ⟨rep, fun q => (hfp_ne q.1 q.2).choose_spec, fun x y hxy => ?_⟩
        have hfx := (hfp_ne x.1 x.2).choose_spec
        have hfy := (hfp_ne y.1 y.2).choose_spec
        obtain ⟨yx, _, _, _, hfxv, _⟩ := undirTri_third_vertex (hbaseOf x.1 x.2 ▸ (Finset.mem_filter.mp hfx).2.2.2.1)
        obtain ⟨yy, _, _, _, hfyv, _⟩ := undirTri_third_vertex (hbaseOf y.1 y.2 ▸ (Finset.mem_filter.mp hfy).2.2.2.1)
        by_contra hnd
        have hres := (k4Free_freePage_disj_J_and_collision hk4 hAdm
          (hOm_sub_Q (hMJ_Om x.1 x.2).1) (hOm_sub_Q (hMJ_Om y.1 y.2).1) (Subtype.coe_ne_coe.mpr hxy)
          (habOf x.1 x.2) (hazOf x.1 x.2) (hbzOf x.1 x.2)
          (habOf y.1 y.2) (hazOf y.1 y.2) (hbzOf y.1 y.2)
          (hbaseOf x.1 x.2) (hqvOf x.1 x.2) (hbaseOf y.1 y.2) (hqvOf y.1 y.2)
          (hgateJ x.1 x.2) (hgateJ y.1 y.2) (hbaseOf x.1 x.2 ▸ (hMJ_Om x.1 x.2).2.1)
          hfx hfy hfxv hfyv).2 hnd
        exact hpair x y hxy hres.1
    obtain ⟨rep, hrep_fp, hrep_disj⟩ := hex_rep
    -- Form `P' := insert J ((P \ MJ) ∪ repSet)`! Check `|P'| = |P| + 1` and `|sourcesOf O P'| ≥ |Q|`!
    let repSet : Finset (UndirTri G) := MJ.attach.image rep
    have hrep_card : repSet.card = MJ.card := by
      rw [Finset.card_image_of_injOn, Finset.card_attach]
      intro x _ y _ heq
      by_contra hne
      obtain ⟨e, he⟩ := triEdges_nonempty (rep x)
      exact Finset.disjoint_left.mp (hrep_disj x y hne) he (heq ▸ he)
    have hrep_disj_Prest : ∀ q : {q // q ∈ MJ}, ∀ t ∈ P \ MJ, Disjoint (triEdges (rep q)) (triEdges t) := fun q t ht =>
      freePage_disjoint_other_P hAdm (hOm_sub_Q (hMJ_Om q.1 q.2).1) (hrep_fp q)
        (Finset.mem_sdiff.mp ht).1 (fun h => (Finset.mem_sdiff.mp ht).2 (h ▸ q.2))
    have hrep_disj_Pset : Disjoint repSet (P \ MJ) := Finset.disjoint_left.mpr fun t h1 h2 => by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e, he⟩ := triEdges_nonempty (rep q)
      exact Finset.disjoint_left.mp (hrep_disj_Prest q (rep q) h2) he he
    have hJ_disj_Prest : ∀ t ∈ P \ MJ, Disjoint (triEdges J) (triEdges t) := fun t ht => by
      by_contra hnd; exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1, hnd⟩)
    have hJ_not_in : J ∉ (P \ MJ) ∪ repSet := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · obtain ⟨e, he⟩ := triEdges_nonempty J; exact Finset.disjoint_left.mp (hJ_disj_Prest J h1) he he
      · obtain ⟨q, _, hEq⟩ := Finset.mem_image.mp h2
        obtain ⟨e, he⟩ := triEdges_nonempty J; exact Finset.disjoint_left.mp (hfp_disj_J q.1 q.2 (rep q) (hrep_fp q)) he (hEq ▸ he)
    let P' : Finset (UndirTri G) := insert J ((P \ MJ) ∪ repSet)
    have hP'_pack : IsUndirTriPacking G (allUndirTris G) P' := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [P', Finset.mem_insert, Finset.mem_union] at h1 h2
      rcases h1 with rfl | h1 | h1 <;> rcases h2 with rfl | h2 | h2
      · exact (hne rfl).elim
      · exact hJ_disj_Prest t₂ h2
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2; exact hfp_disj_J q.1 q.2 _ (hrep_fp q)
      · exact (hJ_disj_Prest t₁ h1).symm
      · exact hAdm.2.2.2.1.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2; exact (hrep_disj_Prest q t₁ h1).symm
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1; exact (hfp_disj_J q.1 q.2 _ (hrep_fp q)).symm
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1; exact hrep_disj_Prest q t₂ h2
      · obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp h2
        exact hrep_disj q₁ q₂ fun h => hne (by rw [h])
    have hP'_H : ∀ t ∈ P', Disjoint (triEdges t) (packEdges A) := fun t ht => by
      simp only [P', Finset.mem_insert, Finset.mem_union] at ht
      rcases ht with rfl | h1 | h2
      · exact hJ_H
      · exact hAdm.2.2.2.2 t (Finset.mem_sdiff.mp h1).1
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp (hrep_fp q)).2.2.1
    have hAdm' : IsAdmTriple O A P' := ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hP'_pack, hP'_H⟩
    have hP'_card : P'.card = P.card + 1 := by
      have hMJ_sub : MJ ⊆ P := Finset.filter_subset _ _
      dsimp only [P']
      rw [Finset.card_insert_of_notMem hJ_not_in, Finset.card_union_of_disjoint hrep_disj_Pset.symm,
        Finset.card_sdiff_of_subset hMJ_sub, hrep_card]
      have := Finset.card_le_card hMJ_sub; omega
    -- Compute `(sourcesOf O P').card`: every `t ∈ repSet` is one-red, and `MJ ⊆ Q`, so `((P \ MJ) ∪ repSet).filter (IsOneRed O)`
    -- has exact cardinality `Q.card`!
    have hQbase_card : (((P \ MJ) ∪ repSet).filter (IsOneRed O)).card = Q.card := by
      have hrew : ((P \ MJ) ∪ repSet).filter (IsOneRed O) = (Q \ MJ) ∪ repSet := by
        ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Q, sourcesOf]
        constructor
        · rintro ⟨⟨htP, hnotM⟩ | htR, hor⟩
          · exact Or.inl ⟨⟨htP, hor⟩, hnotM⟩
          · exact Or.inr htR
        · rintro (⟨⟨htP, hor⟩, hnotM⟩ | htR)
          · exact ⟨Or.inl ⟨htP, hnotM⟩, hor⟩
          · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp htR
            exact ⟨Or.inr htR, (freePage_isOneRed (Finset.mem_filter.mp (hOm_sub_Q (hMJ_Om q.1 q.2).1)).2 (hrep_fp q)).1⟩
      have hMJ_sub_Q : MJ ⊆ Q := fun q hq => hOm_sub_Q (hMJ_Om q hq).1
      have hdisj_QM : Disjoint (Q \ MJ) repSet :=
        hrep_disj_Pset.symm.mono_left (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl _))
      rw [hrew, Finset.card_union_of_disjoint hdisj_QM, Finset.card_sdiff_of_subset hMJ_sub_Q, hrep_card]
      have := Finset.card_le_card hMJ_sub_Q; omega
    rcases in_H_oneRed_or_allBlue hAdm.1 hExt.2.1 hAdm.2.1 hAdm.2.2.1 hExt.2.2.1 hJ_H with hJ_or | hJ_ab
    · have hQ'_card : (sourcesOf O P').card = Q.card + 1 := by
        dsimp only [sourcesOf, P']
        rw [Finset.filter_insert]; simp only [hJ_or, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h => hJ_not_in (Finset.mem_filter.mp h).1), hQbase_card]
      have hle := hExt.2.2.2.1 O A P' hAdm' rfl rfl
      dsimp only [Q] at hQ'_card; rw [hQ'_card] at hle; omega
    · have hJ_not_or : ¬ IsOneRed O J := by dsimp only [IsOneRed, IsAllBlue] at hJ_ab ⊢; omega
      have hQ'_card : (sourcesOf O P').card = Q.card := by
        dsimp only [sourcesOf, P']
        rw [Finset.filter_insert]; simp only [hJ_not_or, ↓reduceIte, hQbase_card]
      have hle := hExt.2.2.2.2 P' hAdm' hQ'_card
      rw [hP'_card] at hle; omega
  -- Conclude Eq. (1.7)!
  have htau := tauUndir_le_card hC_cov
  have hOm_card : Om.card = matchingNumber D1 + (qRep O A P).card := by
    dsimp only [Om]; rw [Finset.card_union_of_disjoint hS1_disj_rep, hS1_card, hM1_card]
  have hQsub : Q ⊆ P := Finset.filter_subset _ _
  have hPsplit : Q.card + (P \ Q).card = P.card := by
    rw [Finset.card_sdiff_of_subset hQsub]
    have := Finset.card_le_card hQsub; omega
  have hOm_le_P : Om.card ≤ P.card := Finset.card_le_card hOm_sub_P
  dsimp only [Q, D1] at hOm_card hPsplit hOm_le_P
  omega

end ExtremalDataAndResidualAndPageCovers

section BoundaryFlipAndColoringCover

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Weighted `Bool`-Coloring Rule-List Averaging Engine (Denominator `8`):**
If a finite list of `(edge, event, weight)` rules covers every triangle under every `c : V → Bool`,
and each rule satisfies `8 * #{c | event c} ≤ weight * 2^|V|`, then `8 * τ(G) ≤ ∑ weight`. -/
lemma boolColor_rules_bound (G : SimpleGraph V)
    (rules : List (Sym2 V × ((V → Bool) → Prop) × ℕ))
    (hsub : ∀ r ∈ rules, r.1 ∈ G.edgeFinset)
    (hw : ∀ r ∈ rules, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V)
    (hcov : ∀ (c : V → Bool) (T : UndirTri G), ∃ r ∈ rules, r.2.1 c ∧ r.1 ∈ triEdges T) :
    8 * tauUndir G (allUndirTris G) ≤ (rules.map fun r => r.2.2).sum := by
  let coverOf (c : V → Bool) : Finset (Sym2 V) :=
    ((rules.filter fun r => decide (r.2.1 c)).map Prod.fst).toFinset
  have hcov_is : ∀ c : V → Bool, IsUndirTriCover G (allUndirTris G) (coverOf c) := fun c => by
    refine ⟨fun e he => ?_, fun T _ => ?_⟩
    · obtain ⟨r, hr_f, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact hsub r (List.mem_of_mem_filter hr_f)
    · obtain ⟨r, hr_mem, hrc, hre⟩ := hcov c T
      exact ⟨r.1, List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨r, List.mem_filter.mpr ⟨hr_mem, decide_eq_true hrc⟩, rfl⟩), hre⟩
  have hcard_le : ∀ c : V → Bool, (coverOf c).card ≤ (rules.map fun r => if r.2.1 c then 1 else 0).sum := by
    intro c
    have h1 : (coverOf c).card ≤ (rules.filter fun r => decide (r.2.1 c)).length := by
      dsimp only [coverOf]
      exact (List.toFinset_card_le _).trans (by simp)
    have h2 : ∀ L : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
        (L.filter fun r => decide (r.2.1 c)).length =
        (L.map fun r => if r.2.1 c then 1 else 0).sum := fun L => by
      induction L with
      | nil => simp
      | cons r rs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hrc : r.2.1 c
        · simp [hrc, ih]; omega
        · simp [hrc, ih]
    have := h2 rules; omega
  have havg := tauUndir_mul_two_pow_le_sum G (allUndirTris G) coverOf hcov_is
  have hsum_swap : ∀ L : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
      (∀ r ∈ L, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) →
      8 * ∑ c : V → Bool, (L.map fun r => if r.2.1 c then 1 else 0).sum ≤
        (L.map fun r => r.2.2).sum * 2 ^ Fintype.card V := by
    intro L hLw
    induction L with
    | nil => simp
    | cons r rs ih =>
      have h1 := hLw r List.mem_cons_self
      have h2 := ih fun x hx => hLw x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hfilt : ∑ c : V → Bool, (if r.2.1 c then 1 else 0) = (Finset.univ.filter r.2.1).card := by
        rw [Finset.card_filter]
      rw [hfilt]; nlinarith
  have hsum_cov : 8 * ∑ c : V → Bool, (coverOf c).card ≤ (rules.map fun r => r.2.2).sum * 2 ^ Fintype.card V :=
    (Nat.mul_le_mul_left 8 (Finset.sum_le_sum fun c _ => hcard_le c)).trans (hsum_swap rules hw)
  have hpow_pos : 0 < 2 ^ Fintype.card V := by positivity
  have htot : (8 * tauUndir G (allUndirTris G)) * 2 ^ Fintype.card V ≤
      (rules.map fun r => r.2.2).sum * 2 ^ Fintype.card V := by
    calc (8 * tauUndir G (allUndirTris G)) * 2 ^ Fintype.card V
        = 8 * (tauUndir G (allUndirTris G) * 2 ^ Fintype.card V) := by ring
      _ ≤ 8 * ∑ c : V → Bool, (coverOf c).card := Nat.mul_le_mul_left 8 havg
      _ ≤ (rules.map fun r => r.2.2).sum * 2 ^ Fintype.card V := hsum_cov
  exact Nat.le_of_mul_le_mul_right htot hpow_pos

/-- Predicate that a non-diagonal edge `e : Sym2 V` is monochromatic under `c : V → Bool`. -/
def isMonoEdge (c : V → Bool) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v => c u = c v, fun _ _ => propext eq_comm⟩ e

omit [Fintype V] [DecidableEq V] in
lemma isMonoEdge_mk (c : V → Bool) (u v : V) : isMonoEdge c s(u, v) ↔ c u = c v := Iff.rfl

lemma card_boolFn_isMonoEdge {e : Sym2 V} (hnd : ¬ e.IsDiag) :
    8 * (Finset.univ.filter fun c : V → Bool => isMonoEdge c e).card ≤ 4 * 2 ^ Fintype.card V := by
  induction e using Sym2.ind with | h u v =>
  have huv : u ≠ v := (Sym2.mk_isDiag_iff).not.mp hnd
  have h := card_boolFn_eq_pair huv
  have hfilt : (Finset.univ.filter fun c : V → Bool => isMonoEdge c s(u, v)) =
      (Finset.univ.filter fun c : V → Bool => c u = c v) := by
    ext c; simp [isMonoEdge_mk]
  rw [hfilt]; omega

lemma card_boolFn_not_isMonoEdge {e : Sym2 V} (hnd : ¬ e.IsDiag) :
    8 * (Finset.univ.filter fun c : V → Bool => ¬ isMonoEdge c e).card ≤ 4 * 2 ^ Fintype.card V := by
  induction e using Sym2.ind with | h u v =>
  have huv : u ≠ v := (Sym2.mk_isDiag_iff).not.mp hnd
  have h := card_boolFn_eq_pair huv
  have htot : (Finset.univ.filter fun c : V → Bool => c u = c v).card +
      (Finset.univ.filter fun c : V → Bool => ¬ isMonoEdge c s(u, v)).card = 2 ^ Fintype.card V := by
    have hd : Disjoint (Finset.univ.filter fun c : V → Bool => c u = c v)
        (Finset.univ.filter fun c : V → Bool => ¬ isMonoEdge c s(u, v)) :=
      Finset.disjoint_left.mpr fun c h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : (Finset.univ.filter fun c : V → Bool => c u = c v) ∪
        (Finset.univ.filter fun c : V → Bool => ¬ isMonoEdge c s(u, v)) = Finset.univ := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isMonoEdge_mk]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  omega

omit [Fintype V] in
/-- Every triangle `T` has at least one monochromatic edge under any `c : V → Bool`. -/
lemma exists_monoEdge_of_tri {G : SimpleGraph V} (c : V → Bool) (T : UndirTri G) :
    ∃ e ∈ triEdges T, isMonoEdge c e := by
  obtain ⟨a, b, d, hab, had, hbd, hTv⟩ := Finset.card_eq_three.mp T.2.1
  have hTe := triEdges_eq_of_verts hab had hbd hTv
  cases ha : c a <;> cases hb : c b <;> cases hd : c d
  · exact ⟨s(a, b), by rw [hTe]; simp, ha.trans hb.symm⟩
  · exact ⟨s(a, b), by rw [hTe]; simp, ha.trans hb.symm⟩
  · exact ⟨s(a, d), by rw [hTe]; simp, ha.trans hd.symm⟩
  · exact ⟨s(b, d), by rw [hTe]; simp, hb.trans hd.symm⟩
  · exact ⟨s(b, d), by rw [hTe]; simp, hb.trans hd.symm⟩
  · exact ⟨s(a, d), by rw [hTe]; simp, ha.trans hd.symm⟩
  · exact ⟨s(a, b), by rw [hTe]; simp, ha.trans hb.symm⟩
  · exact ⟨s(a, b), by rw [hTe]; simp, ha.trans hb.symm⟩

/-- **Check-Triangle Structure Theorem (`K₄`-Free):**
Let `(O, A, P)` be extremal on a `K₄`-free graph `G`, `Q := sourcesOf O P`.
Let `T` be a one-red triangle in `H = G - packEdges A` whose red base `baseOf O T` is NOT a base
of any `q ∈ Q` and whose two blue edges avoid `qZero O A P`. Then:
1. **`k4Free_no_oneGate_check_triangle` (`b = 0, j = 0`):** `T` meets TWO DISTINCT sources
   `q₁ ≠ q₂ ∈ qSingle O A P` (NEVER `1` source, NEVER `qRep O A P`!).
2. Their unique free pages `f₁, f₂` share a vertex `v = s(a, y)` of `D₁ = singlePageGraph O A P`
   with **common tail `a`**, `baseOf O q₁ = s(a, b₁)`, `baseOf O q₂ = s(a, b₂)`,
   `q₁ = {a, b₁, z₁}`, `q₂ = {a, b₂, z₂}`, `f₁ = {a, b₁, y}`, `f₂ = {a, b₂, y}`,
   and **`T = {a, z₁, z₂}`** (with `baseOf O T = s(z₁, z₂)` and gates `s(a, z₁), s(a, z₂)`). -/
lemma k4Free_check_triangle_structure {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    {T : UndirTri G} (hT_H : Disjoint (triEdges T) (packEdges A)) (hT_or : IsOneRed O T)
    (hT_nb : baseOf O T ∉ (sourcesOf O P).image (baseOf O))
    (hT_nq0 : Disjoint (triEdges T) ((qZero O A P).biUnion (blueEdgesOf O))) :
    ∃ (q₁ q₂ : UndirTri G) (f₁ f₂ : UndirTri G) (a b₁ b₂ z₁ z₂ y : V),
      q₁ ∈ qSingle O A P ∧ q₂ ∈ qSingle O A P ∧ q₁ ≠ q₂ ∧
      f₁ ∈ freePages O A P q₁ ∧ f₂ ∈ freePages O A P q₂ ∧
      a ≠ b₁ ∧ a ≠ b₂ ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ a ≠ y ∧ z₁ ≠ z₂ ∧
      baseOf O q₁ = s(a, b₁) ∧ baseOf O q₂ = s(a, b₂) ∧
      q₁.1 = {a, b₁, z₁} ∧ q₂.1 = {a, b₂, z₂} ∧
      f₁.1 = {a, b₁, y} ∧ f₂.1 = {a, b₂, y} ∧
      T.1 = {a, z₁, z₂} ∧ baseOf O T = s(z₁, z₂) ∧
      s(a, z₁) ∈ triEdges T ∧ s(a, z₂) ∈ triEdges T ∧
      s(a, y) ∈ (triEdges f₁).erase (baseOf O q₁) ∧ s(a, y) ∈ (triEdges f₂).erase (baseOf O q₂) := by
  have hAdm := hExt.1
  let Q := sourcesOf O P
  -- Note `T` avoids all bases of `Q` (`baseOf O T ∉ Q.image (baseOf O)` and blue edges of `T` are in `packEdges O`).
  have hT_no_baseQ : ∀ q ∈ Q, baseOf O q ∉ triEdges T := fun q hq hbT => by
    have hq_or := (Finset.mem_filter.mp hq).2
    have hm : baseOf O q ∈ redEdgesOf O T := Finset.mem_sdiff.mpr ⟨hbT, baseOf_notMem_packEdges hq_or⟩
    rw [redEdgesOf_eq_singleton hT_or, Finset.mem_singleton] at hm
    exact hT_nb (Finset.mem_image.mpr ⟨q, hq, hm⟩)
  -- `T` meets `Q` only on blue edges of `T` (2 edges), so let `MQ := Q.filter (¬ Disjoint (triEdges T) (triEdges ·))`.
  let MQ : Finset (UndirTri G) := Q.filter fun q => ¬ Disjoint (triEdges T) (triEdges q)
  have hMQ_sub : MQ ⊆ Q := Finset.filter_subset _ _
  have hMQ_ne_zero : ∀ q ∈ MQ, q ∉ qZero O A P := fun q hq hq0 => by
    obtain ⟨e, heT, heq⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hq).2
    have hne_b : e ≠ baseOf O q := fun h => hT_no_baseQ q (hMQ_sub hq) (h ▸ heT)
    have hq_or := (Finset.mem_filter.mp (hMQ_sub hq)).2
    have heB : e ∈ blueEdgesOf O q := by rw [blueEdgesOf_eq_erase hq_or]; exact Finset.mem_erase.mpr ⟨hne_b, heq⟩
    exact Finset.disjoint_left.mp hT_nq0 heT (Finset.mem_biUnion.mpr ⟨q, hq0, heB⟩)
  -- Helper: `MQ` cannot be empty (else `insert T Q` packs `p + 1` sources in `H`, violating `(E3)`!).
  have hMQ_ne : MQ.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hT_disjQ : ∀ q ∈ Q, Disjoint (triEdges T) (triEdges q) := fun q hq => by
      by_contra hnd; have : q ∈ MQ := Finset.mem_filter.mpr ⟨hq, hnd⟩; rw [hemp] at this; simp at this
    have hT_notQ : T ∉ Q := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp (hT_disjQ T h) he he
    have hQ'_pack : IsUndirTriPacking G (allUndirTris G) (insert T Q) := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact (hne rfl).elim
      · exact hT_disjQ t₂ h2'
      · exact (hT_disjQ t₁ h1').symm
      · exact hAdm.2.2.2.1.2 t₁ (Finset.mem_filter.mp h1').1 t₂ (Finset.mem_filter.mp h2').1 hne
    have hadm' : IsAdmTriple O A (insert T Q) :=
      ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hQ'_pack, fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht; exact hT_H; exact hAdm.2.2.2.2 t (Finset.mem_filter.mp ht).1⟩
    have hQ'_eq : sourcesOf O (insert T Q) = insert T Q := by
      ext t; simp only [sourcesOf, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro (rfl | ht); exact ⟨Or.inl rfl, hT_or⟩; exact ⟨Or.inr ht, (Finset.mem_filter.mp ht).2⟩
    have hle := hExt.2.2.2.1 O A (insert T Q) hadm' rfl rfl
    dsimp only [Q] at hQ'_eq hT_notQ
    rw [hQ'_eq, Finset.card_insert_of_notMem hT_notQ] at hle; omega
  -- Helper: every `q ∈ MQ` has a nonempty `freePages O A P q` and every `f ∈ freePages O A P q` is disjoint from `T`!
  have hfp_ne_MQ : ∀ q ∈ MQ, (freePages O A P q).Nonempty := fun q hq =>
    Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => hMQ_ne_zero q hq (Finset.mem_filter.mpr ⟨hMQ_sub hq, h0⟩))
  have hT_disj_fp : ∀ q ∈ MQ, ∀ f ∈ freePages O A P q, Disjoint (triEdges T) (triEdges f) := by
    intro q hq f hf
    have hqQ : q ∈ Q := hMQ_sub hq
    have hq_or : IsOneRed O q := (Finset.mem_filter.mp hqQ).2
    obtain ⟨e, heT, heq⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hq).2
    have hne_b : e ≠ baseOf O q := fun h => hT_no_baseQ q hqQ (h ▸ heT)
    have heB : e ∈ blueEdgesOf O q := by rw [blueEdgesOf_eq_erase hq_or]; exact Finset.mem_erase.mpr ⟨hne_b, heq⟩
    obtain ⟨a, b, z, hab, haz, hbz, hbq, hqv, _, hblue⟩ := unpack_oneRed hq_or
    -- Swap `a ↔ b` if needed so `e = s(a, z)`!
    have hex_abz : ∃ a' b' z' : V, a' ≠ b' ∧ a' ≠ z' ∧ b' ≠ z' ∧
        baseOf O q = s(a', b') ∧ q.1 = {a', b', z'} ∧ s(a', z') ∈ triEdges T := by
      rw [hblue, Finset.mem_insert, Finset.mem_singleton] at heB
      rcases heB with rfl | rfl
      · exact ⟨b, a, z, hab.symm, hbz, haz, hbq.trans Sym2.eq_swap, by rw [hqv]; ext u; simp; tauto, heT⟩
      · exact ⟨a, b, z, hab, haz, hbz, hbq, hqv, heT⟩
    obtain ⟨a', b', z', hab', haz', hbz', hbq', hqv', hgT⟩ := hex_abz
    obtain ⟨y, _, hay', hby', hfv, hfe⟩ := undirTri_third_vertex (hbq' ▸ (Finset.mem_filter.mp hf).2.2.2.1)
    have hyz' : y ≠ z' := fun h => (Finset.mem_filter.mp hf).2.1 (Subtype.ext (by rw [hfv, hqv', h]))
    have hno_zy := k4Free_opposite_edge_absent hk4 hab' haz' hbz' hay' hby' hyz'.symm hqv' hfv
    rw [Finset.disjoint_left]; intro g hgT' hgf
    rw [hfe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hgf
    rcases hgf with rfl | rfl | rfl
    · exact hT_no_baseQ q hqQ (hbq' ▸ hgT')
    · have hsub : ({a', z', b', y} : Finset V) ⊆ T.1 := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact (mem_triEdges_iff.mp hgT).2.1
        · exact (mem_triEdges_iff.mp hgT).2.2
        · exact (mem_triEdges_iff.mp hgT').2.1
        · exact (mem_triEdges_iff.mp hgT').2.2
      have hc4 : ({a', z', b', y} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [haz', hab', hay']),
          Finset.card_insert_of_notMem (by simp [hbz'.symm, hyz'.symm]), Finset.card_pair hby']
      have hle := Finset.card_le_card hsub; rw [hc4, T.2.1] at hle; omega
    · exact hno_zy (T.2.2 z' (mem_triEdges_iff.mp hgT).2.2 y (mem_triEdges_iff.mp hgT').2.2 hyz'.symm)
  -- `MQ.card ≤ 2` (since `T` meets `Q` only on its 2 blue edges) AND `MQ.card ≠ 1` (`k4Free_no_oneGate_check_triangle`!)!
  have hMQ_le2 : MQ.card ≤ 2 := by
    have h1 : MQ.card ≤ (triEdges T ∩ packEdges Q).card :=
      card_met_le_card_inter_packEdges (fun q₁ h1 q₂ h2 hne =>
        hAdm.2.2.2.1.2 q₁ (Finset.mem_filter.mp h1).1 q₂ (Finset.mem_filter.mp h2).1 hne) T
    have hsub : triEdges T ∩ packEdges Q ⊆ blueEdgesOf O T := fun e he => by
      obtain ⟨heT, heQ⟩ := Finset.mem_inter.mp he
      obtain ⟨q, hqQ, heq⟩ := mem_packEdges.mp heQ
      have hne_b : e ≠ baseOf O q := fun h => hT_no_baseQ q hqQ (h ▸ heT)
      have heO : e ∈ packEdges O := by
        have hq_or := (Finset.mem_filter.mp hqQ).2
        have : e ∈ blueEdgesOf O q := by rw [blueEdgesOf_eq_erase hq_or]; exact Finset.mem_erase.mpr ⟨hne_b, heq⟩
        exact (Finset.mem_inter.mp this).2
      exact Finset.mem_inter.mpr ⟨heT, heO⟩
    calc MQ.card ≤ (triEdges T ∩ packEdges Q).card := h1
      _ ≤ (blueEdgesOf O T).card := Finset.card_le_card hsub
      _ = 2 := hT_or
  have hMQ_ge2 : 2 ≤ MQ.card := by
    by_contra hlt
    have hc1 : MQ.card = 1 := by have := Finset.card_pos.mpr hMQ_ne; omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hc1
    have hqMQ : q ∈ MQ := hq_eq ▸ Finset.mem_singleton_self q
    have hqQ : q ∈ Q := hMQ_sub hqMQ
    obtain ⟨f, hf⟩ := hfp_ne_MQ q hqMQ
    have hdisj_Tf := hT_disj_fp q hqMQ f hf
    have hT_disj_Qrest : ∀ q' ∈ Q.erase q, Disjoint (triEdges T) (triEdges q') := fun q' hq' => by
      by_contra hnd
      have hm : q' ∈ MQ := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hq').2, hnd⟩
      rw [hq_eq, Finset.mem_singleton] at hm; exact (Finset.mem_erase.mp hq').1 hm
    have hf_disj_Qrest : ∀ q' ∈ Q.erase q, Disjoint (triEdges f) (triEdges q') := fun q' hq' =>
      freePage_disjoint_other_P hAdm hqQ hf (Finset.mem_filter.mp (Finset.mem_erase.mp hq').2).1 (Finset.mem_erase.mp hq').1
    have hT_ne_f : T ≠ f := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp hdisj_Tf he (h ▸ he)
    have hT_not_Q : T ∉ Q.erase q := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp (hT_disj_Qrest T h) he he
    have hf_not_Q : f ∉ Q.erase q := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty f; exact Finset.disjoint_left.mp (hf_disj_Qrest f h) he he
    let Q' : Finset (UndirTri G) := insert T (insert f (Q.erase q))
    have hQ'_pack : IsUndirTriPacking G (allUndirTris G) Q' := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [Q', Finset.mem_insert] at h1 h2
      rcases h1 with rfl | rfl | h1 <;> rcases h2 with rfl | rfl | h2
      all_goals
        first | exact (hne rfl).elim | exact hdisj_Tf | exact hdisj_Tf.symm
              | exact hT_disj_Qrest _ h2 | exact (hT_disj_Qrest _ h1).symm
              | exact hf_disj_Qrest _ h2 | exact (hf_disj_Qrest _ h1).symm
              | exact hAdm.2.2.2.1.2 _ (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).1
                  _ (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).1 hne
    have hadm' : IsAdmTriple O A Q' :=
      ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hQ'_pack, fun t ht => by
        simp only [Q', Finset.mem_insert] at ht
        rcases ht with rfl | rfl | ht
        · exact hT_H
        · exact (Finset.mem_filter.mp hf).2.2.1
        · exact hAdm.2.2.2.2 t (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1⟩
    have hQ'_eq : sourcesOf O Q' = Q' := by
      ext t; simp only [sourcesOf, Finset.mem_filter, Q', Finset.mem_insert]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro (rfl | rfl | ht)
        · exact ⟨Or.inl rfl, hT_or⟩
        · exact ⟨Or.inr (Or.inl rfl), (freePage_isOneRed (Finset.mem_filter.mp hqQ).2 hf).1⟩
        · exact ⟨Or.inr (Or.inr ht), (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2⟩
    have hQ'_card : Q'.card = Q.card + 1 := by
      dsimp only [Q']
      rw [Finset.card_insert_of_notMem (by simp [hT_ne_f, hT_not_Q]),
        Finset.card_insert_of_notMem hf_not_Q, Finset.card_erase_of_mem hqQ]
      have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨q, hqQ⟩; omega
    have hle := hExt.2.2.2.1 O A Q' hadm' rfl rfl
    dsimp only [Q] at hQ'_card
    rw [hQ'_eq, hQ'_card] at hle; omega
  -- So `MQ = {q₁, q₂}` (`q₁ ≠ q₂`), and EVERY `(f₁, f₂) ∈ freePages q₁ × freePages q₂` MUST collide!
  have hMQ_c2 : MQ.card = 2 := le_antisymm hMQ_le2 hMQ_ge2
  obtain ⟨q₁, q₂, hq12, hMQ_eq⟩ := Finset.card_eq_two.mp hMQ_c2
  have hq1MQ : q₁ ∈ MQ := hMQ_eq ▸ by simp
  have hq2MQ : q₂ ∈ MQ := hMQ_eq ▸ by simp
  have hq1Q : q₁ ∈ Q := hMQ_sub hq1MQ
  have hq2Q : q₂ ∈ Q := hMQ_sub hq2MQ
  have hmust_coll : ∀ f₁ ∈ freePages O A P q₁, ∀ f₂ ∈ freePages O A P q₂, ¬ Disjoint (triEdges f₁) (triEdges f₂) := by
    intro f₁ hf1 f₂ hf2 hdisj12
    have hTf1 := hT_disj_fp q₁ hq1MQ f₁ hf1
    have hTf2 := hT_disj_fp q₂ hq2MQ f₂ hf2
    let Qrest := (Q.erase q₁).erase q₂
    have hT_rest : ∀ q ∈ Qrest, Disjoint (triEdges T) (triEdges q) := fun q hq => by
      by_contra hnd
      have hm : q ∈ MQ := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2, hnd⟩
      rw [hMQ_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 rfl
      · exact (Finset.mem_erase.mp hq).1 rfl
    have hf1_rest : ∀ q ∈ Qrest, Disjoint (triEdges f₁) (triEdges q) := fun q hq =>
      freePage_disjoint_other_P hAdm hq1Q hf1 (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hf2_rest : ∀ q ∈ Qrest, Disjoint (triEdges f₂) (triEdges q) := fun q hq =>
      freePage_disjoint_other_P hAdm hq2Q hf2 (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2).1
        (Finset.mem_erase.mp hq).1
    let Q' : Finset (UndirTri G) := insert T (insert f₁ (insert f₂ Qrest))
    have hQ'_pack : IsUndirTriPacking G (allUndirTris G) Q' := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [Q', Finset.mem_insert] at h1 h2
      rcases h1 with rfl | rfl | rfl | h1 <;> rcases h2 with rfl | rfl | rfl | h2
      all_goals
        first | exact (hne rfl).elim | exact hTf1 | exact hTf1.symm | exact hTf2 | exact hTf2.symm
              | exact hdisj12 | exact hdisj12.symm
              | exact hT_rest _ h2 | exact (hT_rest _ h1).symm
              | exact hf1_rest _ h2 | exact (hf1_rest _ h1).symm
              | exact hf2_rest _ h2 | exact (hf2_rest _ h1).symm
              | exact hAdm.2.2.2.1.2 _ (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2).1
                  _ (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2).1 hne
    have hadm' : IsAdmTriple O A Q' :=
      ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hQ'_pack, fun t ht => by
        simp only [Q', Finset.mem_insert] at ht
        rcases ht with rfl | rfl | rfl | ht
        · exact hT_H
        · exact (Finset.mem_filter.mp hf1).2.2.1
        · exact (Finset.mem_filter.mp hf2).2.2.1
        · exact hAdm.2.2.2.2 t (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1⟩
    have hQ'_eq : sourcesOf O Q' = Q' := by
      ext t; simp only [sourcesOf, Finset.mem_filter, Q', Finset.mem_insert]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro (rfl | rfl | rfl | ht)
        · exact ⟨Or.inl rfl, hT_or⟩
        · exact ⟨Or.inr (Or.inl rfl), (freePage_isOneRed (Finset.mem_filter.mp hq1Q).2 hf1).1⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), (freePage_isOneRed (Finset.mem_filter.mp hq2Q).2 hf2).1⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ht)), (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).2⟩
    have hne_Tf1 : T ≠ f₁ := fun h => by obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp hTf1 he (h ▸ he)
    have hne_Tf2 : T ≠ f₂ := fun h => by obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp hTf2 he (h ▸ he)
    have hne_f12 : f₁ ≠ f₂ := fun h => by obtain ⟨e, he⟩ := triEdges_nonempty f₁; exact Finset.disjoint_left.mp hdisj12 he (h ▸ he)
    have hnot_T : T ∉ Qrest := fun h => by obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp (hT_rest T h) he he
    have hnot_f1 : f₁ ∉ Qrest := fun h => by obtain ⟨e, he⟩ := triEdges_nonempty f₁; exact Finset.disjoint_left.mp (hf1_rest f₁ h) he he
    have hnot_f2 : f₂ ∉ Qrest := fun h => by obtain ⟨e, he⟩ := triEdges_nonempty f₂; exact Finset.disjoint_left.mp (hf2_rest f₂ h) he he
    have hQ'_card : Q'.card = Q.card + 1 := by
      dsimp only [Q']
      rw [Finset.card_insert_of_notMem (by simp [hne_Tf1, hne_Tf2, hnot_T]),
        Finset.card_insert_of_notMem (by simp [hne_f12, hnot_f1]),
        Finset.card_insert_of_notMem hnot_f2]
      dsimp only [Qrest]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq12.symm, hq2Q⟩),
        Finset.card_erase_of_mem hq1Q]
      have h2Q : 2 ≤ Q.card := hMQ_c2 ▸ Finset.card_le_card hMQ_sub; omega
    have hle := hExt.2.2.2.1 O A Q' hadm' rfl rfl
    dsimp only [Q] at hQ'_card
    rw [hQ'_eq, hQ'_card] at hle; omega
  -- Unpack gates `s(a₁, z₁) ∈ triEdges T` of `q₁` and `s(a₂, z₂) ∈ triEdges T` of `q₂`!
  have hex_g : ∀ q ∈ MQ, ∃ a b z : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
      baseOf O q = s(a, b) ∧ q.1 = {a, b, z} ∧ s(a, z) ∈ triEdges T := fun q hq => by
    have hqQ : q ∈ Q := hMQ_sub hq
    have hq_or := (Finset.mem_filter.mp hqQ).2
    obtain ⟨e, heT, heq⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hq).2
    have hne_b : e ≠ baseOf O q := fun h => hT_no_baseQ q hqQ (h ▸ heT)
    have heB : e ∈ blueEdgesOf O q := by rw [blueEdgesOf_eq_erase hq_or]; exact Finset.mem_erase.mpr ⟨hne_b, heq⟩
    obtain ⟨a, b, z, hab, haz, hbz, hbq, hqv, _, hblue⟩ := unpack_oneRed hq_or
    rw [hblue, Finset.mem_insert, Finset.mem_singleton] at heB
    rcases heB with rfl | rfl
    · exact ⟨b, a, z, hab.symm, hbz, haz, hbq.trans Sym2.eq_swap, by rw [hqv]; ext u; simp; tauto, heT⟩
    · exact ⟨a, b, z, hab, haz, hbz, hbq, hqv, heT⟩
  obtain ⟨a₁, b₁, z₁, ha1b1, ha1z1, hb1z1, hb1eq, hq1v, hg1T⟩ := hex_g q₁ hq1MQ
  obtain ⟨a₂, b₂, z₂, ha2b2, ha2z2, hb2z2, hb2eq, hq2v, hg2T⟩ := hex_g q₂ hq2MQ
  obtain ⟨f₁, hf1⟩ := hfp_ne_MQ q₁ hq1MQ
  obtain ⟨f₂, hf2⟩ := hfp_ne_MQ q₂ hq2MQ
  obtain ⟨y₁, _, ha1y1, hb1y1, hf1v, hf1e⟩ := undirTri_third_vertex (hb1eq ▸ (Finset.mem_filter.mp hf1).2.2.2.1)
  obtain ⟨y₂, _, ha2y2, hb2y2, hf2v, hf2e⟩ := undirTri_third_vertex (hb2eq ▸ (Finset.mem_filter.mp hf2).2.2.2.1)
  -- Apply `k4Free_freePage_disj_J_and_collision`: `a₁ = a₂` and `y₁ = y₂`!
  have ⟨haa, hyy⟩ := (k4Free_freePage_disj_J_and_collision hk4 hAdm hq1Q hq2Q hq12
    ha1b1 ha1z1 hb1z1 ha2b2 ha2z2 hb2z2 hb1eq hq1v hb2eq hq2v hg1T hg2T
    (hb1eq ▸ hT_no_baseQ q₁ hq1Q) hf1 hf2 hf1v hf2v).2 (hmust_coll f₁ hf1 f₂ hf2)
  subst haa; subst hyy
  -- Both `q₁` and `q₂` MUST be in `qSingle O A P` (any second free page `f₁'` also gives `y₁' = y₁` -> `f₁' = f₁`!)!
  have hq1_sing : q₁ ∈ qSingle O A P := by
    refine Finset.mem_filter.mpr ⟨hq1Q, le_antisymm ?_ (Finset.card_pos.mpr ⟨f₁, hf1⟩)⟩
    refine Finset.card_le_one.mpr fun fa hfa fb hfb => ?_
    obtain ⟨ya, _, _, _, hfav, _⟩ := undirTri_third_vertex (hb1eq ▸ (Finset.mem_filter.mp hfa).2.2.2.1)
    obtain ⟨yb, _, _, _, hfbv, _⟩ := undirTri_third_vertex (hb1eq ▸ (Finset.mem_filter.mp hfb).2.2.2.1)
    have h1 := (k4Free_freePage_disj_J_and_collision hk4 hAdm hq1Q hq2Q hq12
      ha1b1 ha1z1 hb1z1 ha2b2 ha2z2 hb2z2 hb1eq hq1v hb2eq hq2v hg1T hg2T
      (hb1eq ▸ hT_no_baseQ q₁ hq1Q) hfa hf2 hfav hf2v).2 (hmust_coll fa hfa f₂ hf2)
    have h2 := (k4Free_freePage_disj_J_and_collision hk4 hAdm hq1Q hq2Q hq12
      ha1b1 ha1z1 hb1z1 ha2b2 ha2z2 hb2z2 hb1eq hq1v hb2eq hq2v hg1T hg2T
      (hb1eq ▸ hT_no_baseQ q₁ hq1Q) hfb hf2 hfbv hf2v).2 (hmust_coll fb hfb f₂ hf2)
    exact Subtype.ext (by rw [hfav, hfbv, h1.2, h2.2])
  have hq2_sing : q₂ ∈ qSingle O A P := by
    refine Finset.mem_filter.mpr ⟨hq2Q, le_antisymm ?_ (Finset.card_pos.mpr ⟨f₂, hf2⟩)⟩
    refine Finset.card_le_one.mpr fun fa hfa fb hfb => ?_
    obtain ⟨ya, _, _, _, hfav, _⟩ := undirTri_third_vertex (hb2eq ▸ (Finset.mem_filter.mp hfa).2.2.2.1)
    obtain ⟨yb, _, _, _, hfbv, _⟩ := undirTri_third_vertex (hb2eq ▸ (Finset.mem_filter.mp hfb).2.2.2.1)
    have h1 := (k4Free_freePage_disj_J_and_collision hk4 hAdm hq1Q hq2Q hq12
      ha1b1 ha1z1 hb1z1 ha2b2 ha2z2 hb2z2 hb1eq hq1v hb2eq hq2v hg1T hg2T
      (hb1eq ▸ hT_no_baseQ q₁ hq1Q) hf1 hfa hf1v hfav).2 (hmust_coll f₁ hf1 fa hfa)
    have h2 := (k4Free_freePage_disj_J_and_collision hk4 hAdm hq1Q hq2Q hq12
      ha1b1 ha1z1 hb1z1 ha2b2 ha2z2 hb2z2 hb1eq hq1v hb2eq hq2v hg1T hg2T
      (hb1eq ▸ hT_no_baseQ q₁ hq1Q) hf1 hfb hf1v hfbv).2 (hmust_coll f₁ hf1 fb hfb)
    exact Subtype.ext (by rw [hfav, hfbv, ← h1.2, ← h2.2])
  have hz12 : z₁ ≠ z₂ := fun h => by
    subst h
    exact Finset.disjoint_left.mp (hAdm.2.2.2.1.2 q₁ (Finset.mem_filter.mp hq1Q).1 q₂ (Finset.mem_filter.mp hq2Q).1 hq12)
      (mem_triEdges_iff.mpr ⟨ha1z1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩)
      (mem_triEdges_iff.mpr ⟨ha1z1, by rw [hq2v]; simp, by rw [hq2v]; simp⟩)
  have hTv : T.1 = {a₁, z₁, z₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (mem_triEdges_iff.mp hg1T).2.1
      · exact (mem_triEdges_iff.mp hg1T).2.2
      · exact (mem_triEdges_iff.mp hg2T).2.2
    · rw [T.2.1, Finset.card_insert_of_notMem (by simp [ha1z1, ha2z2]), Finset.card_pair hz12]
  have hTe := triEdges_eq_of_verts ha1z1 ha2z2 hz12 hTv
  have hg1_O : s(a₁, z₁) ∈ packEdges O := by
    have h1 : s(a₁, z₁) ∈ blueEdgesOf O q₁ := by
      rw [blueEdgesOf_eq_erase (Finset.mem_filter.mp hq1Q).2, hb1eq]
      refine Finset.mem_erase.mpr ⟨?_, mem_triEdges_iff.mpr ⟨ha1z1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩⟩
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hb1z1 h'.symm; exact ha1b1 h']
    exact (Finset.mem_inter.mp h1).2
  have hg2_O : s(a₁, z₂) ∈ packEdges O := by
    have h2 : s(a₁, z₂) ∈ blueEdgesOf O q₂ := by
      rw [blueEdgesOf_eq_erase (Finset.mem_filter.mp hq2Q).2, hb2eq]
      refine Finset.mem_erase.mpr ⟨?_, mem_triEdges_iff.mpr ⟨ha2z2, by rw [hq2v]; simp, by rw [hq2v]; simp⟩⟩
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hb2z2 h'.symm; exact ha2b2 h']
    exact (Finset.mem_inter.mp h2).2
  have hT_base : baseOf O T = s(z₁, z₂) := by
    have hb_in := baseOf_mem_triEdges hT_or
    have hb_notO := baseOf_notMem_packEdges hT_or
    rw [hTe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb_in
    rcases hb_in with h | h | h
    · exact (hb_notO (h ▸ hg1_O)).elim
    · exact h
    · exact (hb_notO (h ▸ hg2_O)).elim
  have hne_ay_b1 : s(a₁, y₁) ≠ baseOf O q₁ := by
    rw [hb1eq]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hb1y1 h'.symm; exact ha1b1 h']
  have hne_ay_b2 : s(a₁, y₁) ≠ baseOf O q₂ := by
    rw [hb2eq]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hb2y2 h'.symm; exact ha2b2 h']
  exact ⟨q₁, q₂, f₁, f₂, a₁, b₁, b₂, z₁, z₂, y₁, hq1_sing, hq2_sing, hq12, hf1, hf2,
    ha1b1, ha2b2, ha1z1, ha2z2, ha1y1, hz12, hb1eq, hb2eq, hq1v, hq2v, hf1v, hf2v,
    hTv, hT_base, hg1T, hg2T,
    Finset.mem_erase.mpr ⟨hne_ay_b1, by rw [hf1e]; simp⟩,
    Finset.mem_erase.mpr ⟨hne_ay_b2, by rw [hf2e]; simp⟩⟩

/-- **Corollary (`k4Free_no_oneGate_check_triangle`, `b = 0, j = 0`):**
No check triangle in a `K₄`-free graph meets only a single source of `Q`. -/
theorem k4Free_no_oneGate_check_triangle {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    {T : UndirTri G} (hT_H : Disjoint (triEdges T) (packEdges A)) (hT_or : IsOneRed O T)
    (hT_nb : baseOf O T ∉ (sourcesOf O P).image (baseOf O))
    (hT_nq0 : Disjoint (triEdges T) ((qZero O A P).biUnion (blueEdgesOf O))) :
    2 ≤ ((sourcesOf O P).filter fun q => ¬ Disjoint (triEdges T) (triEdges q)).card := by
  obtain ⟨q₁, q₂, _, _, a, _, _, z₁, z₂, _, hq1, hq2, hq12, _, _, _, _, haz1, haz2, _, _,
    _, _, hq1v, hq2v, _, _, _, _, hg1T, hg2T, _, _⟩ :=
    k4Free_check_triangle_structure hk4 hExt hT_H hT_or hT_nb hT_nq0
  have h1 : q₁ ∈ (sourcesOf O P).filter fun q => ¬ Disjoint (triEdges T) (triEdges q) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq1).1, Finset.not_disjoint_iff.mpr
      ⟨s(a, z₁), hg1T, mem_triEdges_iff.mpr ⟨haz1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩⟩⟩
  have h2 : q₂ ∈ (sourcesOf O P).filter fun q => ¬ Disjoint (triEdges T) (triEdges q) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq2).1, Finset.not_disjoint_iff.mpr
      ⟨s(a, z₂), hg2T, mem_triEdges_iff.mpr ⟨haz2, by rw [hq2v]; simp, by rw [hq2v]; simp⟩⟩⟩
  have hsub : ({q₁, q₂} : Finset (UndirTri G)) ⊆
      (sourcesOf O P).filter fun q => ¬ Disjoint (triEdges T) (triEdges q) :=
    Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2)
  exact (Finset.card_pair hq12).symm.le.trans (Finset.card_le_card hsub)

end BoundaryFlipAndColoringCover

section BoundaryKonigAndColoringEngine

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Base edge set `B(O, A, P) := packEdges O ∪ packEdges A ∪ Q.image (baseOf O)` of size `3k + 2a + p`. -/
noncomputable def baseEdgesOf {G : SimpleGraph V} (O A P : Finset (UndirTri G)) : Finset (Sym2 V) :=
  packEdges O ∪ packEdges A ∪ (sourcesOf O P).image (baseOf O)

lemma baseEdgesOf_card {G : SimpleGraph V} {O A P : Finset (UndirTri G)}
    (hAdm : IsAdmTriple O A P) :
    (baseEdgesOf O A P).card = 3 * O.card + 2 * A.card + (sourcesOf O P).card := by
  let Q := sourcesOf O P
  have hdisj1 : Disjoint (packEdges O) (packEdges A \ packEdges O) := disjoint_sdiff_self_right
  have hAO_eq : packEdges O ∪ packEdges A = packEdges O ∪ (packEdges A \ packEdges O) := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hAdiff_card : (packEdges A \ packEdges O).card = 2 * A.card := by
    have heq : packEdges A \ packEdges O = A.biUnion fun α => triEdges α \ packEdges O := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_biUnion, mem_packEdges]
      constructor
      · rintro ⟨⟨α, hα, heα⟩, heO⟩; exact ⟨α, hα, heα, heO⟩
      · rintro ⟨α, hα, heα, heO⟩; exact ⟨⟨α, hα, heα⟩, heO⟩
    rw [heq, Finset.card_biUnion fun α₁ h1 α₂ h2 hne =>
      (hAdm.2.1.2 α₁ h1 α₂ h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset]
    calc ∑ α ∈ A, (triEdges α \ packEdges O).card = ∑ _α ∈ A, 2 := Finset.sum_congr rfl fun α hα => by
            have hs := Finset.card_sdiff_add_card_inter (triEdges α) (packEdges O)
            rw [triEdges_card α] at hs; have hob := hAdm.2.2.1 α hα; dsimp only [IsOneBlue] at hob; omega
      _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj2 : Disjoint (packEdges O ∪ packEdges A) (Q.image (baseOf O)) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
    have hqP := (Finset.mem_filter.mp hq).1
    have hq_or := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_union.mp h1 with hO | hA
    · exact baseOf_notMem_packEdges hq_or hO
    · exact Finset.disjoint_left.mp (hAdm.2.2.2.2 q hqP) (baseOf_mem_triEdges hq_or) hA
  have hQb_card : (Q.image (baseOf O)).card = Q.card := by
    rw [Finset.card_image_of_injOn]
    intro q₁ h1 q₂ h2 heq
    exact owner_unique_of_pairwiseDisjoint hAdm.2.2.2.1.2
      (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      (baseOf_mem_triEdges (Finset.mem_filter.mp h1).2)
      (heq ▸ baseOf_mem_triEdges (Finset.mem_filter.mp h2).2)
  dsimp only [baseEdgesOf]
  rw [Finset.card_union_of_disjoint hdisj2, hAO_eq, Finset.card_union_of_disjoint hdisj1,
    packEdges_card_of_packing hAdm.1, hAdiff_card, hQb_card]

/-- Predicate characterizing a dangerous boundary triangle `T` at position `α ∈ A`:
`T` is one-blue wrt `O`, avoids all spines and `qZero` gates, meets `α` (and no other `β ∈ A`),
and its third edge (outside `packEdges O ∪ triEdges α`) lies outside `baseEdgesOf O A P`. -/
def IsBdryTri {G : SimpleGraph V} (O A P : Finset (UndirTri G)) (spines : Finset (Sym2 V))
    (α T : UndirTri G) : Prop :=
  IsOneBlue O T ∧
  Disjoint (triEdges T) spines ∧
  ¬ Disjoint (triEdges T) (triEdges α) ∧
  (∀ β ∈ A, β ≠ α → Disjoint (triEdges T) (triEdges β)) ∧
  (∀ e ∈ triEdges T, e ∉ packEdges O → e ∉ triEdges α → e ∉ baseEdgesOf O A P) ∧
  Disjoint (triEdges T) ((qZero O A P).biUnion (blueEdgesOf O))

private lemma k4Free_untouched_donor_structure {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    (rootOf : ∀ α ∈ A, UndirTri G) (hrootO : ∀ α (hα : α ∈ A), rootOf α hα ∈ O)
    (spineOf : ∀ α ∈ A, Sym2 V)
    (hspA : ∀ α (hα : α ∈ A), spineOf α hα ∈ triEdges α)
    (hspR : ∀ α (hα : α ∈ A), spineOf α hα ∈ triEdges (rootOf α hα))
    (hspEq : ∀ α (hα : α ∈ A), triEdges α ∩ packEdges O = {spineOf α hα})
    (hα_disj_other : ∀ α (hα : α ∈ A), ∀ r ∈ O, r ≠ rootOf α hα → Disjoint (triEdges α) (triEdges r))
    (hα_ne_root : ∀ α (hα : α ∈ A), α ≠ rootOf α hα)
    (hroot_inj : ∀ α₁ (h1 : α₁ ∈ A) α₂ (h2 : α₂ ∈ A), rootOf α₁ h1 = rootOf α₂ h2 → α₁ = α₂)
    {α : UndirTri G} (hαA : α ∈ A)
    (hrα_unt : ∀ q ∈ sourcesOf O P, Disjoint (triEdges q) (triEdges (rootOf α hαA)))
    {T : UndirTri G} (hT : IsBdryTri O A P (packEdges A ∩ packEdges O) α T) :
    ∃ (eB eA em : Sym2 V) (q : UndirTri G),
      eB ∈ triEdges T ∧ eB ∈ packEdges O ∧
      eA ∈ triEdges T ∧ eA ∈ triEdges α ∧ eA ∉ packEdges O ∧
      em ∈ triEdges T ∧ em ∉ baseEdgesOf O A P ∧
      triEdges T = {eB, eA, em} ∧
      q ∈ sourcesOf O P ∧ q ∉ qZero O A P ∧ eB ∈ blueEdgesOf O q ∧
      (∀ f ∈ freePages O A P q, Disjoint (triEdges T) (triEdges f) ∧
        ∃ a b z y : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ y ∧ b ≠ y ∧ y ≠ z ∧
          baseOf O q = s(a, b) ∧ eB = s(a, z) ∧ q.1 = {a, b, z} ∧ f.1 = {a, b, y} ∧
          s(a, y) ∈ triEdges (rootOf α hαA)) := by
  have hAdm := hExt.1
  let Q := sourcesOf O P
  have hQ_pack : IsUndirTriPacking G (allUndirTris G) Q :=
    ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne =>
      hAdm.2.2.2.1.2 t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne⟩
  have hQ_H : ∀ q ∈ Q, Disjoint (triEdges q) (packEdges A) := fun q hq =>
    hAdm.2.2.2.2 q (Finset.mem_filter.mp hq).1
  have hQ_or : ∀ q ∈ Q, IsOneRed O q := fun q hq => (Finset.mem_filter.mp hq).2
  obtain ⟨eB, heBT_eq⟩ := Finset.card_eq_one.mp hT.1
  have heB_mem : eB ∈ triEdges T ∩ packEdges O := heBT_eq ▸ Finset.mem_singleton_self eB
  have heBT : eB ∈ triEdges T := (Finset.mem_inter.mp heB_mem).1
  have heBO : eB ∈ packEdges O := (Finset.mem_inter.mp heB_mem).2
  obtain ⟨eA, heAT, heAα⟩ := Finset.not_disjoint_iff.mp hT.2.2.1
  have heA_notO : eA ∉ packEdges O := fun hO =>
    Finset.disjoint_left.mp hT.2.1 heAT (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨α, hαA, heAα⟩, hO⟩)
  have heBA : eB ≠ eA := fun h => heA_notO (h ▸ heBO)
  have hrem_c1 : ((triEdges T).erase eB |>.erase eA).card = 1 := by
    have h1 := Finset.card_erase_of_mem heBT
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨heBA.symm, heAT⟩)
    have h3 := triEdges_card T; omega
  obtain ⟨em, hem_eq⟩ := Finset.card_eq_one.mp hrem_c1
  have hem_mem : em ∈ ((triEdges T).erase eB).erase eA := hem_eq ▸ Finset.mem_singleton_self em
  have hemA : em ≠ eA := (Finset.mem_erase.mp hem_mem).1
  have hemB : em ≠ eB := (Finset.mem_erase.mp (Finset.mem_erase.mp hem_mem).2).1
  have hemT : em ∈ triEdges T := (Finset.mem_erase.mp (Finset.mem_erase.mp hem_mem).2).2
  have hem_notO : em ∉ packEdges O := fun hO =>
    hemB (Finset.mem_singleton.mp (heBT_eq ▸ Finset.mem_inter.mpr ⟨hemT, hO⟩))
  have hem_notα : em ∉ triEdges α := fun hα' => by
    have hTne : T ≠ α := fun h => by
      subst T
      exact Finset.disjoint_left.mp hT.2.1 (hspA α hαA)
        (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨α, hαA, hspA α hαA⟩, mem_packEdges.mpr ⟨rootOf α hαA, hrootO α hαA, hspR α hαA⟩⟩)
    exact hTne (undirTri_unique_of_two_edges hemA hemT heAT hα' heAα)
  have hem_notB : em ∉ baseEdgesOf O A P := hT.2.2.2.2.1 em hemT hem_notO hem_notα
  have hTeq : triEdges T = {eB, eA, em} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    · rw [triEdges_card T, Finset.card_insert_of_notMem (by simp [heBA, hemB.symm]), Finset.card_pair hemA.symm]
  let rα := rootOf α hαA
  have hT_disj_rα : Disjoint (triEdges T) (triEdges rα) := by
    by_contra hnd
    have hsp_notT : spineOf α hαA ∉ triEdges T := fun h =>
      Finset.disjoint_left.mp hT.2.1 h (Finset.mem_inter.mpr
        ⟨mem_packEdges.mpr ⟨α, hαA, hspA α hαA⟩, mem_packEdges.mpr ⟨rα, hrootO α hαA, hspR α hαA⟩⟩)
    exact k4Free_no_tri_avoiding_spine hk4 (hα_ne_root α hαA) (hspA α hαA) (hspR α hαA) hsp_notT hT.2.2.1 hnd
  let O1 : Finset (UndirTri G) := insert α (O.erase rα)
  let A1 : Finset (UndirTri G) := insert rα (A.erase α)
  have hα_not_O : α ∉ O.erase rα := fun h => by
    obtain ⟨e, he⟩ := triEdges_nonempty α
    exact Finset.disjoint_left.mp (hα_disj_other α hαA α (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) he he
  have hrα_not_A : rα ∉ A.erase α := fun h => by
    have hne := (Finset.mem_erase.mp h).1; have hA' := (Finset.mem_erase.mp h).2
    have hne_r : rootOf rα hA' ≠ rα := fun h' => hne (hroot_inj rα hA' α hαA h')
    obtain ⟨e, he⟩ := triEdges_nonempty rα
    exact Finset.disjoint_left.mp (hα_disj_other rα hA' rα (hrootO α hαA) hne_r.symm) he he
  have hO1_pack : IsUndirTriPacking G (allUndirTris G) O1 := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    simp only [O1, Finset.mem_insert, Finset.mem_erase] at h1 h2
    rcases h1 with h1' | ⟨h1r, h1O⟩ <;> rcases h2 with h2' | ⟨h2r, h2O⟩
    all_goals try subst t₁
    all_goals try subst t₂
    · exact (hne rfl).elim
    · exact hα_disj_other α hαA _ h2O h2r
    · exact (hα_disj_other α hαA _ h1O h1r).symm
    · exact hAdm.1.2 _ h1O _ h2O hne
  have hA1_pack : IsUndirTriPacking G (allUndirTris G) A1 := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    simp only [A1, Finset.mem_insert, Finset.mem_erase] at h1 h2
    rcases h1 with h1' | ⟨h1α, h1A⟩ <;> rcases h2 with h2' | ⟨h2α, h2A⟩
    all_goals try subst t₁
    all_goals try subst t₂
    · exact (hne rfl).elim
    · exact (hα_disj_other _ h2A rα (hrootO α hαA) fun h => h2α (hroot_inj _ h2A α hαA h.symm)).symm
    · exact hα_disj_other _ h1A rα (hrootO α hαA) fun h => h1α (hroot_inj _ h1A α hαA h.symm)
    · exact hAdm.2.1.2 _ h1A _ h2A hne
  have hA1_ob : ∀ β ∈ A1, IsOneBlue O1 β := fun β hβ => by
    simp only [A1, Finset.mem_insert, Finset.mem_erase] at hβ
    rcases hβ with hβ' | ⟨hβα, hβA⟩
    · subst β
      have heq : triEdges rα ∩ packEdges O1 = {spineOf α hαA} := by
        ext e; simp only [Finset.mem_inter, mem_packEdges, O1, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨her, t, htα | ⟨htr, htO⟩, het⟩
          · subst t; exact Finset.mem_singleton.mp (hspEq α hαA ▸ Finset.mem_inter.mpr ⟨het, mem_packEdges.mpr ⟨rα, hrootO α hαA, her⟩⟩)
          · exact (Finset.disjoint_left.mp (hAdm.1.2 rα (hrootO α hαA) t htO htr.symm) her het).elim
        · rintro rfl; exact ⟨hspR α hαA, α, Or.inl rfl, hspA α hαA⟩
      dsimp only [IsOneBlue]; rw [heq, Finset.card_singleton]
    · have heq : triEdges β ∩ packEdges O1 = triEdges β ∩ packEdges O := by
        ext e; simp only [Finset.mem_inter, mem_packEdges, O1, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨heβ, t, htα | ⟨_, htO⟩, het⟩
          · subst t; exact (Finset.disjoint_left.mp (hAdm.2.1.2 β hβA α hαA hβα) heβ het).elim
          · exact ⟨heβ, t, htO, het⟩
        · rintro ⟨heβ, t, htO, het⟩
          refine ⟨heβ, t, Or.inr ⟨?_, htO⟩, het⟩
          rintro rfl
          exact Finset.disjoint_left.mp (hα_disj_other β hβA rα (hrootO α hαA)
            fun h => hβα (hroot_inj β hβA α hαA h.symm)) heβ het
      dsimp only [IsOneBlue]; rw [heq]; exact hAdm.2.2.1 β hβA
  have hO1_card : O1.card = O.card := by
    dsimp only [O1]; rw [Finset.card_insert_of_notMem hα_not_O, Finset.card_erase_of_mem (hrootO α hαA)]
    have hpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨rα, hrootO α hαA⟩; omega
  have hA1_card : A1.card = A.card := by
    dsimp only [A1]; rw [Finset.card_insert_of_notMem hrα_not_A, Finset.card_erase_of_mem hαA]
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨α, hαA⟩; omega
  have hT_H1 : Disjoint (triEdges T) (packEdges A1) := by
    rw [Finset.disjoint_left]; intro e heT heA1
    obtain ⟨β, hβ, heβ⟩ := mem_packEdges.mp heA1
    simp only [A1, Finset.mem_insert, Finset.mem_erase] at hβ
    rcases hβ with rfl | ⟨hβα, hβA⟩
    · exact Finset.disjoint_left.mp hT_disj_rα heT heβ
    · exact Finset.disjoint_left.mp (hT.2.2.2.1 β hβA hβα) heT heβ
  have hT_or1 : IsOneRed O1 T := by
    have heq : triEdges T ∩ packEdges O1 = {eB, eA} := by
      ext e; rw [Finset.mem_inter, hTeq]; simp only [Finset.mem_insert, Finset.mem_singleton, mem_packEdges, O1, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | rfl | rfl, t, rfl | ⟨_, htO⟩, het⟩
        all_goals
          first | exact Or.inl rfl | exact Or.inr rfl
                | exact (hem_notα het).elim | exact (hem_notO (mem_packEdges.mpr ⟨t, htO, het⟩)).elim
      · rintro (rfl | rfl)
        · obtain ⟨r, hrO, her⟩ := mem_packEdges.mp heBO
          exact ⟨Or.inl rfl, r, Or.inr ⟨fun h => Finset.disjoint_left.mp hT_disj_rα heBT (h ▸ her), hrO⟩, her⟩
        · exact ⟨Or.inr (Or.inl rfl), α, Or.inl rfl, heAα⟩
    dsimp only [IsOneRed]; rw [heq, Finset.card_pair heBA]
  have hQ_H1 : ∀ q ∈ Q, Disjoint (triEdges q) (packEdges A1) := fun q hq => by
    rw [Finset.disjoint_left]; intro e heq heA1
    obtain ⟨β, hβ, heβ⟩ := mem_packEdges.mp heA1
    simp only [A1, Finset.mem_insert, Finset.mem_erase] at hβ
    rcases hβ with rfl | ⟨_, hβA⟩
    · exact Finset.disjoint_left.mp (hrα_unt q hq) heq heβ
    · exact Finset.disjoint_left.mp (hQ_H q hq) heq (mem_packEdges.mpr ⟨β, hβA, heβ⟩)
  have hQ_or1 : ∀ q ∈ Q, IsOneRed O1 q := fun q hq => by
    have heq : triEdges q ∩ packEdges O1 = triEdges q ∩ packEdges O := by
      ext e; simp only [Finset.mem_inter, mem_packEdges, O1, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨heq', t, htα | ⟨_, htO⟩, het⟩
        · subst t; exact (Finset.disjoint_left.mp (hQ_H q hq) heq' (mem_packEdges.mpr ⟨α, hαA, het⟩)).elim
        · exact ⟨heq', t, htO, het⟩
      · rintro ⟨heq', t, htO, het⟩
        exact ⟨heq', t, Or.inr ⟨fun h => Finset.disjoint_left.mp (hrα_unt q hq) heq' (by dsimp only [rα] at h; rw [← h]; exact het), htO⟩, het⟩
    dsimp only [IsOneRed]; rw [heq]; exact hQ_or q hq
  have hex_q : ∃ q ∈ Q, eB ∈ blueEdgesOf O q := by
    by_contra hno; push Not at hno
    have hT_disjQ : ∀ q ∈ Q, Disjoint (triEdges T) (triEdges q) := fun q hq => by
      rw [Finset.disjoint_left]; intro e heT heq
      rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
      rcases heT with h | h | h
      · subst e; exact hno q hq (Finset.mem_inter.mpr ⟨heq, heBO⟩)
      · subst e; exact Finset.disjoint_left.mp (hQ_H q hq) heq (mem_packEdges.mpr ⟨α, hαA, heAα⟩)
      · subst e; exact hem_notB (by
          dsimp only [baseEdgesOf]
          by_cases hred : em = baseOf O q
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, hred.symm⟩)
          · have hm : em ∈ blueEdgesOf O q := by
              rw [blueEdgesOf_eq_erase (hQ_or q hq)]; exact Finset.mem_erase.mpr ⟨hred, heq⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hm).2))
    have hT_notQ : T ∉ Q := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp (hT_disjQ T h) he he
    have hQ1_pack : IsUndirTriPacking G (allUndirTris G) (insert T Q) := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact (hne rfl).elim
      · exact hT_disjQ t₂ h2'
      · exact (hT_disjQ t₁ h1').symm
      · exact hQ_pack.2 t₁ h1' t₂ h2' hne
    have hadm1 : IsAdmTriple O1 A1 (insert T Q) :=
      ⟨hO1_pack, hA1_pack, hA1_ob, hQ1_pack, fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht; exact hT_H1; exact hQ_H1 t ht⟩
    have hQ1_eq : sourcesOf O1 (insert T Q) = insert T Q := by
      ext t; simp only [sourcesOf, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro (rfl | ht); exact ⟨Or.inl rfl, hT_or1⟩; exact ⟨Or.inr ht, hQ_or1 t ht⟩
    have hle := hExt.2.2.2.1 O1 A1 (insert T Q) hadm1 hO1_card hA1_card
    dsimp only [Q] at hQ1_eq hT_notQ
    rw [hQ1_eq, Finset.card_insert_of_notMem hT_notQ] at hle; omega
  obtain ⟨q, hqQ, heBq⟩ := hex_q
  have hq_not0 : q ∉ qZero O A P := fun hq0 =>
    Finset.disjoint_left.mp hT.2.2.2.2.2 heBT (Finset.mem_biUnion.mpr ⟨q, hq0, heBq⟩)
  refine ⟨eB, eA, em, q, heBT, heBO, heAT, heAα, heA_notO, hemT, hem_notB, hTeq, hqQ, hq_not0, heBq, ?_⟩
  intro f hf
  obtain ⟨a, b, z, hab, haz, hbz, hbq, hqv, _, hblueq⟩ := unpack_oneRed (hQ_or q hqQ)
  have hex_abz : ∃ a' b' z' : V, a' ≠ b' ∧ a' ≠ z' ∧ b' ≠ z' ∧
      baseOf O q = s(a', b') ∧ eB = s(a', z') ∧ q.1 = {a', b', z'} := by
    rw [hblueq, Finset.mem_insert, Finset.mem_singleton] at heBq
    rcases heBq with rfl | rfl
    · exact ⟨b, a, z, hab.symm, hbz, haz, hbq.trans Sym2.eq_swap, rfl, by rw [hqv, Finset.insert_comm a b]⟩
    · exact ⟨a, b, z, hab, haz, hbz, hbq, rfl, hqv⟩
  obtain ⟨a', b', z', hab', haz', hbz', hbq', heB_eq, hqv'⟩ := hex_abz
  obtain ⟨y, _, hay', hby', hfv, hfe⟩ := undirTri_third_vertex (hbq' ▸ (Finset.mem_filter.mp hf).2.2.2.1)
  have hyz' : y ≠ z' := fun h => (Finset.mem_filter.mp hf).2.1 (Subtype.ext (by rw [hfv, hqv', h]))
  have hno_zy := k4Free_opposite_edge_absent hk4 hab' haz' hbz' hay' hby' hyz'.symm hqv' hfv
  have hT_nbq : s(a', b') ∉ triEdges T := fun h => by
    rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact baseOf_notMem_packEdges (hQ_or q hqQ) (hbq' ▸ h ▸ heBO)
    · exact Finset.disjoint_left.mp (hQ_H q hqQ) (hbq' ▸ baseOf_mem_triEdges (hQ_or q hqQ)) (mem_packEdges.mpr ⟨α, hαA, h ▸ heAα⟩)
    · exact hem_notB (h ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hqQ, hbq'⟩))
  have hT_disj_f : Disjoint (triEdges T) (triEdges f) := by
    rw [Finset.disjoint_left]; intro g hgT hgf
    rw [hfe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hgf
    rcases hgf with rfl | rfl | rfl
    · exact hT_nbq hgT
    · have hsub : ({a', z', b', y} : Finset V) ⊆ T.1 := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact (mem_triEdges_iff.mp (heB_eq ▸ heBT)).2.1
        · exact (mem_triEdges_iff.mp (heB_eq ▸ heBT)).2.2
        · exact (mem_triEdges_iff.mp hgT).2.1
        · exact (mem_triEdges_iff.mp hgT).2.2
      have hc4 : ({a', z', b', y} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [haz', hab', hay']),
          Finset.card_insert_of_notMem (by simp [hbz'.symm, hyz'.symm]), Finset.card_pair hby']
      have hle := Finset.card_le_card hsub; rw [hc4, T.2.1] at hle; omega
    · exact hno_zy (T.2.2 z' (mem_triEdges_iff.mp (heB_eq ▸ heBT)).2.2 y (mem_triEdges_iff.mp hgT).2.2 hyz'.symm)
  have hf_hit_rα : ¬ Disjoint (triEdges f) (triEdges rα) := by
    intro hf_disj_rα
    have hf_H1 : Disjoint (triEdges f) (packEdges A1) := by
      rw [Finset.disjoint_left]; intro e hef heA1
      obtain ⟨β, hβ, heβ⟩ := mem_packEdges.mp heA1
      simp only [A1, Finset.mem_insert, Finset.mem_erase] at hβ
      rcases hβ with rfl | ⟨_, hβA⟩
      · exact Finset.disjoint_left.mp hf_disj_rα hef heβ
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hf).2.2.1 hef (mem_packEdges.mpr ⟨β, hβA, heβ⟩)
    have hf_or1 : IsOneRed O1 f := by
      have heq : triEdges f ∩ packEdges O1 = triEdges f ∩ packEdges O := by
        ext e; simp only [Finset.mem_inter, mem_packEdges, O1, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hef, t, htα | ⟨_, htO⟩, het⟩
          · subst t; exact (Finset.disjoint_left.mp (Finset.mem_filter.mp hf).2.2.1 hef (mem_packEdges.mpr ⟨α, hαA, het⟩)).elim
          · exact ⟨hef, t, htO, het⟩
        · rintro ⟨hef, t, htO, het⟩
          exact ⟨hef, t, Or.inr ⟨fun h => Finset.disjoint_left.mp hf_disj_rα hef (h ▸ het), htO⟩, het⟩
      dsimp only [IsOneRed]; rw [heq]; exact (freePage_isOneRed (hQ_or q hqQ) hf).1
    have hT_disj_Qrest : ∀ q' ∈ Q.erase q, Disjoint (triEdges T) (triEdges q') := fun q' hq' => by
      rw [Finset.disjoint_left]; intro e heT heq'
      rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
      rcases heT with h | h | h
      · subst e; exact (Finset.mem_erase.mp hq').1 (owner_unique_of_pairwiseDisjoint hQ_pack.2
          (Finset.mem_erase.mp hq').2 hqQ heq' (Finset.mem_inter.mp heBq).1)
      · subst e; exact Finset.disjoint_left.mp (hQ_H q' (Finset.mem_erase.mp hq').2) heq' (mem_packEdges.mpr ⟨α, hαA, heAα⟩)
      · subst e; exact hem_notB (by
          dsimp only [baseEdgesOf]
          by_cases hred : em = baseOf O q'
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q', (Finset.mem_erase.mp hq').2, hred.symm⟩)
          · have hm : em ∈ blueEdgesOf O q' := by
              rw [blueEdgesOf_eq_erase (hQ_or q' (Finset.mem_erase.mp hq').2)]; exact Finset.mem_erase.mpr ⟨hred, heq'⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hm).2))
    have hf_disj_Qrest : ∀ q' ∈ Q.erase q, Disjoint (triEdges f) (triEdges q') := fun q' hq' =>
      freePage_disjoint_other_P hAdm hqQ hf (Finset.mem_filter.mp (Finset.mem_erase.mp hq').2).1 (Finset.mem_erase.mp hq').1
    have hT_ne_f : T ≠ f := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp hT_disj_f he (h ▸ he)
    have hT_not_Qr : T ∉ Q.erase q := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp (hT_disj_Qrest T h) he he
    have hf_not_Qr : f ∉ Q.erase q := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty f; exact Finset.disjoint_left.mp (hf_disj_Qrest f h) he he
    let Q1 : Finset (UndirTri G) := insert T (insert f (Q.erase q))
    have hQ1_pack : IsUndirTriPacking G (allUndirTris G) Q1 := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [Q1, Finset.mem_insert] at h1 h2
      rcases h1 with rfl | rfl | h1 <;> rcases h2 with rfl | rfl | h2
      all_goals
        first | exact (hne rfl).elim | exact hT_disj_f | exact hT_disj_f.symm
              | exact hT_disj_Qrest _ h2 | exact (hT_disj_Qrest _ h1).symm
              | exact hf_disj_Qrest _ h2 | exact (hf_disj_Qrest _ h1).symm
              | exact hQ_pack.2 _ (Finset.mem_erase.mp h1).2 _ (Finset.mem_erase.mp h2).2 hne
    have hadm1 : IsAdmTriple O1 A1 Q1 :=
      ⟨hO1_pack, hA1_pack, hA1_ob, hQ1_pack, fun t ht => by
        simp only [Q1, Finset.mem_insert] at ht
        rcases ht with rfl | rfl | ht
        · exact hT_H1
        · exact hf_H1
        · exact hQ_H1 t (Finset.mem_erase.mp ht).2⟩
    have hQ1_eq : sourcesOf O1 Q1 = Q1 := by
      ext t; simp only [sourcesOf, Finset.mem_filter, Q1, Finset.mem_insert]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro (rfl | rfl | ht)
        · exact ⟨Or.inl rfl, hT_or1⟩
        · exact ⟨Or.inr (Or.inl rfl), hf_or1⟩
        · exact ⟨Or.inr (Or.inr ht), hQ_or1 t (Finset.mem_erase.mp ht).2⟩
    have hQ1_card : Q1.card = Q.card + 1 := by
      dsimp only [Q1]
      rw [Finset.card_insert_of_notMem (by simp [hT_ne_f, hT_not_Qr]),
        Finset.card_insert_of_notMem hf_not_Qr, Finset.card_erase_of_mem hqQ]
      have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨q, hqQ⟩; omega
    have hle := hExt.2.2.2.1 O1 A1 Q1 hadm1 hO1_card hA1_card
    dsimp only [Q] at hQ1_card
    rw [hQ1_eq, hQ1_card] at hle; omega
  refine ⟨hT_disj_f, a', b', z', y, hab', haz', hbz', hay', hby', hyz', hbq', heB_eq, hqv', hfv, ?_⟩
  obtain ⟨ef, heff, hefrα⟩ := Finset.not_disjoint_iff.mp hf_hit_rα
  rw [hfe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heff
  rcases heff with rfl | rfl | rfl
  · exact (baseOf_notMem_packEdges (hQ_or q hqQ) (hbq' ▸ mem_packEdges.mpr ⟨rα, hrootO α hαA, hefrα⟩)).elim
  · exfalso
    have hsp_eq := hspA α hαA; have hsp_r := hspR α hαA
    generalize hsp_def : spineOf α hαA = sp at hsp_eq hsp_r
    induction sp using Sym2.ind with | h u₀ v₀ =>
    obtain ⟨w₀, hu0v0, hu0w0, hv0w0, hrαv, hrαe⟩ := undirTri_third_vertex hsp_r
    obtain ⟨x₀, _, hu0x0, hv0x0, hαv, hαe⟩ := undirTri_third_vertex hsp_eq
    have hxw0 : x₀ ≠ w₀ := fun h => hα_ne_root α hαA (Subtype.ext (by rw [hαv, hrαv, h]))
    have heA_ne_sp : eA ≠ s(u₀, v₀) := fun h =>
      heA_notO (h ▸ mem_packEdges.mpr ⟨rα, hrootO α hαA, hsp_r⟩)
    have heA_or : eA = s(v₀, x₀) ∨ eA = s(u₀, x₀) := by
      rw [hαe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heAα
      rcases heAα with h | h | h
      · exact (heA_ne_sp h).elim
      · exact Or.inl h
      · exact Or.inr h
    have hcontra_sub : ∀ (u₁ v₁ : V), u₁ ≠ v₁ → u₁ ≠ w₀ → v₁ ≠ w₀ → u₁ ≠ x₀ → v₁ ≠ x₀ →
        rα.1 = {u₁, v₁, w₀} → α.1 = {u₁, v₁, x₀} → eA = s(u₁, x₀) → False := by
      intro u₁ v₁ hu1v1 hu1w0 hv1w0 hu1x0 hv1x0 hr1v hα1v heA1
      have hb'_in : b' ∈ ({u₁, v₁, w₀} : Finset V) := hr1v ▸ (mem_triEdges_iff.mp hefrα).2.1
      have hy_in : y ∈ ({u₁, v₁, w₀} : Finset V) := hr1v ▸ (mem_triEdges_iff.mp hefrα).2.2
      have hsh : a' = u₁ ∨ a' = x₀ ∨ z' = u₁ ∨ z' = x₀ := by
        by_contra hno; push Not at hno
        have hsub : ({u₁, x₀, a', z'} : Finset V) ⊆ T.1 := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact (mem_triEdges_iff.mp (heA1 ▸ heAT)).2.1
          · exact (mem_triEdges_iff.mp (heA1 ▸ heAT)).2.2
          · exact (mem_triEdges_iff.mp (heB_eq ▸ heBT)).2.1
          · exact (mem_triEdges_iff.mp (heB_eq ▸ heBT)).2.2
        have hc4 : ({u₁, x₀, a', z'} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hu1x0, hno.1.symm, hno.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hno.2.1.symm, hno.2.2.2.symm]), Finset.card_pair haz']
        have hle := Finset.card_le_card hsub; rw [hc4, T.2.1] at hle; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'_in hy_in
      rcases hsh with rfl | rfl | rfl | rfl
      · exact baseOf_notMem_packEdges (hQ_or q hqQ) (hbq' ▸ mem_packEdges.mpr
          ⟨rα, hrootO α hαA, mem_triEdges_iff.mpr ⟨hab',
            by rw [hr1v]; exact Finset.mem_insert_self _ _,
            by rw [hr1v]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hb'_in⟩⟩)
      · rcases hb'_in with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (hQ_H q hqQ) (hbq' ▸ baseOf_mem_triEdges (hQ_or q hqQ))
            (mem_packEdges.mpr ⟨α, hαA, mem_triEdges_iff.mpr ⟨hab',
              by rw [hα1v]; simp, by rw [hα1v]; simp⟩⟩)
        · exact Finset.disjoint_left.mp (hQ_H q hqQ) (hbq' ▸ baseOf_mem_triEdges (hQ_or q hqQ))
            (mem_packEdges.mpr ⟨α, hαA, mem_triEdges_iff.mpr ⟨hab',
              by rw [hα1v]; simp, by rw [hα1v]; simp⟩⟩)
        · rcases hy_in with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hf).2.2.1
              (by rw [hfe]; simp)
              (mem_packEdges.mpr ⟨α, hαA, mem_triEdges_iff.mpr ⟨hay',
                by rw [hα1v]; simp, by rw [hα1v]; simp⟩⟩)
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hf).2.2.1
              (by rw [hfe]; simp)
              (mem_packEdges.mpr ⟨α, hαA, mem_triEdges_iff.mpr ⟨hay',
                by rw [hα1v]; simp, by rw [hα1v]; simp⟩⟩)
          · exact hby' rfl
      · exact Finset.disjoint_left.mp (hrα_unt q hqQ)
          (mem_triEdges_iff.mpr ⟨hbz', by rw [hqv']; simp, by rw [hqv']; simp⟩)
          (mem_triEdges_iff.mpr ⟨hbz',
            by rw [hr1v]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hb'_in,
            by rw [hr1v]; exact Finset.mem_insert_self _ _⟩)
      · rcases hb'_in with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (hQ_H q hqQ)
            (mem_triEdges_iff.mpr ⟨hbz', by rw [hqv']; simp, by rw [hqv']; simp⟩)
            (mem_packEdges.mpr ⟨α, hαA, mem_triEdges_iff.mpr ⟨hbz',
              by rw [hα1v]; simp, by rw [hα1v]; simp⟩⟩)
        · exact Finset.disjoint_left.mp (hQ_H q hqQ)
            (mem_triEdges_iff.mpr ⟨hbz', by rw [hqv']; simp, by rw [hqv']; simp⟩)
            (mem_packEdges.mpr ⟨α, hαA, mem_triEdges_iff.mpr ⟨hbz',
              by rw [hα1v]; simp, by rw [hα1v]; simp⟩⟩)
        · rcases hy_in with rfl | rfl | rfl
          · exact hno_zy (α.2.2 z' (by rw [hα1v]; simp) y (by rw [hα1v]; simp) hyz'.symm)
          · exact hno_zy (α.2.2 z' (by rw [hα1v]; simp) y (by rw [hα1v]; simp) hyz'.symm)
          · exact hby' rfl
    rcases heA_or with heA1 | heA1
    · exact hcontra_sub v₀ u₀ hu0v0.symm hv0w0 hu0w0 hv0x0 hu0x0
        (by rw [hrαv, Finset.insert_comm u₀ v₀]) (by rw [hαv, Finset.insert_comm u₀ v₀]) heA1
    · exact hcontra_sub u₀ v₀ hu0v0 hu0w0 hv0w0 hu0x0 hv0x0 hrαv hαv heA1
  · exact hefrα

private lemma k4Free_bdry_pos_rule {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    {α : UndirTri G} (hαA : α ∈ A) :
    ∃ r : Sym2 V × ((V → Bool) → Prop) × ℕ,
      r.1 ∈ G.edgeFinset ∧
      8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V ∧
      r.2.2 ≤ 4 ∧
      ∀ (c : V → Bool) (T : UndirTri G), IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
        (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
        r.2.1 c ∧ r.1 ∈ triEdges T := by
  have hAdm := hExt.1
  let spines : Finset (Sym2 V) := packEdges A ∩ packEdges O
  let bdrySet : Finset (UndirTri G) := (allUndirTris G).filter (IsBdryTri O A P spines α)
  by_cases hne : bdrySet.Nonempty
  · have hinter : ∀ T₁ ∈ bdrySet, ∀ T₂ ∈ bdrySet, ¬ Disjoint (triEdges T₁) (triEdges T₂) := by
      intro T₁ h1 T₂ h2 hdisj
      have hb1 := (Finset.mem_filter.mp h1).2; have hb2 := (Finset.mem_filter.mp h2).2
      have hT12 : T₁ ≠ T₂ := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty T₁; exact Finset.disjoint_left.mp hdisj he (h ▸ he)
      have hnot1 : T₁ ∉ A.erase α := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty T₁
        exact Finset.disjoint_left.mp (hb1.2.2.2.1 T₁ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) he he
      have hnot2 : T₂ ∉ A.erase α := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty T₂
        exact Finset.disjoint_left.mp (hb2.2.2.2.1 T₂ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) he he
      let A' := insert T₁ (insert T₂ (A.erase α))
      have hA'_pack : IsUndirTriPacking G (allUndirTris G) A' := by
        refine ⟨Finset.subset_univ _, fun t₁ ht1 t₂ ht2 htne => ?_⟩
        simp only [A', Finset.mem_insert, Finset.mem_erase] at ht1 ht2
        rcases ht1 with rfl | rfl | ⟨h1α, h1A⟩ <;> rcases ht2 with rfl | rfl | ⟨h2α, h2A⟩
        all_goals
          first | exact (htne rfl).elim | exact hdisj | exact hdisj.symm
                | exact hb1.2.2.2.1 _ h2A h2α | exact (hb1.2.2.2.1 _ h1A h1α).symm
                | exact hb2.2.2.2.1 _ h2A h2α | exact (hb2.2.2.2.1 _ h1A h1α).symm
                | exact hAdm.2.1.2 _ h1A _ h2A htne
      have hA'_ob : ∀ β ∈ A', IsOneBlue O β := fun β hβ => by
        simp only [A', Finset.mem_insert, Finset.mem_erase] at hβ
        rcases hβ with rfl | rfl | ⟨_, hβA⟩
        · exact hb1.1
        · exact hb2.1
        · exact hAdm.2.2.1 β hβA
      have hle := hExt.2.2.1 O A' ⟨hAdm.1, hA'_pack, hA'_ob, ⟨Finset.empty_subset _, by simp⟩, by simp⟩ rfl
      dsimp only [A'] at hle
      rw [Finset.card_insert_of_notMem (by simp [hT12, hnot1]), Finset.card_insert_of_notMem hnot2,
        Finset.card_erase_of_mem hαA] at hle
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨α, hαA⟩; omega
    obtain ⟨eStar, heStar⟩ := k4Free_pairwise_intersecting_common_edge hk4 hne hinter
    obtain ⟨T₀, hT₀⟩ := hne
    have heStar_G : eStar ∈ G.edgeFinset := triEdges_subset_edgeFinset T₀ (heStar T₀ hT₀)
    have heStar_nd : ¬ eStar.IsDiag := triEdges_not_isDiag (heStar T₀ hT₀)
    by_cases heB : eStar ∈ baseEdgesOf O A P
    · refine ⟨(eStar, fun c => ¬ isMonoEdge c eStar, 4), heStar_G, by simpa using card_boolFn_not_isMonoEdge heStar_nd, le_rfl,
        fun c T hT hnoM => ⟨fun hm => hnoM eStar (heStar T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)) hm heB,
          heStar T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩⟩
    · refine ⟨(eStar, fun c => isMonoEdge c eStar, 4), heStar_G, by simpa using card_boolFn_isMonoEdge heStar_nd, le_rfl,
        fun c T hT hnoM => ?_⟩
      have heStar_T : eStar ∈ triEdges T := heStar T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
      refine ⟨?_, heStar_T⟩
      obtain ⟨em, hemT, hemm⟩ := exists_monoEdge_of_tri c T
      have hem_notB : em ∉ baseEdgesOf O A P := hnoM em hemT hemm
      have hT_blue_inB : ∀ e ∈ triEdges T, e ∈ packEdges O → e ∈ baseEdgesOf O A P := fun e _ heO =>
        Finset.mem_union_left _ (Finset.mem_union_left _ heO)
      have hT_A_inB : ∀ e ∈ triEdges T, e ∈ triEdges α → e ∈ baseEdgesOf O A P := fun e _ heα =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (mem_packEdges.mpr ⟨α, hαA, heα⟩))
      obtain ⟨eO, heO⟩ := Finset.card_pos.mp (by rw [hT.1]; omega : 0 < (triEdges T ∩ packEdges O).card)
      obtain ⟨eα, heαT, heαα⟩ := Finset.not_disjoint_iff.mp hT.2.2.1
      have heO_ne_α : eO ≠ eα := fun h =>
        Finset.disjoint_left.mp hT.2.1 (Finset.mem_inter.mp heO).1
          (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨α, hαA, h ▸ heαα⟩, (Finset.mem_inter.mp heO).2⟩)
      have heO_ne_st : eO ≠ eStar := fun h => heB (h ▸ hT_blue_inB eO (Finset.mem_inter.mp heO).1 (Finset.mem_inter.mp heO).2)
      have heα_ne_st : eα ≠ eStar := fun h => heB (h ▸ hT_A_inB eα heαT heαα)
      have hTeq : triEdges T = {eO, eα, eStar} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl
          · exact (Finset.mem_inter.mp heO).1
          · exact heαT
          · exact heStar_T
        · rw [triEdges_card T, Finset.card_insert_of_notMem (by simp [heO_ne_α, heO_ne_st]), Finset.card_pair heα_ne_st]
      rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hemT
      rcases hemT with rfl | rfl | rfl
      · exact (hem_notB (hT_blue_inB _ (Finset.mem_inter.mp heO).1 (Finset.mem_inter.mp heO).2)).elim
      · exact (hem_notB (hT_A_inB _ heαT heαα)).elim
      · exact hemm
  · obtain ⟨e, he⟩ := triEdges_nonempty α
    refine ⟨(e, fun _ => False, 0), triEdges_subset_edgeFinset α he, by simp, by simp, fun _ T hT _ =>
      (hne ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩).elim⟩

private lemma k4Free_flip_untouched_subset {G : SimpleGraph V}
    {O A P : Finset (UndirTri G)} (hAdm : IsAdmTriple O A P)
    (rootOf : ∀ α ∈ A, UndirTri G) (hrootO : ∀ α (hα : α ∈ A), rootOf α hα ∈ O)
    (spineOf : ∀ α ∈ A, Sym2 V)
    (hspA : ∀ α (hα : α ∈ A), spineOf α hα ∈ triEdges α)
    (hspR : ∀ α (hα : α ∈ A), spineOf α hα ∈ triEdges (rootOf α hα))
    (hspEq : ∀ α (hα : α ∈ A), triEdges α ∩ packEdges O = {spineOf α hα})
    (hα_disj_other : ∀ α (hα : α ∈ A), ∀ r ∈ O, r ≠ rootOf α hα → Disjoint (triEdges α) (triEdges r))
    (hroot_inj : ∀ α₁ (h1 : α₁ ∈ A) α₂ (h2 : α₂ ∈ A), rootOf α₁ h1 = rootOf α₂ h2 → α₁ = α₂)
    {F : Finset (UndirTri G)} (hF_A : F ⊆ A)
    (hF_unt : ∀ α (hαF : α ∈ F), ∀ q ∈ sourcesOf O P, Disjoint (triEdges q) (triEdges (rootOf α (hF_A hαF)))) :
    let RF : Finset (UndirTri G) := F.attach.image fun α => rootOf α.1 (hF_A α.2)
    let OF : Finset (UndirTri G) := (O \ RF) ∪ F
    let AF : Finset (UndirTri G) := (A \ F) ∪ RF
    IsUndirTriPacking G (allUndirTris G) OF ∧ OF.card = O.card ∧
    IsUndirTriPacking G (allUndirTris G) AF ∧ AF.card = A.card ∧
    (∀ β ∈ AF, IsOneBlue OF β) ∧
    (∀ q ∈ sourcesOf O P, Disjoint (triEdges q) (packEdges AF) ∧ IsOneRed OF q) := by
  intro RF OF AF
  let Q := sourcesOf O P
  have hQ_H : ∀ q ∈ Q, Disjoint (triEdges q) (packEdges A) := fun q hq =>
    hAdm.2.2.2.2 q (Finset.mem_filter.mp hq).1
  have hQ_or : ∀ q ∈ Q, IsOneRed O q := fun q hq => (Finset.mem_filter.mp hq).2
  have hRF_O : RF ⊆ O := Finset.image_subset_iff.mpr fun α _ => hrootO α.1 _
  have hRF_card : RF.card = F.card := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => Subtype.ext (hroot_inj a.1 _ b.1 _ h)), Finset.card_attach]
  have hA_ne_O : ∀ α ∈ A, ∀ r ∈ O, α ≠ r := fun α hα r hr h => by
    have h1 := hAdm.2.2.1 α hα; dsimp only [IsOneBlue] at h1
    have hsub : triEdges α ⊆ triEdges α ∩ packEdges O := fun e he =>
      Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r, hr, h ▸ he⟩⟩
    have := (triEdges_card α).symm.le.trans (Finset.card_le_card hsub); omega
  have hOF_disj : Disjoint (O \ RF) F := Finset.disjoint_left.mpr fun t h1 h2 =>
    hA_ne_O t (hF_A h2) t (Finset.mem_sdiff.mp h1).1 rfl
  have hAF_disj : Disjoint (A \ F) RF := Finset.disjoint_left.mpr fun t h1 h2 =>
    hA_ne_O t (Finset.mem_sdiff.mp h1).1 t (hRF_O h2) rfl
  have hOF_pack : IsUndirTriPacking G (allUndirTris G) OF := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact hAdm.1.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne
    · exact (hα_disj_other t₂ (hF_A h2) t₁ (Finset.mem_sdiff.mp h1).1 fun h =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_image.mpr ⟨⟨t₂, h2⟩, Finset.mem_attach _ _, h.symm⟩)).symm
    · exact hα_disj_other t₁ (hF_A h1) t₂ (Finset.mem_sdiff.mp h2).1 fun h =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_image.mpr ⟨⟨t₁, h1⟩, Finset.mem_attach _ _, h.symm⟩)
    · exact hAdm.2.1.2 t₁ (hF_A h1) t₂ (hF_A h2) hne
  have hAF_pack : IsUndirTriPacking G (allUndirTris G) AF := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact hAdm.2.1.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne
    · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp h2
      exact hα_disj_other t₁ (Finset.mem_sdiff.mp h1).1 _ (hrootO α.1 _) fun h =>
        (Finset.mem_sdiff.mp h1).2 ((hroot_inj t₁ _ α.1 _ h.symm).symm ▸ α.2)
    · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp h1
      exact (hα_disj_other t₂ (Finset.mem_sdiff.mp h2).1 _ (hrootO α.1 _) fun h =>
        (Finset.mem_sdiff.mp h2).2 ((hroot_inj t₂ _ α.1 _ h.symm).symm ▸ α.2)).symm
    · exact hAdm.1.2 t₁ (hRF_O h1) t₂ (hRF_O h2) hne
  have hOF_card : OF.card = O.card := by
    dsimp only [OF]; rw [Finset.card_union_of_disjoint hOF_disj, Finset.card_sdiff_of_subset hRF_O, hRF_card]
    have := Finset.card_le_card hRF_O; omega
  have hAF_card : AF.card = A.card := by
    dsimp only [AF]; rw [Finset.card_union_of_disjoint hAF_disj, Finset.card_sdiff_of_subset hF_A, hRF_card]
    have := Finset.card_le_card hF_A; omega
  have hAF_ob : ∀ β ∈ AF, IsOneBlue OF β := fun β hβ => by
    rcases Finset.mem_union.mp hβ with hβ1 | hβ2
    · obtain ⟨hβA, hβnF⟩ := Finset.mem_sdiff.mp hβ1
      have heq : triEdges β ∩ packEdges OF = triEdges β ∩ packEdges O := by
        ext e; simp only [Finset.mem_inter, mem_packEdges, OF, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨heβ, t, ⟨htO, _⟩ | htF, het⟩
          · exact ⟨heβ, t, htO, het⟩
          · exact (Finset.disjoint_left.mp (hAdm.2.1.2 β hβA t (hF_A htF) fun h => hβnF (h ▸ htF)) heβ het).elim
        · rintro ⟨heβ, t, htO, het⟩
          refine ⟨heβ, t, Or.inl ⟨htO, fun htRF => ?_⟩, het⟩
          obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp htRF
          exact Finset.disjoint_left.mp (hα_disj_other β hβA (rootOf α.1 _) htO
            fun h => hβnF ((hroot_inj β hβA α.1 _ h.symm) ▸ α.2)) heβ het
      dsimp only [IsOneBlue]; rw [heq]; exact hAdm.2.2.1 β hβA
    · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hβ2
      have hαA := hF_A α.2
      have heq : triEdges (rootOf α.1 hαA) ∩ packEdges OF = {spineOf α.1 hαA} := by
        ext e; simp only [Finset.mem_inter, mem_packEdges, OF, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨her, t, ⟨htO, htnR⟩ | htF, het⟩
          · exact (Finset.disjoint_left.mp (hAdm.1.2 _ (hrootO α.1 hαA) t htO
              fun h => htnR (h ▸ Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩)) her het).elim
          · by_cases htα : t = α.1
            · subst htα
              exact Finset.mem_singleton.mp (hspEq α.1 hαA ▸ Finset.mem_inter.mpr
                ⟨het, mem_packEdges.mpr ⟨rootOf α.1 hαA, hrootO α.1 hαA, her⟩⟩)
            · exact (Finset.disjoint_left.mp (hα_disj_other t (hF_A htF) _ (hrootO α.1 hαA)
                fun h => htα (hroot_inj t _ α.1 _ h.symm)) het her).elim
        · rintro rfl; exact ⟨hspR α.1 hαA, α.1, Or.inr α.2, hspA α.1 hαA⟩
      dsimp only [IsOneBlue]; rw [heq, Finset.card_singleton]
  have hQ_surv : ∀ q ∈ Q, Disjoint (triEdges q) (packEdges AF) ∧ IsOneRed OF q := fun q hq => by
    have hq_disj_RF : ∀ r ∈ RF, Disjoint (triEdges q) (triEdges r) := fun r hr => by
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hr
      exact hF_unt α.1 α.2 q hq
    refine ⟨Finset.disjoint_left.mpr fun e heq heAF => ?_, ?_⟩
    · obtain ⟨β, hβ, heβ⟩ := mem_packEdges.mp heAF
      rcases Finset.mem_union.mp hβ with hβ1 | hβ2
      · exact Finset.disjoint_left.mp (hQ_H q hq) heq (mem_packEdges.mpr ⟨β, (Finset.mem_sdiff.mp hβ1).1, heβ⟩)
      · exact Finset.disjoint_left.mp (hq_disj_RF β hβ2) heq heβ
    · have heq : triEdges q ∩ packEdges OF = triEdges q ∩ packEdges O := by
        ext e; simp only [Finset.mem_inter, mem_packEdges, OF, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨heq', t, ⟨htO, _⟩ | htF, het⟩
          · exact ⟨heq', t, htO, het⟩
          · exact (Finset.disjoint_left.mp (hQ_H q hq) heq' (mem_packEdges.mpr ⟨t, hF_A htF, het⟩)).elim
        · rintro ⟨heq', t, htO, het⟩
          exact ⟨heq', t, Or.inl ⟨htO, fun htRF => Finset.disjoint_left.mp (hq_disj_RF t htRF) heq' het⟩, het⟩
      dsimp only [IsOneRed]; rw [heq]; exact hQ_or q hq
  exact ⟨hOF_pack, hOF_card, hAF_pack, hAF_card, hAF_ob, hQ_surv⟩

private lemma k4Free_qlink_card_le {G : SimpleGraph V}
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    (rootOf : ∀ α ∈ A, UndirTri G) (hrootO : ∀ α (hα : α ∈ A), rootOf α hα ∈ O)
    (hα_disj_other : ∀ α (hα : α ∈ A), ∀ r ∈ O, r ≠ rootOf α hα → Disjoint (triEdges α) (triEdges r))
    (hroot_inj : ∀ α₁ (h1 : α₁ ∈ A) α₂ (h2 : α₂ ∈ A), rootOf α₁ h1 = rootOf α₂ h2 → α₁ = α₂) :
    let Q := sourcesOf O P
    let A_touched : Finset (UndirTri G) := A.filter fun α =>
      ∃ hα : α ∈ A, ∃ q ∈ Q, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))
    let Q_link : Finset (UndirTri G) := Q.filter fun q =>
      ∃ α ∈ A, ∃ hα : α ∈ A, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))
    Q_link.card ≤ A_touched.card := by
  intro Q A_touched Q_link
  have hAdm := hExt.1
  have hQ_pack : IsUndirTriPacking G (allUndirTris G) Q :=
    ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne =>
      hAdm.2.2.2.1.2 t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne⟩
  have hQ_H : ∀ q ∈ Q, Disjoint (triEdges q) (packEdges A) := fun q hq =>
    hAdm.2.2.2.2 q (Finset.mem_filter.mp hq).1
  have hQ_or : ∀ q ∈ Q, IsOneRed O q := fun q hq => (Finset.mem_filter.mp hq).2
  have hex_r : ∀ q ∈ Q_link, ∃ α, ∃ (hαT : α ∈ A_touched), ¬ Disjoint (triEdges q) (triEdges (rootOf α (Finset.mem_filter.mp hαT).1)) := fun q hq => by
    obtain ⟨hqQ, α, hαA, _, hnd⟩ := Finset.mem_filter.mp hq
    exact ⟨α, Finset.mem_filter.mpr ⟨hαA, hαA, q, hqQ, hnd⟩, hnd⟩
  choose αOfQ hαOfQ_T hq_hit_r using hex_r
  by_cases hQne : Q_link.Nonempty
  · obtain ⟨q₀, hq0⟩ := hQne
    refine Finset.card_le_card_of_injOn (fun q => if h : q ∈ Q_link then αOfQ q h else αOfQ q₀ hq0) ?_ ?_
    · intro q hq; have hq' : q ∈ Q_link := Finset.mem_coe.mp hq
      simp only [hq', ↓reduceDIte, Finset.mem_coe]; exact hαOfQ_T q hq'
    · intro q₁ h1 q₂ h2 heq
      have h1' : q₁ ∈ Q_link := Finset.mem_coe.mp h1; have h2' : q₂ ∈ Q_link := Finset.mem_coe.mp h2
      simp only [h1', h2', ↓reduceDIte] at heq
      by_contra hqne
      let α := αOfQ q₁ h1'
      have hαA : α ∈ A := (Finset.mem_filter.mp (hαOfQ_T q₁ h1')).1
      let r := rootOf α hαA
      have hq1Q : q₁ ∈ Q := (Finset.mem_filter.mp h1').1
      have hq2Q : q₂ ∈ Q := (Finset.mem_filter.mp h2').1
      have hnd1 : ¬ Disjoint (triEdges q₁) (triEdges r) := hq_hit_r q₁ h1'
      have hnd2 : ¬ Disjoint (triEdges q₂) (triEdges r) := by
        have h := hq_hit_r q₂ h2'
        have hreq : ∀ (x y : UndirTri G) (hx : x ∈ A) (hy : y ∈ A), x = y → rootOf x hx = rootOf y hy := by
          rintro x _ hx hy rfl; rfl
        dsimp only [r, α]
        rw [← hreq (αOfQ q₂ h2') (αOfQ q₁ h1') _ hαA heq.symm]
        exact h
      let O'' : Finset (UndirTri G) := insert α (O.erase r)
      have hα_not_O : α ∉ O.erase r := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty α
        exact Finset.disjoint_left.mp (hα_disj_other α hαA α (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) he he
      have hO''_pack : IsUndirTriPacking G (allUndirTris G) O'' := by
        refine ⟨Finset.subset_univ _, fun t₁ ht1 t₂ ht2 htne => ?_⟩
        simp only [O'', Finset.mem_insert, Finset.mem_erase] at ht1 ht2
        rcases ht1 with rfl | ⟨h1r, h1O⟩ <;> rcases ht2 with rfl | ⟨h2r, h2O⟩
        · exact (htne rfl).elim
        · exact hα_disj_other α hαA _ h2O h2r
        · exact (hα_disj_other α hαA _ h1O h1r).symm
        · exact hAdm.1.2 _ h1O _ h2O htne
      have hO''_card : O''.card = O.card := by
        dsimp only [O'']; rw [Finset.card_insert_of_notMem hα_not_O, Finset.card_erase_of_mem (hrootO α hαA)]
        have hpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨r, hrootO α hαA⟩; omega
      let A'' : Finset (UndirTri G) := insert q₁ (insert q₂ (A.erase α))
      have hq1_not_A : q₁ ∉ A.erase α := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty q₁
        exact Finset.disjoint_left.mp (hQ_H q₁ hq1Q) he (mem_packEdges.mpr ⟨q₁, (Finset.mem_erase.mp h).2, he⟩)
      have hq2_not_A : q₂ ∉ A.erase α := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty q₂
        exact Finset.disjoint_left.mp (hQ_H q₂ hq2Q) he (mem_packEdges.mpr ⟨q₂, (Finset.mem_erase.mp h).2, he⟩)
      have hA''_pack : IsUndirTriPacking G (allUndirTris G) A'' := by
        refine ⟨Finset.subset_univ _, fun t₁ ht1 t₂ ht2 htne => ?_⟩
        simp only [A'', Finset.mem_insert, Finset.mem_erase] at ht1 ht2
        rcases ht1 with ht1' | ht1' | ⟨_, h1A⟩ <;> rcases ht2 with ht2' | ht2' | ⟨_, h2A⟩
        all_goals try subst t₁
        all_goals try subst t₂
        all_goals
          first | exact (htne rfl).elim
                | exact hQ_pack.2 _ hq1Q _ hq2Q hqne | exact (hQ_pack.2 _ hq1Q _ hq2Q hqne).symm
                | exact (hQ_H q₁ hq1Q).mono_right (fun e he => mem_packEdges.mpr ⟨_, h2A, he⟩)
                | exact ((hQ_H q₁ hq1Q).mono_right (fun e he => mem_packEdges.mpr ⟨_, h1A, he⟩)).symm
                | exact (hQ_H q₂ hq2Q).mono_right (fun e he => mem_packEdges.mpr ⟨_, h2A, he⟩)
                | exact ((hQ_H q₂ hq2Q).mono_right (fun e he => mem_packEdges.mpr ⟨_, h1A, he⟩)).symm
                | exact hAdm.2.1.2 _ h1A _ h2A htne
      have hq_ob : ∀ q ∈ Q, ¬ Disjoint (triEdges q) (triEdges r) → IsOneBlue O'' q := fun q hq hnd => by
        have hdisjα : Disjoint (triEdges q) (triEdges α) :=
          (hQ_H q hq).mono_right (fun e he => mem_packEdges.mpr ⟨α, hαA, he⟩)
        have heq_inter : triEdges q ∩ packEdges O'' = (triEdges q ∩ packEdges O) \ triEdges r := by
          ext e; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_packEdges, O'', Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨heq', t, rfl | ⟨htr, htO⟩, het⟩
            · exact (Finset.disjoint_left.mp hdisjα heq' het).elim
            · refine ⟨⟨heq', t, htO, het⟩, fun her => htr (owner_unique_of_pairwiseDisjoint hAdm.1.2 htO (hrootO α hαA) het her)⟩
          · rintro ⟨⟨heq', t, htO, het⟩, hnotr⟩
            exact ⟨heq', t, Or.inr ⟨fun h => hnotr (h ▸ het), htO⟩, het⟩
        have hqr_ne : q ≠ r := fun h => by
          have h1 := hQ_or q hq; dsimp only [IsOneRed] at h1
          have hsub : triEdges q ⊆ triEdges q ∩ packEdges O := fun e he =>
            Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨r, hrootO α hαA, h ▸ he⟩⟩
          have := (triEdges_card q).symm.le.trans (Finset.card_le_card hsub); omega
        have hqr_c1 : (triEdges q ∩ triEdges r).card = 1 := by
          apply le_antisymm (card_inter_triEdges_le_one hqr_ne)
          obtain ⟨e, h1, h2⟩ := Finset.not_disjoint_iff.mp hnd
          exact Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
        have hsub_r : triEdges q ∩ triEdges r ⊆ triEdges q ∩ packEdges O :=
          Finset.inter_subset_inter_left fun e he => mem_packEdges.mpr ⟨r, hrootO α hαA, he⟩
        have hrew : (triEdges q ∩ packEdges O) \ triEdges r = (triEdges q ∩ packEdges O) \ (triEdges q ∩ triEdges r) := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        dsimp only [IsOneBlue]
        rw [heq_inter, hrew, Finset.card_sdiff_of_subset hsub_r, hqr_c1, hQ_or q hq]
      have hA''_ob : ∀ β ∈ A'', IsOneBlue O'' β := fun β hβ => by
        simp only [A'', Finset.mem_insert, Finset.mem_erase] at hβ
        rcases hβ with hβ' | hβ' | ⟨hβα, hβA⟩
        · subst β; exact hq_ob q₁ hq1Q hnd1
        · subst β; exact hq_ob q₂ hq2Q hnd2
        · have hne_r : rootOf β hβA ≠ r := fun h => hβα (hroot_inj β hβA α hαA h)
          have heq_inter : triEdges β ∩ packEdges O'' = triEdges β ∩ packEdges O := by
            ext e; simp only [Finset.mem_inter, mem_packEdges, O'', Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨heβ, t, rfl | ⟨_, htO⟩, het⟩
              · exact (Finset.disjoint_left.mp (hAdm.2.1.2 β hβA α hαA hβα) heβ het).elim
              · exact ⟨heβ, t, htO, het⟩
            · rintro ⟨heβ, t, htO, het⟩
              refine ⟨heβ, t, Or.inr ⟨?_, htO⟩, het⟩
              rintro rfl; exact Finset.disjoint_left.mp (hα_disj_other β hβA r (hrootO α hαA) hne_r.symm) heβ het
          dsimp only [IsOneBlue]; rw [heq_inter]; exact hAdm.2.2.1 β hβA
      have hle := hExt.2.2.1 O'' A'' ⟨hO''_pack, hA''_pack, hA''_ob, ⟨Finset.empty_subset _, by simp⟩, by simp⟩ hO''_card
      dsimp only [A''] at hle
      rw [Finset.card_insert_of_notMem (by simp [hqne, hq1_not_A]), Finset.card_insert_of_notMem hq2_not_A,
        Finset.card_erase_of_mem hαA] at hle
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨α, hαA⟩; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hQne]

private lemma k4Free_qlink_bdry_rule {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    (rootOf : ∀ α ∈ A, UndirTri G) (hrootO : ∀ α (hα : α ∈ A), rootOf α hα ∈ O)
    (spineOf : ∀ α ∈ A, Sym2 V)
    (hspA : ∀ α (hα : α ∈ A), spineOf α hα ∈ triEdges α)
    (hspR : ∀ α (hα : α ∈ A), spineOf α hα ∈ triEdges (rootOf α hα))
    (hα_disj_other : ∀ α (hα : α ∈ A), ∀ r ∈ O, r ≠ rootOf α hα → Disjoint (triEdges α) (triEdges r))
    (huntouched_donor : ∀ α (hαU : α ∈ A \ A.filter fun α =>
        ∃ hα : α ∈ A, ∃ q ∈ sourcesOf O P, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα)))
      (T : UndirTri G), IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
      let hαA : α ∈ A := (Finset.mem_sdiff.mp hαU).1
      ∃ (eB eA em : Sym2 V) (q : UndirTri G),
        eB ∈ triEdges T ∧ eB ∈ packEdges O ∧
        eA ∈ triEdges T ∧ eA ∈ triEdges α ∧ eA ∉ packEdges O ∧
        em ∈ triEdges T ∧ em ∉ baseEdgesOf O A P ∧
        triEdges T = {eB, eA, em} ∧
        q ∈ sourcesOf O P ∧ q ∉ qZero O A P ∧ eB ∈ blueEdgesOf O q ∧
        (∀ f ∈ freePages O A P q, Disjoint (triEdges T) (triEdges f) ∧
          ∃ a b z y : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ y ∧ b ≠ y ∧ y ≠ z ∧
            baseOf O q = s(a, b) ∧ eB = s(a, z) ∧ q.1 = {a, b, z} ∧ f.1 = {a, b, y} ∧
            s(a, y) ∈ triEdges (rootOf α hαA)))
    (hdonor_pos_uniq : ∀ α₁ ∈ A \ A.filter (fun α =>
        ∃ hα : α ∈ A, ∃ q ∈ sourcesOf O P, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))),
      ∀ α₂ ∈ A \ A.filter (fun α =>
        ∃ hα : α ∈ A, ∃ q ∈ sourcesOf O P, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))),
      ∀ (T₁ T₂ : UndirTri G),
      IsBdryTri O A P (packEdges A ∩ packEdges O) α₁ T₁ →
      IsBdryTri O A P (packEdges A ∩ packEdges O) α₂ T₂ →
      ∀ eB, eB ∈ triEdges T₁ → eB ∈ triEdges T₂ → eB ∈ packEdges O → α₁ = α₂)
    {q : UndirTri G}
    (hqL : q ∈ (sourcesOf O P).filter fun q =>
      ∃ α ∈ A, ∃ hα : α ∈ A, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))) :
    let Q := sourcesOf O P
    let A_touched : Finset (UndirTri G) := A.filter fun α =>
      ∃ hα : α ∈ A, ∃ q ∈ Q, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))
    let A_untouched : Finset (UndirTri G) := A \ A_touched
    ∃ r : Sym2 V × ((V → Bool) → Prop) × ℕ,
      r.1 ∈ G.edgeFinset ∧
      8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V ∧
      r.2.2 ≤ 2 ∧
      ∀ (c : V → Bool) (α : UndirTri G), α ∈ A_untouched → ∀ (T : UndirTri G),
        IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
        (∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q) →
        (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
        r.2.1 c ∧ r.1 ∈ triEdges T := by
  intro Q A_touched A_untouched
  have hAdm := hExt.1
  let spines : Finset (Sym2 V) := packEdges A ∩ packEdges O
  have hQ_or : ∀ q ∈ Q, IsOneRed O q := fun q hq => (Finset.mem_filter.mp hq).2
  have hqQ : q ∈ Q := (Finset.mem_filter.mp hqL).1
  obtain ⟨_, β, hβA, _, hq_rβ⟩ := Finset.mem_filter.mp hqL
  have hno_rβ : ∀ (α : UndirTri G) (_ : α ∈ A_untouched) (T : UndirTri G), IsBdryTri O A P spines α T →
      ∀ eB ∈ triEdges T, eB ∈ triEdges (rootOf β hβA) → False := by
    intro α hαU T hT eB heBT heBrβ
    have hαA : α ∈ A := (Finset.mem_sdiff.mp hαU).1
    have hαβ : α ≠ β := fun h => by
      subst h; exact (Finset.mem_sdiff.mp hαU).2 (Finset.mem_filter.mpr ⟨hαA, hαA, q, hqQ, hq_rβ⟩)
    have hT_disj_Orest : ∀ r ∈ O.erase (rootOf β hβA), Disjoint (triEdges T) (triEdges r) := fun r hr => by
      rw [Finset.disjoint_left]; intro e heT her
      have heq : e = eB := Finset.card_le_one.mp (le_of_eq hT.1)
        e (Finset.mem_inter.mpr ⟨heT, mem_packEdges.mpr ⟨r, (Finset.mem_erase.mp hr).2, her⟩⟩)
        eB (Finset.mem_inter.mpr ⟨heBT, mem_packEdges.mpr ⟨rootOf β hβA, hrootO β hβA, heBrβ⟩⟩)
      exact (Finset.mem_erase.mp hr).1
        (owner_unique_of_pairwiseDisjoint hAdm.1.2 (Finset.mem_erase.mp hr).2 (hrootO β hβA) (heq ▸ her) heBrβ)
    have hT_disj_β : Disjoint (triEdges T) (triEdges β) := hT.2.2.2.1 β hβA hαβ.symm
    have hT_ne_β : T ≠ β := fun h => by obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp hT_disj_β he (h ▸ he)
    have hT_not_O : T ∉ O.erase (rootOf β hβA) := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp (hT_disj_Orest T h) he he
    have hβ_not_O : β ∉ O.erase (rootOf β hβA) := fun h => by
      obtain ⟨e, he⟩ := triEdges_nonempty β
      exact Finset.disjoint_left.mp (hα_disj_other β hβA β (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) he he
    have hpack : IsUndirTriPacking G (allUndirTris G) (insert T (insert β (O.erase (rootOf β hβA)))) := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [Finset.mem_insert] at h1 h2
      rcases h1 with h1' | h1' | h1 <;> rcases h2 with h2' | h2' | h2
      all_goals try subst t₁
      all_goals try subst t₂
      all_goals
        first | exact (hne rfl).elim | exact hT_disj_β | exact hT_disj_β.symm
              | exact hT_disj_Orest _ h2 | exact (hT_disj_Orest _ h1).symm
              | exact hα_disj_other β hβA _ (Finset.mem_erase.mp h2).2 (Finset.mem_erase.mp h2).1
              | exact (hα_disj_other β hβA _ (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h1).1).symm
              | exact hAdm.1.2 _ (Finset.mem_erase.mp h1).2 _ (Finset.mem_erase.mp h2).2 hne
    have hle := card_le_nuUndir hpack
    rw [Finset.card_insert_of_notMem (by simp [hT_ne_β, hT_not_O]), Finset.card_insert_of_notMem hβ_not_O,
      Finset.card_erase_of_mem (hrootO β hβA), hExt.2.1] at hle
    have hpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨rootOf β hβA, hrootO β hβA⟩; omega
  by_cases hex : ∃ α ∈ A_untouched, ∃ T : UndirTri G, IsBdryTri O A P spines α T ∧ ∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q
  · obtain ⟨α₀, hα0U, T₀, hT0, eB0, heB0T, heB0q⟩ := hex
    have huniq_T : ∀ α ∈ A_untouched, ∀ T : UndirTri G, IsBdryTri O A P spines α T →
        (∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q) → T = T₀ := by
      intro α hαU T hT ⟨eB, heBT, heBq⟩
      obtain ⟨g1, hg1q, hg1r⟩ := Finset.not_disjoint_iff.mp hq_rβ
      have hg1B : g1 ∈ blueEdgesOf O q := Finset.mem_inter.mpr ⟨hg1q, mem_packEdges.mpr ⟨rootOf β hβA, hrootO β hβA, hg1r⟩⟩
      have heB_ne : eB ≠ g1 := fun h => hno_rβ α hαU T hT eB heBT (h ▸ hg1r)
      have heB0_ne : eB0 ≠ g1 := fun h => hno_rβ α₀ hα0U T₀ hT0 eB0 heB0T (h ▸ hg1r)
      have hrem_c1 : ((blueEdgesOf O q).erase g1).card = 1 := by
        rw [Finset.card_erase_of_mem hg1B]
        dsimp only [blueEdgesOf]
        rw [hQ_or q hqQ]
      have heB_eq : eB = eB0 := Finset.card_le_one.mp (le_of_eq hrem_c1)
        eB (Finset.mem_erase.mpr ⟨heB_ne, heBq⟩) eB0 (Finset.mem_erase.mpr ⟨heB0_ne, heB0q⟩)
      subst heB_eq
      have hα_eq : α = α₀ := hdonor_pos_uniq α hαU α₀ hα0U T T₀ hT hT0 eB heBT heB0T (Finset.mem_inter.mp heBq).2
      subst hα_eq
      by_contra hTne
      have hαA : α ∈ A := (Finset.mem_sdiff.mp hαU).1
      obtain ⟨eA, heAT, heAα⟩ := Finset.not_disjoint_iff.mp hT.2.2.1
      obtain ⟨eA0, heA0T, heA0α⟩ := Finset.not_disjoint_iff.mp hT0.2.2.1
      have heA_ne_B : eA ≠ eB := fun h => Finset.disjoint_left.mp hT.2.1 heAT
        (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨α, hαA, heAα⟩, h ▸ (Finset.mem_inter.mp heBq).2⟩)
      have heA_ne_A0 : eA ≠ eA0 := fun h => hTne (undirTri_unique_of_two_edges heA_ne_B heAT heBT (h ▸ heA0T) heB0T)
      have hsp_eq := hspA α hαA; have hsp_r := hspR α hαA
      generalize hsp_def : spineOf α hαA = sp at hsp_eq hsp_r
      induction sp using Sym2.ind with | h u v =>
      obtain ⟨x, huv, hux, hvx, hαv, hαe⟩ := undirTri_third_vertex hsp_eq
      have heA_nosp : eA ≠ s(u, v) := fun h => Finset.disjoint_left.mp hT.2.1 heAT
        (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨α, hαA, heAα⟩, h ▸ mem_packEdges.mpr ⟨rootOf α hαA, hrootO α hαA, hsp_r⟩⟩)
      have heA0_nosp : eA0 ≠ s(u, v) := fun h => Finset.disjoint_left.mp hT0.2.1 heA0T
        (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨α, hαA, heA0α⟩, h ▸ mem_packEdges.mpr ⟨rootOf α hαA, hrootO α hαA, hsp_r⟩⟩)
      have heA0α_orig : eA0 ∈ triEdges α := heA0α
      rw [hαe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heAα heA0α
      have hpair_A : (eA = s(v, x) ∧ eA0 = s(u, x)) ∨ (eA = s(u, x) ∧ eA0 = s(v, x)) := by
        rcases heAα with h1 | h1 | h1 <;> rcases heA0α with h2 | h2 | h2
        all_goals first | exact (heA_nosp h1).elim | exact (heA0_nosp h2).elim
                        | exact (heA_ne_A0 (h1.trans h2.symm)).elim
                        | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
      induction eB using Sym2.ind with | h p₁ p₂ =>
      obtain ⟨w, w0, hp12, hp1w, hp2w, hp1w0, hp2w0, hww0, hTv, hT0v, _, _, hnoww0⟩ :=
        k4Free_shared_edge_unpack hk4 hTne heBT heB0T
      have hxT : x ∈ T.1 := by rcases hpair_A with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (mem_triEdges_iff.mp (h ▸ heAT)).2.2
      have hxT0 : x ∈ T₀.1 := by rcases hpair_A with ⟨_, h⟩ | ⟨_, h⟩ <;> exact (mem_triEdges_iff.mp (h ▸ heA0T)).2.2
      have hx_p : x = p₁ ∨ x = p₂ := by
        rw [hTv] at hxT; rw [hT0v] at hxT0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hxT0
        rcases hxT with rfl | rfl | rfl <;> rcases hxT0 with h | h | h
        all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact (hp1w h.symm).elim
                        | exact (hp2w h.symm).elim | exact (hww0 h).elim
      have huv_adj : G.Adj u v := α.2.2 u (by rw [hαv]; simp) v (by rw [hαv]; simp) huv
      have hbad : ∀ (r₁ r₂ : V), r₁ ≠ r₂ → r₁ ≠ w → r₂ ≠ w → r₁ ≠ w0 → r₂ ≠ w0 →
          T.1 = {r₁, r₂, w} → T₀.1 = {r₁, r₂, w0} → x = r₁ → False := by
        intro r₁ r₂ hr12 hr1w hr2w hr1w0 hr2w0 h1v h0v hxr
        subst hxr
        have heA_ne_r12 : ∀ e ∈ ({eA, eA0} : Finset (Sym2 V)), e ≠ s(x, r₂) := fun e he => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact fun h => heA_ne_B (h.trans (by
              have h1 : s(x, r₂) = s(p₁, p₂) := by
                rcases hx_p with h' | h'
                · have : r₂ = p₂ := by
                    have hm : r₂ ∈ ({p₁, p₂, w} : Finset V) := by rw [← hTv, h1v]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h'' | h'' | h''
                    · exact (hr12 (h'.trans h''.symm)).elim
                    · exact h''
                    · exact (hr2w h'').elim
                  rw [h', this]
                · have : r₂ = p₁ := by
                    have hm : r₂ ∈ ({p₁, p₂, w} : Finset V) := by rw [← hTv, h1v]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h'' | h'' | h''
                    · exact h''
                    · exact (hr12 (h'.trans h''.symm)).elim
                    · exact (hr2w h'').elim
                  rw [h', this, Sym2.eq_swap]
              exact h1))
          · exact fun h => Finset.disjoint_left.mp hT0.2.1 heA0T (Finset.mem_inter.mpr
              ⟨mem_packEdges.mpr ⟨α, hαA, heA0α_orig⟩, by
                have h1 : s(x, r₂) = s(p₁, p₂) := by
                  rcases hx_p with h' | h'
                  · have : r₂ = p₂ := by
                      have hm : r₂ ∈ ({p₁, p₂, w} : Finset V) := by rw [← hTv, h1v]; simp
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                      rcases hm with h'' | h'' | h'' <;> first | exact (hr12 (h'.trans h''.symm)).elim | exact h'' | exact (hr2w h'').elim
                    rw [h', this]
                  · have : r₂ = p₁ := by
                      have hm : r₂ ∈ ({p₁, p₂, w} : Finset V) := by rw [← hTv, h1v]; simp
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                      rcases hm with h'' | h'' | h'' <;> first | exact h'' | exact (hr12 (h'.trans h''.symm)).elim | exact (hr2w h'').elim
                    rw [h', this, Sym2.eq_swap]
                rw [h, h1]; exact (Finset.mem_inter.mp heBq).2⟩)
        rcases hpair_A with ⟨hA, hA0⟩ | ⟨hA, hA0⟩
        · have hvT : v ∈ ({x, r₂, w} : Finset V) := by rw [← h1v]; exact (mem_triEdges_iff.mp (hA ▸ heAT)).2.1
          have huT0 : u ∈ ({x, r₂, w0} : Finset V) := by rw [← h0v]; exact (mem_triEdges_iff.mp (hA0 ▸ heA0T)).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvT huT0
          have hvw : v = w := by
            rcases hvT with rfl | rfl | rfl
            · exact (hvx rfl).elim
            · exact (heA_ne_r12 eA (by simp) (hA.trans Sym2.eq_swap)).elim
            · rfl
          have huw0 : u = w0 := by
            rcases huT0 with rfl | rfl | rfl
            · exact (hux rfl).elim
            · exact (heA_ne_r12 eA0 (by simp) (hA0.trans Sym2.eq_swap)).elim
            · rfl
          exact hnoww0 (hvw ▸ huw0 ▸ huv_adj.symm)
        · have huT : u ∈ ({x, r₂, w} : Finset V) := by rw [← h1v]; exact (mem_triEdges_iff.mp (hA ▸ heAT)).2.1
          have hvT0 : v ∈ ({x, r₂, w0} : Finset V) := by rw [← h0v]; exact (mem_triEdges_iff.mp (hA0 ▸ heA0T)).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at huT hvT0
          have huw : u = w := by
            rcases huT with rfl | rfl | rfl
            · exact (hux rfl).elim
            · exact (heA_ne_r12 eA (by simp) (hA.trans Sym2.eq_swap)).elim
            · rfl
          have hvw0 : v = w0 := by
            rcases hvT0 with rfl | rfl | rfl
            · exact (hvx rfl).elim
            · exact (heA_ne_r12 eA0 (by simp) (hA0.trans Sym2.eq_swap)).elim
            · rfl
          exact hnoww0 (huw ▸ hvw0 ▸ huv_adj)
      rcases hx_p with hx1 | hx2
      · exact hbad p₁ p₂ hp12 hp1w hp2w hp1w0 hp2w0 hTv hT0v hx1
      · exact hbad p₂ p₁ hp12.symm hp2w hp1w hp2w0 hp1w0
          (by rw [hTv, Finset.insert_comm p₁ p₂]) (by rw [hT0v, Finset.insert_comm p₁ p₂]) hx2
    obtain ⟨eB', eA', em', _, heB'T, heB'O, heA'T, heA'α, _, hem'T, hem'nB, hT0e, _, _, _, _⟩ :=
      huntouched_donor α₀ hα0U T₀ hT0
    generalize hem_def : em' = em0 at hem'T hem'nB hT0e
    induction em0 using Sym2.ind with | h x y =>
    obtain ⟨w, hxy, hxw, hyw, hT0v, hT0e'⟩ := undirTri_third_vertex hem'T
    refine ⟨(s(x, y), fun c => c w ≠ c x ∧ c w ≠ c y, 2), triEdges_subset_edgeFinset T₀ hem'T, ?_, le_rfl,
      fun c α hαU T hT hexB hnoM => ?_⟩
    · dsimp only
      have h := card_boolFn_ne_both hxw.symm hyw.symm hxy
      have hfeq : (Finset.univ.filter fun c : V → Bool => c w ≠ c x ∧ c w ≠ c y).card =
          (@Finset.filter (V → Bool) (fun c => c w ≠ c x ∧ c w ≠ c y) (Classical.decPred _) Finset.univ).card :=
        congrArg Finset.card (by ext c; simp)
      rw [← hfeq]; omega
    · have hTeq : T = T₀ := huniq_T α hαU T hT hexB
      subst T
      have hB_in : eB' ∈ baseEdgesOf O A P := Finset.mem_union_left _ (Finset.mem_union_left _ heB'O)
      have hA_in : eA' ∈ baseEdgesOf O A P := Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_packEdges.mpr ⟨α₀, (Finset.mem_sdiff.mp hα0U).1, heA'α⟩))
      have hxw_in : s(x, w) ∈ baseEdgesOf O A P := by
        have hm : s(x, w) ∈ triEdges T₀ := by rw [hT0e']; simp
        rw [hT0e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h ▸ hB_in
        · exact h ▸ hA_in
        · exact False.elim (by rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hyw h'.symm; exact hxy h'])
      have hyw_in : s(y, w) ∈ baseEdgesOf O A P := by
        have hm : s(y, w) ∈ triEdges T₀ := by rw [hT0e']; simp
        rw [hT0e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h ▸ hB_in
        · exact h ▸ hA_in
        · exact False.elim (by rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact hxy h'.symm; exact hxw h'.symm])
      refine ⟨⟨fun h => hnoM s(x, w) (by rw [hT0e']; simp) (by rw [isMonoEdge_mk]; exact h.symm) hxw_in,
               fun h => hnoM s(y, w) (by rw [hT0e']; simp) (by rw [isMonoEdge_mk]; exact h.symm) hyw_in⟩, hem'T⟩
  · obtain ⟨e, he⟩ := triEdges_nonempty q
    refine ⟨(e, fun _ => False, 0), triEdges_subset_edgeFinset q he, by simp, by simp,
      fun _ α hαU T hT hexB _ => (hex ⟨α, hαU, T, hT, hexB⟩).elim⟩

private lemma k4Free_boundary_simultaneous_flip {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    (rootOf : ∀ α ∈ A, UndirTri G) (hrootO : ∀ α (hα : α ∈ A), rootOf α hα ∈ O)
    (spineOf : ∀ α ∈ A, Sym2 V)
    (hspA : ∀ α (hα : α ∈ A), spineOf α hα ∈ triEdges α)
    (hspR : ∀ α (hα : α ∈ A), spineOf α hα ∈ triEdges (rootOf α hα))
    (hspEq : ∀ α (hα : α ∈ A), triEdges α ∩ packEdges O = {spineOf α hα})
    (hα_disj_other : ∀ α (hα : α ∈ A), ∀ r ∈ O, r ≠ rootOf α hα → Disjoint (triEdges α) (triEdges r))
    (hroot_inj : ∀ α₁ (h1 : α₁ ∈ A) α₂ (h2 : α₂ ∈ A), rootOf α₁ h1 = rootOf α₂ h2 → α₁ = α₂)
    (huntouched_donor : ∀ α (hαU : α ∈ A \ A.filter fun α =>
        ∃ hα : α ∈ A, ∃ q ∈ sourcesOf O P, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα)))
      (T : UndirTri G), IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
      let hαA : α ∈ A := (Finset.mem_sdiff.mp hαU).1
      ∃ (eB eA em : Sym2 V) (q : UndirTri G),
        eB ∈ triEdges T ∧ eB ∈ packEdges O ∧
        eA ∈ triEdges T ∧ eA ∈ triEdges α ∧ eA ∉ packEdges O ∧
        em ∈ triEdges T ∧ em ∉ baseEdgesOf O A P ∧
        triEdges T = {eB, eA, em} ∧
        q ∈ sourcesOf O P ∧ q ∉ qZero O A P ∧ eB ∈ blueEdgesOf O q ∧
        (∀ f ∈ freePages O A P q, Disjoint (triEdges T) (triEdges f) ∧
          ∃ a b z y : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ y ∧ b ≠ y ∧ y ≠ z ∧
            baseOf O q = s(a, b) ∧ eB = s(a, z) ∧ q.1 = {a, b, z} ∧ f.1 = {a, b, y} ∧
            s(a, y) ∈ triEdges (rootOf α hαA)))
    {ι : Type*} [DecidableEq ι] (M_bdry : Finset ι)
    (mα : ∀ x ∈ M_bdry, UndirTri G)
    (hmαU : ∀ x (hx : x ∈ M_bdry), mα x hx ∈ A \ A.filter fun α =>
        ∃ hα : α ∈ A, ∃ q ∈ sourcesOf O P, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα)))
    (mT : ∀ x ∈ M_bdry, UndirTri G)
    (mq : ∀ x ∈ M_bdry, UndirTri G)
    (hmT : ∀ x (hx : x ∈ M_bdry), IsBdryTri O A P (packEdges A ∩ packEdges O) (mα x hx) (mT x hx))
    (hmq : ∀ x (hx : x ∈ M_bdry), mq x hx ∈ sourcesOf O P \ (sourcesOf O P).filter fun q =>
        ∃ α ∈ A, ∃ hα : α ∈ A, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα)))
    (hmEB : ∀ x (hx : x ∈ M_bdry), ∃ eB ∈ triEdges (mT x hx), eB ∈ blueEdgesOf O (mq x hx))
    (hmα_inj : ∀ x (hx : x ∈ M_bdry) y (hy : y ∈ M_bdry), mα x hx = mα y hy → x = y)
    (hmT_disj : ∀ x (hx : x ∈ M_bdry) y (hy : y ∈ M_bdry), x ≠ y →
      Disjoint (triEdges (mT x hx)) (triEdges (mT y hy))) :
    let Q := sourcesOf O P
    let pairedRoots := O.filter fun r => ∃ α ∈ A, ¬ Disjoint (triEdges r) (triEdges α)
    let u := (pairedRoots.filter fun r => ∃ q ∈ Q, ¬ Disjoint (triEdges r) (triEdges q)).card
    tauUndir G (allUndirTris G) + 2 * A.card + u + M_bdry.card ≤ 3 * O.card ∧
    (W5Free G (allUndirTris G) →
      tauUndir G (allUndirTris G) + 2 * A.card + 2 * u + 2 * M_bdry.card ≤ 3 * O.card) := by
  intro Q pairedRoots u
  have hAdm := hExt.1
  have hQ_pack : IsUndirTriPacking G (allUndirTris G) Q :=
    ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne =>
      hAdm.2.2.2.1.2 t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne⟩
  have hQ_H : ∀ q ∈ Q, Disjoint (triEdges q) (packEdges A) := fun q hq =>
    hAdm.2.2.2.2 q (Finset.mem_filter.mp hq).1
  have hQ_or : ∀ q ∈ Q, IsOneRed O q := fun q hq => (Finset.mem_filter.mp hq).2
  let A_touched : Finset (UndirTri G) := A.filter fun α =>
    ∃ hα : α ∈ A, ∃ q ∈ Q, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))
  let A_untouched : Finset (UndirTri G) := A \ A_touched
  let Q_link : Finset (UndirTri G) := Q.filter fun q =>
    ∃ α ∈ A, ∃ hα : α ∈ A, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))
  let FM : Finset (UndirTri G) := M_bdry.attach.image fun x => mα x.1 x.2
  have hFM_sub : FM ⊆ A_untouched := Finset.image_subset_iff.mpr fun x _ => hmαU x.1 x.2
  have hFM_card : FM.card = M_bdry.card := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => Subtype.ext (hmα_inj x.1 x.2 y.1 y.2 h)), Finset.card_attach]
  obtain ⟨hO'_pack, hO'_card, hA'_pack, hA'_card, hA'_ob, hQ_surv⟩ :=
    k4Free_flip_untouched_subset hAdm rootOf hrootO spineOf hspA hspR hspEq hα_disj_other hroot_inj
      (hFM_sub.trans Finset.sdiff_subset)
      (fun α hαF q hq => by
        by_contra hnd
        have hmem : α ∈ A_touched := Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (hFM_sub hαF)).1, (Finset.mem_sdiff.mp (hFM_sub hαF)).1, q, hq, hnd⟩
        exact (Finset.mem_sdiff.mp (hFM_sub hαF)).2 hmem)
  let RFM := FM.attach.image fun α => rootOf α.1 (Finset.mem_sdiff.mp (hFM_sub α.2)).1
  let O' := (O \ RFM) ∪ FM
  let A' := (A \ FM) ∪ RFM
  let qRem : Finset (UndirTri G) := M_bdry.attach.image fun x => mq x.1 x.2
  let TAdd : Finset (UndirTri G) := M_bdry.attach.image fun x => mT x.1 x.2
  let Q' : Finset (UndirTri G) := (Q \ qRem) ∪ TAdd
  have hmT_full : ∀ x (hx : x ∈ M_bdry),
      Disjoint (triEdges (mT x hx)) (packEdges A') ∧ IsOneRed O' (mT x hx) ∧
      ∀ q' ∈ Q \ qRem, Disjoint (triEdges (mT x hx)) (triEdges q') := by
    intro x hx
    obtain ⟨eBx, eAx, emx, qx, heBxT, heBxO, heAxT, heAxα, heAx_nO, hemxT, hemx_nB, hTx_eq, hqxQ, _, heBxq, _⟩ :=
      huntouched_donor (mα x hx) (hmαU x hx) (mT x hx) (hmT x hx)
    have hqx_eq : qx = mq x hx := by
      obtain ⟨eB', heB'T, heB'q⟩ := hmEB x hx
      have h1 : eBx = eB' := Finset.card_le_one.mp (le_of_eq (hmT x hx).1)
        eBx (Finset.mem_inter.mpr ⟨heBxT, heBxO⟩) eB' (Finset.mem_inter.mpr ⟨heB'T, (Finset.mem_inter.mp heB'q).2⟩)
      exact owner_unique_of_pairwiseDisjoint hQ_pack.2 hqxQ (Finset.mem_sdiff.mp (hmq x hx)).1
        (Finset.mem_inter.mp heBxq).1 (h1 ▸ (Finset.mem_inter.mp heB'q).1)
    have hTx_disj_RF : ∀ r ∈ RFM, Disjoint (triEdges (mT x hx)) (triEdges r) := fun r hr => by
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.disjoint_left]; intro e heT her
      rw [hTx_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
      rcases heT with h | h | h
      · rw [h] at her
        exact (Finset.mem_sdiff.mp (hFM_sub α.2)).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (hFM_sub α.2)).1, (Finset.mem_sdiff.mp (hFM_sub α.2)).1, qx, hqxQ,
            Finset.not_disjoint_iff.mpr ⟨eBx, (Finset.mem_inter.mp heBxq).1, her⟩⟩)
      · rw [h] at her
        exact heAx_nO (mem_packEdges.mpr ⟨rootOf α.1 _, hrootO α.1 _, her⟩)
      · rw [h] at her
        exact hemx_nB (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_packEdges.mpr ⟨rootOf α.1 _, hrootO α.1 _, her⟩)))
    refine ⟨Finset.disjoint_left.mpr fun e heT heAF => ?_, ?_, fun q' hq' => ?_⟩
    · obtain ⟨β, hβ, heβ⟩ := mem_packEdges.mp heAF
      rcases Finset.mem_union.mp hβ with hβ1 | hβ2
      · exact Finset.disjoint_left.mp ((hmT x hx).2.2.2.1 β (Finset.mem_sdiff.mp hβ1).1
          fun h => (Finset.mem_sdiff.mp hβ1).2 (h ▸ Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)) heT heβ
      · exact Finset.disjoint_left.mp (hTx_disj_RF β hβ2) heT heβ
    · have heq : triEdges (mT x hx) ∩ packEdges O' = {eBx, eAx} := by
        ext e; rw [Finset.mem_inter, hTx_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, mem_packEdges, O', Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨rfl | rfl | rfl, t, ⟨htO, _⟩ | htF, het⟩
          all_goals
            first | exact Or.inl rfl | exact Or.inr rfl
                  | exact (hemx_nB (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_packEdges.mpr ⟨t, htO, het⟩)))).elim
                  | exact (hemx_nB (Finset.mem_union_left _ (Finset.mem_union_right _
                      (mem_packEdges.mpr ⟨t, (Finset.mem_sdiff.mp (hFM_sub htF)).1, het⟩)))).elim
        · rintro (rfl | rfl)
          · obtain ⟨r, hrO, her⟩ := mem_packEdges.mp heBxO
            exact ⟨Or.inl rfl, r, Or.inl ⟨hrO, fun hrRF => Finset.disjoint_left.mp (hTx_disj_RF r hrRF) heBxT her⟩, her⟩
          · exact ⟨Or.inr (Or.inl rfl), mα x hx, Or.inr (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩), heAxα⟩
      have hne_BA : eBx ≠ eAx := fun h => heAx_nO (h ▸ heBxO)
      dsimp only [IsOneRed]; rw [heq, Finset.card_pair hne_BA]
    · rw [Finset.disjoint_left]; intro e heT heq'
      rw [hTx_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
      rcases heT with h | h | h
      · rw [h] at heq'
        have hq'x : q' = mq x hx :=
          (owner_unique_of_pairwiseDisjoint hQ_pack.2 (Finset.mem_sdiff.mp hq').1 hqxQ heq' (Finset.mem_inter.mp heBxq).1).trans hqx_eq
        exact (Finset.mem_sdiff.mp hq').2 (hq'x ▸ Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
      · rw [h] at heq'
        exact Finset.disjoint_left.mp (hQ_H q' (Finset.mem_sdiff.mp hq').1) heq'
          (mem_packEdges.mpr ⟨mα x hx, (Finset.mem_sdiff.mp (hmαU x hx)).1, heAxα⟩)
      · rw [h] at heq'
        exact hemx_nB (by
          by_cases hred : emx = baseOf O q'
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q', (Finset.mem_sdiff.mp hq').1, hred.symm⟩)
          · have hm : emx ∈ blueEdgesOf O q' := by
              rw [blueEdgesOf_eq_erase (hQ_or q' (Finset.mem_sdiff.mp hq').1)]; exact Finset.mem_erase.mpr ⟨hred, heq'⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hm).2))
  have hQ'_pack : IsUndirTriPacking G (allUndirTris G) Q' := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact hQ_pack.2 t₁ (Finset.mem_sdiff.mp h1).1 t₂ (Finset.mem_sdiff.mp h2).1 hne
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2; exact ((hmT_full x.1 x.2).2.2 t₁ h1).symm
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; exact (hmT_full x.1 x.2).2.2 t₂ h2
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h2
      exact hmT_disj x.1 x.2 y.1 y.2 fun h => hne (by have : x = y := Subtype.ext h; subst this; rfl)
  have hQ'_H : ∀ q ∈ Q', Disjoint (triEdges q) (packEdges A') := fun q hq => by
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact (hQ_surv q (Finset.mem_sdiff.mp h1).1).1
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2; exact (hmT_full x.1 x.2).1
  have hQ'_or : ∀ q ∈ Q', IsOneRed O' q := fun q hq => by
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact (hQ_surv q (Finset.mem_sdiff.mp h1).1).2
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2; exact (hmT_full x.1 x.2).2.1
  let oldTouched := pairedRoots.filter fun r => ∃ q ∈ Q, ¬ Disjoint (triEdges r) (triEdges q)
  let newTouched := (O'.filter fun r => ∃ α ∈ A', ¬ Disjoint (triEdges r) (triEdges α)).filter
    fun r => ∃ q ∈ Q', ¬ Disjoint (triEdges r) (triEdges q)
  have hu_plus_μ : u + M_bdry.card ≤ newTouched.card := by
    have hold_sub : oldTouched ⊆ newTouched := fun r hr => by
      obtain ⟨hrp, q, hqQ, hqr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrO, α, hαA, hrα⟩ := Finset.mem_filter.mp hrp
      have hα_eq_r : r = rootOf α hαA := by
        by_contra hne; exact hrα (hα_disj_other α hαA r hrO hne).symm
      have hα_T : α ∈ A_touched := Finset.mem_filter.mpr ⟨hαA, hαA, q, hqQ, fun h => hqr (hα_eq_r ▸ h.symm)⟩
      have hα_notFM : α ∉ FM := fun h => (Finset.mem_sdiff.mp (hFM_sub h)).2 hα_T
      have hr_notRFM : r ∉ RFM := fun h => by
        obtain ⟨β, _, hEq⟩ := Finset.mem_image.mp h
        have hβα : β.1 = α := hroot_inj β.1 _ α hαA (hEq.trans hα_eq_r)
        exact hα_notFM (hβα ▸ β.2)
      have hq_link : q ∈ Q_link := Finset.mem_filter.mpr ⟨hqQ, α, hαA, hαA, fun h => hqr (hα_eq_r ▸ h.symm)⟩
      have hq_notRem : q ∉ qRem := fun h => by
        obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp h
        exact (Finset.mem_sdiff.mp (hmq x.1 x.2)).2 (hEq ▸ hq_link)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hrO, hr_notRFM⟩),
        α, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hαA, hα_notFM⟩), hrα⟩,
        q, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqQ, hq_notRem⟩), hqr⟩
    have hFM_sub_new : FM ⊆ newTouched := fun α hαFM => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hαFM
      have hαA := (Finset.mem_sdiff.mp (hmαU x.1 x.2)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hαFM,
        rootOf (mα x.1 x.2) hαA, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨mα x.1 x.2, hαFM⟩, Finset.mem_attach _ _, rfl⟩),
        Finset.not_disjoint_iff.mpr ⟨spineOf (mα x.1 x.2) hαA, hspA _ hαA, hspR _ hαA⟩⟩,
        mT x.1 x.2, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩),
        fun h => (hmT x.1 x.2).2.2.1 h.symm⟩
    have hdisj_old_FM : Disjoint oldTouched FM := Finset.disjoint_left.mpr fun t h1 h2 => by
      have htO : t ∈ O := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      have htA : t ∈ A := (Finset.mem_sdiff.mp (hFM_sub h2)).1
      have h1' := hAdm.2.2.1 t htA; dsimp only [IsOneBlue] at h1'
      have hsub : triEdges t ⊆ triEdges t ∩ packEdges O := fun e he =>
        Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨t, htO, he⟩⟩
      have := (triEdges_card t).symm.le.trans (Finset.card_le_card hsub); omega
    calc u + M_bdry.card = oldTouched.card + FM.card := by rw [hFM_card]
      _ = (oldTouched ∪ FM).card := (Finset.card_union_of_disjoint hdisj_old_FM).symm
      _ ≤ newTouched.card := Finset.card_le_card (Finset.union_subset hold_sub hFM_sub_new)
  have hreg := k4Free_regional_cover_general hk4 hO'_pack (hO'_card.trans hExt.2.1)
    hA'_pack hA'_ob (fun O'' A'' hA'' hOc => by
      have hle := hExt.2.2.1 O'' A'' hA'' (hOc.trans hO'_card)
      omega) hQ'_pack hQ'_H hQ'_or
  rw [hO'_card, hA'_card] at hreg
  have hreg1 : tauUndir G (allUndirTris G) + 2 * A.card + newTouched.card ≤ 3 * O.card := hreg.1
  have hreg2 : W5Free G (allUndirTris G) →
      tauUndir G (allUndirTris G) + 2 * A.card + 2 * newTouched.card ≤ 3 * O.card := hreg.2
  exact ⟨by omega, fun hw5 => by have := hreg2 hw5; omega⟩

private lemma k4Free_root_inj {G : SimpleGraph V}
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    (rootOf : ∀ α ∈ A, UndirTri G) (hrootO : ∀ α (hα : α ∈ A), rootOf α hα ∈ O)
    (hα_disj_other : ∀ α (hα : α ∈ A), ∀ r ∈ O, r ≠ rootOf α hα → Disjoint (triEdges α) (triEdges r)) :
    ∀ α₁ (h1 : α₁ ∈ A) α₂ (h2 : α₂ ∈ A), rootOf α₁ h1 = rootOf α₂ h2 → α₁ = α₂ := by
  intro α₁ h1 α₂ h2 heq
  have hAdm := hExt.1
  by_contra hne
  let r := rootOf α₁ h1
  have hnot1 : α₁ ∉ O.erase r := fun h => by
    obtain ⟨e, he⟩ := triEdges_nonempty α₁
    exact Finset.disjoint_left.mp (hα_disj_other α₁ h1 α₁ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) he he
  have hnot2 : α₂ ∉ O.erase r := fun h => by
    obtain ⟨e, he⟩ := triEdges_nonempty α₂
    exact Finset.disjoint_left.mp (hα_disj_other α₂ h2 α₂ (Finset.mem_erase.mp h).2 (heq ▸ (Finset.mem_erase.mp h).1)) he he
  have hpack : IsUndirTriPacking G (allUndirTris G) (insert α₁ (insert α₂ (O.erase r))) := by
    refine ⟨Finset.subset_univ _, fun t₁ ht1 t₂ ht2 htne => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_erase] at ht1 ht2
    rcases ht1 with h1' | h1' | ⟨h1r, h1O⟩ <;> rcases ht2 with h2' | h2' | ⟨h2r, h2O⟩
    all_goals try subst t₁
    all_goals try subst t₂
    all_goals
      first | exact (htne rfl).elim
            | exact hAdm.2.1.2 _ h1 _ h2 hne | exact (hAdm.2.1.2 _ h1 _ h2 hne).symm
            | exact hα_disj_other α₁ h1 _ h2O h2r | exact (hα_disj_other α₁ h1 _ h1O h1r).symm
            | exact hα_disj_other α₂ h2 _ h2O (heq ▸ h2r) | exact (hα_disj_other α₂ h2 _ h1O (heq ▸ h1r)).symm
            | exact hAdm.1.2 _ h1O _ h2O htne
  have hle := card_le_nuUndir hpack
  rw [Finset.card_insert_of_notMem (by simp [hne, hnot1]), Finset.card_insert_of_notMem hnot2,
    Finset.card_erase_of_mem (hrootO α₁ h1), hExt.2.1] at hle
  have hpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨r, hrootO α₁ h1⟩; omega

private lemma k4Free_boundary_donor_pos_uniq {G : SimpleGraph V}
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    (rootOf : ∀ α ∈ A, UndirTri G) (hrootO : ∀ α (hα : α ∈ A), rootOf α hα ∈ O)
    (hroot_inj : ∀ α₁ (h1 : α₁ ∈ A) α₂ (h2 : α₂ ∈ A), rootOf α₁ h1 = rootOf α₂ h2 → α₁ = α₂)
    (A_untouched : Finset (UndirTri G)) (hAU_sub : A_untouched ⊆ A)
    (huntouched_donor : ∀ α (hαU : α ∈ A_untouched) (T : UndirTri G),
      IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
      ∃ (eB eA em : Sym2 V) (q : UndirTri G),
        eB ∈ triEdges T ∧ eB ∈ packEdges O ∧
        eA ∈ triEdges T ∧ eA ∈ triEdges α ∧ eA ∉ packEdges O ∧
        em ∈ triEdges T ∧ em ∉ baseEdgesOf O A P ∧
        triEdges T = {eB, eA, em} ∧
        q ∈ sourcesOf O P ∧ q ∉ qZero O A P ∧ eB ∈ blueEdgesOf O q ∧
        (∀ f ∈ freePages O A P q, Disjoint (triEdges T) (triEdges f) ∧
          ∃ a b z y : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ y ∧ b ≠ y ∧ y ≠ z ∧
            baseOf O q = s(a, b) ∧ eB = s(a, z) ∧ q.1 = {a, b, z} ∧ f.1 = {a, b, y} ∧
            s(a, y) ∈ triEdges (rootOf α (hAU_sub hαU)))) :
    ∀ α₁ (_h1 : α₁ ∈ A_untouched) α₂ (_h2 : α₂ ∈ A_untouched)
      (T₁ T₂ : UndirTri G), IsBdryTri O A P (packEdges A ∩ packEdges O) α₁ T₁ →
      IsBdryTri O A P (packEdges A ∩ packEdges O) α₂ T₂ →
      ∀ eB, eB ∈ triEdges T₁ → eB ∈ triEdges T₂ → eB ∈ packEdges O → α₁ = α₂ := by
  intro α₁ h1 α₂ h2 T₁ T₂ hT1 hT2 eB h1e h2e heO
  have hAdm := hExt.1
  have hQ_pack : IsUndirTriPacking G (allUndirTris G) (sourcesOf O P) :=
    ⟨Finset.subset_univ _, fun t₁ h1' t₂ h2' hne =>
      hAdm.2.2.2.1.2 t₁ (Finset.mem_filter.mp h1').1 t₂ (Finset.mem_filter.mp h2').1 hne⟩
  obtain ⟨eB1, _, _, q₁, heB1T, _, _, _, _, _, _, _, hq1Q, hq1n0, heB1q, hfp1⟩ := huntouched_donor α₁ h1 T₁ hT1
  obtain ⟨eB2, _, _, q₂, heB2T, _, _, _, _, _, _, _, hq2Q, _, heB2q, hfp2⟩ := huntouched_donor α₂ h2 T₂ hT2
  have h1eq : eB1 = eB := Finset.card_le_one.mp (le_of_eq hT1.1) eB1 (Finset.mem_inter.mpr ⟨heB1T, (Finset.mem_inter.mp heB1q).2⟩) eB (Finset.mem_inter.mpr ⟨h1e, heO⟩)
  have h2eq : eB2 = eB := Finset.card_le_one.mp (le_of_eq hT2.1) eB2 (Finset.mem_inter.mpr ⟨heB2T, (Finset.mem_inter.mp heB2q).2⟩) eB (Finset.mem_inter.mpr ⟨h2e, heO⟩)
  have hq12 : q₁ = q₂ := owner_unique_of_pairwiseDisjoint hQ_pack.2 hq1Q hq2Q (h1eq ▸ (Finset.mem_inter.mp heB1q).1) (h2eq ▸ (Finset.mem_inter.mp heB2q).1)
  subst hq12
  have hfp_ne : (freePages O A P q₁).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => hq1n0 (Finset.mem_filter.mpr ⟨hq1Q, h0⟩))
  obtain ⟨f, hf⟩ := hfp_ne
  obtain ⟨_, a₁, b₁, z₁, y₁, ha1b1, ha1z1, hb1z1, ha1y1, hb1y1, _, hb1, heB1', hq1v, hf1v, hsay1⟩ := hfp1 f hf
  obtain ⟨_, a₂, b₂, z₂, y₂, _, _, _, _, _, _, hb2, heB2', hq2v, hf2v, hsay2⟩ := hfp2 f hf
  have hzeq : z₁ = z₂ := by
    have hz1m : z₁ ∈ ({a₂, b₂, z₂} : Finset V) := by rw [← hq2v, hq1v]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
    rcases hz1m with rfl | rfl | rfl
    · exfalso; have hmem : s(a₁, b₁) = s(z₁, b₂) := hb1.symm.trans hb2
      rcases Sym2.eq_iff.mp hmem with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact ha1z1 h; exact hb1z1 h]
    · exfalso; have hmem : s(a₁, b₁) = s(a₂, z₁) := hb1.symm.trans hb2
      rcases Sym2.eq_iff.mp hmem with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hb1z1 h; exact ha1z1 h]
    · rfl
  subst hzeq
  have haeq : a₁ = a₂ := by
    have hge : s(a₁, z₁) = s(a₂, z₁) := heB1'.symm.trans (h1eq.trans (h2eq.symm.trans heB2'))
    rcases Sym2.eq_iff.mp hge with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (ha1z1 h).elim
  subst haeq
  have hyeq : y₁ = y₂ := by
    have hy1m : y₁ ∈ ({a₁, b₂, y₂} : Finset V) := by rw [← hf2v, hf1v]; simp
    have hbeq : b₁ = b₂ := by
      have hb12 : s(a₁, b₁) = s(a₁, b₂) := hb1.symm.trans hb2
      rcases Sym2.eq_iff.mp hb12 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (ha1b1 h.symm).elim
    subst hbeq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1m
    rcases hy1m with rfl | rfl | rfl
    · exact (ha1y1 rfl).elim
    · exact (hb1y1 rfl).elim
    · rfl
  subst hyeq
  exact hroot_inj α₁ (hAU_sub h1) α₂ (hAU_sub h2)
    (owner_unique_of_pairwiseDisjoint hAdm.1.2 (hrootO α₁ _) (hrootO α₂ _) hsay1 hsay2)

private lemma list_map_sum_le_mul {ι : Type*} (L : List ι) (f : ι → ℕ) (c : ℕ)
    (hfc : ∀ x ∈ L, f x ≤ c) : (L.map f).sum ≤ c * L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hfc x List.mem_cons_self
    have h2 := ih fun y hy => hfc y (List.mem_cons_of_mem _ hy)
    rw [Nat.mul_add, Nat.mul_one]; omega

private lemma k4Free_boundary_assemble_rules {G : SimpleGraph V}
    {O A P : Finset (UndirTri G)}
    (A_touched Q_link : Finset (UndirTri G))
    (hAT_sub : A_touched ⊆ A)
    (u μ : ℕ)
    (hAtouch_card : A_touched.card = u)
    (hQlink_card_le : Q_link.card ≤ u)
    (posRule : ∀ α ∈ A, Sym2 V × ((V → Bool) → Prop) × ℕ)
    (hposRule_G : ∀ α (h : α ∈ A), (posRule α h).1 ∈ G.edgeFinset)
    (hposRule_w : ∀ α (h : α ∈ A),
      8 * (Finset.univ.filter (posRule α h).2.1).card ≤ (posRule α h).2.2 * 2 ^ Fintype.card V)
    (hposRule_le4 : ∀ α (h : α ∈ A), (posRule α h).2.2 ≤ 4)
    (hposRule_cov : ∀ α (h : α ∈ A) (c : V → Bool) (T : UndirTri G),
      IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
      (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
      (posRule α h).2.1 c ∧ (posRule α h).1 ∈ triEdges T)
    (qlRule : ∀ q ∈ Q_link, Sym2 V × ((V → Bool) → Prop) × ℕ)
    (hqlRule_G : ∀ q (h : q ∈ Q_link), (qlRule q h).1 ∈ G.edgeFinset)
    (hqlRule_w : ∀ q (h : q ∈ Q_link),
      8 * (Finset.univ.filter (qlRule q h).2.1).card ≤ (qlRule q h).2.2 * 2 ^ Fintype.card V)
    (hqlRule_le2 : ∀ q (h : q ∈ Q_link), (qlRule q h).2.2 ≤ 2)
    (hqlRule_cov : ∀ q (h : q ∈ Q_link) (c : V → Bool) (α : UndirTri G),
      α ∈ A \ A_touched → ∀ (T : UndirTri G), IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
      (∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q) →
      (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
      (qlRule q h).2.1 c ∧ (qlRule q h).1 ∈ triEdges T)
    (huntouched_edges : ∀ α ∈ A \ A_touched, ∀ (T : UndirTri G),
      IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
      ∃ (eB eA em : Sym2 V) (q : UndirTri G),
        eB ∈ triEdges T ∧ eB ∈ packEdges O ∧
        eA ∈ triEdges T ∧ eA ∈ triEdges α ∧
        em ∈ triEdges T ∧ em ∉ baseEdgesOf O A P ∧
        triEdges T = {eB, eA, em} ∧ q ∈ sourcesOf O P ∧ eB ∈ blueEdgesOf O q)
    (Z : Finset (UndirTri G ⊕ Sym2 V))
    (hZ_card : Z.card = μ)
    (hZ_cov : ∀ α ∈ A \ A_touched, ∀ (T : UndirTri G),
      IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
      ∀ em ∈ triEdges T, em ∉ baseEdgesOf O A P →
      ∀ q ∈ sourcesOf O P \ Q_link, (∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q) →
      Sum.inl α ∈ Z ∨ Sum.inr em ∈ Z) :
    ∃ rules_bdry : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
      (∀ r ∈ rules_bdry, r.1 ∈ G.edgeFinset) ∧
      (∀ r ∈ rules_bdry, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) ∧
      (rules_bdry.map fun r => r.2.2).sum ≤ 6 * u + 4 * μ ∧
      (∀ (c : V → Bool) (α : UndirTri G), α ∈ A → ∀ (T : UndirTri G),
        IsBdryTri O A P (packEdges A ∩ packEdges O) α T →
        (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
        ∃ r ∈ rules_bdry, r.2.1 c ∧ r.1 ∈ triEdges T) := by
  let rules_touched : List (Sym2 V × ((V → Bool) → Prop) × ℕ) :=
    A_touched.attach.toList.map fun α => posRule α.1 (hAT_sub α.2)
  let rules_qlink : List (Sym2 V × ((V → Bool) → Prop) × ℕ) :=
    Q_link.attach.toList.map fun q => qlRule q.1 q.2
  let Z_L : Finset (UndirTri G) := A.filter fun α => Sum.inl α ∈ Z
  let Z_R : Finset (Sym2 V) := G.edgeFinset.filter fun e => Sum.inr e ∈ Z
  have hZL_ZR_card : Z_L.card + Z_R.card ≤ μ := by
    let inl : UndirTri G → UndirTri G ⊕ Sym2 V := Sum.inl
    let inr : Sym2 V → UndirTri G ⊕ Sym2 V := Sum.inr
    have h1 : (Z_L.image inl).card = Z_L.card := Finset.card_image_of_injective _ Sum.inl_injective
    have h2 : (Z_R.image inr).card = Z_R.card := Finset.card_image_of_injective _ Sum.inr_injective
    have hdisj : Disjoint (Z_L.image inl) (Z_R.image inr) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨e, _, h⟩ := Finset.mem_image.mp hv2
      cases h
    have hsub : Z_L.image inl ∪ Z_R.image inr ⊆ Z := Finset.union_subset
      (Finset.image_subset_iff.mpr fun α hα => (Finset.mem_filter.mp hα).2)
      (Finset.image_subset_iff.mpr fun e he => (Finset.mem_filter.mp he).2)
    calc Z_L.card + Z_R.card
        = (Z_L.image inl).card + (Z_R.image inr).card := by rw [h1, h2]
      _ = (Z_L.image inl ∪ Z_R.image inr).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Z.card := Finset.card_le_card hsub
      _ = μ := hZ_card
  let rules_ZL : List (Sym2 V × ((V → Bool) → Prop) × ℕ) :=
    Z_L.attach.toList.map fun α => posRule α.1 (Finset.mem_filter.mp α.2).1
  let rules_ZR : List (Sym2 V × ((V → Bool) → Prop) × ℕ) :=
    Z_R.toList.map fun e => (e, fun c => isMonoEdge c e, 4)
  let rules_bdry := rules_touched ++ rules_qlink ++ rules_ZL ++ rules_ZR
  have hw_tot : (rules_bdry.map fun r => r.2.2).sum ≤ 6 * u + 4 * μ := by
    dsimp only [rules_bdry]
    rw [List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append, List.sum_append]
    have h1 : (rules_touched.map fun r => r.2.2).sum ≤ 4 * u := by
      dsimp only [rules_touched]; rw [List.map_map]
      refine (list_map_sum_le_mul A_touched.attach.toList _ 4 fun α _ => hposRule_le4 α.1 _).trans ?_
      rw [Finset.length_toList, Finset.card_attach, hAtouch_card]
    have h2 : (rules_qlink.map fun r => r.2.2).sum ≤ 2 * u := by
      dsimp only [rules_qlink]; rw [List.map_map]
      refine (list_map_sum_le_mul Q_link.attach.toList _ 2 fun q _ => hqlRule_le2 q.1 q.2).trans ?_
      rw [Finset.length_toList, Finset.card_attach]; omega
    have h3 : (rules_ZL.map fun r => r.2.2).sum ≤ 4 * Z_L.card := by
      dsimp only [rules_ZL]; rw [List.map_map]
      refine (list_map_sum_le_mul Z_L.attach.toList _ 4 fun α _ => hposRule_le4 α.1 _).trans ?_
      rw [Finset.length_toList, Finset.card_attach]
    have h4 : (rules_ZR.map fun r => r.2.2).sum ≤ 4 * Z_R.card := by
      dsimp only [rules_ZR]; rw [List.map_map]
      refine (list_map_sum_le_mul Z_R.toList _ 4 fun _ _ => le_rfl).trans ?_
      rw [Finset.length_toList]
    omega
  refine ⟨rules_bdry, ?_, ?_, hw_tot, ?_⟩
  · intro r hr
    simp only [rules_bdry, List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · obtain ⟨α, _, rfl⟩ := List.mem_map.mp hr; exact hposRule_G α.1 _
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; exact hqlRule_G q.1 q.2
    · obtain ⟨α, _, rfl⟩ := List.mem_map.mp hr; exact hposRule_G α.1 _
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp he)).1
  · intro r hr
    simp only [rules_bdry, List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · obtain ⟨α, _, rfl⟩ := List.mem_map.mp hr; exact hposRule_w α.1 _
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; exact hqlRule_w q.1 q.2
    · obtain ⟨α, _, rfl⟩ := List.mem_map.mp hr; exact hposRule_w α.1 _
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_toList.mp he)).1
      have hnd : ¬ e.IsDiag := by
        induction e using Sym2.ind with | h a b =>
        rw [Sym2.mk_isDiag_iff]; exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
      exact le_trans (le_of_eq (congrArg (8 * ·) (congrArg Finset.card (by ext c; simp))))
        (card_boolFn_isMonoEdge hnd)
  · intro c α hαA T hT hnoM
    by_cases hαT : α ∈ A_touched
    · obtain ⟨hc, he⟩ := hposRule_cov α hαA c T hT hnoM
      refine ⟨posRule α hαA, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨⟨α, hαT⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩))), hc, he⟩
    · have hαU : α ∈ A \ A_touched := Finset.mem_sdiff.mpr ⟨hαA, hαT⟩
      obtain ⟨eB, eA, em, q, heBT, heBO, heAT, heAα, hemT, hem_nB, hTeq, hqQ, heBq⟩ :=
        huntouched_edges α hαU T hT
      by_cases hqL : q ∈ Q_link
      · obtain ⟨hc, he⟩ := hqlRule_cov q hqL c α hαU T hT ⟨eB, heBT, heBq⟩ hnoM
        refine ⟨qlRule q hqL, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨q, hqL⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩))), hc, he⟩
      · rcases hZ_cov α hαU T hT em hemT hem_nB q (Finset.mem_sdiff.mpr ⟨hqQ, hqL⟩) ⟨eB, heBT, heBq⟩ with hvZ | hvZ
        · have hvL : α ∈ Z_L := Finset.mem_filter.mpr ⟨hαA, hvZ⟩
          obtain ⟨hc, he⟩ := hposRule_cov α hαA c T hT hnoM
          refine ⟨posRule α hαA, List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨⟨α, hvL⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)), hc, he⟩
        · have hemG : em ∈ G.edgeFinset := triEdges_subset_edgeFinset T hemT
          have hvR : em ∈ Z_R := Finset.mem_filter.mpr ⟨hemG, hvZ⟩
          obtain ⟨e₀, he0T, he0m⟩ := exists_monoEdge_of_tri c T
          have he0_eq : e₀ = em := by
            rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he0T
            rcases he0T with h | h | h
            · exact (hnoM eB heBT (h ▸ he0m) (Finset.mem_union_left _ (Finset.mem_union_left _ heBO))).elim
            · exact (hnoM eA heAT (h ▸ he0m) (Finset.mem_union_left _ (Finset.mem_union_right _
                (mem_packEdges.mpr ⟨α, hαA, heAα⟩)))).elim
            · exact h
          exact ⟨(em, fun c => isMonoEdge c em, 4), List.mem_append_right _
            (List.mem_map.mpr ⟨em, Finset.mem_toList.mpr hvR, rfl⟩), he0_eq ▸ he0m, hemT⟩

/-- **Boundary König-Duality, Simultaneous Flip (`u' = u + μ`), & Weight-`(6u + 4μ)` Boundary Rules:**
For every finite `K₄`-free graph `G` and extremal `(O, A, P)` (`u` touched paired roots), there exist
`μ : ℕ` and a boundary rule list `rules_bdry` such that:
1. Regional bounds (1.4a)–(1.4b):
   `tauUndir G (allUndirTris G) + 2 * A.card + u + μ ≤ 3 * O.card` and
   `W5Free G (allUndirTris G) → tauUndir G (allUndirTris G) + 2 * A.card + 2 * u + 2 * μ ≤ 3 * O.card`;
2. `rules_bdry` has valid `G`-edges, valid `Bool`-coloring weights, total weight `≤ 6 * u + 4 * μ`,
   and covers every dangerous boundary triangle `T` whenever all monochromatic edges of `T` avoid `baseEdgesOf O A P`. -/
lemma k4Free_boundary_konig_and_rules {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P) :
    let Q := sourcesOf O P
    let pairedRoots := O.filter fun r => ∃ α ∈ A, ¬ Disjoint (triEdges r) (triEdges α)
    let u := (pairedRoots.filter fun r => ∃ q ∈ Q, ¬ Disjoint (triEdges r) (triEdges q)).card
    let spines : Finset (Sym2 V) := packEdges A ∩ packEdges O
    ∃ (μ : ℕ) (rules_bdry : List (Sym2 V × ((V → Bool) → Prop) × ℕ)),
      tauUndir G (allUndirTris G) + 2 * A.card + u + μ ≤ 3 * O.card ∧
      (W5Free G (allUndirTris G) →
        tauUndir G (allUndirTris G) + 2 * A.card + 2 * u + 2 * μ ≤ 3 * O.card) ∧
      (∀ r ∈ rules_bdry, r.1 ∈ G.edgeFinset) ∧
      (∀ r ∈ rules_bdry, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) ∧
      (rules_bdry.map fun r => r.2.2).sum ≤ 6 * u + 4 * μ ∧
      (∀ (c : V → Bool) (α : UndirTri G), α ∈ A → ∀ (T : UndirTri G),
        IsBdryTri O A P spines α T →
        (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
        ∃ r ∈ rules_bdry, r.2.1 c ∧ r.1 ∈ triEdges T) := by
  intro Q pairedRoots u spines
  have hAdm := hExt.1
  -- Step 1: Extract abstract `rootOf α ∈ O` and `spineOf α ∈ spines` for every `α ∈ A`.
  obtain ⟨rootOf, spineOf, hrootO, hspA, hspR, hspEq⟩ :
      ∃ (rootOf : ∀ α ∈ A, UndirTri G) (spineOf : ∀ α ∈ A, Sym2 V),
        (∀ α (h : α ∈ A), rootOf α h ∈ O) ∧
        (∀ α (h : α ∈ A), spineOf α h ∈ triEdges α) ∧
        (∀ α (h : α ∈ A), spineOf α h ∈ triEdges (rootOf α h)) ∧
        (∀ α (h : α ∈ A), triEdges α ∩ packEdges O = {spineOf α h}) := by
    have hex_rA : ∀ α ∈ A, ∃ r ∈ O, ∃ e, e ∈ triEdges α ∧ e ∈ triEdges r ∧
        triEdges α ∩ packEdges O = {e} := fun α hα => by
      obtain ⟨e, heq⟩ := Finset.card_eq_one.mp (hAdm.2.2.1 α hα)
      have hm : e ∈ triEdges α ∩ packEdges O := heq ▸ Finset.mem_singleton_self e
      obtain ⟨r, hrO, her⟩ := mem_packEdges.mp (Finset.mem_inter.mp hm).2
      exact ⟨r, hrO, e, (Finset.mem_inter.mp hm).1, her, heq⟩
    choose r hr s hsA hsR hsEq using hex_rA
    exact ⟨r, s, hr, hsA, hsR, hsEq⟩
  have hα_disj_other : ∀ α (hα : α ∈ A), ∀ r ∈ O, r ≠ rootOf α hα → Disjoint (triEdges α) (triEdges r) := by
    intro α hα r hrO hne
    rw [Finset.disjoint_left]; intro e heα her
    have heq : e = spineOf α hα := Finset.mem_singleton.mp
      (hspEq α hα ▸ Finset.mem_inter.mpr ⟨heα, mem_packEdges.mpr ⟨r, hrO, her⟩⟩)
    exact hne (owner_unique_of_pairwiseDisjoint hAdm.1.2 hrO (hrootO α hα) (heq ▸ her) (hspR α hα))
  have hα_ne_root : ∀ α (hα : α ∈ A), α ≠ rootOf α hα := fun α hα hEq => by
    have h1 := hAdm.2.2.1 α hα; dsimp only [IsOneBlue] at h1
    have hsub : triEdges α ⊆ triEdges α ∩ packEdges O := fun e he =>
      Finset.mem_inter.mpr ⟨he, mem_packEdges.mpr ⟨rootOf α hα, hrootO α hα, hEq ▸ he⟩⟩
    have := (triEdges_card α).symm.le.trans (Finset.card_le_card hsub); omega
  have hroot_inj := k4Free_root_inj hExt rootOf hrootO hα_disj_other
  -- Partition `A` into `A_touched` (`|A_touched| = u`) and `A_untouched`, and define `Q_link` (`|Q_link| ≤ u`)!
  let A_touched : Finset (UndirTri G) := A.filter fun α =>
    ∃ hα : α ∈ A, ∃ q ∈ Q, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))
  let A_untouched : Finset (UndirTri G) := A \ A_touched
  have hAtouch_card : A_touched.card = u := by
    refine Finset.card_bij (fun α hα => rootOf α (Finset.mem_filter.mp hα).1)
      (fun α hα => by
        obtain ⟨hαA, _, q, hq, hnd⟩ := Finset.mem_filter.mp hα
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrootO α hαA, α, hαA,
          Finset.not_disjoint_iff.mpr ⟨spineOf α hαA, hspR α hαA, hspA α hαA⟩⟩, q, hq, fun h => hnd h.symm⟩)
      (fun α₁ h1 α₂ h2 heq => hroot_inj α₁ (Finset.mem_filter.mp h1).1 α₂ (Finset.mem_filter.mp h2).1 heq)
      (fun r hr => by
        obtain ⟨hrp, q, hq, hnd⟩ := Finset.mem_filter.mp hr
        obtain ⟨hrO, α, hαA, hndα⟩ := Finset.mem_filter.mp hrp
        have hr_eq : r = rootOf α hαA := by
          by_contra hne; exact hndα (hα_disj_other α hαA r hrO hne).symm
        exact ⟨α, Finset.mem_filter.mpr ⟨hαA, hαA, q, hq, fun h => hnd (hr_eq ▸ h.symm)⟩, hr_eq.symm⟩)
  let Q_link : Finset (UndirTri G) := Q.filter fun q =>
    ∃ α ∈ A, ∃ hα : α ∈ A, ¬ Disjoint (triEdges q) (triEdges (rootOf α hα))
  have hQlink_card_le : Q_link.card ≤ u :=
    (k4Free_qlink_card_le hExt rootOf hrootO hα_disj_other hroot_inj).trans (le_of_eq hAtouch_card)
  -- Step 2: Abstract weight-4 rule per `α ∈ A`!
  obtain ⟨posRule, hposRule_G, hposRule_w, hposRule_le4, hposRule_cov⟩ :
      ∃ posRule : ∀ α ∈ A, Sym2 V × ((V → Bool) → Prop) × ℕ,
        (∀ α (h : α ∈ A), (posRule α h).1 ∈ G.edgeFinset) ∧
        (∀ α (h : α ∈ A),
          8 * (Finset.univ.filter (posRule α h).2.1).card ≤ (posRule α h).2.2 * 2 ^ Fintype.card V) ∧
        (∀ α (h : α ∈ A), (posRule α h).2.2 ≤ 4) ∧
        (∀ α (h : α ∈ A) (c : V → Bool) (T : UndirTri G), IsBdryTri O A P spines α T →
          (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
          (posRule α h).2.1 c ∧ (posRule α h).1 ∈ triEdges T) := by
    have hbdry : ∀ α ∈ A, ∃ r : Sym2 V × ((V → Bool) → Prop) × ℕ,
        r.1 ∈ G.edgeFinset ∧
        8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V ∧
        r.2.2 ≤ 4 ∧
        ∀ (c : V → Bool) (T : UndirTri G), IsBdryTri O A P spines α T →
          (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
          r.2.1 c ∧ r.1 ∈ triEdges T := fun _ hαA => k4Free_bdry_pos_rule hk4 hExt hαA
    choose f hG hw h4 hcov using hbdry
    exact ⟨f, hG, hw, h4, hcov⟩
  -- Step 3: Untouched Donor Theorem, Donor-Position Uniqueness, and abstract `Q_link` rules!
  have huntouched_donor : ∀ α (hαU : α ∈ A_untouched) (T : UndirTri G), IsBdryTri O A P spines α T →
      let hαA : α ∈ A := (Finset.mem_sdiff.mp hαU).1
      ∃ (eB eA em : Sym2 V) (q : UndirTri G),
        eB ∈ triEdges T ∧ eB ∈ packEdges O ∧
        eA ∈ triEdges T ∧ eA ∈ triEdges α ∧ eA ∉ packEdges O ∧
        em ∈ triEdges T ∧ em ∉ baseEdgesOf O A P ∧
        triEdges T = {eB, eA, em} ∧
        q ∈ Q ∧ q ∉ qZero O A P ∧ eB ∈ blueEdgesOf O q ∧
        (∀ f ∈ freePages O A P q, Disjoint (triEdges T) (triEdges f) ∧
          ∃ a b z y : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ y ∧ b ≠ y ∧ y ≠ z ∧
            baseOf O q = s(a, b) ∧ eB = s(a, z) ∧ q.1 = {a, b, z} ∧ f.1 = {a, b, y} ∧
            s(a, y) ∈ triEdges (rootOf α hαA)) := fun α hαU T hT => by
    have hrα_unt : ∀ q ∈ sourcesOf O P, Disjoint (triEdges q) (triEdges (rootOf α (Finset.mem_sdiff.mp hαU).1)) := fun q hq => by
      by_contra hnd
      have hmem : α ∈ A_touched := Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hαU).1, (Finset.mem_sdiff.mp hαU).1, q, hq, hnd⟩
      exact (Finset.mem_sdiff.mp hαU).2 hmem
    exact k4Free_untouched_donor_structure hk4 hExt rootOf hrootO spineOf hspA hspR hspEq
      hα_disj_other hα_ne_root hroot_inj (Finset.mem_sdiff.mp hαU).1 hrα_unt hT
  have hdonor_pos_uniq := k4Free_boundary_donor_pos_uniq hExt rootOf hrootO hroot_inj
    A_untouched Finset.sdiff_subset huntouched_donor
  obtain ⟨qlRule, hqlRule_G, hqlRule_w, hqlRule_le2, hqlRule_cov⟩ :
      ∃ qlRule : ∀ q ∈ Q_link, Sym2 V × ((V → Bool) → Prop) × ℕ,
        (∀ q (h : q ∈ Q_link), (qlRule q h).1 ∈ G.edgeFinset) ∧
        (∀ q (h : q ∈ Q_link),
          8 * (Finset.univ.filter (qlRule q h).2.1).card ≤ (qlRule q h).2.2 * 2 ^ Fintype.card V) ∧
        (∀ q (h : q ∈ Q_link), (qlRule q h).2.2 ≤ 2) ∧
        (∀ q (h : q ∈ Q_link) (c : V → Bool) (α : UndirTri G), α ∈ A_untouched →
          ∀ (T : UndirTri G), IsBdryTri O A P spines α T →
          (∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q) →
          (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
          (qlRule q h).2.1 c ∧ (qlRule q h).1 ∈ triEdges T) := by
    have hql : ∀ q ∈ Q_link, ∃ r : Sym2 V × ((V → Bool) → Prop) × ℕ,
        r.1 ∈ G.edgeFinset ∧
        8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V ∧
        r.2.2 ≤ 2 ∧
        ∀ (c : V → Bool) (α : UndirTri G), α ∈ A_untouched → ∀ (T : UndirTri G), IsBdryTri O A P spines α T →
          (∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q) →
          (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
          r.2.1 c ∧ r.1 ∈ triEdges T := fun _ hqL =>
      k4Free_qlink_bdry_rule hk4 hExt rootOf hrootO spineOf hspA hspR hα_disj_other
        huntouched_donor hdonor_pos_uniq hqL
    choose f hG hw h2 hcov using hql
    exact ⟨f, hG, hw, h2, hcov⟩
  -- Step 4: Bipartite Boundary Graph `G_∂` on `UndirTri G ⊕ Sym2 V` + König Duality + Simultaneous Flip!
  let bdryRel (α : UndirTri G) (e : Sym2 V) : Prop :=
    α ∈ A_untouched ∧ ∃ T : UndirTri G, IsBdryTri O A P spines α T ∧ e ∈ triEdges T ∧ e ∉ baseEdgesOf O A P ∧
      ∃ q ∈ Q \ Q_link, ∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q
  let G_bdry : SimpleGraph (UndirTri G ⊕ Sym2 V) :=
    { Adj := fun x y => match x, y with
        | Sum.inl α, Sum.inr e => bdryRel α e
        | Sum.inr e, Sum.inl α => bdryRel α e
        | _, _ => False
      symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h => by cases x <;> exact h⟩ }
  obtain ⟨Z, M_bdry, hZ_cov, hM_bdry, hZM_card⟩ :=
    bipartite_konig_duality (G := G_bdry) Sum.isLeft
      (fun x y h => by cases x <;> cases y <;> first | exact h.elim | (dsimp only [Sum.isLeft]; decide))
  let μ := M_bdry.card
  obtain ⟨mα, meEdge, mT, mq, hmEq, hmαU, hmT, hmeT, hmenB, hmq, hmEB⟩ :
      ∃ (mα : ∀ me ∈ M_bdry, UndirTri G) (meEdge : ∀ me ∈ M_bdry, Sym2 V)
        (mT : ∀ me ∈ M_bdry, UndirTri G) (mq : ∀ me ∈ M_bdry, UndirTri G),
        (∀ me (h : me ∈ M_bdry), me = s(Sum.inl (mα me h), Sum.inr (meEdge me h))) ∧
        (∀ me (h : me ∈ M_bdry), mα me h ∈ A_untouched) ∧
        (∀ me (h : me ∈ M_bdry), IsBdryTri O A P spines (mα me h) (mT me h)) ∧
        (∀ me (h : me ∈ M_bdry), meEdge me h ∈ triEdges (mT me h)) ∧
        (∀ me (h : me ∈ M_bdry), meEdge me h ∉ baseEdgesOf O A P) ∧
        (∀ me (h : me ∈ M_bdry), mq me h ∈ Q \ Q_link) ∧
        (∀ me (h : me ∈ M_bdry), ∃ eB ∈ triEdges (mT me h), eB ∈ blueEdgesOf O (mq me h)) := by
    have hex_me : ∀ me ∈ M_bdry, ∃ (α : UndirTri G) (e : Sym2 V) (T q : UndirTri G),
        me = s(Sum.inl α, Sum.inr e) ∧ α ∈ A_untouched ∧ IsBdryTri O A P spines α T ∧
        e ∈ triEdges T ∧ e ∉ baseEdgesOf O A P ∧
        q ∈ Q \ Q_link ∧ ∃ eB ∈ triEdges T, eB ∈ blueEdgesOf O q := fun me hme => by
      induction me using Sym2.ind with | h x y =>
      have hadj := SimpleGraph.mem_edgeFinset.mp (hM_bdry.1 hme)
      cases x with
      | inl α =>
        cases y with
        | inl _ => exact hadj.elim
        | inr e =>
          obtain ⟨hαU, T, hT, heT, henB, q, hq, eB, heBT, heBq⟩ := hadj
          exact ⟨α, e, T, q, rfl, hαU, hT, heT, henB, hq, eB, heBT, heBq⟩
      | inr e =>
        cases y with
        | inl α =>
          obtain ⟨hαU, T, hT, heT, henB, q, hq, eB, heBT, heBq⟩ := hadj
          exact ⟨α, e, T, q, Sym2.eq_swap, hαU, hT, heT, henB, hq, eB, heBT, heBq⟩
        | inr _ => exact hadj.elim
    choose fα fe fT fq h1 h2 h3 h4 h5 h6 h7 using hex_me
    exact ⟨fα, fe, fT, fq, h1, h2, h3, h4, h5, h6, h7⟩
  have hmα_inj : ∀ x (hx : x ∈ M_bdry) y (hy : y ∈ M_bdry), mα x hx = mα y hy → x = y := fun x hx y hy heq =>
    hM_bdry.edge_unique hx hy (hmEq x hx ▸ Sym2.mem_mk_left _ _) (hmEq y hy ▸ heq ▸ Sym2.mem_mk_left _ _)
  have hme_inj : ∀ x (hx : x ∈ M_bdry) y (hy : y ∈ M_bdry), meEdge x hx = meEdge y hy → x = y := fun x hx y hy heq =>
    hM_bdry.edge_unique hx hy (hmEq x hx ▸ Sym2.mem_mk_right _ _) (hmEq y hy ▸ heq ▸ Sym2.mem_mk_right _ _)
  have hmT_disj : ∀ x (hx : x ∈ M_bdry) y (hy : y ∈ M_bdry), x ≠ y →
      Disjoint (triEdges (mT x hx)) (triEdges (mT y hy)) := by
    intro x hx y hy hxy
    have hαne : mα x hx ≠ mα y hy := fun h => hxy (hmα_inj x hx y hy h)
    have hene : meEdge x hx ≠ meEdge y hy := fun h => hxy (hme_inj x hx y hy h)
    obtain ⟨eBx, eAx, emx, _, heBxT, heBxO, _, heAxα, heAx_nO, _, hemx_nB, hTx_eq, _, _, _, _⟩ :=
      huntouched_donor (mα x hx) (hmαU x hx) (mT x hx) (hmT x hx)
    obtain ⟨eBy, eAy, emy, _, heByT, heByO, _, heAyα, heAy_nO, _, hemy_nB, hTy_eq, _, _, _, _⟩ :=
      huntouched_donor (mα y hy) (hmαU y hy) (mT y hy) (hmT y hy)
    have hemx_eq : emx = meEdge x hx := by
      have hm := hmeT x hx; rw [hTx_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hmenB x hx (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ heBxO))).elim
      · exact (hmenB x hx (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_packEdges.mpr ⟨mα x hx, (Finset.mem_sdiff.mp (hmαU x hx)).1, heAxα⟩)))).elim
      · exact h.symm
    have hemy_eq : emy = meEdge y hy := by
      have hm := hmeT y hy; rw [hTy_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hmenB y hy (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ heByO))).elim
      · exact (hmenB y hy (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_packEdges.mpr ⟨mα y hy, (Finset.mem_sdiff.mp (hmαU y hy)).1, heAyα⟩)))).elim
      · exact h.symm
    rw [Finset.disjoint_left]; intro f hfx hfy
    rw [hTx_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hfx
    rw [hTy_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hfy
    rcases hfx with hx' | hx' | hx' <;> rcases hfy with hy' | hy' | hy'
    · have h : eBx = eBy := hx'.symm.trans hy'
      exact hαne (hdonor_pos_uniq _ (hmαU x hx) _ (hmαU y hy) _ _ (hmT x hx) (hmT y hy) eBx heBxT (h.symm ▸ heByT) heBxO)
    · have h : eBx = eAy := hx'.symm.trans hy'
      exact heAy_nO (h ▸ heBxO)
    · have h : eBx = emy := hx'.symm.trans hy'
      exact hemy_nB (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ heBxO))
    · have h : eAx = eBy := hx'.symm.trans hy'
      exact heAx_nO (h.symm ▸ heByO)
    · have h : eAx = eAy := hx'.symm.trans hy'
      exact Finset.disjoint_left.mp (hAdm.2.1.2 _ (Finset.mem_sdiff.mp (hmαU x hx)).1
        _ (Finset.mem_sdiff.mp (hmαU y hy)).1 hαne) heAxα (h.symm ▸ heAyα)
    · have h : eAx = emy := hx'.symm.trans hy'
      exact hemy_nB (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_packEdges.mpr ⟨mα x hx, (Finset.mem_sdiff.mp (hmαU x hx)).1, heAxα⟩)))
    · have h : emx = eBy := hx'.symm.trans hy'
      exact hemx_nB (h.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ heByO))
    · have h : emx = eAy := hx'.symm.trans hy'
      exact hemx_nB (h.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_packEdges.mpr ⟨mα y hy, (Finset.mem_sdiff.mp (hmαU y hy)).1, heAyα⟩)))
    · have h : emx = emy := hx'.symm.trans hy'
      exact hene (hemx_eq.symm.trans (h.trans hemy_eq))
  -- Step 5: Perform the full simultaneous flip along ALL of `M_bdry` via `k4Free_boundary_simultaneous_flip`!
  obtain ⟨hreg1, hreg2⟩ := k4Free_boundary_simultaneous_flip hk4 hExt rootOf hrootO spineOf hspA hspR hspEq
    hα_disj_other hroot_inj huntouched_donor M_bdry mα hmαU mT mq hmT hmq hmEB hmα_inj hmT_disj
  -- Step 6: Assemble `rules_bdry` via `k4Free_boundary_assemble_rules`!
  obtain ⟨rules_bdry, hrG, hrw, hrsum, hrcov⟩ := k4Free_boundary_assemble_rules
    A_touched Q_link (Finset.filter_subset _ _) u μ hAtouch_card hQlink_card_le
    posRule hposRule_G hposRule_w hposRule_le4 hposRule_cov
    qlRule hqlRule_G hqlRule_w hqlRule_le2 hqlRule_cov
    (fun α hαU T hT => by
      obtain ⟨eB, eA, em, q, heBT, heBO, heAT, heAα, _, hemT, hem_nB, hTeq, hqQ, _, heBq, _⟩ :=
        huntouched_donor α hαU T hT
      exact ⟨eB, eA, em, q, heBT, heBO, heAT, heAα, hemT, hem_nB, hTeq, hqQ, heBq⟩)
    Z hZM_card
    (fun α hαU T hT em hemT hem_nB q hq ⟨eB, heBT, heBq⟩ => by
      have hadj : s(Sum.inl α, Sum.inr em) ∈ G_bdry.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ⟨hαU, T, hT, hemT, hem_nB, q, hq, eB, heBT, heBq⟩
      obtain ⟨v, hvZ, hvm⟩ := hZ_cov _ hadj
      rcases Sym2.mem_iff.mp hvm with rfl | rfl
      · exact Or.inl hvZ
      · exact Or.inr hvZ)
  exact ⟨μ, rules_bdry, hreg1, hreg2, hrG, hrw, hrsum, hrcov⟩

end BoundaryKonigAndColoringEngine


section CheckRulesAndColoringCover

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Check-Triangle Rule List from Greedy Grouping (`W_T ≤ 8s - 8y₁ - 10y₂ - 9y₃`):**
Given a greedy max-degree grouping `Gs` of `D₁ = singlePageGraph O A P`, produces a rule list
`rules_check` covering every check triangle whenever its monochromatic edges avoid `baseEdgesOf O A P`,
at total weight satisfying `W(rules_check) + 8*y₁ + 10*y₂ + 9*y₃ ≤ 8*s`. -/
lemma k4Free_check_rules_from_grouping {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    (Gs : List (Sym2 V × Finset (Sym2 (Sym2 V))))
    (hGs_sub : ∀ g ∈ Gs, g.2 ⊆ (singlePageGraph O A P).edgeFinset ∧ g.2.Nonempty ∧ ∀ e ∈ g.2, g.1 ∈ e)
    (_hGs_disj : ∀ i j : Fin Gs.length, i ≠ j → Disjoint (Gs.get i).2 (Gs.get j).2)
    (hGs_cov : ∀ e ∈ (singlePageGraph O A P).edgeFinset, ∃ i : Fin Gs.length, e ∈ (Gs.get i).2)
    (hGs_ctr : ∀ i j : Fin Gs.length, i.val < j.val → ∀ e' ∈ (Gs.get j).2, (Gs.get i).1 ∉ e')
    (hGs_deg : ∀ (i : Fin Gs.length) (e : Sym2 (Sym2 V)), e ∈ (Gs.get i).2 →
      ∀ w ∈ e, w ≠ (Gs.get i).1 →
      ((Finset.univ.filter fun j : Fin Gs.length => i.val < j.val).biUnion (fun j => (Gs.get j).2)
        |>.filter fun e' => w ∈ e').card ≤ (Gs.get i).2.card - 1)
    (hGs_sum : (singlePageGraph O A P).edgeFinset.card = (Gs.map fun g => g.2.card).sum) :
    ∃ rules_check : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
      (∀ r ∈ rules_check, r.1 ∈ G.edgeFinset) ∧
      (∀ r ∈ rules_check, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) ∧
      (rules_check.map fun r => r.2.2).sum +
        8 * (Gs.filter fun g => g.2.card = 1).length +
        10 * (Gs.filter fun g => g.2.card = 2).length +
        9 * (Gs.filter fun g => 3 ≤ g.2.card).length ≤
        8 * (qSingle O A P).card ∧
      (∀ (c : V → Bool) (T : UndirTri G),
        Disjoint (triEdges T) (packEdges A) →
        IsOneRed O T →
        baseOf O T ∉ (sourcesOf O P).image (baseOf O) →
        Disjoint (triEdges T) ((qZero O A P).biUnion (blueEdgesOf O)) →
        (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ baseEdgesOf O A P) →
        ∃ r ∈ rules_check, r.2.1 c ∧ r.1 ∈ triEdges T) := by
  have hAdm := hExt.1
  let Q := sourcesOf O P
  let D1 := singlePageGraph O A P
  let B := baseEdgesOf O A P
  -- Step 1: Explicit bijection between `D1.edgeFinset` and `qSingle O A P`!
  have hex_qE : ∀ e ∈ D1.edgeFinset, ∃ q ∈ qSingle O A P, ∃ f ∈ freePages O A P q,
      ∀ x : Sym2 V, x ∈ e ↔ x ∈ (triEdges f).erase (baseOf O q) := fun e he => by
    induction e using Sym2.ind with | h u v =>
    obtain ⟨huv, q, hq, f, hf, hu, hv⟩ := SimpleGraph.mem_edgeFinset.mp he
    have hc2 : ((triEdges f).erase (baseOf O q)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hf).2.2.2.1, triEdges_card f]
    have hsub : ({u, v} : Finset (Sym2 V)) ⊆ (triEdges f).erase (baseOf O q) :=
      Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
    have heq : ({u, v} : Finset (Sym2 V)) = (triEdges f).erase (baseOf O q) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc2, Finset.card_pair huv])
    exact ⟨q, hq, f, hf, fun x => by rw [← heq, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]⟩
  choose qOfE hqOfE fOfE hfOfE hincE using hex_qE
  have hqOfE_inj : ∀ e₁ (h1 : e₁ ∈ D1.edgeFinset) e₂ (h2 : e₂ ∈ D1.edgeFinset),
      qOfE e₁ h1 = qOfE e₂ h2 → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hqeq
    have hf12 : fOfE e₁ h1 = fOfE e₂ h2 :=
      Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (hqOfE e₁ h1)).2)
        _ (hfOfE e₁ h1) _ (hqeq ▸ hfOfE e₂ h2)
    induction e₁ using Sym2.ind with | h a₁ b₁ =>
    induction e₂ using Sym2.ind with | h a₂ b₂ =>
    have hab1 : a₁ ≠ b₁ := D1.ne_of_adj (SimpleGraph.mem_edgeFinset.mp h1)
    have hab2 : a₂ ≠ b₂ := D1.ne_of_adj (SimpleGraph.mem_edgeFinset.mp h2)
    have ha1 := (hincE s(a₁, b₁) h1 a₁).mp (Sym2.mem_mk_left _ _)
    have hb1 := (hincE s(a₁, b₁) h1 b₁).mp (Sym2.mem_mk_right _ _)
    rw [hf12, hqeq, ← hincE s(a₂, b₂) h2, Sym2.mem_iff] at ha1 hb1
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    all_goals first | exact (hab1 rfl).elim | rfl | exact Sym2.eq_swap
  have hex_eQ : ∀ q ∈ qSingle O A P, ∃ e, ∃ (he : e ∈ D1.edgeFinset), qOfE e he = q := fun q hq => by
    obtain ⟨f, hfeq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hq).2
    have hfm : f ∈ freePages O A P q := hfeq ▸ Finset.mem_singleton_self f
    have hc2 : ((triEdges f).erase (baseOf O q)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hfm).2.2.2.1, triEdges_card f]
    obtain ⟨x₁, x₂, hx12, hpair⟩ := Finset.card_eq_two.mp hc2
    have heD : s(x₁, x₂) ∈ D1.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ⟨hx12, q, hq, f, hfm, by rw [hpair]; simp, by rw [hpair]; simp⟩
    refine ⟨s(x₁, x₂), heD, ?_⟩
    have hf_eq : fOfE s(x₁, x₂) heD = f := undirTri_unique_of_two_edges hx12
      (Finset.mem_of_mem_erase ((hincE s(x₁, x₂) heD x₁).mp (Sym2.mem_mk_left _ _)))
      (Finset.mem_of_mem_erase ((hincE s(x₁, x₂) heD x₂).mp (Sym2.mem_mk_right _ _)))
      (Finset.mem_of_mem_erase (by rw [hpair]; simp))
      (Finset.mem_of_mem_erase (by rw [hpair]; simp))
    have hb1 := (freePage_isOneRed (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE _ heD)).1).2 (hfOfE _ heD)).2.1
    have hb2 := (freePage_isOneRed (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 hfm).2.1
    have hbeq : baseOf O (qOfE s(x₁, x₂) heD) = baseOf O q := hb1.symm.trans (congrArg (baseOf O) hf_eq |>.trans hb2)
    exact owner_unique_of_pairwiseDisjoint hAdm.2.2.2.1.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE _ heD)).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      (baseOf_mem_triEdges (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE _ heD)).1).2)
      (hbeq ▸ baseOf_mem_triEdges (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)
  choose eOfQ heOfQ_D hqOfE_eOfQ using hex_eQ
  have heOfQ_qOfE : ∀ e (he : e ∈ D1.edgeFinset), eOfQ (qOfE e he) (hqOfE e he) = e := fun e he =>
    hqOfE_inj _ (heOfQ_D _ _) e he (hqOfE_eOfQ _ _)
  -- Step 2: Check-triangle predicates & exact pair structure + uniqueness!
  let IsCheckTri (T : UndirTri G) : Prop :=
    Disjoint (triEdges T) (packEdges A) ∧ IsOneRed O T ∧
    baseOf O T ∉ Q.image (baseOf O) ∧
    Disjoint (triEdges T) ((qZero O A P).biUnion (blueEdgesOf O))
  let IsCheckPair (e₁ e₂ : Sym2 (Sym2 V)) (h1 : e₁ ∈ D1.edgeFinset) (h2 : e₂ ∈ D1.edgeFinset) (T : UndirTri G) : Prop :=
    IsCheckTri T ∧ ¬ Disjoint (triEdges T) (triEdges (qOfE e₁ h1)) ∧ ¬ Disjoint (triEdges T) (triEdges (qOfE e₂ h2))
  -- Any `IsCheckPair e₁ e₂ T` (`e₁ ≠ e₂`) unpacks exact `(a, z₁, z₂, y)` with `s(a, y) ∈ e₁ ∧ s(a, y) ∈ e₂`!
  have hpair_unpack : ∀ (e₁ : Sym2 (Sym2 V)) (h1 : e₁ ∈ D1.edgeFinset) (e₂ : Sym2 (Sym2 V)) (h2 : e₂ ∈ D1.edgeFinset),
      e₁ ≠ e₂ → ∀ (T : UndirTri G), IsCheckPair e₁ e₂ h1 h2 T →
      ∃ (a b₁ b₂ z₁ z₂ y : V),
        a ≠ b₁ ∧ a ≠ b₂ ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ a ≠ y ∧ z₁ ≠ z₂ ∧
        baseOf O (qOfE e₁ h1) = s(a, b₁) ∧ baseOf O (qOfE e₂ h2) = s(a, b₂) ∧
        (qOfE e₁ h1).1 = {a, b₁, z₁} ∧ (qOfE e₂ h2).1 = {a, b₂, z₂} ∧
        (fOfE e₁ h1).1 = {a, b₁, y} ∧ (fOfE e₂ h2).1 = {a, b₂, y} ∧
        T.1 = {a, z₁, z₂} ∧ baseOf O T = s(z₁, z₂) ∧
        s(a, z₁) ∈ triEdges T ∧ s(a, z₂) ∈ triEdges T ∧
        s(a, z₁) ∈ blueEdgesOf O (qOfE e₁ h1) ∧ s(a, z₂) ∈ blueEdgesOf O (qOfE e₂ h2) ∧
        s(a, y) ∈ e₁ ∧ s(a, y) ∈ e₂ := by
    intro e₁ h1 e₂ h2 he12 T ⟨⟨hTH, hTor, hTnb, hTnq0⟩, hTq1, hTq2⟩
    have hq12 : qOfE e₁ h1 ≠ qOfE e₂ h2 := fun h => he12 (hqOfE_inj e₁ h1 e₂ h2 h)
    obtain ⟨qa, qb, fa, fb, a, ba, bb, za, zb, y, hqa, hqb, hqab, hfa, hfb,
      haba, habb, haza, hazb, hay, hzab, hba_eq, hbb_eq, hqav, hqbv, hfav, hfbv,
      hTv, hTb, hgaT, hgbT, hsay1, hsay2⟩ :=
      k4Free_check_triangle_structure hk4 hExt hTH hTor hTnb hTnq0
    -- `T` meets AT MOST 2 sources of `Q` (only on its 2 blue edges), so `{qOfE e₁, qOfE e₂} = {qa, qb}`!
    have hT_hit_set : ∀ q ∈ Q, ¬ Disjoint (triEdges T) (triEdges q) → q = qa ∨ q = qb := by
      intro q hq hnd
      by_contra hno; push Not at hno
      let M3 : Finset (UndirTri G) := {qa, qb, q}
      have hM3_sub : M3 ⊆ Q := Finset.insert_subset (Finset.mem_filter.mp hqa).1
        (Finset.insert_subset (Finset.mem_filter.mp hqb).1 (Finset.singleton_subset_iff.mpr hq))
      have hM3_c : M3.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hqab, hno.1.symm]), Finset.card_pair hno.2.symm]
      have hM3_hit : ∀ t ∈ M3, ¬ Disjoint (triEdges T) (triEdges t) := fun t ht => by
        simp only [M3, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.not_disjoint_iff.mpr ⟨s(a, za), hgaT, mem_triEdges_iff.mpr ⟨haza, by rw [hqav]; simp, by rw [hqav]; simp⟩⟩
        · exact Finset.not_disjoint_iff.mpr ⟨s(a, zb), hgbT, mem_triEdges_iff.mpr ⟨hazb, by rw [hqbv]; simp, by rw [hqbv]; simp⟩⟩
        · exact hnd
      have hle1 : M3.card ≤ (triEdges T ∩ packEdges M3).card := by
        have hfilt : M3.filter (fun t => ¬ Disjoint (triEdges T) (triEdges t)) = M3 :=
          Finset.filter_true_of_mem hM3_hit
        have hle0 := card_met_le_card_inter_packEdges (fun t₁ h1' t₂ h2' hne =>
          hAdm.2.2.2.1.2 t₁ (Finset.mem_filter.mp (hM3_sub h1')).1 t₂ (Finset.mem_filter.mp (hM3_sub h2')).1 hne) T
        rwa [hfilt] at hle0
      have hsub2 : triEdges T ∩ packEdges M3 ⊆ blueEdgesOf O T := fun e he => by
        obtain ⟨heT, heM⟩ := Finset.mem_inter.mp he
        obtain ⟨t, htM, het⟩ := mem_packEdges.mp heM
        have htQ := hM3_sub htM
        have hne_b : e ≠ baseOf O t := fun h => by
          have hm : baseOf O t ∈ redEdgesOf O T := Finset.mem_sdiff.mpr ⟨h ▸ heT, baseOf_notMem_packEdges (Finset.mem_filter.mp htQ).2⟩
          rw [redEdgesOf_eq_singleton hTor, Finset.mem_singleton] at hm
          exact hTnb (Finset.mem_image.mpr ⟨t, htQ, hm⟩)
        have heO : e ∈ packEdges O := by
          have hm : e ∈ blueEdgesOf O t := by rw [blueEdgesOf_eq_erase (Finset.mem_filter.mp htQ).2]; exact Finset.mem_erase.mpr ⟨hne_b, het⟩
          exact (Finset.mem_inter.mp hm).2
        exact Finset.mem_inter.mpr ⟨heT, heO⟩
      have hle2 := Finset.card_le_card hsub2
      rw [hM3_c] at hle1; dsimp only [IsOneRed, blueEdgesOf] at hTor hle2; omega
    have h1_or := hT_hit_set _ (Finset.mem_filter.mp (hqOfE e₁ h1)).1 hTq1
    have h2_or := hT_hit_set _ (Finset.mem_filter.mp (hqOfE e₂ h2)).1 hTq2
    have hblue_mk : ∀ (q : UndirTri G) (a' b' z' : V), IsOneRed O q → a' ≠ b' → a' ≠ z' → b' ≠ z' →
        baseOf O q = s(a', b') → q.1 = {a', b', z'} → s(a', z') ∈ blueEdgesOf O q := fun q a' b' z' hqor hab' haz' hbz' hbq hqv => by
      rw [blueEdgesOf_eq_erase hqor, hbq]
      refine Finset.mem_erase.mpr ⟨?_, mem_triEdges_iff.mpr ⟨haz', by rw [hqv]; simp, by rw [hqv]; simp⟩⟩
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hbz' h'.symm; exact hab' h']
    have hbz_a : ba ≠ za := fun h => by
      have hc := qa.2.1; rw [hqav, h] at hc
      have hle : ({a, za, za} : Finset V).card ≤ 2 := by
        have : ({a, za, za} : Finset V) = {a, za} := by rw [Finset.insert_comm a za, Finset.insert_eq_of_mem (by simp), Finset.pair_comm]
        rw [this]; exact Finset.card_insert_le _ _
      omega
    have hbz_b : bb ≠ zb := fun h => by
      have hc := qb.2.1; rw [hqbv, h] at hc
      have hle : ({a, zb, zb} : Finset V).card ≤ 2 := by
        have : ({a, zb, zb} : Finset V) = {a, zb} := by rw [Finset.insert_comm a zb, Finset.insert_eq_of_mem (by simp), Finset.pair_comm]
        rw [this]; exact Finset.card_insert_le _ _
      omega
    rcases h1_or with h1a | h1b <;> rcases h2_or with h2a | h2b
    · exact (hq12 (h1a.trans h2a.symm)).elim
    · have hf1eq : fOfE e₁ h1 = fa :=
        Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (hqOfE e₁ h1)).2) _ (hfOfE e₁ h1) _ (h1a.symm ▸ hfa)
      have hf2eq : fOfE e₂ h2 = fb :=
        Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (hqOfE e₂ h2)).2) _ (hfOfE e₂ h2) _ (h2b.symm ▸ hfb)
      refine ⟨a, ba, bb, za, zb, y, haba, habb, haza, hazb, hay, hzab,
        h1a.symm ▸ hba_eq, h2b.symm ▸ hbb_eq, h1a.symm ▸ hqav, h2b.symm ▸ hqbv,
        hf1eq.symm ▸ hfav, hf2eq.symm ▸ hfbv, hTv, hTb, hgaT, hgbT,
        hblue_mk _ a ba za (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE e₁ h1)).1).2 haba haza hbz_a (h1a.symm ▸ hba_eq) (h1a.symm ▸ hqav),
        hblue_mk _ a bb zb (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE e₂ h2)).1).2 habb hazb hbz_b (h2b.symm ▸ hbb_eq) (h2b.symm ▸ hqbv),
        (hincE e₁ h1 _).mpr (by rw [hf1eq, h1a]; exact hsay1),
        (hincE e₂ h2 _).mpr (by rw [hf2eq, h2b]; exact hsay2)⟩
    · have hf1eq : fOfE e₁ h1 = fb :=
        Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (hqOfE e₁ h1)).2) _ (hfOfE e₁ h1) _ (h1b.symm ▸ hfb)
      have hf2eq : fOfE e₂ h2 = fa :=
        Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (hqOfE e₂ h2)).2) _ (hfOfE e₂ h2) _ (h2a.symm ▸ hfa)
      refine ⟨a, bb, ba, zb, za, y, habb, haba, hazb, haza, hay, hzab.symm,
        h1b.symm ▸ hbb_eq, h2a.symm ▸ hba_eq, h1b.symm ▸ hqbv, h2a.symm ▸ hqav,
        hf1eq.symm ▸ hfbv, hf2eq.symm ▸ hfav,
        by rw [hTv, Finset.pair_comm za zb], hTb.trans Sym2.eq_swap, hgbT, hgaT,
        hblue_mk _ a bb zb (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE e₁ h1)).1).2 habb hazb hbz_b (h1b.symm ▸ hbb_eq) (h1b.symm ▸ hqbv),
        hblue_mk _ a ba za (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE e₂ h2)).1).2 haba haza hbz_a (h2a.symm ▸ hba_eq) (h2a.symm ▸ hqav),
        (hincE e₁ h1 _).mpr (by rw [hf1eq, h1b]; exact hsay2),
        (hincE e₂ h2 _).mpr (by rw [hf2eq, h2a]; exact hsay1)⟩
    · exact (hq12 (h1b.trans h2b.symm)).elim
  -- Helper: two distinct edges `e₁ ≠ e₂` of `D1` share AT MOST ONE vertex `v : Sym2 V`!
  have hD1_shared_uniq : ∀ (e₁ e₂ : Sym2 (Sym2 V)), e₁ ≠ e₂ →
      ∀ (v₁ v₂ : Sym2 V), v₁ ∈ e₁ → v₁ ∈ e₂ → v₂ ∈ e₁ → v₂ ∈ e₂ → v₁ = v₂ := by
    intro e₁ e₂ he12 v₁ v₂ h11 h12 h21 h22
    by_contra hvne
    induction e₁ using Sym2.ind with | h a₁ b₁ =>
    induction e₂ using Sym2.ind with | h a₂ b₂ =>
    rw [Sym2.mem_iff] at h11 h12 h21 h22
    rcases h11 with rfl | rfl <;> rcases h21 with rfl | rfl <;>
      rcases h12 with h1 | h1 <;> rcases h22 with h2 | h2
    all_goals
      first | exact hvne rfl | exact hvne (h1.trans h2.symm)
            | exact he12 (by rw [h1, h2]; try exact Sym2.eq_swap)
  -- Helper: given `e₁ ≠ e₂ ∈ D1.edgeFinset`, any two check triangles `T₁, T₂` for `(e₁, e₂)` are EQUAL!
  have hpair_uniq : ∀ (e₁ : Sym2 (Sym2 V)) (h1 : e₁ ∈ D1.edgeFinset) (e₂ : Sym2 (Sym2 V)) (h2 : e₂ ∈ D1.edgeFinset),
      e₁ ≠ e₂ → ∀ (T₁ T₂ : UndirTri G), IsCheckPair e₁ e₂ h1 h2 T₁ → IsCheckPair e₁ e₂ h1 h2 T₂ → T₁ = T₂ := by
    intro e₁ h1 e₂ h2 he12 T₁ T₂ hP1 hP2
    obtain ⟨a₁, b₁, b₂, z₁, z₂, y₁, ha1b1, ha1b2, ha1z1, ha1z2, ha1y1, _, hb1_1, hb2_1, hq1v_1, hq2v_1, hf1v_1, _, hT1v, _, _, _, _, _, hv1_e1, hv1_e2⟩ :=
      hpair_unpack e₁ h1 e₂ h2 he12 T₁ hP1
    obtain ⟨a', b₁', b₂', z₁', z₂', y', ha'b1', ha'b2', ha'z1', ha'z2', ha'y', _, hb1_2, hb2_2, hq1v_2, hq2v_2, hf1v_2, _, hT2v, _, _, _, _, _, hv2_e1, hv2_e2⟩ :=
      hpair_unpack e₁ h1 e₂ h2 he12 T₂ hP2
    have hv_eq : s(a₁, y₁) = s(a', y') := hD1_shared_uniq e₁ e₂ he12 _ _ hv1_e1 hv1_e2 hv2_e1 hv2_e2
    have ha_eq : a₁ = a' := by
      have hb_eq : s(a₁, b₁) = s(a', b₁') := hb1_1.symm.trans hb1_2
      rcases Sym2.eq_iff.mp hv_eq with ⟨h, _⟩ | ⟨h1', h2'⟩
      · exact h
      · exfalso
        -- `a₁ = y'` and `y₁ = a'`, so `y' ∈ {a', b₁'}` (from `s(a₁, b₁) = s(a', b₁')`), impossible since `fOfE e₁ = {a', b₁', y'}` has card 3!
        have h3 := (fOfE e₁ h1).2.1; rw [hf1v_2] at h3
        have hy'in : y' ∈ ({a', b₁'} : Finset V) := by
          have : a₁ ∈ s(a', b₁') := hb_eq ▸ Sym2.mem_mk_left _ _
          rw [Sym2.mem_iff] at this; rcases this with h | h <;> simp [← h1', h]
        have hsub : ({a', b₁', y'} : Finset V) ⊆ {a', b₁'} := Finset.insert_subset (by simp) (Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr hy'in))
        have hle := Finset.card_le_card hsub
        have hle2 := Finset.card_insert_le a' ({b₁'} : Finset V)
        rw [Finset.card_singleton] at hle2; omega
    subst ha_eq
    have hb1_eq : b₁ = b₁' := by
      have hb_eq : s(a₁, b₁) = s(a₁, b₁') := hb1_1.symm.trans hb1_2
      rcases Sym2.eq_iff.mp hb_eq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact (ha1b1 h.symm).elim]
    have hb2_eq : b₂ = b₂' := by
      have hb_eq : s(a₁, b₂) = s(a₁, b₂') := hb2_1.symm.trans hb2_2
      rcases Sym2.eq_iff.mp hb_eq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact (ha1b2 h.symm).elim]
    subst hb1_eq; subst hb2_eq
    have hz1_eq : z₁ = z₁' := by
      have hz1m : z₁ ∈ ({a₁, b₁, z₁'} : Finset V) := by rw [← hq1v_2, hq1v_1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
      have hbz1 : b₁ ≠ z₁ := fun h => by
        have h3 := (qOfE e₁ h1).2.1; rw [hq1v_1, h] at h3
        have : ({a₁, z₁, z₁} : Finset V) = {a₁, z₁} := by ext u; simp
        rw [this] at h3; have hle := Finset.card_insert_le a₁ ({z₁} : Finset V); rw [Finset.card_singleton] at hle; omega
      rcases hz1m with h | h | h <;> first | exact (ha1z1 h.symm).elim | exact (hbz1 h.symm).elim | exact h
    have hz2_eq : z₂ = z₂' := by
      have hz2m : z₂ ∈ ({a₁, b₂, z₂'} : Finset V) := by rw [← hq2v_2, hq2v_1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2m
      have hbz2 : b₂ ≠ z₂ := fun h => by
        have h3 := (qOfE e₂ h2).2.1; rw [hq2v_1, h] at h3
        have : ({a₁, z₂, z₂} : Finset V) = {a₁, z₂} := by ext u; simp
        rw [this] at h3; have hle := Finset.card_insert_le a₁ ({z₂} : Finset V); rw [Finset.card_singleton] at hle; omega
      rcases hz2m with h | h | h <;> first | exact (ha1z2 h.symm).elim | exact (hbz2 h.symm).elim | exact h
    exact Subtype.ext (by rw [hT1v, hT2v, hz1_eq, hz2_eq])
  -- Helper: weight-`≤ 2` rule list covering all `IsCheckPair e₁ e₂ T` (`e₁ ≠ e₂`)!
  have hex_pair_rules : ∀ (e₁ : Sym2 (Sym2 V)) (h1 : e₁ ∈ D1.edgeFinset) (e₂ : Sym2 (Sym2 V)) (h2 : e₂ ∈ D1.edgeFinset),
      e₁ ≠ e₂ →
      ∃ L : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
        (∀ r ∈ L, r.1 ∈ G.edgeFinset) ∧
        (∀ r ∈ L, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) ∧
        (L.map fun r => r.2.2).sum ≤ 2 ∧
        ∀ (c : V → Bool) (T : UndirTri G), IsCheckPair e₁ e₂ h1 h2 T →
          (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ B) → ∃ r ∈ L, r.2.1 c ∧ r.1 ∈ triEdges T := by
    intro e₁ h1 e₂ h2 he12
    by_cases hex : ∃ T₀ : UndirTri G, IsCheckPair e₁ e₂ h1 h2 T₀
    · obtain ⟨T₀, hP0⟩ := hex
      obtain ⟨a, _, _, z₁, z₂, _, _, _, haz1, haz2, _, hz12, _, _, _, _, _, _, hT0v, _, hg1T, hg2T, hg1B, hg2B, _, _⟩ :=
        hpair_unpack e₁ h1 e₂ h2 he12 T₀ hP0
      have hT0e := triEdges_eq_of_verts haz1 haz2 hz12 hT0v
      have hz12_T0 : s(z₁, z₂) ∈ triEdges T₀ := by rw [hT0e]; simp
      refine ⟨[(s(z₁, z₂), fun c => c a ≠ c z₁ ∧ c a ≠ c z₂, 2)], ?_, ?_, by simp, ?_⟩
      · intro r hr; simp only [List.mem_singleton] at hr; rw [hr]; exact triEdges_subset_edgeFinset T₀ hz12_T0
      · intro r hr; simp only [List.mem_singleton] at hr; rw [hr]; dsimp only
        have h := card_boolFn_ne_both haz1 haz2 hz12
        have hfeq : (Finset.univ.filter fun c : V → Bool => c a ≠ c z₁ ∧ c a ≠ c z₂).card =
            (@Finset.filter (V → Bool) (fun c => c a ≠ c z₁ ∧ c a ≠ c z₂) (Classical.decPred _) Finset.univ).card :=
          congrArg Finset.card (by ext c; simp)
        rw [← hfeq]; omega
      · intro c T hPT hnoM
        have hTeq : T = T₀ := hpair_uniq e₁ h1 e₂ h2 he12 T T₀ hPT hP0
        subst hTeq
        refine ⟨(s(z₁, z₂), fun c => c a ≠ c z₁ ∧ c a ≠ c z₂, 2), List.mem_singleton_self _, ⟨?_, ?_⟩, hz12_T0⟩
        · exact fun h => hnoM s(a, z₁) hg1T (by rw [isMonoEdge_mk]; exact h)
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hg1B).2))
        · exact fun h => hnoM s(a, z₂) hg2T (by rw [isMonoEdge_mk]; exact h)
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hg2B).2))
    · exact ⟨[], by simp, by simp, by simp, fun _ T hPT _ => (hex ⟨T, hPT⟩).elim⟩
  -- Helper: weight-`4` non-center-gate rule for any edge `e ∈ (Gs.get i).2`, covering ALL external check triangles to later groups `j > i`!
  let laterEdges (i : Fin Gs.length) : Finset (Sym2 (Sym2 V)) :=
    (Finset.univ.filter fun j : Fin Gs.length => i.val < j.val).biUnion fun j => (Gs.get j).2
  have hlater_sub_D1 : ∀ i : Fin Gs.length, laterEdges i ⊆ D1.edgeFinset := fun i e he => by
    obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
    exact (hGs_sub (Gs.get j) (List.get_mem _ _)).1 hej
  have hlater_no_ctr : ∀ (i : Fin Gs.length) (e' : Sym2 (Sym2 V)), e' ∈ laterEdges i → (Gs.get i).1 ∉ e' := fun i e' he' => by
    obtain ⟨j, hj, he'j⟩ := Finset.mem_biUnion.mp he'
    exact hGs_ctr i j (Finset.mem_filter.mp hj).2 e' he'j
  have hex_ext_rule : ∀ (i : Fin Gs.length) (e : Sym2 (Sym2 V)) (he : e ∈ (Gs.get i).2),
      ∃ (w_nc : Sym2 V) (g_nc : Sym2 V),
        w_nc ∈ e ∧ w_nc ≠ (Gs.get i).1 ∧ g_nc ∈ G.edgeFinset ∧ ¬ g_nc.IsDiag ∧
        ∀ (e' : Sym2 (Sym2 V)) (he' : e' ∈ laterEdges i) (T : UndirTri G),
          IsCheckPair e e' ((hGs_sub _ (List.get_mem _ _)).1 he) (hlater_sub_D1 i he') T →
          w_nc ∈ e' ∧ g_nc ∈ triEdges T ∧ g_nc ∈ B := by
    intro i e he
    have heD : e ∈ D1.edgeFinset := (hGs_sub _ (List.get_mem _ _)).1 he
    have hvi_in : (Gs.get i).1 ∈ e := (hGs_sub _ (List.get_mem _ _)).2.2 e he
    -- Unpack `q = qOfE e` and `f = fOfE e`: `e = {s(a, y), s(b, y)}` where one is `v_i` and the other is `w_nc`!
    obtain ⟨a, b, z, hab, haz, hbz, hbq, hqv, _, hblueq⟩ :=
      unpack_oneRed (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE e heD)).1).2
    obtain ⟨y, _, hay, hby, hfv, hfe⟩ := undirTri_third_vertex (hbq ▸ (Finset.mem_filter.mp (hfOfE e heD)).2.2.2.1)
    have hne_say_b : s(a, y) ≠ s(a, b) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hby h'.symm; exact hab h']
    have hne_sby_b : s(b, y) ≠ s(a, b) := fun h => by rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact hab h'.symm; exact hay h'.symm]
    have hne_say_sby : s(a, y) ≠ s(b, y) := fun h => by rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hab h'; exact hay h']
    have hinc_pair : ∀ x : Sym2 V, x ∈ e ↔ x = s(b, y) ∨ x = s(a, y) := fun x => by
      rw [hincE e heD x, hbq, hfe]; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl); exact ⟨hne_sby_b, Or.inr (Or.inl rfl)⟩; exact ⟨hne_say_b, Or.inr (Or.inr rfl)⟩
    have hsub_case : ∀ (a' b' : V), a' ≠ b' → a' ≠ z → b' ≠ z → a' ≠ y → b' ≠ y →
        baseOf O (qOfE e heD) = s(a', b') → (qOfE e heD).1 = {a', b', z} →
        (fOfE e heD).1 = {a', b', y} → (Gs.get i).1 = s(a', y) →
        s(b', y) ∈ e → s(b', y) ≠ s(a', y) →
        ∃ (w_nc g_nc : Sym2 V), w_nc ∈ e ∧ w_nc ≠ (Gs.get i).1 ∧ g_nc ∈ G.edgeFinset ∧ ¬ g_nc.IsDiag ∧
          ∀ (e' : Sym2 (Sym2 V)) (he' : e' ∈ laterEdges i) (T : UndirTri G),
            IsCheckPair e e' heD (hlater_sub_D1 i he') T →
            w_nc ∈ e' ∧ g_nc ∈ triEdges T ∧ g_nc ∈ B := by
      intro a' b' hab' haz' hbz' hay' hby' hbq' hqv' hfv' hvi_eq hsby_e hsby_ne
      have hgb_q : s(b', z) ∈ triEdges (qOfE e heD) :=
        mem_triEdges_iff.mpr ⟨hbz', by rw [hqv']; simp, by rw [hqv']; simp⟩
      refine ⟨s(b', y), s(b', z), hsby_e, hvi_eq ▸ hsby_ne, triEdges_subset_edgeFinset _ hgb_q,
        triEdges_not_isDiag hgb_q, fun e' he' T hPT => ?_⟩
      have he_ne_e' : e ≠ e' := fun h => hlater_no_ctr i e' he' (h ▸ hvi_in)
      obtain ⟨a₁, b₁, _, z₁, _, y₁, ha1b1, _, ha1z1, _, ha1y1, _, hb1eq, _, hq1v, _, hf1v, _, _, _, hg1T, _, hg1B, _, hsay1_e, hsay1_e'⟩ :=
        hpair_unpack e heD e' (hlater_sub_D1 i he') he_ne_e' T hPT
      have hsay1_ne_vi : s(a₁, y₁) ≠ (Gs.get i).1 := fun h => hlater_no_ctr i e' he' (h ▸ hsay1_e')
      -- Since `s(a₁, y₁) ∈ e = {s(a', y), s(b', y)}` and `s(a₁, y₁) ≠ s(a', y)`, we MUST have `s(a₁, y₁) = s(b', y)`!
      have hsay1_eq : s(a₁, y₁) = s(b', y) := by
        have hm := (hinc_pair s(a₁, y₁)).mp hsay1_e
        -- Note `{s(b, y), s(a, y)} = {s(b', y), s(a', y)}` because `s(a', b') = s(a, b)`!
        have hab_eq : s(a', b') = s(a, b) := hbq'.symm.trans hbq
        have hm' : s(a₁, y₁) = s(b', y) ∨ s(a₁, y₁) = s(a', y) := by
          rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hm
          · exact hm.symm
        exact hm'.resolve_right (hvi_eq ▸ hsay1_ne_vi)
      -- Since `a₁ ∈ s(a', b')` AND `a₁ ∈ s(b', y)` (and `a' ∉ s(b', y)`), we MUST have `a₁ = b'`!
      have ha1_eq : a₁ = b' := by
        have ha1_in1 : a₁ ∈ s(a', b') := (hb1eq.symm.trans hbq') ▸ Sym2.mem_mk_left _ _
        have ha1_in2 : a₁ ∈ s(b', y) := hsay1_eq ▸ Sym2.mem_mk_left _ _
        rw [Sym2.mem_iff] at ha1_in1 ha1_in2
        rcases ha1_in1 with rfl | rfl
        · rcases ha1_in2 with h | h <;> [exact (hab' h).elim; exact (hay' h).elim]
        · rfl
      subst a₁
      -- `z₁ = z` (since `qOfE e = {b', b₁, z₁} = {a', b', z}` and `b₁ = a'`!)
      have hb1_eq : b₁ = a' := by
        have hEq : s(b', b₁) = s(a', b') := hb1eq.symm.trans hbq'
        rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact (hab' h.symm).elim; exact h]
      subst b₁
      have hz1_eq : z₁ = z := by
        have hz1m : z₁ ∈ ({a', b', z} : Finset V) := by rw [← hqv', hq1v]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
        have hne_za : z₁ ≠ a' := fun h => by
          have h3 := (qOfE e heD).2.1; rw [hq1v, h] at h3
          have : ({b', a', a'} : Finset V) = {b', a'} := by ext u; simp
          rw [this] at h3; have hle := Finset.card_insert_le b' ({a'} : Finset V); rw [Finset.card_singleton] at hle; omega
        rcases hz1m with h | h | h <;> first | exact (hne_za h).elim | exact (ha1z1 h.symm).elim | exact h
      subst hz1_eq
      exact ⟨hsay1_eq ▸ hsay1_e', hg1T, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hg1B).2)⟩
    rcases (hinc_pair (Gs.get i).1).mp hvi_in with hvi_b | hvi_a
    · exact hsub_case b a hab.symm hbz haz hby hay (hbq.trans Sym2.eq_swap)
        (by rw [hqv, Finset.insert_comm a b]) (by rw [hfv, Finset.insert_comm a b]) hvi_b
        ((hinc_pair _).mpr (Or.inr rfl)) hne_say_sby
    · exact hsub_case a b hab haz hbz hay hby hbq hqv hfv hvi_a
        ((hinc_pair _).mpr (Or.inl rfl)) hne_say_sby.symm
  -- Helper: for 3 pairwise distinct edges `e₁, e₂, e₃ ∈ (Gs.get i).2`, AT MOST TWO pairs possess check triangles,
  -- and we get an internal rule list of total weight `≤ 3` covering ALL internal check triangles among `{e₁, e₂, e₃}`!
  have hex_three_internal : ∀ (i : Fin Gs.length) (e₁ e₂ e₃ : Sym2 (Sym2 V))
      (h1 : e₁ ∈ (Gs.get i).2) (h2 : e₂ ∈ (Gs.get i).2) (h3 : e₃ ∈ (Gs.get i).2),
      e₁ ≠ e₂ → e₂ ≠ e₃ → e₁ ≠ e₃ →
      ∃ L : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
        (∀ r ∈ L, r.1 ∈ G.edgeFinset) ∧
        (∀ r ∈ L, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) ∧
        (L.map fun r => r.2.2).sum ≤ 3 ∧
        ∀ (c : V → Bool) (T : UndirTri G),
          (IsCheckPair e₁ e₂ ((hGs_sub _ (List.get_mem _ _)).1 h1) ((hGs_sub _ (List.get_mem _ _)).1 h2) T ∨
           IsCheckPair e₂ e₃ ((hGs_sub _ (List.get_mem _ _)).1 h2) ((hGs_sub _ (List.get_mem _ _)).1 h3) T ∨
           IsCheckPair e₁ e₃ ((hGs_sub _ (List.get_mem _ _)).1 h1) ((hGs_sub _ (List.get_mem _ _)).1 h3) T) →
          (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ B) → ∃ r ∈ L, r.2.1 c ∧ r.1 ∈ triEdges T := by
    intro i e₁ e₂ e₃ h1 h2 h3 h12 h23 h13
    have h1D : e₁ ∈ D1.edgeFinset := (hGs_sub _ (List.get_mem _ _)).1 h1
    have h2D : e₂ ∈ D1.edgeFinset := (hGs_sub _ (List.get_mem _ _)).1 h2
    have h3D : e₃ ∈ D1.edgeFinset := (hGs_sub _ (List.get_mem _ _)).1 h3
    have hv1 : (Gs.get i).1 ∈ e₁ := (hGs_sub _ (List.get_mem _ _)).2.2 e₁ h1
    have hv2 : (Gs.get i).1 ∈ e₂ := (hGs_sub _ (List.get_mem _ _)).2.2 e₂ h2
    have hv3 : (Gs.get i).1 ∈ e₃ := (hGs_sub _ (List.get_mem _ _)).2.2 e₃ h3
    -- Helper: extract the unique center-tail & apex `(a_q, z_q)` determined by ANY check triangle between two edges of group `i`!
    -- Even cleaner: prove directly that any two adjacent pairs `(qa, qb)` and `(qb, qc)` in group `i` share the SAME tail `a`
    -- and yield a weight-3 rule list via `card_boolFn_four_pattern`!
    have htwo_adj : ∀ (ea eb ec : Sym2 (Sym2 V))
        (ha : ea ∈ (Gs.get i).2) (hb : eb ∈ (Gs.get i).2) (hc : ec ∈ (Gs.get i).2),
        ea ≠ eb → eb ≠ ec → ea ≠ ec →
        (∃ Tab, IsCheckPair ea eb ((hGs_sub _ (List.get_mem _ _)).1 ha) ((hGs_sub _ (List.get_mem _ _)).1 hb) Tab) →
        (∃ Tbc, IsCheckPair eb ec ((hGs_sub _ (List.get_mem _ _)).1 hb) ((hGs_sub _ (List.get_mem _ _)).1 hc) Tbc) →
        ∃ (a za zb zc : V) (Tab Tbc : UndirTri G),
          IsCheckPair ea eb ((hGs_sub _ (List.get_mem _ _)).1 ha) ((hGs_sub _ (List.get_mem _ _)).1 hb) Tab ∧
          IsCheckPair eb ec ((hGs_sub _ (List.get_mem _ _)).1 hb) ((hGs_sub _ (List.get_mem _ _)).1 hc) Tbc ∧
          a ≠ za ∧ a ≠ zb ∧ a ≠ zc ∧ za ≠ zb ∧ zb ≠ zc ∧ za ≠ zc ∧
          Tab.1 = {a, za, zb} ∧ Tbc.1 = {a, zb, zc} ∧
          baseOf O Tab = s(za, zb) ∧ baseOf O Tbc = s(zb, zc) ∧
          s(a, za) ∈ blueEdgesOf O (qOfE ea ((hGs_sub _ (List.get_mem _ _)).1 ha)) ∧
          s(a, zb) ∈ blueEdgesOf O (qOfE eb ((hGs_sub _ (List.get_mem _ _)).1 hb)) ∧
          s(a, zc) ∈ blueEdgesOf O (qOfE ec ((hGs_sub _ (List.get_mem _ _)).1 hc)) := by
      intro ea eb ec ha hb hc hab hbc hac ⟨Tab, hPab⟩ ⟨Tbc, hPbc⟩
      have haD := (hGs_sub _ (List.get_mem _ _)).1 ha
      have hbD := (hGs_sub _ (List.get_mem _ _)).1 hb
      have hcD := (hGs_sub _ (List.get_mem _ _)).1 hc
      have hva := (hGs_sub _ (List.get_mem _ _)).2.2 ea ha
      have hvb := (hGs_sub _ (List.get_mem _ _)).2.2 eb hb
      have hvc := (hGs_sub _ (List.get_mem _ _)).2.2 ec hc
      obtain ⟨a₁, ba, bb1, za, zb1, y₁, ha1ba, ha1bb1, ha1za, ha1zb1, ha1y1, hzazb1, hba, hbb1, hqav, hqbv1, _, hfbv1, hTabv, hTabb, _, _, hgaB, hgb1B, hs1a, hs1b⟩ :=
        hpair_unpack ea haD eb hbD hab Tab hPab
      obtain ⟨a₂, bb2, bc, zb2, zc, y₂, ha2bb2, ha2bc, ha2zb2, ha2zc, ha2y2, hzb2zc, hbb2, hbc_eq, hqbv2, hqcv, hfbv2, _, hTbcv, hTbcb, _, _, hgb2B, hgcB, hs2b, hs2c⟩ :=
        hpair_unpack eb hbD ec hcD hbc Tbc hPbc
      -- Both `s(a₁, y₁)` and `s(a₂, y₂)` MUST equal `(Gs.get i).1`!
      have hv1eq : s(a₁, y₁) = (Gs.get i).1 := hD1_shared_uniq ea eb hab _ _ hs1a hs1b hva hvb
      have hv2eq : s(a₂, y₂) = (Gs.get i).1 := hD1_shared_uniq eb ec hbc _ _ hs2b hs2c hvb hvc
      have hvy : s(a₁, y₁) = s(a₂, y₂) := hv1eq.trans hv2eq.symm
      -- Hence `a₁ = a₂` (unique vertex shared by `baseOf O (qOfE eb)` and `(Gs.get i).1` in `fOfE eb`)!
      have ha12 : a₁ = a₂ := by
        have hbbeq : s(a₁, bb1) = s(a₂, bb2) := hbb1.symm.trans hbb2
        rcases Sym2.eq_iff.mp hvy with ⟨h, _⟩ | ⟨h1', _⟩
        · exact h
        · exfalso
          have h3 := (fOfE eb hbD).2.1; rw [hfbv2] at h3
          have hy2in : y₂ ∈ ({a₂, bb2} : Finset V) := by
            have : a₁ ∈ s(a₂, bb2) := hbbeq ▸ Sym2.mem_mk_left _ _
            rw [Sym2.mem_iff] at this; rcases this with h | h <;> simp [← h1', h]
          have hsub : ({a₂, bb2, y₂} : Finset V) ⊆ {a₂, bb2} :=
            Finset.insert_subset (by simp) (Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr hy2in))
          have hle := Finset.card_le_card hsub; have hle2 := Finset.card_insert_le a₂ ({bb2} : Finset V); rw [Finset.card_singleton] at hle2; omega
      subst ha12
      have hbb_eq : bb1 = bb2 := by
        have hbbeq : s(a₁, bb1) = s(a₁, bb2) := hbb1.symm.trans hbb2
        rcases Sym2.eq_iff.mp hbbeq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact (ha1bb1 h.symm).elim]
      subst hbb_eq
      have hzb_eq : zb1 = zb2 := by
        have hm : zb1 ∈ ({a₁, bb1, zb2} : Finset V) := by rw [← hqbv2, hqbv1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hbbz : bb1 ≠ zb1 := fun h => by
          have h3 := (qOfE eb hbD).2.1; rw [hqbv1, h] at h3
          have : ({a₁, zb1, zb1} : Finset V) = {a₁, zb1} := by ext u; simp
          rw [this] at h3; have hle := Finset.card_insert_le a₁ ({zb1} : Finset V); rw [Finset.card_singleton] at hle; omega
        rcases hm with h | h | h <;> first | exact (ha1zb1 h.symm).elim | exact (hbbz h.symm).elim | exact h
      subst hzb_eq
      -- `za ≠ zc` because `qOfE ea ≠ qOfE ec` are edge-disjoint (else `s(a₁, za) ∈ triEdges qOfE ea ∩ triEdges qOfE ec`)!
      have hzac : za ≠ zc := fun h => by
        subst h
        have hqac : qOfE ea haD ≠ qOfE ec hcD := fun heq => hac (hqOfE_inj ea haD ec hcD heq)
        exact Finset.disjoint_left.mp (hAdm.2.2.2.1.2 _ (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE ea haD)).1).1
          _ (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE ec hcD)).1).1 hqac)
          (mem_triEdges_iff.mpr ⟨ha1za, by rw [hqav]; simp, by rw [hqav]; simp⟩)
          (mem_triEdges_iff.mpr ⟨ha1za, by rw [hqcv]; simp, by rw [hqcv]; simp⟩)
      exact ⟨a₁, za, zb1, zc, Tab, Tbc, hPab, hPbc, ha1za, ha1zb1, ha2zc, hzazb1, hzb2zc, hzac,
        hTabv, hTbcv, hTabb, hTbcb, hgaB, hgb1B, hgcB⟩
    -- Build weight-3 rules for two adjacent existing pairs `(ea, eb)` and `(eb, ec)`!
    have htwo_rules : ∀ (ea eb ec : Sym2 (Sym2 V))
        (ha : ea ∈ (Gs.get i).2) (hb : eb ∈ (Gs.get i).2) (hc : ec ∈ (Gs.get i).2),
        ea ≠ eb → eb ≠ ec → ea ≠ ec →
        (∃ Tab, IsCheckPair ea eb ((hGs_sub _ (List.get_mem _ _)).1 ha) ((hGs_sub _ (List.get_mem _ _)).1 hb) Tab) →
        (∃ Tbc, IsCheckPair eb ec ((hGs_sub _ (List.get_mem _ _)).1 hb) ((hGs_sub _ (List.get_mem _ _)).1 hc) Tbc) →
        ∃ L : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
          (∀ r ∈ L, r.1 ∈ G.edgeFinset) ∧
          (∀ r ∈ L, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) ∧
          (L.map fun r => r.2.2).sum ≤ 3 ∧
          ∀ (c : V → Bool) (T : UndirTri G),
            (IsCheckPair ea eb ((hGs_sub _ (List.get_mem _ _)).1 ha) ((hGs_sub _ (List.get_mem _ _)).1 hb) T ∨
             IsCheckPair eb ec ((hGs_sub _ (List.get_mem _ _)).1 hb) ((hGs_sub _ (List.get_mem _ _)).1 hc) T) →
            (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ B) → ∃ r ∈ L, r.2.1 c ∧ r.1 ∈ triEdges T := by
      intro ea eb ec ha hb hc hab hbc hac hEab hEbc
      obtain ⟨a, za, zb, zc, Tab, Tbc, hPab, hPbc, haza, hazb, hazc, hzab, hzbc, hzac,
        hTabv, hTbcv, _, _, hgaBlue, hgbBlue, hgcBlue⟩ := htwo_adj ea eb ec ha hb hc hab hbc hac hEab hEbc
      have hgaB : s(a, za) ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hgaBlue).2)
      have hgbB : s(a, zb) ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hgbBlue).2)
      have hgcB : s(a, zc) ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hgcBlue).2)
      have hTabe := triEdges_eq_of_verts haza hazb hzab hTabv
      have hTbce := triEdges_eq_of_verts hazb hazc hzbc hTbcv
      let r1 : Sym2 V × ((V → Bool) → Prop) × ℕ :=
        (s(za, zb), fun c => c a ≠ c za ∧ c a ≠ c zb ∧ (if true then c a = c zc else c a ≠ c zc), 1)
      let r2 : Sym2 V × ((V → Bool) → Prop) × ℕ :=
        (s(zb, zc), fun c => c a ≠ c zb ∧ c a ≠ c zc ∧ (if true then c a = c za else c a ≠ c za), 1)
      let r3 : Sym2 V × ((V → Bool) → Prop) × ℕ :=
        (s(a, zb), fun c => c a ≠ c za ∧ c a ≠ c zb ∧ (if false then c a = c zc else c a ≠ c zc), 1)
      refine ⟨[r1, r2, r3], ?_, ?_, by simp [r1, r2, r3], ?_⟩
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact triEdges_subset_edgeFinset Tab (by rw [hTabe]; simp [r1])
        · exact triEdges_subset_edgeFinset Tbc (by rw [hTbce]; simp [r2])
        · exact triEdges_subset_edgeFinset Tab (by rw [hTabe]; simp [r3])
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact le_of_eq (by simpa [r1] using card_boolFn_four_pattern haza hazb hazc hzab hzac hzbc true)
        · exact le_of_eq (by simpa [r2] using card_boolFn_four_pattern hazb hazc haza hzbc hzab.symm hzac.symm true)
        · exact le_of_eq (by simpa [r3] using card_boolFn_four_pattern haza hazb hazc hzab hzac hzbc false)
      · intro c T hT hnoM
        rcases hT with hTab | hTbc
        · have hEq : T = Tab := hpair_uniq ea _ eb _ hab T Tab hTab hPab
          subst T
          have h1 : c a ≠ c za := fun h => hnoM s(a, za) (by rw [hTabe]; simp) (by rw [isMonoEdge_mk]; exact h) hgaB
          have h2 : c a ≠ c zb := fun h => hnoM s(a, zb) (by rw [hTabe]; simp) (by rw [isMonoEdge_mk]; exact h) hgbB
          by_cases h3 : c a = c zc
          · exact ⟨r1, by simp, ⟨h1, h2, by simpa using h3⟩, by rw [hTabe]; simp [r1]⟩
          · exact ⟨r3, by simp, ⟨h1, h2, by simpa using h3⟩, by rw [hTabe]; simp [r3]⟩
        · have hEq : T = Tbc := hpair_uniq eb _ ec _ hbc T Tbc hTbc hPbc
          subst T
          have h2 : c a ≠ c zb := fun h => hnoM s(a, zb) (by rw [hTbce]; simp) (by rw [isMonoEdge_mk]; exact h) hgbB
          have h3 : c a ≠ c zc := fun h => hnoM s(a, zc) (by rw [hTbce]; simp) (by rw [isMonoEdge_mk]; exact h) hgcB
          by_cases h1 : c a = c za
          · exact ⟨r2, by simp, ⟨h2, h3, by simpa using h1⟩, by rw [hTbce]; simp [r2]⟩
          · exact ⟨r3, by simp, ⟨h1, h2, by simpa using h3⟩, by rw [hTbce]; simp [r3]⟩
    -- Helper: for any one-red `q`, if `s(a, u), s(a, v) ∈ blueEdgesOf O q` with `a ≠ u` and `a ≠ v` and `u ≠ v`,
    -- then `u = v` (Wait: `a` could be the apex `z` of `q`, in which case `s(a, u)` and `s(a, v)` are BOTH blue edges!
    -- Here `a ∈ baseOf O q`, so `a` is NEVER the apex `z` of `q`!)
    have hblue_uniq_of_base : ∀ (q : UndirTri G) (a u v : V), IsOneRed O q →
        a ∈ baseOf O q → s(a, u) ∈ blueEdgesOf O q → s(a, v) ∈ blueEdgesOf O q → u = v := by
      intro q a u v hqor haB hu hv
      obtain ⟨p₁, p₂, z, hp12, hp1z, hp2z, hbq, _, _, hblue⟩ := unpack_oneRed hqor
      rw [hbq, Sym2.mem_iff] at haB
      rw [hblue, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases haB with rfl | rfl
      · have hu_z : u = z := by
          rcases hu with h | h
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (hp12 h1).elim; exact (hp1z h1).elim]
          · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2; exact (hp1z h1).elim]
        have hv_z : v = z := by
          rcases hv with h | h
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (hp12 h1).elim; exact (hp1z h1).elim]
          · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2; exact (hp1z h1).elim]
        exact hu_z.trans hv_z.symm
      · have hu_z : u = z := by
          rcases hu with h | h
          · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2; exact (hp2z h1).elim]
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (hp12 h1.symm).elim; exact (hp2z h1).elim]
        have hv_z : v = z := by
          rcases hv with h | h
          · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2; exact (hp2z h1).elim]
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (hp12 h1.symm).elim; exact (hp2z h1).elim]
        exact hu_z.trans hv_z.symm
    -- Rule out all 3 pairs simultaneously via `no_allRed_of_maxO`!
    have hnot_all3 : ¬ ((∃ T, IsCheckPair e₁ e₂ h1D h2D T) ∧
        (∃ T, IsCheckPair e₂ e₃ h2D h3D T) ∧ (∃ T, IsCheckPair e₁ e₃ h1D h3D T)) := by
      rintro ⟨hE12, hE23, ⟨T13, hP13⟩⟩
      obtain ⟨a, z₁, z₂, z₃, T12, T23, hP12, hP23, haz1, haz2, haz3, hz12, hz23, hz13,
        hT12v, hT23v, hT12b, hT23b, hg1_blue, _, hg3_blue⟩ := htwo_adj e₁ e₂ e₃ h1 h2 h3 h12 h23 h13 hE12 hE23
      obtain ⟨a'', z₂'', z₁'', z₃'', T21, T13'', hP21, hP13'', _, _, _, _, _, _,
        hT21v, hT13v'', hT21b, hT13b'', _, hg1_blue'', hg3_blue''⟩ :=
        htwo_adj e₂ e₁ e₃ h2 h1 h3 h12.symm h13 h23 ⟨T12, ⟨hP12.1, hP12.2.2, hP12.2.1⟩⟩ ⟨T13, hP13⟩
      have hT21_eq : T21 = T12 := hpair_uniq e₂ h2D e₁ h1D h12.symm T21 T12 hP21 ⟨hP12.1, hP12.2.2, hP12.2.1⟩
      have ha_eq : a = a'' := by
        have hb_eq : s(z₁, z₂) = s(z₂'', z₁'') := hT12b.symm.trans (congrArg (baseOf O) hT21_eq.symm |>.trans hT21b)
        have ham : a ∈ ({a'', z₂'', z₁''} : Finset V) := by rw [← hT21v, hT21_eq, hT12v]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ham
        rcases ham with h | h | h
        · exact h
        · exfalso; have : a ∈ s(z₁, z₂) := hb_eq ▸ h ▸ Sym2.mem_mk_left _ _
          rw [Sym2.mem_iff] at this; rcases this with h' | h' <;> [exact haz1 h'; exact haz2 h']
        · exfalso; have : a ∈ s(z₁, z₂) := hb_eq ▸ h ▸ Sym2.mem_mk_right _ _
          rw [Sym2.mem_iff] at this; rcases this with h' | h' <;> [exact haz1 h'; exact haz2 h']
      subst a''
      -- `a ∈ baseOf O (qOfE e₁)` and `a ∈ baseOf O (qOfE e₃)` (from `hpair_unpack` on `T12` and `T23`)!
      have ha_b1 : a ∈ baseOf O (qOfE e₁ h1D) := by
        obtain ⟨ax, _, _, z1x, z2x, _, _, _, _, _, _, _, hbx, _, _, _, _, _, hTx, hTbx, _, _, _, _, _, _⟩ :=
          hpair_unpack e₁ h1D e₂ h2D h12 T12 hP12
        have hax : a = ax := by
          have hb_eq : s(z₁, z₂) = s(z1x, z2x) := hT12b.symm.trans hTbx
          have hm : a ∈ ({ax, z1x, z2x} : Finset V) := by rw [← hTx, hT12v]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact h
          · exfalso; have : a ∈ s(z₁, z₂) := hb_eq ▸ h ▸ Sym2.mem_mk_left _ _
            rw [Sym2.mem_iff] at this; rcases this with h' | h' <;> [exact haz1 h'; exact haz2 h']
          · exfalso; have : a ∈ s(z₁, z₂) := hb_eq ▸ h ▸ Sym2.mem_mk_right _ _
            rw [Sym2.mem_iff] at this; rcases this with h' | h' <;> [exact haz1 h'; exact haz2 h']
        rw [hbx, hax]; exact Sym2.mem_mk_left _ _
      have ha_b3 : a ∈ baseOf O (qOfE e₃ h3D) := by
        obtain ⟨ax, _, _, z2x, z3x, _, _, _, _, _, _, _, _, hbx, _, _, _, _, hTx, hTbx, _, _, _, _, _, _⟩ :=
          hpair_unpack e₂ h2D e₃ h3D h23 T23 hP23
        have hax : a = ax := by
          have hb_eq : s(z₂, z₃) = s(z2x, z3x) := hT23b.symm.trans hTbx
          have hm : a ∈ ({ax, z2x, z3x} : Finset V) := by rw [← hTx, hT23v]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact h
          · exfalso; have : a ∈ s(z₂, z₃) := hb_eq ▸ h ▸ Sym2.mem_mk_left _ _
            rw [Sym2.mem_iff] at this; rcases this with h' | h' <;> [exact haz2 h'; exact haz3 h']
          · exfalso; have : a ∈ s(z₂, z₃) := hb_eq ▸ h ▸ Sym2.mem_mk_right _ _
            rw [Sym2.mem_iff] at this; rcases this with h' | h' <;> [exact haz2 h'; exact haz3 h']
        rw [hbx, hax]; exact Sym2.mem_mk_left _ _
      have hz1_eq : z₁'' = z₁ := hblue_uniq_of_base _ a z₁'' z₁
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE e₁ h1D)).1).2 ha_b1 hg1_blue'' hg1_blue
      have hz3_eq : z₃'' = z₃ := hblue_uniq_of_base _ a z₃'' z₃
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE e₃ h3D)).1).2 ha_b3 hg3_blue'' hg3_blue
      subst z₁''; subst z₃''
      -- Form the all-red triangle `Tz = {z₁, z₂, z₃}` contradicting `no_allRed_of_maxO`!
      have hadj12 : G.Adj z₁ z₂ := T12.2.2 z₁ (by rw [hT12v]; simp) z₂ (by rw [hT12v]; simp) hz12
      have hadj23 : G.Adj z₂ z₃ := T23.2.2 z₂ (by rw [hT23v]; simp) z₃ (by rw [hT23v]; simp) hz23
      have hadj13 : G.Adj z₁ z₃ := T13''.2.2 z₁ (by rw [hT13v'']; simp) z₃ (by rw [hT13v'']; simp) hz13
      let Tz : UndirTri G := ⟨{z₁, z₂, z₃}, ⟨by
        rw [Finset.card_insert_of_notMem (by simp [hz12, hz13]), Finset.card_pair hz23],
        fun p hp q hq hpq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          all_goals first | exact (hpq rfl).elim | exact hadj12 | exact hadj12.symm
                          | exact hadj23 | exact hadj23.symm | exact hadj13 | exact hadj13.symm⟩⟩
      have hTze := triEdges_eq_of_verts hz12 hz13 hz23 (rfl : Tz.1 = {z₁, z₂, z₃})
      have hTz_red : IsAllRed O Tz := by
        rw [IsAllRed, Finset.disjoint_left]; intro e heT heO
        rw [hTze, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · exact baseOf_notMem_packEdges hP12.1.2.1 (hT12b ▸ heO)
        · exact baseOf_notMem_packEdges hP23.1.2.1 (hT23b ▸ heO)
        · exact baseOf_notMem_packEdges hP13''.1.2.1 (hT13b'' ▸ heO)
      exact no_allRed_of_maxO hAdm.1 hExt.2.1 Tz hTz_red
    -- Case-split on the 3 pair existence predicates `(P12, P23, P13)`!
    by_cases hE12 : ∃ T, IsCheckPair e₁ e₂ h1D h2D T
    · by_cases hE23 : ∃ T, IsCheckPair e₂ e₃ h2D h3D T
      · have hno13 : ¬ ∃ T, IsCheckPair e₁ e₃ h1D h3D T := fun h => hnot_all3 ⟨hE12, hE23, h⟩
        obtain ⟨L, hLG, hLw, hLs, hLcov⟩ := htwo_rules e₁ e₂ e₃ h1 h2 h3 h12 h23 h13 hE12 hE23
        exact ⟨L, hLG, hLw, hLs, fun c T hT hnoM => by
          rcases hT with h | h | h
          · exact hLcov c T (Or.inl h) hnoM
          · exact hLcov c T (Or.inr h) hnoM
          · exact (hno13 ⟨T, h⟩).elim⟩
      · by_cases hE13 : ∃ T, IsCheckPair e₁ e₃ h1D h3D T
        · obtain ⟨L, hLG, hLw, hLs, hLcov⟩ := htwo_rules e₂ e₁ e₃ h2 h1 h3 h12.symm h13 h23
            (by obtain ⟨T, hP⟩ := hE12; exact ⟨T, hP.1, hP.2.2, hP.2.1⟩) hE13
          exact ⟨L, hLG, hLw, hLs, fun c T hT hnoM => by
            rcases hT with h | h | h
            · exact hLcov c T (Or.inl ⟨h.1, h.2.2, h.2.1⟩) hnoM
            · exact (hE23 ⟨T, h⟩).elim
            · exact hLcov c T (Or.inr h) hnoM⟩
        · obtain ⟨L, hLG, hLw, hLs, hLcov⟩ := hex_pair_rules e₁ h1D e₂ h2D h12
          exact ⟨L, hLG, hLw, hLs.trans (by decide), fun c T hT hnoM => by
            rcases hT with h | h | h
            · exact hLcov c T h hnoM
            · exact (hE23 ⟨T, h⟩).elim
            · exact (hE13 ⟨T, h⟩).elim⟩
    · by_cases hE23 : ∃ T, IsCheckPair e₂ e₃ h2D h3D T
      · by_cases hE13 : ∃ T, IsCheckPair e₁ e₃ h1D h3D T
        · obtain ⟨L, hLG, hLw, hLs, hLcov⟩ := htwo_rules e₁ e₃ e₂ h1 h3 h2 h13 h23.symm h12
            hE13 (by obtain ⟨T, hP⟩ := hE23; exact ⟨T, hP.1, hP.2.2, hP.2.1⟩)
          exact ⟨L, hLG, hLw, hLs, fun c T hT hnoM => by
            rcases hT with h | h | h
            · exact (hE12 ⟨T, h⟩).elim
            · exact hLcov c T (Or.inr ⟨h.1, h.2.2, h.2.1⟩) hnoM
            · exact hLcov c T (Or.inl h) hnoM⟩
        · obtain ⟨L, hLG, hLw, hLs, hLcov⟩ := hex_pair_rules e₂ h2D e₃ h3D h23
          exact ⟨L, hLG, hLw, hLs.trans (by decide), fun c T hT hnoM => by
            rcases hT with h | h | h
            · exact (hE12 ⟨T, h⟩).elim
            · exact hLcov c T h hnoM
            · exact (hE13 ⟨T, h⟩).elim⟩
      · by_cases hE13 : ∃ T, IsCheckPair e₁ e₃ h1D h3D T
        · obtain ⟨L, hLG, hLw, hLs, hLcov⟩ := hex_pair_rules e₁ h1D e₃ h3D h13
          exact ⟨L, hLG, hLw, hLs.trans (by decide), fun c T hT hnoM => by
            rcases hT with h | h | h
            · exact (hE12 ⟨T, h⟩).elim
            · exact (hE23 ⟨T, h⟩).elim
            · exact hLcov c T h hnoM⟩
        · exact ⟨[], by simp, by simp, by simp, fun _ T hT _ => by
            rcases hT with h | h | h
            · exact (hE12 ⟨T, h⟩).elim
            · exact (hE23 ⟨T, h⟩).elim
            · exact (hE13 ⟨T, h⟩).elim⟩
  -- Step 3: Build per-group rule list `grpRules i` for each `i : Fin Gs.length`!
  have hex_grp : ∀ i : Fin Gs.length,
      ∃ L : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
        (∀ r ∈ L, r.1 ∈ G.edgeFinset) ∧
        (∀ r ∈ L, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) ∧
        (L.map fun r => r.2.2).sum +
          (if (Gs.get i).2.card = 1 then 8 else if (Gs.get i).2.card = 2 then 10 else 9) ≤
          8 * (Gs.get i).2.card ∧
        (∀ (c : V → Bool) (T : UndirTri G) (e₁ e₂ : Sym2 (Sym2 V))
            (h1 : e₁ ∈ (Gs.get i).2) (h2 : e₂ ∈ D1.edgeFinset),
          e₁ ≠ e₂ →
          (e₂ ∈ (Gs.get i).2 ∨ e₂ ∈ laterEdges i) →
          IsCheckPair e₁ e₂ ((hGs_sub _ (List.get_mem _ _)).1 h1) h2 T →
          (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ B) →
          ∃ r ∈ L, r.2.1 c ∧ r.1 ∈ triEdges T) := by
    intro i
    let Ei := (Gs.get i).2
    have hEi_sub : Ei ⊆ D1.edgeFinset := (hGs_sub _ (List.get_mem _ _)).1
    have hEi_pos : 1 ≤ Ei.card := Finset.card_pos.mpr (hGs_sub _ (List.get_mem _ _)).2.1
    by_cases hd1 : Ei.card = 1
    · -- `d = 1`: ZERO rules (`weight = 0`, `0 + 8 ≤ 8 * 1`)!
      refine ⟨[], by simp, by simp, by dsimp only [Ei] at hd1; rw [hd1]; norm_num, fun _ T e₁ e₂ h1 h2 he12 hor hPT _ => ?_⟩
      exfalso
      rcases hor with h2i | h2lat
      · exact he12 (Finset.card_le_one.mp (le_of_eq hd1) e₁ h1 e₂ h2i)
      · obtain ⟨w_nc, _, hw_e1, hw_ne, _, _, hwc⟩ := hex_ext_rule i e₁ h1
        have hw_e2 := (hwc e₂ h2lat T hPT).1
        have hle := hGs_deg i e₁ h1 w_nc hw_e1 hw_ne
        have hpos : 0 < ((laterEdges i).filter fun e' => w_nc ∈ e').card :=
          Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h2lat, hw_e2⟩⟩
        dsimp only [Ei] at hd1; dsimp only [laterEdges] at hpos; omega
    · by_cases hd2 : Ei.card = 2
      · -- `d = 2`: internal pair (`≤ 2`) + external pair for `e₁` (`≤ 2`) + external pair for `e₂` (`≤ 2`) -> `≤ 6`!
        obtain ⟨e₁, e₂, he12, hEi_eq⟩ := Finset.card_eq_two.mp hd2
        have h1i : e₁ ∈ Ei := hEi_eq ▸ by simp
        have h2i : e₂ ∈ Ei := hEi_eq ▸ by simp
        obtain ⟨L_int, hLint_G, hLint_w, hLint_s, hLint_cov⟩ := hex_pair_rules e₁ (hEi_sub h1i) e₂ (hEi_sub h2i) he12
        have hex_ext2 : ∀ (ea : Sym2 (Sym2 V)) (ha : ea ∈ Ei),
            ∃ L : List (Sym2 V × ((V → Bool) → Prop) × ℕ),
              (∀ r ∈ L, r.1 ∈ G.edgeFinset) ∧
              (∀ r ∈ L, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V) ∧
              (L.map fun r => r.2.2).sum ≤ 2 ∧
              ∀ (c : V → Bool) (T : UndirTri G) (eb : Sym2 (Sym2 V)) (hb : eb ∈ laterEdges i),
                IsCheckPair ea eb (hEi_sub ha) (hlater_sub_D1 i hb) T →
                (∀ e ∈ triEdges T, isMonoEdge c e → e ∉ B) → ∃ r ∈ L, r.2.1 c ∧ r.1 ∈ triEdges T := by
          intro ea ha
          obtain ⟨w_nc, _, hw_ea, hw_ne, _, _, hwc⟩ := hex_ext_rule i ea ha
          let S_lat := (laterEdges i).filter fun e' => w_nc ∈ e'
          have hS_le1 : S_lat.card ≤ 1 := by
            have := hGs_deg i ea ha w_nc hw_ea hw_ne
            dsimp only [Ei] at hd2; dsimp only [S_lat, laterEdges]; omega
          by_cases hSne : S_lat.Nonempty
          · obtain ⟨eb0, heb0_eq⟩ := Finset.card_eq_one.mp (le_antisymm hS_le1 (Finset.card_pos.mpr hSne))
            have heb0_S : eb0 ∈ S_lat := heb0_eq ▸ Finset.mem_singleton_self eb0
            have heb0_lat : eb0 ∈ laterEdges i := (Finset.mem_filter.mp heb0_S).1
            have hea_ne_eb0 : ea ≠ eb0 := fun h =>
              hlater_no_ctr i eb0 heb0_lat (h ▸ (hGs_sub _ (List.get_mem _ _)).2.2 ea ha)
            obtain ⟨L, hLG, hLw, hLs, hLcov⟩ := hex_pair_rules ea (hEi_sub ha) eb0 (hlater_sub_D1 i heb0_lat) hea_ne_eb0
            refine ⟨L, hLG, hLw, hLs, fun c T eb hb hPT hnoM => ?_⟩
            have heb_S : eb ∈ S_lat := Finset.mem_filter.mpr ⟨hb, (hwc eb hb T hPT).1⟩
            have heb_eq : eb = eb0 := Finset.mem_singleton.mp (heb0_eq ▸ heb_S)
            subst eb; exact hLcov c T hPT hnoM
          · refine ⟨[], by simp, by simp, by simp, fun _ T eb hb hPT _ => ?_⟩
            exact (hSne ⟨eb, Finset.mem_filter.mpr ⟨hb, (hwc eb hb T hPT).1⟩⟩).elim
        obtain ⟨L_ext1, hLe1_G, hLe1_w, hLe1_s, hLe1_cov⟩ := hex_ext2 e₁ h1i
        obtain ⟨L_ext2, hLe2_G, hLe2_w, hLe2_s, hLe2_cov⟩ := hex_ext2 e₂ h2i
        refine ⟨L_int ++ L_ext1 ++ L_ext2, ?_, ?_, ?_, ?_⟩
        · intro r hr; simp only [List.mem_append] at hr
          rcases hr with (hr | hr) | hr; exact hLint_G r hr; exact hLe1_G r hr; exact hLe2_G r hr
        · intro r hr; simp only [List.mem_append] at hr
          rcases hr with (hr | hr) | hr; exact hLint_w r hr; exact hLe1_w r hr; exact hLe2_w r hr
        · rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
          change _ + (if Ei.card = 1 then 8 else if Ei.card = 2 then 10 else 9) ≤ 8 * Ei.card
          rw [hd2]; norm_num; omega
        · intro c T ea eb ha hb hab hor hPT hnoM
          have ha_or : ea = e₁ ∨ ea = e₂ := by
            have : ea ∈ Ei := ha; rw [hEi_eq, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          rcases hor with hbi | hblat
          · have hb_or : eb = e₁ ∨ eb = e₂ := by
              have : eb ∈ Ei := hbi; rw [hEi_eq, Finset.mem_insert, Finset.mem_singleton] at this; exact this
            rcases ha_or with ha' | ha' <;> rcases hb_or with hb' | hb'
            · subst ea; subst eb; exact (hab rfl).elim
            · subst ea; subst eb; obtain ⟨r, hr, hrc, hre⟩ := hLint_cov c T hPT hnoM
              exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hrc, hre⟩
            · subst ea; subst eb; obtain ⟨r, hr, hrc, hre⟩ := hLint_cov c T ⟨hPT.1, hPT.2.2, hPT.2.1⟩ hnoM
              exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hrc, hre⟩
            · subst ea; subst eb; exact (hab rfl).elim
          · rcases ha_or with ha' | ha'
            · subst ea; obtain ⟨r, hr, hrc, hre⟩ := hLe1_cov c T eb hblat hPT hnoM
              exact ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hrc, hre⟩
            · subst ea; obtain ⟨r, hr, hrc, hre⟩ := hLe2_cov c T eb hblat hPT hnoM
              exact ⟨r, List.mem_append_right _ hr, hrc, hre⟩
      · -- `3 ≤ d`: pick 3 distinct `e₁, e₂, e₃ ∈ Ei`, unselected (`8 * (d - 3)`), 3 non-center gates (`12`), 3-pair internal (`≤ 3`)!
        have hd3 : 3 ≤ Ei.card := by omega
        obtain ⟨e₁, h1i, e₂, h2i, e₃, h3i, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < Ei.card)
        let S3 : Finset (Sym2 (Sym2 V)) := {e₁, e₂, e₃}
        have hS3_sub : S3 ⊆ Ei := Finset.insert_subset h1i (Finset.insert_subset h2i (Finset.singleton_subset_iff.mpr h3i))
        have hS3_card : S3.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        let U_rest : Finset (Sym2 (Sym2 V)) := Ei \ S3
        have hU_card : U_rest.card = Ei.card - 3 := by
          dsimp only [U_rest]; rw [Finset.card_sdiff_of_subset hS3_sub, hS3_card]
        -- Unselected rules: for each `e ∈ U_rest`, both blue gates of `qOfE e` at weight `4` each (`8` per `e`)!
        let unselRules : List (Sym2 V × ((V → Bool) → Prop) × ℕ) :=
          U_rest.attach.toList.flatMap fun e =>
            (blueEdgesOf O (qOfE e.1 (hEi_sub (Finset.mem_sdiff.mp e.2).1))).toList.map
              fun g => (g, fun c => ¬ isMonoEdge c g, 4)
        have hunsel_sum : (unselRules.map fun r => r.2.2).sum ≤ 8 * U_rest.card := by
          have hfm : ∀ (L : List {e // e ∈ U_rest}) (f : {e // e ∈ U_rest} → List (Sym2 V × ((V → Bool) → Prop) × ℕ)) (c : ℕ),
              (∀ x ∈ L, ((f x).map fun r => r.2.2).sum ≤ c) →
              (((L.flatMap f).map fun r => r.2.2).sum) ≤ c * L.length := by
            intro L f c hfc
            induction L with
            | nil => simp
            | cons x xs ih =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
              have h1 := hfc x List.mem_cons_self
              have h2 := ih fun y hy => hfc y (List.mem_cons_of_mem _ hy)
              rw [Nat.mul_add, Nat.mul_one]; omega
          dsimp only [unselRules]
          refine (hfm U_rest.attach.toList _ 8 fun e _ => ?_).trans ?_
          · rw [List.map_map]
            have hconst : ∀ (L : List (Sym2 V)), (L.map (fun _ => 4)).sum = 4 * L.length := fun L => by
              induction L with
              | nil => simp
              | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
            change ((blueEdgesOf O (qOfE e.1 _)).toList.map fun _ => 4).sum ≤ 8
            rw [hconst, Finset.length_toList]
            dsimp only [blueEdgesOf]
            rw [(Finset.mem_filter.mp (Finset.mem_filter.mp (hqOfE e.1 _)).1).2]
          · rw [Finset.length_toList, Finset.card_attach]
        -- 3 non-center external gate rules for `{e₁, e₂, e₃}` (weight `4 + 4 + 4 = 12`)!
        obtain ⟨_, g1, _, _, hg1G, hg1nd, hg1ext⟩ := hex_ext_rule i e₁ h1i
        obtain ⟨_, g2, _, _, hg2G, hg2nd, hg2ext⟩ := hex_ext_rule i e₂ h2i
        obtain ⟨_, g3, _, _, hg3G, hg3nd, hg3ext⟩ := hex_ext_rule i e₃ h3i
        let extRules : List (Sym2 V × ((V → Bool) → Prop) × ℕ) :=
          [(g1, fun c => ¬ isMonoEdge c g1, 4), (g2, fun c => ¬ isMonoEdge c g2, 4), (g3, fun c => ¬ isMonoEdge c g3, 4)]
        -- Internal rules among `{e₁, e₂, e₃}` (weight `≤ 3`)!
        obtain ⟨L_int, hLint_G, hLint_w, hLint_s, hLint_cov⟩ := hex_three_internal i e₁ e₂ e₃ h1i h2i h3i h12 h23 h13
        refine ⟨unselRules ++ extRules ++ L_int, ?_, ?_, ?_, ?_⟩
        · intro r hr; simp only [List.mem_append] at hr
          rcases hr with (hr | hr) | hr
          · obtain ⟨e, _, hr'⟩ := List.mem_flatMap.mp hr
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr'
            exact triEdges_subset_edgeFinset _ (Finset.mem_inter.mp (Finset.mem_toList.mp hg)).1
          · simp only [extRules, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> assumption
          · exact hLint_G r hr
        · intro r hr; simp only [List.mem_append] at hr
          rcases hr with (hr | hr) | hr
          · obtain ⟨e, _, hr'⟩ := List.mem_flatMap.mp hr
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr'
            dsimp only
            exact le_trans (le_of_eq (congrArg (8 * ·) (congrArg Finset.card (by ext c; simp))))
              (card_boolFn_not_isMonoEdge (triEdges_not_isDiag (Finset.mem_inter.mp (Finset.mem_toList.mp hg)).1))
          · simp only [extRules, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · dsimp only
              exact le_trans (le_of_eq (congrArg (8 * ·) (congrArg Finset.card (by ext c; simp))))
                (card_boolFn_not_isMonoEdge hg1nd)
            · dsimp only
              exact le_trans (le_of_eq (congrArg (8 * ·) (congrArg Finset.card (by ext c; simp))))
                (card_boolFn_not_isMonoEdge hg2nd)
            · dsimp only
              exact le_trans (le_of_eq (congrArg (8 * ·) (congrArg Finset.card (by ext c; simp))))
                (card_boolFn_not_isMonoEdge hg3nd)
          · exact hLint_w r hr
        · rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
          have hext_s : (extRules.map fun r => r.2.2).sum = 12 := by simp [extRules]
          change _ + (if Ei.card = 1 then 8 else if Ei.card = 2 then 10 else 9) ≤ 8 * Ei.card
          simp only [hd1, hd2, ↓reduceIte]; omega
        · intro c T ea eb ha hb hab hor hPT hnoM
          -- Helper: if `ex ∈ U_rest` is either `ea` or `eb`, `unselRules` covers `T` immediately!
          have hcov_unsel : ∀ (ex : Sym2 (Sym2 V)) (hx : ex ∈ U_rest) (ey : Sym2 (Sym2 V)) (hy : ey ∈ D1.edgeFinset),
              ex ≠ ey → IsCheckPair ex ey (hEi_sub (Finset.mem_sdiff.mp hx).1) hy T →
              ∃ r ∈ unselRules, r.2.1 c ∧ r.1 ∈ triEdges T := by
            intro ex hx ey hy hxy hPxy
            obtain ⟨a, _, _, zx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgxT, _, hgxBlue, _, _, _⟩ :=
              hpair_unpack ex _ ey hy hxy T hPxy
            have hgxB : s(a, zx) ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hgxBlue).2)
            refine ⟨(s(a, zx), fun c => ¬ isMonoEdge c s(a, zx), 4), ?_,
              fun hm => hnoM s(a, zx) hgxT hm hgxB, hgxT⟩
            dsimp only [unselRules]
            exact List.mem_flatMap.mpr ⟨⟨ex, hx⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _),
              List.mem_map.mpr ⟨s(a, zx), Finset.mem_toList.mpr hgxBlue, rfl⟩⟩
          by_cases haS : ea ∈ S3
          · rcases hor with hbi | hblat
            · by_cases hbS : eb ∈ S3
              · -- Both `ea, eb ∈ S3 = {e₁, e₂, e₃}` -> covered by `L_int`!
                simp only [S3, Finset.mem_insert, Finset.mem_singleton] at haS hbS
                have hdisj_or : IsCheckPair e₁ e₂ (hEi_sub h1i) (hEi_sub h2i) T ∨
                    IsCheckPair e₂ e₃ (hEi_sub h2i) (hEi_sub h3i) T ∨
                    IsCheckPair e₁ e₃ (hEi_sub h1i) (hEi_sub h3i) T := by
                  rcases haS with ha' | ha' | ha' <;> rcases hbS with hb' | hb' | hb'
                  all_goals subst ea; subst eb
                  all_goals first | exact (hab rfl).elim
                                  | exact Or.inl hPT | exact Or.inl ⟨hPT.1, hPT.2.2, hPT.2.1⟩
                                  | exact Or.inr (Or.inl hPT) | exact Or.inr (Or.inl ⟨hPT.1, hPT.2.2, hPT.2.1⟩)
                                  | exact Or.inr (Or.inr hPT) | exact Or.inr (Or.inr ⟨hPT.1, hPT.2.2, hPT.2.1⟩)
                obtain ⟨r, hr, hrc, hre⟩ := hLint_cov c T hdisj_or hnoM
                exact ⟨r, List.mem_append_right _ hr, hrc, hre⟩
              · obtain ⟨r, hr, hrc, hre⟩ := hcov_unsel eb (Finset.mem_sdiff.mpr ⟨hbi, hbS⟩) ea (hEi_sub ha) hab.symm
                  ⟨hPT.1, hPT.2.2, hPT.2.1⟩
                exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hrc, hre⟩
            · -- `ea ∈ S3` and `eb ∈ laterEdges i` -> covered by `extRules`!
              simp only [S3, Finset.mem_insert, Finset.mem_singleton] at haS
              rcases haS with ha' | ha' | ha'
              · subst ea; obtain ⟨_, hgT, hgB⟩ := hg1ext eb hblat T hPT
                exact ⟨(g1, fun c => ¬ isMonoEdge c g1, 4),
                  List.mem_append_left _ (List.mem_append_right _ (by simp [extRules])),
                  fun hm => hnoM g1 hgT hm hgB, hgT⟩
              · subst ea; obtain ⟨_, hgT, hgB⟩ := hg2ext eb hblat T hPT
                exact ⟨(g2, fun c => ¬ isMonoEdge c g2, 4),
                  List.mem_append_left _ (List.mem_append_right _ (by simp [extRules])),
                  fun hm => hnoM g2 hgT hm hgB, hgT⟩
              · subst ea; obtain ⟨_, hgT, hgB⟩ := hg3ext eb hblat T hPT
                exact ⟨(g3, fun c => ¬ isMonoEdge c g3, 4),
                  List.mem_append_left _ (List.mem_append_right _ (by simp [extRules])),
                  fun hm => hnoM g3 hgT hm hgB, hgT⟩
          · obtain ⟨r, hr, hrc, hre⟩ := hcov_unsel ea (Finset.mem_sdiff.mpr ⟨ha, haS⟩) eb hb hab hPT
            exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hrc, hre⟩
  choose grpRules hgrp_G hgrp_w hgrp_s hgrp_cov using hex_grp
  -- Step 4: Flatten `grpRules` across `List.finRange Gs.length` and sum weights!
  let rules_check : List (Sym2 V × ((V → Bool) → Prop) × ℕ) :=
    (List.finRange Gs.length).flatMap grpRules
  have hsum_check : (rules_check.map fun r => r.2.2).sum +
      8 * (Gs.filter fun g => g.2.card = 1).length +
      10 * (Gs.filter fun g => g.2.card = 2).length +
      9 * (Gs.filter fun g => 3 ≤ g.2.card).length ≤
      8 * (qSingle O A P).card := by
    have hflat : (rules_check.map fun r => r.2.2).sum =
        ∑ i : Fin Gs.length, ((grpRules i).map fun r => r.2.2).sum := by
      dsimp only [rules_check]
      have haux : ∀ (L : List (Fin Gs.length)),
          (((L.flatMap grpRules).map fun r => r.2.2).sum) =
          (L.map fun i => ((grpRules i).map fun r => r.2.2).sum).sum := fun L => by
        induction L with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [haux, ← Fin.sum_univ_def]
    have hfilter_len : ∀ (P : Sym2 V × Finset (Sym2 (Sym2 V)) → Prop) [DecidablePred P],
        (Gs.filter fun g => decide (P g)).length =
        ∑ i : Fin Gs.length, if P (Gs.get i) then 1 else 0 := by
      intro P _
      have hmap : (List.finRange Gs.length |>.filter fun i => decide (P (Gs.get i))).map Gs.get =
          Gs.filter fun g => decide (P g) := by
        conv_rhs => rw [← List.map_get_finRange (l := Gs), List.filter_map]
        rfl
      rw [← hmap, List.length_map]
      have hlen : ∀ (L : List (Fin Gs.length)),
          (L.filter fun i => decide (P (Gs.get i))).length =
          (L.map fun i => if P (Gs.get i) then 1 else 0).sum := fun L => by
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hx : P (Gs.get x)
          · simp only [hx, decide_true, ↓reduceIte, List.length_cons, ih]; omega
          · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, ih, zero_add]
      rw [hlen, ← Fin.sum_univ_def]
    have h8d : 8 * (qSingle O A P).card = ∑ i : Fin Gs.length, 8 * (Gs.get i).2.card := by
      rw [← singlePageGraph_edge_card hAdm, hGs_sum, ← Finset.mul_sum]
      congr 1
      rw [← List.sum_ofFn (f := fun i : Fin Gs.length => (Gs.get i).2.card)]
      congr 1; apply List.ext_get (by simp); intro n h1 h2; simp
    rw [hflat, hfilter_len (fun g => g.2.card = 1), hfilter_len (fun g => g.2.card = 2),
      hfilter_len (fun g => 3 ≤ g.2.card), h8d,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hgi := hgrp_s i
    have hpos : 1 ≤ (Gs.get i).2.card := Finset.card_pos.mpr (hGs_sub _ (List.get_mem _ _)).2.1
    by_cases h1 : (Gs.get i).2.card = 1
    · rw [h1] at hgi ⊢; norm_num at hgi ⊢; omega
    · by_cases h2 : (Gs.get i).2.card = 2
      · rw [h2] at hgi ⊢; norm_num at hgi ⊢; omega
      · have h3 : 3 ≤ (Gs.get i).2.card := by omega
        simp only [h1, h2, h3, ↓reduceIte] at hgi ⊢; omega
  refine ⟨rules_check, ?_, ?_, hsum_check, ?_⟩
  · intro r hr
    obtain ⟨i, _, hri⟩ := List.mem_flatMap.mp hr
    exact hgrp_G i r hri
  · intro r hr
    obtain ⟨i, _, hri⟩ := List.mem_flatMap.mp hr
    exact hgrp_w i r hri
  · intro c T hTH hTor hTnb hTnq0 hnoM
    obtain ⟨q₁, q₂, _, _, a, _, _, z₁, z₂, _, hq1, hq2, hq12, _, _, _, _, haz1, haz2, _, _,
      _, _, hq1v, hq2v, _, _, _, _, hg1T, hg2T, _, _⟩ :=
      k4Free_check_triangle_structure hk4 hExt hTH hTor hTnb hTnq0
    let e₁ := eOfQ q₁ hq1
    let e₂ := eOfQ q₂ hq2
    have h1D : e₁ ∈ D1.edgeFinset := heOfQ_D q₁ hq1
    have h2D : e₂ ∈ D1.edgeFinset := heOfQ_D q₂ hq2
    have he12 : e₁ ≠ e₂ := fun h => hq12 ((hqOfE_eOfQ q₁ hq1).symm.trans (by
      have hqeq : ∀ (x y : Sym2 (Sym2 V)) (hx : x ∈ D1.edgeFinset) (hy : y ∈ D1.edgeFinset),
          x = y → qOfE x hx = qOfE y hy := by rintro x _ hx hy rfl; rfl
      exact (hqeq e₁ e₂ h1D h2D h).trans (hqOfE_eOfQ q₂ hq2)))
    have hP12 : IsCheckPair e₁ e₂ h1D h2D T := by
      refine ⟨⟨hTH, hTor, hTnb, hTnq0⟩, ?_, ?_⟩
      · rw [hqOfE_eOfQ q₁ hq1]
        exact Finset.not_disjoint_iff.mpr ⟨s(a, z₁), hg1T, mem_triEdges_iff.mpr ⟨haz1, by rw [hq1v]; simp, by rw [hq1v]; simp⟩⟩
      · rw [hqOfE_eOfQ q₂ hq2]
        exact Finset.not_disjoint_iff.mpr ⟨s(a, z₂), hg2T, mem_triEdges_iff.mpr ⟨haz2, by rw [hq2v]; simp, by rw [hq2v]; simp⟩⟩
    obtain ⟨i₁, hi1⟩ := hGs_cov e₁ h1D
    obtain ⟨i₂, hi2⟩ := hGs_cov e₂ h2D
    by_cases heq_i : i₁ = i₂
    · subst heq_i
      obtain ⟨r, hr, hrc, hre⟩ := hgrp_cov i₁ c T e₁ e₂ hi1 h2D he12 (Or.inl hi2) hP12 hnoM
      exact ⟨r, List.mem_flatMap.mpr ⟨i₁, List.mem_finRange _, hr⟩, hrc, hre⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq_i) with hlt | hgt
      · have h2lat : e₂ ∈ laterEdges i₁ :=
          Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hi2⟩
        obtain ⟨r, hr, hrc, hre⟩ := hgrp_cov i₁ c T e₁ e₂ hi1 h2D he12 (Or.inr h2lat) hP12 hnoM
        exact ⟨r, List.mem_flatMap.mpr ⟨i₁, List.mem_finRange _, hr⟩, hrc, hre⟩
      · have h1lat : e₁ ∈ laterEdges i₂ :=
          Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hi1⟩
        obtain ⟨r, hr, hrc, hre⟩ := hgrp_cov i₂ c T e₂ e₁ hi2 h1D he12.symm (Or.inr h1lat)
          ⟨hP12.1, hP12.2.2, hP12.2.1⟩ hnoM
        exact ⟨r, List.mem_flatMap.mpr ⟨i₂, List.mem_finRange _, hr⟩, hrc, hre⟩

/-- **Lemma 1.2b(2) — `K₄`-Free Coloring Cover (Eq. 1.6) Coupled with Regional Bounds (1.4a)–(1.4b):**
For every finite `K₄`-free simple graph `G`, extremal triple `(O, A, P)`, and greedy grouping `Gs`
of `D₁ = singlePageGraph O A P`, there exists `μ : ℕ` satisfying:
1. `tauUndir G (allUndirTris G) + 2 * a + u + μ ≤ 3 * k`,
2. `W5Free G (allUndirTris G) → tauUndir G (allUndirTris G) + 2 * a + 2 * u + 2 * μ ≤ 3 * k`,
3. `8 * tauUndir G (allUndirTris G) + 8 * h + 8 * y₁ + 10 * y₂ + 9 * y₃ ≤ 12 * k + 12 * a + 12 * p + 6 * u + 4 * μ`. -/
theorem k4Free_coloring_cover {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {O A P : Finset (UndirTri G)} (hExt : IsExtremalTriple O A P)
    (Gs : List (Sym2 V × Finset (Sym2 (Sym2 V))))
    (hGs_sub : ∀ g ∈ Gs, g.2 ⊆ (singlePageGraph O A P).edgeFinset ∧ g.2.Nonempty ∧ ∀ e ∈ g.2, g.1 ∈ e)
    (hGs_disj : ∀ i j : Fin Gs.length, i ≠ j → Disjoint (Gs.get i).2 (Gs.get j).2)
    (hGs_cov : ∀ e ∈ (singlePageGraph O A P).edgeFinset, ∃ i : Fin Gs.length, e ∈ (Gs.get i).2)
    (hGs_ctr : ∀ i j : Fin Gs.length, i.val < j.val → ∀ e' ∈ (Gs.get j).2, (Gs.get i).1 ∉ e')
    (hGs_deg : ∀ (i : Fin Gs.length) (e : Sym2 (Sym2 V)), e ∈ (Gs.get i).2 →
      ∀ w ∈ e, w ≠ (Gs.get i).1 →
      ((Finset.univ.filter fun j : Fin Gs.length => i.val < j.val).biUnion (fun j => (Gs.get j).2)
        |>.filter fun e' => w ∈ e').card ≤ (Gs.get i).2.card - 1)
    (hGs_sum : (singlePageGraph O A P).edgeFinset.card = (Gs.map fun g => g.2.card).sum) :
    let Q := sourcesOf O P
    let pairedRoots := O.filter fun r => ∃ α ∈ A, ¬ Disjoint (triEdges r) (triEdges α)
    let u := (pairedRoots.filter fun r => ∃ q ∈ Q, ¬ Disjoint (triEdges r) (triEdges q)).card
    ∃ μ : ℕ,
      tauUndir G (allUndirTris G) + 2 * A.card + u + μ ≤ 3 * O.card ∧
      (W5Free G (allUndirTris G) →
        tauUndir G (allUndirTris G) + 2 * A.card + 2 * u + 2 * μ ≤ 3 * O.card) ∧
      8 * tauUndir G (allUndirTris G) +
        8 * (qRep O A P).card +
        8 * (Gs.filter fun g => g.2.card = 1).length +
        10 * (Gs.filter fun g => g.2.card = 2).length +
        9 * (Gs.filter fun g => 3 ≤ g.2.card).length ≤
        12 * O.card + 12 * A.card + 12 * Q.card + 6 * u + 4 * μ := by
  intro Q pairedRoots u
  have hAdm := hExt.1
  let B := baseEdgesOf O A P
  let spines : Finset (Sym2 V) := packEdges A ∩ packEdges O
  let q0Gates : Finset (Sym2 V) := (qZero O A P).biUnion (blueEdgesOf O)
  -- Obtain boundary rules (weight `≤ 6u + 4μ`) and regional bounds from `k4Free_boundary_konig_and_rules`:
  obtain ⟨μ, rules_bdry, hreg1, hreg2, hbdry_G, hbdry_w, hbdry_s, hbdry_cov⟩ :=
    k4Free_boundary_konig_and_rules hk4 hExt
  -- Obtain check rules (`weight + 8y₁ + 10y₂ + 9y₃ ≤ 8s`) from `k4Free_check_rules_from_grouping`:
  obtain ⟨rules_check, hchk_G, hchk_w, hchk_s, hchk_cov⟩ :=
    k4Free_check_rules_from_grouping hk4 hExt Gs hGs_sub hGs_disj hGs_cov hGs_ctr hGs_deg hGs_sum
  -- Build base rules:
  --   * `(e, isMonoEdge c e, 4)` for `e ∈ B` (`4 * (3k + 2a + p)`)
  --   * `(sp, ¬ isMonoEdge c sp, 4)` for `sp ∈ spines` (`4 * a`)
  --   * `(g, ¬ isMonoEdge c g, 4)` for `g ∈ q0Gates` (`8 * |qZero|`)
  let rB : List (Sym2 V × ((V → Bool) → Prop) × ℕ) := B.toList.map fun e => (e, fun c => isMonoEdge c e, 4)
  let rSp : List (Sym2 V × ((V → Bool) → Prop) × ℕ) := spines.toList.map fun e => (e, fun c => ¬ isMonoEdge c e, 4)
  let rQ0 : List (Sym2 V × ((V → Bool) → Prop) × ℕ) := q0Gates.toList.map fun e => (e, fun c => ¬ isMonoEdge c e, 4)
  let rules := rB ++ rSp ++ rQ0 ++ rules_bdry ++ rules_check
  -- Cardinalities of `spines`, `q0Gates`, and `Q = qRep ⊔ qSingle ⊔ qZero`!
  have hB_sub_G : B ⊆ G.edgeFinset := Finset.union_subset (Finset.union_subset
    (packEdges_subset_edgeFinset O) (packEdges_subset_edgeFinset A))
    (Finset.image_subset_iff.mpr fun q hq => triEdges_subset_edgeFinset q (baseOf_mem_triEdges (Finset.mem_filter.mp hq).2))
  have hsp_card : spines.card = A.card := by
    have heq : spines = A.biUnion fun α => triEdges α ∩ packEdges O := by
      ext e; simp only [spines, Finset.mem_inter, Finset.mem_biUnion, mem_packEdges]
      exact ⟨fun ⟨⟨α, hα, heα⟩, heO⟩ => ⟨α, hα, heα, heO⟩, fun ⟨α, hα, heα, heO⟩ => ⟨⟨α, hα, heα⟩, heO⟩⟩
    rw [heq, Finset.card_biUnion fun α₁ h1 α₂ h2 hne =>
      (hAdm.2.1.2 α₁ h1 α₂ h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left]
    calc ∑ α ∈ A, (triEdges α ∩ packEdges O).card = ∑ _α ∈ A, 1 := Finset.sum_congr rfl fun α hα => hAdm.2.2.1 α hα
      _ = A.card := by simp
  have hq0G_card : q0Gates.card = 2 * (qZero O A P).card := by
    dsimp only [q0Gates]
    have hdisj_b : ∀ q₁ ∈ qZero O A P, ∀ q₂ ∈ qZero O A P, q₁ ≠ q₂ → Disjoint (blueEdgesOf O q₁) (blueEdgesOf O q₂) :=
      fun q₁ h1 q₂ h2 hne =>
        (hAdm.2.2.2.1.2 q₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
          q₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
    rw [Finset.card_biUnion hdisj_b]
    calc ∑ q ∈ qZero O A P, (blueEdgesOf O q).card = ∑ _q ∈ qZero O A P, 2 :=
          Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      _ = 2 * (qZero O A P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ_part : (qRep O A P).card + (qSingle O A P).card + (qZero O A P).card = Q.card := by
    have hd1 : Disjoint (qRep O A P) (qSingle O A P) :=
      Finset.disjoint_left.mpr fun q h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (qRep O A P ∪ qSingle O A P) (qZero O A P) :=
      Finset.disjoint_left.mpr fun q h1 h2 => by
        have h0 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · have := (Finset.mem_filter.mp h).2; omega
        · have := (Finset.mem_filter.mp h).2; omega
    have hu : qRep O A P ∪ qSingle O A P ∪ qZero O A P = Q := by
      ext q; simp only [Finset.mem_union, qRep, qSingle, qZero, Finset.mem_filter, Q]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hq
        have htri : (freePages O A P q).card = 0 ∨ (freePages O A P q).card = 1 ∨ 2 ≤ (freePages O A P q).card := by omega
        rcases htri with h | h | h
        · exact Or.inr ⟨hq, h⟩
        · exact Or.inl (Or.inr ⟨hq, h⟩)
        · exact Or.inl (Or.inl ⟨hq, h⟩)
    rw [← hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  -- Edge validity, weight validity, and total weight!
  have hrules_G : ∀ r ∈ rules, r.1 ∈ G.edgeFinset := fun r hr => by
    simp only [rules, List.mem_append] at hr
    rcases hr with (((hr | hr) | hr) | hr) | hr
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr; exact hB_sub_G (Finset.mem_toList.mp he)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact packEdges_subset_edgeFinset A (Finset.mem_inter.mp (Finset.mem_toList.mp he)).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp he)
      exact triEdges_subset_edgeFinset q (Finset.mem_inter.mp hq).1
    · exact hbdry_G r hr
    · exact hchk_G r hr
  have hrules_w : ∀ r ∈ rules, 8 * (Finset.univ.filter r.2.1).card ≤ r.2.2 * 2 ^ Fintype.card V := fun r hr => by
    have hnd_of_G : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag := fun e he => by
      induction e using Sym2.ind with | h a b =>
      rw [Sym2.mk_isDiag_iff]; exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    simp only [rules, List.mem_append] at hr
    rcases hr with (((hr | hr) | hr) | hr) | hr
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact card_boolFn_isMonoEdge (hnd_of_G e (hB_sub_G (Finset.mem_toList.mp he)))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact by simpa using card_boolFn_not_isMonoEdge (hnd_of_G e (packEdges_subset_edgeFinset A (Finset.mem_inter.mp (Finset.mem_toList.mp he)).1))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp he)
      exact by simpa using card_boolFn_not_isMonoEdge (triEdges_not_isDiag (Finset.mem_inter.mp hq).1)
    · exact hbdry_w r hr
    · exact hchk_w r hr
  -- Universal coverage for EVERY `c : V → Bool` and EVERY triangle `T : UndirTri G`!
  have hrules_cov : ∀ (c : V → Bool) (T : UndirTri G), ∃ r ∈ rules, r.2.1 c ∧ r.1 ∈ triEdges T := by
    intro c T
    by_cases hhitB : ∃ e ∈ triEdges T, isMonoEdge c e ∧ e ∈ B
    · obtain ⟨e, heT, hem, heB⟩ := hhitB
      exact ⟨(e, fun c => isMonoEdge c e, 4),
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heB, rfl⟩)))), hem, heT⟩
    · push Not at hhitB
      by_cases hhitSp : ¬ Disjoint (triEdges T) spines
      · obtain ⟨e, heT, heSp⟩ := Finset.not_disjoint_iff.mp hhitSp
        have heB : e ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp heSp).2)
        exact ⟨(e, fun c => ¬ isMonoEdge c e, 4),
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heSp, rfl⟩)))),
          fun hm => hhitB e heT hm heB, heT⟩
      · push Not at hhitSp
        by_cases hhitQ0 : ¬ Disjoint (triEdges T) q0Gates
        · obtain ⟨e, heT, heQ0⟩ := Finset.not_disjoint_iff.mp hhitQ0
          obtain ⟨q, _, heq⟩ := Finset.mem_biUnion.mp heQ0
          have heB : e ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp heq).2)
          exact ⟨(e, fun c => ¬ isMonoEdge c e, 4),
            List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heQ0, rfl⟩))),
            fun hm => hhitB e heT hm heB, heT⟩
        · push Not at hhitQ0
          -- `T` cannot have `triEdges T ⊆ B` (else its monochromatic edge lies in `B`!).
          have hT_not_subB : ¬ (triEdges T ⊆ B) := fun hsub => by
            obtain ⟨e₀, he0T, he0m⟩ := exists_monoEdge_of_tri c T
            exact hhitB e₀ he0T he0m (hsub he0T)
          by_cases hTH : Disjoint (triEdges T) (packEdges A)
          · -- `T` lies in `H = G - packEdges A`: must be a check triangle!
            rcases in_H_oneRed_or_allBlue hAdm.1 hExt.2.1 hAdm.2.1 hAdm.2.2.1 hExt.2.2.1 hTH with hTor | hTab
            · have hTnb : baseOf O T ∉ Q.image (baseOf O) := fun hmem => hT_not_subB fun e heT => by
                by_cases heb : e = baseOf O T
                · exact Finset.mem_union_right _ (heb ▸ hmem)
                · have hm : e ∈ blueEdgesOf O T := by rw [blueEdgesOf_eq_erase hTor]; exact Finset.mem_erase.mpr ⟨heb, heT⟩
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hm).2)
              obtain ⟨r, hr, hrc, hre⟩ := hchk_cov c T hTH hTor hTnb hhitQ0 hhitB
              exact ⟨r, List.mem_append_right _ hr, hrc, hre⟩
            · exfalso; apply hT_not_subB
              have hsubO : triEdges T ⊆ packEdges O := by
                have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                  (by rw [triEdges_card T]; exact le_of_eq hTab.symm)
                intro e he; exact (Finset.mem_inter.mp (h1 ▸ he)).2
              exact hsubO.trans (Finset.subset_union_left.trans Finset.subset_union_left)
          · -- `T` meets `packEdges A` (outside `spines`): must be a dangerous boundary triangle!
            obtain ⟨eA, heAT, heAA⟩ := Finset.not_disjoint_iff.mp hTH
            obtain ⟨α, hαA, heAα⟩ := mem_packEdges.mp heAA
            have heA_notO : eA ∉ packEdges O := fun hO =>
              Finset.disjoint_left.mp hhitSp heAT (Finset.mem_inter.mpr ⟨heAA, hO⟩)
            have hle3 : (triEdges T ∩ packEdges O).card ≤ 3 :=
              (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (triEdges_card T))
            have hne0 : (triEdges T ∩ packEdges O).card ≠ 0 := fun h0 =>
              no_allRed_of_maxO hAdm.1 hExt.2.1 T (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0))
            have hne3 : (triEdges T ∩ packEdges O).card ≠ 3 := fun h3 => by
              have hsubO : triEdges T ⊆ packEdges O := by
                have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                  (by rw [triEdges_card T]; exact le_of_eq h3.symm)
                intro e he; exact (Finset.mem_inter.mp (h1 ▸ he)).2
              exact heA_notO (hsubO heAT)
            have hne2 : (triEdges T ∩ packEdges O).card ≠ 2 := fun h2 => by
              apply hT_not_subB; intro e heT
              by_cases heO : e ∈ packEdges O
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ heO)
              · have hc1 : (triEdges T \ packEdges O).card = 1 := by
                  have := Finset.card_sdiff_add_card_inter (triEdges T) (packEdges O)
                  rw [triEdges_card T] at this; omega
                have heeq : e = eA := Finset.card_le_one.mp (le_of_eq hc1)
                  e (Finset.mem_sdiff.mpr ⟨heT, heO⟩) eA (Finset.mem_sdiff.mpr ⟨heAT, heA_notO⟩)
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (heeq ▸ heAA))
            have hTob : IsOneBlue O T := by dsimp only [IsOneBlue]; omega
            obtain ⟨eB, heBeq⟩ := Finset.card_eq_one.mp hTob
            have heB_in : eB ∈ triEdges T ∩ packEdges O := heBeq ▸ Finset.mem_singleton_self eB
            have heBT : eB ∈ triEdges T := (Finset.mem_inter.mp heB_in).1
            have heBO : eB ∈ packEdges O := (Finset.mem_inter.mp heB_in).2
            have heBA : eB ≠ eA := fun h => heA_notO (h ▸ heBO)
            have hrem1 : ((triEdges T).erase eB |>.erase eA).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨heBA.symm, heAT⟩),
                Finset.card_erase_of_mem heBT, triEdges_card T]
            obtain ⟨em, hmeq⟩ := Finset.card_eq_one.mp hrem1
            have hem_mem : em ∈ ((triEdges T).erase eB).erase eA := hmeq ▸ Finset.mem_singleton_self em
            have hemT : em ∈ triEdges T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hem_mem)
            have hTeq : triEdges T = {eB, eA, em} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · exact Finset.insert_subset heBT (Finset.insert_subset heAT (Finset.singleton_subset_iff.mpr hemT))
              · rw [triEdges_card T, Finset.card_insert_of_notMem (by simp [heBA, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hem_mem)).1.symm]),
                  Finset.card_pair (Finset.mem_erase.mp hem_mem).1.symm]
            have hem_notB : em ∉ B := fun hmB => hT_not_subB fun e heT => by
              rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
              rcases heT with rfl | rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ heBO)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ heAA)
              · exact hmB
            have hT_bdry : IsBdryTri O A P spines α T := by
              refine ⟨hTob, hhitSp, Finset.not_disjoint_iff.mpr ⟨eA, heAT, heAα⟩, fun β hβA hβα => ?_,
                fun e heT he_nO he_nα => ?_, hhitQ0⟩
              · rw [Finset.disjoint_left]; intro e heT heβ
                rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
                rcases heT with rfl | rfl | rfl
                · exact Finset.disjoint_left.mp hhitSp heBT (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨β, hβA, heβ⟩, heBO⟩)
                · exact Finset.disjoint_left.mp (hAdm.2.1.2 α hαA β hβA hβα.symm) heAα heβ
                · exact hem_notB (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_packEdges.mpr ⟨β, hβA, heβ⟩)))
              · rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
                rcases heT with rfl | rfl | rfl
                · exact (he_nO heBO).elim
                · exact (he_nα heAα).elim
                · exact hem_notB
            obtain ⟨r, hr, hrc, hre⟩ := hbdry_cov c α hαA T hT_bdry hhitB
            exact ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hrc, hre⟩
  -- Apply `boolColor_rules_bound` and sum rule weights!
  have h8tau := boolColor_rules_bound G rules hrules_G hrules_w hrules_cov
  have h4len : ∀ (S : Finset (Sym2 V)) (P : Sym2 V → (V → Bool) → Prop),
      ((S.toList.map fun e => (e, P e, 4)).map fun r => r.2.2).sum = 4 * S.card := fun S P => by
    rw [List.map_map]
    have haux : ∀ (L : List (Sym2 V)), (L.map fun _ => 4).sum = 4 * L.length := fun L => by
      induction L with | nil => simp | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    change (S.toList.map fun _ => 4).sum = 4 * S.card
    rw [haux, Finset.length_toList]
  have hrB_s : (rB.map fun r => r.2.2).sum = 4 * B.card := h4len B (fun e c => isMonoEdge c e)
  have hrSp_s : (rSp.map fun r => r.2.2).sum = 4 * spines.card := h4len spines (fun e c => ¬ isMonoEdge c e)
  have hrQ0_s : (rQ0.map fun r => r.2.2).sum = 4 * q0Gates.card := h4len q0Gates (fun e c => ¬ isMonoEdge c e)
  have hB_c : B.card = 3 * O.card + 2 * A.card + Q.card := baseEdgesOf_card hAdm
  dsimp only [rules] at h8tau
  rw [List.map_append, List.map_append, List.map_append, List.map_append,
    List.sum_append, List.sum_append, List.sum_append, List.sum_append,
    hrB_s, hrSp_s, hrQ0_s, hB_c, hsp_card, hq0G_card] at h8tau
  refine ⟨μ, hreg1, hreg2, ?_⟩
  dsimp only [Q, u, pairedRoots] at h8tau hQ_part hreg1 hreg2 hbdry_s hchk_s ⊢
  omega

end CheckRulesAndColoringCover

/-! ## Section 4 (Theorem 1.2): Global Crown Jewels (`59τ ≤ 153ν` & `(K₄, W₅)`-Free `22τ ≤ 57ν`) -/

section GlobalCrownJewels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **CROWN JEWEL — Theorem 1.2(1) (`59τ ≤ 153ν` on Every Finite `K₄`-Free Simple Graph):**
For EVERY finite `K₄`-free simple graph `G`,
`59 * tauUndir G (allUndirTris G) ≤ 153 * nuUndir G (allUndirTris G)` (`153 / 59 ≈ 2.593220 < 8/3`). -/
theorem k4Free_global_tuza_153_59 {G : SimpleGraph V} (hk4 : G.CliqueFree 4) :
    59 * tauUndir G (allUndirTris G) ≤ 153 * nuUndir G (allUndirTris G) := by
  obtain ⟨O, A, P, hExt⟩ := exists_extremal_triple G
  obtain ⟨Gs, Ustar, hGs_sub, hGs_disj, hGs_cov, hGs_ctr, hGs_deg, hU_cov, hU_le_y, hU_le_2nu, hy1_le_nu, hGs_sum⟩ :=
    greedy_maxDeg_grouping (singlePageGraph O A P)
  obtain ⟨μ, hreg, _, hcol⟩ :=
    k4Free_coloring_cover hk4 hExt Gs hGs_sub hGs_disj hGs_cov hGs_ctr hGs_deg hGs_sum
  have hres := k4Free_residual_cover hExt hU_cov
  have hpage := k4Free_maxMatching_page_cover hk4 hExt
  have hpack := extremal_pack_le_O hExt
  have hOmax := hExt.2.1
  -- Exact linear combination `12*(1.4a) + 24*(1.5) + 2*(1.6) + 7*(1.7)` (`12 + 24 + 16 + 7 = 59`)!
  omega

/-- **CROWN JEWEL — Theorem 1.2(2) (`22τ ≤ 57ν` on Every Finite `(K₄, W₅)`-Free Simple Graph):**
For EVERY finite `(K₄, W₅)`-free simple graph `G`,
`22 * tauUndir G (allUndirTris G) ≤ 57 * nuUndir G (allUndirTris G)` (`57 / 22 ≈ 2.590909`). -/
theorem k4Free_wheelFiveFree_global_tuza_57_22 {G : SimpleGraph V}
    (hk4 : G.CliqueFree 4) (hw5 : W5Free G (allUndirTris G)) :
    22 * tauUndir G (allUndirTris G) ≤ 57 * nuUndir G (allUndirTris G) := by
  obtain ⟨O, A, P, hExt⟩ := exists_extremal_triple G
  obtain ⟨Gs, Ustar, hGs_sub, hGs_disj, hGs_cov, hGs_ctr, hGs_deg, hU_cov, hU_le_y, hU_le_2nu, hy1_le_nu, hGs_sum⟩ :=
    greedy_maxDeg_grouping (singlePageGraph O A P)
  obtain ⟨μ, _, hreg_w5, hcol⟩ :=
    k4Free_coloring_cover hk4 hExt Gs hGs_sub hGs_disj hGs_cov hGs_ctr hGs_deg hGs_sum
  have hreg := hreg_w5 hw5
  have hres := k4Free_residual_cover hExt hU_cov
  have hpage := k4Free_maxMatching_page_cover hk4 hExt
  have hpack := extremal_pack_le_O hExt
  have hOmax := hExt.2.1
  -- Exact linear combination `9*(1.4b) + 18*(1.5) + 2*(1.6) + 1*(1.7)` (`44τ ≤ 114ν` -> `22τ ≤ 57ν`)!
  omega

end GlobalCrownJewels

end DATG.Targets.Tuza.K4FreeGlobalFiftyNine
