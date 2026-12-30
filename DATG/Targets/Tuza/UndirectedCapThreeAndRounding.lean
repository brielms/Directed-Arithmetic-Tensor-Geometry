/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.Tuza.UndirectedFrontier
import DATG.Targets.Tuza.FractionalAndTournamentGap
import DATG.Core.RegularityStability
import DATG.Core.LinearTripleNibble
import DATG.Core.HypergraphNeighborhoodPacking
import DATG.Core.IndependentSets
import DATG.Core.BlossomMatching
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.UndirectedCapThreeAndRounding — Unconditional Cap-3 `41/19`, Subfamily Krivelevich, Strict 2-Colorable `41/16`, Staton Link-Peeling `12/5`, & Exact `K₄`-Free Gap `sup = 2`

Lean 4.35 certification of Carbon #9 Theorems 1.1a, 1.3, 1.4, 1.5, and 1.6:

1. **Section 0 — Shared `K₄`-Free Opposite-Edge Exclusion & Finite `Bool`-Coloring Counting:**
   - `allUndirTris`, `k4Free_opposite_edge_absent`, `k4Free_no_tri_avoiding_spine`,
     `card_boolFn_filter_on_finset`, `card_boolFn_const_on_finset`.
2. **Section 1 (Theorem 1.5) — Unconditional Cap-3 `K₄`-Free Hereditary Undirected Tuza:**
   - `k4Free_cap3_unconditional_tuza_41_19` (`19τ ≤ 41ν`, zero degeneracy hypothesis),
   - `k4Free_exactThreeReg_tuza_40_19` (`19τ ≤ 40ν`),
   - `k4Free_cap3_unconditional_tuza_10725_4976` (`4976τ ≤ 10725ν`, LP-optimal packing weights).
3. **Section 2 (Theorem 1.3) — Subfamily Krivelevich & Heavy-Free `< 1/2` `K₄`-Free Bound:**
   - `undir_subfamily_krivelevich_two_tauStar` (`τ(H) ≤ 2 τ*(H)`),
   - `k4Free_heavyFree_two_tau_le_five_nu` (`2τ ≤ 3τ*`, `2τ ≤ 5ν`, cap-3 `14τ ≤ 33ν`).
4. **Section 3 (Theorem 1.1a) — Strict 2-Colorable `K₄`-Free Subfamilies:**
   - `k4Free_strictTwoColorable_tuza_real` (`τ ≤ ((1 + √17) / 2) ν`),
   - `k4Free_strictTwoColorable_tuza_41_16` (`16τ ≤ 41ν`).
5. **Section 4 (Theorem 1.6) — Staton `5/14` Subcubic Link-Peeling `5τ ≤ 12ν` & `adv21`:**
   - `subcubic_triangleFree_link_tuza_12_5` (`5τ ≤ 12ν`),
   - `adv21Graph`, `adv21_refutes_linkMatchingCover`.
6. **Section 5 (Theorem 1.4) — Girth-7 Link Product `H ⋉ L`, `mcGeeP3`, Exact Gap `sup = 2`, & Dense Bound:**
   - `girthLinkProduct`, `girthLinkProduct_k4Free_and_bounds`,
   - `mcGeeP3_k4Free_and_exact_triangles`,
   - `k4Free_blowup_preserves_k4Free_and_bounds`,
   - `k4Free_integrality_gap_arbitrarily_close_to_two`,
   - `dense_undir_tuza_fortyOne_twentieths`.
-/

namespace DATG.Targets.Tuza.UndirectedCapThreeAndRounding

open DATG.Core.BlossomMatching
open DATG.Core.IndependentSets
open DATG.Core.HypergraphNeighborhoodPacking
open DATG.Core.TotalUnimodularity
open DATG.Core.LinearTripleNibble
open DATG.Core.RepairSampling
open DATG.Targets.Tuza.UndirectedFrontier
open DATG.Targets.Tuza.FractionalAndTournamentGap
open scoped BigOperators Classical

/-! ## Section 0: Shared `K₄`-Free Helpers & Exact Finite `Bool`-Coloring Counting -/

section SharedHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full triangle family `T_{K₃}(G)` of a finite simple graph `G`. -/
noncomputable def allUndirTris (G : SimpleGraph V) : Finset (UndirTri G) :=
  Finset.univ

omit [Fintype V] in
/-- Construct a `K₄` contradiction from four pairwise distinct, pairwise adjacent vertices. -/
lemma k4Free_contra_four {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (g_ab : G.Adj a b) (g_ac : G.Adj a c) (g_ad : G.Adj a d)
    (g_bc : G.Adj b c) (g_bd : G.Adj b d) (g_cd : G.Adj c d) : False := by
  refine hk4 {a, b, c, d} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim
      | exact g_ab | exact g_ab.symm
      | exact g_ac | exact g_ac.symm
      | exact g_ad | exact g_ad.symm
      | exact g_bc | exact g_bc.symm
      | exact g_bd | exact g_bd.symm
      | exact g_cd | exact g_cd.symm
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

omit [Fintype V] in
/-- **Opposite-Edge Exclusion (`K₄`-Free):** If two distinct triangles `{u, v, w}` and `{u, v, x}`
in a `K₄`-free graph share spine `s(u, v)`, then `w` and `x` are NOT adjacent in `G`. -/
lemma k4Free_opposite_edge_absent {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {t₁ t₂ : UndirTri G} {u v w x : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x)
    (ht1 : t₁.1 = {u, v, w}) (ht2 : t₂.1 = {u, v, x}) :
    ¬ G.Adj w x := by
  intro hwx_adj
  exact k4Free_contra_four hk4 huv huw hux hvw hvx hwx
    (t₁.2.2 u (by rw [ht1]; simp) v (by rw [ht1]; simp) huv)
    (t₁.2.2 u (by rw [ht1]; simp) w (by rw [ht1]; simp) huw)
    (t₂.2.2 u (by rw [ht2]; simp) x (by rw [ht2]; simp) hux)
    (t₁.2.2 v (by rw [ht1]; simp) w (by rw [ht1]; simp) hvw)
    (t₂.2.2 v (by rw [ht2]; simp) x (by rw [ht2]; simp) hvx)
    hwx_adj

omit [Fintype V] in
/-- **No Spine-Avoiding Bridge Triangle (`K₄`-Free):** If two distinct triangles `t₁ ≠ t₂` share
edge `e`, then NO triangle `J` avoiding `e` can meet both `t₁` and `t₂`. -/
lemma k4Free_no_tri_avoiding_spine {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {t₁ t₂ J : UndirTri G} (h12 : t₁ ≠ t₂) {e : Sym2 V}
    (he1 : e ∈ triEdges t₁) (he2 : e ∈ triEdges t₂) (heJ : e ∉ triEdges J)
    (hJ1 : ¬ Disjoint (triEdges J) (triEdges t₁))
    (hJ2 : ¬ Disjoint (triEdges J) (triEdges t₂)) : False := by
  obtain ⟨e₁, he1J, he1t⟩ := Finset.not_disjoint_iff.mp hJ1
  obtain ⟨e₂, he2J, he2t⟩ := Finset.not_disjoint_iff.mp hJ2
  have h1e : e ≠ e₁ := fun h => heJ (h ▸ he1J)
  have h2e : e ≠ e₂ := fun h => heJ (h ▸ he2J)
  have h12e : e₁ ≠ e₂ := fun h =>
    h12 (undirTri_unique_of_two_edges h1e he1 he1t he2 (h ▸ he2t))
  have hJne1 : J ≠ t₁ := fun h => heJ (h ▸ he1)
  have hJne2 : J ≠ t₂ := fun h => heJ (h ▸ he2)
  exact k4Free_no_incidence_six_cycle hk4 h12 hJne1.symm hJne2.symm
    h1e h2e h12e he1 he2 he1t he1J he2t he2J

/-- Exact product-splitting count on `V → Bool`: restricting a predicate depending only on a
finset `S ⊆ V` multiplies cardinality by `2 ^ (|V| - |S|)`. -/
lemma card_boolFn_filter_on_finset (S : Finset V) (P : (S → Bool) → Prop) :
    (Finset.univ.filter fun c : V → Bool => P (fun x : S => c x.1)).card * 2 ^ S.card =
    (Finset.univ.filter P).card * 2 ^ Fintype.card V := by
  let eSplit : (V → Bool) ≃ (S → Bool) × ({v : V // v ∉ S} → Bool) :=
    { toFun := fun c => (fun x => c x.1, fun y => c y.1)
      invFun := fun p v => if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
      left_inv := fun c => by funext v; by_cases hv : v ∈ S <;> simp [hv]
      right_inv := fun ⟨f, g⟩ => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  have hbij : (Finset.univ.filter fun c : V → Bool => P (fun x : S => c x.1)).card =
      ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset ({v : V // v ∉ S} → Bool))).card := by
    refine Finset.card_bij (fun c _ => eSplit c)
      (fun c hc => Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => eSplit.injective h)
      (fun p hp => ⟨eSplit.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eSplit.apply_symm_apply p⟩)
    have hP := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hfun : (fun x : S => eSplit.symm p x.1) = p.1 := by
      funext x; simp [eSplit, x.2]
    rwa [hfun]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    mul_assoc, ← pow_add]
  have hcard_add : Fintype.card {v : V // v ∉ S} + S.card = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    exact Nat.sub_add_cancel (Finset.card_le_univ S)
  rw [hcard_add]

/-- Number of `Bool`-colorings constant on a nonempty finset `S` is `2 ^ (|V| - |S| + 1)`. -/
lemma card_boolFn_const_on_finset (S : Finset V) (hSne : S.Nonempty) :
    (Finset.univ.filter fun c : V → Bool => ∀ x ∈ S, ∀ y ∈ S, c x = c y).card * 2 ^ (S.card - 1) =
    2 ^ Fintype.card V := by
  let P : (S → Bool) → Prop := fun f => ∀ x y : S, f x = f y
  have hP_card : (Finset.univ.filter P).card = 2 := by
    obtain ⟨x₀, hx₀⟩ := hSne
    have heq : Finset.univ.filter P = {fun _ => false, fun _ => true} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P]
      constructor
      · intro hf
        cases h0 : f ⟨x₀, hx₀⟩
        · left; funext y; exact (hf y ⟨x₀, hx₀⟩).trans h0
        · right; funext y; exact (hf y ⟨x₀, hx₀⟩).trans h0
      · rintro (rfl | rfl) <;> intro x y <;> rfl
    rw [heq, Finset.card_pair]
    intro h
    have := congrFun h ⟨x₀, hx₀⟩
    exact Bool.false_ne_true this
  have hfilt : (Finset.univ.filter fun c : V → Bool => ∀ x ∈ S, ∀ y ∈ S, c x = c y).card =
      (Finset.univ.filter fun c : V → Bool => P (fun x : S => c x.1)).card := by
    congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · intro h x y; exact h x.1 x.2 y.1 y.2
    · intro h x hx y hy; exact h ⟨x, hx⟩ ⟨y, hy⟩
  have hmain := card_boolFn_filter_on_finset S P
  have hmain' : (Finset.univ.filter fun c : V → Bool => ∀ x ∈ S, ∀ y ∈ S, c x = c y).card *
      2 ^ S.card = 2 * 2 ^ Fintype.card V := by
    have h1 : (Finset.univ.filter fun c : V → Bool => ∀ x ∈ S, ∀ y ∈ S, c x = c y).card =
        (@Finset.filter (V → Bool) (fun c => P (fun x : S => c x.1)) (fun _ => Classical.propDecidable _) Finset.univ).card := by
      rw [hfilt]; congr 1; ext c; simp
    have h2 : (@Finset.filter (S → Bool) P (fun _ => Classical.propDecidable _) Finset.univ).card = 2 := by
      rw [← hP_card]; congr 1; ext f; simp
    rw [h1, hmain, h2]
  have hpow : 2 ^ S.card = 2 * 2 ^ (S.card - 1) := by
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [hpow] at hmain'
  have hlin : 2 * ((Finset.univ.filter fun c : V → Bool => ∀ x ∈ S, ∀ y ∈ S, c x = c y).card *
      2 ^ (S.card - 1)) = 2 * 2 ^ Fintype.card V := by linarith
  omega

/-- Exactly half of `Bool`-colorings make two distinct vertices `u ≠ v` monochromatic. -/
lemma card_boolFn_eq_pair {u v : V} (huv : u ≠ v) :
    2 * (Finset.univ.filter fun c : V → Bool => c u = c v).card = 2 ^ Fintype.card V := by
  have h := card_boolFn_const_on_finset ({u, v} : Finset V) (Finset.insert_nonempty u {v})
  rw [Finset.card_pair huv] at h
  have hfilt : (Finset.univ.filter fun c : V → Bool => ∀ x ∈ ({u, v} : Finset V), ∀ y ∈ ({u, v} : Finset V), c x = c y) =
      (Finset.univ.filter fun c : V → Bool => c u = c v) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hf; exact hf u (Or.inl rfl) v (Or.inr rfl)
    · intro heq x hx y hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [heq]
  rw [hfilt] at h; simpa [mul_comm] using h

/-- Exactly `1 / 4` of `Bool`-colorings satisfy `c u ≠ c v ∧ c u ≠ c w` for distinct `u, v, w`. -/
lemma card_boolFn_ne_both {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    4 * (Finset.univ.filter fun c : V → Bool => c u ≠ c v ∧ c u ≠ c w).card =
    2 ^ Fintype.card V := by
  let S : Finset V := {u, v, w}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  have huS : u ∈ S := by simp [S]
  have hvS : v ∈ S := by simp [S]
  have hwS : w ∈ S := by simp [S]
  let P : (S → Bool) → Prop := fun f => f ⟨u, huS⟩ ≠ f ⟨v, hvS⟩ ∧ f ⟨u, huS⟩ ≠ f ⟨w, hwS⟩
  have hP_card : (Finset.univ.filter P).card = 2 := by
    let f₀ : S → Bool := fun x => if x.1 = u then false else true
    let f₁ : S → Bool := fun x => if x.1 = u then true else false
    have heq : Finset.univ.filter P = {f₀, f₁} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P]
      constructor
      · rintro ⟨h1, h2⟩
        cases h0 : f ⟨u, huS⟩
        · left; funext ⟨x, hx⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxu | hxv | hxw
          · simp [f₀, hxu, h0]
          · simp only [f₀, hxv, huv.symm, ↓reduceIte]
            cases hv : f ⟨v, hvS⟩ <;> simp_all
          · simp only [f₀, hxw, huw.symm, ↓reduceIte]
            cases hw : f ⟨w, hwS⟩ <;> simp_all
        · right; funext ⟨x, hx⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxu | hxv | hxw
          · simp [f₁, hxu, h0]
          · simp only [f₁, hxv, huv.symm, ↓reduceIte]
            cases hv : f ⟨v, hvS⟩ <;> simp_all
          · simp only [f₁, hxw, huw.symm, ↓reduceIte]
            cases hw : f ⟨w, hwS⟩ <;> simp_all
      · rintro (rfl | rfl)
        · simp [f₀, huv.symm, huw.symm]
        · simp [f₁, huv.symm, huw.symm]
    rw [heq, Finset.card_pair]
    intro h
    have := congrFun h ⟨u, huS⟩
    simp [f₀, f₁] at this
  have hmain := card_boolFn_filter_on_finset S P
  have h1 : (Finset.univ.filter fun c : V → Bool => c u ≠ c v ∧ c u ≠ c w).card =
      (@Finset.filter (V → Bool) (fun c => P (fun x : S => c x.1)) (fun _ => Classical.propDecidable _) Finset.univ).card := by
    congr 1; ext c; simp [P]
  have h2 : (@Finset.filter (S → Bool) P (fun _ => Classical.propDecidable _) Finset.univ).card = 2 := by
    rw [← hP_card]; congr 1; ext f; simp
  have hmain' : (Finset.univ.filter fun c : V → Bool => c u ≠ c v ∧ c u ≠ c w).card * 2 ^ 3 =
      2 * 2 ^ Fintype.card V := by
    rw [← hScard, h1, hmain, h2]
  omega

/-- Averaging principle over single vertex `Bool`-colorings. -/
lemma tauUndir_mul_two_pow_le_sum (G : SimpleGraph V) (H : Finset (UndirTri G))
    (C : (V → Bool) → Finset (Sym2 V))
    (hcov : ∀ c : V → Bool, IsUndirTriCover G H (C c)) :
    tauUndir G H * 2 ^ Fintype.card V ≤ ∑ c : V → Bool, (C c).card := by
  calc tauUndir G H * 2 ^ Fintype.card V
      = ∑ _c : V → Bool, tauUndir G H := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            smul_eq_mul, mul_comm]
    _ ≤ ∑ c : V → Bool, (C c).card := Finset.sum_le_sum fun c _ => tauUndir_le_card (hcov c)

/-- Averaging principle over pairs of independent vertex `Bool`-colorings. -/
lemma tauUndir_mul_two_pow_two_le_sum (G : SimpleGraph V) (H : Finset (UndirTri G))
    (C : (V → Bool) → (V → Bool) → Finset (Sym2 V))
    (hcov : ∀ c₁ c₂ : V → Bool, IsUndirTriCover G H (C c₁ c₂)) :
    tauUndir G H * (2 ^ Fintype.card V * 2 ^ Fintype.card V) ≤
    ∑ c₁ : V → Bool, ∑ c₂ : V → Bool, (C c₁ c₂).card := by
  calc tauUndir G H * (2 ^ Fintype.card V * 2 ^ Fintype.card V)
      = ∑ _c₁ : V → Bool, ∑ _c₂ : V → Bool, tauUndir G H := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, smul_eq_mul, smul_eq_mul]; ring
    _ ≤ ∑ c₁ : V → Bool, ∑ c₂ : V → Bool, (C c₁ c₂).card :=
        Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => tauUndir_le_card (hcov c₁ c₂)

end SharedHelpers

/-! ## Section 1: Theorem 1.5 — Unconditional Cap-3 `K₄`-Free Undirected Tuza (`19τ ≤ 41ν`) -/

section TheoremOneFiveCapThree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: book-peel reduction on a `(1, 1, k)` row (`t₀ ∈ H` with two mult-1 edges `e₁, e₂`). -/
lemma undir_book_peel_preserves_ratio {G : SimpleGraph V} {H : Finset (UndirTri G)}
    {p q : ℕ} (hpq : p ≤ q)
    {t₀ : UndirTri G} (ht₀ : t₀ ∈ H) {e₁ e₂ e₃ : Sym2 V}
    (ht₀e : triEdges t₀ = {e₁, e₂, e₃})
    (hm1 : undirEdgeMult G H e₁ = 1) (hm2 : undirEdgeMult G H e₂ = 1)
    (hchild : p * tauUndir G (H.filter fun t => e₃ ∉ triEdges t) ≤
      q * nuUndir G (H.filter fun t => e₃ ∉ triEdges t)) :
    p * tauUndir G H ≤ q * nuUndir G H := by
  let H' := H.filter fun t => e₃ ∉ triEdges t
  have hH'_sub : H' ⊆ H := Finset.filter_subset _ _
  have he3G : e₃ ∈ G.edgeFinset :=
    triEdges_subset_edgeFinset t₀ (by rw [ht₀e]; simp)
  -- `tauUndir G H ≤ 1 + tauUndir G H'` (add `e₃` to a min cover of `H'`).
  have htau : tauUndir G H ≤ 1 + tauUndir G H' := by
    obtain ⟨C', hC', hC'c⟩ := exists_min_undirTriCover G H'
    have hcov : IsUndirTriCover G H (insert e₃ C') := by
      refine ⟨Finset.insert_subset he3G hC'.1, fun t htH => ?_⟩
      by_cases he3t : e₃ ∈ triEdges t
      · exact ⟨e₃, Finset.mem_insert_self _ _, he3t⟩
      · obtain ⟨e, heC', het⟩ := hC'.2 t (Finset.mem_filter.mpr ⟨htH, he3t⟩)
        exact ⟨e, Finset.mem_insert_of_mem heC', het⟩
    calc tauUndir G H ≤ (insert e₃ C').card := tauUndir_le_card hcov
      _ ≤ 1 + C'.card := by
          have := Finset.card_insert_le e₃ C'; omega
      _ = 1 + tauUndir G H' := by rw [hC'c]
  -- `nuUndir G H' + 1 ≤ nuUndir G H`: `t₀` is edge-disjoint from every `t ∈ H'`!
  have ht0_notH' : t₀ ∉ H' := fun h => (Finset.mem_filter.mp h).2 (by rw [ht₀e]; simp)
  have hdisj_t0 : ∀ t ∈ H', Disjoint (triEdges t₀) (triEdges t) := by
    intro t ht'
    obtain ⟨htH, hne3⟩ := Finset.mem_filter.mp ht'
    have hne : t ≠ t₀ := fun h => ht0_notH' (h ▸ ht')
    rw [Finset.disjoint_left]
    intro e het0 het
    rw [ht₀e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at het0
    rcases het0 with rfl | rfl | rfl
    · have huniq := Finset.card_le_one.mp (le_of_eq hm1) t (Finset.mem_filter.mpr ⟨htH, het⟩)
        t₀ (Finset.mem_filter.mpr ⟨ht₀, by rw [ht₀e]; simp⟩)
      exact hne huniq
    · have huniq := Finset.card_le_one.mp (le_of_eq hm2) t (Finset.mem_filter.mpr ⟨htH, het⟩)
        t₀ (Finset.mem_filter.mpr ⟨ht₀, by rw [ht₀e]; simp⟩)
      exact hne huniq
    · exact hne3 het
  have hnu : nuUndir G H' + 1 ≤ nuUndir G H := by
    obtain ⟨P', hP', hP'c⟩ := exists_max_undirTriPacking G H'
    have ht0_notP' : t₀ ∉ P' := fun h => ht0_notH' (hP'.1 h)
    have hpack : IsUndirTriPacking G H (insert t₀ P') := by
      refine ⟨Finset.insert_subset ht₀ (hP'.1.trans hH'_sub), fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact (hne rfl).elim
      · exact hdisj_t0 t₂ (hP'.1 h2')
      · exact (hdisj_t0 t₁ (hP'.1 h1')).symm
      · exact hP'.2 t₁ h1' t₂ h2' hne
    have hle := card_le_nuUndir hpack
    rw [Finset.card_insert_of_notMem ht0_notP', hP'c] at hle
    exact hle
  have h1 : p * tauUndir G H ≤ p + p * tauUndir G H' := by
    calc p * tauUndir G H ≤ p * (1 + tauUndir G H') := Nat.mul_le_mul_left p htau
      _ = p + p * tauUndir G H' := by ring
  have h2 : q + q * nuUndir G H' ≤ q * nuUndir G H := by
    calc q + q * nuUndir G H' = q * (nuUndir G H' + 1) := by ring
      _ ≤ q * nuUndir G H := Nat.mul_le_mul_left q hnu
  dsimp only [H'] at h1 h2
  omega

omit [Fintype V] in
/-- **Distinct-Apex Law (`K₄`-Free):** For any triangle `t = {u, v, w}` in a `K₄`-free graph,
any other triangle `t₂ ≠ t` on `s(u, v)` and any other triangle `t₃ ≠ t` on `s(u, w)` have
strictly distinct third apices outside `{u, v, w}`. -/
lemma k4Free_mult1_row_other_apices_disjoint {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {t t₂ t₃ : UndirTri G} {u v w x₂ x₃ : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (ht : t.1 = {u, v, w})
    (hux2 : u ≠ x₂) (hvx2 : v ≠ x₂) (hwx2 : w ≠ x₂) (ht2 : t₂.1 = {u, v, x₂})
    (hux3 : u ≠ x₃) (hwx3 : w ≠ x₃) (hvx3 : v ≠ x₃) (ht3 : t₃.1 = {u, w, x₃}) :
    x₂ ≠ x₃ := by
  intro heq
  subst heq
  exact k4Free_contra_four hk4 huv huw hux2 hvw hvx2 hwx2
    (t.2.2 u (by rw [ht]; simp) v (by rw [ht]; simp) huv)
    (t.2.2 u (by rw [ht]; simp) w (by rw [ht]; simp) huw)
    (t₂.2.2 u (by rw [ht2]; simp) x₂ (by rw [ht2]; simp) hux2)
    (t.2.2 v (by rw [ht]; simp) w (by rw [ht]; simp) hvw)
    (t₂.2.2 v (by rw [ht2]; simp) x₂ (by rw [ht2]; simp) hvx2)
    (t₃.2.2 w (by rw [ht3]; simp) x₂ (by rw [ht3]; simp) hwx2)

/-- Exact double-2-coloring charge table on sorted cap-3 profiles `(a, b, c)` without `(1, 1, k)`. -/
def double2ColChargeSorted (a b c : ℕ) : ℚ :=
  match a, b, c with
  | 1, 2, 2 => 45 / 64
  | 1, 2, 3 => 81 / 128
  | 1, 3, 3 => 145 / 256
  | 2, 2, 2 => 21 / 32
  | 2, 2, 3 => 19 / 32
  | 2, 3, 3 => 17 / 32
  | 3, 3, 3 => 15 / 32
  | _, _, _ => 0

private def sort3Nat (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  let (y, z) := if y ≤ c then (y, c) else (c, y)
  let (x, y) := if x ≤ y then (x, y) else (y, x)
  (x, y, z)

private lemma sort3Nat_sym12 (a b c : ℕ) : sort3Nat a b c = sort3Nat b a c := by
  dsimp only [sort3Nat]; split_ifs <;> simp_all <;> omega

private lemma sort3Nat_sym23 (a b c : ℕ) : sort3Nat a b c = sort3Nat a c b := by
  dsimp only [sort3Nat]; split_ifs <;> simp_all <;> omega

/-- Symmetric double-2-coloring charge `c(a, b, c)` on unsorted multiplicity profiles. -/
def double2ColChargeSym (a b c : ℕ) : ℚ :=
  let p := sort3Nat a b c
  double2ColChargeSorted p.1 p.2.1 p.2.2

private lemma double2ColChargeSym_sym12 (a b c : ℕ) :
    double2ColChargeSym a b c = double2ColChargeSym b a c := by
  dsimp only [double2ColChargeSym]; rw [sort3Nat_sym12]

private lemma double2ColChargeSym_sym23 (a b c : ℕ) :
    double2ColChargeSym a b c = double2ColChargeSym a c b := by
  dsimp only [double2ColChargeSym]; rw [sort3Nat_sym23]

/-- Predicate that `H` has no `(1, 1, k)` book row. -/
def HasNoBookRowUndir (G : SimpleGraph V) (H : Finset (UndirTri G)) : Prop :=
  ∀ t ∈ H, ∀ e₁ ∈ triEdges t, ∀ e₂ ∈ triEdges t,
    e₁ ≠ e₂ → undirEdgeMult G H e₁ = 1 → undirEdgeMult G H e₂ ≠ 1

/-- Vertex support of all triangles in `H` containing edge `e`: `{u, v}` plus the `m` distinct apices. -/
private noncomputable def edgeTriVerts (G : SimpleGraph V) (H : Finset (UndirTri G))
    (e : Sym2 V) : Finset V :=
  (H.filter fun t => e ∈ triEdges t).biUnion fun t => t.1

omit [Fintype V] in
private lemma edgeTriVerts_card {G : SimpleGraph V} {H : Finset (UndirTri G)}
    {u v : V} (huv : u ≠ v) (hpos : 1 ≤ undirEdgeMult G H s(u, v)) :
    (edgeTriVerts G H s(u, v)).card = undirEdgeMult G H s(u, v) + 2 := by
  let S := H.filter fun t => s(u, v) ∈ triEdges t
  have hSne : S.Nonempty := Finset.card_pos.mp hpos
  let apx : UndirTri G → V := fun t =>
    if h : s(u, v) ∈ triEdges t then (undirTri_third_vertex h).choose else u
  have hapx_spec : ∀ t ∈ S,
      u ≠ apx t ∧ v ≠ apx t ∧ t.1 = {u, v, apx t} := by
    intro t ht
    have hm : s(u, v) ∈ triEdges t := (Finset.mem_filter.mp ht).2
    have hsp := (undirTri_third_vertex hm).choose_spec
    simp only [apx, hm, ↓reduceDIte]
    exact ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩
  have hapx_inj : Set.InjOn apx S := by
    intro t₁ h1 t₂ h2 heq
    have s1 := hapx_spec t₁ h1
    have s2 := hapx_spec t₂ h2
    exact Subtype.ext (s1.2.2.trans (heq ▸ s2.2.2.symm))
  have hverts_eq : edgeTriVerts G H s(u, v) = {u, v} ∪ S.image apx := by
    ext x
    simp only [edgeTriVerts, S, Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, hxt⟩
      have s := hapx_spec t ht
      rw [s.2.2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxt
      rcases hxt with rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨t, ht, rfl⟩
    · rintro ((rfl | rfl) | ⟨t, ht, rfl⟩)
      · obtain ⟨t₀, ht₀⟩ := hSne
        exact ⟨t₀, ht₀, by rw [(hapx_spec t₀ ht₀).2.2]; simp⟩
      · obtain ⟨t₀, ht₀⟩ := hSne
        exact ⟨t₀, ht₀, by rw [(hapx_spec t₀ ht₀).2.2]; simp⟩
      · exact ⟨t, ht, by rw [(hapx_spec t ht).2.2]; simp⟩
  have hdisj : Disjoint ({u, v} : Finset V) (S.image apx) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
    have s := hapx_spec t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h
    · exact s.1 h.symm
    · exact s.2.1 h.symm
  rw [hverts_eq, Finset.card_union_of_disjoint hdisj, Finset.card_pair huv,
    Finset.card_image_of_injOn hapx_inj]
  change 2 + undirEdgeMult G H s(u, v) = undirEdgeMult G H s(u, v) + 2
  omega

private def isMonoEdge (c : V → Bool) (e : Sym2 V) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, c x = c y

private noncomputable def double2ColSh (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => 2 ≤ undirEdgeMult G H e

private noncomputable def double2ColS1 (G : SimpleGraph V) (H : Finset (UndirTri G))
    (c₁ : V → Bool) : Finset (Sym2 V) :=
  (double2ColSh G H).filter (isMonoEdge c₁)

private noncomputable def double2ColMSafe (G : SimpleGraph V) (H : Finset (UndirTri G))
    (c₁ : V → Bool) : Finset (Sym2 V) :=
  (double2ColS1 G H c₁).filter fun e =>
    ∀ x ∈ edgeTriVerts G H e, ∀ y ∈ edgeTriVerts G H e, c₁ x = c₁ y

private noncomputable def double2ColS2 (G : SimpleGraph V) (H : Finset (UndirTri G))
    (c₁ c₂ : V → Bool) : Finset (Sym2 V) :=
  (double2ColS1 G H c₁).filter fun e => e ∉ double2ColMSafe G H c₁ ∨ isMonoEdge c₂ e

private lemma double2Col_sh_count {G : SimpleGraph V} {H : Finset (UndirTri G)}
    (hcap : UndirMultCap G H 3) {e : Sym2 V} (heSh : e ∈ double2ColSh G H) :
    let N : ℕ := 2 ^ Fintype.card V
    ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        e ∈ double2ColS2 G H p.1 p.2).card : ℚ) / ((N * N : ℕ) : ℚ) =
      if undirEdgeMult G H e = 2 then (7 / 16 : ℚ) else (15 / 32 : ℚ) := by
  intro N
  have hN_pos : 0 < N := by positivity
  have hN2_pos : (0 : ℚ) < ((N * N : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hN_pos hN_pos
  obtain ⟨heG, hm2⟩ := Finset.mem_filter.mp heSh
  have hm3 : undirEdgeMult G H e ≤ 3 := hcap e
  induction e using Sym2.ind with | h u v =>
  have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
  set W := edgeTriVerts G H s(u, v)
  have hWcard : W.card = undirEdgeMult G H s(u, v) + 2 := edgeTriVerts_card huv (by omega)
  have huW : u ∈ W := by
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < undirEdgeMult G H s(u, v))
    exact Finset.mem_biUnion.mpr ⟨t₀, ht₀, (mem_triEdges_iff.mp (Finset.mem_filter.mp ht₀).2).2.1⟩
  have hvW : v ∈ W := by
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < undirEdgeMult G H s(u, v))
    exact Finset.mem_biUnion.mpr ⟨t₀, ht₀, (mem_triEdges_iff.mp (Finset.mem_filter.mp ht₀).2).2.2⟩
  let A1 : Finset (V → Bool) := Finset.univ.filter fun c₁ => c₁ u = c₁ v
  let B1 : Finset (V → Bool) := Finset.univ.filter fun c₁ => ∀ x ∈ W, ∀ y ∈ W, c₁ x = c₁ y
  let A2 : Finset (V → Bool) := Finset.univ.filter fun c₂ => c₂ u = c₂ v
  have hB1_sub : B1 ⊆ A1 := fun c₁ hc => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2 u huW v hvW⟩
  have hA1c : 2 * A1.card = N := card_boolFn_eq_pair huv
  have hA2c : 2 * A2.card = N := card_boolFn_eq_pair huv
  have hB1c : B1.card * 2 ^ (W.card - 1) = N := card_boolFn_const_on_finset W ⟨u, huW⟩
  have hset_eq : (Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        s(u, v) ∈ double2ColS2 G H p.1 p.2) =
      ((A1 \ B1) ×ˢ Finset.univ) ∪ (B1 ×ˢ A2) := by
    ext ⟨c₁, c₂⟩
    have hisM : ∀ c : V → Bool, isMonoEdge c s(u, v) ↔ c u = c v := fun c => by
      constructor
      · intro h; exact h u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v)
      · intro heq x hx y hy
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
          simp [heq]
    simp only [double2ColS2, double2ColS1, double2ColMSafe, Finset.mem_filter, Finset.mem_univ,
      true_and, heSh, hisM, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff, A1, B1, A2, W]
    tauto
  have hdisj_ab : Disjoint ((A1 \ B1) ×ˢ (Finset.univ : Finset (V → Bool))) (B1 ×ˢ A2) := by
    rw [Finset.disjoint_left]
    rintro ⟨c₁, c₂⟩ h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h1).1).2 (Finset.mem_product.mp h2).1
  have hcard_eq : (Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        s(u, v) ∈ double2ColS2 G H p.1 p.2).card =
      (A1.card - B1.card) * N + B1.card * A2.card := by
    rw [hset_eq, Finset.card_union_of_disjoint hdisj_ab, Finset.card_product, Finset.card_product,
      Finset.card_sdiff_of_subset hB1_sub, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hB1_le_A1 : B1.card ≤ A1.card := Finset.card_le_card hB1_sub
  have hcases : undirEdgeMult G H s(u, v) = 2 ∨ undirEdgeMult G H s(u, v) = 3 := by omega
  rcases hcases with hm_eq | hm_eq
  · simp only [hm_eq, ↓reduceIte]
    rw [hm_eq] at hWcard
    have hB1_8 : B1.card * 8 = N := by simpa [hWcard] using hB1c
    have hnat16 : 16 * ((A1.card - B1.card) * N + B1.card * A2.card) = 7 * (N * N) := by
      zify [hB1_le_A1]; nlinarith
    rw [hcard_eq, div_eq_iff (ne_of_gt hN2_pos)]
    have hq : (16 : ℚ) * (((A1.card - B1.card) * N + B1.card * A2.card : ℕ) : ℚ) =
        7 * ((N * N : ℕ) : ℚ) := by exact_mod_cast hnat16
    linarith
  · simp only [hm_eq, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rw [hm_eq] at hWcard
    have hB1_16 : B1.card * 16 = N := by simpa [hWcard] using hB1c
    have hnat32 : 32 * ((A1.card - B1.card) * N + B1.card * A2.card) = 15 * (N * N) := by
      zify [hB1_le_A1]; nlinarith
    rw [hcard_eq, div_eq_iff (ne_of_gt hN2_pos)]
    have hq : (32 : ℚ) * (((A1.card - B1.card) * N + B1.card * A2.card : ℕ) : ℚ) =
        15 * ((N * N : ℕ) : ℚ) := by exact_mod_cast hnat32
    linarith

private lemma double2Col_rep_count {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hnb : HasNoBookRowUndir G H)
    {t : UndirTri G} (htH : t ∈ H) {e₁ : Sym2 V} (he1t : e₁ ∈ triEdges t)
    (hm1 : undirEdgeMult G H e₁ = 1) :
    let N : ℕ := 2 ^ Fintype.card V
    ∃ e₂ e₃ : Sym2 V, triEdges t = {e₁, e₂, e₃} ∧
      2 ≤ undirEdgeMult G H e₂ ∧ 2 ≤ undirEdgeMult G H e₃ ∧
      ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
          Disjoint (triEdges t) (double2ColS2 G H p.1 p.2)).card : ℚ) / ((N * N : ℕ) : ℚ) =
        (1 / 4 : ℚ) + 1 / (2 ^ (undirEdgeMult G H e₂ + undirEdgeMult G H e₃ + 2) : ℚ) := by
  intro N
  have hN_pos : 0 < N := by positivity
  induction e₁ using Sym2.ind with | h v w =>
  obtain ⟨u, hvw, hvu, hwu, ht_eq, hte⟩ := undirTri_third_vertex he1t
  have huv : u ≠ v := hvu.symm
  have huw : u ≠ w := hwu.symm
  have hte' : triEdges t = {s(v, w), s(u, v), s(u, w)} := by
    rw [hte]; ext f; simp [Sym2.eq_swap]; tauto
  have hne12 : s(v, w) ≠ s(u, v) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huv h1.symm
    · exact huw h2.symm
  have hne13 : s(v, w) ≠ s(u, w) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1.symm
    · exact hvw h1
  have he2t : s(u, v) ∈ triEdges t := by rw [hte']; simp
  have he3t : s(u, w) ∈ triEdges t := by rw [hte']; simp
  have hm2_ge : 2 ≤ undirEdgeMult G H s(u, v) := by
    have h1 : 1 ≤ undirEdgeMult G H s(u, v) := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, he2t⟩⟩
    have hne := hnb t htH s(v, w) he1t s(u, v) he2t hne12 hm1
    omega
  have hm3_ge : 2 ≤ undirEdgeMult G H s(u, w) := by
    have h1 : 1 ≤ undirEdgeMult G H s(u, w) := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, he3t⟩⟩
    have hne := hnb t htH s(v, w) he1t s(u, w) he3t hne13 hm1
    omega
  refine ⟨s(u, v), s(u, w), hte', hm2_ge, hm3_ge, ?_⟩
  set W₂ := edgeTriVerts G H s(u, v)
  set W₃ := edgeTriVerts G H s(u, w)
  set W := W₂ ∪ W₃
  have ht_sub_W2 : t.1 ⊆ W₂ := fun x hx =>
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, he2t⟩, hx⟩
  have ht_sub_W3 : t.1 ⊆ W₃ := fun x hx =>
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, he3t⟩, hx⟩
  have hW_inter : W₂ ∩ W₃ = t.1 := by
    apply le_antisymm
    · intro z hz
      obtain ⟨hz2, hz3⟩ := Finset.mem_inter.mp hz
      by_contra hzt
      obtain ⟨t₂, ht₂_f, hzt₂⟩ := Finset.mem_biUnion.mp hz2
      obtain ⟨t₃, ht₃_f, hzt₃⟩ := Finset.mem_biUnion.mp hz3
      obtain ⟨x₂, _, hux2, hvx2, ht2_eq, _⟩ := undirTri_third_vertex (Finset.mem_filter.mp ht₂_f).2
      obtain ⟨x₃, _, hux3, hwx3, ht3_eq, _⟩ := undirTri_third_vertex (Finset.mem_filter.mp ht₃_f).2
      have hzx2 : z = x₂ := by
        rw [ht2_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzt₂
        rcases hzt₂ with rfl | rfl | rfl
        · exact (hzt (by rw [ht_eq]; simp)).elim
        · exact (hzt (by rw [ht_eq]; simp)).elim
        · rfl
      have hzx3 : z = x₃ := by
        rw [ht3_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzt₃
        rcases hzt₃ with rfl | rfl | rfl
        · exact (hzt (by rw [ht_eq]; simp)).elim
        · exact (hzt (by rw [ht_eq]; simp)).elim
        · rfl
      have hwx2 : w ≠ x₂ := fun h => hzt (by rw [ht_eq, hzx2, ← h]; simp)
      have hvx3 : v ≠ x₃ := fun h => hzt (by rw [ht_eq, hzx3, ← h]; simp)
      have hteq_u : t.1 = {u, v, w} := by rw [ht_eq]; ext y; simp; tauto
      exact k4Free_mult1_row_other_apices_disjoint hk4 huv huw hvw hteq_u
        hux2 hvx2 hwx2 ht2_eq hux3 hwx3 hvx3 ht3_eq (hzx2.symm.trans hzx3)
    · exact Finset.subset_inter ht_sub_W2 ht_sub_W3
  have hW2c : W₂.card = undirEdgeMult G H s(u, v) + 2 := edgeTriVerts_card huv (by omega)
  have hW3c : W₃.card = undirEdgeMult G H s(u, w) + 2 := edgeTriVerts_card huw (by omega)
  have hWc : W.card = undirEdgeMult G H s(u, v) + undirEdgeMult G H s(u, w) + 1 := by
    have hu_add := Finset.card_union_add_card_inter W₂ W₃
    rw [hW_inter, t.2.1, hW2c, hW3c] at hu_add
    dsimp only [W]; omega
  let Ev1 : Finset (V → Bool) := Finset.univ.filter fun c₁ => c₁ u ≠ c₁ v ∧ c₁ u ≠ c₁ w
  let Ev2a : Finset (V → Bool) := Finset.univ.filter fun c₁ => ∀ x ∈ W, ∀ y ∈ W, c₁ x = c₁ y
  have huW : u ∈ W := Finset.mem_union_left _ (ht_sub_W2 (by rw [ht_eq]; simp))
  have hvW : v ∈ W := Finset.mem_union_left _ (ht_sub_W2 (by rw [ht_eq]; simp))
  have he2_sh : s(u, v) ∈ double2ColSh G H :=
    Finset.mem_filter.mpr ⟨triEdges_subset_edgeFinset t he2t, hm2_ge⟩
  have he3_sh : s(u, w) ∈ double2ColSh G H :=
    Finset.mem_filter.mpr ⟨triEdges_subset_edgeFinset t he3t, hm3_ge⟩
  have he1_notSh : s(v, w) ∉ double2ColSh G H := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hset_eq : (Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        Disjoint (triEdges t) (double2ColS2 G H p.1 p.2)) =
      (Ev1 ×ˢ Finset.univ) ∪ (Ev2a ×ˢ Ev1) := by
    ext ⟨c₁, c₂⟩
    have hisM : ∀ (c : V → Bool) (a b : V), isMonoEdge c s(a, b) ↔ c a = c b := fun c a b => by
      constructor
      · intro h; exact h a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b)
      · intro heq x hx y hy
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
          simp [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left, hte',
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_product, Ev1, Ev2a]
    constructor
    · intro hdisj
      have hno2 : s(u, v) ∉ double2ColS2 G H c₁ c₂ := hdisj (Or.inr (Or.inl rfl))
      have hno3 : s(u, w) ∉ double2ColS2 G H c₁ c₂ := hdisj (Or.inr (Or.inr rfl))
      by_cases h12 : c₁ u = c₁ v
      · right
        have hW2_c : ∀ x ∈ W₂, ∀ y ∈ W₂, c₁ x = c₁ y := by
          by_contra hnot
          exact hno2 (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨he2_sh, (hisM c₁ u v).mpr h12⟩,
             Or.inl fun hM => hnot (Finset.mem_filter.mp hM).2⟩)
        have hc2_uv : c₂ u ≠ c₂ v := fun hc2 => hno2 (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨he2_sh, (hisM c₁ u v).mpr h12⟩,
           Or.inr ((hisM c₂ u v).mpr hc2)⟩)
        have h13 : c₁ u = c₁ w :=
          hW2_c u (ht_sub_W2 (by rw [ht_eq]; simp)) w (ht_sub_W2 (by rw [ht_eq]; simp))
        have hW3_c : ∀ x ∈ W₃, ∀ y ∈ W₃, c₁ x = c₁ y := by
          by_contra hnot
          exact hno3 (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨he3_sh, (hisM c₁ u w).mpr h13⟩,
             Or.inl fun hM => hnot (Finset.mem_filter.mp hM).2⟩)
        have hc2_uw : c₂ u ≠ c₂ w := fun hc2 => hno3 (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨he3_sh, (hisM c₁ u w).mpr h13⟩,
           Or.inr ((hisM c₂ u w).mpr hc2)⟩)
        refine ⟨fun x hx y hy => ?_, hc2_uv, hc2_uw⟩
        have hx_u : c₁ x = c₁ u := by
          rcases Finset.mem_union.mp hx with hx2 | hx3
          · exact hW2_c x hx2 u (ht_sub_W2 (by rw [ht_eq]; simp))
          · exact hW3_c x hx3 u (ht_sub_W3 (by rw [ht_eq]; simp))
        have hy_u : c₁ y = c₁ u := by
          rcases Finset.mem_union.mp hy with hy2 | hy3
          · exact hW2_c y hy2 u (ht_sub_W2 (by rw [ht_eq]; simp))
          · exact hW3_c y hy3 u (ht_sub_W3 (by rw [ht_eq]; simp))
        exact hx_u.trans hy_u.symm
      · by_cases h13 : c₁ u = c₁ w
        · exfalso
          have hW3_c : ∀ x ∈ W₃, ∀ y ∈ W₃, c₁ x = c₁ y := by
            by_contra hnot
            exact hno3 (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨he3_sh, (hisM c₁ u w).mpr h13⟩,
               Or.inl fun hM => hnot (Finset.mem_filter.mp hM).2⟩)
          exact h12 (hW3_c u (ht_sub_W3 (by rw [ht_eq]; simp)) v (ht_sub_W3 (by rw [ht_eq]; simp)))
        · exact Or.inl ⟨⟨h12, h13⟩, trivial⟩
    · rintro (⟨⟨h12, h13⟩, _⟩ | ⟨hWc1, hc2_uv, hc2_uw⟩) e he heS2
      · rcases he with rfl | rfl | rfl
        · exact he1_notSh (Finset.mem_filter.mp (Finset.mem_filter.mp heS2).1).1
        · exact h12 ((hisM c₁ u v).mp (Finset.mem_filter.mp (Finset.mem_filter.mp heS2).1).2)
        · exact h13 ((hisM c₁ u w).mp (Finset.mem_filter.mp (Finset.mem_filter.mp heS2).1).2)
      · rcases he with rfl | rfl | rfl
        · exact he1_notSh (Finset.mem_filter.mp (Finset.mem_filter.mp heS2).1).1
        · rcases (Finset.mem_filter.mp heS2).2 with hnotM | hm2
          · exact hnotM (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heS2).1, fun x hx y hy =>
              hWc1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)⟩)
          · exact hc2_uv ((hisM c₂ u v).mp hm2)
        · rcases (Finset.mem_filter.mp heS2).2 with hnotM | hm2
          · exact hnotM (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heS2).1, fun x hx y hy =>
              hWc1 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)⟩)
          · exact hc2_uw ((hisM c₂ u w).mp hm2)
  have hdisj_ev : Disjoint (Ev1 ×ˢ (Finset.univ : Finset (V → Bool))) (Ev2a ×ˢ Ev1) := by
    rw [Finset.disjoint_left]
    rintro ⟨c₁, c₂⟩ h1 h2
    exact (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.1
      ((Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2 u huW v hvW)
  have hcard_eq : (Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        Disjoint (triEdges t) (double2ColS2 G H p.1 p.2)).card =
      Ev1.card * N + Ev2a.card * Ev1.card := by
    rw [hset_eq, Finset.card_union_of_disjoint hdisj_ev, Finset.card_product, Finset.card_product,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hEv1c : 4 * Ev1.card = N := card_boolFn_ne_both huv huw hvw
  have hEv2ac : Ev2a.card * 2 ^ (undirEdgeMult G H s(u, v) + undirEdgeMult G H s(u, w)) = N := by
    have h := card_boolFn_const_on_finset W ⟨u, huW⟩
    simpa [hWc] using h
  rw [hcard_eq]
  set k := undirEdgeMult G H s(u, v) + undirEdgeMult G H s(u, w)
  have hEv1Q : (Ev1.card : ℚ) = (N : ℚ) / 4 := by
    have : (4 : ℚ) * (Ev1.card : ℚ) = (N : ℚ) := by exact_mod_cast hEv1c
    linarith
  have hEv2aQ : (Ev2a.card : ℚ) = (N : ℚ) / (2 ^ k : ℚ) := by
    have h2kp : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
    have : (Ev2a.card : ℚ) * (2 ^ k : ℚ) = (N : ℚ) := by exact_mod_cast hEv2ac
    exact eq_div_of_mul_eq (ne_of_gt h2kp) this
  push_cast
  rw [hEv1Q, hEv2aQ, pow_add]
  have hN_ne : (N : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hN_pos
  have h2k_ne : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [hN_ne, h2k_ne]
  ring

private noncomputable def double2ColERep (G : SimpleGraph V) (H : Finset (UndirTri G))
    (c₁ c₂ : V → Bool) : Finset (Sym2 V) :=
  (G.edgeFinset.filter fun e => undirEdgeMult G H e = 1).filter fun e =>
    ∃ t ∈ H, e ∈ triEdges t ∧ Disjoint (triEdges t) (double2ColS2 G H c₁ c₂)

private lemma double2Col_isCover (G : SimpleGraph V) (H : Finset (UndirTri G))
    (c₁ c₂ : V → Bool) :
    IsUndirTriCover G H (double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂) := by
  refine ⟨Finset.union_subset ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _))) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)),
    fun t htH => ?_⟩
  by_cases hhit : ¬ Disjoint (triEdges t) (double2ColS2 G H c₁ c₂)
  · obtain ⟨e, het, heS2⟩ := Finset.not_disjoint_iff.mp hhit
    exact ⟨e, Finset.mem_union_left _ heS2, het⟩
  · push Not at hhit
    by_cases hm1 : ∃ e ∈ triEdges t, undirEdgeMult G H e = 1
    · obtain ⟨e, het, he1⟩ := hm1
      have heG : e ∈ G.edgeFinset := triEdges_subset_edgeFinset t het
      exact ⟨e, Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heG, he1⟩, t, htH, het, hhit⟩), het⟩
    · push Not at hm1
      exfalso
      have hall_sh : ∀ e ∈ triEdges t, e ∈ double2ColSh G H := fun e het => by
        have hge1 : 1 ≤ undirEdgeMult G H e :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, het⟩⟩
        have hne1 := hm1 e het
        exact Finset.mem_filter.mpr ⟨triEdges_subset_edgeFinset t het, by omega⟩
      obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp t.2.1
      have hte := triEdges_eq_of_verts hab hac hbc ht_eq
      have hex_mono : ∀ f : V → Bool, ∃ e ∈ triEdges t, isMonoEdge f e := fun f => by
        have hor : f a = f b ∨ f b = f c ∨ f a = f c := by
          cases ha : f a <;> cases hb : f b <;> cases hc : f c <;> simp
        rcases hor with h | h | h
        · refine ⟨s(a, b), by rw [hte]; simp, fun x hx y hy => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [h]
        · refine ⟨s(b, c), by rw [hte]; simp, fun x hx y hy => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [h]
        · refine ⟨s(a, c), by rw [hte]; simp, fun x hx y hy => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [h]
      obtain ⟨e₁, he1t, he1_m1⟩ := hex_mono c₁
      have he1_S1 : e₁ ∈ double2ColS1 G H c₁ := Finset.mem_filter.mpr ⟨hall_sh e₁ he1t, he1_m1⟩
      have he1_Msafe : e₁ ∈ double2ColMSafe G H c₁ := by
        by_contra hnot
        exact Finset.disjoint_left.mp hhit he1t (Finset.mem_filter.mpr ⟨he1_S1, Or.inl hnot⟩)
      have ht_const1 : ∀ x ∈ t.1, ∀ y ∈ t.1, c₁ x = c₁ y := fun x hx y hy =>
        (Finset.mem_filter.mp he1_Msafe).2 x
          (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, he1t⟩, hx⟩) y
          (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, he1t⟩, hy⟩)
      obtain ⟨e₂, he2t, he2_m2⟩ := hex_mono c₂
      have he2_m1 : isMonoEdge c₁ e₂ := fun x hx y hy =>
        ht_const1 x (mem_verts_of_mem_triEdges he2t hx) y (mem_verts_of_mem_triEdges he2t hy)
      have he2_S2 : e₂ ∈ double2ColS2 G H c₁ c₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hall_sh e₂ he2t, he2_m1⟩, Or.inr he2_m2⟩
      exact Finset.disjoint_left.mp hhit he2t he2_S2

private noncomputable def double2ColRepSum (G : SimpleGraph V) (H : Finset (UndirTri G))
    (c₁ c₂ : V → Bool) : ℚ :=
  ∑ t ∈ H, if ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1 then
    (if Disjoint (triEdges t) (double2ColS2 G H c₁ c₂) then (1 : ℚ) else 0) else 0

private lemma double2Col_Erep_le {G : SimpleGraph V} {H : Finset (UndirTri G)}
    (hnb : HasNoBookRowUndir G H) (c₁ c₂ : V → Bool) :
    ((double2ColERep G H c₁ c₂).card : ℚ) ≤ double2ColRepSum G H c₁ c₂ := by
  let H_rep := H.filter fun t =>
    (∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1) ∧ Disjoint (triEdges t) (double2ColS2 G H c₁ c₂)
  have hcard_le : (double2ColERep G H c₁ c₂).card ≤ H_rep.card := by
    by_cases hne : (double2ColERep G H c₁ c₂).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      let t_def := (Finset.mem_filter.mp he₀).2.choose
      refine Finset.card_le_card_of_injOn (fun e =>
        if h : e ∈ double2ColERep G H c₁ c₂ then (Finset.mem_filter.mp h).2.choose else t_def)
        (fun e he => by
          simp only [Finset.mem_coe] at he ⊢
          rw [dite_eq_left he]
          have hspec := (Finset.mem_filter.mp he).2.choose_spec
          have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          simp only [H_rep, Finset.mem_filter]
          exact ⟨hspec.1, ⟨e, hspec.2.1, hm1⟩, hspec.2.2⟩)
        (fun e₁ h1 e₂ h2 heq => by
          simp only [Finset.mem_coe] at h1 h2; dsimp only at heq
          rw [dite_eq_left h1, dite_eq_left h2] at heq
          have s1 := (Finset.mem_filter.mp h1).2.choose_spec
          have s2 := (Finset.mem_filter.mp h2).2.choose_spec
          have hm1_1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hm1_2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          by_contra hne'
          exact hnb _ s1.1 e₁ s1.2.1 e₂ (heq ▸ s2.2.1) hne' hm1_1 hm1_2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hrhs : (H_rep.card : ℚ) = double2ColRepSum G H c₁ c₂ := by
    dsimp only [H_rep, double2ColRepSum]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1 <;>
      by_cases h2 : Disjoint (triEdges t) (double2ColS2 G H c₁ c₂) <;> simp [h1, h2]
  rw [← hrhs]; exact_mod_cast hcard_le

private lemma double2Col_S2_sum {G : SimpleGraph V} {H : Finset (UndirTri G)} :
    ∑ c₁ : V → Bool, ∑ c₂ : V → Bool, ((double2ColS2 G H c₁ c₂).card : ℚ) =
    ∑ e ∈ double2ColSh G H, ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
      e ∈ double2ColS2 G H p.1 p.2).card : ℚ) := by
  have h1 : ∀ c₁ c₂, ((double2ColS2 G H c₁ c₂).card : ℚ) =
      ∑ e ∈ double2ColSh G H, if e ∈ double2ColS2 G H c₁ c₂ then (1 : ℚ) else 0 := by
    intro c₁ c₂
    have hsub : double2ColS2 G H c₁ c₂ ⊆ double2ColSh G H :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h1]
  have hsw1 : ∀ c₁ : V → Bool,
      ∑ c₂ : V → Bool, ∑ e ∈ double2ColSh G H, (if e ∈ double2ColS2 G H c₁ c₂ then (1 : ℚ) else 0) =
      ∑ e ∈ double2ColSh G H, ∑ c₂ : V → Bool, (if e ∈ double2ColS2 G H c₁ c₂ then (1 : ℚ) else 0) :=
    fun _ => Finset.sum_comm
  simp_rw [hsw1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by split_ifs <;> simp

private lemma double2Col_Rep_sum {G : SimpleGraph V} {H : Finset (UndirTri G)} :
    ∑ c₁ : V → Bool, ∑ c₂ : V → Bool, double2ColRepSum G H c₁ c₂ =
    ∑ t ∈ H, if ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1 then
      ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        Disjoint (triEdges t) (double2ColS2 G H p.1 p.2)).card : ℚ)
      else 0 := by
  dsimp only [double2ColRepSum]
  have hsw1 : ∀ c₁ : V → Bool,
      ∑ c₂ : V → Bool, ∑ t ∈ H,
        (if ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1 then
          (if Disjoint (triEdges t) (double2ColS2 G H c₁ c₂) then (1 : ℚ) else 0) else 0) =
      ∑ t ∈ H, ∑ c₂ : V → Bool,
        (if ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1 then
          (if Disjoint (triEdges t) (double2ColS2 G H c₁ c₂) then (1 : ℚ) else 0) else 0) :=
    fun _ => Finset.sum_comm
  simp_rw [hsw1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hex : ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1
  · simp only [hex, ↓reduceIte]
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by split_ifs <;> simp
  · simp [hex]

private lemma double2Col_sum_split {G : SimpleGraph V} {H : Finset (UndirTri G)}
    (hnb : HasNoBookRowUndir G H) :
    (∑ c₁ : V → Bool, ∑ c₂ : V → Bool, ((double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂).card : ℚ)) ≤
    (∑ e ∈ double2ColSh G H, ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        e ∈ double2ColS2 G H p.1 p.2).card : ℚ)) +
    (∑ t ∈ H, if ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1 then
      ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        Disjoint (triEdges t) (double2ColS2 G H p.1 p.2)).card : ℚ)
      else 0) := by
  have h1 : ∀ c₁ c₂ : V → Bool,
      ((double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂).card : ℚ) ≤
        ((double2ColS2 G H c₁ c₂).card : ℚ) + double2ColRepSum G H c₁ c₂ := fun c₁ c₂ => by
    have hU : ((double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂).card : ℚ) ≤
        ((double2ColS2 G H c₁ c₂).card : ℚ) + ((double2ColERep G H c₁ c₂).card : ℚ) := by
      exact_mod_cast Finset.card_union_le (double2ColS2 G H c₁ c₂) (double2ColERep G H c₁ c₂)
    have hE := double2Col_Erep_le hnb c₁ c₂
    linarith
  calc ∑ c₁ : V → Bool, ∑ c₂ : V → Bool, ((double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂).card : ℚ)
      ≤ ∑ c₁ : V → Bool, ∑ c₂ : V → Bool, (((double2ColS2 G H c₁ c₂).card : ℚ) + double2ColRepSum G H c₁ c₂) :=
        Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => h1 c₁ c₂
    _ = (∑ c₁ : V → Bool, ∑ c₂ : V → Bool, ((double2ColS2 G H c₁ c₂).card : ℚ)) +
        (∑ c₁ : V → Bool, ∑ c₂ : V → Bool, double2ColRepSum G H c₁ c₂) := by
        simp_rw [Finset.sum_add_distrib]
    _ = _ := by rw [double2Col_S2_sum, double2Col_Rep_sum]

/-- **Core Double-2-Coloring Charge Bound (Theorem 1.5 Engine):**
For every finite `K₄`-free simple graph `G` and every book-free cap-3 triangle subfamily `H`,
`(tauUndir G H : ℚ) ≤ ∑ t ∈ H, tripleWeight double2ColChargeSym (colMult triEdges H) (triEdges t)`. -/
theorem k4Free_cap3_double2Col_charge_bound {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 3)
    (hnb : HasNoBookRowUndir G H) :
    (tauUndir G H : ℚ) ≤
      ∑ t ∈ H, tripleWeight double2ColChargeSym (colMult triEdges H) (triEdges t) := by
  set N : ℕ := 2 ^ Fintype.card V
  have hN_pos : 0 < N := by positivity
  have hN2_pos : (0 : ℚ) < ((N * N : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hN_pos hN_pos
  have havg := tauUndir_mul_two_pow_two_le_sum G H
    (fun c₁ c₂ => double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂) (double2Col_isCover G H)
  have havgQ : (tauUndir G H : ℚ) ≤
      ((∑ c₁ : V → Bool, ∑ c₂ : V → Bool,
        ((double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂).card : ℚ))) / ((N * N : ℕ) : ℚ) := by
    rw [le_div_iff₀ hN2_pos]
    have hq : ((tauUndir G H * (N * N) : ℕ) : ℚ) ≤
        ((∑ c₁ : V → Bool, ∑ c₂ : V → Bool,
          (double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂).card : ℕ) : ℚ) := by exact_mod_cast havg
    simpa [Nat.cast_sum, Nat.cast_mul] using hq
  let shShare (e : Sym2 V) : ℚ :=
    if undirEdgeMult G H e = 2 then (7 / 32 : ℚ)
    else if undirEdgeMult G H e = 3 then (5 / 32 : ℚ)
    else 0
  have hsh_distrib :
      (∑ e ∈ double2ColSh G H, ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        e ∈ double2ColS2 G H p.1 p.2).card : ℚ)) / ((N * N : ℕ) : ℚ) =
      ∑ t ∈ H, ∑ e ∈ triEdges t, shShare e := by
    rw [Finset.sum_div]
    have hlhs : ∑ e ∈ double2ColSh G H,
        ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
          e ∈ double2ColS2 G H p.1 p.2).card : ℚ) / ((N * N : ℕ) : ℚ) =
        ∑ e ∈ double2ColSh G H, (undirEdgeMult G H e : ℚ) * shShare e := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [double2Col_sh_count hcap he]
      have h2 := (Finset.mem_filter.mp he).2
      have h3 := hcap e
      have hcases : undirEdgeMult G H e = 2 ∨ undirEdgeMult G H e = 3 := by omega
      rcases hcases with hm | hm <;> simp [hm, shShare] <;> norm_num
    rw [hlhs]
    have hmul_eq : ∀ e ∈ double2ColSh G H, (undirEdgeMult G H e : ℚ) * shShare e =
        ∑ t ∈ H, if e ∈ triEdges t then shShare e else 0 := fun e _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [Finset.sum_congr rfl hmul_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t htH => ?_
    rw [← Finset.sum_filter]
    have hsub_t : (double2ColSh G H).filter (fun e => e ∈ triEdges t) ⊆ triEdges t :=
      fun e he => (Finset.mem_filter.mp he).2
    refine Finset.sum_subset hsub_t fun e het hnot => ?_
    have hlt2 : undirEdgeMult G H e < 2 := by
      by_contra hge
      exact hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨triEdges_subset_edgeFinset t het, by omega⟩, het⟩)
    have hne2 : undirEdgeMult G H e ≠ 2 := by omega
    have hne3 : undirEdgeMult G H e ≠ 3 := by omega
    simp [shShare, hne2, hne3]
  have hfinal_sum :
      ((∑ e ∈ double2ColSh G H, ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
        e ∈ double2ColS2 G H p.1 p.2).card : ℚ)) +
       (∑ t ∈ H, if ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1 then
         ((Finset.univ.filter fun p : (V → Bool) × (V → Bool) =>
           Disjoint (triEdges t) (double2ColS2 G H p.1 p.2)).card : ℚ)
         else 0)) / ((N * N : ℕ) : ℚ) =
      ∑ t ∈ H, tripleWeight double2ColChargeSym (colMult triEdges H) (triEdges t) := by
    rw [add_div, hsh_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t htH => ?_
    have hcm_eq : ∀ e, colMult triEdges H e = undirEdgeMult G H e := fun _ => rfl
    by_cases hm1 : ∃ e₁ ∈ triEdges t, undirEdgeMult G H e₁ = 1
    · obtain ⟨e₁, he1t, he1_m⟩ := hm1
      obtain ⟨e₂, e₃, hte, hm2_ge, hm3_ge, hprob⟩ := double2Col_rep_count hk4 hnb htH he1t he1_m
      have hne12 : e₁ ≠ e₂ := fun h => by rw [← h] at hm2_ge; omega
      have hne13 : e₁ ≠ e₃ := fun h => by rw [← h] at hm3_ge; omega
      have hne23 : e₂ ≠ e₃ := by
        intro h; rw [h, Finset.pair_eq_singleton] at hte
        have hc := triEdges_card t; rw [hte] at hc
        have hle := Finset.card_insert_le e₁ {e₃}; simp at hle; omega
      have hcard_sum : ∑ e ∈ triEdges t, shShare e = shShare e₁ + shShare e₂ + shShare e₃ := by
        rw [hte, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]; ring
      have hex1 : ∃ e ∈ triEdges t, undirEdgeMult G H e = 1 := ⟨e₁, he1t, he1_m⟩
      simp only [hex1, ↓reduceIte]
      rw [hcard_sum, hprob,
        tripleWeight_eq double2ColChargeSym_sym12 double2ColChargeSym_sym23 _ hne12 hne13 hne23 hte]
      simp only [hcm_eq]
      have hm2_le : undirEdgeMult G H e₂ ≤ 3 := hcap e₂
      have hm3_le : undirEdgeMult G H e₃ ≤ 3 := hcap e₃
      have h2cases : undirEdgeMult G H e₂ = 2 ∨ undirEdgeMult G H e₂ = 3 := by omega
      have h3cases : undirEdgeMult G H e₃ = 2 ∨ undirEdgeMult G H e₃ = 3 := by omega
      rcases h2cases with h2 | h2 <;> rcases h3cases with h3 | h3 <;>
        norm_num [he1_m, h2, h3, shShare, double2ColChargeSym, sort3Nat, double2ColChargeSorted]
    · simp only [hm1, ↓reduceIte, zero_div, add_zero]
      obtain ⟨e₁, e₂, e₃, hne12, hne13, hne23, hte⟩ := Finset.card_eq_three.mp (triEdges_card t)
      have hcard_sum : ∑ e ∈ triEdges t, shShare e = shShare e₁ + shShare e₂ + shShare e₃ := by
        rw [hte, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]; ring
      rw [hcard_sum,
        tripleWeight_eq double2ColChargeSym_sym12 double2ColChargeSym_sym23 _ hne12 hne13 hne23 hte]
      simp only [hcm_eq]
      have hm_rng : ∀ e ∈ triEdges t, undirEdgeMult G H e = 2 ∨ undirEdgeMult G H e = 3 := fun e het => by
        have h1 : 1 ≤ undirEdgeMult G H e := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, het⟩⟩
        have h3 := hcap e
        have hne1 : undirEdgeMult G H e ≠ 1 := fun h => hm1 ⟨e, het, h⟩
        omega
      rcases hm_rng e₁ (by rw [hte]; simp) with h1 | h1 <;>
      rcases hm_rng e₂ (by rw [hte]; simp) with h2 | h2 <;>
      rcases hm_rng e₃ (by rw [hte]; simp) with h3 | h3 <;>
        norm_num [h1, h2, h3, shShare, double2ColChargeSym, sort3Nat, double2ColChargeSorted]
  calc (tauUndir G H : ℚ)
      ≤ (∑ c₁ : V → Bool, ∑ c₂ : V → Bool,
          ((double2ColS2 G H c₁ c₂ ∪ double2ColERep G H c₁ c₂).card : ℚ)) / ((N * N : ℕ) : ℚ) := havgQ
    _ ≤ _ := div_le_div_of_nonneg_right (double2Col_sum_split hnb) (le_of_lt hN2_pos)
    _ = ∑ t ∈ H, tripleWeight double2ColChargeSym (colMult triEdges H) (triEdges t) := hfinal_sum

/-- **Theorem 1.5(2) — Exact 3-Regular `K₄`-Free Undirected Tuza (`19τ ≤ 40ν`):**
Whenever every active edge of `H` in a `K₄`-free graph `G` has exact triangle multiplicity `3`,
`19 * tauUndir G H ≤ 40 * nuUndir G H` (combining double-2-coloring `32τ ≤ 15|H|` with
`UndirectedFrontier.capThree_k4Free_packing_floor`). -/
theorem k4Free_exactThreeReg_tuza_40_19 {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)}
    (hreg : ∀ t ∈ H, ∀ e ∈ triEdges t, undirEdgeMult G H e = 3) :
    19 * tauUndir G H ≤ 40 * nuUndir G H := by
  have hcap : UndirMultCap G H 3 := fun e => by
    by_cases hex : ∃ t ∈ H, e ∈ triEdges t
    · obtain ⟨t, htH, het⟩ := hex; exact le_of_eq (hreg t htH e het)
    · push Not at hex
      have h0 : undirEdgeMult G H e = 0 := by
        rw [undirEdgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun t ht => hex t ht
      omega
  have hnb : HasNoBookRowUndir G H := fun t htH e₁ he1 _ _ _ hm1 => by
    have := hreg t htH e₁ he1; omega
  have hch := k4Free_cap3_double2Col_charge_bound hk4 hcap hnb
  have hsum_eq : ∑ t ∈ H, tripleWeight double2ColChargeSym (colMult triEdges H) (triEdges t) =
      (15 / 32 : ℚ) * (H.card : ℚ) := by
    have hterm : ∀ t ∈ H, tripleWeight double2ColChargeSym (colMult triEdges H) (triEdges t) =
        (15 / 32 : ℚ) := fun t htH => by
      obtain ⟨e₁, e₂, e₃, h12, h13, h23, hte⟩ := Finset.card_eq_three.mp (triEdges_card t)
      rw [tripleWeight_eq double2ColChargeSym_sym12 double2ColChargeSym_sym23 _ h12 h13 h23 hte]
      have h1 : colMult triEdges H e₁ = 3 := hreg t htH e₁ (by rw [hte]; simp)
      have h2 : colMult triEdges H e₂ = 3 := hreg t htH e₂ (by rw [hte]; simp)
      have h3 : colMult triEdges H e₃ = 3 := hreg t htH e₃ (by rw [hte]; simp)
      rw [h1, h2, h3]
      norm_num [double2ColChargeSym, sort3Nat, double2ColChargeSorted]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h32 : 32 * tauUndir G H ≤ 15 * H.card := by
    have hq : (32 : ℚ) * (tauUndir G H : ℚ) ≤ 15 * (H.card : ℚ) := by linarith
    exact_mod_cast hq
  have hpk := capThree_k4Free_packing_floor hk4 hcap
  omega

/-! ### Theorem 1.5(3) — LP-Optimal Packing Weight Table (`4976τ ≤ 10725ν`) -/

/-- Exact common denominator `64350` for Carbon #9's LP-optimal cap-3 packing weights. -/
def undirPackOptDenom : ℕ := 64350

/-- LP-optimal 10-profile cap-3 rational packing weight table (`PACK_WEIGHT_UNDIR_OPT`). -/
def undirPackOptSorted (a b c : ℕ) : ℚ :=
  match a, b, c with
  | 1, 1, 1 => 1
  | 1, 1, 2 => 1 / 2
  | 1, 1, 3 => 1 / 3
  | 1, 2, 2 => 2 / 5
  | 1, 2, 3 => 23 / 75
  | 1, 3, 3 => 259 / 975
  | 2, 2, 2 => 17 / 50
  | 2, 2, 3 => 7 / 25
  | 2, 3, 3 => 5287 / 21450
  | 3, 3, 3 => 311 / 1430
  | _, _, _ => 0

/-- Symmetric LP-optimal cap-3 packing weight `w*(a, b, c)`. -/
def undirPackOptSym (a b c : ℕ) : ℚ :=
  let p := sort3Nat a b c
  undirPackOptSorted p.1 p.2.1 p.2.2

private def undirPackOptIntSorted (a b c : ℕ) : ℕ :=
  match a, b, c with
  | 1, 1, 1 => 64350
  | 1, 1, 2 => 32175
  | 1, 1, 3 => 21450
  | 1, 2, 2 => 25740
  | 1, 2, 3 => 19734
  | 1, 3, 3 => 17094
  | 2, 2, 2 => 21879
  | 2, 2, 3 => 18018
  | 2, 3, 3 => 15861
  | 3, 3, 3 => 13995
  | _, _, _ => 0

private def undirPackOptInt (a b c : ℕ) : ℕ :=
  let p := sort3Nat a b c
  undirPackOptIntSorted p.1 p.2.1 p.2.2

private def undirPackOptGainInt (a b c : ℕ) : ℤ :=
  (undirPackOptInt (a - 1) b c : ℤ) - (undirPackOptInt a b c : ℤ)

private def undirPackOptNetLossInt (a b c : ℕ) : ℤ :=
  ((1 + (a - 1) + (b - 1) + (c - 1) : ℕ) : ℤ) * (undirPackOptInt a b c : ℤ)
    - (((a - 1) * ((b - 1) + (c - 1)) : ℕ) : ℤ) * undirPackOptGainInt a b c
    - (((b - 1) * ((a - 1) + (c - 1)) : ℕ) : ℤ) * undirPackOptGainInt b a c
    - (((c - 1) * ((a - 1) + (b - 1)) : ℕ) : ℤ) * undirPackOptGainInt c a b

private lemma undirPackOptSym_sym12 (a b c : ℕ) :
    undirPackOptSym a b c = undirPackOptSym b a c := by
  dsimp only [undirPackOptSym]; rw [sort3Nat_sym12]

private lemma undirPackOptSym_sym23 (a b c : ℕ) :
    undirPackOptSym a b c = undirPackOptSym a c b := by
  dsimp only [undirPackOptSym]; rw [sort3Nat_sym23]

private lemma undirPackOptSorted_eq_div (a b c : ℕ) :
    undirPackOptSorted a b c = (undirPackOptIntSorted a b c : ℚ) / (undirPackOptDenom : ℚ) := by
  rcases a with _ | _ | _ | _ | a <;>
  rcases b with _ | _ | _ | _ | b <;>
  rcases c with _ | _ | _ | _ | c <;>
  norm_num [undirPackOptSorted, undirPackOptIntSorted, undirPackOptDenom]

private lemma undirPackOptSym_eq_div (a b c : ℕ) :
    undirPackOptSym a b c = (undirPackOptInt a b c : ℚ) / (undirPackOptDenom : ℚ) :=
  undirPackOptSorted_eq_div _ _ _

private lemma undirPackOpt_mono_int :
    ∀ k : Fin 2, ∀ b₁ c₁ b₂ c₂ : Fin 3,
      (undirPackOptGainInt (k.1 + 2) (b₁.1 + 1) (c₁.1 + 1) -
        undirPackOptGainInt (k.1 + 2) (b₂.1 + 1) (c₂.1 + 1)) *
      (((b₂.1 + 1 + (c₂.1 + 1) : ℕ) : ℤ) - ((b₁.1 + 1 + (c₁.1 + 1) : ℕ) : ℤ)) ≥ 0 := by
  decide

private lemma undirPackOpt_super_int :
    ∀ a b c : Fin 3, ∀ da db dc : Fin 2,
      da.1 ≤ a.1 → db.1 ≤ b.1 → dc.1 ≤ c.1 →
      (undirPackOptInt (a.1 + 1) (b.1 + 1) (c.1 + 1) : ℤ) +
        (if da.1 == 1 then undirPackOptGainInt (a.1 + 1) (b.1 + 1) (c.1 + 1) else 0) +
        (if db.1 == 1 then undirPackOptGainInt (b.1 + 1) (a.1 + 1) (c.1 + 1) else 0) +
        (if dc.1 == 1 then undirPackOptGainInt (c.1 + 1) (a.1 + 1) (b.1 + 1) else 0) ≤
      (undirPackOptInt (a.1 + 1 - da.1) (b.1 + 1 - db.1) (c.1 + 1 - dc.1) : ℤ) := by
  decide

private lemma undirPackOpt_loss_int :
    ∀ a b c : Fin 3, undirPackOptNetLossInt (a.1 + 1) (b.1 + 1) (c.1 + 1) ≤ (undirPackOptDenom : ℤ) := by
  decide

private lemma coordGain_undirPackOptSym (a b c : ℕ) :
    coordGain undirPackOptSym a b c = (undirPackOptGainInt a b c : ℚ) / (undirPackOptDenom : ℚ) := by
  dsimp only [coordGain, undirPackOptGainInt]
  rw [undirPackOptSym_eq_div, undirPackOptSym_eq_div]; push_cast; ring

omit [Fintype V] in
/-- LP-optimal 10-profile cap-3 packing weight lower bound on all `K₄`-free graphs. -/
theorem capThree_k4Free_optTenProfile_packing_floor {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 3) :
    ∑ t ∈ H, tripleWeight undirPackOptSym (colMult triEdges H) (triEdges t) ≤ (nuUndir G H : ℚ) := by
  have hden : (0 : ℚ) < (undirPackOptDenom : ℚ) := by norm_num [undirPackOptDenom]
  have hmono : ∀ k b₁ c₁ b₂ c₂,
      2 ≤ k → k ≤ 3 → 1 ≤ b₁ → b₁ ≤ 3 → 1 ≤ c₁ → c₁ ≤ 3 →
      1 ≤ b₂ → b₂ ≤ 3 → 1 ≤ c₂ → c₂ ≤ 3 →
      (coordGain undirPackOptSym k b₁ c₁ - coordGain undirPackOptSym k b₂ c₂) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) ≥ 0 := by
    intro k b₁ c₁ b₂ c₂ hk2 hk3 hb1 hb1' hc1 hc1' hb2 hb2' hc2 hc2'
    have hi := undirPackOpt_mono_int ⟨k - 2, by omega⟩ ⟨b₁ - 1, by omega⟩ ⟨c₁ - 1, by omega⟩
      ⟨b₂ - 1, by omega⟩ ⟨c₂ - 1, by omega⟩
    have hq : (0 : ℚ) ≤
        ((undirPackOptGainInt k b₁ c₁ - undirPackOptGainInt k b₂ c₂ : ℤ) : ℚ) *
          (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) := by
      have hi' : (0 : ℤ) ≤ (undirPackOptGainInt k b₁ c₁ - undirPackOptGainInt k b₂ c₂) *
          (((b₂ + c₂ : ℕ) : ℤ) - ((b₁ + c₁ : ℕ) : ℤ)) := by
        simpa [show k - 2 + 2 = k by omega, show b₁ - 1 + 1 = b₁ by omega,
          show c₁ - 1 + 1 = c₁ by omega, show b₂ - 1 + 1 = b₂ by omega,
          show c₂ - 1 + 1 = c₂ by omega] using hi
      exact_mod_cast hi'
    rw [coordGain_undirPackOptSym, coordGain_undirPackOptSym]
    have halg :
        ((undirPackOptGainInt k b₁ c₁ : ℚ) / (undirPackOptDenom : ℚ) -
          (undirPackOptGainInt k b₂ c₂ : ℚ) / (undirPackOptDenom : ℚ)) *
          (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) =
        (((undirPackOptGainInt k b₁ c₁ - undirPackOptGainInt k b₂ c₂ : ℤ) : ℚ) *
          (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ))) / (undirPackOptDenom : ℚ) := by
      push_cast; ring
    rw [ge_iff_le, halg]; exact div_nonneg hq (le_of_lt hden)
  have hsuper : ∀ a b c a' b' c',
      1 ≤ a' → a' ≤ a → a ≤ 3 → a - a' ≤ 1 →
      1 ≤ b' → b' ≤ b → b ≤ 3 → b - b' ≤ 1 →
      1 ≤ c' → c' ≤ c → c ≤ 3 → c - c' ≤ 1 →
      undirPackOptSym a b c +
        (if a' < a then coordGain undirPackOptSym a b c else 0) +
        (if b' < b then coordGain undirPackOptSym b a c else 0) +
        (if c' < c then coordGain undirPackOptSym c a b else 0) ≤ undirPackOptSym a' b' c' := by
    intro a b c a' b' c' ha1 haa ha3 had hb1 hbb hb3 hbd hc1 hcc hc3 hcd
    have hi := undirPackOpt_super_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
      ⟨a - a', by omega⟩ ⟨b - b', by omega⟩ ⟨c - c', by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have hi' : (undirPackOptInt a b c : ℤ) +
        (if a' < a then undirPackOptGainInt a b c else 0) +
        (if b' < b then undirPackOptGainInt b a c else 0) +
        (if c' < c then undirPackOptGainInt c a b else 0) ≤ (undirPackOptInt a' b' c' : ℤ) := by
      simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, show c - 1 + 1 = c by omega,
        show a - (a - a') = a' by omega, show b - (b - b') = b' by omega,
        show c - (c - c') = c' by omega, beq_iff_eq,
        show (a - a' = 1) ↔ (a' < a) by omega,
        show (b - b' = 1) ↔ (b' < b) by omega,
        show (c - c' = 1) ↔ (c' < c) by omega] using hi
    have hq : ((undirPackOptInt a b c : ℤ) : ℚ) +
        (if a' < a then (undirPackOptGainInt a b c : ℚ) else 0) +
        (if b' < b then (undirPackOptGainInt b a c : ℚ) else 0) +
        (if c' < c then (undirPackOptGainInt c a b : ℚ) else 0) ≤ ((undirPackOptInt a' b' c' : ℤ) : ℚ) := by
      have hq0 : (((undirPackOptInt a b c : ℤ) +
          (if a' < a then undirPackOptGainInt a b c else 0) +
          (if b' < b then undirPackOptGainInt b a c else 0) +
          (if c' < c then undirPackOptGainInt c a b else 0) : ℤ) : ℚ) ≤
          ((undirPackOptInt a' b' c' : ℤ) : ℚ) := by exact_mod_cast hi'
      simpa [apply_ite (Int.cast (R := ℚ))] using hq0
    rw [undirPackOptSym_eq_div, undirPackOptSym_eq_div,
      coordGain_undirPackOptSym, coordGain_undirPackOptSym, coordGain_undirPackOptSym]
    have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
    have hrew :
        (((undirPackOptInt a b c : ℤ) : ℚ) +
          (if a' < a then (undirPackOptGainInt a b c : ℚ) else 0) +
          (if b' < b then (undirPackOptGainInt b a c : ℚ) else 0) +
          (if c' < c then (undirPackOptGainInt c a b : ℚ) else 0)) / (undirPackOptDenom : ℚ) =
        (undirPackOptInt a b c : ℚ) / (undirPackOptDenom : ℚ) +
          (if a' < a then (undirPackOptGainInt a b c : ℚ) / (undirPackOptDenom : ℚ) else 0) +
          (if b' < b then (undirPackOptGainInt b a c : ℚ) / (undirPackOptDenom : ℚ) else 0) +
          (if c' < c then (undirPackOptGainInt c a b : ℚ) / (undirPackOptDenom : ℚ) else 0) := by
      split_ifs <;> push_cast <;> ring
    rw [hrew] at hdiv; simpa using hdiv
  have hloss : ∀ a b c, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ c → c ≤ 3 →
      netLoss undirPackOptSym a b c ≤ 1 := by
    intro a b c ha1 ha3 hb1 hb3 hc1 hc3
    have hi := undirPackOpt_loss_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    have hi' : undirPackOptNetLossInt a b c ≤ (undirPackOptDenom : ℤ) := by
      simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
        show c - 1 + 1 = c by omega] using hi
    have hq : (undirPackOptNetLossInt a b c : ℚ) ≤ (undirPackOptDenom : ℚ) := by exact_mod_cast hi'
    have hnet : netLoss undirPackOptSym a b c =
        (undirPackOptNetLossInt a b c : ℚ) / (undirPackOptDenom : ℚ) := by
      dsimp only [netLoss, undirPackOptNetLossInt]
      rw [undirPackOptSym_eq_div, coordGain_undirPackOptSym, coordGain_undirPackOptSym,
        coordGain_undirPackOptSym]; push_cast; ring
    rw [hnet, div_le_one hden]; exact hq
  obtain ⟨P, hPpack, hPbound⟩ := linearTriple_neighborhood_weight_bound
    triEdges H (fun t _ => triEdges_card t) (fun t₁ _ t₂ _ hne => card_inter_triEdges_le_one hne)
    (fun e => hcap e)
    (fun t₁ _ t₂ _ t₃ _ h12 h13 h23 e₁₂ e₁₃ e₂₃ he1 he2 he3 h1 h2 h3 h4 h5 h6 =>
      k4Free_no_incidence_six_cycle hk4 h12 h13 h23 he1 he2 he3 h1 h2 h3 h4 h5 h6)
    undirPackOptSym undirPackOptSym_sym12 undirPackOptSym_sym23 hmono hsuper hloss
  exact hPbound.trans (by exact_mod_cast card_le_nuUndir (G := G) (H := H) (P := P) hPpack)

private lemma double2ColCharge_le_10725_4976_opt (a b c : ℕ)
    (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) (hc1 : 1 ≤ c) (hc3 : c ≤ 3)
    (hnb : ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ c = 1) ∧ ¬ (b = 1 ∧ c = 1)) :
    4976 * double2ColChargeSym a b c ≤ 10725 * undirPackOptSym a b c := by
  have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hc : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  all_goals first
    | omega
    | norm_num [double2ColChargeSym, double2ColChargeSorted, sort3Nat,
        undirPackOptSym, undirPackOptSorted]

/-- **Theorem 1.5(3) — LP-Optimal Unconditional Cap-3 `K₄`-Free Tuza (`4976τ ≤ 10725ν`):**
Sharpening `41 / 19 ≈ 2.15789` to `10725 / 4976 ≈ 2.15535` via LP-optimal neighborhood-deletion
packing weights on EVERY finite `K₄`-free graph and EVERY cap-3 subfamily `H`. -/
theorem k4Free_cap3_unconditional_tuza_10725_4976 {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 3) :
    4976 * tauUndir G H ≤ 10725 * nuUndir G H := by
  have hmain : ∀ (n : ℕ) (H : Finset (UndirTri G)), H.card = n → UndirMultCap G H 3 →
      4976 * tauUndir G H ≤ 10725 * nuUndir G H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hcard hcapH
      by_cases hnb : HasNoBookRowUndir G H
      · have hch := k4Free_cap3_double2Col_charge_bound hk4 hcapH hnb
        have hpk := capThree_k4Free_optTenProfile_packing_floor hk4 hcapH
        have hpt : ∑ t ∈ H, (4976 : ℚ) * tripleWeight double2ColChargeSym (colMult triEdges H) (triEdges t) ≤
            ∑ t ∈ H, (10725 : ℚ) * tripleWeight undirPackOptSym (colMult triEdges H) (triEdges t) := by
          refine Finset.sum_le_sum fun t htH => ?_
          obtain ⟨e₁, e₂, e₃, h12, h13, h23, hte⟩ := Finset.card_eq_three.mp (triEdges_card t)
          rw [tripleWeight_eq double2ColChargeSym_sym12 double2ColChargeSym_sym23 _ h12 h13 h23 hte,
            tripleWeight_eq undirPackOptSym_sym12 undirPackOptSym_sym23 _ h12 h13 h23 hte]
          have hmb : ∀ e ∈ triEdges t, 1 ≤ undirEdgeMult G H e ∧ undirEdgeMult G H e ≤ 3 := fun e he =>
            ⟨Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, he⟩⟩, hcapH e⟩
          have hb1 := hmb e₁ (by rw [hte]; simp)
          have hb2 := hmb e₂ (by rw [hte]; simp)
          have hb3 := hmb e₃ (by rw [hte]; simp)
          exact double2ColCharge_le_10725_4976_opt _ _ _ hb1.1 hb1.2 hb2.1 hb2.2 hb3.1 hb3.2
            ⟨fun ⟨h1, h2⟩ => hnb t htH e₁ (by rw [hte]; simp) e₂ (by rw [hte]; simp) h12 h1 h2,
             fun ⟨h1, h3⟩ => hnb t htH e₁ (by rw [hte]; simp) e₃ (by rw [hte]; simp) h13 h1 h3,
             fun ⟨h2, h3⟩ => hnb t htH e₂ (by rw [hte]; simp) e₃ (by rw [hte]; simp) h23 h2 h3⟩
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hpt
        have hq : (4976 : ℚ) * (tauUndir G H : ℚ) ≤ (10725 : ℚ) * (nuUndir G H : ℚ) := by linarith
        exact_mod_cast hq
      · simp only [HasNoBookRowUndir, not_forall, not_not] at hnb
        obtain ⟨t₀, ht₀, e₁, he1t, e₂, he2t, h12, hm1, hm2⟩ := hnb
        have hcard1 : (((triEdges t₀).erase e₁).erase e₂).card = 1 := by
          have h1 := Finset.card_erase_add_one he1t
          have he2' : e₂ ∈ (triEdges t₀).erase e₁ := Finset.mem_erase.mpr ⟨h12.symm, he2t⟩
          have h2 := Finset.card_erase_add_one he2'
          have h3 := triEdges_card t₀; omega
        obtain ⟨e₃, he3_eq⟩ := Finset.card_eq_one.mp hcard1
        have he3_m : e₃ ∈ ((triEdges t₀).erase e₁).erase e₂ := he3_eq ▸ Finset.mem_singleton_self e₃
        have h32 : e₃ ≠ e₂ := (Finset.mem_erase.mp he3_m).1
        have h31 : e₃ ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he3_m).2).1
        have he3t : e₃ ∈ triEdges t₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp he3_m).2).2
        have ht₀e : triEdges t₀ = {e₁, e₂, e₃} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [triEdges_card t₀, Finset.card_insert_of_notMem (by simp [h12, h31.symm]),
              Finset.card_pair h32.symm]
        let H' := H.filter fun t => e₃ ∉ triEdges t
        have hlt : H'.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩)
          have hmem : t₀ ∈ H' := heq ▸ ht₀
          exact (Finset.mem_filter.mp hmem).2 he3t
        have hcap' : UndirMultCap G H' 3 := fun e =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hcapH e)
        exact undir_book_peel_preserves_ratio (by omega : 4976 ≤ 10725) ht₀ ht₀e hm1 hm2
          (ih H'.card hlt H' rfl hcap')
  exact hmain H.card H rfl hcap

/-- **Theorem 1.5(1) — Unconditional Cap-3 `K₄`-Free Hereditary Undirected Tuza (`19τ ≤ 41ν`):**
For EVERY finite `K₄`-free simple graph `G` (zero degeneracy or treewidth assumption!) and EVERY
cap-3 triangle subfamily `H`, `19 * tauUndir G H ≤ 41 * nuUndir G H` (strictly beating the
`11 / 5` Petersen single-vertex link-peeling barrier). -/
theorem k4Free_cap3_unconditional_tuza_41_19 {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 3) :
    19 * tauUndir G H ≤ 41 * nuUndir G H := by
  have h := k4Free_cap3_unconditional_tuza_10725_4976 hk4 hcap
  omega

end TheoremOneFiveCapThree

/-! ## Section 2: Theorem 1.3 — Universal Subfamily Krivelevich & Heavy-Free `< 1/2` Bound -/

section TheoremOneThreeKrivelevich

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma tauStarUndir_le_of_isFracCover {G : SimpleGraph V} {H : Finset (UndirTri G)}
    {x : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ}
    (hx : IsFracCover (undirSelMatrix G H) (fun _ => 1) x) :
    tauStarUndir G H ≤ ∑ e : {e : Sym2 V // e ∈ G.edgeFinset}, x e := by
  have hbdd : BddBelow {v : ℝ | ∃ x' : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ,
      IsFracCover (undirSelMatrix G H) (fun _ => 1) x' ∧
      ∑ e : {e : Sym2 V // e ∈ G.edgeFinset}, ((1 : ℕ) : ℝ) * x' e = v} :=
    ⟨0, by rintro _ ⟨x', hx', rfl⟩; exact Finset.sum_nonneg fun e _ => by simpa using hx'.1 e⟩
  dsimp only [tauStarUndir, tauStar]
  simpa using csInf_le hbdd ⟨x, hx, rfl⟩

lemma tauStarUndir_nonneg (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    0 ≤ tauStarUndir G H := by
  obtain ⟨x, _, hx_cov, _, hx_eq, _, _⟩ := exists_opt_fracCover_and_packing
    (undirSelMatrix G H) (undirSelMatrix_zero_one G H) (undirSelMatrix_row_nonempty G H)
    (fun _ => 1) (fun _ => 1)
  have hnn : 0 ≤ ∑ e, ((1 : ℕ) : ℝ) * x e := Finset.sum_nonneg fun e _ => by simpa using hx_cov.1 e
  dsimp only [tauStarUndir]
  rw [← hx_eq]
  exact hnn

/-- Complementary slackness for optimal undirected primal-dual LP solutions. -/
lemma undir_complementary_slackness {G : SimpleGraph V} {H : Finset (UndirTri G)}
    {x : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ}
    {y : {t : UndirTri G // t ∈ H} → ℝ}
    (hx : IsFracCover (undirSelMatrix G H) (fun _ => 1) x)
    (hy : IsFracPacking (undirSelMatrix G H) (fun _ => 1) y)
    (heq : ∑ e, x e = ∑ t, y t)
    {e₀ : {e : Sym2 V // e ∈ G.edgeFinset}} (hpos : 0 < x e₀) :
    ∑ t : {t : UndirTri G // t ∈ H}, (undirSelMatrix G H t e₀ : ℝ) * y t = 1 := by
  have hterm_nn : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
      0 ≤ x e * (1 - ∑ t, (undirSelMatrix G H t e : ℝ) * y t) := fun e =>
    mul_nonneg (hx.1 e) (sub_nonneg.mpr (by simpa using hy.2 e))
  have hsum_le : ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
      x e * (1 - ∑ t, (undirSelMatrix G H t e : ℝ) * y t) ≤ 0 := by
    have hrew : ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
        x e * (1 - ∑ t, (undirSelMatrix G H t e : ℝ) * y t) =
        (∑ e, x e) - ∑ t, y t * (∑ e, (undirSelMatrix G H t e : ℝ) * x e) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      exact Finset.sum_congr rfl fun e _ => by ring
    have hrow : ∑ t : {t : UndirTri G // t ∈ H}, y t ≤
        ∑ t : {t : UndirTri G // t ∈ H}, y t * (∑ e, (undirSelMatrix G H t e : ℝ) * x e) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have h1 : (1 : ℝ) ≤ ∑ e, (undirSelMatrix G H t e : ℝ) * x e := by simpa using hx.2 t
      nlinarith [hy.1 t]
    linarith
  have hzero : x e₀ * (1 - ∑ t, (undirSelMatrix G H t e₀ : ℝ) * y t) = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun e _ => hterm_nn e) (Finset.mem_univ e₀)).trans hsum_le)
      (hterm_nn e₀)
  rcases mul_eq_zero.mp hzero with h0 | h1
  · linarith
  · linarith

/-- Heavy-free (`∀ e, x e < 1 / 2`) optimal fractional covers round with ratio `3 / 2`. -/
lemma two_tau_le_three_tauStar_of_heavyFree (G : SimpleGraph V) (H : Finset (UndirTri G))
    (x : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ)
    (hx_cov : IsFracCover (undirSelMatrix G H) (fun _ => 1) x)
    (hx_opt : ∑ e, x e = tauStarUndir G H)
    (hlight : ∀ e, x e < 1 / 2) :
    2 * (tauUndir G H : ℝ) ≤ 3 * tauStarUndir G H := by
  obtain ⟨_, y, _, hy_pak, _, hy_eq, hdual⟩ := exists_opt_fracCover_and_packing
    (undirSelMatrix G H) (undirSelMatrix_zero_one G H) (undirSelMatrix_row_nonempty G H)
    (fun _ => 1) (fun _ => 1)
  have hy_sum : ∑ t : {t : UndirTri G // t ∈ H}, y t = tauStarUndir G H := by
    have h1 : ∑ t, ((1 : ℕ) : ℝ) * y t = nuStarUndir G H := hy_eq
    simp only [Nat.cast_one, one_mul] at h1
    exact h1.trans (tauStarUndir_eq_nuStarUndir G H).symm
  let E_pos : Finset {e : Sym2 V // e ∈ G.edgeFinset} := Finset.univ.filter fun e => 0 < x e
  -- Every triangle `t ∈ H` has ALL THREE of its edges inside `E_pos`!
  have hall_pos : ∀ (t : UndirTri G), t ∈ H →
      ∀ e ∈ triEdges t, ∀ heG : e ∈ G.edgeFinset, (⟨e, heG⟩ : {e // e ∈ G.edgeFinset}) ∈ E_pos := by
    intro t htH e₀ he0t he0G
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hle
    have hx0 : x ⟨e₀, he0G⟩ = 0 := le_antisymm (not_lt.mp hle) (hx_cov.1 _)
    have hrow : (1 : ℝ) ≤ ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
        (undirSelMatrix G H ⟨t, htH⟩ e : ℝ) * x e := by simpa using hx_cov.2 ⟨t, htH⟩
    let S_t : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
      Finset.univ.filter fun e => e.1 ∈ triEdges t ∧ e.1 ≠ e₀
    have hsum_eq : ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
        (undirSelMatrix G H ⟨t, htH⟩ e : ℝ) * x e = ∑ e ∈ S_t, x e := by
      rw [← Finset.sum_subset (Finset.subset_univ S_t)]
      · refine Finset.sum_congr rfl fun e he => ?_
        have hm := (Finset.mem_filter.mp he).2.1
        simp [undirSelMatrix, hm]
      · intro e _ hnot
        by_cases hm : e.1 ∈ triEdges t
        · have heq : e.1 = e₀ := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hne⟩)
          have hsub : e = ⟨e₀, he0G⟩ := Subtype.ext heq
          rw [hsub, hx0, mul_zero]
        · simp [undirSelMatrix, hm]
    have hSt_card : S_t.card ≤ 2 := by
      have hcard_eq : S_t.card = ((triEdges t).erase e₀).card :=
        Finset.card_bij (fun e _ => e.1)
          (fun e he => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp he).2.2, (Finset.mem_filter.mp he).2.1⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun f hf => ⟨⟨f, triEdges_subset_edgeFinset t (Finset.mem_erase.mp hf).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hf).2, (Finset.mem_erase.mp hf).1⟩, rfl⟩)
      rw [hcard_eq, Finset.card_erase_of_mem he0t, triEdges_card t]
    have hlt1 : ∑ e ∈ S_t, x e < 1 := by
      by_cases hSne : S_t.Nonempty
      · calc ∑ e ∈ S_t, x e < ∑ _e ∈ S_t, (1 / 2 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hSne fun e _ => hlight e
          _ = (S_t.card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (1 / 2 : ℝ) := by
              have : (S_t.card : ℝ) ≤ 2 := by exact_mod_cast hSt_card
              linarith
          _ = 1 := by norm_num
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]; norm_num
    linarith
  -- By complementary slackness, `|E_pos| ≤ 3 * tauStarUndir G H`!
  have hEpos_le : (E_pos.card : ℝ) ≤ 3 * tauStarUndir G H := by
    have h1 : (E_pos.card : ℝ) = ∑ e ∈ E_pos,
        ∑ t : {t : UndirTri G // t ∈ H}, (undirSelMatrix G H t e : ℝ) * y t := by
      have hterm : ∀ e ∈ E_pos, ∑ t : {t : UndirTri G // t ∈ H},
          (undirSelMatrix G H t e : ℝ) * y t = 1 := fun e he =>
        undir_complementary_slackness hx_cov hy_pak (hx_opt.trans hy_sum.symm)
          (Finset.mem_filter.mp he).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Finset.sum_comm]
    calc ∑ t : {t : UndirTri G // t ∈ H}, ∑ e ∈ E_pos, (undirSelMatrix G H t e : ℝ) * y t
        = ∑ t : {t : UndirTri G // t ∈ H},
            (∑ e ∈ E_pos, (undirSelMatrix G H t e : ℝ)) * y t :=
          Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ t : {t : UndirTri G // t ∈ H}, 3 * y t := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (hy_pak.1 t)
          have hcnt : (E_pos.filter fun e => e.1 ∈ triEdges t.1).card ≤ 3 := by
            calc (E_pos.filter fun e => e.1 ∈ triEdges t.1).card
                ≤ (triEdges t.1).card := Finset.card_le_card_of_injOn Subtype.val
                    (fun e he => (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
                    (fun _ _ _ _ h => Subtype.ext h)
              _ = 3 := triEdges_card t.1
          have hsum_f : ∑ e ∈ E_pos, (undirSelMatrix G H t e : ℝ) =
              ((E_pos.filter fun e => e.1 ∈ triEdges t.1).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            dsimp only [undirSelMatrix]; split_ifs <;> simp
          rw [hsum_f]; exact_mod_cast hcnt
      _ = 3 * tauStarUndir G H := by rw [← Finset.mul_sum, hy_sum]
  -- Random vertex 2-coloring on `E_pos` gives `2 * tauUndir G H ≤ E_pos.card`!
  let E_pos_e : Finset (Sym2 V) := E_pos.image Subtype.val
  have hEpose_card : E_pos_e.card = E_pos.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  let C (c : V → Bool) : Finset (Sym2 V) :=
    E_pos_e.filter fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y
  have hcov : ∀ c : V → Bool, IsUndirTriCover G H (C c) := by
    intro c
    refine ⟨fun e he => ?_, fun t htH => ?_⟩
    · obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
      exact e'.2
    · obtain ⟨a, b, d, hab, had, hbd, ht_eq⟩ := Finset.card_eq_three.mp t.2.1
      have hte := triEdges_eq_of_verts hab had hbd ht_eq
      have hor : c a = c b ∨ c b = c d ∨ c a = c d := by
        cases ha : c a <;> cases hb : c b <;> cases hd : c d <;> simp
      have hmk : ∀ u v : V, s(u, v) ∈ triEdges t → c u = c v → s(u, v) ∈ C c := fun u v huv heq => by
        have hG := triEdges_subset_edgeFinset t huv
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨⟨s(u, v), hG⟩, hall_pos t htH s(u, v) huv hG, rfl⟩,
           fun x hx y hy => ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [heq]
      rcases hor with h | h | h
      · exact ⟨s(a, b), hmk a b (by rw [hte]; simp) h, by rw [hte]; simp⟩
      · exact ⟨s(b, d), hmk b d (by rw [hte]; simp) h, by rw [hte]; simp⟩
      · exact ⟨s(a, d), hmk a d (by rw [hte]; simp) h, by rw [hte]; simp⟩
  have havg := tauUndir_mul_two_pow_le_sum G H C hcov
  have hsum_C : 2 * ∑ c : V → Bool, (C c).card = E_pos_e.card * 2 ^ Fintype.card V := by
    have h1 : ∑ c : V → Bool, (C c).card =
        ∑ e ∈ E_pos_e, (Finset.univ.filter fun c : V → Bool => ∀ x ∈ e, ∀ y ∈ e, c x = c y).card := by
      simp_rw [C, Finset.card_filter]; rw [Finset.sum_comm]
    rw [h1, Finset.mul_sum]
    have hterm : ∀ e ∈ E_pos_e,
        2 * (Finset.univ.filter fun c : V → Bool => ∀ x ∈ e, ∀ y ∈ e, c x = c y).card =
        2 ^ Fintype.card V := by
      intro e he
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
      rcases e' with ⟨e₀, he₀G⟩
      induction e₀ using Sym2.ind with | h u v =>
      have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₀G)
      have hfilt : (Finset.univ.filter fun c : V → Bool =>
            ∀ x ∈ s(u, v), ∀ y ∈ s(u, v), c x = c y) =
          (Finset.univ.filter fun c : V → Bool => c u = c v) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hf; exact hf u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v)
        · intro heq x hx y hy
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [heq]
      rw [hfilt]; exact card_boolFn_eq_pair huv
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have h2tau : 2 * tauUndir G H ≤ E_pos.card := by
    have hpos : 0 < 2 ^ Fintype.card V := by positivity
    have hmul : (2 * tauUndir G H) * 2 ^ Fintype.card V ≤ E_pos.card * 2 ^ Fintype.card V := by
      rw [← hEpose_card, ← hsum_C, mul_assoc]
      exact Nat.mul_le_mul_left 2 havg
    exact Nat.le_of_mul_le_mul_right hmul hpos
  have h2tauR : 2 * (tauUndir G H : ℝ) ≤ (E_pos.card : ℝ) := by exact_mod_cast h2tau
  linarith

/-- **Theorem 1.3(1) — Universal Subfamily Krivelevich Rounding (`τ(H) ≤ 2 τ*(H)`):**
For EVERY finite simple graph `G` and EVERY triangle subfamily `H`,
`(tauUndir G H : ℝ) ≤ 2 * tauStarUndir G H`. -/
theorem undir_subfamily_krivelevich_two_tauStar (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    (tauUndir G H : ℝ) ≤ 2 * tauStarUndir G H := by
  have hmain : ∀ (n : ℕ) (H : Finset (UndirTri G)), H.card = n →
      (tauUndir G H : ℝ) ≤ 2 * tauStarUndir G H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hcard
      by_cases hH : H = ∅
      · subst hH; rw [tauUndir_empty, Nat.cast_zero]
        linarith [tauStarUndir_nonneg G ∅]
      · obtain ⟨x, _, hx_cov, _, hx_eq, _, _⟩ := exists_opt_fracCover_and_packing
          (undirSelMatrix G H) (undirSelMatrix_zero_one G H) (undirSelMatrix_row_nonempty G H)
          (fun _ => 1) (fun _ => 1)
        have hx_opt : ∑ e, x e = tauStarUndir G H := by
          simpa [tauStarUndir] using hx_eq
        by_cases hheavy : ∃ e₀ : {e : Sym2 V // e ∈ G.edgeFinset}, (1 / 2 : ℝ) ≤ x e₀
        · obtain ⟨e₀, he₀⟩ := hheavy
          -- `e₀` MUST hit at least one triangle of `H` (otherwise zeroing `x e₀` lowers objective!).
          have hhit : ∃ t ∈ H, e₀.1 ∈ triEdges t := by
            by_contra hno
            push Not at hno
            let x' : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ := fun e => if e = e₀ then 0 else x e
            have hx'_cov : IsFracCover (undirSelMatrix G H) (fun _ => 1) x' := by
              refine ⟨fun e => by dsimp only [x']; split_ifs; exact le_rfl; exact hx_cov.1 e, fun t => ?_⟩
              have hsum : ∑ e, (undirSelMatrix G H t e : ℝ) * x' e =
                  ∑ e, (undirSelMatrix G H t e : ℝ) * x e := by
                refine Finset.sum_congr rfl fun e _ => ?_
                dsimp only [x']; split_ifs with h
                · subst h; simp [undirSelMatrix, hno t.1 t.2]
                · rfl
              rw [hsum]; exact hx_cov.2 t
            have hle := tauStarUndir_le_of_isFracCover hx'_cov
            have hdiff : ∑ e, x' e = (∑ e, x e) - x e₀ := by
              have h1 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ e₀)
              have h2 := Finset.add_sum_erase Finset.univ x' (Finset.mem_univ e₀)
              have h3 : ∑ e ∈ Finset.univ.erase e₀, x' e = ∑ e ∈ Finset.univ.erase e₀, x e :=
                Finset.sum_congr rfl fun e he => by simp [x', (Finset.mem_erase.mp he).1]
              have hx'0 : x' e₀ = 0 := by simp [x']
              linarith
            linarith
          let H' := H.filter fun t => e₀.1 ∉ triEdges t
          have hlt : H'.card < n := by
            rw [← hcard]
            obtain ⟨t₀, ht₀, he0t⟩ := hhit
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩)
            have hmem : t₀ ∈ H' := heq ▸ ht₀
            exact (Finset.mem_filter.mp hmem).2 he0t
          -- `tauUndir G H ≤ 1 + tauUndir G H'`
          have htau_step : tauUndir G H ≤ 1 + tauUndir G H' := by
            obtain ⟨C', hC', hC'c⟩ := exists_min_undirTriCover G H'
            have hcov : IsUndirTriCover G H (insert e₀.1 C') := by
              refine ⟨Finset.insert_subset e₀.2 hC'.1, fun t htH => ?_⟩
              by_cases hm : e₀.1 ∈ triEdges t
              · exact ⟨e₀.1, Finset.mem_insert_self _ _, hm⟩
              · obtain ⟨e, heC', het⟩ := hC'.2 t (Finset.mem_filter.mpr ⟨htH, hm⟩)
                exact ⟨e, Finset.mem_insert_of_mem heC', het⟩
            calc tauUndir G H ≤ (insert e₀.1 C').card := tauUndir_le_card hcov
              _ ≤ 1 + C'.card := by have := Finset.card_insert_le e₀.1 C'; omega
              _ = 1 + tauUndir G H' := by rw [hC'c]
          -- `tauStarUndir G H' ≤ tauStarUndir G H - x e₀`
          let x' : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ := fun e => if e = e₀ then 0 else x e
          have hx'_cov : IsFracCover (undirSelMatrix G H') (fun _ => 1) x' := by
            refine ⟨fun e => by dsimp only [x']; split_ifs; exact le_rfl; exact hx_cov.1 e, fun t => ?_⟩
            have htH : t.1 ∈ H := (Finset.mem_filter.mp t.2).1
            have hnot : e₀.1 ∉ triEdges t.1 := (Finset.mem_filter.mp t.2).2
            have hsum : ∑ e, (undirSelMatrix G H' t e : ℝ) * x' e =
                ∑ e, (undirSelMatrix G H ⟨t.1, htH⟩ e : ℝ) * x e := by
              refine Finset.sum_congr rfl fun e _ => ?_
              dsimp only [x']; split_ifs with h
              · subst h; simp [undirSelMatrix, hnot]
              · rfl
            rw [hsum]; exact hx_cov.2 ⟨t.1, htH⟩
          have hstar_step : tauStarUndir G H' ≤ tauStarUndir G H - x e₀ := by
            have hle := tauStarUndir_le_of_isFracCover hx'_cov
            have h1 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ e₀)
            have h2 := Finset.add_sum_erase Finset.univ x' (Finset.mem_univ e₀)
            have h3 : ∑ e ∈ Finset.univ.erase e₀, x' e = ∑ e ∈ Finset.univ.erase e₀, x e :=
              Finset.sum_congr rfl fun e he => by simp [x', (Finset.mem_erase.mp he).1]
            have hx'0 : x' e₀ = 0 := by simp [x']
            linarith
          have hih := ih H'.card hlt H' rfl
          have htauR : (tauUndir G H : ℝ) ≤ 1 + (tauUndir G H' : ℝ) := by exact_mod_cast htau_step
          linarith
        · push Not at hheavy
          have h32 := two_tau_le_three_tauStar_of_heavyFree G H x hx_cov hx_opt hheavy
          linarith [tauStarUndir_nonneg G H]
  exact hmain H.card H rfl

/-- **Theorem 1.3(2) — Heavy-Free (`< 1 / 2`) `K₄`-Free Tuza Bound:**
Whenever a subfamily `H` of a `K₄`-free simple graph `G` possesses an optimal fractional cover `x`
with `∀ e, x e < 1 / 2`:
1. `2 * tauUndir G H ≤ 3 * tauStarUndir G H`;
2. `2 * tauUndir G H ≤ 5 * nuUndir G H`;
3. If `UndirMultCap G H 3`, `14 * tauUndir G H ≤ 33 * nuUndir G H`. -/
theorem k4Free_heavyFree_two_tau_le_five_nu {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    (H : Finset (UndirTri G))
    (x : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ)
    (hx_cov : IsFracCover (undirSelMatrix G H) (fun _ => 1) x)
    (hx_opt : ∑ e, x e = tauStarUndir G H)
    (hlight : ∀ e, x e < 1 / 2) :
    2 * (tauUndir G H : ℝ) ≤ 3 * tauStarUndir G H ∧
    2 * tauUndir G H ≤ 5 * nuUndir G H ∧
    (UndirMultCap G H 3 → 14 * tauUndir G H ≤ 33 * nuUndir G H) := by
  have h32 := two_tau_le_three_tauStar_of_heavyFree G H x hx_cov hx_opt hlight
  obtain ⟨hdual, h53⟩ := k4Free_undir_frac_five_thirds hk4 H
  have h52 : 2 * tauUndir G H ≤ 5 * nuUndir G H := by
    have hR : 2 * (tauUndir G H : ℝ) ≤ 5 * (nuUndir G H : ℝ) := by linarith
    exact_mod_cast hR
  refine ⟨h32, h52, fun hcap => ?_⟩
  have h117 := k4Free_undir_frac_capThree hk4 hcap
  have hR : 14 * (tauUndir G H : ℝ) ≤ 33 * (nuUndir G H : ℝ) := by linarith
  exact_mod_cast hR

end TheoremOneThreeKrivelevich

/-! ## Section 3: Theorem 1.1a — Strict 2-Colorable `K₄`-Free Subfamilies (`16τ ≤ 41ν`) -/

section TheoremOneOneAStrictTwoColorable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A triangle subfamily `H` is strict 2-colorable if there exists a 2-coloring of edges into
blue (`true`) and red (`false`) such that every triangle in `H` has exactly two blue edges
(and one red edge). -/
def IsStrictTwoColorable (G : SimpleGraph V) (H : Finset (UndirTri G)) : Prop :=
  ∃ blue : Sym2 V → Bool, ∀ t ∈ H, ((triEdges t).filter fun e => blue e = true).card = 2

/-- **Theorem 1.1a(1) — Exact `3ν₀ - 2ν₁` Exchange Cover `C_II`:**
On a `K₄`-free graph, for any strict 2-colorable subfamily `H` with maximum packing `M`
(`|M| = ν₀`), letting `B_M` be the blue edges of `M` and `H₁ := {t ∈ H | Disjoint (triEdges t) B_M}`
(`ν₁ = ν(H₁)`), we have `ν₁ ≤ ν₀` and `tauUndir G H ≤ 3 * ν₀ - 2 * ν₁`. -/
lemma k4Free_strictTwoColorable_cover_II {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} {blue : Sym2 V → Bool}
    (hcol : ∀ t ∈ H, ((triEdges t).filter fun e => blue e = true).card = 2)
    {M : Finset (UndirTri G)} (hM : IsUndirTriPacking G H M) (hMmax : M.card = nuUndir G H) :
    let B_M : Finset (Sym2 V) := (M.biUnion triEdges).filter fun e => blue e = true
    let H₁ : Finset (UndirTri G) := H.filter fun t => Disjoint (triEdges t) B_M
    nuUndir G H₁ ≤ nuUndir G H ∧
    tauUndir G H + 2 * nuUndir G H₁ ≤ 3 * nuUndir G H := by
  intro B_M H₁
  have hH1_sub : H₁ ⊆ H := Finset.filter_subset _ _
  have hnu1_le : nuUndir G H₁ ≤ nuUndir G H := nuUndir_mono hH1_sub
  -- Every triangle `t ∈ H` has a UNIQUE red edge `redEdge t`.
  have hred_card : ∀ t ∈ H, ((triEdges t).filter fun e => blue e = false).card = 1 := by
    intro t htH
    have hb2 := hcol t htH
    have hsum := Finset.card_filter_add_card_filter_not (s := triEdges t) (p := fun e => blue e = true)
    have hneg : ((triEdges t).filter fun e => ¬ (blue e = true)) =
        ((triEdges t).filter fun e => blue e = false) := by
      ext e; simp only [Finset.mem_filter]; cases blue e <;> simp
    rw [hneg, hb2, triEdges_card t] at hsum; omega
  obtain ⟨N₁, hN1, hN1card⟩ := exists_max_undirTriPacking G H₁
  let R_N1 : Finset (Sym2 V) := (N₁.biUnion triEdges).filter fun e => blue e = false
  let M_hit : Finset (UndirTri G) := M.filter fun I => ¬ Disjoint (triEdges I) R_N1
  -- Every `W ∈ N₁` avoids `B_M` and must hit `E(M)` (by maximality of `M`), hence its unique red edge
  -- `r_W` lies in `E(I)` for a unique `I ∈ M_hit`, while its two blue edges avoid `E(M)`!
  have hW_hit_red : ∀ W ∈ N₁, ∃! I ∈ M, ∃ r ∈ triEdges W, blue r = false ∧ r ∈ triEdges I := by
    intro W hWN1
    have hWH1 : W ∈ H₁ := hN1.1 hWN1
    obtain ⟨hWH, hWdisjB⟩ := Finset.mem_filter.mp hWH1
    -- `W` must meet `E(M)` by maximality of `M`.
    have hWmeetM : ∃ I ∈ M, ¬ Disjoint (triEdges W) (triEdges I) := by
      by_contra hno; push Not at hno
      have hWnM : W ∉ M := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty W
        exact Finset.disjoint_left.mp (hno W h) he he
      have hpack : IsUndirTriPacking G H (insert W M) := by
        refine ⟨Finset.insert_subset hWH hM.1, fun t₁ h1 t₂ h2 hne => ?_⟩
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
          rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact (hne rfl).elim
        · exact hno t₂ h2'
        · exact (hno t₁ h1').symm
        · exact hM.2 t₁ h1' t₂ h2' hne
      have hle := card_le_nuUndir hpack
      rw [Finset.card_insert_of_notMem hWnM, hMmax] at hle; omega
    obtain ⟨I₀, hI₀M, hnd⟩ := hWmeetM
    obtain ⟨r₀, hr0W, hr0I⟩ := Finset.not_disjoint_iff.mp hnd
    have hr0_red : blue r₀ = false := by
      cases hbr : blue r₀
      · rfl
      · exfalso
        exact Finset.disjoint_left.mp hWdisjB hr0W
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨I₀, hI₀M, hr0I⟩, hbr⟩)
    refine ⟨I₀, ⟨hI₀M, r₀, hr0W, hr0_red, hr0I⟩, fun I' ⟨hI'M, r', hr'W, hr'_red, hr'I'⟩ => ?_⟩
    have hreq : r' = r₀ := Finset.card_le_one.mp (le_of_eq (hred_card W hWH))
      r' (Finset.mem_filter.mpr ⟨hr'W, hr'_red⟩) r₀ (Finset.mem_filter.mpr ⟨hr0W, hr0_red⟩)
    by_contra hne
    exact Finset.disjoint_left.mp (hM.2 I' hI'M I₀ hI₀M hne) (hreq ▸ hr'I') hr0I
  -- Bijection `N₁ ↔ M_hit`, so `M_hit.card = N₁.card = nuUndir G H₁`!
  have hMhit_card : M_hit.card = N₁.card := by
    symm
    refine Finset.card_bij (fun W hW => (hW_hit_red W hW).choose)
      (fun W hW => by
        obtain ⟨hIM, r, hrW, hred, hrI⟩ := (hW_hit_red W hW).choose_spec.1
        exact Finset.mem_filter.mpr ⟨hIM, Finset.not_disjoint_iff.mpr
          ⟨r, hrI, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨W, hW, hrW⟩, hred⟩⟩⟩)
      (fun W₁ h1 W₂ h2 heq => by
        obtain ⟨hIM, r₁, hr1W, hred1, hr1I⟩ := (hW_hit_red W₁ h1).choose_spec.1
        obtain ⟨_, r₂, hr2W, hred2, hr2I⟩ := (hW_hit_red W₂ h2).choose_spec.1
        rw [← heq] at hr2I
        have hreq : r₁ = r₂ := Finset.card_le_one.mp (le_of_eq (hred_card _ (hM.1 hIM)))
          r₁ (Finset.mem_filter.mpr ⟨hr1I, hred1⟩) r₂ (Finset.mem_filter.mpr ⟨hr2I, hred2⟩)
        by_contra hne
        exact Finset.disjoint_left.mp (hN1.2 W₁ h1 W₂ h2 hne) hr1W (hreq ▸ hr2W))
      (fun I hI => by
        obtain ⟨hIM, hnd⟩ := Finset.mem_filter.mp hI
        obtain ⟨r, hrI, hrRN⟩ := Finset.not_disjoint_iff.mp hnd
        obtain ⟨hrN, hred⟩ := Finset.mem_filter.mp hrRN
        obtain ⟨W, hWN, hrW⟩ := Finset.mem_biUnion.mp hrN
        exact ⟨W, hWN, ((hW_hit_red W hWN).choose_spec.2 I ⟨hIM, r, hrW, hred, hrI⟩).symm⟩)
  -- Define `M' := (M \ M_hit) ∪ N₁`: also a maximum packing of `H` of size `ν₀`!
  have hM'_disj_tri : ∀ I ∈ M \ M_hit, ∀ W ∈ N₁, Disjoint (triEdges I) (triEdges W) := by
    intro I hI W hW
    obtain ⟨hIM, hInHit⟩ := Finset.mem_sdiff.mp hI
    rw [Finset.disjoint_left]
    intro e heI heW
    cases hbe : blue e
    · exact hInHit (Finset.mem_filter.mpr ⟨hIM, Finset.not_disjoint_iff.mpr
        ⟨e, heI, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨W, hW, heW⟩, hbe⟩⟩⟩)
    · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hN1.1 hW)).2 heW
        (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨I, hIM, heI⟩, hbe⟩)
  have hM'_disj : Disjoint (M \ M_hit) N₁ := Finset.disjoint_left.mpr fun t h1 h2 => by
    obtain ⟨e, he⟩ := triEdges_nonempty t
    exact Finset.disjoint_left.mp (hM'_disj_tri t h1 t h2) he he
  let M' : Finset (UndirTri G) := (M \ M_hit) ∪ N₁
  have hM'_pack : IsUndirTriPacking G H M' := by
    refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hM.1) (hN1.1.trans hH1_sub),
      fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
    · exact hM.2 t₁ (Finset.mem_sdiff.mp h1').1 t₂ (Finset.mem_sdiff.mp h2').1 hne
    · exact hM'_disj_tri t₁ h1' t₂ h2'
    · exact (hM'_disj_tri t₂ h2' t₁ h1').symm
    · exact hN1.2 t₁ h1' t₂ h2' hne
  have hM'_card : M'.card = nuUndir G H := by
    have hsub : M_hit ⊆ M := Finset.filter_subset _ _
    rw [Finset.card_union_of_disjoint hM'_disj, Finset.card_sdiff_of_subset hsub, hMhit_card, hMmax]
    have hle : N₁.card ≤ nuUndir G H := hN1card ▸ hnu1_le
    omega
  -- Candidate cover `C_II := (M \ M_hit).biUnion triEdges ∪ (M_hit.biUnion triEdges).filter (red)`.
  let C_II : Finset (Sym2 V) :=
    ((M \ M_hit).biUnion triEdges) ∪ ((M_hit.biUnion triEdges).filter fun e => blue e = false)
  have hCII_card : C_II.card + 2 * N₁.card ≤ 3 * M.card := by
    have h1 : ((M \ M_hit).biUnion triEdges).card ≤ 3 * (M \ M_hit).card := by
      calc ((M \ M_hit).biUnion triEdges).card
          ≤ ∑ t ∈ M \ M_hit, (triEdges t).card := Finset.card_biUnion_le
        _ = ∑ _t ∈ M \ M_hit, 3 := Finset.sum_congr rfl fun t _ => triEdges_card t
        _ = 3 * (M \ M_hit).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ((M_hit.biUnion triEdges).filter fun e => blue e = false).card ≤ M_hit.card := by
      have hrew : ((M_hit.biUnion triEdges).filter fun e => blue e = false) =
          M_hit.biUnion (fun t => (triEdges t).filter fun e => blue e = false) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
      rw [hrew]
      calc _ ≤ ∑ t ∈ M_hit, ((triEdges t).filter fun e => blue e = false).card := Finset.card_biUnion_le
        _ = ∑ _t ∈ M_hit, 1 := Finset.sum_congr rfl fun t ht =>
            hred_card t (hM.1 (Finset.mem_filter.mp ht).1)
        _ = M_hit.card := by simp
    have hsub : M_hit ⊆ M := Finset.filter_subset _ _
    have hsc : (M \ M_hit).card + M_hit.card = M.card := by
      rw [Finset.card_sdiff_of_subset hsub]; exact Nat.sub_add_cancel (Finset.card_le_card hsub)
    have hun := Finset.card_union_le ((M \ M_hit).biUnion triEdges)
      ((M_hit.biUnion triEdges).filter fun e => blue e = false)
    dsimp only [C_II]
    omega
  -- Prove `C_II` covers EVERY `T ∈ H`!
  have hCII_cov : IsUndirTriCover G H C_II := by
    refine ⟨Finset.union_subset
      (fun e he => by obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp he; exact triEdges_subset_edgeFinset t het)
      (fun e he => by obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1; exact triEdges_subset_edgeFinset t het),
      fun T hTH => ?_⟩
    by_contra hno
    push Not at hno
    have hTdisjC : Disjoint (triEdges T) C_II :=
      Finset.disjoint_left.mpr fun e heT heC => hno e heC heT
    -- `T` must meet `M` (maximality of `M`) -> on a blue edge `b₁ ∈ triEdges I₁` (`I₁ ∈ M_hit`).
    have hTmeetM : ∃ I₁ ∈ M_hit, ∃ b₁ ∈ triEdges T, b₁ ∈ triEdges I₁ ∧ blue b₁ = true := by
      have hex : ∃ I₁ ∈ M, ¬ Disjoint (triEdges T) (triEdges I₁) := by
        by_contra hnoM; push Not at hnoM
        have hTnM : T ∉ M := fun h => by
          obtain ⟨e, he⟩ := triEdges_nonempty T
          exact Finset.disjoint_left.mp (hnoM T h) he he
        have hpack : IsUndirTriPacking G H (insert T M) := by
          refine ⟨Finset.insert_subset hTH hM.1, fun t₁ h1 t₂ h2 hne => ?_⟩
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · exact hnoM t₂ h2'
          · exact (hnoM t₁ h1').symm
          · exact hM.2 t₁ h1' t₂ h2' hne
        have hle := card_le_nuUndir hpack
        rw [Finset.card_insert_of_notMem hTnM, hMmax] at hle; omega
      obtain ⟨I₁, hI₁M, hnd⟩ := hex
      obtain ⟨b₁, hb1T, hb1I⟩ := Finset.not_disjoint_iff.mp hnd
      have hI1_hit : I₁ ∈ M_hit := by
        by_contra hnot
        exact Finset.disjoint_left.mp hTdisjC hb1T
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_sdiff.mpr ⟨hI₁M, hnot⟩, hb1I⟩))
      have hb1_blue : blue b₁ = true := by
        cases hbb : blue b₁
        · exfalso
          exact Finset.disjoint_left.mp hTdisjC hb1T
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨I₁, hI1_hit, hb1I⟩, hbb⟩))
        · rfl
      exact ⟨I₁, hI1_hit, b₁, hb1T, hb1I, hb1_blue⟩
    -- `T` must meet `M'` (maximality of `M'`) -> on a blue edge `b₂ ∈ triEdges W₂` (`W₂ ∈ N₁`).
    have hTmeetM' : ∃ W₂ ∈ N₁, ∃ b₂ ∈ triEdges T, b₂ ∈ triEdges W₂ ∧ blue b₂ = true := by
      have hex : ∃ t ∈ M', ¬ Disjoint (triEdges T) (triEdges t) := by
        by_contra hnoM'; push Not at hnoM'
        have hTnM' : T ∉ M' := fun h => by
          obtain ⟨e, he⟩ := triEdges_nonempty T
          exact Finset.disjoint_left.mp (hnoM' T h) he he
        have hpack : IsUndirTriPacking G H (insert T M') := by
          refine ⟨Finset.insert_subset hTH hM'_pack.1, fun t₁ h1 t₂ h2 hne => ?_⟩
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · exact hnoM' t₂ h2'
          · exact (hnoM' t₁ h1').symm
          · exact hM'_pack.2 t₁ h1' t₂ h2' hne
        have hle := card_le_nuUndir hpack
        rw [Finset.card_insert_of_notMem hTnM', hM'_card] at hle; omega
      obtain ⟨t, htM', hnd⟩ := hex
      obtain ⟨b₂, hb2T, hb2t⟩ := Finset.not_disjoint_iff.mp hnd
      have htN1 : t ∈ N₁ := by
        rcases Finset.mem_union.mp htM' with h1 | h2
        · exfalso
          exact Finset.disjoint_left.mp hTdisjC hb2T
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, h1, hb2t⟩))
        · exact h2
      have hb2_blue : blue b₂ = true := by
        cases hbb : blue b₂
        · exfalso
          -- Red edge of `t ∈ N₁` belongs to `M_hit`, hence lies in `C_II`!
          obtain ⟨hIM, r, hrW, hred, hrI⟩ := (hW_hit_red t htN1).choose_spec.1
          have hreq : b₂ = r := Finset.card_le_one.mp (le_of_eq (hred_card t (hH1_sub (hN1.1 htN1))))
            b₂ (Finset.mem_filter.mpr ⟨hb2t, hbb⟩) r (Finset.mem_filter.mpr ⟨hrW, hred⟩)
          have hIhit : (hW_hit_red t htN1).choose ∈ M_hit :=
            Finset.mem_filter.mpr ⟨hIM, Finset.not_disjoint_iff.mpr
              ⟨r, hrI, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, htN1, hrW⟩, hred⟩⟩⟩
          exact Finset.disjoint_left.mp hTdisjC hb2T
            (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨_, hIhit, hreq ▸ hrI⟩, hbb⟩))
        · rfl
      exact ⟨t, htN1, b₂, hb2T, hb2t, hb2_blue⟩
    obtain ⟨I₁, hI1_hit, b₁, hb1T, hb1I1, hb1_blue⟩ := hTmeetM
    obtain ⟨W₂, hW2N1, b₂, hb2T, hb2W2, hb2_blue⟩ := hTmeetM'
    have hI1M : I₁ ∈ M := (Finset.mem_filter.mp hI1_hit).1
    -- `b₁ ≠ b₂` (since `W₂ ∈ H₁` avoids `B_M ∋ b₁`).
    have hb12_ne : b₁ ≠ b₂ := fun h =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp (hN1.1 hW2N1)).2 (h ▸ hb2W2)
        (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨I₁, hI1M, hb1I1⟩, hb1_blue⟩)
    -- Therefore `{b₁, b₂}` are ALL TWO blue edges of `T`!
    have hT_blues : (triEdges T).filter (fun e => blue e = true) = {b₁, b₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hb1T, hb1_blue⟩
        · exact Finset.mem_filter.mpr ⟨hb2T, hb2_blue⟩
      · rw [hcol T hTH, Finset.card_pair hb12_ne]
    -- Extract the unique `W₁ ∈ N₁` paired with `I₁ ∈ M_hit` on red edge `r₁ ∈ triEdges I₁ ∩ triEdges W₁`.
    obtain ⟨r₁, hr1I1, hr1RN⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hI1_hit).2
    obtain ⟨hr1N, hr1_red⟩ := Finset.mem_filter.mp hr1RN
    obtain ⟨W₁, hW1N1, hr1W1⟩ := Finset.mem_biUnion.mp hr1N
    by_cases hW12 : W₂ = W₁
    · -- Case 1: `W₂ = W₁` => `{I₁, W₁, T}` pairwise share distinct `{b₁, r₁, b₂}` -> contradicts `hno6`!
      subst hW12
      have hne_br1 : b₁ ≠ r₁ := fun h => by rw [h, hr1_red] at hb1_blue; exact Bool.false_ne_true hb1_blue
      have hne_br2 : b₂ ≠ r₁ := fun h => by rw [h, hr1_red] at hb2_blue; exact Bool.false_ne_true hb2_blue
      have hI1W1 : I₁ ≠ W₂ := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hN1.1 hW2N1)).2 (h ▸ hb1I1)
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨I₁, hI1M, hb1I1⟩, hb1_blue⟩)
      have hI1T : I₁ ≠ T := fun h =>
        Finset.disjoint_left.mp hTdisjC (h ▸ hr1I1)
          (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨I₁, hI1_hit, hr1I1⟩, hr1_red⟩))
      have hW2T : W₂ ≠ T := fun h =>
        Finset.disjoint_left.mp hTdisjC (h ▸ hr1W1)
          (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨I₁, hI1_hit, hr1I1⟩, hr1_red⟩))
      exact k4Free_no_incidence_six_cycle hk4 hI1W1 hI1T hW2T
        hne_br1.symm hne_br2.symm hb12_ne hr1I1 hr1W1 hb1I1 hb1T hb2W2 hb2T
    · -- Case 2: `W₂ ≠ W₁` => `(M \ {I₁}) ∪ {T, W₁}` is a packing of size `ν₀ + 1`, contradiction!
      have hT_disj_W1 : Disjoint (triEdges T) (triEdges W₁) := by
        rw [Finset.disjoint_left]; intro e heT heW1
        cases hbe : blue e
        · have hreq : e = r₁ := Finset.card_le_one.mp (le_of_eq (hred_card W₁ (hH1_sub (hN1.1 hW1N1))))
            e (Finset.mem_filter.mpr ⟨heW1, hbe⟩) r₁ (Finset.mem_filter.mpr ⟨hr1W1, hr1_red⟩)
          exact Finset.disjoint_left.mp hTdisjC heT
            (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨I₁, hI1_hit, hreq ▸ hr1I1⟩, hbe⟩))
        · have he_in : e ∈ ({b₁, b₂} : Finset (Sym2 V)) :=
            hT_blues ▸ Finset.mem_filter.mpr ⟨heT, hbe⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_in
          rcases he_in with rfl | rfl
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hN1.1 hW1N1)).2 heW1
              (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨I₁, hI1M, hb1I1⟩, hb1_blue⟩)
          · exact Finset.disjoint_left.mp (hN1.2 W₂ hW2N1 W₁ hW1N1 hW12) hb2W2 heW1
      have hT_disj_M : ∀ J ∈ M.erase I₁, Disjoint (triEdges T) (triEdges J) := by
        intro J hJ
        obtain ⟨hJne, hJM⟩ := Finset.mem_erase.mp hJ
        rw [Finset.disjoint_left]; intro e heT heJ
        cases hbe : blue e
        · by_cases hJhit : J ∈ M_hit
          · exact Finset.disjoint_left.mp hTdisjC heT
              (Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_biUnion.mpr ⟨J, hJhit, heJ⟩, hbe⟩))
          · exact Finset.disjoint_left.mp hTdisjC heT
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                ⟨J, Finset.mem_sdiff.mpr ⟨hJM, hJhit⟩, heJ⟩))
        · have he_in : e ∈ ({b₁, b₂} : Finset (Sym2 V)) :=
            hT_blues ▸ Finset.mem_filter.mpr ⟨heT, hbe⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_in
          rcases he_in with rfl | rfl
          · exact Finset.disjoint_left.mp (hM.2 I₁ hI1M J hJM hJne.symm) hb1I1 heJ
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hN1.1 hW2N1)).2 hb2W2
              (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩, hb2_blue⟩)
      have hW1_disj_M : ∀ J ∈ M.erase I₁, Disjoint (triEdges W₁) (triEdges J) := by
        intro J hJ
        obtain ⟨hJne, hJM⟩ := Finset.mem_erase.mp hJ
        rw [Finset.disjoint_left]; intro e heW1 heJ
        cases hbe : blue e
        · have hreq : e = r₁ := Finset.card_le_one.mp (le_of_eq (hred_card W₁ (hH1_sub (hN1.1 hW1N1))))
            e (Finset.mem_filter.mpr ⟨heW1, hbe⟩) r₁ (Finset.mem_filter.mpr ⟨hr1W1, hr1_red⟩)
          exact Finset.disjoint_left.mp (hM.2 I₁ hI1M J hJM hJne.symm) hr1I1 (hreq ▸ heJ)
        · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hN1.1 hW1N1)).2 heW1
            (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩, hbe⟩)
      have hTnM : T ∉ M.erase I₁ := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp (hT_disj_M T h) he he
      have hW1nM : W₁ ∉ M.erase I₁ := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty W₁; exact Finset.disjoint_left.mp (hW1_disj_M W₁ h) he he
      have hTW1 : T ≠ W₁ := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty T; exact Finset.disjoint_left.mp hT_disj_W1 he (h ▸ he)
      let Pplus := insert T (insert W₁ (M.erase I₁))
      have hPplus : IsUndirTriPacking G H Pplus := by
        refine ⟨Finset.insert_subset hTH (Finset.insert_subset (hH1_sub (hN1.1 hW1N1))
          ((Finset.erase_subset _ _).trans hM.1)), fun t₁ h1 t₂ h2 hne => ?_⟩
        simp only [Pplus, Finset.mem_insert] at h1 h2
        rcases h1 with rfl | rfl | h1' <;> rcases h2 with rfl | rfl | h2'
        · exact (hne rfl).elim
        · exact hT_disj_W1
        · exact hT_disj_M t₂ h2'
        · exact hT_disj_W1.symm
        · exact (hne rfl).elim
        · exact hW1_disj_M t₂ h2'
        · exact (hT_disj_M t₁ h1').symm
        · exact (hW1_disj_M t₁ h1').symm
        · exact hM.2 t₁ (Finset.mem_erase.mp h1').2 t₂ (Finset.mem_erase.mp h2').2 hne
      have hle := card_le_nuUndir hPplus
      have hpc : Pplus.card = M.card + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hTW1, hTnM]),
          Finset.card_insert_of_notMem hW1nM, Finset.card_erase_of_mem hI1M]
        have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨I₁, hI1M⟩
        omega
      rw [hpc, hMmax] at hle; omega
  have htau := tauUndir_le_card hCII_cov
  rw [hMmax, hN1card] at hCII_card
  exact ⟨hnu1_le, by omega⟩

private lemma k4Free_strictTwoColorable_tuza_of_quad {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {c₂ : ℝ} (hc₂_nn : 0 ≤ c₂) (hquad : 0 ≤ c₂ * c₂ - c₂ - 4)
    {H : Finset (UndirTri G)} (h2c : IsStrictTwoColorable G H) :
    (tauUndir G H : ℝ) ≤ c₂ * (nuUndir G H : ℝ) := by
  obtain ⟨blue, hcol⟩ := h2c
  have hmain : ∀ (n : ℕ) (H : Finset (UndirTri G)), nuUndir G H = n →
      (∀ t ∈ H, ((triEdges t).filter fun e => blue e = true).card = 2) →
      (tauUndir G H : ℝ) ≤ c₂ * (n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hnu hcolH
      by_cases hn0 : n = 0
      · subst hn0
        have htau0 : tauUndir G H = 0 := by
          have := tauUndir_le_three_mul_nuUndir G H; omega
        simp [htau0]
      · obtain ⟨M, hM, hMmax⟩ := exists_max_undirTriPacking G H
        let B_M : Finset (Sym2 V) := (M.biUnion triEdges).filter fun e => blue e = true
        let H₁ : Finset (UndirTri G) := H.filter fun t => Disjoint (triEdges t) B_M
        obtain ⟨hnu1_le, hcov2⟩ := k4Free_strictTwoColorable_cover_II hk4 hcolH hM hMmax
        rw [hnu] at hnu1_le hcov2
        change nuUndir G H₁ ≤ n at hnu1_le
        change tauUndir G H + 2 * nuUndir G H₁ ≤ 3 * n at hcov2
        by_cases heq : nuUndir G H₁ = n
        · have htau_le_n : tauUndir G H ≤ n := by omega
          have h1_le_c2 : 1 ≤ c₂ := by nlinarith
          have hleR : (tauUndir G H : ℝ) ≤ (n : ℝ) := by exact_mod_cast htau_le_n
          nlinarith
        · have hlt : nuUndir G H₁ < n := by omega
          have hih := ih (nuUndir G H₁) hlt H₁ rfl (fun t ht => hcolH t (Finset.mem_filter.mp ht).1)
          -- Cover I: `B_M ∪ C₁` covers `H` with size `≤ 2 * n + tauUndir G H₁`.
          have hBM_card : B_M.card ≤ 2 * n := by
            have hrew : B_M = M.biUnion fun t => (triEdges t).filter fun e => blue e = true := by
              ext e; simp only [B_M, Finset.mem_filter, Finset.mem_biUnion]; tauto
            rw [hrew]
            calc _ ≤ ∑ t ∈ M, ((triEdges t).filter fun e => blue e = true).card := Finset.card_biUnion_le
              _ = ∑ _t ∈ M, 2 := Finset.sum_congr rfl fun t ht => hcolH t (hM.1 ht)
              _ = 2 * n := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hMmax, hnu]
          have hcov1 : tauUndir G H ≤ 2 * n + tauUndir G H₁ := by
            obtain ⟨C₁, hC₁, hC₁c⟩ := exists_min_undirTriCover G H₁
            have hcov : IsUndirTriCover G H (B_M ∪ C₁) := by
              refine ⟨Finset.union_subset
                (fun e he => by
                  obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
                  exact triEdges_subset_edgeFinset t het)
                hC₁.1, fun t htH => ?_⟩
              by_cases hd : Disjoint (triEdges t) B_M
              · obtain ⟨e, heC, het⟩ := hC₁.2 t (Finset.mem_filter.mpr ⟨htH, hd⟩)
                exact ⟨e, Finset.mem_union_right _ heC, het⟩
              · obtain ⟨e, het, heB⟩ := Finset.not_disjoint_iff.mp hd
                exact ⟨e, Finset.mem_union_left _ heB, het⟩
            calc tauUndir G H ≤ (B_M ∪ C₁).card := tauUndir_le_card hcov
              _ ≤ B_M.card + C₁.card := Finset.card_union_le B_M C₁
              _ ≤ 2 * n + tauUndir G H₁ := by omega
          have hc1R : (tauUndir G H : ℝ) ≤ 2 * (n : ℝ) + c₂ * (nuUndir G H₁ : ℝ) := by
            have h1 : (tauUndir G H : ℝ) ≤ 2 * (n : ℝ) + (tauUndir G H₁ : ℝ) := by exact_mod_cast hcov1
            linarith
          have hc2R : (tauUndir G H : ℝ) + 2 * (nuUndir G H₁ : ℝ) ≤ 3 * (n : ℝ) := by
            exact_mod_cast hcov2
          have hcomb : (c₂ + 2) * (tauUndir G H : ℝ) ≤ (3 * c₂ + 4) * (n : ℝ) := by nlinarith
          have hnn_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
  exact hmain (nuUndir G H) H rfl hcol

/-- **Theorem 1.1a(2a) — Exact Irrational Strict 2-Colorable `K₄`-Free Bound `(1 + √17) / 2`:**
Every strict 2-colorable triangle subfamily `H` of a finite `K₄`-free simple graph `G` satisfies
`(tauUndir G H : ℝ) ≤ ((1 + Real.sqrt 17) / 2) * nuUndir G H`. -/
theorem k4Free_strictTwoColorable_tuza_real {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (h2c : IsStrictTwoColorable G H) :
    (tauUndir G H : ℝ) ≤ ((1 + Real.sqrt 17) / 2) * (nuUndir G H : ℝ) := by
  have hsq : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  have hnn : 0 ≤ (1 + Real.sqrt 17) / 2 := by positivity
  refine k4Free_strictTwoColorable_tuza_of_quad hk4 hnn ?_ h2c
  nlinarith

/-- **Theorem 1.1a(2b) — Rational Strict 2-Colorable `K₄`-Free Bound (`16τ ≤ 41ν`):**
Every strict 2-colorable triangle subfamily `H` of a finite `K₄`-free simple graph `G` satisfies
`16 * tauUndir G H ≤ 41 * nuUndir G H`. -/
theorem k4Free_strictTwoColorable_tuza_41_16 {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (h2c : IsStrictTwoColorable G H) :
    16 * tauUndir G H ≤ 41 * nuUndir G H := by
  have hR := k4Free_strictTwoColorable_tuza_of_quad hk4 (c₂ := 41 / 16) (by norm_num) (by norm_num) h2c
  have h16 : (16 : ℝ) * (tauUndir G H : ℝ) ≤ (41 : ℝ) * (nuUndir G H : ℝ) := by linarith
  exact_mod_cast h16

end TheoremOneOneAStrictTwoColorable

/-! ## Section 4: Theorem 1.6 — Staton `5/14` Subcubic Link-Peeling `5τ ≤ 12ν` & `adv21` -/

section TheoremOneSixSubcubicLinkAndAdv21

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Generalized ratio link-matching-cover property: nonempty matching `M` and vertex cover `U`
of `confEdges L M` satisfying `a * U.card ≤ c * M.card`. -/
def HasWeightedLinkCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (a c : ℕ) : Prop :=
  ∃ (M : Finset (Sym2 W)) (U : Finset W),
    IsMatching L M ∧ M.Nonempty ∧ a * U.card ≤ c * M.card ∧
    ∀ e ∈ confEdges L M, ∃ w ∈ U, w ∈ e

/-- Generalized link-peeling reduction: if `triLink G H z` satisfies `HasWeightedLinkCover _ a c`,
then there exists `H' ⊂ H` and `p ≥ 1` with `a * tauUndir G H ≤ a * tauUndir G H' + (a + c) * p`
and `nuUndir G H' + p ≤ nuUndir G H`. -/
theorem weighted_link_matching_cover_reduction (G : SimpleGraph V) (H : Finset (UndirTri G)) (z : V)
    {a c : ℕ} (hL : HasWeightedLinkCover (triLink G H z) a c) :
    ∃ (H' : Finset (UndirTri G)) (p : ℕ),
      H' ⊆ H ∧ H'.card < H.card ∧ 1 ≤ p ∧
      a * tauUndir G H ≤ a * tauUndir G H' + (a + c) * p ∧
      nuUndir G H' + p ≤ nuUndir G H := by
  obtain ⟨M, U, hM, hMne, hUM, hUcov⟩ := hL
  let L := triLink G H z
  have hM_sub_G : M ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.ind with | h u v =>
    obtain ⟨huv, _, _, t, _, ht⟩ := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
    exact SimpleGraph.mem_edgeFinset.mpr (t.2.2 u (by rw [ht]; simp) v (by rw [ht]; simp) huv)
  have hexT : ∀ e ∈ M, ∃ t ∈ H, e ∈ triEdges t ∧ z ∈ t.1 := by
    intro e he
    induction e using Sym2.ind with | h u v =>
    obtain ⟨huv, _, _, t, htH, ht⟩ := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
    exact ⟨t, htH, mem_triEdges_iff.mpr ⟨huv, by rw [ht]; simp, by rw [ht]; simp⟩, by rw [ht]; simp⟩
  let pickT (e : Sym2 V) : UndirTri G :=
    if h : e ∈ M then (hexT e h).choose else (hexT hMne.choose hMne.choose_spec).choose
  have hpickT_mem : ∀ e ∈ M, pickT e ∈ H ∧ e ∈ triEdges (pickT e) ∧ z ∈ (pickT e).1 := fun e he => by
    simp only [pickT, he, ↓reduceDIte]; exact (hexT e he).choose_spec
  have hpickT_verts : ∀ e ∈ M, ∀ x ∈ (pickT e).1, x = z ∨ x ∈ e := by
    intro e he x hx
    induction e using Sym2.ind with | h u v =>
    have hspec := hpickT_mem s(u, v) he
    obtain ⟨huv, huz, hvz, _, _, _⟩ := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
    have hsub : ({z, u, v} : Finset V) ⊆ (pickT s(u, v)).1 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hspec.2.2
      · exact (mem_triEdges_iff.mp hspec.2.1).2.1
      · exact (mem_triEdges_iff.mp hspec.2.1).2.2
    have hcard3 : ({z, u, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huz.symm, hvz.symm]), Finset.card_pair huv]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [(pickT s(u, v)).2.1, hcard3])
    rw [← heq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Sym2.mem_mk_left _ _)
    · exact Or.inr (Sym2.mem_mk_right _ _)
  have hpickT_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      Disjoint (triEdges (pickT e₁)) (triEdges (pickT e₂)) := by
    intro e₁ h1 e₂ h2 hne
    rw [Finset.disjoint_left]; intro f hf1 hf2
    induction f using Sym2.ind with | h x y =>
    obtain ⟨hxy, hx1, hy1⟩ := mem_triEdges_iff.mp hf1
    obtain ⟨_, hx2, hy2⟩ := mem_triEdges_iff.mp hf2
    rcases hpickT_verts e₁ h1 x hx1 with rfl | hxe1
    · exact hne (hM.edge_unique h1 h2 ((hpickT_verts e₁ h1 y hy1).resolve_left hxy.symm)
        ((hpickT_verts e₂ h2 y hy2).resolve_left hxy.symm))
    · rcases hpickT_verts e₂ h2 x hx2 with rfl | hxe2
      · exact hne (hM.edge_unique h1 h2 ((hpickT_verts e₁ h1 y hy1).resolve_left hxy.symm)
          ((hpickT_verts e₂ h2 y hy2).resolve_left hxy.symm))
      · exact hne (hM.edge_unique h1 h2 hxe1 hxe2)
  have hpickT_inj : Set.InjOn pickT M := fun e₁ h1 e₂ h2 heq => by
    by_contra hne
    obtain ⟨f, hf⟩ := triEdges_nonempty (pickT e₁)
    exact Finset.disjoint_left.mp (hpickT_disj e₁ h1 e₂ h2 hne) hf (heq ▸ hf)
  let Pz : Finset (UndirTri G) := M.image pickT
  have hPz_card : Pz.card = M.card := Finset.card_image_of_injOn hpickT_inj
  have hPz_pack : IsUndirTriPacking G H Pz := by
    refine ⟨fun t ht => ?_, fun t₁ h1 t₂ h2 hne => ?_⟩
    · obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp ht; exact (hpickT_mem e heM).1
    · obtain ⟨e₁, h1M, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, h2M, rfl⟩ := Finset.mem_image.mp h2
      exact hpickT_disj e₁ h1M e₂ h2M fun h => hne (congrArg pickT h)
  let spokes : Finset (Sym2 V) := (U.filter (G.Adj z)).image fun w => s(z, w)
  let Cz : Finset (Sym2 V) := M ∪ spokes
  have hCz_sub : Cz ⊆ G.edgeFinset := Finset.union_subset hM_sub_G fun e he => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hw).2
  have hCz_card : Cz.card ≤ M.card + U.card :=
    (Finset.card_union_le M spokes).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_filter_le U _)) M.card)
  let H' : Finset (UndirTri G) := H.filter fun t => Disjoint (triEdges t) Cz
  have hH'_sub : H' ⊆ H := Finset.filter_subset _ _
  have hH'_lt : H'.card < H.card := by
    obtain ⟨e₀, he₀⟩ := hMne
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hH'_sub, fun heq => ?_⟩)
    have hmem : pickT e₀ ∈ H' := heq ▸ (hpickT_mem e₀ he₀).1
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hmem).2
      (hpickT_mem e₀ he₀).2.1 (Finset.mem_union_left _ he₀)
  have htau : a * tauUndir G H ≤ a * tauUndir G H' + (a + c) * M.card := by
    obtain ⟨C', hC', hC'card⟩ := exists_min_undirTriCover G H'
    have hcov : IsUndirTriCover G H (C' ∪ Cz) := by
      refine ⟨Finset.union_subset hC'.1 hCz_sub, fun t htH => ?_⟩
      by_cases hd : Disjoint (triEdges t) Cz
      · obtain ⟨e, heC', het⟩ := hC'.2 t (Finset.mem_filter.mpr ⟨htH, hd⟩)
        exact ⟨e, Finset.mem_union_left _ heC', het⟩
      · obtain ⟨e, het, heCz⟩ := Finset.not_disjoint_iff.mp hd
        exact ⟨e, Finset.mem_union_right _ heCz, het⟩
    have ht1 : tauUndir G H ≤ tauUndir G H' + M.card + U.card := by
      calc tauUndir G H ≤ (C' ∪ Cz).card := tauUndir_le_card hcov
        _ ≤ C'.card + Cz.card := Finset.card_union_le C' Cz
        _ ≤ tauUndir G H' + M.card + U.card := by omega
    calc a * tauUndir G H ≤ a * (tauUndir G H' + M.card + U.card) := Nat.mul_le_mul_left a ht1
      _ = a * tauUndir G H' + a * M.card + a * U.card := by ring
      _ ≤ a * tauUndir G H' + a * M.card + c * M.card := by omega
      _ = a * tauUndir G H' + (a + c) * M.card := by ring
  have hH'_disj_Pz : ∀ t' ∈ H', ∀ t ∈ Pz, Disjoint (triEdges t') (triEdges t) := by
    intro t' ht' t ht
    obtain ⟨ht'H, ht'Cz⟩ := Finset.mem_filter.mp ht'
    obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.disjoint_left]; intro f hft' hft
    induction f using Sym2.ind with | h x y =>
    obtain ⟨hxy, hx', hy'⟩ := mem_triEdges_iff.mp hft'
    obtain ⟨_, hx, hy⟩ := mem_triEdges_iff.mp hft
    have hcase_spoke : ∀ (w : V), w ∈ e → s(z, w) ∈ triEdges t' → False := by
      intro w hwe hzw
      obtain ⟨q, hzw_ne, hzq_ne, hwq_ne, ht'eq, _⟩ := undirTri_third_vertex hzw
      have hwq_adj : L.Adj w q := ⟨hwq_ne, hzw_ne.symm, hzq_ne.symm, t', ht'H, ht'eq⟩
      have hwq_tri : s(w, q) ∈ triEdges t' :=
        mem_triEdges_iff.mpr ⟨hwq_ne, by rw [ht'eq]; simp, by rw [ht'eq]; simp⟩
      have hwq_notM : s(w, q) ∉ M := fun hmem =>
        Finset.disjoint_left.mp ht'Cz hwq_tri (Finset.mem_union_left _ hmem)
      have hwq_conf : s(w, q) ∈ confEdges L M :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hwq_adj, hwq_notM⟩,
          w, Sym2.mem_mk_left w q, e, heM, hwe⟩
      obtain ⟨u, huU, huwq⟩ := hUcov s(w, q) hwq_conf
      rcases Sym2.mem_iff.mp huwq with rfl | rfl
      · exact Finset.disjoint_left.mp ht'Cz hzw (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huU,
            t'.2.2 z (by rw [ht'eq]; simp) u (by rw [ht'eq]; simp) hzw_ne⟩, rfl⟩))
      · exact Finset.disjoint_left.mp ht'Cz
          (mem_triEdges_iff.mpr ⟨hzq_ne, by rw [ht'eq]; simp, by rw [ht'eq]; simp⟩)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huU,
            t'.2.2 z (by rw [ht'eq]; simp) u (by rw [ht'eq]; simp) hzq_ne⟩, rfl⟩))
    rcases hpickT_verts e heM x hx with rfl | hxe
    · exact hcase_spoke y ((hpickT_verts e heM y hy).resolve_left hxy.symm) hft'
    · rcases hpickT_verts e heM y hy with rfl | hye
      · exact hcase_spoke x hxe (by simpa [Sym2.eq_swap] using hft')
      · have heq_e : s(x, y) = e := by
          induction e using Sym2.ind with | h u v =>
          rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact (hxy rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hxy rfl).elim
        exact Finset.disjoint_left.mp ht'Cz hft' (Finset.mem_union_left _ (heq_e ▸ heM))
  have hnu : nuUndir G H' + M.card ≤ nuUndir G H := by
    obtain ⟨P', hP', hP'card⟩ := exists_max_undirTriPacking G H'
    have hdisjP : Disjoint P' Pz := Finset.disjoint_left.mpr fun t ht1 ht2 => by
      obtain ⟨e, he⟩ := triEdges_nonempty t
      exact Finset.disjoint_left.mp (hH'_disj_Pz t (hP'.1 ht1) t ht2) he he
    have hpack : IsUndirTriPacking G H (P' ∪ Pz) := by
      refine ⟨Finset.union_subset (hP'.1.trans hH'_sub) hPz_pack.1, fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · exact hP'.2 t₁ h1' t₂ h2' hne
      · exact hH'_disj_Pz t₁ (hP'.1 h1') t₂ h2'
      · exact (hH'_disj_Pz t₂ (hP'.1 h2') t₁ h1').symm
      · exact hPz_pack.2 t₁ h1' t₂ h2' hne
    have hle := card_le_nuUndir hpack
    rw [Finset.card_union_of_disjoint hdisjP, hP'card, hPz_card] at hle; exact hle
  exact ⟨H', M.card, hH'_sub, hH'_lt, Finset.card_pos.mpr hMne, htau, hnu⟩

/-- **Tutte–Berge + Staton `5 / 14` Link Cover Lemma (`5|U| ≤ 7|M|`):**
Every finite nonempty subcubic triangle-free simple graph `L` possesses a nonempty matching `M` and
a vertex cover `U` of `confEdges L M` with `5 * U.card ≤ 7 * M.card`. -/
theorem subcubic_triangleFree_has_twelve_fifths_linkCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hne : L.edgeFinset.Nonempty)
    (htf : L.CliqueFree 3) (hdeg : ∀ v : W, L.degree v ≤ 3) :
    HasWeightedLinkCover L 5 7 := by
  -- Pick a maximum matching `M` of `L` (`|M| = matchingNumber L ≥ 1`).
  have hMne_set : (L.edgeFinset.powerset.filter (IsMatching L)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), IsMatching.empty L⟩⟩
  obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup _ hMne_set Finset.card
  have hM : IsMatching L M := (Finset.mem_filter.mp hM_mem).2
  have hMcard : M.card = matchingNumber L := hM_eq.symm
  have hMpos : M.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hne
    have h1 : IsMatching L {e₀} :=
      ⟨Finset.singleton_subset_iff.mpr he₀, fun _ => (Finset.card_filter_le _ _).trans (by simp)⟩
    have hge1 : 1 ≤ matchingNumber L :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1.1, h1⟩)
    exact Finset.card_pos.mp (by omega)
  -- Apply `BlossomMatching.tutte_berge_formula L` to get barrier `U₀`.
  obtain ⟨U₀, hTB⟩ := tutte_berge_formula L
  let HU := deleteVerts L U₀
  -- Double-count `2 * |M|` to certify that every odd component `K` of `HU` with `|K| = 5` has
  -- at least `2` internal matching edges of `M`!
  let compSet (C : HU.ConnectedComponent) : Finset W := (compVerts HU C).image Subtype.val
  have hcomp_card : ∀ C, (compSet C).card = (compVerts HU C).card := fun C =>
    Finset.card_image_of_injective _ Subtype.val_injective
  have hcomp_disj_U0 : ∀ C, Disjoint (compSet C) U₀ := fun C =>
    Finset.disjoint_left.mpr fun v hv hU => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2 hU
  have hcomp_closed : ∀ C, ∀ u ∈ compSet C, ∀ v : W, v ∉ U₀ → L.Adj u v → v ∈ compSet C := by
    intro C u hu v hvU huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨⟨v, hvU⟩, mem_compVerts.mpr
      ((adj_same_comp (show HU.Adj x ⟨v, hvU⟩ from huv)).symm.trans (mem_compVerts.mp hx)), rfl⟩
  let mIn (C : HU.ConnectedComponent) : ℕ :=
    (M.filter fun e => ∀ v ∈ e, v ∈ compSet C).card
  let cCross (C : HU.ConnectedComponent) : ℕ :=
    (M.filter fun e => (∃ v ∈ e, v ∈ compSet C) ∧ (∃ u ∈ e, u ∈ U₀)).card
  have h2m_add_c_le : ∀ C, 2 * mIn C + cCross C ≤ (compSet C).card := by
    intro C
    -- Each edge in `mIn` covers 2 vertices of `compSet C`, each in `cCross` covers 1, all disjoint!
    have hsum_deg : ∑ v ∈ compSet C, (M.filter fun e => v ∈ e).card ≤ (compSet C).card := by
      calc ∑ v ∈ compSet C, (M.filter fun e => v ∈ e).card
          ≤ ∑ _v ∈ compSet C, 1 := Finset.sum_le_sum fun v _ => hM.2 v
        _ = (compSet C).card := by simp
    have hswap : ∑ v ∈ compSet C, (M.filter fun e => v ∈ e).card =
        ∑ e ∈ M, ((compSet C).filter fun v => v ∈ e).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap] at hsum_deg
    let MinF := M.filter fun e => ∀ v ∈ e, v ∈ compSet C
    let CrossF := M.filter fun e => (∃ v ∈ e, v ∈ compSet C) ∧ (∃ u ∈ e, u ∈ U₀)
    have hdisj_mc : Disjoint MinF CrossF := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, ⟨u, hu, huU⟩⟩ := (Finset.mem_filter.mp h2).2
      exact Finset.disjoint_left.mp (hcomp_disj_U0 C) ((Finset.mem_filter.mp h1).2 u hu) huU
    have hle_sum : 2 * mIn C + cCross C ≤ ∑ e ∈ MinF ∪ CrossF, ((compSet C).filter fun v => v ∈ e).card := by
      rw [Finset.sum_union hdisj_mc]
      refine add_le_add ?_ ?_
      · calc 2 * mIn C = ∑ _e ∈ MinF, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ e ∈ MinF, ((compSet C).filter fun v => v ∈ e).card := Finset.sum_le_sum fun e he => by
              obtain ⟨heM, hall⟩ := Finset.mem_filter.mp he
              induction e using Sym2.ind with | h a b =>
              have hab : a ≠ b := L.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hM.1 heM))
              have hsub : ({a, b} : Finset W) ⊆ (compSet C).filter fun v => v ∈ s(a, b) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with hxa | hxb
                · rw [hxa]; exact Finset.mem_filter.mpr ⟨hall a (Sym2.mem_mk_left a b), Sym2.mem_mk_left a b⟩
                · rw [hxb]; exact Finset.mem_filter.mpr ⟨hall b (Sym2.mem_mk_right a b), Sym2.mem_mk_right a b⟩
              exact (Finset.card_pair hab).symm.le.trans (Finset.card_le_card hsub)
      · calc cCross C = ∑ _e ∈ CrossF, 1 := by simp [CrossF, cCross]
          _ ≤ ∑ e ∈ CrossF, ((compSet C).filter fun v => v ∈ e).card := Finset.sum_le_sum fun e he => by
              obtain ⟨v, hve, hvC⟩ := (Finset.mem_filter.mp he).2.1
              exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvC, hve⟩⟩
    exact hle_sum.trans ((Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans hsum_deg)
  -- Every edge `e ∈ M` lies in `U₀`, crosses `U₀ ↔ C` for a unique `C`, or lies in a unique `C`.
  have hedge_decomp : ∀ e ∈ M,
      (∀ v ∈ e, v ∈ U₀) ∨
      (∃! C : HU.ConnectedComponent, (∃ v ∈ e, v ∈ compSet C) ∧ (∃ u ∈ e, u ∈ U₀)) ∨
      (∃! C : HU.ConnectedComponent, ∀ v ∈ e, v ∈ compSet C) := by
    intro e heM
    induction e using Sym2.ind with | h a b =>
    have hab : L.Adj a b := SimpleGraph.mem_edgeFinset.mp (hM.1 heM)
    by_cases ha : a ∈ U₀ <;> by_cases hb : b ∈ U₀
    · left; intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    · right; left
      let C := HU.connectedComponentMk ⟨b, hb⟩
      refine ⟨C, ⟨⟨b, Sym2.mem_mk_right a b, Finset.mem_image.mpr ⟨⟨b, hb⟩, mem_compVerts.mpr rfl, rfl⟩⟩,
        ⟨a, Sym2.mem_mk_left a b, ha⟩⟩, fun C' ⟨⟨v, hv, hvC'⟩, _⟩ => ?_⟩
      rcases Sym2.mem_iff.mp hv with hva | hvb
      · rw [hva] at hvC'; exact (Finset.disjoint_left.mp (hcomp_disj_U0 C') hvC' ha).elim
      · rw [hvb] at hvC'
        obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hvC'
        have hx_eq : x = ⟨b, hb⟩ := Subtype.ext hxb
        exact (mem_compVerts.mp (hx_eq ▸ hx)).symm
    · right; left
      let C := HU.connectedComponentMk ⟨a, ha⟩
      refine ⟨C, ⟨⟨a, Sym2.mem_mk_left a b, Finset.mem_image.mpr ⟨⟨a, ha⟩, mem_compVerts.mpr rfl, rfl⟩⟩,
        ⟨b, Sym2.mem_mk_right a b, hb⟩⟩, fun C' ⟨⟨v, hv, hvC'⟩, _⟩ => ?_⟩
      rcases Sym2.mem_iff.mp hv with hva | hvb
      · rw [hva] at hvC'
        obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp hvC'
        have hx_eq : x = ⟨a, ha⟩ := Subtype.ext hxa
        exact (mem_compVerts.mp (hx_eq ▸ hx)).symm
      · rw [hvb] at hvC'; exact (Finset.disjoint_left.mp (hcomp_disj_U0 C') hvC' hb).elim
    · right; right
      let C := HU.connectedComponentMk ⟨a, ha⟩
      have hsame : HU.connectedComponentMk ⟨b, hb⟩ = C :=
        (adj_same_comp (show HU.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).symm
      refine ⟨C, fun v hv => ?_, fun C' hall => ?_⟩
      · rcases Sym2.mem_iff.mp hv with hva | hvb
        · rw [hva]; exact Finset.mem_image.mpr ⟨⟨a, ha⟩, mem_compVerts.mpr rfl, rfl⟩
        · rw [hvb]; exact Finset.mem_image.mpr ⟨⟨b, hb⟩, mem_compVerts.mpr hsame, rfl⟩
      · obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp (hall a (Sym2.mem_mk_left a b))
        exact (mem_compVerts.mp ((show x = ⟨a, ha⟩ from Subtype.ext hxa) ▸ hx)).symm
  -- Tightness of Tutte–Berge forces `cCross C ≤ 1` and `2 * mIn C = |C| - 1` on EVERY odd `C`!
  have hM_sum : M.card = (M.filter fun e => ∀ v ∈ e, v ∈ U₀).card +
      (∑ C : HU.ConnectedComponent, cCross C) + ∑ C : HU.ConnectedComponent, mIn C := by
    let MU := M.filter fun e => ∀ v ∈ e, v ∈ U₀
    let MC := (Finset.univ : Finset HU.ConnectedComponent).biUnion fun C =>
      M.filter fun e => (∃ v ∈ e, v ∈ compSet C) ∧ (∃ u ∈ e, u ∈ U₀)
    let MI := (Finset.univ : Finset HU.ConnectedComponent).biUnion fun C =>
      M.filter fun e => ∀ v ∈ e, v ∈ compSet C
    have hMC_card : MC.card = ∑ C : HU.ConnectedComponent, cCross C :=
      Finset.card_biUnion fun C₁ _ C₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 => by
        rcases hedge_decomp e (Finset.mem_filter.mp h1).1 with hU | ⟨C, _, huniq⟩ | ⟨C, hI, _⟩
        · obtain ⟨v, hv, hvC⟩ := (Finset.mem_filter.mp h1).2.1
          exact Finset.disjoint_left.mp (hcomp_disj_U0 C₁) hvC (hU v hv)
        · exact hne ((huniq C₁ (Finset.mem_filter.mp h1).2).trans (huniq C₂ (Finset.mem_filter.mp h2).2).symm)
        · obtain ⟨u, hu, huU⟩ := (Finset.mem_filter.mp h1).2.2
          exact Finset.disjoint_left.mp (hcomp_disj_U0 C) (hI u hu) huU
    have hMI_card : MI.card = ∑ C : HU.ConnectedComponent, mIn C :=
      Finset.card_biUnion fun C₁ _ C₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 => by
        rcases hedge_decomp e (Finset.mem_filter.mp h1).1 with hU | ⟨_, ⟨_, ⟨u, hu, huU⟩⟩, _⟩ | ⟨C, _, huniq⟩
        · obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by induction e using Sym2.ind with | h a _ => exact ⟨a, Sym2.mem_mk_left _ _⟩
          exact Finset.disjoint_left.mp (hcomp_disj_U0 C₁) ((Finset.mem_filter.mp h1).2 v hv) (hU v hv)
        · exact Finset.disjoint_left.mp (hcomp_disj_U0 C₁) ((Finset.mem_filter.mp h1).2 u hu) huU
        · exact hne ((huniq C₁ (Finset.mem_filter.mp h1).2).trans (huniq C₂ (Finset.mem_filter.mp h2).2).symm)
    have hpart : M = (MU ∪ MC) ∪ MI := by
      ext e; simp only [Finset.mem_union, MU, MC, MI, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · intro heM
        rcases hedge_decomp e heM with hU | ⟨C, hC, _⟩ | ⟨C, hC, _⟩
        · exact Or.inl (Or.inl ⟨heM, hU⟩)
        · exact Or.inl (Or.inr ⟨C, heM, hC⟩)
        · exact Or.inr ⟨C, heM, hC⟩
      · rintro ((⟨h, _⟩ | ⟨_, h, _⟩) | ⟨_, h, _⟩) <;> exact h
    have hd1 : Disjoint MU MC := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨v, hv, hvC⟩ := (Finset.mem_filter.mp heC).2.1
      exact Finset.disjoint_left.mp (hcomp_disj_U0 C) hvC ((Finset.mem_filter.mp h1).2 v hv)
    have hd2 : Disjoint (MU ∪ MC) MI := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨C, _, heI⟩ := Finset.mem_biUnion.mp h2
      rcases Finset.mem_union.mp h1 with hU | hC
      · obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by induction e using Sym2.ind with | h a _ => exact ⟨a, Sym2.mem_mk_left _ _⟩
        exact Finset.disjoint_left.mp (hcomp_disj_U0 C) ((Finset.mem_filter.mp heI).2 v hv) ((Finset.mem_filter.mp hU).2 v hv)
      · obtain ⟨_, _, heC⟩ := Finset.mem_biUnion.mp hC
        obtain ⟨u, hu, huU⟩ := (Finset.mem_filter.mp heC).2.2
        exact Finset.disjoint_left.mp (hcomp_disj_U0 C) ((Finset.mem_filter.mp heI).2 u hu) huU
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hMC_card, hMI_card]
  have hU0_cap : 2 * (M.filter fun e => ∀ v ∈ e, v ∈ U₀).card +
      ∑ C : HU.ConnectedComponent, cCross C ≤ U₀.card := by
    have hsum_deg : ∑ u ∈ U₀, (M.filter fun e => u ∈ e).card ≤ U₀.card := by
      calc ∑ u ∈ U₀, (M.filter fun e => u ∈ e).card ≤ ∑ _u ∈ U₀, 1 := Finset.sum_le_sum fun u _ => hM.2 u
        _ = U₀.card := by simp
    have hswap : ∑ u ∈ U₀, (M.filter fun e => u ∈ e).card = ∑ e ∈ M, (U₀.filter fun u => u ∈ e).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap] at hsum_deg
    let MU := M.filter fun e => ∀ v ∈ e, v ∈ U₀
    let MC := (Finset.univ : Finset HU.ConnectedComponent).biUnion fun C =>
      M.filter fun e => (∃ v ∈ e, v ∈ compSet C) ∧ (∃ u ∈ e, u ∈ U₀)
    have hMC_card : MC.card = ∑ C : HU.ConnectedComponent, cCross C :=
      Finset.card_biUnion fun C₁ _ C₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 => by
        rcases hedge_decomp e (Finset.mem_filter.mp h1).1 with hU | ⟨C, _, huniq⟩ | ⟨C, hI, _⟩
        · obtain ⟨v, hv, hvC⟩ := (Finset.mem_filter.mp h1).2.1
          exact Finset.disjoint_left.mp (hcomp_disj_U0 C₁) hvC (hU v hv)
        · exact hne ((huniq C₁ (Finset.mem_filter.mp h1).2).trans (huniq C₂ (Finset.mem_filter.mp h2).2).symm)
        · obtain ⟨u, hu, huU⟩ := (Finset.mem_filter.mp h1).2.2
          exact Finset.disjoint_left.mp (hcomp_disj_U0 C) (hI u hu) huU
    have hd1 : Disjoint MU MC := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨v, hv, hvC⟩ := (Finset.mem_filter.mp heC).2.1
      exact Finset.disjoint_left.mp (hcomp_disj_U0 C) hvC ((Finset.mem_filter.mp h1).2 v hv)
    calc 2 * MU.card + ∑ C : HU.ConnectedComponent, cCross C
        = 2 * MU.card + MC.card := by rw [hMC_card]
      _ ≤ (∑ e ∈ MU, (U₀.filter fun u => u ∈ e).card) + ∑ e ∈ MC, (U₀.filter fun u => u ∈ e).card := by
          refine add_le_add ?_ ?_
          · calc 2 * MU.card = ∑ _e ∈ MU, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ e ∈ MU, (U₀.filter fun u => u ∈ e).card := Finset.sum_le_sum fun e he => by
                  obtain ⟨heM, hall⟩ := Finset.mem_filter.mp he
                  induction e using Sym2.ind with | h a b =>
                  have hab : a ≠ b := L.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hM.1 heM))
                  have hsub : ({a, b} : Finset W) ⊆ U₀.filter fun u => u ∈ s(a, b) := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with hxa | hxb
                    · rw [hxa]; exact Finset.mem_filter.mpr ⟨hall a (Sym2.mem_mk_left a b), Sym2.mem_mk_left a b⟩
                    · rw [hxb]; exact Finset.mem_filter.mpr ⟨hall b (Sym2.mem_mk_right a b), Sym2.mem_mk_right a b⟩
                  exact (Finset.card_pair hab).symm.le.trans (Finset.card_le_card hsub)
          · calc MC.card = ∑ _e ∈ MC, 1 := by simp
              _ ≤ ∑ e ∈ MC, (U₀.filter fun u => u ∈ e).card := Finset.sum_le_sum fun e he => by
                  obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
                  obtain ⟨u, hue, huU⟩ := (Finset.mem_filter.mp heC).2.2
                  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, hue⟩⟩
      _ = ∑ e ∈ MU ∪ MC, (U₀.filter fun u => u ∈ e).card := (Finset.sum_union hd1).symm
      _ ≤ ∑ e ∈ M, (U₀.filter fun u => u ∈ e).card := Finset.sum_le_sum_of_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _))
      _ ≤ U₀.card := hsum_deg
  -- Componentwise bound: `2 * mIn C + cCross C ≤ |C| - (if Odd |C| ∧ cCross C = 0 then 1 else 0)`!
  have hcomp_bound : ∀ C : HU.ConnectedComponent,
      2 * mIn C + cCross C + (if Odd (compSet C).card then 1 else 0) ≤
        (compSet C).card + cCross C := by
    intro C
    have h2mc := h2m_add_c_le C
    by_cases hodd : Odd (compSet C).card
    · simp only [hodd, ↓reduceIte]
      by_cases hc0 : cCross C = 0
      · rw [hc0] at h2mc ⊢; obtain ⟨k, hk⟩ := hodd; omega
      · omega
    · simp only [hodd, ↓reduceIte]; omega
  -- Sum over all components to deduce exact equality on EVERY component `C`!
  have hsum_comp_eq : ∑ C : HU.ConnectedComponent, (compSet C).card + U₀.card = Fintype.card W := by
    have h1 := sum_compVerts_card HU
    have h2 := card_vertDel U₀
    have h3 : U₀.card ≤ Fintype.card W := Finset.card_le_univ U₀
    simp_rw [hcomp_card]
    omega
  have hsum_odd_eq : ∑ C : HU.ConnectedComponent, (if Odd (compSet C).card then 1 else 0) =
      oddComponents HU := by
    dsimp only [oddComponents]; rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun C _ => by rw [hcomp_card C]
  have htight_all : ∀ C : HU.ConnectedComponent,
      2 * mIn C + cCross C + (if Odd (compSet C).card then 1 else 0) =
        (compSet C).card + cCross C := by
    have hsum_le : ∑ C : HU.ConnectedComponent,
        (2 * mIn C + cCross C + (if Odd (compSet C).card then 1 else 0)) ≤
        ∑ C : HU.ConnectedComponent, ((compSet C).card + cCross C) :=
      Finset.sum_le_sum fun C _ => hcomp_bound C
    have hsum_eq : ∑ C : HU.ConnectedComponent,
        (2 * mIn C + cCross C + (if Odd (compSet C).card then 1 else 0)) =
        ∑ C : HU.ConnectedComponent, ((compSet C).card + cCross C) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_odd_eq] at hsum_le ⊢
      have hTB' : 2 * M.card + oddComponents HU = Fintype.card W + U₀.card := by
        rw [hMcard]; exact hTB
      omega
    exact fun C => le_antisymm (hcomp_bound C) (by
      by_contra hlt
      have hstrict : ∑ C' : HU.ConnectedComponent,
          (2 * mIn C' + cCross C' + (if Odd (compSet C').card then 1 else 0)) <
          ∑ C' : HU.ConnectedComponent, ((compSet C').card + cCross C') :=
        Finset.sum_lt_sum (fun C' _ => hcomp_bound C') ⟨C, Finset.mem_univ C, by omega⟩
      omega)
  -- In particular, for EVERY odd component `C`, `2 * mIn C + 1 = |C|` (so if `|C| = 5`, `mIn C = 2`)!
  have hodd_mIn : ∀ C : HU.ConnectedComponent, Odd (compSet C).card →
      2 * mIn C + 1 = (compSet C).card := fun C hodd => by
    have ht := htight_all C; simp only [hodd, ↓reduceIte] at ht; omega
  -- Construct component vertex cover `U_C ⊆ compSet C` covering `L[compSet C] \ M` with
  -- `5 * |U_C| ≤ 7 * (|C| / 2)`!
  have hcomp_cover : ∀ C : HU.ConnectedComponent,
      ∃ UC : Finset W, UC ⊆ compSet C ∧
        5 * UC.card ≤ 7 * ((compSet C).card / 2) ∧
        ∀ e ∈ L.edgeFinset \ M, (∀ v ∈ e, v ∈ compSet C) → ∃ w ∈ UC, w ∈ e := by
    intro C
    let S := compSet C
    let HS := L.induce (S : Set W)
    have hScard : Fintype.card (S : Set W) = S.card := Fintype.card_coe S
    have htfS : HS.CliqueFree 3 := fun s hs => by
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
    have hdegS : ∀ a : (S : Set W), HS.degree a ≤ 3 := fun a => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree (G := HS)]
      calc (HS.neighborFinset a).card
          ≤ (L.neighborFinset a.1).card := Finset.card_le_card_of_injOn Subtype.val
              (fun b hb => (SimpleGraph.mem_neighborFinset L _ _).mpr
                ((SimpleGraph.mem_neighborFinset HS _ _).mp hb))
              (fun _ _ _ _ h => Subtype.ext h)
        _ = L.degree a.1 := by convert SimpleGraph.card_neighborFinset_eq_degree (G := L) a.1
        _ ≤ 3 := hdeg a.1
    -- Helper: any independent set `I` of `HS` yields vertex cover `S \ I.image Subtype.val` of ALL edges in `S`.
    have hfrom_indep : ∀ (I : Finset (S : Set W)),
        (∀ a ∈ I, ∀ b ∈ I, ¬ HS.Adj a b) →
        5 * (S.card - I.card) ≤ 7 * (S.card / 2) →
        ∃ UC : Finset W, UC ⊆ S ∧ 5 * UC.card ≤ 7 * (S.card / 2) ∧
          ∀ e ∈ L.edgeFinset \ M, (∀ v ∈ e, v ∈ S) → ∃ w ∈ UC, w ∈ e := by
      intro I hI h5
      let UC := S \ I.image Subtype.val
      have hsub : I.image Subtype.val ⊆ S := fun x hx => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact a.2
      have hUC_card : UC.card = S.card - I.card := by
        dsimp only [UC]
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective I Subtype.val_injective]
      refine ⟨UC, Finset.sdiff_subset, hUC_card ▸ h5, fun e he hall => ?_⟩
      have heL := (Finset.mem_sdiff.mp he).1
      induction e using Sym2.ind with | h a b =>
      have haS : a ∈ S := hall a (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := hall b (Sym2.mem_mk_right a b)
      have hab : L.Adj a b := SimpleGraph.mem_edgeFinset.mp heL
      by_cases haI : (⟨a, haS⟩ : (S : Set W)) ∈ I
      · have hbI : (⟨b, hbS⟩ : (S : Set W)) ∉ I := fun hb => hI _ haI _ hb hab
        refine ⟨b, Finset.mem_sdiff.mpr ⟨hbS, fun h => hbI ?_⟩, Sym2.mem_mk_right a b⟩
        obtain ⟨x, hxI, hxb⟩ := Finset.mem_image.mp h
        exact (show (⟨b, hbS⟩ : (S : Set W)) = x from Subtype.ext hxb.symm) ▸ hxI
      · refine ⟨a, Finset.mem_sdiff.mpr ⟨haS, fun h => haI ?_⟩, Sym2.mem_mk_left a b⟩
        obtain ⟨x, hxI, hxa⟩ := Finset.mem_image.mp h
        exact (show (⟨a, haS⟩ : (S : Set W)) = x from Subtype.ext hxa.symm) ▸ hxI
    obtain ⟨I, hI, hIcard⟩ := exists_maxIndep HS
    have hstat := staton_subcubic_triangleFree_indep HS htfS hdegS
    rw [hScard] at hstat
    by_cases h5eq : S.card = 5
    · by_cases hI3 : 3 ≤ indepNum HS
      · exact hfrom_indep I hI (by omega)
      · -- `S.card = 5` and `indepNum HS ≤ 2` => `HS ≃g cycleGraph5`, so `|E(HS)| = 5`, every vertex
        -- has degree 2, and `mIn C = 2` leaves an unmatched vertex `x ∈ S` hitting 2 of the 3 edges
        -- in `E(S) \ M`, so `x` plus 1 endpoint of the remaining edge gives `|UC| ≤ 2`!
        obtain ⟨iso⟩ := triangleFree_card_five_indepNum_le_two_iso_cycle5 HS (hScard.trans h5eq) htfS (by omega)
        have hM2 : mIn C = 2 := by
          have hodd5 : Odd (compSet C).card := ⟨2, by dsimp only [S] at h5eq; omega⟩
          have := hodd_mIn C hodd5
          dsimp only [S] at h5eq; omega
        let M_S := M.filter fun e => ∀ v ∈ e, v ∈ S
        have hMS_card : M_S.card = 2 := hM2
        let covered_S := S.filter fun v => ∃ e ∈ M_S, v ∈ e
        have hcovS_le : covered_S.card ≤ 4 := by
          have hsub : covered_S ⊆ M_S.biUnion fun e => S.filter fun v => v ∈ e := fun v hv => by
            obtain ⟨hvS, e, heM, hve⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_biUnion.mpr ⟨e, heM, Finset.mem_filter.mpr ⟨hvS, hve⟩⟩
          calc covered_S.card ≤ (M_S.biUnion fun e => S.filter fun v => v ∈ e).card := Finset.card_le_card hsub
            _ ≤ ∑ e ∈ M_S, (S.filter fun v => v ∈ e).card := Finset.card_biUnion_le
            _ ≤ ∑ _e ∈ M_S, 2 := Finset.sum_le_sum fun e _ => by
                induction e using Sym2.ind with | h a b =>
                have h2 : (S.filter fun v => v ∈ s(a, b)) ⊆ {a, b} := fun v hv => by
                  rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hv).2 with rfl | rfl <;> simp
                exact (Finset.card_le_card h2).trans (Finset.card_insert_le a {b})
            _ = 4 := by rw [Finset.sum_const, smul_eq_mul, hMS_card]
        have hrem_ne : (S \ covered_S).Nonempty := by
          have hsub : covered_S ⊆ S := Finset.filter_subset _ _
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨x, hx⟩ := hrem_ne
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
        have hxNotM : ∀ e ∈ M_S, x ∉ e := fun e heM hxe =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxS, e, heM, hxe⟩)
        have hc5d : ∀ i : Fin 5, cycleGraph5.degree i = 2 := by
          intro i
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hnbr : cycleGraph5.neighborFinset i =
              {⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩,
               ⟨(i.val + 4) % 5, Nat.mod_lt _ (by omega)⟩} := by
            ext j
            rw [SimpleGraph.mem_neighborFinset]
            have hdec : ∀ a b : Fin 5, cycleGraph5.Adj a b ↔
                b = ⟨(a.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ∨
                b = ⟨(a.val + 4) % 5, Nat.mod_lt _ (by omega)⟩ := by
              intro a b; fin_cases a <;> fin_cases b <;> simp [cycleGraph5, Fin.ext_iff]
            rw [hdec, Finset.mem_insert, Finset.mem_singleton]
          rw [hnbr, Finset.card_pair]
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hE5_card : HS.edgeFinset.card = 5 := by
          have hc5 : cycleGraph5.edgeFinset.card = 5 := by
            have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges cycleGraph5
            simp only [hc5d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
            omega
          rw [← hc5]
          refine Finset.card_bij (fun e _ => e.map iso)
            (fun e he => by
              induction e using Sym2.ind with | h a b =>
              exact SimpleGraph.mem_edgeFinset.mpr (iso.map_adj_iff.mpr (SimpleGraph.mem_edgeFinset.mp he)))
            (fun _ _ _ _ h => Sym2.map.injective iso.injective h)
            (fun f hf => by
              induction f using Sym2.ind with | h a b =>
              exact ⟨s(iso.symm a, iso.symm b),
                SimpleGraph.mem_edgeFinset.mpr (iso.symm.map_adj_iff.mpr (SimpleGraph.mem_edgeFinset.mp hf)), by simp⟩)
        have hdegx : HS.degree ⟨x, hxS⟩ = 2 := by
          rw [← hc5d (iso ⟨x, hxS⟩), ← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun w _ => iso w)
            (fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).mpr
              (iso.map_adj_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)))
            (fun _ _ _ _ h => iso.injective h)
            (fun i hi => ⟨iso.symm i, (SimpleGraph.mem_neighborFinset _ _ _).mpr
              (by simpa using iso.symm.map_adj_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hi)),
              iso.apply_symm_apply i⟩)
        let ES_all : Finset (Sym2 W) := HS.edgeFinset.image (Sym2.map Subtype.val)
        have hES_card : ES_all.card = 5 :=
          (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).trans hE5_card
        have hMS_sub_ES : M_S ⊆ ES_all := fun e he => by
          obtain ⟨heM, hall⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with | h a b =>
          have habL : L.Adj a b := SimpleGraph.mem_edgeFinset.mp (hM.1 heM)
          exact Finset.mem_image.mpr ⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩,
            ⟨b, hall b (Sym2.mem_mk_right a b)⟩),
            SimpleGraph.mem_edgeFinset.mpr (show HS.Adj _ _ from habL), rfl⟩
        let ES_x : Finset (Sym2 W) := (HS.neighborFinset ⟨x, hxS⟩).image fun w => s(x, w.1)
        have hESx_card : ES_x.card = 2 := by
          have hinj : Set.InjOn (fun w : (S : Set W) => s(x, w.1)) (HS.neighborFinset ⟨x, hxS⟩) := by
            intro w₁ hw₁ w₂ _ heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
            · exact Subtype.ext h
            · exfalso
              have hadj : HS.Adj ⟨x, hxS⟩ w₁ := (SimpleGraph.mem_neighborFinset HS _ _).mp hw₁
              have hweq : w₁ = ⟨x, hxS⟩ := Subtype.ext h2
              exact HS.loopless.irrefl _ (hweq ▸ hadj)
          dsimp only [ES_x]
          rw [Finset.card_image_of_injOn hinj, SimpleGraph.card_neighborFinset_eq_degree, hdegx]
        have hESx_sub : ES_x ⊆ ES_all := fun e he => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_image.mpr ⟨s(⟨x, hxS⟩, w),
            SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset HS _ _).mp hw), rfl⟩
        have hdisj_Mx : Disjoint M_S ES_x := Finset.disjoint_left.mpr fun e heM heX => by
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp heX
          exact hxNotM s(x, w.1) heM (Sym2.mem_mk_left x w.1)
        let ES_rem := ES_all \ (M_S ∪ ES_x)
        have hESrem_card : ES_rem.card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hMS_sub_ES hESx_sub),
            Finset.card_union_of_disjoint hdisj_Mx, hES_card, hMS_card, hESx_card]
        obtain ⟨e_rem, he_rem_eq⟩ := Finset.card_eq_one.mp hESrem_card
        have he_rem_mem : e_rem ∈ ES_all :=
          (Finset.mem_sdiff.mp (he_rem_eq ▸ Finset.mem_singleton_self e_rem)).1
        obtain ⟨e_rem0, he_rem0_E, he_rem0_map⟩ := Finset.mem_image.mp he_rem_mem
        generalize he_rem0_ind : e_rem0 = e_rem0'
        induction e_rem0' using Sym2.ind with | h a₀ b₀ =>
        have ha_mem : a₀.1 ∈ e_rem := by
          rw [← he_rem0_map, he_rem0_ind]; exact Sym2.mem_mk_left a₀.1 b₀.1
        let UC : Finset W := {x, a₀.1}
        refine ⟨UC, Finset.insert_subset hxS (Finset.singleton_subset_iff.mpr a₀.2), ?_, ?_⟩
        · have hle2 : UC.card ≤ 2 := (Finset.card_insert_le x {a₀.1}).trans (by simp)
          change 5 * UC.card ≤ 7 * (S.card / 2)
          omega
        · intro e he hall
          obtain ⟨heL, henotM⟩ := Finset.mem_sdiff.mp he
          have heES : e ∈ ES_all := by
            induction e using Sym2.ind with | h u v =>
            exact Finset.mem_image.mpr ⟨s(⟨u, hall u (Sym2.mem_mk_left u v)⟩,
              ⟨v, hall v (Sym2.mem_mk_right u v)⟩),
              SimpleGraph.mem_edgeFinset.mpr (show HS.Adj _ _ from SimpleGraph.mem_edgeFinset.mp heL), rfl⟩
          have henotMS : e ∉ M_S := fun hm => henotM (Finset.mem_filter.mp hm).1
          by_cases heX : e ∈ ES_x
          · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp heX
            exact ⟨x, Finset.mem_insert_self _ _, Sym2.mem_mk_left x w.1⟩
          · have heR : e ∈ ES_rem := Finset.mem_sdiff.mpr ⟨heES, fun hu => by
              rcases Finset.mem_union.mp hu with h1 | h2
              · exact henotMS h1
              · exact heX h2⟩
            rw [he_rem_eq, Finset.mem_singleton] at heR
            exact ⟨a₀.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), heR ▸ ha_mem⟩
    · by_cases hlt7 : S.card < 7
      · -- `S.card ∈ {0, 1, 2, 3, 4, 6}`:
        by_cases h3 : S.card = 3
        · -- Triangle-free on 3 vertices has `indepNum ≥ 2`!
          have hI2 : 2 ≤ indepNum HS := by
            by_contra hlt2
            have hle1 : indepNum HS ≤ 1 := by omega
            obtain ⟨a, b, c, hab, hac, hbc, h3eq⟩ := Finset.card_eq_three.mp (hScard.trans h3)
            have hpair : ∀ u v : {v : W // v ∈ S}, u ≠ v → HS.Adj u v := by
              intro u v huv; by_contra hna
              have hind : ∀ p ∈ ({u, v} : Finset _), ∀ q ∈ ({u, v} : Finset _), ¬ HS.Adj p q := by
                intro p hp q hq hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
                · exact HS.loopless.irrefl _ hadj
                · exact hna hadj
                · exact hna hadj.symm
                · exact HS.loopless.irrefl _ hadj
              have := card_le_indepNum hind; rw [Finset.card_pair huv] at this; omega
            exact htfS {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c,
              hpair a b hab, hpair a c hac, hpair b c hbc, rfl⟩)
          exact hfrom_indep I hI (by omega)
        · -- `S.card ∈ {0, 1, 2, 4, 6}`: Staton `5 * |S| ≤ 14 * α` gives `5 * (|S| - α) ≤ 7 * (|S| / 2)`!
          have h5 : 5 * (S.card - I.card) ≤ 7 * (S.card / 2) := by
            rw [hIcard]; interval_cases hsc : S.card <;> omega
          exact hfrom_indep I hI h5
      · -- `S.card ≥ 7`: Staton `5 * |S| ≤ 14 * α` gives `5 * (|S| - α) ≤ 7 * (|S| / 2)`!
        have h5 : 5 * (S.card - I.card) ≤ 7 * (S.card / 2) := by
          rw [hIcard]
          by_cases hlt15 : S.card < 15
          · interval_cases hsc : S.card <;> omega
          · omega
        exact hfrom_indep I hI h5
  -- Assemble `U := U₀ ∪ ⋃ C, UC C`!
  choose UC hUC_sub hUC_card hUC_cov using hcomp_cover
  let U : Finset W := U₀ ∪ (Finset.univ : Finset HU.ConnectedComponent).biUnion UC
  have h5U_le : 5 * U.card ≤ 7 * M.card := by
    have hU_le : U.card ≤ U₀.card + ∑ C : HU.ConnectedComponent, (UC C).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h5sum : 5 * (∑ C : HU.ConnectedComponent, (UC C).card) ≤
        7 * (∑ C : HU.ConnectedComponent, (compSet C).card / 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun C _ => hUC_card C
    have h2div : 2 * (∑ C : HU.ConnectedComponent, (compSet C).card / 2) + oddComponents HU =
        ∑ C : HU.ConnectedComponent, (compSet C).card := by
      rw [Finset.mul_sum, ← hsum_odd_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases ho : Odd (compSet C).card
      · obtain ⟨k, hk⟩ := ho; simp only [show Odd (2 * k + 1) from ⟨k, rfl⟩, hk, ↓reduceIte]; omega
      · simp only [ho, ↓reduceIte]
        rw [Nat.not_odd_iff_even] at ho; obtain ⟨k, hk⟩ := ho; omega
    have hTB' : 2 * M.card + oddComponents HU = Fintype.card W + U₀.card := by
      rw [hMcard]; exact hTB
    have hM_eq_sum : M.card = U₀.card + ∑ C : HU.ConnectedComponent, (compSet C).card / 2 := by
      omega
    omega
  refine ⟨M, U, hM, hMpos, h5U_le, fun e he => ?_⟩
  have heDiff := (Finset.mem_filter.mp he).1
  have heL := (Finset.mem_sdiff.mp heDiff).1
  induction e using Sym2.ind with | h a b =>
  by_cases ha : a ∈ U₀
  · exact ⟨a, Finset.mem_union_left _ ha, Sym2.mem_mk_left a b⟩
  · by_cases hb : b ∈ U₀
    · exact ⟨b, Finset.mem_union_left _ hb, Sym2.mem_mk_right a b⟩
    · let C := HU.connectedComponentMk ⟨a, ha⟩
      have hab : L.Adj a b := SimpleGraph.mem_edgeFinset.mp heL
      have hall : ∀ v ∈ s(a, b), v ∈ compSet C := fun v hv => by
        rcases Sym2.mem_iff.mp hv with hva | hvb
        · rw [hva]; exact Finset.mem_image.mpr ⟨⟨a, ha⟩, mem_compVerts.mpr rfl, rfl⟩
        · rw [hvb]; exact Finset.mem_image.mpr ⟨⟨b, hb⟩, mem_compVerts.mpr
            (adj_same_comp (show HU.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).symm, rfl⟩
      obtain ⟨w, hwUC, hwe⟩ := hUC_cov C s(a, b) heDiff hall
      exact ⟨w, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, hwUC⟩), hwe⟩

/-- **Theorem 1.6(1) — Staton `5 / 14` Subcubic Link-Peeling Bound (`5τ ≤ 12ν`):**
Whenever every nonempty subfamily `H' ⊆ H` has a vertex `z` whose triangle link
`triLink G H' z` is nonempty, triangle-free, and subcubic (`Δ ≤ 3`),
`5 * tauUndir G H ≤ 12 * nuUndir G H`. -/
theorem subcubic_triangleFree_link_tuza_12_5 (G : SimpleGraph V) (H : Finset (UndirTri G))
    (hlink : ∀ H' ⊆ H, H'.Nonempty →
      ∃ z : V, (triLink G H' z).edgeFinset.Nonempty ∧
        (triLink G H' z).CliqueFree 3 ∧ ∀ v : V, (triLink G H' z).degree v ≤ 3) :
    5 * tauUndir G H ≤ 12 * nuUndir G H := by
  have hmain : ∀ (n : ℕ) (H' : Finset (UndirTri G)), H'.card = n → H' ⊆ H →
      5 * tauUndir G H' ≤ 12 * nuUndir G H' := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H' hcard hsub
      by_cases hne : H'.Nonempty
      · obtain ⟨z, hz_ne, hz_tf, hz_deg⟩ := hlink H' hsub hne
        have hwc := subcubic_triangleFree_has_twelve_fifths_linkCover (triLink G H' z) hz_ne hz_tf hz_deg
        obtain ⟨H'', p, hH''sub, hH''lt, _, htau, hnu⟩ :=
          weighted_link_matching_cover_reduction G H' z hwc
        have hih := ih H''.card (by omega) H'' rfl (hH''sub.trans hsub)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, tauUndir_empty, nuUndir_empty]
  exact hmain H.card H rfl Finset.Subset.rfl

/-! ### Theorem 1.6(2) — Explicit 21-Vertex Bridge-Lobe Obstruction `adv21` -/

/-- The 14 edges of `P₁₀ \ {(0, 5)}` on `Fin 10`. -/
def l10Edges : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
   (1, 6), (2, 7), (3, 8), (4, 9)]

/-- The lobe graph `P₁₀ \ {(0, 5)}` on `Fin 10`. -/
def l10Graph : SimpleGraph (Fin 10) where
  Adj u v := (u, v) ∈ l10Edges ∨ (v, u) ∈ l10Edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

/-- The 31 edges of the 21-vertex connected subcubic triangle-free obstruction `adv21`. -/
def adv21Edges : List (Fin 21 × Fin 21) :=
  l10Edges.map (fun p => (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) ++
  l10Edges.map (fun p => (⟨10 + p.1.val, by omega⟩, ⟨10 + p.2.val, by omega⟩)) ++
  [(0, 10), (5, 20), (20, 15)]

/-- Explicit 21-vertex connected subcubic triangle-free link obstruction `adv21`. -/
def adv21Graph : SimpleGraph (Fin 21) where
  Adj u v := (u, v) ∈ adv21Edges ∨ (v, u) ∈ adv21Edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

private def adv21AdjBool (u v : Fin 21) : Bool :=
  (u, v) ∈ adv21Edges || (v, u) ∈ adv21Edges

private lemma adv21Graph_adj_iff (u v : Fin 21) :
    adv21Graph.Adj u v ↔ adv21AdjBool u v = true := by
  simp [adv21Graph, adv21AdjBool]

private def genL10Matchings : List (Fin 10 × Fin 10) → List (Fin 10) → List (List (Fin 10 × Fin 10))
  | [], _ => [[]]
  | (u, v) :: rest, used =>
    let without := genL10Matchings rest used
    if !(u ∈ used) && !(v ∈ used) then
      without ++ (genL10Matchings rest (u :: v :: used)).map ((u, v) :: ·)
    else without

private def allL10Matchings : List (List (Fin 10 × Fin 10)) :=
  genL10Matchings l10Edges []

/-- Purely structural (zero `WellFounded.fix`, zero `Nat.bitwise`) bounded vertex-cover oracle:
returns `true` iff `es` can be covered by `cov` plus at most `k` additional vertices. -/
private def hasVCLe : Nat → List (Fin 10) → List (Fin 10 × Fin 10) → Bool
  | _, _, [] => true
  | 0, cov, (u, v) :: rest =>
    if u ∈ cov || v ∈ cov then hasVCLe 0 cov rest else false
  | k + 1, cov, (u, v) :: rest =>
    if u ∈ cov || v ∈ cov then hasVCLe (k + 1) cov rest
    else hasVCLe k (u :: cov) rest || hasVCLe k (v :: cov) rest

private lemma hasVCLe_of_cover (k : Nat) (cov : List (Fin 10)) (es : List (Fin 10 × Fin 10))
    (U : Finset (Fin 10))
    (hU : ∀ p ∈ es, p.1 ∈ cov ∨ p.2 ∈ cov ∨ p.1 ∈ U ∨ p.2 ∈ U)
    (hk : U.card ≤ k) : hasVCLe k cov es = true := by
  induction es generalizing k cov U with
  | nil => cases k <;> rfl
  | cons hd rest ih =>
    rcases hd with ⟨u, v⟩
    have hrest : ∀ p ∈ rest, p.1 ∈ cov ∨ p.2 ∈ cov ∨ p.1 ∈ U ∨ p.2 ∈ U :=
      fun p hp => hU p (List.mem_cons_of_mem _ hp)
    by_cases hcov : (u ∈ cov || v ∈ cov) = true
    · cases k with
      | zero => simp only [hasVCLe, hcov, ↓reduceIte]; exact ih 0 cov U hrest hk
      | succ k' => simp only [hasVCLe, hcov, ↓reduceIte]; exact ih (k' + 1) cov U hrest hk
    · have hcov_f : (u ∈ cov || v ∈ cov) = false := Bool.eq_false_iff.mpr hcov
      have hu_nc : u ∉ cov := fun h => hcov (by simp [h])
      have hv_nc : v ∉ cov := fun h => hcov (by simp [h])
      have huv_U : u ∈ U ∨ v ∈ U := by
        rcases hU (u, v) (List.mem_cons_self ..) with h | h | h | h
        · exact (hu_nc h).elim
        · exact (hv_nc h).elim
        · exact Or.inl h
        · exact Or.inr h
      have hpos : 0 < U.card := by
        rcases huv_U with hu | hv
        · exact Finset.card_pos.mpr ⟨u, hu⟩
        · exact Finset.card_pos.mpr ⟨v, hv⟩
      cases k with
      | zero => omega
      | succ k' =>
        simp only [hasVCLe, hcov_f, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        rcases huv_U with hu | hv
        · left
          refine ih k' (u :: cov) (U.erase u) (fun p hp => ?_) ?_
          · rcases hrest p hp with h | h | h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
            · by_cases hpu : p.1 = u
              · exact Or.inl (hpu ▸ List.mem_cons_self ..)
              · exact Or.inr (Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hpu, h⟩)))
            · by_cases hpu : p.2 = u
              · exact Or.inr (Or.inl (hpu ▸ List.mem_cons_self ..))
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hpu, h⟩)))
          · have := Finset.card_erase_add_one hu; omega
        · right
          refine ih k' (v :: cov) (U.erase v) (fun p hp => ?_) ?_
          · rcases hrest p hp with h | h | h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
            · by_cases hpv : p.1 = v
              · exact Or.inl (hpv ▸ List.mem_cons_self ..)
              · exact Or.inr (Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hpv, h⟩)))
            · by_cases hpv : p.2 = v
              · exact Or.inr (Or.inl (hpv ▸ List.mem_cons_self ..))
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hpv, h⟩)))
          · have := Finset.card_erase_add_one hv; omega

private def mlHasVert (ml : List (Fin 10 × Fin 10)) (x : Fin 10) : Bool :=
  ml.any fun p => p.1 == x || p.2 == x

private def checkLobeEntry (ml : List (Fin 10 × Fin 10)) (e0 e5 : Bool) : Bool :=
  if (e0 && mlHasVert ml 0) || (e5 && mlHasVert ml 5) then true
  else
    let inS (x : Fin 10) : Bool := mlHasVert ml x || (e0 && x == 0) || (e5 && x == 5)
    let conf := l10Edges.filter fun p => !(p ∈ ml) && (inS p.1 || inS p.2)
    let lhs := 2 * ml.length + (if e0 then 1 else 0) + (if e5 then 2 else 0)
    let needStrict := e0 || (!e5 && ml.length != 0 && !inS 5)
    let okMain :=
      if lhs == 0 && !needStrict then true
      else !hasVCLe (if needStrict then lhs / 2 else (lhs - 1) / 2) [] conf
    let ok5 :=
      if e5 || lhs < 2 then true
      else !hasVCLe ((lhs - 2) / 2) [5] conf
    okMain && ok5

private lemma allL10Matchings_check :
    allL10Matchings.all (fun ml =>
      checkLobeEntry ml false false && checkLobeEntry ml true false &&
      checkLobeEntry ml false true && checkLobeEntry ml true true) = true := by
  decide +kernel

private lemma genL10Matchings_complete (es : List (Fin 10 × Fin 10)) (M : Finset (Sym2 (Fin 10)))
    (hM : ∀ v : Fin 10, (M.filter fun e => v ∈ e).card ≤ 1)
    (hsub : ∀ e ∈ M, ∃ p ∈ es, s(p.1, p.2) = e)
    (hnodup : es.Pairwise fun p q => s(p.1, p.2) ≠ s(q.1, q.2))
    (used : List (Fin 10)) (hused : ∀ p ∈ es, s(p.1, p.2) ∈ M → p.1 ∉ used ∧ p.2 ∉ used) :
    ∃ ml ∈ genL10Matchings es used,
      ml.length = M.card ∧ (∀ p ∈ es, p ∈ ml ↔ s(p.1, p.2) ∈ M) ∧
      (∀ p ∈ ml, p ∈ es) := by
  induction es generalizing M used with
  | nil =>
    have hM0 : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      obtain ⟨p, hp, _⟩ := hsub e he; exact (List.not_mem_nil hp).elim
    subst hM0
    exact ⟨[], by simp [genL10Matchings], by simp, fun _ hp => (List.not_mem_nil hp).elim,
      fun _ hp => (List.not_mem_nil hp).elim⟩
  | cons hd rest ih =>
    rcases hd with ⟨u, v⟩
    obtain ⟨hhead_ne, hrest_pw⟩ := List.pairwise_cons.mp hnodup
    by_cases hmem : s(u, v) ∈ M
    · obtain ⟨hu_nu, hv_nu⟩ := hused (u, v) (List.mem_cons_self ..) hmem
      have hok : (!(u ∈ used) && !(v ∈ used)) = true := by simp [hu_nu, hv_nu]
      let M' := M.erase s(u, v)
      have hM' : ∀ w : Fin 10, (M'.filter fun e => w ∈ e).card ≤ 1 := fun w =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (hM w)
      have hsub' : ∀ e ∈ M', ∃ p ∈ rest, s(p.1, p.2) = e := by
        intro e he
        obtain ⟨hne, heM⟩ := Finset.mem_erase.mp he
        obtain ⟨p, hp, hpe⟩ := hsub e heM
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact (hne hpe.symm).elim
        · exact ⟨p, hpr, hpe⟩
      have hused' : ∀ p ∈ rest, s(p.1, p.2) ∈ M' → p.1 ∉ (u :: v :: used) ∧ p.2 ∉ (u :: v :: used) := by
        intro p hpr hpM'
        obtain ⟨hne, hpM⟩ := Finset.mem_erase.mp hpM'
        have hno : ∀ x : Fin 10, x ∈ s(p.1, p.2) → x ∈ s(u, v) → False := fun x hxp hxu => by
          have heq := Finset.card_le_one.mp (hM x) s(p.1, p.2) (Finset.mem_filter.mpr ⟨hpM, hxp⟩)
            s(u, v) (Finset.mem_filter.mpr ⟨hmem, hxu⟩)
          exact hne heq
        obtain ⟨h1, h2⟩ := hused p (List.mem_cons_of_mem _ hpr) hpM
        simp only [List.mem_cons, not_or]
        exact ⟨⟨fun h => hno p.1 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _),
                fun h => hno p.1 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _), h1⟩,
               ⟨fun h => hno p.2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _),
                fun h => hno p.2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _), h2⟩⟩
      obtain ⟨ml, hml_in, hml_len, hml_iff, hml_sub⟩ := ih M' hM' hsub' hrest_pw _ hused'
      refine ⟨(u, v) :: ml, ?_, ?_, ?_, ?_⟩
      · simp only [genL10Matchings, hok, ↓reduceIte, List.mem_append, List.mem_map]
        exact Or.inr ⟨ml, hml_in, rfl⟩
      · rw [List.length_cons, hml_len, Finset.card_erase_add_one hmem]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · simp [hmem]
        · have hne_uv : s(p.1, p.2) ≠ s(u, v) := (hhead_ne p hpr).symm
          have hne_p : p ≠ (u, v) := fun h => hne_uv (by rw [h])
          simp only [List.mem_cons, hne_p, false_or, hml_iff p hpr, M', Finset.mem_erase, hne_uv,
            ne_eq, not_false_eq_true, true_and]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hml_sub p hpm)
    · have hsub' : ∀ e ∈ M, ∃ p ∈ rest, s(p.1, p.2) = e := by
        intro e heM
        obtain ⟨p, hp, hpe⟩ := hsub e heM
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact (hmem (hpe ▸ heM)).elim
        · exact ⟨p, hpr, hpe⟩
      obtain ⟨ml, hml_in, hml_len, hml_iff, hml_sub⟩ :=
        ih M hM hsub' hrest_pw used (fun p hp => hused p (List.mem_cons_of_mem _ hp))
      refine ⟨ml, ?_, hml_len, ?_, fun p hp => List.mem_cons_of_mem _ (hml_sub p hp)⟩
      · dsimp only [genL10Matchings]; split_ifs
        · exact List.mem_append_left _ hml_in
        · exact hml_in
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · constructor
          · intro hin
            have hne := hhead_ne (u, v) (hml_sub (u, v) hin)
            exact (hne rfl).elim
          · intro hm; exact (hmem hm).elim
        · exact hml_iff p hpr

/-- **Theorem 1.6(2) — `adv21` Refutes Weight-2 `HasLinkMatchingCover`:**
The explicit 21-vertex graph `adv21Graph` is connected, subcubic (`Δ ≤ 3`), triangle-free,
and has NO nonempty matching `M` and vertex cover `U` of `confEdges adv21Graph M` with
`U.card ≤ M.card`. -/
theorem adv21_refutes_linkMatchingCover :
    adv21Graph.Connected ∧
    (∀ v : Fin 21, adv21Graph.degree v ≤ 3) ∧
    adv21Graph.CliqueFree 3 ∧
    ¬ HasLinkMatchingCover adv21Graph := by
  -- 1. Connectivity, subcubic degree `≤ 3`, and triangle-freeness via fast edge-list checks!
  have hsubcubic : ∀ v : Fin 21, adv21Graph.degree v ≤ 3 := by
    have hchk : (List.finRange 21).all (fun v =>
        ((List.finRange 21).filter fun w => adv21AdjBool v w).length <= 3) = true := by
      decide +kernel
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hle := List.all_eq_true.mp hchk v (List.mem_finRange v)
    simp only [decide_eq_true_eq] at hle
    have hsub : adv21Graph.neighborFinset v ⊆
        ((List.finRange 21).filter fun w => adv21AdjBool v w).toFinset := fun w hw => by
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨List.mem_finRange w, (adv21Graph_adj_iff v w).mp ((SimpleGraph.mem_neighborFinset ..).mp hw)⟩
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hle)
  have htf : adv21Graph.CliqueFree 3 := by
    have hchk3 : adv21Edges.all (fun p =>
        (List.finRange 21).all fun c =>
          !(adv21AdjBool p.1 c && adv21AdjBool p.2 c)) = true := by
      decide +kernel
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    have hacB := (adv21Graph_adj_iff a c).mp hac
    have hbcB := (adv21Graph_adj_iff b c).mp hbc
    rcases hab with h | h
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk3 (a, b) h) c (List.mem_finRange c)
      simp [hacB, hbcB] at h1
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk3 (b, a) h) c (List.mem_finRange c)
      simp [hbcB, hacB] at h1
  have hconn : adv21Graph.Connected := by
    have hreach : ∀ v : Fin 21, adv21Graph.Reachable 0 v := by
      -- Explicit parent tree rooted at 0 verified by `decide`!
      let parent : Fin 21 → Fin 21 := fun v => match v.val with
        | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0
        | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | 5 => 7
        | 10 => 0 | 11 => 10 | 12 => 11 | 13 => 12 | 14 => 10
        | 16 => 11 | 17 => 12 | 18 => 13 | 19 => 14 | 15 => 17
        | _ => 5
      let depth : Fin 21 → ℕ := fun v => match v.val with
        | 0 => 0 | 1 => 1 | 4 => 1 | 10 => 1
        | 2 => 2 | 6 => 2 | 9 => 2 | 11 => 2 | 14 => 2
        | 3 => 3 | 7 => 3 | 12 => 3 | 16 => 3 | 19 => 3
        | 8 => 4 | 5 => 4 | 13 => 4 | 17 => 4
        | _ => 5
      have hstep : ∀ v : Fin 21, v ≠ 0 → adv21AdjBool (parent v) v = true ∧ depth (parent v) < depth v := by
        decide +kernel
      have hind : ∀ (d : ℕ) (v : Fin 21), depth v = d → adv21Graph.Reachable 0 v := by
        intro d; induction d using Nat.strong_induction_on with
        | h d ih =>
          intro v hv
          by_cases h0 : v = 0
          · subst h0; exact SimpleGraph.Reachable.refl 0
          · obtain ⟨hadjB, hlt⟩ := hstep v h0
            have hadj : adv21Graph.Adj (parent v) v := (adv21Graph_adj_iff _ _).mpr hadjB
            exact (ih (depth (parent v)) (hv ▸ hlt) (parent v) rfl).trans hadj.reachable
      exact fun v => hind (depth v) v rfl
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  -- 2. Refutation of `HasLinkMatchingCover adv21Graph` via Lobe Inequality on `P₁₀ \ {(0, 5)}`!
  refine ⟨hconn, hsubcubic, htf, ?_⟩
  rintro ⟨M, U, hM, hMne, hUM, hUcov⟩
  -- Helper: lobe inequality for any lobe `(M_L, U_L, e0, e5)` on `l10Graph`.
  have hlobe : ∀ (M_L : Finset (Sym2 (Fin 10))) (U_L : Finset (Fin 10)) (e0 e5 : Bool),
      IsMatching l10Graph M_L →
      (e0 = true → ¬ IsCovered M_L 0) →
      (e5 = true → ¬ IsCovered M_L 5) →
      (∀ p ∈ l10Edges, s(p.1, p.2) ∉ M_L →
        (IsCovered M_L p.1 ∨ (e0 = true ∧ p.1 = 0) ∨ (e5 = true ∧ p.1 = 5) ∨
         IsCovered M_L p.2 ∨ (e0 = true ∧ p.2 = 0) ∨ (e5 = true ∧ p.2 = 5)) →
        p.1 ∈ U_L ∨ p.2 ∈ U_L) →
      2 * M_L.card + (if e0 then 1 else 0) + (if e5 then 2 else 0) ≤ 2 * U_L.card ∧
      (e0 = true → 2 * M_L.card + 1 + (if e5 then 2 else 0) < 2 * U_L.card) ∧
      (e5 = false → 5 ∈ U_L → 2 * M_L.card + (if e0 then 1 else 0) < 2 * U_L.card) ∧
      (e5 = false → 0 < M_L.card → ¬ IsCovered M_L 5 → 2 * M_L.card + (if e0 then 1 else 0) < 2 * U_L.card) := by
    intro M_L U_L e0 e5 hML he0 he5 hcovL
    have hsub : ∀ e ∈ M_L, ∃ p ∈ l10Edges, s(p.1, p.2) = e := by
      intro e he
      induction e using Sym2.ind with | h a b =>
      rcases SimpleGraph.mem_edgeFinset.mp (hML.1 he) with h | h
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, Sym2.eq_swap⟩
    have hnodup : l10Edges.Pairwise fun p q => s(p.1, p.2) ≠ s(q.1, q.2) := by decide
    obtain ⟨ml, hml_in, hml_len, hml_iff, hml_sub⟩ :=
      genL10Matchings_complete l10Edges M_L hML.2 hsub hnodup [] (fun _ _ _ => ⟨List.not_mem_nil, List.not_mem_nil⟩)
    have hchk_all := List.all_eq_true.mp allL10Matchings_check ml hml_in
    have hchk : checkLobeEntry ml e0 e5 = true := by
      cases e0 <;> cases e5 <;> simp_all
    have hmlVert_iff : ∀ x : Fin 10, mlHasVert ml x = true ↔ IsCovered M_L x := by
      intro x
      simp only [mlHasVert, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, IsCovered]
      constructor
      · rintro ⟨p, hpm, rfl | rfl⟩
        · exact ⟨s(p.1, p.2), (hml_iff p (hml_sub p hpm)).mp hpm, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(p.1, p.2), (hml_iff p (hml_sub p hpm)).mp hpm, Sym2.mem_mk_right _ _⟩
      · rintro ⟨e, heM, hxe⟩
        obtain ⟨p, hpe, rfl⟩ := hsub e heM
        exact ⟨p, (hml_iff p hpe).mpr heM, (Sym2.mem_iff.mp hxe).imp Eq.symm Eq.symm⟩
    have hcompat : ((e0 && mlHasVert ml 0) || (e5 && mlHasVert ml 5)) = false := by
      cases he0b : e0 <;> cases he5b : e5
      · rfl
      · simp only [Bool.false_and, Bool.true_and, Bool.false_or]
        exact Bool.eq_false_iff.mpr fun h => he5 he5b ((hmlVert_iff 5).mp h)
      · simp only [Bool.false_and, Bool.true_and, Bool.or_false]
        exact Bool.eq_false_iff.mpr fun h => he0 he0b ((hmlVert_iff 0).mp h)
      · rw [Bool.true_and, Bool.true_and, Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr fun h => he0 he0b ((hmlVert_iff 0).mp h),
          Bool.eq_false_iff.mpr fun h => he5 he5b ((hmlVert_iff 5).mp h)⟩
    dsimp only [checkLobeEntry] at hchk
    rw [hcompat] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    obtain ⟨hokMain, hok5⟩ := hchk
    let inS (x : Fin 10) : Bool := mlHasVert ml x || (e0 && x == 0) || (e5 && x == 5)
    let conf := l10Edges.filter fun p => !(p ∈ ml) && (inS p.1 || inS p.2)
    let lhs := 2 * ml.length + (if e0 then 1 else 0) + (if e5 then 2 else 0)
    let needStrict := e0 || (!e5 && ml.length != 0 && !inS 5)
    have hUL_cov : ∀ p ∈ conf, p.1 ∈ U_L ∨ p.2 ∈ U_L := by
      intro p hp
      obtain ⟨hpe, hcond⟩ := List.mem_filter.mp hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
        inS, beq_iff_eq] at hcond
      refine hcovL p hpe (fun hm => hcond.1 ((hml_iff p hpe).mpr hm)) ?_
      rcases hcond.2 with ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl ((hmlVert_iff p.1).mp h)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((hmlVert_iff p.2).mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    have hmain_bound : lhs ≤ 2 * U_L.card ∧ (needStrict = true → lhs < 2 * U_L.card) := by
      by_cases h0 : (lhs == 0 && !needStrict) = true
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h0
        exact ⟨by omega, fun h => absurd (h.symm.trans h0.2) (by decide)⟩
      · have h0' : ¬ ((lhs == 0) = true ∧ (!needStrict) = true) := fun ⟨h1, h2⟩ =>
          h0 (Bool.and_eq_true_iff.mpr ⟨h1, h2⟩)
        have hokMain' : hasVCLe (if needStrict then lhs / 2 else (lhs - 1) / 2) [] conf = false := by
          have hite : (if (lhs == 0) = true ∧ (!needStrict) = true then true
              else !hasVCLe (if needStrict then lhs / 2 else (lhs - 1) / 2) [] conf) = true := by
            convert hokMain using 2
          simp only [h0', ↓reduceIte] at hite
          simpa using hite
        have hgt : (if needStrict then lhs / 2 else (lhs - 1) / 2) < U_L.card := by
          by_contra hle; push Not at hle
          have ht := hasVCLe_of_cover _ [] conf U_L
            (fun p hp => Or.inr (Or.inr (hUL_cov p hp))) hle
          exact absurd (ht.symm.trans hokMain') (by decide)
        cases hns : needStrict <;> simp only [hns, Bool.false_eq_true, ↓reduceIte] at hgt
        · simp only [hns, Bool.not_false, Bool.and_true, beq_iff_eq] at h0
          exact ⟨by omega, fun h => absurd h (by decide)⟩
        · exact ⟨by omega, fun _ => by omega⟩
    have h5_bound : e5 = false → 5 ∈ U_L → lhs < 2 * U_L.card := by
      intro he5f h5U
      by_cases hlt2 : lhs < 2
      · have hpos : 1 ≤ U_L.card := Finset.card_pos.mpr ⟨5, h5U⟩
        omega
      · have hok5' : hasVCLe ((lhs - 2) / 2) [5] conf = false := by
          have hite : (if e5 = true ∨ lhs < 2 then true
              else !hasVCLe ((lhs - 2) / 2) [5] conf) = true := by
            convert hok5 using 2
            simp [lhs, Bool.or_eq_true]
          have hneg5 : ¬ (e5 = true ∨ lhs < 2) := by simp [he5f, hlt2]
          simp only [hneg5, ↓reduceIte] at hite
          simpa using hite
        have hgt : (lhs - 2) / 2 < (U_L.erase 5).card := by
          by_contra hle; push Not at hle
          have ht := hasVCLe_of_cover _ [5] conf (U_L.erase 5) (fun p hp => by
            rcases hUL_cov p hp with h1 | h2
            · by_cases h51 : p.1 = 5
              · exact Or.inl (by simp [h51])
              · exact Or.inr (Or.inr (Or.inl (Finset.mem_erase.mpr ⟨h51, h1⟩)))
            · by_cases h52 : p.2 = 5
              · exact Or.inr (Or.inl (by simp [h52]))
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨h52, h2⟩)))) hle
          exact absurd (ht.symm.trans hok5') (by decide)
        have hc := Finset.card_erase_add_one h5U
        omega
    refine ⟨by dsimp only [lhs] at hmain_bound; omega, fun he0t => ?_, fun he5f h5U => ?_,
      fun he5f hmpos hnc5 => ?_⟩
    · have hns : needStrict = true := by simp [needStrict, he0t]
      have h := hmain_bound.2 hns
      dsimp only [lhs] at h; simp only [he0t, ↓reduceIte] at h; omega
    · have h := h5_bound he5f h5U
      dsimp only [lhs] at h; simp only [he5f, Bool.false_eq_true, ↓reduceIte, add_zero] at h; omega
    · have hns : needStrict = true := by
        have hin5f : inS 5 = false := by
          dsimp only [inS]; rw [he5f]
          have hm5 : mlHasVert ml 5 = false := Bool.eq_false_iff.mpr fun h => hnc5 ((hmlVert_iff 5).mp h)
          rw [hm5]; simp
        have hne0 : (ml.length != 0) = true := by rw [hml_len, bne_iff_ne]; omega
        simp [needStrict, he5f, hne0, hin5f]
      have h := hmain_bound.2 hns
      dsimp only [lhs] at h; simp only [he5f, Bool.false_eq_true, ↓reduceIte, add_zero] at h; omega
  -- Split `M` and `U` across Lobe A (`0..9`), Lobe B (`10..19`), and vertex `20` + 3 bridges!
  let embA (i : Fin 10) : Fin 21 := ⟨i.val, by omega⟩
  let embB (i : Fin 10) : Fin 21 := ⟨10 + i.val, by omega⟩
  let M_A : Finset (Sym2 (Fin 10)) := l10Graph.edgeFinset.filter fun e => e.map embA ∈ M
  let M_B : Finset (Sym2 (Fin 10)) := l10Graph.edgeFinset.filter fun e => e.map embB ∈ M
  let U_A : Finset (Fin 10) := Finset.univ.filter fun i => embA i ∈ U
  let U_B : Finset (Fin 10) := Finset.univ.filter fun i => embB i ∈ U
  let e0 : Bool := decide (s((0 : Fin 21), (10 : Fin 21)) ∈ M)
  let e5A : Bool := decide (s((5 : Fin 21), (20 : Fin 21)) ∈ M)
  let e5B : Bool := decide (s((20 : Fin 21), (15 : Fin 21)) ∈ M)
  let u20 : Bool := decide ((20 : Fin 21) ∈ U)
  have hembA_inj : Function.Injective embA := fun a b h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [embA] at hv; exact hv)
  have hembB_inj : Function.Injective embB := fun a b h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [embB] at hv; omega)
  have hMA_match : IsMatching l10Graph M_A := by
    refine ⟨by dsimp only [M_A]; exact Finset.filter_subset _ _, fun v => ?_⟩
    calc (M_A.filter fun e => v ∈ e).card
        ≤ (M.filter fun e => embA v ∈ e).card := Finset.card_le_card_of_injOn (Sym2.map embA)
            (fun e he => by
              obtain ⟨heA, hve⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heA).2, Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩)
            (fun _ _ _ _ h => Sym2.map.injective hembA_inj h)
      _ ≤ 1 := hM.2 (embA v)
  have hMB_match : IsMatching l10Graph M_B := by
    refine ⟨by dsimp only [M_B]; exact Finset.filter_subset _ _, fun v => ?_⟩
    calc (M_B.filter fun e => v ∈ e).card
        ≤ (M.filter fun e => embB v ∈ e).card := Finset.card_le_card_of_injOn (Sym2.map embB)
            (fun e he => by
              obtain ⟨heB, hve⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heB).2, Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩)
            (fun _ _ _ _ h => Sym2.map.injective hembB_inj h)
      _ ≤ 1 := hM.2 (embB v)
  -- Vertex `20` can be incident to at most ONE of `e5A`, `e5B`.
  have hnot_both5 : ¬ (e5A = true ∧ e5B = true) := by
    rintro ⟨hA, hB⟩
    have h1 : s((5 : Fin 21), (20 : Fin 21)) ∈ M := of_decide_eq_true hA
    have h2 : s((20 : Fin 21), (15 : Fin 21)) ∈ M := of_decide_eq_true hB
    have heq := hM.edge_unique h1 h2 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    exact absurd heq (by decide)
  -- Cardinality split for `U` and `M`:
  have hU_split : U_A.card + U_B.card + (if u20 then 1 else 0) = U.card := by
    have hpart : U = U_A.image embA ∪ U_B.image embB ∪ (if u20 then {(20 : Fin 21)} else ∅) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_image, U_A, U_B, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hv
        by_cases h10 : v.val < 10
        · exact Or.inl (Or.inl ⟨⟨v.val, h10⟩, hv, Fin.ext rfl⟩)
        · by_cases h20 : v.val < 20
          · have hveq : embB ⟨v.val - 10, by omega⟩ = v := Fin.ext (by dsimp only [embB]; omega)
            exact Or.inl (Or.inr ⟨⟨v.val - 10, by omega⟩, hveq.symm ▸ hv, hveq⟩)
          · have hv20 : v = 20 := Fin.ext (by omega)
            subst hv20; right
            have hu : u20 = true := decide_eq_true hv
            simp [hu]
      · rintro ((⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) | h)
        · exact h
        · exact h
        · split_ifs at h with hu
          · rw [Finset.mem_singleton.mp h]; exact of_decide_eq_true hu
          · exact (Finset.notMem_empty _ h).elim
    have hd1 : Disjoint (U_A.image embA) (U_B.image embB) := Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, h⟩ := Finset.mem_image.mp h2
      have := congrArg Fin.val h; dsimp only [embA, embB] at this; omega
    have hd2 : Disjoint (U_A.image embA ∪ U_B.image embB) (if u20 then {(20 : Fin 21)} else ∅) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        split_ifs at h2
        · have hv20 := Finset.mem_singleton.mp h2
          rcases Finset.mem_union.mp h1 with ha | hb
          · obtain ⟨a, _, h⟩ := Finset.mem_image.mp ha
            have := congrArg Fin.val (h.trans hv20); dsimp only [embA] at this; omega
          · obtain ⟨b, _, h⟩ := Finset.mem_image.mp hb
            have := congrArg Fin.val (h.trans hv20); dsimp only [embB] at this; omega
        · exact Finset.notMem_empty _ h2
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ hembA_inj, Finset.card_image_of_injective _ hembB_inj]
    split_ifs <;> simp
  have hM_split : M.card = M_A.card + M_B.card + (if e0 then 1 else 0) +
      (if e5A then 1 else 0) + (if e5B then 1 else 0) := by
    let br : Finset (Sym2 (Fin 21)) :=
      (if e0 then {s((0 : Fin 21), 10)} else ∅) ∪
      (if e5A then {s((5 : Fin 21), 20)} else ∅) ∪
      (if e5B then {s((20 : Fin 21), 15)} else ∅)
    have hpart : M = M_A.image (Sym2.map embA) ∪ M_B.image (Sym2.map embB) ∪ br := by
      ext e
      simp only [Finset.mem_union, Finset.mem_image, M_A, M_B, Finset.mem_filter, br]
      constructor
      · intro heM
        induction e using Sym2.ind with | h x y =>
        have hxy : adv21Graph.Adj x y := SimpleGraph.mem_edgeFinset.mp (hM.1 heM)
        have hcases : (∃ p ∈ l10Edges, s(x, y) = s(embA p.1, embA p.2)) ∨
            (∃ p ∈ l10Edges, s(x, y) = s(embB p.1, embB p.2)) ∨
            s(x, y) = s((0 : Fin 21), 10) ∨ s(x, y) = s((5 : Fin 21), 20) ∨
            s(x, y) = s((20 : Fin 21), 15) := by
          rcases hxy with h | h <;>
          · simp only [adv21Edges, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
              or_false] at h
            rcases h with (⟨p, hp, heq⟩ | ⟨p, hp, heq⟩) | (heq | heq | heq)
            · left; refine ⟨p, hp, ?_⟩
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq
              rw [← h1, ← h2]; try exact Sym2.eq_swap
            · right; left; refine ⟨p, hp, ?_⟩
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq
              rw [← h1, ← h2]; try exact Sym2.eq_swap
            · right; right; left
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq
              rw [h1, h2]; try exact Sym2.eq_swap
            · right; right; right; left
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq
              rw [h1, h2]; try exact Sym2.eq_swap
            · right; right; right; right
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq
              rw [h1, h2]; try exact Sym2.eq_swap
        rcases hcases with ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩ | hpe | hpe | hpe
        · left; left
          exact ⟨s(p.1, p.2), ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inl hp),
            by simpa [hpe] using heM⟩, by simpa using hpe.symm⟩
        · left; right
          exact ⟨s(p.1, p.2), ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inl hp),
            by simpa [hpe] using heM⟩, by simpa using hpe.symm⟩
        · right; left; left
          have ht : e0 = true := decide_eq_true (hpe ▸ heM); simp [ht, hpe]
        · right; left; right
          have ht : e5A = true := decide_eq_true (hpe ▸ heM); simp [ht, hpe]
        · right; right
          have ht : e5B = true := decide_eq_true (hpe ▸ heM); simp [ht, hpe]
      · rintro ((⟨_, ⟨_, hm⟩, rfl⟩ | ⟨_, ⟨_, hm⟩, rfl⟩) | ((h | h) | h))
        · exact hm
        · exact hm
        · split_ifs at h with ht
          · rw [Finset.mem_singleton.mp h]; exact of_decide_eq_true ht
          · exact (Finset.notMem_empty _ h).elim
        · split_ifs at h with ht
          · rw [Finset.mem_singleton.mp h]; exact of_decide_eq_true ht
          · exact (Finset.notMem_empty _ h).elim
        · split_ifs at h with ht
          · rw [Finset.mem_singleton.mp h]; exact of_decide_eq_true ht
          · exact (Finset.notMem_empty _ h).elim
    have hdisj_AB : Disjoint (M_A.image (Sym2.map embA)) (M_B.image (Sym2.map embB)) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h2
        induction e₁ using Sym2.ind with | h a₁ b₁ =>
        induction e₂ using Sym2.ind with | h a₂ b₂ =>
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
          (have := congrArg Fin.val h; dsimp only [embA, embB] at this; omega)
    have hdisj_br : Disjoint (M_A.image (Sym2.map embA) ∪ M_B.image (Sym2.map embB)) br :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hbr : e = s((0 : Fin 21), 10) ∨ e = s((5 : Fin 21), 20) ∨ e = s((20 : Fin 21), 15) := by
          dsimp only [br] at h2
          rcases Finset.mem_union.mp h2 with h2' | h2'
          · rcases Finset.mem_union.mp h2' with h | h <;> split_ifs at h
            · exact Or.inl (Finset.mem_singleton.mp h)
            · exact (Finset.notMem_empty _ h).elim
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
            · exact (Finset.notMem_empty _ h).elim
          · split_ifs at h2'
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp h2'))
            · exact (Finset.notMem_empty _ h2').elim
        rcases Finset.mem_union.mp h1 with hA | hB
        · obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hA
          induction e₁ using Sym2.ind with | h a b =>
          rcases hbr with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
            (have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; dsimp only [embA] at *; omega)
        · obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hB
          induction e₂ using Sym2.ind with | h a b =>
          rcases hbr with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
            (have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; dsimp only [embB] at *; omega)
    have hbr_card : br.card = (if e0 then 1 else 0) + (if e5A then 1 else 0) + (if e5B then 1 else 0) := by
      dsimp only [br]
      have hd1 : Disjoint (if e0 then ({s((0 : Fin 21), 10)} : Finset (Sym2 (Fin 21))) else ∅)
          (if e5A then {s((5 : Fin 21), 20)} else ∅) := by
        split_ifs <;> simp [show s((0 : Fin 21), 10) ≠ s((5 : Fin 21), 20) by decide]
      have hd2 : Disjoint ((if e0 then ({s((0 : Fin 21), 10)} : Finset (Sym2 (Fin 21))) else ∅) ∪
          (if e5A then {s((5 : Fin 21), 20)} else ∅))
          (if e5B then {s((20 : Fin 21), 15)} else ∅) := by
        split_ifs <;> simp [show s((0 : Fin 21), 10) ≠ s((20 : Fin 21), 15) by decide,
          show s((5 : Fin 21), 20) ≠ s((20 : Fin 21), 15) by decide]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      split_ifs <;> simp
    rw [hpart, Finset.card_union_of_disjoint hdisj_br, Finset.card_union_of_disjoint hdisj_AB,
      Finset.card_image_of_injective _ (Sym2.map.injective hembA_inj),
      Finset.card_image_of_injective _ (Sym2.map.injective hembB_inj), hbr_card]
    omega
  -- Instantiate `hlobe` on Lobe A and Lobe B!
  have hcovA : ∀ p ∈ l10Edges, s(p.1, p.2) ∉ M_A →
      (IsCovered M_A p.1 ∨ (e0 = true ∧ p.1 = 0) ∨ (e5A = true ∧ p.1 = 5) ∨
       IsCovered M_A p.2 ∨ (e0 = true ∧ p.2 = 0) ∨ (e5A = true ∧ p.2 = 5)) →
      p.1 ∈ U_A ∨ p.2 ∈ U_A := by
    intro p hpe hpnotM hcov_or
    have hadj : adv21Graph.Adj (embA p.1) (embA p.2) :=
      Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hpe, rfl⟩)))
    have hnotM21 : s(embA p.1, embA p.2) ∉ M := fun hm =>
      hpnotM (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inl hpe), by simpa using hm⟩)
    have hcov21 : IsCovered M (embA p.1) ∨ IsCovered M (embA p.2) := by
      rcases hcov_or with ⟨e, he, hx⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, he, hx⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e.map embA, (Finset.mem_filter.mp he).2, Sym2.mem_map.mpr ⟨p.1, hx, rfl⟩⟩
      · exact Or.inl ⟨s(0, 10), of_decide_eq_true h1, by rw [h2]; exact Sym2.mem_mk_left _ _⟩
      · exact Or.inl ⟨s(5, 20), of_decide_eq_true h1, by rw [h2]; exact Sym2.mem_mk_left _ _⟩
      · exact Or.inr ⟨e.map embA, (Finset.mem_filter.mp he).2, Sym2.mem_map.mpr ⟨p.2, hx, rfl⟩⟩
      · exact Or.inr ⟨s(0, 10), of_decide_eq_true h1, by rw [h2]; exact Sym2.mem_mk_left _ _⟩
      · exact Or.inr ⟨s(5, 20), of_decide_eq_true h1, by rw [h2]; exact Sym2.mem_mk_left _ _⟩
    have hconf : s(embA p.1, embA p.2) ∈ confEdges adv21Graph M :=
      mem_confEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hnotM21,
        hcov21.elim (fun h => ⟨embA p.1, Sym2.mem_mk_left _ _, h⟩)
          (fun h => ⟨embA p.2, Sym2.mem_mk_right _ _, h⟩)⟩
    obtain ⟨w, hwU, hwe⟩ := hUcov _ hconf
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩)
  have hcovB : ∀ p ∈ l10Edges, s(p.1, p.2) ∉ M_B →
      (IsCovered M_B p.1 ∨ (e0 = true ∧ p.1 = 0) ∨ (e5B = true ∧ p.1 = 5) ∨
       IsCovered M_B p.2 ∨ (e0 = true ∧ p.2 = 0) ∨ (e5B = true ∧ p.2 = 5)) →
      p.1 ∈ U_B ∨ p.2 ∈ U_B := by
    intro p hpe hpnotM hcov_or
    have hadj : adv21Graph.Adj (embB p.1) (embB p.2) :=
      Or.inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hpe, rfl⟩)))
    have hnotM21 : s(embB p.1, embB p.2) ∉ M := fun hm =>
      hpnotM (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inl hpe), by simpa using hm⟩)
    have hcov21 : IsCovered M (embB p.1) ∨ IsCovered M (embB p.2) := by
      rcases hcov_or with ⟨e, he, hx⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, he, hx⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e.map embB, (Finset.mem_filter.mp he).2, Sym2.mem_map.mpr ⟨p.1, hx, rfl⟩⟩
      · exact Or.inl ⟨s(0, 10), of_decide_eq_true h1, by rw [h2]; exact Sym2.mem_mk_right _ _⟩
      · exact Or.inl ⟨s(20, 15), of_decide_eq_true h1, by rw [h2]; exact Sym2.mem_mk_right _ _⟩
      · exact Or.inr ⟨e.map embB, (Finset.mem_filter.mp he).2, Sym2.mem_map.mpr ⟨p.2, hx, rfl⟩⟩
      · exact Or.inr ⟨s(0, 10), of_decide_eq_true h1, by rw [h2]; exact Sym2.mem_mk_right _ _⟩
      · exact Or.inr ⟨s(20, 15), of_decide_eq_true h1, by rw [h2]; exact Sym2.mem_mk_right _ _⟩
    have hconf : s(embB p.1, embB p.2) ∈ confEdges adv21Graph M :=
      mem_confEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hnotM21,
        hcov21.elim (fun h => ⟨embB p.1, Sym2.mem_mk_left _ _, h⟩)
          (fun h => ⟨embB p.2, Sym2.mem_mk_right _ _, h⟩)⟩
    obtain ⟨w, hwU, hwe⟩ := hUcov _ hconf
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩)
  have hA := hlobe M_A U_A e0 e5A hMA_match
    (fun h ⟨e, he, h0e⟩ => by
      have heq := hM.edge_unique (Finset.mem_filter.mp he).2 (of_decide_eq_true h)
        (Sym2.mem_map.mpr ⟨0, h0e, rfl⟩) (Sym2.mem_mk_left _ _)
      induction e using Sym2.ind with | h a b =>
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hv := congrArg Fin.val h2; dsimp only [embA] at hv; omega
      · have hv := congrArg Fin.val h1; dsimp only [embA] at hv; omega)
    (fun h ⟨e, he, h5e⟩ => by
      have heq := hM.edge_unique (Finset.mem_filter.mp he).2 (of_decide_eq_true h)
        (Sym2.mem_map.mpr ⟨5, h5e, rfl⟩) (Sym2.mem_mk_left _ _)
      induction e using Sym2.ind with | h a b =>
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hv := congrArg Fin.val h2; dsimp only [embA] at hv; omega
      · have hv := congrArg Fin.val h1; dsimp only [embA] at hv; omega)
    hcovA
  have hB := hlobe M_B U_B e0 e5B hMB_match
    (fun h ⟨e, he, h0e⟩ => by
      have heq := hM.edge_unique (Finset.mem_filter.mp he).2 (of_decide_eq_true h)
        (Sym2.mem_map.mpr ⟨0, h0e, rfl⟩) (Sym2.mem_mk_right _ _)
      induction e using Sym2.ind with | h a b =>
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hv := congrArg Fin.val h1; dsimp only [embB] at hv; omega
      · have hv := congrArg Fin.val h2; dsimp only [embB] at hv; omega)
    (fun h ⟨e, he, h5e⟩ => by
      have heq := hM.edge_unique (Finset.mem_filter.mp he).2 (of_decide_eq_true h)
        (Sym2.mem_map.mpr ⟨5, h5e, rfl⟩) (Sym2.mem_mk_right _ _)
      induction e using Sym2.ind with | h a b =>
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hv := congrArg Fin.val h1; dsimp only [embB] at hv; omega
      · have hv := congrArg Fin.val h2; dsimp only [embB] at hv; omega)
    hcovB
  -- Combine the two lobe inequalities: forces `u20 = false`, `e0 = false`, `e5A = false`, `e5B = false`!
  have hu20f : u20 = false := by
    cases h : u20
    · rfl
    · have hA1 := hA.1; have hB1 := hB.1
      simp only [h, ↓reduceIte] at hU_split
      cases he0 : e0 <;> cases h5A : e5A <;> cases h5B : e5B <;>
        simp only [he0, h5A, h5B, Bool.false_eq_true, ↓reduceIte] at hA1 hB1 hM_split <;> omega
  have he0f : e0 = false := by
    cases h : e0
    · rfl
    · have h1 := hA.2.1 h
      have h2 := hB.1
      simp only [h, ↓reduceIte] at h1 h2 hM_split
      cases h5A : e5A <;> cases h5B : e5B <;>
        simp only [h5A, h5B, Bool.false_eq_true, ↓reduceIte] at h1 h2 hM_split <;> omega
  have he5Af : e5A = false := by
    cases h : e5A
    · rfl
    · have h5Bf : e5B = false := Bool.eq_false_iff.mpr fun h2 => hnot_both5 ⟨h, h2⟩
      have hconf : s((20 : Fin 21), 15) ∈ confEdges adv21Graph M :=
        mem_confEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inl (by decide)),
          fun hm => Bool.false_ne_true (h5Bf.symm.trans (decide_eq_true hm)),
          ⟨20, Sym2.mem_mk_left _ _, ⟨s(5, 20), of_decide_eq_true h, Sym2.mem_mk_right _ _⟩⟩⟩
      obtain ⟨w, hwU, hwe⟩ := hUcov _ hconf
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact absurd (hu20f.symm.trans (decide_eq_true hwU)) (by decide)
      · have h5UB : (5 : Fin 10) ∈ U_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩
        have hltB := hB.2.2.1 h5Bf h5UB
        have hA1 := hA.1
        simp only [h, h5Bf, he0f, Bool.false_eq_true, ↓reduceIte, add_zero] at hA1 hltB hM_split
        omega
  have he5Bf : e5B = false := by
    cases h : e5B
    · rfl
    · have hconf : s((5 : Fin 21), 20) ∈ confEdges adv21Graph M :=
        mem_confEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inl (by decide)),
          fun hm => Bool.false_ne_true (he5Af.symm.trans (decide_eq_true hm)),
          ⟨20, Sym2.mem_mk_right _ _, ⟨s(20, 15), of_decide_eq_true h, Sym2.mem_mk_left _ _⟩⟩⟩
      obtain ⟨w, hwU, hwe⟩ := hUcov _ hconf
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · have h5UA : (5 : Fin 10) ∈ U_A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩
        have hltA := hA.2.2.1 he5Af h5UA
        have hB1 := hB.1
        simp only [h, he5Af, he0f, Bool.false_eq_true, ↓reduceIte, add_zero] at hB1 hltA hM_split
        omega
      · exact absurd (hu20f.symm.trans (decide_eq_true hwU)) (by decide)
  -- Now `e0 = e5A = e5B = u20 = false`, and `M.Nonempty` forces `0 < M_A.card ∨ 0 < M_B.card`!
  have hMpos_card : 0 < M.card := Finset.card_pos.mpr hMne
  rw [he0f, he5Af] at hA
  rw [he0f, he5Bf] at hB
  rw [he0f, he5Af, he5Bf] at hM_split
  rw [hu20f] at hU_split
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hA hB hM_split hU_split
  have hor : 0 < M_A.card ∨ 0 < M_B.card := by omega
  rcases hor with hposA | hposB
  · have hcov5 : IsCovered M_A 5 := by
      by_contra hnc; have := hA.2.2.2 trivial hposA hnc; omega
    obtain ⟨e, heMA, h5e⟩ := hcov5
    have hconf : s((5 : Fin 21), 20) ∈ confEdges adv21Graph M :=
      mem_confEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inl (by decide)),
        fun hm => Bool.false_ne_true (he5Af.symm.trans (decide_eq_true hm)),
        ⟨5, Sym2.mem_mk_left _ _, ⟨e.map embA, (Finset.mem_filter.mp heMA).2,
          Sym2.mem_map.mpr ⟨5, h5e, rfl⟩⟩⟩⟩
    obtain ⟨w, hwU, hwe⟩ := hUcov _ hconf
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · have hlt := hA.2.2.1 trivial (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩); omega
    · exact absurd (hu20f.symm.trans (decide_eq_true hwU)) (by decide)
  · have hcov5 : IsCovered M_B 5 := by
      by_contra hnc; have := hB.2.2.2 trivial hposB hnc; omega
    obtain ⟨e, heMB, h5e⟩ := hcov5
    have hconf : s((20 : Fin 21), 15) ∈ confEdges adv21Graph M :=
      mem_confEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inl (by decide)),
        fun hm => Bool.false_ne_true (he5Bf.symm.trans (decide_eq_true hm)),
        ⟨15, Sym2.mem_mk_right _ _, ⟨e.map embB, (Finset.mem_filter.mp heMB).2,
          Sym2.mem_map.mpr ⟨5, h5e, rfl⟩⟩⟩⟩
    obtain ⟨w, hwU, hwe⟩ := hUcov _ hconf
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact absurd (hu20f.symm.trans (decide_eq_true hwU)) (by decide)
    · have hlt := hB.2.2.1 trivial (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩); omega

end TheoremOneSixSubcubicLinkAndAdv21

/-! ## Section 5: Theorem 1.4 — Girth-7 Link Product, `mcGeeP3`, Exact Gap `sup = 2`, & Dense Bound -/

section TheoremOneFourIntegralityGap

/-- Girth at least `7`: no simple cycle of length `3, 4, 5`, or `6`. -/
def HasGirthAtLeastSeven {V : Type*} (H : SimpleGraph V) : Prop :=
  (∀ a b c : V, H.Adj a b → H.Adj b c → H.Adj c a → False) ∧
  (∀ a b c d : V, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → False) ∧
  (∀ f : Fin 5 → V, Function.Injective f →
    (∀ i : Fin 5, H.Adj (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)) → False) ∧
  (∀ f : Fin 6 → V, Function.Injective f →
    (∀ i : Fin 6, H.Adj (f i) (f ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)) → False)

/-- Girth-7 link product `H ⋉ L` on `V` given a `d`-regular base graph `H`, a link graph `L` on
`Fin d`, and neighborhood bijections `emb v : Fin d ≃ {u : V // H.Adj v u}`. -/
def girthLinkProduct {V : Type*} {d : ℕ} (H : SimpleGraph V) (L : SimpleGraph (Fin d))
    (emb : ∀ v : V, Fin d ≃ {u : V // H.Adj v u}) : SimpleGraph V where
  Adj x y := H.Adj x y ∨ ∃ (v : V) (i j : Fin d), L.Adj i j ∧ (emb v i).1 = x ∧ (emb v j).1 = y
  symm := ⟨fun x y h => by
    rcases h with h | ⟨v, i, j, hij, rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨v, j, i, hij.symm, rfl, rfl⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨v, i, j, hij, hi, hj⟩
    · exact H.loopless.irrefl x h
    · exact L.ne_of_adj hij ((emb v).injective (Subtype.ext (hi.trans hj.symm)))⟩

/-- Every finite simple graph `F` satisfies `|V(F)| ≤ |E(F)| + α(F)` (spanning-forest + component
independent-set selector). -/
private lemma card_le_edges_add_indepNum {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) :
    Fintype.card W ≤ F.edgeFinset.card + indepNum F := by
  -- Proof by strong induction on `|E(F)|`: show `|V| ≤ |E| + |comps(F)|` and `|comps(F)| ≤ α(F)`.
  have hcomp_le_indep : Fintype.card F.ConnectedComponent ≤ indepNum F := by
    have hpick : ∀ C : F.ConnectedComponent, ∃ v : W, F.connectedComponentMk v = C :=
      fun C => Quot.exists_rep C
    let rep (C : F.ConnectedComponent) : W := (hpick C).choose
    have hrep_inj : Function.Injective rep := fun C₁ C₂ h => by
      have h1 := (hpick C₁).choose_spec
      have h2 := (hpick C₂).choose_spec
      dsimp only [rep] at h
      rw [← h1, h, h2]
    let I : Finset W := Finset.univ.image rep
    have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hv
      have hsame : C₁ = C₂ :=
        (hpick C₁).choose_spec.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
          (hpick C₂).choose_spec)
      subst hsame; exact F.loopless.irrefl _ hadj
    calc Fintype.card F.ConnectedComponent = I.card := by
          rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ]
      _ ≤ indepNum F := card_le_indepNum hI_ind
  -- Prove `|V| ≤ |E| + |comps(F)|` by induction on `|E|`:
  have hforest : ∀ (m : ℕ) (G : SimpleGraph W), G.edgeFinset.card = m →
      Fintype.card W ≤ m + Fintype.card G.ConnectedComponent := by
    intro m
    induction m with
    | zero =>
      intro G h0
      have hno : ∀ u v : W, ¬ G.Adj u v := fun u v hadj => by
        have hm : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty _ hm
      have hinj : Function.Injective G.connectedComponentMk := fun u v heq => by
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
        cases w with
        | nil => rfl
        | @cons _ b _ hadj _ => exact (hno u b hadj).elim
      simpa using Fintype.card_le_of_injective G.connectedComponentMk hinj
    | succ m ih =>
      intro G hm
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
      generalize he₀_ind : e₀ = e₀'
      induction e₀' using Sym2.ind with | h a b =>
      let G' : SimpleGraph W := G.deleteEdges {e₀}
      have hG'_card : G'.edgeFinset.card = m := by
        have hsub : G'.edgeFinset = G.edgeFinset.erase e₀ := by
          ext e; simp [G', SimpleGraph.edgeFinset, SimpleGraph.deleteEdges, Finset.mem_erase, and_comm]
        rw [hsub, Finset.card_erase_of_mem he₀, hm]; omega
      have hih := ih G' (by convert hG'_card)
      -- Deleting 1 edge increases `#(components)` by at most `1` (`G.ConnectedComponent` surjects
      -- from `G'.ConnectedComponent`, merging at most the two components of `a` and `b`)!
      have hcomp_step : Fintype.card G'.ConnectedComponent ≤ Fintype.card G.ConnectedComponent + 1 := by
        let q : G'.ConnectedComponent → G.ConnectedComponent :=
          SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {e₀}))
        have hq_surj : Function.Surjective q := fun C => by
          obtain ⟨v, rfl⟩ := Quot.exists_rep C
          exact ⟨G'.connectedComponentMk v, rfl⟩
        -- Any two components `C₁ ≠ C₂` of `G'` with `q C₁ = q C₂` must be `{mk a, mk b}`!
        have hfib : ∀ C₁ C₂ : G'.ConnectedComponent, q C₁ = q C₂ → C₁ ≠ C₂ →
            C₁ = G'.connectedComponentMk a ∨ C₁ = G'.connectedComponentMk b := by
          intro C₁ C₂ hqeq hne
          obtain ⟨u, rfl⟩ := Quot.exists_rep C₁
          obtain ⟨v, rfl⟩ := Quot.exists_rep C₂
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hqeq
          -- Walk `w` in `G` from `u` to `v` MUST use edge `e₀ = s(a, b)` (else valid in `G'`!).
          have hfirst : ∀ {x y : W} (p : G.Walk x y),
              ¬ G'.Reachable x y →
              G'.Reachable x a ∨ G'.Reachable x b := by
            intro x y p
            induction p with
            | nil => intro h; exact (h (SimpleGraph.Reachable.refl _)).elim
            | @cons x z y hxz p' ihp =>
              intro hnr
              by_cases heq : s(x, z) = e₀
              · rcases Sym2.eq_iff.mp (heq.trans he₀_ind) with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact Or.inl (SimpleGraph.Reachable.refl _)
                · exact Or.inr (SimpleGraph.Reachable.refl _)
              · have hadj' : G'.Adj x z := ⟨hxz, fun h => heq (Set.mem_singleton_iff.mp h.1)⟩
                have hnr' : ¬ G'.Reachable z y := fun hzy => hnr (hadj'.reachable.trans hzy)
                rcases ihp hnr' with hza | hzb
                · exact Or.inl (hadj'.reachable.trans hza)
                · exact Or.inr (hadj'.reachable.trans hzb)
          have hnr : ¬ G'.Reachable u v := fun h => hne (SimpleGraph.ConnectedComponent.eq.mpr h)
          rcases hfirst w hnr with hua | hub
          · exact Or.inl (SimpleGraph.ConnectedComponent.eq.mpr hua)
          · exact Or.inr (SimpleGraph.ConnectedComponent.eq.mpr hub)
        -- Removing at most 1 component (`mk b`) makes `q` injective!
        let S : Finset G'.ConnectedComponent := Finset.univ.erase (G'.connectedComponentMk b)
        have hq_injS : Set.InjOn q S := by
          intro C₁ h1 C₂ h2 hqeq
          by_contra hne
          have h1ne : C₁ ≠ G'.connectedComponentMk b := (Finset.mem_erase.mp (Finset.mem_coe.mp h1)).1
          have h2ne : C₂ ≠ G'.connectedComponentMk b := (Finset.mem_erase.mp (Finset.mem_coe.mp h2)).1
          have h1a : C₁ = G'.connectedComponentMk a := (hfib C₁ C₂ hqeq hne).resolve_right h1ne
          have h2a : C₂ = G'.connectedComponentMk a := (hfib C₂ C₁ hqeq.symm (Ne.symm hne)).resolve_right h2ne
          exact hne (h1a.trans h2a.symm)
        have hle := Finset.card_le_card_of_injOn q (fun _ _ => Finset.mem_univ _) hq_injS
        have hSc : S.card + 1 = Fintype.card G'.ConnectedComponent := by
          rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
        rw [Finset.card_univ] at hle; omega
      have hcomp_step' : @Fintype.card G'.ConnectedComponent (Fintype.ofFinite _) ≤
          Fintype.card G.ConnectedComponent + 1 := by convert hcomp_step
      have hih' : Fintype.card W ≤ m + @Fintype.card G'.ConnectedComponent (Fintype.ofFinite _) := by
        convert hih
      omega
  have h1 := hforest F.edgeFinset.card F rfl
  omega

/-- Every finite simple graph `H` in which every vertex has even degree has an Eulerian
orientation where every vertex has out-degree equal to `H.degree v / 2`. -/
private lemma exists_eulerian_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (heven : ∀ v : V, Even (H.degree v)) :
    ∃ dir : V → V → Prop,
      (∀ u v, dir u v → H.Adj u v) ∧
      (∀ u v, dir u v → ¬ dir v u) ∧
      (∀ v, (Finset.univ.filter (dir v)).card * 2 = H.degree v) := by
  have hmain : ∀ (m : ℕ) (G : SimpleGraph V), G.edgeFinset.card = m →
      (∀ v : V, Even (G.degree v)) →
      ∃ dir : V → V → Prop,
        (∀ u v, dir u v → G.Adj u v) ∧
        (∀ u v, dir u v → ¬ dir v u) ∧
        (∀ v, (Finset.univ.filter (dir v)).card * 2 = G.degree v) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro G hm hGev
      by_cases hm0 : m = 0
      · refine ⟨fun _ _ => False, fun _ _ h => h.elim, fun _ _ h => h.elim, fun v => ?_⟩
        have hdeg0 : G.degree v = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have he : s(v, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v w).mp hw)
          rw [Finset.card_eq_zero.mp (hm.trans hm0)] at he
          exact Finset.notMem_empty _ he
        simp [hdeg0]
      · -- Every active vertex has degree `≥ 2`, so extract a simple cycle `C` of length `≥ 3`!
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [hm]; omega : 0 < G.edgeFinset.card)
        generalize he₀_ind : e₀ = e₀'
        induction e₀' using Sym2.ind with | h v₀ v₁ =>
        have hv01 : G.Adj v₀ v₁ := SimpleGraph.mem_edgeFinset.mp (he₀_ind ▸ he₀)
        -- Build a maximal simple path starting from `[v₀, v₁]`: its last vertex `u` has degree `≥ 2`
        -- so has a neighbor `w ≠ prev` ALREADY on the path, forming a simple cycle!
        have hex_cycle : ∃ L : List V, 3 ≤ L.length ∧ L.Nodup ∧
            (∀ i : Fin L.length,
              G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) := by
          -- Take a longest nodup path `P` of length `≥ 2` where consecutive vertices are adjacent.
          let IsPath (P : List V) : Prop :=
            2 ≤ P.length ∧ P.Nodup ∧
            ∀ (i : ℕ) (h : i + 1 < P.length), G.Adj P[i] P[i + 1]
          have hP0 : IsPath [v₀, v₁] := by
            refine ⟨by simp, by simp [G.ne_of_adj hv01], fun i hi => ?_⟩
            have : i = 0 := by simp at hi; omega
            subst this; exact hv01
          have hex_p : ∃ k : ℕ, ∃ P : List V, IsPath P ∧ P.length = k :=
            ⟨2, [v₀, v₁], hP0, rfl⟩
          have hbdd : ∀ k, (∃ P : List V, IsPath P ∧ P.length = k) → k ≤ Fintype.card V := by
            rintro k ⟨P, hP, rfl⟩; exact hP.2.1.length_le_card
          let kMax := Nat.findGreatest (fun k => ∃ P : List V, IsPath P ∧ P.length = k) (Fintype.card V)
          have hkMax_spec : ∃ P : List V, IsPath P ∧ P.length = kMax := by
            obtain ⟨k₀, P₀, hP₀, hk₀⟩ := hex_p
            exact Nat.findGreatest_spec (P := fun k => ∃ P : List V, IsPath P ∧ P.length = k)
              (hbdd k₀ ⟨P₀, hP₀, hk₀⟩) ⟨P₀, hP₀, hk₀⟩
          obtain ⟨P, ⟨hP2, hPnd, hPadj⟩, hPlen⟩ := hkMax_spec
          have hmax_le : ∀ Q : List V, IsPath Q → Q.length ≤ P.length := by
            intro Q hQ; rw [hPlen]
            exact Nat.le_findGreatest (hbdd Q.length ⟨Q, hQ, rfl⟩) ⟨Q, hQ, rfl⟩
          let u := P[P.length - 1]'(by omega)
          let prev := P[P.length - 2]'(by omega)
          have hprev_adj : G.Adj prev u := by
            have := hPadj (P.length - 2) (by omega)
            simpa [show P.length - 2 + 1 = P.length - 1 by omega] using this
          have hdeg_ge2 : 2 ≤ G.degree u := by
            obtain ⟨r, hr⟩ := hGev u
            have hpos : 1 ≤ G.degree u := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨prev, (SimpleGraph.mem_neighborFinset G u prev).mpr hprev_adj.symm⟩
            omega
          have hnb_ne : ((G.neighborFinset u).erase prev).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u prev).mpr hprev_adj.symm),
              SimpleGraph.card_neighborFinset_eq_degree]; omega
          obtain ⟨w, hw⟩ := hnb_ne
          have hw_ne_prev : w ≠ prev := (Finset.mem_erase.mp hw).1
          have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_erase.mp hw).2
          have hwP : w ∈ P := by
            by_contra hwnP
            have hQ : IsPath (P ++ [w]) := by
              refine ⟨by simp; omega, List.nodup_append.mpr ⟨hPnd, List.nodup_singleton w, fun x hx y hy => by
                rw [List.mem_singleton.mp hy]; exact fun h => hwnP (h ▸ hx)⟩, fun i hi => ?_⟩
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < P.length
              · simp only [List.getElem_append_left (by omega : i < P.length),
                  List.getElem_append_left hlt]
                exact hPadj i hlt
              · have hi_eq : i = P.length - 1 := by omega
                subst hi_eq
                simp only [List.getElem_append_left (by omega : P.length - 1 < P.length),
                  List.getElem_append_right (by omega : P.length ≤ P.length - 1 + 1)]
                simpa [show P.length - 1 + 1 - P.length = 0 by omega] using huw
            have := hmax_le (P ++ [w]) hQ; simp at this
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hwP
          have hidx_le : idx + 2 ≤ P.length - 1 := by
            have hne1 : idx ≠ P.length - 1 := fun h => G.loopless.irrefl u (by
              have : w = u := hidx_eq.symm.trans (by simp [u, h]); exact this ▸ huw)
            have hne2 : idx ≠ P.length - 2 := fun h => hw_ne_prev (hidx_eq.symm.trans (by simp [prev, h]))
            omega
          let L := P.drop idx
          have hLlen : L.length = P.length - idx := List.length_drop
          refine ⟨L, by omega, hPnd.drop, fun i => ?_⟩
          have hi_lt : i.val < P.length - idx := by rw [← hLlen]; exact i.2
          by_cases hlast : i.val + 1 < L.length
          · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hlast
            simp only [List.get_eq_getElem, hmod, L, List.getElem_drop]
            simpa [Nat.add_assoc] using hPadj (idx + i.val) (by omega)
          · have hi_eq : i.val = L.length - 1 := by omega
            have hmod : (i.val + 1) % L.length = 0 := by
              rw [hi_eq, Nat.sub_add_cancel (by omega : 1 ≤ L.length), Nat.mod_self]
            simp only [List.get_eq_getElem, hmod, L, List.getElem_drop]
            have h1 : P[idx + i.val]'(by omega) = u := by
              dsimp only [u]; congr 1; omega
            have h2 : P[idx + 0]'(by omega) = w := by simpa using hidx_eq
            rw [h1, h2]; exact huw
        obtain ⟨L, hL3, hLnd, hLadj⟩ := hex_cycle
        -- Orient cycle `L` cyclically: `cycDir x y ↔ ∃ i, L[i] = x ∧ L[(i+1)%len] = y`.
        let cycDir (x y : V) : Prop :=
          ∃ i : Fin L.length, L.get i = x ∧ L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩ = y
        let cycEdges : Finset (Sym2 V) :=
          Finset.univ.image fun i : Fin L.length =>
            s(L.get i, L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩)
        have hcyc_sub : cycEdges ⊆ G.edgeFinset := fun e he => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
          exact SimpleGraph.mem_edgeFinset.mpr (hLadj i)
        have hcyc_ne : cycEdges.Nonempty :=
          ⟨_, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
        let G' : SimpleGraph V := G.deleteEdges (cycEdges : Set (Sym2 V))
        have hG'_edges : G'.edgeFinset = G.edgeFinset \ cycEdges := by
          ext e; simp [G', SimpleGraph.edgeFinset, SimpleGraph.deleteEdges, Finset.mem_sdiff]
        have hG'_lt : G'.edgeFinset.card < m := by
          rw [hG'_edges, Finset.card_sdiff_of_subset hcyc_sub, hm]
          have hpos := Finset.card_pos.mpr hcyc_ne
          have hle : cycEdges.card ≤ m := hm ▸ Finset.card_le_card hcyc_sub
          omega
        have hget_inj : Function.Injective L.get := List.nodup_iff_injective_get.mp hLnd
        -- Each vertex on `L` loses degree `2` in `G'` (its predecessor and successor on `L` are distinct since `L.length ≥ 3`),
        -- and vertices outside `L` lose degree `0`!
        have hcyc_deg : ∀ v : V,
            (Finset.univ.filter (cycDir v)).card = (if v ∈ L then 1 else 0) ∧
            G.degree v = G'.degree v + (if v ∈ L then 2 else 0) := by
          intro v
          by_cases hvL : v ∈ L
          · obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.getElem_of_mem hvL
            let i0 : Fin L.length := ⟨i₀, hi₀_lt⟩
            let nxt : Fin L.length := ⟨(i₀ + 1) % L.length, Nat.mod_lt _ (by omega)⟩
            let prv : Fin L.length := ⟨(i₀ + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
            have hget0 : L.get i0 = v := hi₀_eq
            have hprv_nxt : (prv.val + 1) % L.length = i₀ := by
              dsimp only [prv]
              have h1 : i₀ + L.length - 1 = i₀ + (L.length - 1) := by omega
              rw [Nat.mod_add_mod, show i₀ + L.length - 1 + 1 = i₀ + L.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi₀_lt]
            have hne_pn : L.get nxt ≠ L.get prv := fun h => by
              have hv := congrArg Fin.val (hget_inj h)
              dsimp only [nxt, prv] at hv
              by_cases h0 : i₀ = 0
              · subst h0
                rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < L.length),
                  show 0 + L.length - 1 = L.length - 1 by omega,
                  Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length)] at hv
                omega
              · by_cases hlast : i₀ + 1 = L.length
                · rw [hlast, Nat.mod_self,
                    show i₀ + L.length - 1 = (i₀ - 1) + L.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i₀ - 1 < L.length)] at hv
                  omega
                · rw [Nat.mod_eq_of_lt (by omega : i₀ + 1 < L.length),
                    show i₀ + L.length - 1 = (i₀ - 1) + L.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i₀ - 1 < L.length)] at hv
                  omega
            have hout_eq : Finset.univ.filter (cycDir v) = {L.get nxt} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, cycDir]
              constructor
              · rintro ⟨i, hi, rfl⟩
                have hieq : i = i0 := hget_inj (hi.trans hget0.symm)
                subst hieq; rfl
              · rintro rfl; exact ⟨i0, hget0, rfl⟩
            have hnb_split : G.neighborFinset v = G'.neighborFinset v ∪ {L.get nxt, L.get prv} := by
              ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj, Finset.mem_coe, cycEdges]
              constructor
              · intro hvw
                by_cases hc : ∃ i : Fin L.length, s(L.get i, L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩) = s(v, w)
                · right
                  obtain ⟨i, hi⟩ := hc
                  rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have hieq : i = i0 := hget_inj (h1.trans hget0.symm)
                    subst hieq; exact Or.inl h2.symm
                  · have hieq : (⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩ : Fin L.length) = i0 :=
                      hget_inj (h2.trans hget0.symm)
                    have hival : i = prv := Fin.ext (by
                      have hv := congrArg Fin.val hieq; dsimp only [i0, prv] at hv ⊢
                      by_cases hlt : i.val + 1 < L.length
                      · rw [Nat.mod_eq_of_lt hlt] at hv
                        rw [← hv, show i.val + 1 + L.length - 1 = i.val + L.length by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
                      · have hi_last : i.val + 1 = L.length := by omega
                        rw [hi_last, Nat.mod_self] at hv
                        rw [← hv, show 0 + L.length - 1 = L.length - 1 by omega,
                          Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length)]; omega)
                    subst hival; exact Or.inr h1.symm
                · exact Or.inl ⟨hvw, fun hm => hc (by
                    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact ⟨i, hi⟩)⟩
              · rintro (⟨hvw, _⟩ | (rfl | rfl))
                · exact hvw
                · exact hget0 ▸ hLadj i0
                · have := hLadj prv
                  have hpeq : (⟨(prv.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩ : Fin L.length) = i0 :=
                    Fin.ext hprv_nxt
                  rw [hpeq, hget0] at this; exact this.symm
            have hnb_disj : Disjoint (G'.neighborFinset v) {L.get nxt, L.get prv} := by
              rw [Finset.disjoint_left]; intro w hw1 hw2
              have hnot := ((SimpleGraph.mem_neighborFinset G' v w).mp hw1).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
              rcases hw2 with rfl | rfl
              · exact hnot ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by rw [hget0]⟩),
                  G.ne_of_adj (hget0 ▸ hLadj i0)⟩
              · refine hnot ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨prv, Finset.mem_univ _, ?_⟩), ?_⟩
                · have hpeq : (⟨(prv.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩ : Fin L.length) = i0 :=
                    Fin.ext hprv_nxt
                  rw [hpeq, hget0, Sym2.eq_swap]
                · have h1 := hLadj prv
                  have hpeq : (⟨(prv.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩ : Fin L.length) = i0 :=
                    Fin.ext hprv_nxt
                  rw [hpeq, hget0] at h1; exact (G.ne_of_adj h1).symm
            simp only [hvL, ↓reduceIte]
            rw [hout_eq, Finset.card_singleton, ← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree, hnb_split,
              Finset.card_union_of_disjoint hnb_disj, Finset.card_pair hne_pn]
            exact ⟨rfl, rfl⟩
          · simp only [hvL, ↓reduceIte]
            have hout0 : Finset.univ.filter (cycDir v) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
                obtain ⟨i, hi, _⟩ := (Finset.mem_filter.mp hw).2
                exact hvL (hi ▸ List.get_mem L i)
            have hnb_eq : G.neighborFinset v = G'.neighborFinset v := by
              ext w; simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
                Finset.mem_coe, cycEdges]
              constructor
              · intro hvw; refine ⟨hvw, fun hm => ?_⟩
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
                rcases Sym2.eq_iff.mp hi with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hvL (h1 ▸ List.get_mem L i)
                · exact hvL (h2 ▸ List.get_mem L _)
              · exact And.left
            rw [hout0, Finset.card_empty, ← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq]
            exact ⟨rfl, rfl⟩
        have hG'ev : ∀ v : V, Even (G'.degree v) := fun v => by
          obtain ⟨r, hr⟩ := hGev v
          have h2 := (hcyc_deg v).2
          by_cases hvL : v ∈ L
          · simp only [hvL, ↓reduceIte] at h2; exact ⟨r - 1, by omega⟩
          · simp only [hvL, ↓reduceIte] at h2; exact ⟨r, by omega⟩
        obtain ⟨dir', hdir'_adj, hdir'_anti, hdir'_deg⟩ :=
          ih G'.edgeFinset.card hG'_lt G' (by convert rfl) (fun v => by convert hG'ev v)
        refine ⟨fun x y => dir' x y ∨ cycDir x y, ?_, ?_, ?_⟩
        · intro x y h
          rcases h with h | ⟨i, rfl, rfl⟩
          · exact (hdir'_adj x y h).1
          · exact hLadj i
        · intro x y h1 h2
          rcases h1 with h1 | ⟨i, rfl, rfl⟩ <;> rcases h2 with h2 | ⟨j, hj1, hj2⟩
          · exact hdir'_anti x y h1 h2
          · exact (hdir'_adj _ _ h1).2 ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨j, Finset.mem_univ _, by rw [hj1, hj2, Sym2.eq_swap]⟩), G.ne_of_adj (hdir'_adj _ _ h1).1⟩
          · exact (hdir'_adj _ _ h2).2 ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨i, Finset.mem_univ _, Sym2.eq_swap⟩), G.ne_of_adj (hdir'_adj _ _ h2).1⟩
          · have hj_eq : j = ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩ := hget_inj hj1
            have hi_eq : (⟨(j.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩ : Fin L.length) = i := hget_inj hj2
            have hv1 := congrArg Fin.val hj_eq
            have hv2 := congrArg Fin.val hi_eq
            dsimp only at hv1 hv2; rw [hv1, Nat.mod_add_mod] at hv2
            by_cases hlt2 : i.val + 2 < L.length
            · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < L.length)] at hv2; omega
            · have hsub : i.val + 1 + 1 = (i.val + 2 - L.length) + L.length := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val + 2 - L.length < L.length)] at hv2
              omega
        · intro v
          have hdisj_d : Disjoint (Finset.univ.filter (dir' v)) (Finset.univ.filter (cycDir v)) :=
            Finset.disjoint_left.mpr fun w h1 h2 => by
              obtain ⟨i, hi1, hi2⟩ := (Finset.mem_filter.mp h2).2
              exact (hdir'_adj v w (Finset.mem_filter.mp h1).2).2
                ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hi1, hi2]⟩),
                 G.ne_of_adj (hdir'_adj v w (Finset.mem_filter.mp h1).2).1⟩
          have hun : (Finset.univ.filter ((fun x y => dir' x y ∨ cycDir x y) v)).card =
              (Finset.univ.filter (dir' v)).card + (Finset.univ.filter (cycDir v)).card := by
            rw [← Finset.card_union_of_disjoint hdisj_d]
            congr 1; ext w; simp [Finset.mem_union, Finset.mem_filter]
          have hun' : (@Finset.filter V ((fun x y => dir' x y ∨ cycDir x y) v)
              (fun a => Classical.propDecidable _) Finset.univ).card =
              (Finset.univ.filter (dir' v)).card + (Finset.univ.filter (cycDir v)).card := by
            rw [← hun]; congr 1; ext w; simp [Finset.mem_filter]
          have h1 : (Finset.univ.filter (dir' v)).card * 2 = G'.degree v := by
            convert hdir'_deg v using 3
          have h2a : (Finset.univ.filter (cycDir v)).card = if v ∈ L then 1 else 0 := by
            convert (hcyc_deg v).1 using 2
          have h2b : G.degree v = G'.degree v + if v ∈ L then 2 else 0 := (hcyc_deg v).2
          rw [hun']
          split_ifs at h2a h2b <;> omega
  exact hmain H.edgeFinset.card H rfl heven

/-- **Theorem 1.4(1) — Girth-7 Link Product `H ⋉ L` (`K₄`-Free, Exact Triangles, & Sharp Bounds):**
For ANY finite `d`-regular simple graph `H` on `V` with girth `≥ 7` (`HasGirthAtLeastSeven H`),
ANY triangle-free `L : SimpleGraph (Fin d)`, and ANY neighborhood bijections `emb`:
1. `G := girthLinkProduct H L emb` is strictly `K₄`-free (`G.CliqueFree 4`);
2. Every triangle of `G` is a planned hub-link triangle (`Fintype.card (UndirTri G) = |V| * |E(L)|`);
3. `4 * tauStarUndir G (allUndirTris G) ≤ |V| * d`;
4. `|V| * d ≤ 2 * tauUndir G (allUndirTris G) + 2 * |V| * indepNum L`;
5. `4 * nuUndir G (allUndirTris G) ≤ |V| * d`;
6. If `Even d`, `|V| * d ≤ 4 * nuUndir G (allUndirTris G) + 2 * |V| * indepNum L`. -/
theorem girthLinkProduct_k4Free_and_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (H : SimpleGraph V) (hreg : ∀ v : V, H.degree v = d)
    (hg7 : HasGirthAtLeastSeven H) (L : SimpleGraph (Fin d)) (hLtf : L.CliqueFree 3)
    (emb : ∀ v : V, Fin d ≃ {u : V // H.Adj v u}) :
    let G := girthLinkProduct H L emb
    G.CliqueFree 4 ∧
    Fintype.card (UndirTri G) = Fintype.card V * L.edgeFinset.card ∧
    4 * tauStarUndir G (allUndirTris G) ≤ ((Fintype.card V * d : ℕ) : ℝ) ∧
    Fintype.card V * d ≤ 2 * tauUndir G (allUndirTris G) + 2 * Fintype.card V * indepNum L ∧
    4 * nuUndir G (allUndirTris G) ≤ Fintype.card V * d ∧
    (Even d → Fintype.card V * d ≤ 4 * nuUndir G (allUndirTris G) + 2 * Fintype.card V * indepNum L) := by
  intro G
  obtain ⟨hno3, hno4, hno5, hno6⟩ := hg7
  -- Link edge predicate: `IsLinkEdge v x y` means `x, y ∈ N_H(v)` and `L.Adj (emb v⁻¹ x) (emb v⁻¹ y)`.
  have hlink_not_H : ∀ {v x y : V} {i j : Fin d}, L.Adj i j → (emb v i).1 = x → (emb v j).1 = y →
      ¬ H.Adj x y := by
    intro v x y i j hij hi hj hxy
    exact hno3 v x y (hi ▸ (emb v i).2) hxy (hj ▸ (emb v j).2.symm)
  have hlink_uniq_hub : ∀ {v₁ v₂ x y : V} {i₁ j₁ i₂ j₂ : Fin d},
      L.Adj i₁ j₁ → (emb v₁ i₁).1 = x → (emb v₁ j₁).1 = y →
      L.Adj i₂ j₂ → (emb v₂ i₂).1 = x → (emb v₂ j₂).1 = y → v₁ = v₂ := by
    intro v₁ v₂ x y i₁ j₁ i₂ j₂ h1 hx1 hy1 h2 hx2 hy2
    by_contra hne
    have hxy : x ≠ y := fun h => L.ne_of_adj h1 ((emb v₁).injective (Subtype.ext (hx1.trans (h.trans hy1.symm))))
    exact hno4 v₁ x v₂ y hne hxy (hx1 ▸ (emb v₁ i₁).2) (hx2 ▸ (emb v₂ i₂).2.symm)
      (hy2 ▸ (emb v₂ j₂).2) (hy1 ▸ (emb v₁ j₁).2.symm)
  -- Step 1: Classify EVERY triangle `{a, b, c}` of `G` as a planned hub-link triangle!
  have htri_class : ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ (v u w : V) (i j : Fin d),
        ({a, b, c} : Finset V) = {v, u, w} ∧ L.Adj i j ∧ (emb v i).1 = u ∧ (emb v j).1 = w := by
    intro a b c hab hbc hca
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hbc_ne : b ≠ c := G.ne_of_adj hbc
    have hca_ne : c ≠ a := G.ne_of_adj hca
    -- Helper for 2 H-edges (`v-u, v-w`) + 1 link edge (`u-w`): hub MUST be `v`!
    have htwoH : ∀ {v u w : V}, ({a, b, c} : Finset V) = {v, u, w} →
        H.Adj v u → H.Adj v w →
        (∃ (v' : V) (i j : Fin d), L.Adj i j ∧ (emb v' i).1 = u ∧ (emb v' j).1 = w) →
        ∃ (v₀ u₀ w₀ : V) (i j : Fin d),
          ({a, b, c} : Finset V) = {v₀, u₀, w₀} ∧ L.Adj i j ∧ (emb v₀ i).1 = u₀ ∧ (emb v₀ j).1 = w₀ := by
      rintro v u w hset hvu hvw ⟨v', i, j, hij, hi, hj⟩
      have hv_eq : v = v' := by
        by_contra hne
        have huw : u ≠ w := fun h => L.ne_of_adj hij ((emb v').injective (Subtype.ext (hi.trans (h.trans hj.symm))))
        exact hno4 v u v' w hne huw hvu (hi ▸ (emb v' i).2.symm) (hj ▸ (emb v' j).2) hvw.symm
      subst hv_eq; exact ⟨v, u, w, i, j, hset, hij, hi, hj⟩
    -- Helper for 1 H-edge (`x-y`) + 2 link edges (`y-z`, `z-x`): impossible by `hno3` & `hno5`!
    have honeH : ∀ {x y z : V}, H.Adj x y →
        (∃ (v₁ : V) (i₁ j₁ : Fin d), L.Adj i₁ j₁ ∧ (emb v₁ i₁).1 = y ∧ (emb v₁ j₁).1 = z) →
        (∃ (v₂ : V) (i₂ j₂ : Fin d), L.Adj i₂ j₂ ∧ (emb v₂ i₂).1 = z ∧ (emb v₂ j₂).1 = x) → False := by
      rintro x y z hxy ⟨v₁, i₁, j₁, h1, hy1, hz1⟩ ⟨v₂, i₂, j₂, h2, hz2, hx2⟩
      have hvy : H.Adj v₁ y := hy1 ▸ (emb v₁ i₁).2
      have hvz1 : H.Adj v₁ z := hz1 ▸ (emb v₁ j₁).2
      have hvz2 : H.Adj v₂ z := hz2 ▸ (emb v₂ i₂).2
      have hvx : H.Adj v₂ x := hx2 ▸ (emb v₂ j₂).2
      have hxy_ne : x ≠ y := H.ne_of_adj hxy
      have hyz_ne : y ≠ z := fun h => L.ne_of_adj h1 ((emb v₁).injective (Subtype.ext (hy1.trans (h.trans hz1.symm))))
      have hzx_ne : z ≠ x := fun h => L.ne_of_adj h2 ((emb v₂).injective (Subtype.ext (hz2.trans (h.trans hx2.symm))))
      have hv1x : v₁ ≠ x := fun h => hlink_not_H h2 hz2 hx2 (h ▸ hvz1).symm
      have hv2y : v₂ ≠ y := fun h => hlink_not_H h1 hy1 hz1 (h ▸ hvz2)
      have hv12 : v₁ ≠ v₂ := fun h => hno3 v₁ x y (h ▸ hvx) hxy hvy.symm
      have hv1y : v₁ ≠ y := H.ne_of_adj hvy
      have hv1z : v₁ ≠ z := H.ne_of_adj hvz1
      have hv2z : v₂ ≠ z := H.ne_of_adj hvz2
      have hv2x : v₂ ≠ x := H.ne_of_adj hvx
      let f : Fin 5 → V := ![x, y, v₁, z, v₂]
      refine hno5 f ?_ ?_
      · intro p q hpq
        fin_cases p <;> fin_cases q <;> simp [f] at hpq ⊢
        all_goals
          first
          | exact (hxy_ne hpq).elim | exact (hxy_ne hpq.symm).elim
          | exact (hyz_ne hpq).elim | exact (hyz_ne hpq.symm).elim
          | exact (hzx_ne hpq).elim | exact (hzx_ne hpq.symm).elim
          | exact (hv1x hpq).elim | exact (hv1x hpq.symm).elim
          | exact (hv2y hpq).elim | exact (hv2y hpq.symm).elim
          | exact (hv12 hpq).elim | exact (hv12 hpq.symm).elim
          | exact (hv1y hpq).elim | exact (hv1y hpq.symm).elim
          | exact (hv1z hpq).elim | exact (hv1z hpq.symm).elim
          | exact (hv2z hpq).elim | exact (hv2z hpq.symm).elim
          | exact (hv2x hpq).elim | exact (hv2x hpq.symm).elim
      · intro i; fin_cases i
        · exact hxy
        · exact hvy.symm
        · exact hvz1
        · exact hvz2.symm
        · exact hvx
    rcases hab with habH | habL <;> rcases hbc with hbcH | hbcL <;> rcases hca with hcaH | hcaL
    · exact (hno3 a b c habH hbcH hcaH).elim
    · exact htwoH (by ext x; simp; tauto) habH.symm hbcH (by
        obtain ⟨v, i, j, hij, hi, hj⟩ := hcaL; exact ⟨v, j, i, hij.symm, hj, hi⟩)
    · exact htwoH rfl habH hcaH.symm hbcL
    · exact (honeH habH hbcL hcaL).elim
    · exact htwoH (by ext x; simp; tauto) hcaH hbcH.symm habL
    · exact (honeH hbcH hcaL habL).elim
    · exact (honeH hcaH habL hbcL).elim
    · -- 3 link edges: either all 3 hubs coincide (triangle in `L`!), two coincide (`C₄`), or 3 distinct (`C₆`)!
      exfalso
      obtain ⟨v₁, i₁, j₁, h1, ha1, hb1⟩ := habL
      obtain ⟨v₂, i₂, j₂, h2, hb2, hc2⟩ := hbcL
      obtain ⟨v₃, i₃, j₃, h3, hc3, ha3⟩ := hcaL
      by_cases h12 : v₁ = v₂
      · subst h12
        by_cases h13 : v₁ = v₃
        · subst h13
          have hia : i₁ = j₃ := (emb v₁).injective (Subtype.ext (ha1.trans ha3.symm))
          have hib : j₁ = i₂ := (emb v₁).injective (Subtype.ext (hb1.trans hb2.symm))
          have hic : j₂ = i₃ := (emb v₁).injective (Subtype.ext (hc2.trans hc3.symm))
          exact hLtf {i₁, j₁, j₂} (SimpleGraph.is3Clique_iff.mpr ⟨i₁, j₁, j₂,
            h1, hia ▸ hic ▸ h3.symm, hib ▸ h2, rfl⟩)
        · exact hno4 v₁ a v₃ c h13 hca_ne.symm (ha1 ▸ (emb v₁ i₁).2) (ha3 ▸ (emb v₃ j₃).2.symm)
            (hc3 ▸ (emb v₃ i₃).2) (hc2 ▸ (emb v₁ j₂).2.symm)
      · by_cases h13 : v₁ = v₃
        · subst h13
          exact hno4 v₁ b v₂ c h12 hbc_ne (hb1 ▸ (emb v₁ j₁).2) (hb2 ▸ (emb v₂ i₂).2.symm)
            (hc2 ▸ (emb v₂ j₂).2) (hc3 ▸ (emb v₁ i₃).2.symm)
        · by_cases h23 : v₂ = v₃
          · subst h23
            exact hno4 v₁ a v₂ b h12 hab_ne (ha1 ▸ (emb v₁ i₁).2) (ha3 ▸ (emb v₂ j₃).2.symm)
              (hb2 ▸ (emb v₂ i₂).2) (hb1 ▸ (emb v₁ j₁).2.symm)
          · -- 6 distinct vertices `a, v₁, b, v₂, c, v₃` form a 6-cycle in `H`!
            have ha_v1 : a ≠ v₁ := (H.ne_of_adj (ha1 ▸ (emb v₁ i₁).2)).symm
            have hb_v1 : b ≠ v₁ := (H.ne_of_adj (hb1 ▸ (emb v₁ j₁).2)).symm
            have hc_v1 : c ≠ v₁ := fun h => hlink_not_H h2 hb2 hc2 (h ▸ (hb1 ▸ (emb v₁ j₁).2)).symm
            have ha_v2 : a ≠ v₂ := fun h => hlink_not_H h1 ha1 hb1 (h ▸ (hb2 ▸ (emb v₂ i₂).2))
            have hb_v2 : b ≠ v₂ := (H.ne_of_adj (hb2 ▸ (emb v₂ i₂).2)).symm
            have hc_v2 : c ≠ v₂ := (H.ne_of_adj (hc2 ▸ (emb v₂ j₂).2)).symm
            have ha_v3 : a ≠ v₃ := (H.ne_of_adj (ha3 ▸ (emb v₃ j₃).2)).symm
            have hb_v3 : b ≠ v₃ := fun h => hlink_not_H h1 ha1 hb1 (h ▸ (ha3 ▸ (emb v₃ j₃).2)).symm
            have hc_v3 : c ≠ v₃ := (H.ne_of_adj (hc3 ▸ (emb v₃ i₃).2)).symm
            let f : Fin 6 → V := ![a, v₁, b, v₂, c, v₃]
            refine hno6 f ?_ ?_
            · intro p q hpq
              fin_cases p <;> fin_cases q <;> simp [f] at hpq ⊢
              all_goals
                first
                | exact (hab_ne hpq).elim | exact (hab_ne hpq.symm).elim
                | exact (hbc_ne hpq).elim | exact (hbc_ne hpq.symm).elim
                | exact (hca_ne hpq).elim | exact (hca_ne hpq.symm).elim
                | exact (h12 hpq).elim | exact (h12 hpq.symm).elim
                | exact (h13 hpq).elim | exact (h13 hpq.symm).elim
                | exact (h23 hpq).elim | exact (h23 hpq.symm).elim
                | exact (ha_v1 hpq).elim | exact (ha_v1 hpq.symm).elim
                | exact (hb_v1 hpq).elim | exact (hb_v1 hpq.symm).elim
                | exact (hc_v1 hpq).elim | exact (hc_v1 hpq.symm).elim
                | exact (ha_v2 hpq).elim | exact (ha_v2 hpq.symm).elim
                | exact (hb_v2 hpq).elim | exact (hb_v2 hpq.symm).elim
                | exact (hc_v2 hpq).elim | exact (hc_v2 hpq.symm).elim
                | exact (ha_v3 hpq).elim | exact (ha_v3 hpq.symm).elim
                | exact (hb_v3 hpq).elim | exact (hb_v3 hpq.symm).elim
                | exact (hc_v3 hpq).elim | exact (hc_v3 hpq.symm).elim
            · intro i; fin_cases i
              · change H.Adj a v₁; exact (ha1 ▸ (emb v₁ i₁).2).symm
              · change H.Adj v₁ b; exact hb1 ▸ (emb v₁ j₁).2
              · change H.Adj b v₂; exact (hb2 ▸ (emb v₂ i₂).2).symm
              · change H.Adj v₂ c; exact hc2 ▸ (emb v₂ j₂).2
              · change H.Adj c v₃; exact (hc3 ▸ (emb v₃ i₃).2).symm
              · change H.Adj v₃ a; exact ha3 ▸ (emb v₃ j₃).2
  -- Step 2: Every triangle of `G` has EXACTLY 2 edges in `H.edgeFinset`!
  have htri_H_edges : ∀ t : UndirTri G, (triEdges t ∩ H.edgeFinset).card = 2 := by
    intro t
    obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp t.2.1
    have g_ab : G.Adj a b := t.2.2 a (by rw [ht_eq]; simp) b (by rw [ht_eq]; simp) hab
    have g_bc : G.Adj b c := t.2.2 b (by rw [ht_eq]; simp) c (by rw [ht_eq]; simp) hbc
    have g_ca : G.Adj c a := t.2.2 c (by rw [ht_eq]; simp) a (by rw [ht_eq]; simp) hac.symm
    obtain ⟨v, u, w, i, j, hset, hij, hi, hj⟩ := htri_class g_ab g_bc g_ca
    have hvu : H.Adj v u := hi ▸ (emb v i).2
    have hvw : H.Adj v w := hj ▸ (emb v j).2
    have hvu_ne : v ≠ u := H.ne_of_adj hvu
    have hvw_ne : v ≠ w := H.ne_of_adj hvw
    have huw_ne : u ≠ w := fun h => L.ne_of_adj hij ((emb v).injective (Subtype.ext (hi.trans (h.trans hj.symm))))
    have hte := triEdges_eq_of_verts hvu_ne hvw_ne huw_ne (ht_eq.trans hset)
    have huw_notH : s(u, w) ∉ H.edgeFinset := fun hm =>
      hlink_not_H hij hi hj (SimpleGraph.mem_edgeFinset.mp hm)
    have hinter : triEdges t ∩ H.edgeFinset = {s(v, u), s(v, w)} := by
      ext e; simp only [hte, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, heH⟩
        · exact Or.inl rfl
        · exact (huw_notH heH).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, SimpleGraph.mem_edgeFinset.mpr hvu⟩
        · exact ⟨Or.inr (Or.inr rfl), SimpleGraph.mem_edgeFinset.mpr hvw⟩
    rw [hinter, Finset.card_pair]
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact huw_ne h2
    · exact hvw_ne h1
  -- Step 3: `G.CliqueFree 4` (4 triangles of `K₄` would force 4 `H`-edges on 4 vertices => `C₃` or `C₄`!).
  have hk4 : G.CliqueFree 4 := by
    intro S ⟨hS_clq, hS4⟩
    obtain ⟨a, S', hS'a, rfl, hS'3⟩ := Finset.card_eq_succ.mp hS4
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp hS'3
    have hab : a ≠ b := fun h => hS'a (h ▸ by simp)
    have hac : a ≠ c := fun h => hS'a (h ▸ by simp)
    have had : a ≠ d := fun h => hS'a (h ▸ by simp)
    -- Every pair of the 4 vertices is adjacent in `G`, so all 4 triples are triangles of `G`.
    have htri4 : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
        x ∈ ({a, b, c, d} : Finset V) → y ∈ ({a, b, c, d} : Finset V) → z ∈ ({a, b, c, d} : Finset V) →
        (if H.Adj x y then (1 : ℕ) else 0) + (if H.Adj y z then 1 else 0) + (if H.Adj x z then 1 else 0) = 2 := by
      intro x y z hxy hxz hyz hx hy hz
      let t : UndirTri G := ⟨{x, y, z}, ⟨by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz],
        fun p hp q hq hpq => hS_clq
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl; exact hx; exact hy; exact hz)
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl; exact hx; exact hy; exact hz) hpq⟩⟩
      have h2 := htri_H_edges t
      have hte := triEdges_eq_of_verts hxy hxz hyz (rfl : t.1 = {x, y, z})
      have hne1 : s(x, y) ≠ s(y, z) := fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxy h1; exact hxz h1]
      have hne2 : s(x, y) ≠ s(x, z) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hyz h2; exact hxz h1]
      have hne3 : s(y, z) ≠ s(x, z) := fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxy h1.symm; exact hyz h1]
      have hc : (triEdges t ∩ H.edgeFinset).card =
          (if H.Adj x y then 1 else 0) + (if H.Adj y z then 1 else 0) + (if H.Adj x z then 1 else 0) := by
        rw [hte]
        have hrew : ({s(x, y), s(y, z), s(x, z)} ∩ H.edgeFinset) =
            ({s(x, y), s(y, z), s(x, z)} : Finset (Sym2 V)).filter (· ∈ H.edgeFinset) := by
          ext e; simp [Finset.mem_inter, Finset.mem_filter]
        rw [hrew, Finset.card_filter, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; omega
      omega
    have h1 := htri4 a b c hab hac hbc (by simp) (by simp) (by simp)
    have h2 := htri4 a b d hab had hbd (by simp) (by simp) (by simp)
    have h3 := htri4 a c d hac had hcd (by simp) (by simp) (by simp)
    have h4 := htri4 b c d hbc hbd hcd (by simp) (by simp) (by simp)
    by_cases eab : H.Adj a b <;> by_cases eac : H.Adj a c <;> by_cases ead : H.Adj a d <;>
    by_cases ebc : H.Adj b c <;> by_cases ebd : H.Adj b d <;> by_cases ecd : H.Adj c d
    all_goals
      simp only [eab, eac, ead, ebc, ebd, ecd, ↓reduceIte] at h1 h2 h3 h4
      first
      | omega
      | exact hno4 a b c d hac hbd eab ebc ecd ead.symm
      | exact hno4 a b d c had hbc eab ebd ecd.symm eac.symm
      | exact hno4 a c b d hab hcd eac ebc.symm ebd ead.symm
  -- Step 4: Exact triangle count `Fintype.card (UndirTri G) = |V| * |E(L)|`.
  have htri_card : Fintype.card (UndirTri G) = Fintype.card V * L.edgeFinset.card := by
    let toTri : V × {e : Sym2 (Fin d) // e ∈ L.edgeFinset} → UndirTri G := fun ⟨v, ⟨e, he⟩⟩ =>
      let i := e.out.1
      let j := e.out.2
      have hij : L.Adj i j := by
        have h1 : s(i, j) = e := e.out_eq
        exact SimpleGraph.mem_edgeFinset.mp (h1 ▸ he)
      let u := (emb v i).1
      let w := (emb v j).1
      have hvu : G.Adj v u := Or.inl (emb v i).2
      have hvw : G.Adj v w := Or.inl (emb v j).2
      have huw : G.Adj u w := Or.inr ⟨v, i, j, hij, rfl, rfl⟩
      ⟨{v, u, w}, ⟨by
        rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvu, G.ne_of_adj hvw]),
          Finset.card_pair (G.ne_of_adj huw)],
        fun p hp q hq hpq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          all_goals
            first
            | exact (hpq rfl).elim | exact hvu | exact hvu.symm
            | exact hvw | exact hvw.symm | exact huw | exact huw.symm⟩⟩
    have hbij : Function.Bijective toTri := by
      refine ⟨?_, ?_⟩
      · rintro ⟨v₁, ⟨e₁, he₁⟩⟩ ⟨v₂, ⟨e₂, he₂⟩⟩ hEq
        have hv1 : L.Adj e₁.out.1 e₁.out.2 := SimpleGraph.mem_edgeFinset.mp (e₁.out_eq ▸ he₁)
        have hv2 : L.Adj e₂.out.1 e₂.out.2 := SimpleGraph.mem_edgeFinset.mp (e₂.out_eq ▸ he₂)
        -- The unique non-H edge of `toTri (v, e)` is `s((emb v e.out.1).1, (emb v e.out.2).1)`!
        have hnonH : ∀ (v : V) (e : Sym2 (Fin d)) (he : e ∈ L.edgeFinset),
            s((emb v e.out.1).1, (emb v e.out.2).1) ∈ triEdges (toTri (v, ⟨e, he⟩)) ∧
            s((emb v e.out.1).1, (emb v e.out.2).1) ∉ H.edgeFinset := fun v e he => by
          have hij : L.Adj e.out.1 e.out.2 := SimpleGraph.mem_edgeFinset.mp (e.out_eq ▸ he)
          have hne : (emb v e.out.1).1 ≠ (emb v e.out.2).1 :=
            fun h => L.ne_of_adj hij ((emb v).injective (Subtype.ext h))
          exact ⟨mem_triEdges_iff.mpr ⟨hne, by simp [toTri], by simp [toTri]⟩,
            fun hm => hlink_not_H hij rfl rfl (SimpleGraph.mem_edgeFinset.mp hm)⟩
        have hlink_eq : s((emb v₁ e₁.out.1).1, (emb v₁ e₁.out.2).1) =
            s((emb v₂ e₂.out.1).1, (emb v₂ e₂.out.2).1) := by
          have h1 := hnonH v₁ e₁ he₁
          have h2 := hnonH v₂ e₂ he₂
          rw [hEq] at h1
          -- `toTri` has 3 edges and 2 are in `H`, so only 1 edge is outside `H`!
          have hc1 : (triEdges (toTri (v₂, ⟨e₂, he₂⟩)) \ H.edgeFinset).card = 1 := by
            have := Finset.card_sdiff_add_card_inter (triEdges (toTri (v₂, ⟨e₂, he₂⟩))) H.edgeFinset
            rw [htri_H_edges, triEdges_card] at this; omega
          exact Finset.card_le_one.mp (le_of_eq hc1) _ (Finset.mem_sdiff.mpr h1) _ (Finset.mem_sdiff.mpr h2)
        rcases Sym2.eq_iff.mp hlink_eq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hv_eq : v₁ = v₂ := hlink_uniq_hub hv1 rfl rfl hv2 hx.symm hy.symm
          subst hv_eq
          have h1 : e₁.out.1 = e₂.out.1 := (emb v₁).injective (Subtype.ext hx)
          have h2 : e₁.out.2 = e₂.out.2 := (emb v₁).injective (Subtype.ext hy)
          have he_eq : e₁ = e₂ := by
            rw [← e₁.out_eq, ← e₂.out_eq]; exact congrArg (Quot.mk _) (Prod.ext h1 h2)
          exact Prod.ext rfl (Subtype.ext he_eq)
        · have hv_eq : v₁ = v₂ := hlink_uniq_hub hv1 rfl rfl hv2.symm hx.symm hy.symm
          subst hv_eq
          have h1 : e₁.out.1 = e₂.out.2 := (emb v₁).injective (Subtype.ext hx)
          have h2 : e₁.out.2 = e₂.out.1 := (emb v₁).injective (Subtype.ext hy)
          have he_eq : e₁ = e₂ := by
            rw [← e₁.out_eq, ← e₂.out_eq]
            change s(e₁.out.1, e₁.out.2) = s(e₂.out.1, e₂.out.2)
            rw [h1, h2, Sym2.eq_swap]
          exact Prod.ext rfl (Subtype.ext he_eq)
      · intro t
        obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp t.2.1
        obtain ⟨v, u, w, i, j, hset, hij, hi, hj⟩ := htri_class
          (t.2.2 a (by rw [ht_eq]; simp) b (by rw [ht_eq]; simp) hab)
          (t.2.2 b (by rw [ht_eq]; simp) c (by rw [ht_eq]; simp) hbc)
          (t.2.2 c (by rw [ht_eq]; simp) a (by rw [ht_eq]; simp) hac.symm)
        refine ⟨(v, ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hij⟩), Subtype.ext ?_⟩
        rw [ht_eq, hset]
        have hout : s((s(i, j)).out.1, (s(i, j)).out.2) = s(i, j) := (s(i, j)).out_eq
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [toTri]; rw [h1, h2, hi, hj]
        · dsimp only [toTri]; rw [h1, h2, hi, hj]; ext x; simp; tauto
    rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_coe]
  -- Handshaking: `2 * H.edgeFinset.card = |V| * d`!
  have hhand : 2 * H.edgeFinset.card = Fintype.card V * d := by
    have hs := H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, H.degree v = Fintype.card V * d := by
      simp [hreg]
    omega
  -- Step 5: `4 * tauStarUndir G (allUndirTris G) ≤ |V| * d` via `x e = 1/2` on `H.edgeFinset`!
  have htauStar_le : 4 * tauStarUndir G (allUndirTris G) ≤ ((Fintype.card V * d : ℕ) : ℝ) := by
    let x : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ := fun e => if e.1 ∈ H.edgeFinset then 1 / 2 else 0
    have hx_cov : IsFracCover (undirSelMatrix G (allUndirTris G)) (fun _ => 1) x := by
      refine ⟨fun e => by dsimp only [x]; split_ifs <;> norm_num, fun t => ?_⟩
      have hsum : ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
          (undirSelMatrix G (allUndirTris G) t e : ℝ) * x e =
          ((triEdges t.1 ∩ H.edgeFinset).card : ℝ) * (1 / 2 : ℝ) := by
        have hfilt : (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} =>
            e.1 ∈ triEdges t.1 ∧ e.1 ∈ H.edgeFinset).card = (triEdges t.1 ∩ H.edgeFinset).card :=
          Finset.card_bij (fun e _ => e.1)
            (fun e he => Finset.mem_inter.mpr (Finset.mem_filter.mp he).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, triEdges_subset_edgeFinset t.1 (Finset.mem_inter.mp he).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mp he⟩, rfl⟩)
        rw [← hfilt, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [undirSelMatrix, x]
        by_cases h1 : e.1 ∈ triEdges t.1 <;> by_cases h2 : e.1 ∈ H.edgeFinset <;> simp [h1, h2]
      simp only [Nat.cast_one]
      rw [hsum, htri_H_edges t.1]; norm_num
    have hx_sum : ∑ e : {e : Sym2 V // e ∈ G.edgeFinset}, x e = (H.edgeFinset.card : ℝ) * (1 / 2 : ℝ) := by
      dsimp only [x]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => e.1 ∈ H.edgeFinset).card =
          H.edgeFinset.card :=
        Finset.card_bij (fun e _ => e.1) (fun e he => (Finset.mem_filter.mp he).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, SimpleGraph.mem_edgeFinset.mpr (by
            induction e using Sym2.ind with | h a b => exact Or.inl (SimpleGraph.mem_edgeFinset.mp he))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
      rw [hc]
    have hle := (tauStarUndir_le_of_isFracCover hx_cov).trans (le_of_eq hx_sum)
    have hhandR : 2 * (H.edgeFinset.card : ℝ) = ((Fintype.card V * d : ℕ) : ℝ) := by exact_mod_cast hhand
    linarith
  -- Step 6: `4 * nuUndir G (allUndirTris G) ≤ |V| * d` (each packed triangle uses 2 edges of `H`).
  have hnu_ub : 4 * nuUndir G (allUndirTris G) ≤ Fintype.card V * d := by
    obtain ⟨P, hP, hPc⟩ := exists_max_undirTriPacking G (allUndirTris G)
    have hdisj : (P : Set (UndirTri G)).PairwiseDisjoint fun t => triEdges t ∩ H.edgeFinset :=
      fun t₁ h1 t₂ h2 hne =>
        (hP.2 t₁ h1 t₂ h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have h2P : 2 * P.card ≤ H.edgeFinset.card := by
      calc 2 * P.card = ∑ _t ∈ P, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ P, (triEdges t ∩ H.edgeFinset).card := Finset.sum_congr rfl fun t _ => (htri_H_edges t).symm
        _ = (P.biUnion fun t => triEdges t ∩ H.edgeFinset).card := (Finset.card_biUnion hdisj).symm
        _ ≤ H.edgeFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    omega
  -- Step 7: Cover lower bound `|V| * d ≤ 2 * tauUndir + 2 * |V| * indepNum L`.
  have htau_lb : Fintype.card V * d ≤ 2 * tauUndir G (allUndirTris G) + 2 * Fintype.card V * indepNum L := by
    obtain ⟨C, hC_cov, hC_card⟩ := exists_min_undirTriCover G (allUndirTris G)
    let C_H : Finset (Sym2 V) := C ∩ H.edgeFinset
    let linkEdgesAt (v : V) : Finset (Sym2 V) :=
      L.edgeFinset.image (Sym2.map fun i : Fin d => (emb v i).1)
    let C_v (v : V) : Finset (Sym2 V) := C ∩ linkEdgesAt v
    -- `C_H` and `C_v v` (`v : V`) are pairwise disjoint subsets of `C`!
    have hdisj_Cv : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint C_v := fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨e₁, he1L, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h1).2
        obtain ⟨e₂, he2L, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h2).2
        induction e₁ using Sym2.ind with | h i₁ j₁ =>
        induction e₂ using Sym2.ind with | h i₂ j₂ =>
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hne (hlink_uniq_hub (SimpleGraph.mem_edgeFinset.mp he1L) rfl rfl
            (SimpleGraph.mem_edgeFinset.mp he2L) hx hy)
        · exact hne (hlink_uniq_hub (SimpleGraph.mem_edgeFinset.mp he1L) rfl rfl
            (SimpleGraph.mem_edgeFinset.mp he2L).symm hy hx)
    have hdisj_CH : Disjoint C_H (Finset.univ.biUnion C_v) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨e₁, he1L, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
        induction e₁ using Sym2.ind with | h i j =>
        exact hlink_not_H (SimpleGraph.mem_edgeFinset.mp he1L) rfl rfl
          (SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp h1).2)
    have hC_ge : C_H.card + ∑ v : V, (C_v v).card ≤ C.card := by
      rw [← Finset.card_biUnion hdisj_Cv, ← Finset.card_union_of_disjoint hdisj_CH]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
        (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left))
    -- At each `v`, untouched link vertices `S_v := {i : Fin d | s(v, emb v i) ∉ C_H}` satisfy
    -- `|S_v| ≤ |C_v v| + α(L)` via `card_le_edges_add_indepNum`!
    have hCv_lb : ∀ v : V, d ≤ (C_v v).card + (C_H.filter fun e => v ∈ e).card + indepNum L := by
      intro v
      let S_v : Finset (Fin d) := Finset.univ.filter fun i => s(v, (emb v i).1) ∉ C_H
      have hSv_add : S_v.card + (C_H.filter fun e => v ∈ e).card = d := by
        have hcomp : (Finset.univ.filter fun i : Fin d => s(v, (emb v i).1) ∈ C_H).card =
            (C_H.filter fun e => v ∈ e).card := by
          refine Finset.card_bij (fun i _ => s(v, (emb v i).1))
            (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, Sym2.mem_mk_left _ _⟩)
            (fun i₁ _ i₂ _ heq => by
              rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
              · exact (emb v).injective (Subtype.ext h)
              · exact (H.ne_of_adj (emb v i₂).2 h).elim)
            (fun e he => by
              obtain ⟨heCH, hve⟩ := Finset.mem_filter.mp he
              have heH : e ∈ H.edgeFinset := (Finset.mem_inter.mp heCH).2
              induction e using Sym2.ind with | h x y =>
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · let i := (emb v).symm ⟨y, SimpleGraph.mem_edgeFinset.mp heH⟩
                exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i] using heCH⟩,
                  by simp [i]⟩
              · let i := (emb v).symm ⟨x, (SimpleGraph.mem_edgeFinset.mp heH).symm⟩
                exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i, Sym2.eq_swap] using heCH⟩,
                  by simp [i, Sym2.eq_swap]⟩)
        have htot : S_v.card + (Finset.univ.filter fun i : Fin d => s(v, (emb v i).1) ∈ C_H).card = d := by
          have hd : Disjoint S_v (Finset.univ.filter fun i : Fin d => s(v, (emb v i).1) ∈ C_H) :=
            Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hu : S_v ∪ (Finset.univ.filter fun i : Fin d => s(v, (emb v i).1) ∈ C_H) = Finset.univ := by
            ext i; simp only [S_v, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h : s(v, (emb v i).1) ∈ C_H <;> simp [h]
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        rw [hcomp] at htot; exact htot
      let LS := L.induce (S_v : Set (Fin d))
      have hfor := card_le_edges_add_indepNum LS
      have hSv_card : Fintype.card (S_v : Set (Fin d)) = S_v.card := Fintype.card_coe S_v
      rw [hSv_card] at hfor
      have hind_le : indepNum LS ≤ indepNum L := by
        obtain ⟨I, hI, hIc⟩ := exists_maxIndep LS
        rw [← hIc, ← Finset.card_image_of_injective I Subtype.val_injective]
        exact card_le_indepNum fun a ha b hb hadj => by
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
          exact hI a' ha' b' hb' hadj
      have hedge_le : LS.edgeFinset.card ≤ (C_v v).card := by
        refine Finset.card_le_card_of_injOn (Sym2.map fun i : {i : Fin d // i ∈ S_v} => (emb v i.1).1)
          (fun e he => ?_) (fun _ _ _ _ h => Sym2.map.injective
            (fun a b hab => Subtype.ext ((emb v).injective (Subtype.ext hab))) h)
        simp only [Finset.mem_coe] at he ⊢
        induction e using Sym2.ind with | h i j =>
        have hij : L.Adj i.1 j.1 := SimpleGraph.mem_edgeFinset.mp he
        have hvu : G.Adj v (emb v i.1).1 := Or.inl (emb v i.1).2
        have hvw : G.Adj v (emb v j.1).1 := Or.inl (emb v j.1).2
        have huw : G.Adj (emb v i.1).1 (emb v j.1).1 := Or.inr ⟨v, i.1, j.1, hij, rfl, rfl⟩
        let t : UndirTri G := ⟨{v, (emb v i.1).1, (emb v j.1).1}, ⟨by
          rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvu, G.ne_of_adj hvw]),
            Finset.card_pair (G.ne_of_adj huw)],
          fun p hp q hq hpq => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            all_goals
              first
              | exact (hpq rfl).elim | exact hvu | exact hvu.symm
              | exact hvw | exact hvw.symm | exact huw | exact huw.symm⟩⟩
        obtain ⟨f, hfC, hft⟩ := hC_cov.2 t (Finset.mem_univ t)
        have hte := triEdges_eq_of_verts (G.ne_of_adj hvu) (G.ne_of_adj hvw) (G.ne_of_adj huw) (rfl : t.1 = _)
        rw [hte, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hft
        have hf_eq : f = s((emb v i.1).1, (emb v j.1).1) := by
          rcases hft with rfl | rfl | rfl
          · exact ((Finset.mem_filter.mp i.2).2 (Finset.mem_inter.mpr ⟨hfC, SimpleGraph.mem_edgeFinset.mpr (emb v i.1).2⟩)).elim
          · rfl
          · exact ((Finset.mem_filter.mp j.2).2 (Finset.mem_inter.mpr ⟨hfC, SimpleGraph.mem_edgeFinset.mpr (emb v j.1).2⟩)).elim
        refine Finset.mem_inter.mpr ⟨by rw [Sym2.map_mk]; exact hf_eq ▸ hfC, Finset.mem_image.mpr
          ⟨s(i.1, j.1), SimpleGraph.mem_edgeFinset.mpr hij, rfl⟩⟩
      have hSv_le : S_v.card ≤ (C_v v).card + indepNum L :=
        hfor.trans (Nat.add_le_add (by convert hedge_le) hind_le)
      omega
    -- Sum `hCv_lb` over all `v : V`, using `∑ v, deg_{C_H}(v) = 2 * |C_H|` and `|C_H| ≤ |E(H)|`!
    have hsum_deg_CH : ∑ v : V, (C_H.filter fun e => v ∈ e).card = 2 * C_H.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      calc ∑ e ∈ C_H, ∑ v : V, (if v ∈ e then 1 else 0)
          = ∑ _e ∈ C_H, 2 := Finset.sum_congr rfl fun e he => by
              have heH := (Finset.mem_inter.mp he).2
              induction e using Sym2.ind with | h a b =>
              have hab : a ≠ b := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heH)
              rw [← Finset.card_filter]
              have hfilt : (Finset.univ.filter fun v : V => v ∈ s(a, b)) = {a, b} := by
                ext v; simp [Sym2.mem_iff]
              rw [hfilt, Finset.card_pair hab]
        _ = 2 * C_H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_all := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hCv_lb v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
      hsum_deg_CH] at hsum_all
    have hCH_le : C_H.card ≤ H.edgeFinset.card := Finset.card_le_card Finset.inter_subset_right
    have hmul_assoc : 2 * Fintype.card V * indepNum L = 2 * (Fintype.card V * indepNum L) := by ring
    omega
  -- Step 8: Packing lower bound when `Even d` via Eulerian orientation + maximal matching in `L[N⁺(v)]`!
  have hnu_lb : Even d → Fintype.card V * d ≤ 4 * nuUndir G (allUndirTris G) + 2 * Fintype.card V * indepNum L := by
    intro hd_even
    obtain ⟨dir, hdir_adj, hdir_anti, hdir_deg⟩ :=
      exists_eulerian_orientation H (fun v => by rw [hreg v]; exact hd_even)
    -- At each `v`, pick a maximal matching `M_v` in `L` restricted to `Out_v := {i | dir v (emb v i).1}`.
    have hmatch_v : ∀ v : V, ∃ Mv : Finset (Sym2 (Fin d)),
        IsMatching L Mv ∧
        (∀ e ∈ Mv, ∀ i ∈ e, dir v (emb v i).1) ∧
        d ≤ 4 * Mv.card + 2 * indepNum L := by
      intro v
      let Out_v : Finset (Fin d) := Finset.univ.filter fun i => dir v (emb v i).1
      have hOut_card : 2 * Out_v.card = d := by
        have hbij : Out_v.card = (Finset.univ.filter (dir v)).card := by
          refine Finset.card_bij (fun i _ => (emb v i).1)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => (emb v).injective (Subtype.ext h))
            (fun w hw => ⟨(emb v).symm ⟨w, hdir_adj v w (Finset.mem_filter.mp hw).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩,
              by simp⟩)
        rw [hbij, mul_comm, hdir_deg v, hreg v]
      let LOut := L.induce (Out_v : Set (Fin d))
      have hMne : (LOut.edgeFinset.powerset.filter (IsMatching LOut)).Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), IsMatching.empty LOut⟩⟩
      obtain ⟨M0, hM0_mem, hM0_max⟩ := Finset.exists_mem_eq_sup _ hMne Finset.card
      have hM0 : IsMatching LOut M0 := (Finset.mem_filter.mp hM0_mem).2
      -- Unmatched vertices of `Out_v` form an independent set in `LOut` (hence in `L`)!
      let Unm : Finset {i : Fin d // i ∈ Out_v} := Finset.univ.filter fun x => ¬ IsCovered M0 x
      have hUnm_ind : ∀ x ∈ Unm, ∀ y ∈ Unm, ¬ LOut.Adj x y := by
        intro x hx y hy hxy
        have hnotx := (Finset.mem_filter.mp hx).2
        have hnoty := (Finset.mem_filter.mp hy).2
        have hM1 : IsMatching LOut (insert s(x, y) M0) := by
          refine ⟨Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hxy) hM0.1, fun w => ?_⟩
          by_cases hw : w = x ∨ w = y
          · have h0 : (M0.filter fun e => w ∈ e).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
                rcases hw with rfl | rfl
                · exact hnotx ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
                · exact hnoty ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
            rw [Finset.filter_insert]; split_ifs
            · exact (Finset.card_insert_le _ _).trans (by omega)
            · omega
          · push Not at hw
            have hnotin : w ∉ s(x, y) := fun h => by rcases Sym2.mem_iff.mp h with rfl | rfl <;> tauto
            rw [Finset.filter_insert]; simp only [hnotin, ↓reduceIte]; exact hM0.2 w
        have hnotIn : s(x, y) ∉ M0 := fun hm => hnotx ⟨s(x, y), hm, Sym2.mem_mk_left _ _⟩
        have hle : (insert s(x, y) M0).card ≤ (LOut.edgeFinset.powerset.filter (IsMatching LOut)).sup Finset.card :=
          Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM1.1, hM1⟩)
        rw [Finset.card_insert_of_notMem hnotIn, hM0_max] at hle; omega
      have hUnm_le : Unm.card ≤ indepNum L := by
        rw [← Finset.card_image_of_injective Unm Subtype.val_injective]
        exact card_le_indepNum fun a ha b hb hadj => by
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
          exact hUnm_ind a' ha' b' hb' hadj
      have hCov_le : (Finset.univ.filter fun x : {i : Fin d // i ∈ Out_v} => IsCovered M0 x).card ≤ 2 * M0.card := by
        have hsub : (Finset.univ.filter fun x : {i : Fin d // i ∈ Out_v} => IsCovered M0 x) ⊆
            M0.biUnion fun e => Finset.univ.filter fun x => x ∈ e := fun x hx => by
          obtain ⟨e, heM, hxe⟩ := (Finset.mem_filter.mp hx).2
          exact Finset.mem_biUnion.mpr ⟨e, heM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩⟩
        calc _ ≤ (M0.biUnion fun e => Finset.univ.filter fun x => x ∈ e).card := Finset.card_le_card hsub
          _ ≤ ∑ e ∈ M0, (Finset.univ.filter fun x => x ∈ e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ M0, 2 := Finset.sum_le_sum fun e _ => by
              induction e using Sym2.ind with | h a b =>
              have h2 : (Finset.univ.filter fun x => x ∈ s(a, b)) ⊆ {a, b} := fun x hx => by
                rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp
              exact (Finset.card_le_card h2).trans (Finset.card_insert_le a {b})
          _ = 2 * M0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have htot : (Finset.univ.filter fun x : {i : Fin d // i ∈ Out_v} => IsCovered M0 x).card + Unm.card = Out_v.card := by
        have hd : Disjoint (Finset.univ.filter fun x : {i : Fin d // i ∈ Out_v} => IsCovered M0 x) Unm :=
          Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hu : (Finset.univ.filter fun x : {i : Fin d // i ∈ Out_v} => IsCovered M0 x) ∪ Unm = Finset.univ := by
          ext x; simp only [Unm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : IsCovered M0 x <;> simp [h]
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_coe]
      let Mv : Finset (Sym2 (Fin d)) := M0.image (Sym2.map Subtype.val)
      have hMv_card : Mv.card = M0.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      refine ⟨Mv, ⟨fun e he => ?_, fun i => ?_⟩, fun e he i hie => ?_, by omega⟩
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
        induction e0 using Sym2.ind with | h a b =>
        rw [Sym2.map_mk]
        exact SimpleGraph.mem_edgeFinset.mpr
          (show L.Adj a.1 b.1 from SimpleGraph.mem_edgeFinset.mp (hM0.1 he0))
      · refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
        obtain ⟨h1M, hi1⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2M, hi2⟩ := Finset.mem_filter.mp h2
        obtain ⟨f₁, hf1, rfl⟩ := Finset.mem_image.mp h1M
        obtain ⟨f₂, hf2, rfl⟩ := Finset.mem_image.mp h2M
        obtain ⟨a₁, ha1, ha1eq⟩ := Sym2.mem_map.mp hi1
        obtain ⟨a₂, ha2, ha2eq⟩ := Sym2.mem_map.mp hi2
        exact congrArg _ (hM0.edge_unique hf1 hf2 ha1 (Subtype.ext (ha1eq.trans ha2eq.symm) ▸ ha2))
      · obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hie
        exact (Finset.mem_filter.mp a.2).2
    choose Mv hMv_match hMv_out hMv_lb using hmatch_v
    -- Build pairwise edge-disjoint hub-link triangles across ALL `v : V` and `e ∈ Mv v`!
    let mkHubTri (v : V) (e : Sym2 (Fin d)) (he : e ∈ Mv v) : UndirTri G :=
      let i := e.out.1
      let j := e.out.2
      have hij : L.Adj i j := SimpleGraph.mem_edgeFinset.mp (e.out_eq ▸ (hMv_match v).1 he)
      let u := (emb v i).1
      let w := (emb v j).1
      have hvu : G.Adj v u := Or.inl (emb v i).2
      have hvw : G.Adj v w := Or.inl (emb v j).2
      have huw : G.Adj u w := Or.inr ⟨v, i, j, hij, rfl, rfl⟩
      ⟨{v, u, w}, ⟨by
        rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvu, G.ne_of_adj hvw]),
          Finset.card_pair (G.ne_of_adj huw)],
        fun p hp q hq hpq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          all_goals
            first
            | exact (hpq rfl).elim | exact hvu | exact hvu.symm
            | exact hvw | exact hvw.symm | exact huw | exact huw.symm⟩⟩
    let P_v (v : V) : Finset (UndirTri G) := (Mv v).attach.image fun e => mkHubTri v e.1 e.2
    let P : Finset (UndirTri G) := Finset.univ.biUnion P_v
    have hdisj_all : ∀ (v₁ v₂ : V) (e₁ : {e // e ∈ Mv v₁}) (e₂ : {e // e ∈ Mv v₂}),
        (v₁, e₁.1) ≠ (v₂, e₂.1) →
        Disjoint (triEdges (mkHubTri v₁ e₁.1 e₁.2)) (triEdges (mkHubTri v₂ e₂.1 e₂.2)) := by
      intro v₁ v₂ e₁ e₂ hne
      rw [Finset.disjoint_left]; intro f hf1 hf2
      have hout_eq_mk : ∀ e : Sym2 (Fin d), s(e.out.1, e.out.2) = e := fun e => e.out_eq
      have hout_mem : ∀ e : Sym2 (Fin d), e.out.1 ∈ e ∧ e.out.2 ∈ e := fun e => by
        rcases h : e.out with ⟨i, j⟩
        have heq : s(i, j) = e := by change Quot.mk _ (i, j) = e; rw [← h]; exact e.out_eq
        rw [← heq]; exact ⟨Sym2.mem_mk_left i j, Sym2.mem_mk_right i j⟩
      have h1L : L.Adj e₁.1.out.1 e₁.1.out.2 := SimpleGraph.mem_edgeFinset.mp (e₁.1.out_eq ▸ (hMv_match v₁).1 e₁.2)
      have h2L : L.Adj e₂.1.out.1 e₂.1.out.2 := SimpleGraph.mem_edgeFinset.mp (e₂.1.out_eq ▸ (hMv_match v₂).1 e₂.2)
      have hte1 := triEdges_eq_of_verts (H.ne_of_adj (emb v₁ e₁.1.out.1).2) (H.ne_of_adj (emb v₁ e₁.1.out.2).2)
        (fun h => L.ne_of_adj h1L ((emb v₁).injective (Subtype.ext h))) (rfl : (mkHubTri v₁ e₁.1 e₁.2).1 = _)
      have hte2 := triEdges_eq_of_verts (H.ne_of_adj (emb v₂ e₂.1.out.1).2) (H.ne_of_adj (emb v₂ e₂.1.out.2).2)
        (fun h => L.ne_of_adj h2L ((emb v₂).injective (Subtype.ext h))) (rfl : (mkHubTri v₂ e₂.1 e₂.2).1 = _)
      rw [hte1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hf1
      rw [hte2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hf2
      have hd1a : dir v₁ (emb v₁ e₁.1.out.1).1 := hMv_out v₁ e₁.1 e₁.2 e₁.1.out.1 (hout_mem e₁.1).1
      have hd1b : dir v₁ (emb v₁ e₁.1.out.2).1 := hMv_out v₁ e₁.1 e₁.2 e₁.1.out.2 (hout_mem e₁.1).2
      have hd2a : dir v₂ (emb v₂ e₂.1.out.1).1 := hMv_out v₂ e₂.1 e₂.2 e₂.1.out.1 (hout_mem e₂.1).1
      have hd2b : dir v₂ (emb v₂ e₂.1.out.2).1 := hMv_out v₂ e₂.1 e₂.2 e₂.1.out.2 (hout_mem e₂.1).2
      -- Compare all 9 edge-pair cases!
      rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with h | h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl, hu⟩ | ⟨h1, h2⟩
        · have hi := (emb v₁).injective (Subtype.ext hu)
          have heq := (hMv_match v₁).edge_unique e₁.2 e₂.2 (hout_mem e₁.1).1 (hi ▸ (hout_mem e₂.1).1)
          exact hne (Prod.ext rfl heq)
        · exact hdir_anti v₁ v₂ (h2 ▸ hd1a) (h1.symm ▸ hd2a)
      · have hH : s((emb v₂ e₂.1.out.1).1, (emb v₂ e₂.1.out.2).1) ∈ H.edgeFinset := by
          rw [← h]; exact SimpleGraph.mem_edgeFinset.mpr (emb v₁ e₁.1.out.1).2
        exact hlink_not_H h2L rfl rfl (SimpleGraph.mem_edgeFinset.mp hH)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, hu⟩ | ⟨h1, h2⟩
        · have hi := (emb v₁).injective (Subtype.ext hu)
          have heq := (hMv_match v₁).edge_unique e₁.2 e₂.2 (hout_mem e₁.1).1 (hi ▸ (hout_mem e₂.1).2)
          exact hne (Prod.ext rfl heq)
        · exact hdir_anti v₁ v₂ (h2 ▸ hd1a) (h1.symm ▸ hd2b)
      · have hH : s((emb v₁ e₁.1.out.1).1, (emb v₁ e₁.1.out.2).1) ∈ H.edgeFinset := by
          rw [h]; exact SimpleGraph.mem_edgeFinset.mpr (emb v₂ e₂.1.out.1).2
        exact hlink_not_H h1L rfl rfl (SimpleGraph.mem_edgeFinset.mp hH)
      · rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hv := hlink_uniq_hub h1L rfl rfl h2L hx.symm hy.symm; subst hv
          have hi := (emb v₁).injective (Subtype.ext hx)
          have hj := (emb v₁).injective (Subtype.ext hy)
          have heq12 : e₁.1 = e₂.1 := by rw [← hout_eq_mk e₁.1, ← hout_eq_mk e₂.1, hi, hj]
          exact hne (Prod.ext rfl heq12)
        · have hv := hlink_uniq_hub h1L rfl rfl h2L.symm hx.symm hy.symm; subst hv
          have hi := (emb v₁).injective (Subtype.ext hx)
          have hj := (emb v₁).injective (Subtype.ext hy)
          have heq12 : e₁.1 = e₂.1 := by rw [← hout_eq_mk e₁.1, ← hout_eq_mk e₂.1, hi, hj, Sym2.eq_swap]
          exact hne (Prod.ext rfl heq12)
      · have hH : s((emb v₁ e₁.1.out.1).1, (emb v₁ e₁.1.out.2).1) ∈ H.edgeFinset := by
          rw [h]; exact SimpleGraph.mem_edgeFinset.mpr (emb v₂ e₂.1.out.2).2
        exact hlink_not_H h1L rfl rfl (SimpleGraph.mem_edgeFinset.mp hH)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, hu⟩ | ⟨h1, h2⟩
        · have hi := (emb v₁).injective (Subtype.ext hu)
          have heq := (hMv_match v₁).edge_unique e₁.2 e₂.2 (hout_mem e₁.1).2 (hi ▸ (hout_mem e₂.1).1)
          exact hne (Prod.ext rfl heq)
        · exact hdir_anti v₁ v₂ (h2 ▸ hd1b) (h1.symm ▸ hd2a)
      · have hH : s((emb v₂ e₂.1.out.1).1, (emb v₂ e₂.1.out.2).1) ∈ H.edgeFinset := by
          rw [← h]; exact SimpleGraph.mem_edgeFinset.mpr (emb v₁ e₁.1.out.2).2
        exact hlink_not_H h2L rfl rfl (SimpleGraph.mem_edgeFinset.mp hH)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, hu⟩ | ⟨h1, h2⟩
        · have hi := (emb v₁).injective (Subtype.ext hu)
          have heq := (hMv_match v₁).edge_unique e₁.2 e₂.2 (hout_mem e₁.1).2 (hi ▸ (hout_mem e₂.1).2)
          exact hne (Prod.ext rfl heq)
        · exact hdir_anti v₁ v₂ (h2 ▸ hd1b) (h1.symm ▸ hd2b)
    have hP_pack : IsUndirTriPacking G (allUndirTris G) P := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      obtain ⟨v₁, _, ht1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨v₂, _, ht2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp ht2
      refine hdisj_all v₁ v₂ e₁ e₂ fun heq => hne ?_
      obtain ⟨rfl, he⟩ := Prod.mk.inj heq
      have : e₁ = e₂ := Subtype.ext he
      subst this; rfl
    have hP_card : P.card = ∑ v : V, (Mv v).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_image_of_injOn (fun e₁ _ e₂ _ heq => by
          by_contra hne
          obtain ⟨f, hf⟩ := triEdges_nonempty (mkHubTri v e₁.1 e₁.2)
          exact Finset.disjoint_left.mp (hdisj_all v v e₁ e₂ fun h => hne (Subtype.ext (Prod.mk.inj h).2))
            hf (heq ▸ hf)), Finset.card_attach]
      · intro v₁ _ v₂ _ hne
        change Disjoint (P_v v₁) (P_v v₂)
        rw [Finset.disjoint_left]; intro t h1 h2
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h2
        obtain ⟨f, hf⟩ := triEdges_nonempty (mkHubTri v₁ e₁.1 e₁.2)
        exact Finset.disjoint_left.mp (hdisj_all v₁ v₂ e₁ e₂ fun h => hne (Prod.mk.inj h).1)
          hf (heq ▸ hf)
    have hsum_lb := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hMv_lb v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hsum_lb
    have hle := card_le_nuUndir hP_pack
    rw [hP_card] at hle
    have hmul_assoc : Fintype.card V * (2 * indepNum L) = 2 * Fintype.card V * indepNum L := by ring
    omega
  exact ⟨hk4, htri_card, htauStar_le, htau_lb, hnu_ub, hnu_lb⟩

/-! ### Explicit `mcGeeP3` Witness (`48` Exact Triangles, `K₄`-Free, `τ* ≤ 18`) -/

/-- The 24-vertex 3-regular girth-7 McGee graph on `Fin 24`. -/
def mcGeeGraph : SimpleGraph (Fin 24) where
  Adj u v :=
    (u.val + 1) % 24 = v.val ∨ (v.val + 1) % 24 = u.val ∨
    (u.val % 3 = 0 ∧ (u.val + 12) % 24 = v.val) ∨
    (u.val % 3 = 1 ∧ (u.val + 7) % 24 = v.val) ∨
    (u.val % 3 = 2 ∧ (u.val + 17) % 24 = v.val)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The 3-vertex triangle-free path link `P₃` (`2` edges: `(0, 1)` and `(1, 2)`). -/
def p3Link : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def mcGeeNbrs (u : Fin 24) : List (Fin 24) :=
  match u.val with
  | 0 => [1, 12, 23]
  | 1 => [0, 2, 8]
  | 2 => [1, 3, 19]
  | 3 => [2, 4, 15]
  | 4 => [3, 5, 11]
  | 5 => [4, 6, 22]
  | 6 => [5, 7, 18]
  | 7 => [6, 8, 14]
  | 8 => [1, 7, 9]
  | 9 => [8, 10, 21]
  | 10 => [9, 11, 17]
  | 11 => [4, 10, 12]
  | 12 => [0, 11, 13]
  | 13 => [12, 14, 20]
  | 14 => [7, 13, 15]
  | 15 => [3, 14, 16]
  | 16 => [15, 17, 23]
  | 17 => [10, 16, 18]
  | 18 => [6, 17, 19]
  | 19 => [2, 18, 20]
  | 20 => [13, 19, 21]
  | 21 => [9, 20, 22]
  | 22 => [5, 21, 23]
  | _ => [0, 16, 22]

private lemma mcGeeGraph_adj_iff_mem_nbrs :
    ∀ u v : Fin 24, mcGeeGraph.Adj u v ↔ v ∈ mcGeeNbrs u := by
  have hdec : ∀ u v : Fin 24,
      ((u.val + 1) % 24 = v.val ∨ (v.val + 1) % 24 = u.val ∨
       (u.val % 3 = 0 ∧ (u.val + 12) % 24 = v.val) ∨
       (u.val % 3 = 1 ∧ (u.val + 7) % 24 = v.val) ∨
       (u.val % 3 = 2 ∧ (u.val + 17) % 24 = v.val)) ↔ v ∈ mcGeeNbrs u := by decide +kernel
  exact hdec

private lemma mcGeeGraph_regular : ∀ v : Fin 24, mcGeeGraph.degree v = 3 := by
  have hlen : ∀ v : Fin 24, (mcGeeNbrs v).length = 3 ∧ (mcGeeNbrs v).Nodup := by decide +kernel
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : mcGeeGraph.neighborFinset v = (mcGeeNbrs v).toFinset := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset, mcGeeGraph_adj_iff_mem_nbrs]
  rw [heq, List.toFinset_card_of_nodup (hlen v).2, (hlen v).1]

private lemma mcGeeGraph_girth7 : HasGirthAtLeastSeven mcGeeGraph := by
  have hno3 : ∀ a b c : Fin 24, mcGeeGraph.Adj a b → mcGeeGraph.Adj b c → mcGeeGraph.Adj c a → False := by
    have hchk : (List.finRange 24).all (fun a =>
      (mcGeeNbrs a).all (fun b =>
        (mcGeeNbrs b).all (fun c => !(a ∈ mcGeeNbrs c)))) = true := by decide +kernel
    intro a b c hab hbc hca
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk a (List.mem_finRange a))
      b ((mcGeeGraph_adj_iff_mem_nbrs a b).mp hab)) c ((mcGeeGraph_adj_iff_mem_nbrs b c).mp hbc)
    simp [(mcGeeGraph_adj_iff_mem_nbrs c a).mp hca] at h1
  have hno4 : ∀ a b c d : Fin 24, a ≠ c → b ≠ d →
      mcGeeGraph.Adj a b → mcGeeGraph.Adj b c → mcGeeGraph.Adj c d → mcGeeGraph.Adj d a → False := by
    have hchk : (List.finRange 24).all (fun a =>
      (mcGeeNbrs a).all (fun b =>
        (mcGeeNbrs b).all (fun c =>
          c == a || (mcGeeNbrs c).all (fun d =>
            d == b || !(a ∈ mcGeeNbrs d))))) = true := by decide +kernel
    intro a b c d hac hbd hab hbc hcd hda
    have ha := List.all_eq_true.mp hchk a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b ((mcGeeGraph_adj_iff_mem_nbrs a b).mp hab)
    have hc := List.all_eq_true.mp hb c ((mcGeeGraph_adj_iff_mem_nbrs b c).mp hbc)
    simp only [Bool.or_eq_true, beq_iff_eq, hac.symm, false_or] at hc
    have hd := List.all_eq_true.mp hc d ((mcGeeGraph_adj_iff_mem_nbrs c d).mp hcd)
    simp [hbd.symm, (mcGeeGraph_adj_iff_mem_nbrs d a).mp hda] at hd
  have hno5_check : ∀ a b c d e : Fin 24,
      a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e →
      mcGeeGraph.Adj a b → mcGeeGraph.Adj b c → mcGeeGraph.Adj c d →
      mcGeeGraph.Adj d e → mcGeeGraph.Adj e a → False := by
    have hchk : (List.finRange 24).all (fun a =>
      (mcGeeNbrs a).all (fun b =>
        (mcGeeNbrs b).all (fun c =>
          c == a || (mcGeeNbrs c).all (fun d =>
            d == b || d == a || (mcGeeNbrs d).all (fun e =>
              e == c || e == b || e == a || !(a ∈ mcGeeNbrs e)))))) = true := by
      decide +kernel
    intro a b c d e hac had hbd hbe hce hab hbc hcd hde hea
    have ha := List.all_eq_true.mp hchk a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b ((mcGeeGraph_adj_iff_mem_nbrs a b).mp hab)
    have hc := List.all_eq_true.mp hb c ((mcGeeGraph_adj_iff_mem_nbrs b c).mp hbc)
    simp only [Bool.or_eq_true, beq_iff_eq, hac.symm, false_or] at hc
    have hd := List.all_eq_true.mp hc d ((mcGeeGraph_adj_iff_mem_nbrs c d).mp hcd)
    simp only [Bool.or_eq_true, beq_iff_eq, hbd.symm, had.symm, false_or] at hd
    have he := List.all_eq_true.mp hd e ((mcGeeGraph_adj_iff_mem_nbrs d e).mp hde)
    simp only [Bool.or_eq_true, beq_iff_eq, hce.symm, hbe.symm, Bool.not_eq_true',
      decide_eq_false_iff_not, false_or] at he
    rcases he with rfl | hna
    · exact mcGeeGraph.loopless.irrefl e hea
    · exact hna ((mcGeeGraph_adj_iff_mem_nbrs e a).mp hea)
  have hno6_check : ∀ a b c d e g : Fin 24,
      a ≠ c → a ≠ d → a ≠ e → b ≠ d → b ≠ e → b ≠ g → c ≠ e → c ≠ g → d ≠ g →
      mcGeeGraph.Adj a b → mcGeeGraph.Adj b c → mcGeeGraph.Adj c d →
      mcGeeGraph.Adj d e → mcGeeGraph.Adj e g → mcGeeGraph.Adj g a → False := by
    have hchk : (List.finRange 24).all (fun a =>
      (mcGeeNbrs a).all (fun b =>
        (mcGeeNbrs b).all (fun c =>
          c == a || (mcGeeNbrs c).all (fun d =>
            d == b || d == a || (mcGeeNbrs d).all (fun e =>
              e == c || e == b || e == a || (mcGeeNbrs e).all (fun g =>
                g == d || g == c || g == b || g == a || !(a ∈ mcGeeNbrs g))))))) = true := by
      decide +kernel
    intro a b c d e g hac had hae hbd hbe hbg hce hcg hdg hab hbc hcd hde heg hga
    have ha := List.all_eq_true.mp hchk a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b ((mcGeeGraph_adj_iff_mem_nbrs a b).mp hab)
    have hc := List.all_eq_true.mp hb c ((mcGeeGraph_adj_iff_mem_nbrs b c).mp hbc)
    simp only [Bool.or_eq_true, beq_iff_eq, hac.symm, false_or] at hc
    have hd := List.all_eq_true.mp hc d ((mcGeeGraph_adj_iff_mem_nbrs c d).mp hcd)
    simp only [Bool.or_eq_true, beq_iff_eq, hbd.symm, had.symm, false_or] at hd
    have he := List.all_eq_true.mp hd e ((mcGeeGraph_adj_iff_mem_nbrs d e).mp hde)
    simp only [Bool.or_eq_true, beq_iff_eq, hce.symm, hbe.symm, hae.symm, false_or] at he
    have hg := List.all_eq_true.mp he g ((mcGeeGraph_adj_iff_mem_nbrs e g).mp heg)
    simp only [Bool.or_eq_true, beq_iff_eq, hdg.symm, hcg.symm, hbg.symm, Bool.not_eq_true',
      decide_eq_false_iff_not, false_or] at hg
    rcases hg with rfl | hna
    · exact mcGeeGraph.loopless.irrefl g hga
    · exact hna ((mcGeeGraph_adj_iff_mem_nbrs g a).mp hga)
  refine ⟨hno3, hno4, ?_, ?_⟩
  · intro f hf hadj
    exact hno5_check (f 0) (f 1) (f 2) (f 3) (f 4)
      (fun h => absurd (hf h) (by decide)) (fun h => absurd (hf h) (by decide))
      (fun h => absurd (hf h) (by decide)) (fun h => absurd (hf h) (by decide))
      (fun h => absurd (hf h) (by decide))
      (hadj 0) (hadj 1) (hadj 2) (hadj 3) (hadj 4)
  · intro f hf hadj
    exact hno6_check (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
      (fun h => absurd (hf h) (by decide)) (fun h => absurd (hf h) (by decide))
      (fun h => absurd (hf h) (by decide)) (fun h => absurd (hf h) (by decide))
      (fun h => absurd (hf h) (by decide)) (fun h => absurd (hf h) (by decide))
      (fun h => absurd (hf h) (by decide)) (fun h => absurd (hf h) (by decide))
      (fun h => absurd (hf h) (by decide))
      (hadj 0) (hadj 1) (hadj 2) (hadj 3) (hadj 4) (hadj 5)

/-- Explicit neighborhood bijection for `mcGeeGraph` (every vertex has degree `3`). -/
noncomputable def mcGeeEmb (v : Fin 24) : Fin 3 ≃ {u : Fin 24 // mcGeeGraph.Adj v u} :=
  (Fintype.equivFinOfCardEq (by
    have h := mcGeeGraph_regular v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
    rw [Fintype.card_subtype]
    convert h using 2
    ext u; simp [SimpleGraph.mem_neighborFinset])).symm

/-- Explicit 24-vertex girth-7 link product `McGee ⋉ P₃`. -/
noncomputable abbrev mcGeeP3 : SimpleGraph (Fin 24) :=
  girthLinkProduct mcGeeGraph p3Link mcGeeEmb

private lemma girthLinkProduct_concrete_24_3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hreg : ∀ v : V, H.degree v = 3)
    (hg7 : HasGirthAtLeastSeven H) (L : SimpleGraph (Fin 3)) (hLtf : L.CliqueFree 3)
    (emb : ∀ v : V, Fin 3 ≃ {u : V // H.Adj v u})
    (hV : Fintype.card V = 24) (hLe : L.edgeFinset.card = 2) :
    let G := girthLinkProduct H L emb
    G.CliqueFree 4 ∧
    (allUndirTris G).card = 48 ∧
    tauStarUndir G (allUndirTris G) ≤ 18 := by
  intro G
  obtain ⟨hk4, hcard, hts, _, _, _⟩ := girthLinkProduct_k4Free_and_bounds H hreg hg7 L hLtf emb
  have hcard' : (allUndirTris G).card = 48 := by
    change Fintype.card (UndirTri G) = 48
    rw [hcard, hV, hLe]
  have hts' : tauStarUndir G (allUndirTris G) ≤ 18 := by
    rw [hV] at hts
    generalize tauStarUndir G (allUndirTris G) = x at hts ⊢
    norm_num at hts; linarith
  exact ⟨hk4, hcard', hts'⟩

/-- **Theorem 1.4 (Explicit Witness `mcGeeP3`):**
`mcGeeP3 = McGee ⋉ P₃` is strictly `K₄`-free, has EXACTLY `48` triangles (zero parasitic
triangles), and satisfies `tauStarUndir mcGeeP3 (allUndirTris mcGeeP3) ≤ 18`. -/
theorem mcGeeP3_k4Free_and_exact_triangles :
    mcGeeP3.CliqueFree 4 ∧
    (allUndirTris mcGeeP3).card = 48 ∧
    tauStarUndir mcGeeP3 (allUndirTris mcGeeP3) ≤ 18 := by
  have hp3tf : p3Link.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [p3Link] at hab hac hbc
  have hp3e : p3Link.edgeFinset.card = 2 := by
    have heq : p3Link.edgeFinset = {s((0 : Fin 3), 1), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with | h a b =>
      rw [SimpleGraph.mem_edgeFinset]
      fin_cases a <;> fin_cases b <;> simp [p3Link]
    rw [heq, Finset.card_pair]
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  exact girthLinkProduct_concrete_24_3 mcGeeGraph mcGeeGraph_regular mcGeeGraph_girth7
    p3Link hp3tf mcGeeEmb (Fintype.card_fin 24) hp3e

/-! ### Balanced `k`-Blowups `G[k]` -/

/-- Balanced `k`-blowup `G[k]` on `V × Fin k`. -/
def graphBlowup {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V × Fin k) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩

/-- **Theorem 1.4(2b) — Balanced `k`-Blowups Preserve `K₄`-Freeness and Scale `τ, ν` by `k²`:**
For any `k ≥ 1`, `G[k]` is `K₄`-free whenever `G` is `K₄`-free, with
`k ^ 2 * tauUndir G (allUndirTris G) ≤ tauUndir (graphBlowup G k) (allUndirTris (graphBlowup G k))`
and `k ^ 2 * nuUndir G (allUndirTris G) ≤ nuUndir (graphBlowup G k) (allUndirTris (graphBlowup G k))`. -/
theorem k4Free_blowup_preserves_k4Free_and_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hk4 : G.CliqueFree 4) {k : ℕ} (hk : 1 ≤ k) :
    (graphBlowup G k).CliqueFree 4 ∧
    k ^ 2 * tauUndir G (allUndirTris G) ≤
      tauUndir (graphBlowup G k) (allUndirTris (graphBlowup G k)) ∧
    k ^ 2 * nuUndir G (allUndirTris G) ≤
      nuUndir (graphBlowup G k) (allUndirTris (graphBlowup G k)) := by
  let Gk := graphBlowup G k
  have hGk4 : Gk.CliqueFree 4 := by
    intro S ⟨hS_clq, hS4⟩
    have hinj : Set.InjOn Prod.fst (S : Set (V × Fin k)) := fun x hx y hy heq => by
      by_contra hne
      have hadj : G.Adj x.1 y.1 := hS_clq hx hy hne
      exact G.loopless.irrefl x.1 (heq ▸ hadj)
    refine hk4 (S.image Prod.fst) ⟨fun u hu v hv huv => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hS_clq hx hy fun h => huv (congrArg Prod.fst h)
    · rw [Finset.card_image_of_injOn hinj, hS4]
  -- Transversal averaging over `φ : V → Fin k` proves `k^2 * τ(G) ≤ τ(G[k])`!
  have htau_ge : k ^ 2 * tauUndir G (allUndirTris G) ≤ tauUndir Gk (allUndirTris Gk) := by
    obtain ⟨C', hC'_cov, hC'_card⟩ := exists_min_undirTriCover Gk (allUndirTris Gk)
    let Cphi (φ : V → Fin k) : Finset (Sym2 V) :=
      G.edgeFinset.filter fun e => e.map (fun v => (v, φ v)) ∈ C'
    have hphi_cov : ∀ φ : V → Fin k, IsUndirTriCover G (allUndirTris G) (Cphi φ) := by
      intro φ
      refine ⟨Finset.filter_subset _ _, fun t _ => ?_⟩
      obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp t.2.1
      have hne1 : (a, φ a) ≠ (b, φ b) := fun h => hab (congrArg Prod.fst h)
      have hne2 : (a, φ a) ≠ (c, φ c) := fun h => hac (congrArg Prod.fst h)
      have hne3 : (b, φ b) ≠ (c, φ c) := fun h => hbc (congrArg Prod.fst h)
      let t' : UndirTri Gk := ⟨{(a, φ a), (b, φ b), (c, φ c)}, ⟨by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3],
        fun p hp q hq hpq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          all_goals
            first
            | exact (hpq rfl).elim
            | exact t.2.2 _ (by rw [ht_eq]; simp) _ (by rw [ht_eq]; simp) hab
            | exact t.2.2 _ (by rw [ht_eq]; simp) _ (by rw [ht_eq]; simp) hab.symm
            | exact t.2.2 _ (by rw [ht_eq]; simp) _ (by rw [ht_eq]; simp) hac
            | exact t.2.2 _ (by rw [ht_eq]; simp) _ (by rw [ht_eq]; simp) hac.symm
            | exact t.2.2 _ (by rw [ht_eq]; simp) _ (by rw [ht_eq]; simp) hbc
            | exact t.2.2 _ (by rw [ht_eq]; simp) _ (by rw [ht_eq]; simp) hbc.symm⟩⟩
      obtain ⟨f, hfC', hft'⟩ := hC'_cov.2 t' (Finset.mem_univ t')
      have hte' := triEdges_eq_of_verts hne1 hne2 hne3 (rfl : t'.1 = _)
      have hte := triEdges_eq_of_verts hab hac hbc ht_eq
      rw [hte', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hft'
      rcases hft' with rfl | rfl | rfl
      · exact ⟨s(a, b), Finset.mem_filter.mpr ⟨triEdges_subset_edgeFinset t (by rw [hte]; simp), hfC'⟩, by rw [hte]; simp⟩
      · exact ⟨s(b, c), Finset.mem_filter.mpr ⟨triEdges_subset_edgeFinset t (by rw [hte]; simp), hfC'⟩, by rw [hte]; simp⟩
      · exact ⟨s(a, c), Finset.mem_filter.mpr ⟨triEdges_subset_edgeFinset t (by rw [hte]; simp), hfC'⟩, by rw [hte]; simp⟩
    -- Double-count `∑ φ, |Cphi φ|` vs `∑ e' ∈ C', k ^ (|V| - 2)`:
    have hsum_le : ∑ φ : V → Fin k, (Cphi φ).card ≤ C'.card * k ^ (Fintype.card V - 2) := by
      have hswap : ∑ φ : V → Fin k, (Cphi φ).card =
          ∑ e' ∈ C', (Finset.univ.filter fun φ : V → Fin k =>
            ∃ e ∈ G.edgeFinset, e.map (fun v => (v, φ v)) = e').card := by
        have h1 : ∀ φ : V → Fin k, (Cphi φ).card =
            (C'.filter fun e' => ∃ e ∈ G.edgeFinset, e.map (fun v => (v, φ v)) = e').card := fun φ =>
          Finset.card_bij (fun e _ => e.map fun v => (v, φ v))
            (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2, e, (Finset.mem_filter.mp he).1, rfl⟩)
            (fun e₁ _ e₂ _ heq => by
              have hfst := congrArg (Sym2.map Prod.fst) heq
              simpa [Sym2.map_map] using hfst)
            (fun e' he' => by
              obtain ⟨he'C, e, heG, rfl⟩ := Finset.mem_filter.mp he'
              exact ⟨e, Finset.mem_filter.mpr ⟨heG, he'C⟩, rfl⟩)
        simp_rw [h1, Finset.card_filter]; rw [Finset.sum_comm]
      rw [hswap]
      calc ∑ e' ∈ C', (Finset.univ.filter fun φ : V → Fin k =>
              ∃ e ∈ G.edgeFinset, e.map (fun v => (v, φ v)) = e').card
          ≤ ∑ _e' ∈ C', k ^ (Fintype.card V - 2) := Finset.sum_le_sum fun e' he' => by
              have he'G : e' ∈ Gk.edgeFinset := hC'_cov.1 he'
              induction e' using Sym2.ind with | h p q =>
              have hpq : G.Adj p.1 q.1 := SimpleGraph.mem_edgeFinset.mp he'G
              have hne : p.1 ≠ q.1 := G.ne_of_adj hpq
              have hsub : (Finset.univ.filter fun φ : V → Fin k =>
                  ∃ e ∈ G.edgeFinset, e.map (fun v => (v, φ v)) = s(p, q)) ⊆
                  Finset.univ.filter fun φ : V → Fin k => φ p.1 = p.2 ∧ φ q.1 = q.2 := by
                intro φ hφ
                obtain ⟨e, _, heq⟩ := (Finset.mem_filter.mp hφ).2
                induction e using Sym2.ind with | h u w =>
                rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · obtain ⟨hu, hfu⟩ := Prod.mk.inj h1; obtain ⟨hw, hfw⟩ := Prod.mk.inj h2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hfu, hw ▸ hfw⟩
                · obtain ⟨hu, hfu⟩ := Prod.mk.inj h1; obtain ⟨hw, hfw⟩ := Prod.mk.inj h2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw ▸ hfw, hu ▸ hfu⟩
              refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
              let S2 : Finset V := {p.1, q.1}
              have hS2c : S2.card = 2 := Finset.card_pair hne
              have hbij : (Finset.univ.filter fun φ : V → Fin k => φ p.1 = p.2 ∧ φ q.1 = q.2).card =
                  Fintype.card ({v : V // v ∉ S2} → Fin k) := by
                refine Finset.card_bij (fun φ _ x => φ x.1) (fun _ _ => Finset.mem_univ _)
                  (fun φ₁ h1 φ₂ h2 heq => by
                    funext v
                    by_cases hv : v ∈ S2
                    · simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hv
                      rcases hv with rfl | rfl
                      · exact (Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm
                      · exact (Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm
                    · exact congrFun heq ⟨v, hv⟩)
                  (fun ψ _ => ⟨fun v => if hv : v = p.1 then p.2 else if hv2 : v = q.1 then q.2
                    else ψ ⟨v, by simp [S2, hv, hv2]⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [hne.symm]⟩,
                    by funext ⟨v, hv⟩; have h1 : v ≠ p.1 := fun h => hv (by simp [S2, h])
                       have h2 : v ≠ q.1 := fun h => hv (by simp [S2, h])
                       simp [h1, h2]⟩)
              rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hS2c]
        _ = C'.card * k ^ (Fintype.card V - 2) := by rw [Finset.sum_const, smul_eq_mul]
    by_cases hV2 : 2 ≤ Fintype.card V
    · have hsum_ge : tauUndir G (allUndirTris G) * k ^ Fintype.card V ≤ ∑ φ : V → Fin k, (Cphi φ).card := by
        calc tauUndir G (allUndirTris G) * k ^ Fintype.card V
            = ∑ _φ : V → Fin k, tauUndir G (allUndirTris G) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ ∑ φ : V → Fin k, (Cphi φ).card := Finset.sum_le_sum fun φ _ => tauUndir_le_card (hphi_cov φ)
      have hpow : k ^ Fintype.card V = k ^ 2 * k ^ (Fintype.card V - 2) := by
        rw [← pow_add, Nat.add_sub_of_le hV2]
      have hpos : 0 < k ^ (Fintype.card V - 2) := Nat.pow_pos (by omega)
      have hmul : (k ^ 2 * tauUndir G (allUndirTris G)) * k ^ (Fintype.card V - 2) ≤
          C'.card * k ^ (Fintype.card V - 2) := by
        calc _ = tauUndir G (allUndirTris G) * k ^ Fintype.card V := by rw [hpow]; ring
          _ ≤ C'.card * k ^ (Fintype.card V - 2) := hsum_ge.trans hsum_le
      rw [← hC'_card]; exact Nat.le_of_mul_le_mul_right hmul hpos
    · -- `|V| < 2` => `G` has 0 triangles, so `tauUndir G = 0`!
      have htau0 : tauUndir G (allUndirTris G) = 0 := by
        refine Nat.eq_zero_of_le_zero (tauUndir_le_card (C := ∅) ⟨Finset.empty_subset _, fun t _ => ?_⟩)
        have h3 := t.2.1; have hle := Finset.card_le_univ t.1; omega
      simp [htau0]
  -- Packing blowup `{(u, a), (v, b), (w, (a+b) % k)}` gives `k^2 * ν(G) ≤ ν(G[k])`!
  have hnu_ge : k ^ 2 * nuUndir G (allUndirTris G) ≤ nuUndir Gk (allUndirTris Gk) := by
    obtain ⟨P, hP, hPc⟩ := exists_max_undirTriPacking G (allUndirTris G)
    let pickTri (t : UndirTri G) (ab : Fin k × Fin k) : UndirTri Gk :=
      let h3 := Finset.card_eq_three.mp t.2.1
      let u := h3.choose; let v := h3.choose_spec.choose; let w := h3.choose_spec.choose_spec.choose
      have hs := h3.choose_spec.choose_spec.choose_spec
      let c : Fin k := ⟨(ab.1.val + ab.2.val) % k, Nat.mod_lt _ (by omega)⟩
      have hne1 : (u, ab.1) ≠ (v, ab.2) := fun h => hs.1 (congrArg Prod.fst h)
      have hne2 : (u, ab.1) ≠ (w, c) := fun h => hs.2.1 (congrArg Prod.fst h)
      have hne3 : (v, ab.2) ≠ (w, c) := fun h => hs.2.2.1 (congrArg Prod.fst h)
      ⟨{(u, ab.1), (v, ab.2), (w, c)}, ⟨by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3],
        fun p hp q hq hpq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          all_goals
            first
            | exact (hpq rfl).elim
            | exact t.2.2 _ (by rw [hs.2.2.2]; simp [u]) _ (by rw [hs.2.2.2]; simp [v]) hs.1
            | exact t.2.2 _ (by rw [hs.2.2.2]; simp [v]) _ (by rw [hs.2.2.2]; simp [u]) hs.1.symm
            | exact t.2.2 _ (by rw [hs.2.2.2]; simp [u]) _ (by rw [hs.2.2.2]; simp [w]) hs.2.1
            | exact t.2.2 _ (by rw [hs.2.2.2]; simp [w]) _ (by rw [hs.2.2.2]; simp [u]) hs.2.1.symm
            | exact t.2.2 _ (by rw [hs.2.2.2]; simp [v]) _ (by rw [hs.2.2.2]; simp [w]) hs.2.2.1
            | exact t.2.2 _ (by rw [hs.2.2.2]; simp [w]) _ (by rw [hs.2.2.2]; simp [v]) hs.2.2.1.symm⟩⟩
    have hdisj : ∀ (t₁ t₂ : UndirTri G), t₁ ∈ P → t₂ ∈ P →
        ∀ (ab₁ ab₂ : Fin k × Fin k), (t₁, ab₁) ≠ (t₂, ab₂) →
        Disjoint (triEdges (pickTri t₁ ab₁)) (triEdges (pickTri t₂ ab₂)) := by
      intro t₁ t₂ ht₁ ht₂ ab₁ ab₂ hne
      by_cases ht12 : t₁ = t₂
      · subst ht12
        have hab_ne : ab₁ ≠ ab₂ := fun h => hne (Prod.ext rfl h)
        rw [Finset.disjoint_left]; intro e h1 h2
        set h3 := Finset.card_eq_three.mp t₁.2.1
        set u := h3.choose; set v := h3.choose_spec.choose; set w := h3.choose_spec.choose_spec.choose
        have hs := h3.choose_spec.choose_spec.choose_spec
        let c₁ : Fin k := ⟨(ab₁.1.val + ab₁.2.val) % k, Nat.mod_lt _ (by omega)⟩
        let c₂ : Fin k := ⟨(ab₂.1.val + ab₂.2.val) % k, Nat.mod_lt _ (by omega)⟩
        have hte1 := triEdges_eq_of_verts (fun h => hs.1 (congrArg Prod.fst h))
          (fun h => hs.2.1 (congrArg Prod.fst h)) (fun h => hs.2.2.1 (congrArg Prod.fst h))
          (rfl : (pickTri t₁ ab₁).1 = {(u, ab₁.1), (v, ab₁.2), (w, c₁)})
        have hte2 := triEdges_eq_of_verts (fun h => hs.1 (congrArg Prod.fst h))
          (fun h => hs.2.1 (congrArg Prod.fst h)) (fun h => hs.2.2.1 (congrArg Prod.fst h))
          (rfl : (pickTri t₁ ab₂).1 = {(u, ab₂.1), (v, ab₂.2), (w, c₂)})
        rw [hte1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h1
        rw [hte2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h2
        have hmod : ∀ x y z : ℕ, x < k → y < k → (x + z) % k = (y + z) % k → x = y := by
          intro x y z hx hy hm
          have h1m : ((x + z) + (k - z % k)) % k = ((y + z) + (k - z % k)) % k := by
            rw [Nat.add_mod, hm, ← Nat.add_mod]
          have hsimp : ∀ r : ℕ, r < k → ((r + z) + (k - z % k)) % k = r := by
            intro r hr
            have hz : z % k < k := Nat.mod_lt z (by omega)
            have hdiv : z = k * (z / k) + z % k := (Nat.div_add_mod z k).symm
            have hmul : (r + z) + (k - z % k) = r + k * (z / k + 1) := by
              rw [Nat.mul_add, mul_one]; omega
            rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
          rw [hsimp x hx, hsimp y hy] at h1m; exact h1m
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨p1, p2⟩ | ⟨p1, p2⟩
        all_goals
          have f1 := congrArg Prod.fst p1; have f2 := congrArg Prod.fst p2
          have s1 := congrArg Prod.snd p1; have s2 := congrArg Prod.snd p2
          dsimp only at f1 f2 s1 s2
          first
          | exact hs.1 f1 | exact hs.1 f1.symm | exact hs.1 f2.symm
          | exact hs.2.1 f1 | exact hs.2.1 f2.symm
          | exact hs.2.2.1 f1 | exact hs.2.2.1 f2 | exact hs.2.2.1 f2.symm
          | exact hab_ne (Prod.ext s1 s2)
          | exact hab_ne (Prod.ext (Fin.ext (hmod ab₁.1.val ab₂.1.val ab₂.2.val ab₁.1.2 ab₂.1.2
              (by have hc := congrArg Fin.val s2; dsimp only [c₁, c₂] at hc; rw [s1] at hc; exact hc))) s1)
          | exact hab_ne (Prod.ext s1 (Fin.ext (hmod ab₁.2.val ab₂.2.val ab₂.1.val ab₁.2.2 ab₂.2.2
              (by have hc := congrArg Fin.val s2; dsimp only [c₁, c₂] at hc; rw [s1, Nat.add_comm ab₂.1.val, Nat.add_comm ab₂.1.val] at hc; exact hc))))
      · rw [Finset.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with | h p q =>
        have hp1 : p.1 ∈ t₁.1 := by
          have := (mem_triEdges_iff.mp h1).2.1
          set h3 := Finset.card_eq_three.mp t₁.2.1
          have hs := h3.choose_spec.choose_spec.choose_spec.2.2.2
          simp only [pickTri, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> rw [hs, congrArg Prod.fst h] <;> simp
        have hq1 : q.1 ∈ t₁.1 := by
          have := (mem_triEdges_iff.mp h1).2.2
          set h3 := Finset.card_eq_three.mp t₁.2.1
          have hs := h3.choose_spec.choose_spec.choose_spec.2.2.2
          simp only [pickTri, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> rw [hs, congrArg Prod.fst h] <;> simp
        have hp2 : p.1 ∈ t₂.1 := by
          have := (mem_triEdges_iff.mp h2).2.1
          set h3 := Finset.card_eq_three.mp t₂.2.1
          have hs := h3.choose_spec.choose_spec.choose_spec.2.2.2
          simp only [pickTri, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> rw [hs, congrArg Prod.fst h] <;> simp
        have hq2 : q.1 ∈ t₂.1 := by
          have := (mem_triEdges_iff.mp h2).2.2
          set h3 := Finset.card_eq_three.mp t₂.2.1
          have hs := h3.choose_spec.choose_spec.choose_spec.2.2.2
          simp only [pickTri, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> rw [hs, congrArg Prod.fst h] <;> simp
        have hpq : p.1 ≠ q.1 := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (triEdges_subset_edgeFinset _ h1))
        exact Finset.disjoint_left.mp (hP.2 t₁ ht₁ t₂ ht₂ ht12)
          (mem_triEdges_iff.mpr ⟨hpq, hp1, hq1⟩) (mem_triEdges_iff.mpr ⟨hpq, hp2, hq2⟩)
    let Pk : Finset (UndirTri Gk) := (P ×ˢ (Finset.univ : Finset (Fin k × Fin k))).image fun x => pickTri x.1 x.2
    have hPk_pack : IsUndirTriPacking Gk (allUndirTris Gk) Pk := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      obtain ⟨⟨s₁, ab₁⟩, hs1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨s₂, ab₂⟩, hs2, rfl⟩ := Finset.mem_image.mp h2
      exact hdisj s₁ s₂ (Finset.mem_product.mp hs1).1 (Finset.mem_product.mp hs2).1 ab₁ ab₂
        fun h => hne (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2])
    have hinj : Set.InjOn (fun x : UndirTri G × (Fin k × Fin k) => pickTri x.1 x.2)
        ((P ×ˢ (Finset.univ : Finset (Fin k × Fin k)) : Finset _) : Set _) := fun x₁ h1 x₂ h2 heq => by
      by_contra hne
      obtain ⟨e, he⟩ := triEdges_nonempty (pickTri x₁.1 x₁.2)
      dsimp only at heq
      exact Finset.disjoint_left.mp (hdisj x₁.1 x₂.1 (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1
        (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1 x₁.2 x₂.2 hne) he (by rw [← heq]; exact he)
    have hcard : Pk.card = k ^ 2 * P.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]; ring
    rw [← hPc, ← hcard]; exact card_le_nuUndir hPk_pack
  exact ⟨hGk4, htau_ge, hnu_ge⟩

/-! ### Unconditional Exact `K₄`-Free Integrality Gap `sup τ/τ* = 2` via `W(p)` + Erdős Deletion -/

/-- Canonical symplectic form on `(ZMod p)⁴`. -/
private def sympForm {p : ℕ} (x y : Fin 4 → ZMod p) : ZMod p :=
  x 0 * y 1 - x 1 * y 0 + x 2 * y 3 - x 3 * y 2

/-- Canonical 1D-subspace representative in `(ZMod p)⁴` (first nonzero entry equals `1`). -/
private def isCanonPt {p : ℕ} (v : Fin 4 → ZMod p) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1) ∨
  (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1)

private abbrev SympPt (p : ℕ) := {v : Fin 4 → ZMod p // isCanonPt v}

private noncomputable def spanPts {p : ℕ} [NeZero p] (u v : SympPt p) : Finset (SympPt p) :=
  Finset.univ.filter fun w => ∃ a b : ZMod p, w.1 = a • u.1 + b • v.1

private abbrev SympIsoLine (p : ℕ) [NeZero p] :=
  {L : Finset (SympPt p) // ∃ u v : SympPt p, u ≠ v ∧ sympForm u.1 v.1 = 0 ∧ L = spanPts u v}

/-- Bipartite point-line incidence graph of the symplectic generalized quadrangle `W(p)`:
`(p + 1)`-regular with girth `≥ 8` (hence `HasGirthAtLeastSeven`) for every prime `p`. -/
private noncomputable def symplecticGQGraph (p : ℕ) [NeZero p] :
    SimpleGraph (SympPt p ⊕ SympIsoLine p) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr L => u ∈ L.1
    | Sum.inr L, Sum.inl u => u ∈ L.1
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

private lemma sympPt_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (u : SympPt p) : u.1 ≠ 0 := by
  intro h0
  rcases u.2 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;>
    exact one_ne_zero (h.symm.trans (congrFun h0 _))

private lemma sympPt_scale_eq {p : ℕ} [Fact (Nat.Prime p)] {u v : SympPt p} {c : ZMod p}
    (hc : u.1 = c • v.1) : u = v ∧ c = 1 := by
  have hc_ne : c ≠ 0 := fun h => sympPt_ne_zero u (by rw [hc, h, zero_smul])
  have hc1 : c = 1 := by
    have h0 : u.1 0 = c * v.1 0 := congrFun hc 0
    have h1 : u.1 1 = c * v.1 1 := congrFun hc 1
    have h2 : u.1 2 = c * v.1 2 := congrFun hc 2
    have h3 : u.1 3 = c * v.1 3 := congrFun hc 3
    rcases u.2 with hu0 | ⟨hu0, hu1⟩ | ⟨hu0, hu1, hu2⟩ | ⟨hu0, hu1, hu2, hu3⟩
    · rcases v.2 with hv0 | ⟨hv0, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _, _, _⟩
      · rw [hu0, hv0, mul_one] at h0; exact h0.symm
      · rw [hu0, hv0, mul_zero] at h0; exact (one_ne_zero h0).elim
      · rw [hu0, hv0, mul_zero] at h0; exact (one_ne_zero h0).elim
      · rw [hu0, hv0, mul_zero] at h0; exact (one_ne_zero h0).elim
    · rcases v.2 with hv0 | ⟨_, hv1⟩ | ⟨_, hv1, _⟩ | ⟨_, hv1, _, _⟩
      · rw [hu0, hv0, mul_one] at h0; exact (hc_ne h0.symm).elim
      · rw [hu1, hv1, mul_one] at h1; exact h1.symm
      · rw [hu1, hv1, mul_zero] at h1; exact (one_ne_zero h1).elim
      · rw [hu1, hv1, mul_zero] at h1; exact (one_ne_zero h1).elim
    · rcases v.2 with hv0 | ⟨_, hv1⟩ | ⟨_, _, hv2⟩ | ⟨_, _, hv2, _⟩
      · rw [hu0, hv0, mul_one] at h0; exact (hc_ne h0.symm).elim
      · rw [hu1, hv1, mul_one] at h1; exact (hc_ne h1.symm).elim
      · rw [hu2, hv2, mul_one] at h2; exact h2.symm
      · rw [hu2, hv2, mul_zero] at h2; exact (one_ne_zero h2).elim
    · rcases v.2 with hv0 | ⟨_, hv1⟩ | ⟨_, _, hv2⟩ | ⟨_, _, _, hv3⟩
      · rw [hu0, hv0, mul_one] at h0; exact (hc_ne h0.symm).elim
      · rw [hu1, hv1, mul_one] at h1; exact (hc_ne h1.symm).elim
      · rw [hu2, hv2, mul_one] at h2; exact (hc_ne h2.symm).elim
      · rw [hu3, hv3, mul_one] at h3; exact h3.symm
  subst hc1; exact ⟨Subtype.ext (by simpa using hc), rfl⟩

private lemma sympPt_linIndep {p : ℕ} [Fact (Nat.Prime p)] {u v : SympPt p} (hne : u ≠ v)
    {a b : ZMod p} (h0 : a • u.1 + b • v.1 = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_smul, zero_add] at h0
    exact ⟨rfl, (smul_eq_zero.mp h0).resolve_right (sympPt_ne_zero v)⟩
  · exfalso
    have hsc : u.1 = (-a⁻¹ * b) • v.1 := by
      have h1 : a • u.1 = (-b) • v.1 := by
        have := eq_neg_of_add_eq_zero_left h0; simpa [neg_smul] using this
      calc u.1 = a⁻¹ • (a • u.1) := by rw [inv_smul_smul₀ ha]
        _ = a⁻¹ • ((-b) • v.1) := by rw [h1]
        _ = (-a⁻¹ * b) • v.1 := by rw [smul_smul]; congr 1; ring
    exact hne (sympPt_scale_eq hsc).1

private lemma exists_canonPt_of_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {x : Fin 4 → ZMod p}
    (hx : x ≠ 0) : ∃! w : SympPt p, ∃ c : ZMod p, c ≠ 0 ∧ w.1 = c • x := by
  have hex : ∃ w : SympPt p, ∃ c : ZMod p, c ≠ 0 ∧ w.1 = c • x := by
    by_cases h0 : x 0 ≠ 0
    · exact ⟨⟨(x 0)⁻¹ • x, Or.inl (by simp [inv_mul_cancel₀ h0])⟩, (x 0)⁻¹, inv_ne_zero h0, rfl⟩
    · push Not at h0
      by_cases h1 : x 1 ≠ 0
      · exact ⟨⟨(x 1)⁻¹ • x, Or.inr (Or.inl ⟨by simp [h0], by simp [inv_mul_cancel₀ h1]⟩)⟩,
          (x 1)⁻¹, inv_ne_zero h1, rfl⟩
      · push Not at h1
        by_cases h2 : x 2 ≠ 0
        · exact ⟨⟨(x 2)⁻¹ • x, Or.inr (Or.inr (Or.inl ⟨by simp [h0], by simp [h1], by simp [inv_mul_cancel₀ h2]⟩))⟩,
            (x 2)⁻¹, inv_ne_zero h2, rfl⟩
        · push Not at h2
          have h3 : x 3 ≠ 0 := fun h3 => hx (funext fun i => by fin_cases i <;> assumption)
          exact ⟨⟨(x 3)⁻¹ • x, Or.inr (Or.inr (Or.inr ⟨by simp [h0], by simp [h1], by simp [h2],
            by simp [inv_mul_cancel₀ h3]⟩))⟩, (x 3)⁻¹, inv_ne_zero h3, rfl⟩
  obtain ⟨w₀, c₀, hc₀, hw₀⟩ := hex
  refine ⟨w₀, ⟨c₀, hc₀, hw₀⟩, fun w ⟨c, hc, hw⟩ => ?_⟩
  have hrel : w.1 = (c * c₀⁻¹) • w₀.1 := by
    rw [hw, hw₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
  exact (sympPt_scale_eq hrel).1

private lemma spanPts_card {p : ℕ} [Fact (Nat.Prime p)] {u v : SympPt p} (hne : u ≠ v) :
    (spanPts u v).card = p + 1 := by
  have hcomb_ne : ∀ a : ZMod p, a • u.1 + v.1 ≠ 0 := fun a h0 =>
    one_ne_zero (sympPt_linIndep hne (by simpa using h0)).2
  -- Bijection `Option (ZMod p) ≃ spanPts u v`: `none ↦ u`, `some a ↦ canon(a • u + v)`.
  let toPt : Option (ZMod p) → SympPt p
    | none => u
    | some a => (exists_canonPt_of_ne_zero (hcomb_ne a)).choose
  have htoPt_mem : ∀ o : Option (ZMod p), toPt o ∈ spanPts u v := by
    intro o; cases o with
    | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, 0, by simp [toPt]⟩
    | some a =>
      obtain ⟨c, _, hc⟩ := (exists_canonPt_of_ne_zero (hcomb_ne a)).choose_spec.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c * a, c, by
        change _ = (c * a) • u.1 + c • v.1
        rw [hc, smul_add, smul_smul]⟩
  have hbij : (Finset.univ : Finset (Option (ZMod p))).card = (spanPts u v).card := by
    refine Finset.card_bij (fun o _ => toPt o) (fun o _ => htoPt_mem o) ?_ ?_
    · intro o₁ _ o₂ _ heq
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some a =>
          exfalso
          obtain ⟨c, hc0, hc⟩ := (exists_canonPt_of_ne_zero (hcomb_ne a)).choose_spec.1
          have hu : u.1 = (c * a) • u.1 + c • v.1 := by
            have hsub := congrArg Subtype.val heq; dsimp only [toPt] at hsub
            calc u.1 = (exists_canonPt_of_ne_zero (hcomb_ne a)).choose.1 := hsub
              _ = c • (a • u.1 + v.1) := hc
              _ = (c * a) • u.1 + c • v.1 := by rw [smul_add, smul_smul]
          have h0 : (c * a - 1) • u.1 + c • v.1 = 0 := by
            ext i; have := congrFun hu i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linear_combination -this
          exact hc0 (sympPt_linIndep hne h0).2
      | some a₁ =>
        cases o₂ with
        | none =>
          exfalso
          obtain ⟨c, hc0, hc⟩ := (exists_canonPt_of_ne_zero (hcomb_ne a₁)).choose_spec.1
          have hu : u.1 = (c * a₁) • u.1 + c • v.1 := by
            have hsub := congrArg Subtype.val heq; dsimp only [toPt] at hsub
            calc u.1 = (exists_canonPt_of_ne_zero (hcomb_ne a₁)).choose.1 := hsub.symm
              _ = c • (a₁ • u.1 + v.1) := hc
              _ = (c * a₁) • u.1 + c • v.1 := by rw [smul_add, smul_smul]
          have h0 : (c * a₁ - 1) • u.1 + c • v.1 = 0 := by
            ext i; have := congrFun hu i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linear_combination -this
          exact hc0 (sympPt_linIndep hne h0).2
        | some a₂ =>
          obtain ⟨c₁, hc10, hc1⟩ := (exists_canonPt_of_ne_zero (hcomb_ne a₁)).choose_spec.1
          obtain ⟨c₂, hc20, hc2⟩ := (exists_canonPt_of_ne_zero (hcomb_ne a₂)).choose_spec.1
          have hveq : (c₁ * a₁ - c₂ * a₂) • u.1 + (c₁ - c₂) • v.1 = 0 := by
            have hv := congrArg Subtype.val heq; dsimp only [toPt] at hv
            rw [hc1, hc2] at hv
            ext i; have := congrFun hv i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linear_combination this
          have ⟨hA, hB⟩ := sympPt_linIndep hne hveq
          have hc12 : c₁ = c₂ := sub_eq_zero.mp hB
          subst hc12
          have ha : c₁ * (a₁ - a₂) = 0 := by linear_combination hA
          exact congrArg some (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hc10))
    · intro w hw
      obtain ⟨a, b, hwab⟩ := (Finset.mem_filter.mp hw).2
      by_cases hb : b = 0
      · subst hb; simp only [zero_smul, add_zero] at hwab
        exact ⟨none, Finset.mem_univ _, (sympPt_scale_eq hwab).1.symm⟩
      · refine ⟨some (b⁻¹ * a), Finset.mem_univ _, ?_⟩
        have hspec := (exists_canonPt_of_ne_zero (hcomb_ne (b⁻¹ * a))).choose_spec.2 w
          ⟨b, hb, by rw [hwab, smul_add, smul_smul, mul_inv_cancel_left₀ hb]⟩
        exact hspec.symm
  rw [← hbij, Finset.card_univ, Fintype.card_option, ZMod.card]

private lemma spanPts_eq_of_two_mem {p : ℕ} [Fact (Nat.Prime p)] {u v w₁ w₂ : SympPt p}
    (huv : u ≠ v) (hw12 : w₁ ≠ w₂) (h1 : w₁ ∈ spanPts u v) (h2 : w₂ ∈ spanPts u v) :
    spanPts w₁ w₂ = spanPts u v := by
  obtain ⟨a₁, b₁, hw1⟩ := (Finset.mem_filter.mp h1).2
  obtain ⟨a₂, b₂, hw2⟩ := (Finset.mem_filter.mp h2).2
  have hsub : spanPts w₁ w₂ ⊆ spanPts u v := fun w hw => by
    obtain ⟨c, d, hcd⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, c * a₁ + d * a₂, c * b₁ + d * b₂, ?_⟩
    ext i; have hwi := congrFun hcd i; have hw1i := congrFun hw1 i; have hw2i := congrFun hw2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwi hw1i hw2i ⊢
    linear_combination hwi + c * hw1i + d * hw2i
  exact Finset.eq_of_subset_of_card_le hsub (by rw [spanPts_card huv, spanPts_card hw12])

private lemma symplecticGQ_deg_L (p : ℕ) [Fact (Nat.Prime p)] (L : SympIsoLine p) :
    (symplecticGQGraph p).degree (Sum.inr L) = p + 1 := by
  obtain ⟨u, v, huv, _, hLeq⟩ := L.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : ((symplecticGQGraph p).neighborFinset (Sum.inr L)).card = L.1.card :=
    Finset.card_bij (fun x _ => match x with | Sum.inl w => w | Sum.inr _ => u)
      (fun x hx => by
        have h := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
        cases x with | inl w => exact h | inr _ => exact h.elim)
      (fun x₁ h1 x₂ h2 heq => by
        have h1' := (SimpleGraph.mem_neighborFinset _ _ _).mp h1
        have h2' := (SimpleGraph.mem_neighborFinset _ _ _).mp h2
        cases x₁ <;> cases x₂
        · exact congrArg Sum.inl heq
        · exact h2'.elim
        · exact h1'.elim
        · exact h1'.elim)
      (fun w hw => ⟨Sum.inl w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩)
  rw [hbij, hLeq, spanPts_card huv]

private lemma symplecticGQ_deg_P (p : ℕ) [Fact (Nat.Prime p)] (u : SympPt p) :
    (symplecticGQGraph p).degree (Sum.inl u) = p + 1 := by
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  let perpVecs : Finset (Fin 4 → ZMod p) := Finset.univ.filter fun x => sympForm u.1 x = 0
  have hperp_card : perpVecs.card = p ^ 3 := by
    have hsolve : ∀ (i₀ : Fin 4), u.1 i₀ ≠ 0 → perpVecs.card = p ^ 3 := by
      intro i₀ hi₀
      fin_cases i₀
      · have hu0 : u.1 0 ≠ 0 := hi₀
        have hbij : (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card = perpVecs.card :=
          Finset.card_bij (fun ⟨a, c, d⟩ _ => ![a, (u.1 0)⁻¹ * (u.1 1 * a - u.1 2 * d + u.1 3 * c), c, d])
            (fun ⟨a, c, d⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [sympForm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              rw [mul_inv_cancel_left₀ hu0]; ring⟩)
            (fun ⟨a₁, c₁, d₁⟩ _ ⟨a₂, c₂, d₂⟩ _ heq => Prod.ext (congrFun heq 0)
              (Prod.ext (congrFun heq 2) (congrFun heq 3)))
            (fun x hx => ⟨(x 0, x 2, x 3), Finset.mem_univ _, funext fun j => by
              have h0 := (Finset.mem_filter.mp hx).2; dsimp only [sympForm] at h0
              fin_cases j
              · rfl
              · change (u.1 0)⁻¹ * (u.1 1 * x 0 - u.1 2 * x 3 + u.1 3 * x 2) = x 1
                have : u.1 0 * x 1 = u.1 1 * x 0 - u.1 2 * x 3 + u.1 3 * x 2 := by linear_combination h0
                rw [← this, inv_mul_cancel_left₀ hu0]
              · rfl
              · rfl⟩)
        rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card]; ring
      · have hu1 : u.1 1 ≠ 0 := hi₀
        have hbij : (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card = perpVecs.card :=
          Finset.card_bij (fun ⟨b, c, d⟩ _ => ![(u.1 1)⁻¹ * (u.1 0 * b + u.1 2 * d - u.1 3 * c), b, c, d])
            (fun ⟨b, c, d⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [sympForm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              rw [mul_inv_cancel_left₀ hu1]; ring⟩)
            (fun ⟨b₁, c₁, d₁⟩ _ ⟨b₂, c₂, d₂⟩ _ heq => Prod.ext (congrFun heq 1)
              (Prod.ext (congrFun heq 2) (congrFun heq 3)))
            (fun x hx => ⟨(x 1, x 2, x 3), Finset.mem_univ _, funext fun j => by
              have h0 := (Finset.mem_filter.mp hx).2; dsimp only [sympForm] at h0
              fin_cases j
              · change (u.1 1)⁻¹ * (u.1 0 * x 1 + u.1 2 * x 3 - u.1 3 * x 2) = x 0
                have : u.1 1 * x 0 = u.1 0 * x 1 + u.1 2 * x 3 - u.1 3 * x 2 := by linear_combination -h0
                rw [← this, inv_mul_cancel_left₀ hu1]
              · rfl
              · rfl
              · rfl⟩)
        rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card]; ring
      · have hu2 : u.1 2 ≠ 0 := hi₀
        have hbij : (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card = perpVecs.card :=
          Finset.card_bij (fun ⟨a, b, c⟩ _ => ![a, b, c, (u.1 2)⁻¹ * (u.1 3 * c - u.1 0 * b + u.1 1 * a)])
            (fun ⟨a, b, c⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [sympForm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              rw [mul_inv_cancel_left₀ hu2]; ring⟩)
            (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq => Prod.ext (congrFun heq 0)
              (Prod.ext (congrFun heq 1) (congrFun heq 2)))
            (fun x hx => ⟨(x 0, x 1, x 2), Finset.mem_univ _, funext fun j => by
              have h0 := (Finset.mem_filter.mp hx).2; dsimp only [sympForm] at h0
              fin_cases j
              · rfl
              · rfl
              · rfl
              · change (u.1 2)⁻¹ * (u.1 3 * x 2 - u.1 0 * x 1 + u.1 1 * x 0) = x 3
                have : u.1 2 * x 3 = u.1 3 * x 2 - u.1 0 * x 1 + u.1 1 * x 0 := by linear_combination h0
                rw [← this, inv_mul_cancel_left₀ hu2]⟩)
        rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card]; ring
      · have hu3 : u.1 3 ≠ 0 := hi₀
        have hbij : (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card = perpVecs.card :=
          Finset.card_bij (fun ⟨a, b, d⟩ _ => ![a, b, (u.1 3)⁻¹ * (u.1 2 * d + u.1 0 * b - u.1 1 * a), d])
            (fun ⟨a, b, d⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [sympForm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              rw [mul_inv_cancel_left₀ hu3]; ring⟩)
            (fun ⟨a₁, b₁, d₁⟩ _ ⟨a₂, b₂, d₂⟩ _ heq => Prod.ext (congrFun heq 0)
              (Prod.ext (congrFun heq 1) (congrFun heq 3)))
            (fun x hx => ⟨(x 0, x 1, x 3), Finset.mem_univ _, funext fun j => by
              have h0 := (Finset.mem_filter.mp hx).2; dsimp only [sympForm] at h0
              fin_cases j
              · rfl
              · rfl
              · change (u.1 3)⁻¹ * (u.1 2 * x 3 + u.1 0 * x 1 - u.1 1 * x 0) = x 2
                have : u.1 3 * x 2 = u.1 2 * x 3 + u.1 0 * x 1 - u.1 1 * x 0 := by linear_combination -h0
                rw [← this, inv_mul_cancel_left₀ hu3]
              · rfl⟩)
        rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card]; ring
    rcases u.2 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
    · exact hsolve 0 (by rw [h]; exact one_ne_zero)
    · exact hsolve 1 (by rw [h]; exact one_ne_zero)
    · exact hsolve 2 (by rw [h]; exact one_ne_zero)
    · exact hsolve 3 (by rw [h]; exact one_ne_zero)
  let perpPts : Finset (SympPt p) := Finset.univ.filter fun v => v ≠ u ∧ sympForm u.1 v.1 = 0
  have hperpPts_card : perpPts.card = p ^ 2 + p := by
    let allPerpPts : Finset (SympPt p) := Finset.univ.filter fun v => sympForm u.1 v.1 = 0
    have hu_mem : u ∈ allPerpPts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [sympForm]; ring⟩
    have her : allPerpPts.erase u = perpPts := by ext v; simp [allPerpPts, perpPts, and_comm]
    have hnz : (perpVecs.erase 0).card = allPerpPts.card * (p - 1) := by
      let nzZ : Finset (ZMod p) := Finset.univ.erase 0
      have hnzZ : nzZ.card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [← hnzZ, ← Finset.card_product]
      refine (Finset.card_bij (fun q _ => q.2 • q.1.1)
        (fun q hq => by
          obtain ⟨hv, hc⟩ := Finset.mem_product.mp hq
          have hc0 : q.2 ≠ 0 := (Finset.mem_erase.mp hc).1
          refine Finset.mem_erase.mpr ⟨fun h0 => hc0 ((smul_eq_zero.mp h0).resolve_right (sympPt_ne_zero q.1)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have h0 := (Finset.mem_filter.mp hv).2
          dsimp only [sympForm] at h0 ⊢; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination q.2 * h0)
        (fun q₁ h1 q₂ h2 heq => by
          have hc1 : q₁.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h1).2).1
          have hrel : q₁.1.1 = (q₁.2⁻¹ * q₂.2) • q₂.1.1 := by
            rw [mul_smul, ← heq, inv_smul_smul₀ hc1]
          obtain ⟨hv12, hsc⟩ := sympPt_scale_eq hrel
          have hc12 : q₁.2 = q₂.2 := by
            have := congrArg (q₁.2 * ·) hsc; rw [mul_inv_cancel_left₀ hc1, mul_one] at this; exact this.symm
          exact Prod.ext hv12 hc12)
        (fun x hx => by
          obtain ⟨hx0, hxp⟩ := Finset.mem_erase.mp hx
          obtain ⟨w, ⟨c, hc0, hw⟩, _⟩ := exists_canonPt_of_ne_zero hx0
          have hwp : sympForm u.1 w.1 = 0 := by
            have h0 := (Finset.mem_filter.mp hxp).2
            rw [hw]; dsimp only [sympForm] at h0 ⊢; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h0
          refine ⟨(w, c⁻¹), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp⟩,
            Finset.mem_erase.mpr ⟨inv_ne_zero hc0, Finset.mem_univ _⟩⟩, ?_⟩
          change c⁻¹ • w.1 = x
          rw [hw, inv_smul_smul₀ hc0])).symm
    have h0mem : (0 : Fin 4 → ZMod p) ∈ perpVecs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sympForm]⟩
    have hcard0 := Finset.card_erase_add_one h0mem
    have hcardu := Finset.card_erase_add_one hu_mem
    rw [hperp_card] at hcard0; rw [her] at hcardu
    have hmul : (perpPts.card + 1) * (p - 1) = (p ^ 2 + p + 1) * (p - 1) := by
      rw [hcardu, ← hnz]
      have hp1 : 1 ≤ p := by omega
      have hcube : p ^ 3 - 1 = (p ^ 2 + p + 1) * (p - 1) := by
        zify [hp1, show 1 ≤ p ^ 3 by nlinarith]; ring
      omega
    have hpos : 0 < p - 1 := by omega
    have heq1 := Nat.eq_of_mul_eq_mul_right hpos hmul
    omega
  let linesAtU : Finset (SympIsoLine p) := Finset.univ.filter fun L => u ∈ L.1
  have hpart : perpPts = linesAtU.biUnion fun L => L.1.erase u := by
    ext v
    simp only [perpPts, linesAtU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase]
    constructor
    · rintro ⟨hvu, hsymp⟩
      let L : SympIsoLine p := ⟨spanPts u v, ⟨u, v, hvu.symm, hsymp, rfl⟩⟩
      exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, 0, by simp⟩,
        hvu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, 1, by simp⟩⟩
    · rintro ⟨L, huL, hvu, hvL⟩
      obtain ⟨u₀, v₀, _, hsymp0, hLeq⟩ := L.2
      rw [hLeq] at huL hvL
      obtain ⟨a₁, b₁, huab⟩ := (Finset.mem_filter.mp huL).2
      obtain ⟨a₂, b₂, hvab⟩ := (Finset.mem_filter.mp hvL).2
      refine ⟨hvu, ?_⟩
      rw [huab, hvab]
      dsimp only [sympForm] at hsymp0 ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (a₁ * b₂ - b₁ * a₂) * hsymp0
  have hdisj : (linesAtU : Set (SympIsoLine p)).PairwiseDisjoint fun L => L.1.erase u := by
    intro L₁ h1 L₂ h2 hne
    change Disjoint (L₁.1.erase u) (L₂.1.erase u)
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨hwu, hwL1⟩ := Finset.mem_erase.mp hw1
    obtain ⟨_, hwL2⟩ := Finset.mem_erase.mp hw2
    obtain ⟨a₁, b₁, hab1, _, hL1eq⟩ := L₁.2
    obtain ⟨a₂, b₂, hab2, _, hL2eq⟩ := L₂.2
    have h1eq := spanPts_eq_of_two_mem hab1 hwu.symm (hL1eq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2) (hL1eq ▸ hwL1)
    have h2eq := spanPts_eq_of_two_mem hab2 hwu.symm (hL2eq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2) (hL2eq ▸ hwL2)
    exact hne (Subtype.ext (hL1eq.trans (h1eq.symm.trans (h2eq.trans hL2eq.symm))))
  have hcard_p : perpPts.card = linesAtU.card * p := by
    rw [hpart, Finset.card_biUnion hdisj]
    calc ∑ L ∈ linesAtU, (L.1.erase u).card
        = ∑ _L ∈ linesAtU, p := Finset.sum_congr rfl fun L hL => by
            obtain ⟨a, b, hab, _, hLeq⟩ := L.2
            have h1 := Finset.card_erase_add_one (Finset.mem_filter.mp hL).2
            have hLcard : L.1.card = p + 1 := by rw [hLeq, spanPts_card hab]
            omega
      _ = linesAtU.card * p := by rw [Finset.sum_const, smul_eq_mul]
  have hlines_eq : linesAtU.card = p + 1 := by
    have hmul : linesAtU.card * p = (p + 1) * p := by rw [← hcard_p, hperpPts_card]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) hmul
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hlines_eq]
  refine Finset.card_bij (fun x hx => match x with
      | Sum.inr L => L
      | Sum.inl _ => ⟨spanPts u u, by exfalso; exact (SimpleGraph.mem_neighborFinset _ _ _).mp hx⟩)
    (fun x hx => by
      have h := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
      cases x with | inl _ => exact h.elim | inr L => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    (fun x₁ h1 x₂ h2 heq => by
      have h1' := (SimpleGraph.mem_neighborFinset _ _ _).mp h1
      have h2' := (SimpleGraph.mem_neighborFinset _ _ _).mp h2
      cases x₁ <;> cases x₂
      · exact h1'.elim
      · exact h1'.elim
      · exact h2'.elim
      · exact congrArg Sum.inr heq)
    (fun L hL => ⟨Sum.inr L, (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hL).2, rfl⟩)

private lemma bool_odd_cycle3 {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) : False := by
  cases a <;> cases b <;> cases c <;> simp at h1 h2 h3

private lemma bool_odd_cycle5 {a b c d e : Bool}
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ e) (h5 : e ≠ a) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp at h1 h2 h3 h4 h5

private lemma symplecticGQ_no_triangle_of_lines (p : ℕ) [Fact (Nat.Prime p)]
    (u₁ u₂ u₃ : SympPt p) (L₁ L₂ L₃ : SympIsoLine p)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (_h23 : u₂ ≠ u₃) (hL13 : L₁ ≠ L₃)
    (h1L1 : u₁ ∈ L₁.1) (h2L1 : u₂ ∈ L₁.1) (h2L2 : u₂ ∈ L₂.1)
    (h3L2 : u₃ ∈ L₂.1) (h3L3 : u₃ ∈ L₃.1) (h1L3 : u₁ ∈ L₃.1) : False := by
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have horth : ∀ (u v : SympPt p) (L : SympIsoLine p), u ∈ L.1 → v ∈ L.1 → sympForm u.1 v.1 = 0 := by
    intro u v L hu hv
    obtain ⟨a, b, _, hs0, hLeq⟩ := L.2
    rw [hLeq] at hu hv
    obtain ⟨c₁, d₁, hu'⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨c₂, d₂, hv'⟩ := (Finset.mem_filter.mp hv).2
    rw [hu', hv']; dsimp only [sympForm] at hs0 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (c₁ * d₂ - d₁ * c₂) * hs0
  have o12 := horth u₁ u₂ L₁ h1L1 h2L1
  have o23 := horth u₂ u₃ L₂ h2L2 h3L2
  have o31 := horth u₃ u₁ L₃ h3L3 h1L3
  have hli : ∀ c₁ c₂ c₃ : ZMod p, c₁ • u₁.1 + c₂ • u₂.1 + c₃ • u₃.1 = 0 →
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
    intro c₁ c₂ c₃ h0
    by_cases hc3 : c₃ = 0
    · subst hc3; simp only [zero_smul, add_zero] at h0
      have ⟨h1, h2⟩ := sympPt_linIndep h12 h0; exact ⟨h1, h2, rfl⟩
    · exfalso
      have hu3_span : u₃ ∈ spanPts u₁ u₂ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, -c₃⁻¹ * c₁, -c₃⁻¹ * c₂, by
          ext i; have hi := congrFun h0 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          have hsolve : c₃ * u₃.1 i = -(c₁ * u₁.1 i + c₂ * u₂.1 i) := by linear_combination hi
          have := congrArg (c₃⁻¹ * ·) hsolve
          rw [inv_mul_cancel_left₀ hc3] at this
          linear_combination this⟩
      obtain ⟨a₁, b₁, hab1, _, hL1⟩ := L₁.2
      obtain ⟨a₃, b₃, hab3, _, hL3⟩ := L₃.2
      have hL1_eq : L₁.1 = spanPts u₁ u₂ :=
        hL1.trans (spanPts_eq_of_two_mem hab1 h12 (hL1 ▸ h1L1) (hL1 ▸ h2L1)).symm
      have h3L1 : u₃ ∈ L₁.1 := hL1_eq ▸ hu3_span
      have e1 := spanPts_eq_of_two_mem hab1 h13 (hL1 ▸ h1L1) (hL1 ▸ h3L1)
      have e3 := spanPts_eq_of_two_mem hab3 h13 (hL3 ▸ h1L3) (hL3 ▸ h3L3)
      exact hL13 (Subtype.ext (hL1.trans (e1.symm.trans (e3.trans hL3.symm))))
  let T : (Fin 4 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p) :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => sympForm u₁.1 x
        | ⟨1, _⟩ => sympForm u₂.1 x
        | ⟨2, _⟩ => sympForm u₃.1 x
      map_add' := fun x y => by
        ext i; fin_cases i <;> (dsimp only [sympForm]; simp only [Pi.add_apply]; ring)
      map_smul' := fun c x => by
        ext i; fin_cases i <;> (dsimp only [sympForm]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
  let fKer : ZMod p × ZMod p × ZMod p → LinearMap.ker T := fun ⟨c₁, c₂, c₃⟩ =>
    ⟨c₁ • u₁.1 + c₂ • u₂.1 + c₃ • u₃.1, by
      rw [LinearMap.mem_ker]; ext i; fin_cases i
      · change sympForm u₁.1 (c₁ • u₁.1 + c₂ • u₂.1 + c₃ • u₃.1) = 0
        dsimp only [sympForm] at o12 o31 ⊢; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination c₂ * o12 - c₃ * o31
      · change sympForm u₂.1 (c₁ • u₁.1 + c₂ • u₂.1 + c₃ • u₃.1) = 0
        dsimp only [sympForm] at o12 o23 ⊢; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -c₁ * o12 + c₃ * o23
      · change sympForm u₃.1 (c₁ • u₁.1 + c₂ • u₂.1 + c₃ • u₃.1) = 0
        dsimp only [sympForm] at o23 o31 ⊢; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination c₁ * o31 - c₂ * o23⟩
  have hfKer_inj : Function.Injective fKer := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h => by
    have hv := congrArg Subtype.val h; dsimp only [fKer] at hv
    have h0 : (a₁ - b₁) • u₁.1 + (a₂ - b₂) • u₂.1 + (a₃ - b₃) • u₃.1 = 0 := by
      ext i; have hi := congrFun hv i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi
    have ⟨h1, h2, h3⟩ := hli _ _ _ h0
    exact Prod.ext (sub_eq_zero.mp h1) (Prod.ext (sub_eq_zero.mp h2) (sub_eq_zero.mp h3))
  have hker_card : p ^ 3 ≤ Fintype.card (LinearMap.ker T) := by
    have h1 := Fintype.card_le_of_injective fKer hfKer_inj
    simp only [Fintype.card_prod, ZMod.card] at h1; linarith [show p * (p * p) = p ^ 3 by ring]
  have hT_dual_inj : ∀ c : Fin 3 → ZMod p, (∀ x : Fin 4 → ZMod p, ∑ i : Fin 3, c i * T x i = 0) → c = 0 := by
    intro c hc
    let w : Fin 4 → ZMod p := c 0 • u₁.1 + c 1 • u₂.1 + c 2 • u₃.1
    have hw_perp : ∀ x : Fin 4 → ZMod p, sympForm w x = 0 := fun x => by
      have hcx := hc x
      rw [Fin.sum_univ_three] at hcx
      change c 0 * sympForm u₁.1 x + c 1 * sympForm u₂.1 x + c 2 * sympForm u₃.1 x = 0 at hcx
      dsimp only [sympForm, w] at hcx ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hcx
    have hw0 : w = 0 := by
      have h0 := hw_perp ![0, 1, 0, 0]
      have h1 := hw_perp ![1, 0, 0, 0]
      have h2 := hw_perp ![0, 0, 0, 1]
      have h3 := hw_perp ![0, 0, 1, 0]
      simp only [sympForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add] at h0 h1 h2 h3
      ext i; fin_cases i <;> simp only [Pi.zero_apply]
      · exact h0
      · exact neg_eq_zero.mp h1
      · exact h2
      · exact neg_eq_zero.mp h3
    have ⟨h0, h1, h2⟩ := hli (c 0) (c 1) (c 2) hw0
    ext i; fin_cases i <;> assumption
  have hfin_ker : 3 ≤ Module.finrank (ZMod p) (LinearMap.ker T) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker T)
    rw [ZMod.card] at hc
    by_contra hlt; have hle2 : Module.finrank (ZMod p) (LinearMap.ker T) ≤ 2 := by omega
    have hpow : p ^ Module.finrank (ZMod p) (LinearMap.ker T) ≤ p ^ 2 :=
      Nat.pow_le_pow_right (by omega) hle2
    have hlt3 : p ^ 2 < p ^ 3 := by nlinarith
    omega
  have hfin_range : Module.finrank (ZMod p) (LinearMap.range T) = 3 := by
    have hle3 : Module.finrank (ZMod p) (LinearMap.range T) ≤ 3 := by
      have := Submodule.finrank_le (LinearMap.range T)
      simpa [Module.finrank_pi_fintype, Module.finrank_self] using this
    by_contra hne3
    have hlt3 : Module.finrank (ZMod p) (LinearMap.range T) <
        Module.finrank (ZMod p) (Fin 3 → ZMod p) := by
      simpa [Module.finrank_pi_fintype, Module.finrank_self] using Nat.lt_of_le_of_ne hle3 hne3
    have htop : LinearMap.range T ≠ ⊤ := fun h => by rw [h, finrank_top] at hlt3; exact lt_irrefl _ hlt3
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin 3 → ZMod p, y₀ ∉ LinearMap.range T := by
      by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun y _ => hall y)
    let π := Submodule.mkQ (LinearMap.range T)
    have hq0_ne : π y₀ ≠ 0 := by
      intro h0; exact hy₀ ((Submodule.Quotient.mk_eq_zero _).mp h0)
    let B := Module.Basis.ofVectorSpace (ZMod p) ((Fin 3 → ZMod p) ⧸ LinearMap.range T)
    have hex_i : ∃ i, B.repr (π y₀) i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : B.repr (π y₀) = 0 := by ext i; exact hall i
      exact hq0_ne (B.repr.injective (h0.trans (map_zero B.repr).symm))
    obtain ⟨i₀, hi₀⟩ := hex_i
    let φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p := (B.coord i₀).comp π
    let c : Fin 3 → ZMod p := fun i => φ (Pi.single i 1)
    have hφ_eq : ∀ y : Fin 3 → ZMod p, φ y = ∑ i : Fin 3, c i * y i := fun y => by
      have hy_sum : y = ∑ i : Fin 3, y i • Pi.single i (1 : ZMod p) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hy_sum]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc0 := hT_dual_inj c fun x => by
      rw [← hφ_eq (T x)]
      change B.coord i₀ (π (T x)) = 0
      have hzero : π (T x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      rw [hzero, map_zero]
    have hφy0 : φ y₀ = 0 := by rw [hφ_eq y₀, hc0]; simp
    exact hi₀ hφy0
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_pi_fintype] at hrk
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hrk
  omega

private lemma symplecticGQ_girth7 (p : ℕ) [Fact (Nat.Prime p)] :
    HasGirthAtLeastSeven (symplecticGQGraph p) := by
  have hbip : ∀ x y, (symplecticGQGraph p).Adj x y → x.isLeft ≠ y.isLeft := by
    intro x y h; cases x <;> cases y <;> simp [symplecticGQGraph] at h ⊢
  have hno3 : ∀ a b c, (symplecticGQGraph p).Adj a b → (symplecticGQGraph p).Adj b c →
      (symplecticGQGraph p).Adj c a → False := fun a b c h1 h2 h3 =>
    bool_odd_cycle3 (hbip a b h1) (hbip b c h2) (hbip c a h3)
  have hno4 : ∀ a b c d, a ≠ c → b ≠ d →
      (symplecticGQGraph p).Adj a b → (symplecticGQGraph p).Adj b c →
      (symplecticGQGraph p).Adj c d → (symplecticGQGraph p).Adj d a → False := by
    intro a b c d hac hbd h1 h2 h3 h4
    cases a with
    | inl u₁ =>
      cases b with
      | inl _ => exact h1
      | inr L₁ =>
        cases c with
        | inr _ => exact h2
        | inl u₂ =>
          cases d with
          | inl _ => exact h3
          | inr L₂ =>
            have hu12 : u₁ ≠ u₂ := fun h => hac (congrArg Sum.inl h)
            obtain ⟨a₁, b₁, hab1, _, hL1⟩ := L₁.2
            obtain ⟨a₂, b₂, hab2, _, hL2⟩ := L₂.2
            have e1 := spanPts_eq_of_two_mem hab1 hu12 (hL1 ▸ h1) (hL1 ▸ h2)
            have e2 := spanPts_eq_of_two_mem hab2 hu12 (hL2 ▸ h4) (hL2 ▸ h3)
            exact hbd (congrArg Sum.inr (Subtype.ext (hL1.trans (e1.symm.trans (e2.trans hL2.symm)))))
    | inr L₁ =>
      cases b with
      | inr _ => exact h1
      | inl u₁ =>
        cases c with
        | inl _ => exact h2
        | inr L₂ =>
          cases d with
          | inr _ => exact h3
          | inl u₂ =>
            have hu12 : u₁ ≠ u₂ := fun h => hbd (congrArg Sum.inl h)
            obtain ⟨a₁, b₁, hab1, _, hL1⟩ := L₁.2
            obtain ⟨a₂, b₂, hab2, _, hL2⟩ := L₂.2
            have e1 := spanPts_eq_of_two_mem hab1 hu12 (hL1 ▸ h1) (hL1 ▸ h4)
            have e2 := spanPts_eq_of_two_mem hab2 hu12 (hL2 ▸ h2) (hL2 ▸ h3)
            exact hac (congrArg Sum.inr (Subtype.ext (hL1.trans (e1.symm.trans (e2.trans hL2.symm)))))
  have hno5 : ∀ f : Fin 5 → SympPt p ⊕ SympIsoLine p, Function.Injective f →
      (∀ i : Fin 5, (symplecticGQGraph p).Adj (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)) → False :=
    fun f _ hadj => bool_odd_cycle5 (hbip _ _ (hadj 0)) (hbip _ _ (hadj 1))
      (hbip _ _ (hadj 2)) (hbip _ _ (hadj 3)) (hbip _ _ (hadj 4))
  have hno6 : ∀ f : Fin 6 → SympPt p ⊕ SympIsoLine p, Function.Injective f →
      (∀ i : Fin 6, (symplecticGQGraph p).Adj (f i) (f ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)) → False := by
    intro f hf hadj
    have h0 : (symplecticGQGraph p).Adj (f 0) (f 1) := hadj 0
    have h1 : (symplecticGQGraph p).Adj (f 1) (f 2) := hadj 1
    have h2 : (symplecticGQGraph p).Adj (f 2) (f 3) := hadj 2
    have h3 : (symplecticGQGraph p).Adj (f 3) (f 4) := hadj 3
    have h4 : (symplecticGQGraph p).Adj (f 4) (f 5) := hadj 4
    have h5 : (symplecticGQGraph p).Adj (f 5) (f 0) := hadj 5
    cases hf0 : f 0 with
    | inl u₁ =>
      cases hf1 : f 1 with
      | inl _ => rw [hf0, hf1] at h0; exact h0
      | inr L₁ =>
        cases hf2 : f 2 with
        | inr _ => rw [hf1, hf2] at h1; exact h1
        | inl u₂ =>
          cases hf3 : f 3 with
          | inl _ => rw [hf2, hf3] at h2; exact h2
          | inr L₂ =>
            cases hf4 : f 4 with
            | inr _ => rw [hf3, hf4] at h3; exact h3
            | inl u₃ =>
              cases hf5 : f 5 with
              | inl _ => rw [hf4, hf5] at h4; exact h4
              | inr L₃ =>
                rw [hf0, hf1] at h0; rw [hf1, hf2] at h1; rw [hf2, hf3] at h2
                rw [hf3, hf4] at h3; rw [hf4, hf5] at h4; rw [hf5, hf0] at h5
                dsimp only [symplecticGQGraph] at h0 h1 h2 h3 h4 h5
                exact symplecticGQ_no_triangle_of_lines p u₁ u₂ u₃ L₁ L₂ L₃
                  (fun h => absurd (hf (hf0.trans ((congrArg Sum.inl h).trans hf2.symm))) (by decide))
                  (fun h => absurd (hf (hf0.trans ((congrArg Sum.inl h).trans hf4.symm))) (by decide))
                  (fun h => absurd (hf (hf2.trans ((congrArg Sum.inl h).trans hf4.symm))) (by decide))
                  (fun h => absurd (hf (hf1.trans ((congrArg Sum.inr h).trans hf5.symm))) (by decide))
                  h0 h1 h2 h3 h4 h5
    | inr L₃ =>
      cases hf1 : f 1 with
      | inr _ => rw [hf0, hf1] at h0; exact h0
      | inl u₁ =>
        cases hf2 : f 2 with
        | inl _ => rw [hf1, hf2] at h1; exact h1
        | inr L₁ =>
          cases hf3 : f 3 with
          | inr _ => rw [hf2, hf3] at h2; exact h2
          | inl u₂ =>
            cases hf4 : f 4 with
            | inl _ => rw [hf3, hf4] at h3; exact h3
            | inr L₂ =>
              cases hf5 : f 5 with
              | inr _ => rw [hf4, hf5] at h4; exact h4
              | inl u₃ =>
                rw [hf0, hf1] at h0; rw [hf1, hf2] at h1; rw [hf2, hf3] at h2
                rw [hf3, hf4] at h3; rw [hf4, hf5] at h4; rw [hf5, hf0] at h5
                dsimp only [symplecticGQGraph] at h0 h1 h2 h3 h4 h5
                exact symplecticGQ_no_triangle_of_lines p u₁ u₂ u₃ L₁ L₂ L₃
                  (fun h => absurd (hf (hf1.trans ((congrArg Sum.inl h).trans hf3.symm))) (by decide))
                  (fun h => absurd (hf (hf1.trans ((congrArg Sum.inl h).trans hf5.symm))) (by decide))
                  (fun h => absurd (hf (hf3.trans ((congrArg Sum.inl h).trans hf5.symm))) (by decide))
                  (fun h => absurd (hf (hf2.trans ((congrArg Sum.inr h).trans hf0.symm))) (by decide))
                  h1 h2 h3 h4 h5 h0
  exact ⟨hno3, hno4, hno5, hno6⟩

private lemma symplecticGQ_props (p : ℕ) [Fact (Nat.Prime p)] :
    (∀ x : SympPt p ⊕ SympIsoLine p, (symplecticGQGraph p).degree x = p + 1) ∧
    HasGirthAtLeastSeven (symplecticGQGraph p) ∧
    0 < Fintype.card (SympPt p ⊕ SympIsoLine p) := by
  refine ⟨fun x => ?_, symplecticGQ_girth7 p,
    Fintype.card_pos_iff.mpr ⟨Sum.inl ⟨![1, 0, 0, 0], Or.inl rfl⟩⟩⟩
  cases x with
  | inl u => exact symplecticGQ_deg_P p u
  | inr L => exact symplecticGQ_deg_L p L

private lemma prodExpect_indicator_disjoint {α : Type*} [DecidableEq α]
    {U A : Finset α} (hAE : A ⊆ U) (prob : ℝ) :
    prodExpect U (fun _ => prob) (fun E => if Disjoint A E then (1 : ℝ) else 0) =
      (1 - prob) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [prodExpect_const]
  | insert a A ha ih =>
    have haE : a ∈ U := hAE (Finset.mem_insert_self a A)
    have hAE' : A ⊆ U := (Finset.subset_insert a A).trans hAE
    have hsplit : ∀ E ⊆ U,
        (if Disjoint (insert a A) E then (1 : ℝ) else 0) =
        (if a ∉ E then (1 : ℝ) else 0) * (if Disjoint A E then (1 : ℝ) else 0) := fun E _ => by
      by_cases h1 : a ∈ E <;> by_cases h2 : Disjoint A E <;> simp [Finset.disjoint_insert_left, h1, h2]
    rw [prodExpect_congr hsplit]
    have hmul := prodExpect_mul_of_depends_disjoint (Finset.singleton_subset_iff.mpr haE) hAE'
      (Finset.disjoint_singleton_left.mpr ha) (fun _ => prob)
      (f := fun E => if a ∉ E then (1 : ℝ) else 0) (g := fun E => if Disjoint A E then (1 : ℝ) else 0)
      (fun E _ => by simp)
      (fun E _ => by
        apply if_congr _ rfl rfl
        simp only [Finset.disjoint_left, Finset.mem_inter]; tauto)
    rw [hmul, ih hAE']
    have hnot_a : prodExpect U (fun _ => prob) (fun E => if a ∉ E then (1 : ℝ) else 0) = 1 - prob := by
      have h1 : ∀ E ⊆ U, (if a ∉ E then (1 : ℝ) else 0) = (1 : ℝ) + (-1 : ℝ) * (if a ∈ E then 1 else 0) := by
        intro E _; by_cases ha' : a ∈ E <;> simp [ha']
      have hind : prodExpect U (fun _ => prob) (fun S => if a ∈ S then (1 : ℝ) else 0) = prob := by
        convert prodExpect_indicator_mem haE (p := fun _ => prob)
      rw [prodExpect_congr h1, prodExpect_add, prodExpect_const, prodExpect_const_mul, hind]; ring
    rw [hnot_a, Finset.card_insert_of_notMem ha, pow_succ']

/-- **Erdős (1959) Triangle-Deletion Existence Lemma:**
For every `ε > 0`, there exists `d₀` such that for EVERY `d ≥ d₀`, there exists a triangle-free
simple graph `L : SimpleGraph (Fin d)` satisfying `(indepNum L : ℝ) ≤ ε * (d : ℝ)`. -/
private lemma exists_triangleFree_small_indep {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ L : SimpleGraph (Fin d), L.CliqueFree 3 ∧ (indepNum L : ℝ) ≤ ε * (d : ℝ) := by
  -- Choose `r₀ ≥ 8` so that for all `r ≥ r₀` (`r^3 ≤ 2d < (r+1)^3`), `s = 8 * r^2 * (Nat.log 2 (2d) + 2) + 1 ≤ ε * d`!
  -- Since `Nat.log 2 (2d) + 2 ≤ 4 * r`? No, even cleaner: for `r ≥ 8`, `2d < 2 * r^3` and
  -- `Nat.log 2 (2 * r^3) ≤ 3 * Nat.log 2 r + 2`; pick `K ≥ 8` with `200 * (K : ℝ) / (2 ^ K : ℝ) < ε`!
  -- Even simpler: `Nat.log 2 (2 * d) + 2 ≤ 4 * (Nat.log 2 r + 2)` and `Nat.log 2 r + 2 ≤ sqrt(r)` for large `r`!
  -- Using `r = 2 ^ k` (`2 ^ (3k) ≤ 2d < 2 ^ (3k + 3)`), `Nat.log 2 (2d) ≤ 3k + 2`, so `s / d ≤ 16 * (3k + 4) / 2^k`!
  have hex_k : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k ≥ k₀, (64 * (3 * k + 5 : ℝ)) / (2 ^ k : ℝ) ≤ ε := by
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (640 / ε)
    refine ⟨max k₀ 10, by omega, fun k hk => ?_⟩
    have hk10 : 10 ≤ k := le_trans (le_max_right _ _) hk
    have hk_k0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
    -- Elementary induction: `10 * (3k + 5) * k ≤ 2 ^ k`? Wait: for `k ≥ 10`, `k * (3 * k + 5) ≤ 2 ^ k`!
    have hpow_ge : k * (3 * k + 5) ≤ 2 ^ k := by
      have hind : ∀ n : ℕ, 10 ≤ n → n * (3 * n + 5) ≤ 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          rw [pow_succ]; nlinarith
      exact hind k hk10
    have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h640 : 640 / ε < (k : ℝ) := lt_of_lt_of_le hk₀ (by exact_mod_cast hk_k0)
    have h640_mul : 640 < ε * (k : ℝ) := by linarith [(div_lt_iff₀ hε).mp h640]
    have hpowR : (k : ℝ) * (3 * (k : ℝ) + 5) ≤ (2 ^ k : ℝ) := by exact_mod_cast hpow_ge
    rw [div_le_iff₀ h2k_pos]
    nlinarith
  obtain ⟨k₀, hk₀4, hk₀_bound⟩ := hex_k
  refine ⟨2 ^ (3 * k₀), fun d hd => ?_⟩
  let m : ℕ := 2 * d
  have hm_ge : 2 ^ (3 * k₀ + 1) ≤ m := by dsimp only [m]; rw [pow_succ]; omega
  let k : ℕ := Nat.log 2 m / 3
  have hk_ge : k₀ ≤ k := by
    have hlog : 3 * k₀ + 1 ≤ Nat.log 2 m :=
      Nat.le_log_of_pow_le (by omega) hm_ge
    dsimp only [k]; omega
  have hlog_lt : Nat.log 2 m < 3 * (k + 1) := by dsimp only [k]; omega
  let r : ℕ := 2 ^ k
  have hr_pos : 0 < r := by positivity
  have hm_pos_nat : 0 < m := by
    have : 0 < 2 ^ (3 * k₀ + 1) := by positivity
    omega
  have hm_lb : r ^ 3 ≤ m := by
    have h1 : 2 ^ (3 * k) ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega)
    have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have h3 : r ^ 3 = 2 ^ (3 * k) := by dsimp only [r]; rw [← pow_mul, mul_comm]
    omega
  have hm_ub : m < 8 * r ^ 3 := by
    have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ (3 * k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (3 * k + 3) = 8 * r ^ 3 := by dsimp only [r]; rw [pow_add, mul_comm 3 k, pow_mul]; ring
    omega
  -- Sample random graph `G(m, prob)` on `Fin m` with `prob = 1 / (8 * r^2)` via `LinearTripleNibble`!
  let Edges := (Finset.univ : Finset (Sym2 (Fin m))).filter fun e => ¬ e.IsDiag
  let prob : ℝ := 1 / (8 * (r : ℝ) ^ 2)
  have hprob_pos : 0 < prob := by dsimp only [prob]; positivity
  have hprob_le1 : prob ≤ 1 := by
    dsimp only [prob]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    nlinarith
  have hp_law : ∀ e ∈ Edges, 0 ≤ prob ∧ prob ≤ 1 := fun _ _ => ⟨le_of_lt hprob_pos, hprob_le1⟩
  let Llog : ℕ := Nat.log 2 m + 1
  let s : ℕ := 16 * r ^ 2 * (Llog + 1) + 1
  have hs_ge2 : 2 ≤ s := by dsimp only [s]; nlinarith
  -- Random variables on `E ⊆ Edges`:
  -- `X₃(E)` = number of 3-cliques in `E`, `Y_s(E)` = number of `s`-element independent sets in `E`.
  let triFin := (Finset.univ : Finset (Finset (Fin m))).filter fun T => T.card = 3
  let indFin := (Finset.univ : Finset (Finset (Fin m))).filter fun I => I.card = s
  let pairEdges (A : Finset (Fin m)) : Finset (Sym2 (Fin m)) :=
    A.offDiag.image fun p => s(p.1, p.2)
  have hpair_sub : ∀ A : Finset (Fin m), pairEdges A ⊆ Edges := fun A e he => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.mpr (Finset.mem_offDiag.mp hab).2.2⟩
  have hpair_card : ∀ A : Finset (Fin m), (pairEdges A).card = A.card.choose 2 := by
    intro A
    -- `2 * (pairEdges A).card = A.offDiag.card = A.card * (A.card - 1)`!
    have h2 : 2 * (pairEdges A).card = A.card * (A.card - 1) := by
      have hfib : A.offDiag.card = ∑ e ∈ pairEdges A, (A.offDiag.filter fun p => s(p.1, p.2) = e).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter, pairEdges, Finset.mem_image]
          exact ⟨fun hp => ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
        · intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have h2each : ∀ e ∈ pairEdges A, (A.offDiag.filter fun p => s(p.1, p.2) = e).card = 2 := by
        intro e he
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
        have hset : A.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨ha, hb, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hb, ha, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair (fun h => hne (Prod.mk.inj h).1)]
      rw [Finset.sum_congr rfl h2each, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
      rw [← hfib, Finset.offDiag_card]
      exact (Nat.mul_sub_one A.card A.card).symm
    have hch := Nat.choose_two_right A.card
    rw [hch]; omega
  let X3 (E : Finset (Sym2 (Fin m))) : ℝ :=
    ((triFin.filter fun T => pairEdges T ⊆ E).card : ℝ)
  let Ys (E : Finset (Sym2 (Fin m))) : ℝ :=
    ((indFin.filter fun I => Disjoint (pairEdges I) E).card : ℝ)
  -- Expected triangles `E[X3] = |triFin| * prob^3 < m / 8`:
  have hEX3 : prodExpect Edges (fun _ => prob) X3 ≤ (m : ℝ) / 8 := by
    have hrew : ∀ E ⊆ Edges, X3 E = ∑ T ∈ triFin, if pairEdges T ⊆ E then (1 : ℝ) else 0 := fun E _ => by
      dsimp only [X3]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
    rw [prodExpect_congr hrew, prodExpect_sum]
    have hterm : ∀ T ∈ triFin, prodExpect Edges (fun _ => prob)
        (fun E => if pairEdges T ⊆ E then (1 : ℝ) else 0) = prob ^ 3 := fun T hT => by
      have hsub_eq := prodExpect_indicator_subset (hpair_sub T) (fun _ => prob)
      rw [Finset.prod_const, hpair_card T, (Finset.mem_filter.mp hT).2, show Nat.choose 3 2 = 3 by rfl] at hsub_eq
      rw [← hsub_eq]
      exact prodExpect_congr fun E _ => by by_cases h : pairEdges T ⊆ E <;> simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have htri_card : triFin.card = m.choose 3 := by
      have hpc := Finset.card_powersetCard 3 (Finset.univ : Finset (Fin m))
      have heq : triFin = Finset.powersetCard 3 (Finset.univ : Finset (Fin m)) := by
        ext T; simp [triFin, Finset.mem_powersetCard]
      rw [heq, hpc, Finset.card_univ, Fintype.card_fin]
    have hch3 : 6 * m.choose 3 ≤ m ^ 3 := by
      have hdesc : m.choose 3 * 6 = m * (m - 1) * (m - 2) := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        have hdvd : Nat.factorial 3 ∣ m.descFactorial 3 := Nat.factorial_dvd_descFactorial m 3
        have hmul := Nat.div_mul_cancel hdvd
        simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_comm, mul_left_comm] using hmul
      have hle : m * (m - 1) * (m - 2) ≤ m ^ 3 := by
        have h1 : m - 1 ≤ m := Nat.sub_le m 1
        have h2 : m - 2 ≤ m := Nat.sub_le m 2
        calc m * (m - 1) * (m - 2) ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul_left m h1) h2
          _ = m ^ 3 := by ring
      omega
    rw [htri_card]
    have hch3R : 6 * (m.choose 3 : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hch3
    have hm_ubR : (m : ℝ) ≤ 8 * (r : ℝ) ^ 3 := by exact_mod_cast le_of_lt hm_ub
    have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hprob3 : prob ^ 3 = 1 / (512 * (r : ℝ) ^ 6) := by dsimp only [prob]; ring
    rw [hprob3]
    have h1 : (m.choose 3 : ℝ) * (1 / (512 * (r : ℝ) ^ 6)) ≤ (m : ℝ) ^ 3 / (3072 * (r : ℝ) ^ 6) := by
      have hr6 : (0 : ℝ) < (r : ℝ) ^ 6 := by positivity
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : (m : ℝ) ^ 2 ≤ 64 * (r : ℝ) ^ 6 := by nlinarith
    have h3 : (m : ℝ) ^ 3 ≤ 64 * (r : ℝ) ^ 6 * (m : ℝ) := by nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have h4 : (m : ℝ) ^ 3 / (3072 * (r : ℝ) ^ 6) ≤ (m : ℝ) / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  -- Expected `s`-independent sets `E[Ys] ≤ m^s * (1 - prob)^(s.choose 2) ≤ 1 / 2`:
  have hEYs : prodExpect Edges (fun _ => prob) Ys ≤ 1 / 2 := by
    have hrew : ∀ E ⊆ Edges, Ys E = ∑ I ∈ indFin, if Disjoint (pairEdges I) E then (1 : ℝ) else 0 := fun E _ => by
      dsimp only [Ys]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
    rw [prodExpect_congr hrew, prodExpect_sum]
    have hterm : ∀ I ∈ indFin, prodExpect Edges (fun _ => prob)
        (fun E => if Disjoint (pairEdges I) E then (1 : ℝ) else 0) = (1 - prob) ^ (s.choose 2) := fun I hI => by
      rw [prodExpect_indicator_disjoint (hpair_sub I) prob, hpair_card I, (Finset.mem_filter.mp hI).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    -- Bound `indFin.card ≤ m ^ s` and `(1 - prob)^(s.choose 2) ≤ (1 / (2 * m))^s`:
    have hind_le : indFin.card ≤ m ^ s := by
      have hcard : indFin.card = m.choose s := by
        have hpc := Finset.card_powersetCard s (Finset.univ : Finset (Fin m))
        have heq : indFin = Finset.powersetCard s (Finset.univ : Finset (Fin m)) := by
          ext I; simp [indFin, Finset.mem_powersetCard]
        rw [heq, hpc, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      calc m.choose s ≤ m.descFactorial s := by
            rw [Nat.choose_eq_descFactorial_div_factorial]; exact Nat.div_le_self _ _
        _ ≤ m ^ s := Nat.descFactorial_le_pow m s
    have h1mp : 1 - prob ≤ Real.exp (-prob) := by
      have := Real.add_one_le_exp (-prob); linarith
    have h1mp_nn : 0 ≤ 1 - prob := by linarith
    have hpow_exp : (1 - prob) ^ (s.choose 2) ≤ Real.exp (-(prob * (s.choose 2 : ℝ))) := by
      calc (1 - prob) ^ (s.choose 2) ≤ (Real.exp (-prob)) ^ (s.choose 2) :=
            pow_le_pow_left₀ h1mp_nn h1mp _
        _ = Real.exp ((s.choose 2 : ℝ) * (-prob)) := (Real.exp_nat_mul (-prob) (s.choose 2)).symm
        _ = Real.exp (-(prob * (s.choose 2 : ℝ))) := by congr 1; ring
    have hch_s : 2 * s.choose 2 = s * (s - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
    have hexp_ge : (s : ℝ) * ((Llog : ℝ) + 1) ≤ prob * (s.choose 2 : ℝ) := by
      have hchR : 2 * (s.choose 2 : ℝ) = (s : ℝ) * ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hch_s
      have hs1 : ((s - 1 : ℕ) : ℝ) = 16 * (r : ℝ) ^ 2 * ((Llog : ℝ) + 1) := by
        dsimp only [s]; push_cast; ring
      have hr2_ne : (r : ℝ) ^ 2 ≠ 0 := by positivity
      dsimp only [prob]
      have heq : 1 / (8 * (r : ℝ) ^ 2) * (s.choose 2 : ℝ) = (s : ℝ) * ((Llog : ℝ) + 1) := by
        rw [show (s.choose 2 : ℝ) = (s : ℝ) * ((s - 1 : ℕ) : ℝ) / 2 by linarith, hs1]
        field_simp [hr2_ne]; ring
      linarith
    have hm_lt_2L : (m : ℝ) < (2 : ℝ) ^ Llog := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
    have hexp_neg : Real.exp (-((Llog : ℝ) + 1)) ≤ 1 / (2 * (m : ℝ)) := by
      have h1 : (2 : ℝ) ^ (Llog + 1) ≤ Real.exp ((Llog + 1 : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ (Llog + 1) ≤ (Real.exp 1) ^ (Llog + 1) := pow_le_pow_left₀ (by norm_num) h2_le_e _
          _ = Real.exp (((Llog + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
          _ = Real.exp ((Llog + 1 : ℕ) : ℝ) := by rw [mul_one]
      have h2 : 2 * (m : ℝ) ≤ Real.exp ((Llog : ℝ) + 1) := by
        have h2pow : (2 : ℝ) ^ (Llog + 1) = 2 * (2 : ℝ) ^ Llog := by rw [pow_succ']
        have hcast : ((Llog + 1 : ℕ) : ℝ) = (Llog : ℝ) + 1 := by push_cast; ring
        rw [← hcast]; linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) h2
    have hindR : (indFin.card : ℝ) ≤ (m : ℝ) ^ s := by exact_mod_cast hind_le
    calc (indFin.card : ℝ) * (1 - prob) ^ (s.choose 2)
        ≤ (m : ℝ) ^ s * Real.exp (-(prob * (s.choose 2 : ℝ))) :=
          mul_le_mul hindR hpow_exp (pow_nonneg h1mp_nn _) (by positivity)
      _ ≤ (m : ℝ) ^ s * Real.exp (-((s : ℝ) * ((Llog : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = (m : ℝ) ^ s * (Real.exp (-((Llog : ℝ) + 1))) ^ s := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (m : ℝ) ^ s * (1 / (2 * (m : ℝ))) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_neg s) (by positivity)
      _ = (1 / 2 : ℝ) ^ s := by
          rw [← mul_pow]; congr 1
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          field_simp [hm_ne]
      _ ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 2 := pow_one _
  -- Combine `f(E) := -((2 / m) * X3 E + Ys E)`: `E[f] ≥ -(1/4 + 1/2) = -3/4 > -1`!
  let f : Finset (Sym2 (Fin m)) → ℝ := fun E => -((2 / (m : ℝ)) * X3 E + Ys E)
  have hEf : -(3 / 4 : ℝ) ≤ prodExpect Edges (fun _ => prob) f := by
    have hrew : ∀ E ⊆ Edges, f E = (-1 : ℝ) * ((2 / (m : ℝ)) * X3 E + Ys E) := fun E _ => by
      dsimp only [f]; ring
    rw [prodExpect_congr hrew, prodExpect_const_mul, prodExpect_add, prodExpect_const_mul]
    have h1 : (2 / (m : ℝ)) * prodExpect Edges (fun _ => prob) X3 ≤ 1 / 4 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have := mul_le_mul_of_nonneg_left hEX3 (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ))
      have heq : (2 / (m : ℝ)) * ((m : ℝ) / 8) = 1 / 4 := by field_simp [ne_of_gt hm_pos]; norm_num
      linarith
    linarith
  obtain ⟨E₀, hE₀_sub, _, hE₀_ge⟩ := exists_pos_prob_subset_ge_prodExpect hp_law f
  have hcomb_lt1 : (2 / (m : ℝ)) * X3 E₀ + Ys E₀ < 1 := by dsimp only [f] at hE₀_ge; linarith
  -- `Ys E₀` is a natural number `< 1`, hence `Ys E₀ = 0`!
  have hYs0 : (indFin.filter fun I => Disjoint (pairEdges I) E₀).card = 0 := by
    have hnn : 0 ≤ (2 / (m : ℝ)) * X3 E₀ := mul_nonneg (by positivity) (Nat.cast_nonneg _)
    have hlt1 : ((indFin.filter fun I => Disjoint (pairEdges I) E₀).card : ℝ) < 1 := by
      dsimp only [Ys] at hcomb_lt1; linarith
    have hnat : (indFin.filter fun I => Disjoint (pairEdges I) E₀).card < 1 := by exact_mod_cast hlt1
    omega
  -- `X3 E₀ < m / 2 = d`!
  have hX3_lt : (triFin.filter fun T => pairEdges T ⊆ E₀).card < d := by
    have hnn : 0 ≤ Ys E₀ := Nat.cast_nonneg _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlt : (2 / (m : ℝ)) * ((triFin.filter fun T => pairEdges T ⊆ E₀).card : ℝ) < 1 := by
      dsimp only [X3] at hcomb_lt1; linarith
    have hmul : 2 * ((triFin.filter fun T => pairEdges T ⊆ E₀).card : ℝ) < (m : ℝ) := by
      have hlt' : (2 * ((triFin.filter fun T => pairEdges T ⊆ E₀).card : ℝ)) / (m : ℝ) < 1 := by
        rw [mul_div_right_comm]; exact hlt
      have := (div_lt_iff₀ hm_pos).mp hlt'
      linarith
    have hnat : 2 * (triFin.filter fun T => pairEdges T ⊆ E₀).card < 2 * d := by exact_mod_cast hmul
    omega
  -- Delete one vertex from each triangle in `E₀`, leaving `≥ m - d = d` vertices!
  let badVerts : Finset (Fin m) :=
    (triFin.filter fun T => pairEdges T ⊆ E₀).image fun T =>
      if h : T.Nonempty then h.choose else ⟨0, by omega⟩
  have hbad_lt : badVerts.card < d := Finset.card_image_le.trans_lt hX3_lt
  have hgood_ge : d ≤ (Finset.univ \ badVerts).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgood_ge
  let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let L : SimpleGraph (Fin d) :=
    { Adj := fun i j => i ≠ j ∧ s((eS i).1, (eS j).1) ∈ E₀
      symm := ⟨fun _ _ ⟨hne, hm⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  -- `L` is triangle-free (every triangle of `L` lifts to a triangle of `E₀` inside `S`, impossible since `S ∩ badVerts = ∅`)!
  have hLtf : L.CliqueFree 3 := by
    intro T ⟨hTclq, hT3⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    let T' : Finset (Fin m) := {(eS a).1, (eS b).1, (eS c).1}
    have hne1 : (eS a).1 ≠ (eS b).1 := fun h => hab (eS.injective (Subtype.ext h))
    have hne2 : (eS a).1 ≠ (eS c).1 := fun h => hac (eS.injective (Subtype.ext h))
    have hne3 : (eS b).1 ≠ (eS c).1 := fun h => hbc (eS.injective (Subtype.ext h))
    have hT'3 : T'.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
    have hT'sub : pairEdges T' ⊆ E₀ := by
      intro e he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hx, hy, hneq⟩ := Finset.mem_offDiag.mp hxy
      simp only [T', Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals
        first
        | exact (hneq rfl).elim
        | exact (hTclq (by simp) (by simp) hab).2
        | exact (hTclq (by simp) (by simp) hab.symm).2
        | exact (hTclq (by simp) (by simp) hac).2
        | exact (hTclq (by simp) (by simp) hac.symm).2
        | exact (hTclq (by simp) (by simp) hbc).2
        | exact (hTclq (by simp) (by simp) hbc.symm).2
    have hT'mem : T' ∈ triFin.filter fun T => pairEdges T ⊆ E₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'3⟩, hT'sub⟩
    have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
    have hch_mem : hT'ne.choose ∈ T' := hT'ne.choose_spec
    have hch_bad : hT'ne.choose ∈ badVerts :=
      Finset.mem_image.mpr ⟨T', hT'mem, by simp [hT'ne]⟩
    have hch_S : hT'ne.choose ∈ S := by
      simp only [T', Finset.mem_insert, Finset.mem_singleton] at hch_mem
      rcases hch_mem with h | h | h <;> rw [h] <;> exact (eS _).2
    exact (Finset.mem_sdiff.mp (hS_sub hch_S)).2 hch_bad
  -- `indepNum L < s` (any `s`-independent set of `L` lifts to an `s`-independent set of `E₀`, contradicting `hYs0`)!
  have hind_lt : indepNum L < s := by
    by_contra hge
    obtain ⟨I, hI, hIc⟩ := exists_maxIndep L
    obtain ⟨I', hI'sub, hI's⟩ := Finset.exists_subset_card_eq (by omega : s ≤ I.card)
    let J : Finset (Fin m) := I'.image fun i => (eS i).1
    have hJcard : J.card = s := by
      rw [Finset.card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h)), hI's]
    have hJdisj : Disjoint (pairEdges J) E₀ := by
      rw [Finset.disjoint_left]; intro e heJ heE0
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp heJ
      obtain ⟨hx, hy, hneq⟩ := Finset.mem_offDiag.mp hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have hab : a ≠ b := fun h => hneq (by rw [h])
      exact hI a (hI'sub ha) b (hI'sub hb) ⟨hab, heE0⟩
    have hpos : 0 < (indFin.filter fun I => Disjoint (pairEdges I) E₀).card :=
      Finset.card_pos.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJcard⟩, hJdisj⟩⟩
    omega
  -- Finally, `s ≤ ε * d` from `hk₀_bound k hk_ge`!
  refine ⟨L, hLtf, ?_⟩
  have hlog_le : Llog + 1 ≤ 3 * k + 4 := by dsimp only [Llog]; omega
  have hs_le_nat : s ≤ 32 * r ^ 2 * (3 * k + 5) := by
    dsimp only [s]; nlinarith [show 1 ≤ r ^ 2 by nlinarith]
  have hd_ge_nat : r ^ 3 ≤ 2 * d := hm_lb
  have hks := hk₀_bound k hk_ge
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have h2k_eq : (2 ^ k : ℝ) = (r : ℝ) := by dsimp only [r]; push_cast; rfl
  rw [h2k_eq] at hks
  have hs_leR : (s : ℝ) ≤ 32 * (r : ℝ) ^ 2 * (3 * (k : ℝ) + 5) := by exact_mod_cast hs_le_nat
  have hd_geR : (r : ℝ) ^ 3 ≤ 2 * (d : ℝ) := by exact_mod_cast hd_ge_nat
  have hindR : (indepNum L : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_of_lt hind_lt
  have hmul := (div_le_iff₀ hr_posR).mp hks
  nlinarith only [hs_leR, hd_geR, hindR, hmul, hr_posR]

/-- Transport `CliqueFree 4`, `tauUndir`, `nuUndir`, and `tauStarUndir` across a vertex bijection. -/
private lemma transport_undir_invariants {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G0 : SimpleGraph V) (eV : V ≃ W) :
    let G : SimpleGraph W :=
      { Adj := fun a b => G0.Adj (eV.symm a) (eV.symm b)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => G0.loopless.irrefl _ h⟩ }
    (G0.CliqueFree 4 → G.CliqueFree 4) ∧
    tauUndir G (allUndirTris G) = tauUndir G0 (allUndirTris G0) ∧
    nuUndir G (allUndirTris G) = nuUndir G0 (allUndirTris G0) ∧
    tauStarUndir G (allUndirTris G) ≤ tauStarUndir G0 (allUndirTris G0) := by
  intro G
  have hGk4 : G0.CliqueFree 4 → G.CliqueFree 4 := fun hG0_k4 S ⟨hSclq, hS4⟩ =>
    hG0_k4 (S.image eV.symm) ⟨fun a ha b hb hab => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      exact hSclq hx hy fun h => hab (congrArg eV.symm h),
      by rw [Finset.card_image_of_injective _ eV.symm.injective, hS4]⟩
  let eTri : UndirTri G0 ≃ UndirTri G :=
    { toFun := fun t => ⟨t.1.image eV, ⟨by rw [Finset.card_image_of_injective _ eV.injective, t.2.1],
        fun a ha b hb hab => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          simpa [G] using t.2.2 x hx y hy fun h => hab (congrArg eV h)⟩⟩
      invFun := fun t => ⟨t.1.image eV.symm, ⟨by rw [Finset.card_image_of_injective _ eV.symm.injective, t.2.1],
        fun a ha b hb hab => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          exact t.2.2 x hx y hy fun h => hab (congrArg eV.symm h)⟩⟩
      left_inv := fun t => Subtype.ext (by
        ext x; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, h⟩; rw [eV.symm_apply_apply] at h; exact h ▸ hz,
          fun hx => ⟨eV x, ⟨x, hx, rfl⟩, eV.symm_apply_apply x⟩⟩)
      right_inv := fun t => Subtype.ext (by
        ext x; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, h⟩; rw [eV.apply_symm_apply] at h; exact h ▸ hz,
          fun hx => ⟨eV.symm x, ⟨x, hx, rfl⟩, eV.apply_symm_apply x⟩⟩) }
  have htri_map : ∀ (t : UndirTri G0) (e : Sym2 V),
      e ∈ triEdges t ↔ e.map eV ∈ triEdges (eTri t) := fun t e => by
    induction e using Sym2.ind with | h a b =>
    simp only [Sym2.map_mk, mem_triEdges_iff, eV.injective.ne_iff]
    have hval : (eTri t).1 = t.1.image eV := rfl
    rw [hval, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨hab, ha, hb⟩; exact ⟨hab, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    · rintro ⟨hab, ⟨a', ha', hae⟩, ⟨b', hb', hbe⟩⟩
      exact ⟨hab, eV.injective hae ▸ ha', eV.injective hbe ▸ hb'⟩
  have htau_eq : tauUndir G (allUndirTris G) = tauUndir G0 (allUndirTris G0) := by
    apply le_antisymm
    · obtain ⟨C, hC, hCc⟩ := exists_min_undirTriCover G0 (allUndirTris G0)
      rw [← hCc, ← Finset.card_image_of_injective C (Sym2.map.injective eV.injective)]
      refine tauUndir_le_card ⟨fun e he => ?_, fun t _ => ?_⟩
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
        induction e0 using Sym2.ind with | h a b =>
        exact SimpleGraph.mem_edgeFinset.mpr (by simpa [G] using SimpleGraph.mem_edgeFinset.mp (hC.1 he0))
      · obtain ⟨e0, he0C, he0t⟩ := hC.2 (eTri.symm t) (Finset.mem_univ _)
        refine ⟨e0.map eV, Finset.mem_image_of_mem _ he0C, ?_⟩
        have := (htri_map (eTri.symm t) e0).mp he0t
        rwa [eTri.apply_symm_apply] at this
    · obtain ⟨C, hC, hCc⟩ := exists_min_undirTriCover G (allUndirTris G)
      rw [← hCc, ← Finset.card_image_of_injective C (Sym2.map.injective eV.symm.injective)]
      refine tauUndir_le_card ⟨fun e he => ?_, fun t _ => ?_⟩
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
        induction e0 using Sym2.ind with | h a b =>
        rw [Sym2.map_mk]
        exact SimpleGraph.mem_edgeFinset.mpr
          (show G0.Adj (eV.symm a) (eV.symm b) from SimpleGraph.mem_edgeFinset.mp (hC.1 he0))
      · obtain ⟨e0, he0C, he0t⟩ := hC.2 (eTri t) (Finset.mem_univ _)
        refine ⟨e0.map eV.symm, Finset.mem_image_of_mem _ he0C, ?_⟩
        have hmap : (e0.map eV.symm).map eV = e0 := by simp [Sym2.map_map]
        exact (htri_map t _).mpr (by rwa [hmap])
  have hnu_eq : nuUndir G (allUndirTris G) = nuUndir G0 (allUndirTris G0) := by
    apply le_antisymm
    · obtain ⟨P, hP, hPc⟩ := exists_max_undirTriPacking G (allUndirTris G)
      rw [← hPc, ← Finset.card_image_of_injective P eTri.symm.injective]
      refine card_le_nuUndir ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
      rw [Finset.disjoint_left]; intro e he1 he2
      have h1' := (htri_map (eTri.symm s₁) e).mp he1
      have h2' := (htri_map (eTri.symm s₂) e).mp he2
      rw [eTri.apply_symm_apply] at h1' h2'
      exact Finset.disjoint_left.mp (hP.2 s₁ hs1 s₂ hs2 fun h => hne (congrArg eTri.symm h)) h1' h2'
    · obtain ⟨P, hP, hPc⟩ := exists_max_undirTriPacking G0 (allUndirTris G0)
      rw [← hPc, ← Finset.card_image_of_injective P eTri.injective]
      refine card_le_nuUndir ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
      rw [Finset.disjoint_left]; intro e he1 he2
      have h1' := (htri_map s₁ (e.map eV.symm)).mpr (by simpa [Sym2.map_map] using he1)
      have h2' := (htri_map s₂ (e.map eV.symm)).mpr (by simpa [Sym2.map_map] using he2)
      exact Finset.disjoint_left.mp (hP.2 s₁ hs1 s₂ hs2 fun h => hne (congrArg eTri h)) h1' h2'
  have hts_le : tauStarUndir G (allUndirTris G) ≤ tauStarUndir G0 (allUndirTris G0) := by
    obtain ⟨x0, _, hx0_cov, _, hx0_eq, _, _⟩ := exists_opt_fracCover_and_packing
      (undirSelMatrix G0 (allUndirTris G0)) (undirSelMatrix_zero_one _ _) (undirSelMatrix_row_nonempty _ _)
      (fun _ => 1) (fun _ => 1)
    let eEdge : {e : Sym2 W // e ∈ G.edgeFinset} ≃ {e : Sym2 V // e ∈ G0.edgeFinset} :=
      { toFun := fun e => ⟨e.1.map eV.symm, by
          rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | h a b =>
          rw [Sym2.map_mk]
          exact SimpleGraph.mem_edgeFinset.mpr
            (show G0.Adj (eV.symm a) (eV.symm b) from SimpleGraph.mem_edgeFinset.mp he₀)⟩
        invFun := fun e => ⟨e.1.map eV, by
          rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | h a b =>
          exact SimpleGraph.mem_edgeFinset.mpr (by simpa [G] using SimpleGraph.mem_edgeFinset.mp he₀)⟩
        left_inv := fun e => Subtype.ext (by simp [Sym2.map_map])
        right_inv := fun e => Subtype.ext (by simp [Sym2.map_map]) }
    let x : {e : Sym2 W // e ∈ G.edgeFinset} → ℝ := fun e => x0 (eEdge e)
    have hx_cov : IsFracCover (undirSelMatrix G (allUndirTris G)) (fun _ => 1) x := by
      refine ⟨fun e => hx0_cov.1 (eEdge e), fun t => ?_⟩
      have hsum : ∑ e : {e // e ∈ G.edgeFinset}, (undirSelMatrix G (allUndirTris G) t e : ℝ) * x e =
          ∑ e0 : {e // e ∈ G0.edgeFinset},
            (undirSelMatrix G0 (allUndirTris G0) ⟨eTri.symm t.1, Finset.mem_univ _⟩ e0 : ℝ) * x0 e0 := by
        refine Fintype.sum_equiv eEdge _ _ fun e => ?_
        have hiff : e.1 ∈ triEdges t.1 ↔ (eEdge e).1 ∈ triEdges (eTri.symm t.1) := by
          have := htri_map (eTri.symm t.1) (eEdge e).1
          rw [eTri.apply_symm_apply] at this
          have hmap : (eEdge e).1.map eV = e.1 := by simp [eEdge, Sym2.map_map]
          rw [hmap] at this; exact this.symm
        simp [undirSelMatrix, x, hiff]
      rw [hsum]; exact hx0_cov.2 ⟨eTri.symm t.1, Finset.mem_univ _⟩
    have hsum_x : ∑ e, x e = ∑ e0, x0 e0 := Fintype.sum_equiv eEdge _ _ fun _ => rfl
    have hx0_sum : ∑ e0, x0 e0 = tauStarUndir G0 (allUndirTris G0) := by simpa [tauStarUndir] using hx0_eq
    exact (tauStarUndir_le_of_isFracCover hx_cov).trans (hsum_x.trans hx0_sum).le
  exact ⟨hGk4, htau_eq, hnu_eq, hts_le⟩

private lemma nuUndir_le_tauStarUndir {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    (nuUndir G H : ℝ) ≤ tauStarUndir G H := by
  rw [tauStarUndir_eq_nuStarUndir]
  obtain ⟨P, hP, hPc⟩ := exists_max_undirTriPacking G H
  let yP : {t : UndirTri G // t ∈ H} → ℝ := fun t => if t.1 ∈ P then 1 else 0
  have hyP : IsFracPacking (undirSelMatrix G H) (fun _ => 1) yP := by
    refine ⟨fun t => by dsimp only [yP]; split_ifs <;> norm_num, fun e => ?_⟩
    have hcnt : (Finset.univ.filter fun t : {t : UndirTri G // t ∈ H} =>
        e.1 ∈ triEdges t.1 ∧ t.1 ∈ P).card ≤ 1 := Finset.card_le_one.mpr fun t₁ h1 t₂ h2 => by
      by_contra hne
      exact Finset.disjoint_left.mp (hP.2 t₁.1 (Finset.mem_filter.mp h1).2.2 t₂.1 (Finset.mem_filter.mp h2).2.2
        fun h => hne (Subtype.ext h)) (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsum : ∑ t : {t : UndirTri G // t ∈ H},
        (undirSelMatrix G H t e : ℝ) * yP t =
        ((Finset.univ.filter fun t : {t : UndirTri G // t ∈ H} =>
          e.1 ∈ triEdges t.1 ∧ t.1 ∈ P).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ => by dsimp only [undirSelMatrix, yP]; split_ifs <;> simp_all
    rw [hsum]; simp only [Nat.cast_one]; exact_mod_cast hcnt
  have hsumP : ∑ t : {t : UndirTri G // t ∈ H}, ((1 : ℕ) : ℝ) * yP t = (nuUndir G H : ℝ) := by
    simp only [Nat.cast_one, one_mul, yP]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← hPc]
    congr 1
    exact Finset.card_bij (fun t _ => t.1) (fun t ht => (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun t ht => ⟨⟨t, hP.1 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
  have hbdd : BddAbove {v : ℝ | ∃ y, IsFracPacking (undirSelMatrix G H) (fun _ => 1) y ∧
      ∑ t, ((1 : ℕ) : ℝ) * y t = v} :=
    ⟨∑ _e : {e : Sym2 V // e ∈ G.edgeFinset}, ((1 : ℕ) : ℝ) * (1 : ℝ), by
      rintro _ ⟨y, hy, rfl⟩
      exact weak_packing_covering_le (by
        refine ⟨fun _ => zero_le_one, fun t => ?_⟩
        obtain ⟨e₀, he₀⟩ := undirSelMatrix_row_nonempty G H t
        have hle := Finset.single_le_sum (f := fun e => (undirSelMatrix G H t e : ℝ) * 1)
          (fun e _ => by rcases undirSelMatrix_zero_one G H t e with h | h <;> simp [h])
          (Finset.mem_univ e₀)
        simpa [he₀] using hle) hy⟩
  exact le_csSup hbdd ⟨yP, hyP, hsumP⟩

/-- **Theorem 1.4(1c) — Exact `K₄`-Free Integrality Gap `sup τ / τ* = 2` (Unconditional!):**
For EVERY `ε > 0`, there exists a finite `K₄`-free simple graph `G` on `Fin n` with
`0 < tauStarUndir G (allUndirTris G)` satisfying BOTH
`(2 - ε) * tauStarUndir G (allUndirTris G) ≤ tauUndir G (allUndirTris G)` AND
`(2 - ε) * nuUndir G (allUndirTris G) ≤ tauUndir G (allUndirTris G)`!
Proved 100% unconditionally via symplectic generalized quadrangles `W(p)` + Erdős deletion! -/
theorem k4Free_integrality_gap_arbitrarily_close_to_two {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 4 ∧
      0 < tauStarUndir G (allUndirTris G) ∧
      (2 - ε) * tauStarUndir G (allUndirTris G) ≤ (tauUndir G (allUndirTris G) : ℝ) ∧
      (2 - ε) * (nuUndir G (allUndirTris G) : ℝ) ≤ (tauUndir G (allUndirTris G) : ℝ) := by
  let ε' : ℝ := min (ε / 4) (1 / 8)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  obtain ⟨d₀, hd₀⟩ := exists_triangleFree_small_indep hε'_pos
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max d₀ 3)
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  let d : ℕ := p + 1
  have hd_even : Even d := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t + 1, by dsimp only [d]; omega⟩
  have hd_ge : d₀ ≤ d := le_trans (le_max_left d₀ 3) (by dsimp only [d]; omega)
  obtain ⟨L, hLtf, hLalpha⟩ := hd₀ d hd_ge
  obtain ⟨hHreg, hHg7, hHpos⟩ := symplecticGQ_props p
  let H := symplecticGQGraph p
  let emb : ∀ v : SympPt p ⊕ SympIsoLine p, Fin d ≃ {u // H.Adj v u} := fun v =>
    (Fintype.equivFinOfCardEq (by
      have h := hHreg v
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
      rw [Fintype.card_subtype]
      convert h using 2
      ext u; simp [H, SimpleGraph.mem_neighborFinset])).symm
  let G0 := girthLinkProduct H L emb
  obtain ⟨hG0_k4, _, hG0_ts, hG0_tau, hG0_nu_ub, hG0_nu_lb⟩ :=
    girthLinkProduct_k4Free_and_bounds H hHreg hHg7 L hLtf emb
  have hG0_nu_ge := hG0_nu_lb hd_even
  let n := Fintype.card (SympPt p ⊕ SympIsoLine p)
  let eV : (SympPt p ⊕ SympIsoLine p) ≃ Fin n := Fintype.equivFin _
  obtain ⟨hGk4_fn, htau_eq, hnu_eq, hts_le⟩ := transport_undir_invariants G0 eV
  let G : SimpleGraph (Fin n) :=
    { Adj := fun a b => G0.Adj (eV.symm a) (eV.symm b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G0.loopless.irrefl _ h⟩ }
  have hGk4 : G.CliqueFree 4 := hGk4_fn hG0_k4
  have hnu_le_ts : (nuUndir G (allUndirTris G) : ℝ) ≤ tauStarUndir G (allUndirTris G) :=
    nuUndir_le_tauStarUndir G (allUndirTris G)
  -- Combine all algebraic bounds!
  set T : ℝ := (tauUndir G (allUndirTris G) : ℝ)
  set N : ℝ := (nuUndir G (allUndirTris G) : ℝ)
  set S : ℝ := tauStarUndir G (allUndirTris G)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hHpos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by dsimp only [d]; omega : 0 < d)
  have hnd_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) := mul_pos hn_pos hd_pos
  have hε'_le1 : ε' ≤ ε / 4 := min_le_left _ _
  have hε'_le2 : ε' ≤ 1 / 8 := min_le_right _ _
  have hG0_tauR : (n : ℝ) * (d : ℝ) ≤ 2 * T + 2 * (n : ℝ) * (indepNum L : ℝ) := by
    dsimp only [T]; rw [htau_eq]; exact_mod_cast hG0_tau
  have hG0_nuR : (n : ℝ) * (d : ℝ) ≤ 4 * N + 2 * (n : ℝ) * (indepNum L : ℝ) := by
    dsimp only [N]; rw [hnu_eq]; exact_mod_cast hG0_nu_ge
  have hG0_nuUbR : 4 * N ≤ (n : ℝ) * (d : ℝ) := by
    dsimp only [N]; rw [hnu_eq]; exact_mod_cast hG0_nu_ub
  have hG0_tsR : 4 * S ≤ (n : ℝ) * (d : ℝ) := by
    have h1 : 4 * tauStarUndir G0 (allUndirTris G0) ≤ (n : ℝ) * (d : ℝ) := by
      have hcast : (((Fintype.card (SympPt p ⊕ SympIsoLine p) * (p + 1) : ℕ) : ℝ)) = (n : ℝ) * (d : ℝ) := by
        dsimp only [n, d]; push_cast; ring
      exact hG0_ts.trans (le_of_eq hcast)
    dsimp only [S]; linarith only [hts_le, h1]
  have halpha_n : (n : ℝ) * (indepNum L : ℝ) ≤ ε' * ((n : ℝ) * (d : ℝ)) := by
    nlinarith only [hLalpha, hn_pos]
  have hts_pos : 0 < S := by nlinarith only [hnu_le_ts, hG0_nuR, halpha_n, hε'_le2, hnd_pos]
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨n, G, hGk4, hts_pos, ?_, ?_⟩
  · change (2 - ε) * S ≤ T
    nlinarith only [hG0_tauR, hG0_tsR, halpha_n, hε'_le1, hε'_le2, hnd_pos, hts_pos]
  · change (2 - ε) * N ≤ T
    nlinarith only [hG0_tauR, hG0_nuUbR, halpha_n, hε'_le1, hε'_le2, hnd_pos, hN_nn]

/-! ### Theorem 1.4(2a) — Asymptotic Dense Undirected Tuza Bound via Regularity + Nibble -/

/-- **Theorem 1.4(2a) — Asymptotic Dense Undirected Tuza (`RegularityStability` + `LinearTripleNibble`
+ `undir_subfamily_krivelevich_two_tauStar`):**
1. For every `η > 0`, there exists `N` such that EVERY finite simple graph `G` on `|V| ≥ N`
   vertices satisfies `(tauUndir G (allUndirTris G) : ℝ) ≤ (41 / 20) * nuUndir G (allUndirTris G) + η * |V|²`.
2. Moreover, for every `η ≥ 1 / 100`, there exists `N` such that EVERY finite simple graph `G` on
   `|V| ≥ N` vertices satisfies `(tauUndir G (allUndirTris G) : ℝ) ≤ 2 * nuUndir G (allUndirTris G) + η * |V|²`. -/
theorem dense_undir_tuza_fortyOne_twentieths {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      (tauUndir G (allUndirTris G) : ℝ) ≤
        (41 / 20 : ℝ) * (nuUndir G (allUndirTris G) : ℝ) + η * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, hrem⟩ :=
    DATG.Core.RegularityStability.directed_cycle_removal_lemma (q := 3) (by omega) hη
  refine ⟨Nat.ceil (24 * (10 : ℝ) ^ 34 / ε₀) + 1, ?_⟩
  intro V _ _ G hN
  -- Run the `10^(-32)`-capped LP on `allUndirTris G`!
  let F := allUndirTris G
  let M_cap : ℕ := 10 ^ 32
  have hMcap_pos : (0 : ℝ) < (M_cap : ℝ) := by dsimp only [M_cap]; positivity
  let EdgeT := {e : Sym2 V // e ∈ G.edgeFinset}
  let RowT := {t : UndirTri G // t ∈ F}
  let M_ext : Matrix RowT (EdgeT ⊕ RowT) ℤ := fun t col =>
    match col with
    | Sum.inl e => undirSelMatrix G F t e
    | Sum.inr t' => if t = t' then 1 else 0
  let c_ext : EdgeT ⊕ RowT → ℕ
    | Sum.inl _ => M_cap
    | Sum.inr _ => 1
  have h01 : ∀ t col, M_ext t col = 0 ∨ M_ext t col = 1 := fun t col => by
    cases col with
    | inl e => exact undirSelMatrix_zero_one G F t e
    | inr t' => dsimp only [M_ext]; split_ifs <;> simp
  have hne : ∀ t, ∃ col, M_ext t col = 1 := fun t => ⟨Sum.inr t, by simp [M_ext]⟩
  obtain ⟨xz, Ytilde, hxz_cov, hYt_pak, hxz_eq, hYt_eq, hdual⟩ :=
    exists_opt_fracCover_and_packing M_ext h01 hne c_ext (fun _ => 1)
  let x : EdgeT → ℝ := fun e => xz (Sum.inl e)
  let z : RowT → ℝ := fun t => xz (Sum.inr t)
  let y : RowT → ℝ := fun t => Ytilde t / (M_cap : ℝ)
  have hx_nn : ∀ e, 0 ≤ x e := fun e => hxz_cov.1 (Sum.inl e)
  have hz_nn : ∀ t, 0 ≤ z t := fun t => hxz_cov.1 (Sum.inr t)
  have hy_nn : ∀ t, 0 ≤ y t := fun t => div_nonneg (hYt_pak.1 t) (le_of_lt hMcap_pos)
  have hy_cap : ∀ t, y t ≤ (1 / 10 ^ 32 : ℝ) := fun t => by
    have h1 := hYt_pak.2 (Sum.inr t)
    have hsum : ∑ t' : RowT, (M_ext t' (Sum.inr t) : ℝ) * Ytilde t' = Ytilde t := by
      rw [Finset.sum_eq_single t (fun t' _ hne => by simp [M_ext, hne]) (fun h => (h (Finset.mem_univ t)).elim)]
      simp [M_ext]
    rw [hsum] at h1
    have h1' : Ytilde t ≤ 1 := by simpa [c_ext] using h1
    dsimp only [y, M_cap]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h10 : (0 : ℝ) ≤ (10 : ℝ) ^ 32 := by positivity
    nlinarith
  have hy_load : ∀ e : EdgeT, colLoad (fun t : RowT => triEdges t.1) y e.1 ≤ 1 := fun e => by
    have h1 := hYt_pak.2 (Sum.inl e)
    have hsum : ∑ t : RowT, (M_ext t (Sum.inl e) : ℝ) * Ytilde t =
        (M_cap : ℝ) * colLoad (fun t : RowT => triEdges t.1) y e.1 := by
      dsimp only [colLoad, y]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [M_ext, undirSelMatrix]
      split_ifs
      · simp only [Int.cast_one, one_mul]; field_simp [ne_of_gt hMcap_pos]
      · simp only [Int.cast_zero, zero_mul]
    rw [hsum] at h1
    have hle : (M_cap : ℝ) * colLoad (fun t : RowT => triEdges t.1) y e.1 ≤ (M_cap : ℝ) := by
      simpa [c_ext] using h1
    exact (mul_le_iff_le_one_right hMcap_pos).mp hle
  -- Nibble packing on `y`: `(99 / 100) * ∑ y ≤ nuUndir G F`!
  obtain ⟨P_nib, _, hP_disj, hP_card⟩ := linearTriple_smallWeight_packing
    (fun t : RowT => triEdges t.1)
    (fun t => triEdges_card t.1)
    (fun t₁ t₂ hne => card_inter_triEdges_le_one fun h => hne (Subtype.ext h))
    y hy_nn (fun e => by
      by_cases heG : e ∈ G.edgeFinset
      · exact hy_load ⟨e, heG⟩
      · have hemp : Finset.univ.filter (fun t : RowT => e ∈ triEdges t.1) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
            heG (triEdges_subset_edgeFinset t.1 (Finset.mem_filter.mp ht).2)
        simp [colLoad, hemp]) hy_cap
  have hP_le_nu : (P_nib.card : ℝ) ≤ (nuUndir G F : ℝ) := by
    have hpack : IsUndirTriPacking G F (P_nib.image Subtype.val) := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
      exact hP_disj s₁ hs1 s₂ hs2 fun h => hne (congrArg Subtype.val h)
    have hnat : P_nib.card ≤ nuUndir G F := by
      rw [← Finset.card_image_of_injective P_nib Subtype.val_injective]
      exact card_le_nuUndir hpack
    exact_mod_cast hnat
  -- Dual objective identity: `(∑ x) + (1 / M_cap) * (∑ z) = ∑ y`!
  have hobj_eq : (∑ e : EdgeT, x e) + (∑ t : RowT, z t) / (M_cap : ℝ) = ∑ t : RowT, y t := by
    have h1 : ∑ col : EdgeT ⊕ RowT, (c_ext col : ℝ) * xz col =
        (M_cap : ℝ) * (∑ e : EdgeT, x e) + ∑ t : RowT, z t := by
      rw [Fintype.sum_sum_type, Finset.mul_sum]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun e _ => by simp [c_ext, x])
        (Finset.sum_congr rfl fun t _ => by simp [c_ext, z])
    have h2 : ∑ t : RowT, ((1 : ℕ) : ℝ) * Ytilde t = (M_cap : ℝ) * ∑ t : RowT, y t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        dsimp only [y]; simp only [Nat.cast_one, one_mul]; field_simp [ne_of_gt hMcap_pos]
    have h3 : (M_cap : ℝ) * (∑ e : EdgeT, x e) + ∑ t : RowT, z t = (M_cap : ℝ) * ∑ t : RowT, y t := by
      rw [← h1, ← h2, hxz_eq, hYt_eq, hdual]
    have hdiv := congrArg (· / (M_cap : ℝ)) h3
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hMcap_pos),
      mul_div_cancel_left₀ _ (ne_of_gt hMcap_pos)] at hdiv
    exact hdiv
  let E : Finset (UndirTri G) := F.filter fun T => ∃ hT : T ∈ F, (1 / 100 : ℝ) < z ⟨T, hT⟩
  -- `E.card ≤ 2 * 10^34 * nuUndir G F`:
  have hE_card : E.card ≤ 2 * 10 ^ 34 * nuUndir G F := by
    have hsum_z_ge : (E.card : ℝ) * (1 / 100 : ℝ) ≤ ∑ t : RowT, z t := by
      let ER : Finset RowT := Finset.univ.filter fun t => (1 / 100 : ℝ) < z t
      have hER_card : ER.card = E.card :=
        Finset.card_bij (fun t _ => t.1)
          (fun t ht => Finset.mem_filter.mpr ⟨t.2, t.2, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun T hT => ⟨⟨T, (Finset.mem_filter.mp hT).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2.choose_spec⟩, rfl⟩)
      rw [← hER_card]
      calc (ER.card : ℝ) * (1 / 100 : ℝ) = ∑ _t ∈ ER, (1 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ ER, z t := Finset.sum_le_sum fun t ht => le_of_lt (Finset.mem_filter.mp ht).2
        _ ≤ ∑ t : RowT, z t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hz_nn t
    have hx_sum_nn : 0 ≤ ∑ e : EdgeT, x e := Finset.sum_nonneg fun e _ => hx_nn e
    have hE_R : (E.card : ℝ) ≤ 2 * (10 : ℝ) ^ 34 * (nuUndir G F : ℝ) := by
      dsimp only [M_cap] at hobj_eq
      nlinarith
    exact_mod_cast hE_R
  -- `tauUndir G (F \ E) ≤ (41 / 20) * nuUndir G F` via `undir_subfamily_krivelevich_two_tauStar`!
  have htau_FE : (tauUndir G (F \ E) : ℝ) ≤ (41 / 20 : ℝ) * (nuUndir G F : ℝ) := by
    let x' : EdgeT → ℝ := fun e => (100 / 99 : ℝ) * x e
    have hx'_cov : IsFracCover (undirSelMatrix G (F \ E)) (fun _ => 1) x' := by
      refine ⟨fun e => mul_nonneg (by norm_num) (hx_nn e), fun t => ?_⟩
      have htF : t.1 ∈ F := (Finset.mem_sdiff.mp t.2).1
      have hnotE : t.1 ∉ E := (Finset.mem_sdiff.mp t.2).2
      have hz_le : z ⟨t.1, htF⟩ ≤ (1 / 100 : ℝ) := by
        by_contra hgt; push Not at hgt
        exact hnotE (Finset.mem_filter.mpr ⟨htF, htF, hgt⟩)
      have hrow := hxz_cov.2 ⟨t.1, htF⟩
      rw [Fintype.sum_sum_type] at hrow
      have hrow_z : ∑ t' : RowT, (M_ext ⟨t.1, htF⟩ (Sum.inr t') : ℝ) * xz (Sum.inr t') = z ⟨t.1, htF⟩ := by
        rw [Finset.sum_eq_single ⟨t.1, htF⟩ (fun t' _ hne => by simp [M_ext, hne.symm])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp [M_ext, z]
      rw [hrow_z] at hrow
      have hsum_eq : ∑ e : EdgeT, (undirSelMatrix G (F \ E) t e : ℝ) * x' e =
          (100 / 99 : ℝ) * ∑ e : EdgeT, (M_ext ⟨t.1, htF⟩ (Sum.inl e) : ℝ) * xz (Sum.inl e) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_; dsimp only [M_ext, x', x, undirSelMatrix]; ring
      simp only [Nat.cast_one] at hrow ⊢
      rw [hsum_eq]; linarith
    have hts_le := tauStarUndir_le_of_isFracCover hx'_cov
    have hkr := undir_subfamily_krivelevich_two_tauStar G (F \ E)
    have hz_sum_nn : 0 ≤ (∑ t : RowT, z t) / (M_cap : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun t _ => hz_nn t) (le_of_lt hMcap_pos)
    have hx'_sum : ∑ e : EdgeT, x' e = (100 / 99 : ℝ) * ∑ e : EdgeT, x e := by
      dsimp only [x']; rw [← Finset.mul_sum]
    rw [hx'_sum] at hts_le
    nlinarith
  -- Apply `RegularityStability.directed_cycle_removal_lemma` to the residual graph `G - C₁`!
  obtain ⟨C₁, hC₁_cov, hC₁_card⟩ := exists_min_undirTriCover G (F \ E)
  let D_rem : DATG.Core.Coverage.Digraph V :=
    { adj := fun u v => G.Adj u v ∧ s(u, v) ∉ C₁
      loopless := fun v ⟨h, _⟩ => G.loopless.irrefl v h }
  have hcyc_le : DATG.Core.RegularityStability.simpleDirCycleCount D_rem 3 ≤ 6 * E.card := by
    let S_cyc := Finset.univ.filter fun f : Fin 3 ↪ V =>
      DATG.Core.RegularityStability.IsSimpleDirCycle D_rem 3 f
    let mapT (f : Fin 3 ↪ V) (hf : f ∈ S_cyc) : UndirTri G :=
      have hcy := (Finset.mem_filter.mp hf).2
      have h01 : G.Adj (f 0) (f 1) := (hcy 0).1
      have h12 : G.Adj (f 1) (f 2) := (hcy 1).1
      have h20 : G.Adj (f 2) (f 0) := (hcy 2).1
      ⟨{f 0, f 1, f 2}, ⟨by
        rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj h01, (G.ne_of_adj h20).symm]),
          Finset.card_pair (G.ne_of_adj h12)],
        fun a ha b hb hab => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals
            first
            | exact (hab rfl).elim | exact h01 | exact h01.symm
            | exact h12 | exact h12.symm | exact h20 | exact h20.symm⟩⟩
    have hmem_E : ∀ f (hf : f ∈ S_cyc), mapT f hf ∈ E := by
      intro f hf
      by_contra hnotE
      have hcy := (Finset.mem_filter.mp hf).2
      obtain ⟨e, heC, het⟩ := hC₁_cov.2 (mapT f hf) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE⟩)
      have hte := triEdges_eq_of_verts (G.ne_of_adj (hcy 0).1) (G.ne_of_adj (hcy 2).1).symm
        (G.ne_of_adj (hcy 1).1) (rfl : (mapT f hf).1 = {f 0, f 1, f 2})
      rw [hte, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at het
      rcases het with rfl | rfl | rfl
      · exact (hcy 0).2 heC
      · exact (hcy 1).2 heC
      · exact (hcy 2).2 (by simpa [DATG.Core.RegularityStability.cycNext, Sym2.eq_swap] using heC)
    -- Every `T ∈ E` has `3` vertices, so at most `6` embeddings `Fin 3 ↪ V` map to `T`!
    have hfib : S_cyc.card = ∑ T ∈ E, (S_cyc.filter fun f => ∃ hf : f ∈ S_cyc, mapT f hf = T).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hf => ⟨mapT f hf, hmem_E f hf, hf, hf, rfl⟩, fun ⟨_, _, hf, _, _⟩ => hf⟩
      · intro T₁ _ T₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro f h1 h2
        obtain ⟨_, hf1, he1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, hf2, he2⟩ := Finset.mem_filter.mp h2
        exact hne (he1.symm.trans he2)
    have hle6 : ∀ T ∈ E, (S_cyc.filter fun f => ∃ hf : f ∈ S_cyc, mapT f hf = T).card ≤ 6 := by
      intro T _
      obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp T.2.1
      let P6 : Finset (V × V × V) := {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
      have hP6_le : P6.card ≤ 6 := by
        dsimp only [P6]
        calc _ ≤ 1 + 1 + 1 + 1 + 1 + 1 := by
              refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
              refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
              refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
              refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
              exact Finset.card_insert_le _ _
          _ = 6 := rfl
      refine (Finset.card_le_card_of_injOn (fun f : Fin 3 ↪ V => (f 0, f 1, f 2)) ?_ ?_).trans hP6_le
      · intro f hf
        obtain ⟨_, hfS, hfT⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
        have hsub : ∀ i : Fin 3, f i ∈ ({a, b, c} : Finset V) := fun i => by
          rw [← hTeq, ← hfT]; fin_cases i <;> simp [mapT]
        have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2
        have h01 : f 0 ≠ f 1 := fun h => absurd (f.injective h) (by decide)
        have h02 : f 0 ≠ f 2 := fun h => absurd (f.injective h) (by decide)
        have h12 : f 1 ≠ f 2 := fun h => absurd (f.injective h) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
        simp only [Finset.mem_coe, P6, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rcases h0 with e0 | e0 | e0 <;> rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2
        all_goals
          first | exact (h01 (e0.trans e1.symm)).elim | exact (h02 (e0.trans e2.symm)).elim
                | exact (h12 (e1.trans e2.symm)).elim | simp [e0, e1, e2]
      · intro f₁ _ f₂ _ heq
        have h0 : f₁ 0 = f₂ 0 := congrArg Prod.fst heq
        have h1 : f₁ 1 = f₂ 1 := congrArg (fun p => p.2.1) heq
        have h2 : f₁ 2 = f₂ 2 := congrArg (fun p => p.2.2) heq
        ext i; fin_cases i <;> assumption
    change S_cyc.card ≤ 6 * E.card
    rw [hfib]
    calc _ ≤ ∑ _T ∈ E, 6 := Finset.sum_le_sum hle6
      _ = 6 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hnu_le_n2 : nuUndir G F ≤ (Fintype.card V) ^ 2 := by
    obtain ⟨P, hP, hPc⟩ := exists_max_undirTriPacking G F
    rw [← hPc]
    have h3P : 3 * P.card ≤ G.edgeFinset.card := by
      calc 3 * P.card = ∑ _t ∈ P, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ P, (triEdges t).card := Finset.sum_congr rfl fun t _ => (triEdges_card t).symm
        _ = (P.biUnion triEdges).card := (Finset.card_biUnion fun t₁ h1 t₂ h2 hne => hP.2 t₁ h1 t₂ h2 hne).symm
        _ ≤ G.edgeFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun t _ => triEdges_subset_edgeFinset t)
    have hE_le : G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
      calc G.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        _ ≤ Fintype.card (V × V) := by
            have h1 := Sym2.card (α := V)
            have h2 : Fintype.card (V × V) = Fintype.card V * Fintype.card V := Fintype.card_prod V V
            rw [h1, h2, Nat.choose_two_right, Nat.add_sub_cancel]
            rcases eq_or_ne (Fintype.card V) 0 with h0 | hpos
            · simp [h0]
            · have : (Fintype.card V + 1) * Fintype.card V ≤ 2 * (Fintype.card V * Fintype.card V) := by nlinarith
              omega
        _ = (Fintype.card V) ^ 2 := by rw [Fintype.card_prod, sq]
    omega
  have hfew : (DATG.Core.RegularityStability.simpleDirCycleCount D_rem 3 : ℝ) <
      ε₀ * (Fintype.card V : ℝ) ^ 3 := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hn_gt : 24 * (10 : ℝ) ^ 34 / ε₀ < (Fintype.card V : ℝ) := by
      have h1 : (Nat.ceil (24 * (10 : ℝ) ^ 34 / ε₀) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN
      linarith [Nat.le_ceil (24 * (10 : ℝ) ^ 34 / ε₀)]
    have hmul : 24 * (10 : ℝ) ^ 34 < ε₀ * (Fintype.card V : ℝ) := by
      linarith [(div_lt_iff₀ hε₀_pos).mp hn_gt]
    have hnat : DATG.Core.RegularityStability.simpleDirCycleCount D_rem 3 ≤
        12 * 10 ^ 34 * (Fintype.card V) ^ 2 := by
      have h1 : E.card ≤ 2 * 10 ^ 34 * (Fintype.card V) ^ 2 :=
        hE_card.trans (Nat.mul_le_mul_left _ hnu_le_n2)
      omega
    have hle1 : (DATG.Core.RegularityStability.simpleDirCycleCount D_rem 3 : ℝ) ≤
        12 * (10 : ℝ) ^ 34 * (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hnat
    have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    nlinarith
  obtain ⟨D', _, hdel_le, hD'0⟩ := hrem D_rem hfew
  let DelPairs := DATG.Core.GaloisResidual.arcSet D_rem \ DATG.Core.GaloisResidual.arcSet D'
  let C₂ : Finset (Sym2 V) := DelPairs.image fun p => s(p.1, p.2)
  have hC₂_sub : C₂ ⊆ G.edgeFinset := fun e he => by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    have hDrem : D_rem.adj u v := by simpa [DATG.Core.GaloisResidual.arcSet] using (Finset.mem_sdiff.mp huv).1
    exact SimpleGraph.mem_edgeFinset.mpr hDrem.1
  have hC₂_card : C₂.card ≤ DelPairs.card := Finset.card_image_le
  have hcov_all : IsUndirTriCover G F (C₁ ∪ C₂) := by
    refine ⟨Finset.union_subset hC₁_cov.1 hC₂_sub, fun t _ => ?_⟩
    by_contra hno; push Not at hno
    obtain ⟨a, b, c, hab, hac, hbc, hteq⟩ := Finset.card_eq_three.mp t.2.1
    have hte := triEdges_eq_of_verts hab hac hbc hteq
    have hinD' : ∀ u v : V, s(u, v) ∈ triEdges t → D'.adj u v := fun u v huv => by
      have hGuv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (triEdges_subset_edgeFinset t huv)
      have hnot1 : s(u, v) ∉ C₁ := fun h => hno s(u, v) (Finset.mem_union_left _ h) huv
      have hnot2 : s(u, v) ∉ C₂ := fun h => hno s(u, v) (Finset.mem_union_right _ h) huv
      by_contra hnotD'
      exact hnot2 (Finset.mem_image.mpr ⟨(u, v), Finset.mem_sdiff.mpr
        ⟨by simp [DATG.Core.GaloisResidual.arcSet, D_rem, hGuv, hnot1],
         by simp [DATG.Core.GaloisResidual.arcSet, hnotD']⟩, rfl⟩)
    let f : Fin 3 → V := ![a, b, c]
    have hf_inj : Function.Injective f := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals
        first
        | exact (hab hij).elim | exact (hab hij.symm).elim
        | exact (hac hij).elim | exact (hac hij.symm).elim
        | exact (hbc hij).elim | exact (hbc hij.symm).elim
    have hf_cyc : DATG.Core.RegularityStability.IsSimpleDirCycle D' 3 ⟨f, hf_inj⟩ := by
      intro i; fin_cases i
      · exact hinD' a b (by rw [hte]; simp)
      · exact hinD' b c (by rw [hte]; simp)
      · exact hinD' c a (by rw [hte, Sym2.eq_swap]; simp)
    have hpos : 0 < DATG.Core.RegularityStability.simpleDirCycleCount D' 3 :=
      Finset.card_pos.mpr ⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_cyc⟩⟩
    omega
  have htau_le : (tauUndir G F : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) := by
    have hnat : tauUndir G F ≤ C₁.card + C₂.card :=
      (tauUndir_le_card hcov_all).trans (Finset.card_union_le C₁ C₂)
    exact_mod_cast hnat
  have hC₂_R : (C₂.card : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2 :=
    (by exact_mod_cast hC₂_card : (C₂.card : ℝ) ≤ (DelPairs.card : ℝ)).trans hdel_le
  rw [hC₁_card] at htau_le
  linarith

/-- Corollary of `dense_undir_tuza_fortyOne_twentieths`: for every `η ≥ 1 / 100`, every
sufficiently large finite simple graph `G` satisfies `τ(G) ≤ 2 ν(G) + η |V|²`. -/
theorem dense_undir_tuza_two_of_eta_ge {η : ℝ} (hη : (1 / 100 : ℝ) ≤ η) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      (tauUndir G (allUndirTris G) : ℝ) ≤
        2 * (nuUndir G (allUndirTris G) : ℝ) + η * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := dense_undir_tuza_fortyOne_twentieths (η := (1 / 600 : ℝ)) (by norm_num)
  refine ⟨N, fun V _ _ G hcard => ?_⟩
  have h1 := hN V G hcard
  have hnu_le : (nuUndir G (allUndirTris G) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 6 := by
    obtain ⟨P, hP, hPc⟩ := exists_max_undirTriPacking G (allUndirTris G)
    have h3P : 3 * P.card ≤ G.edgeFinset.card := by
      calc 3 * P.card = ∑ _t ∈ P, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ P, (triEdges t).card := Finset.sum_congr rfl fun t _ => (triEdges_card t).symm
        _ = (P.biUnion triEdges).card := (Finset.card_biUnion fun t₁ h1 t₂ h2 hne => hP.2 t₁ h1 t₂ h2 hne).symm
        _ ≤ G.edgeFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun t _ => triEdges_subset_edgeFinset t)
    have h2E : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hdeg_le : ∀ v : V, G.degree v ≤ Fintype.card V := fun v => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _
      calc 2 * G.edgeFinset.card = ∑ v : V, G.degree v := hhand.symm
        _ ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum fun v _ => hdeg_le v
        _ = Fintype.card V * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h6nu : 6 * nuUndir G (allUndirTris G) ≤ (Fintype.card V) ^ 2 := by
      rw [← hPc, sq]; omega
    have h6R : 6 * (nuUndir G (allUndirTris G) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h6nu
    linarith
  have hn2_nn : 0 ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
  nlinarith

end TheoremOneFourIntegralityGap

end DATG.Targets.Tuza.UndirectedCapThreeAndRounding
