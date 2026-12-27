/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DirectedTreewidth
import DATG.Core.TotalUnimodularity
import DATG.Core.DPCG
import DATG.Targets.Tuza
import DATG.Targets.NL.PartialFourTreesCert

/-!
# DATG.Targets.NL.PartialFourTrees — Paper 1 Fractional Dichromatic & Triangle-Transversal Closures

Lean 4.35 kernel certification of Paper 1's theorems specializing `DATG.Core.DirectedTreewidth`,
`DATG.Core.HoleRotation`, `DATG.Core.DPCG`, `DATG.Core.TotalUnimodularity`, and
`DATG.Targets.Tuza` (`0` warnings, zero proof holes, pure-kernel verification, axioms strictly in
`[propext, Classical.choice, Quot.sound]`):

1. **Partial `2`-Trees:** `partialTwoTree_vecChiF_le_three_halves` (`vecChiF ≤ 3/2`, marginal `2/3`).
2. **`3`-Apex Partial `2`-Trees:** `cyclic_threeApex_partialTwoTree_39_16` (`39/16`),
   `cyclic_threeApex_indepF_7_3` (`7/3`), `transitive_threeApex_indepF_349_146` (`349/146`), and
   `all_threeApex_indepF_39_16` (all `3`-apex orientations with independent `F`, `39/16`).
3. **Partial `4`-Trees:** `partialFourTree_seven_three_dicoloring` and
   `partialFourTree_vecChiF_le_seven_thirds` (all oriented partial `4`-trees possess a
   `(7, 3)`-dicoloring, hence `vecChiF ≤ 7/3`).
4. **Small Triangle Packing & `2`-Vertex Hitting:** `planar_nu_le_two_7_3` (`7/3`) and
   `twoVertex_triHit_29_12` (`29/12`) via `PlanarTriangleSystem.weighted_minimax` + Li–Mohar.
5. **Global Stability, `MAD ≤ 5`, & `4`-Color No-Bichromatic-`C₄`:** `borodin_tenPair_finite_gap`
   (`2/5 + 1/(10*(2^n - 1))`), `mad_le_five_42_17` (`42/17`), and `fourCol_noBichromC4_12_5` (`12/5`).
6. **Shared-Arc Tuza Gluing:** `sharedArc_tuza_gluing` preserving any uniform `τ ≤ α * ν` ratio
   for unit demands across a shared arc.
-/

namespace DATG.Targets.NL.PartialFourTrees

open DATG.Core.HoleRotation
open DATG.Core.DirectedTreewidth
open DATG.Core.TotalUnimodularity
open DATG.Core.DPCG
open DATG.Targets.Tuza
open DATG.Targets.NL.PartialFourTreesCert
open scoped BigOperators Classical

variable {V : Type*}

/-! ## Section 1: Oriented Partial `2`-Trees (`vecChiF ≤ 3 / 2`) -/

section PartialTwoTrees

/-- **Oriented Partial `2`-Tree Fractional Dichromatic Bound (`vecChiF ≤ 3 / 2`):**
Every orientation of a partial `2`-tree admits a random induced DAG with marginal `2 / 3` at every
vertex, and hence `HasFracAcyclicCover D (3 / 2)`. -/
theorem partialTwoTree_vecChiF_le_three_halves [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (h2 : IsPartialKTree (digraphUnderlying D) 2) :
    HasRandomDAG D (2 / 3) ∧ D.HasFracAcyclicCover (3 / 2) :=
  partialTwoTree_randomDAG_two_thirds hOr h2

end PartialTwoTrees

/-! ## Section 2: `3`-Apex Partial `2`-Trees (`39/16`, `7/3`, `349/146`) -/

section ThreeApexPartialTwoTrees

/-- Convex mixture helper: combining finitely many random-DAG distributions `μ i` with weights
`α i ≥ 0` (`∑ α i ≤ θ`, `θ > 0`) covering every vertex to total weight `≥ 1` certifies both
`HasRandomDAG D (1 / θ)` and `D.HasFracAcyclicCover θ`. -/
private lemma hasFracAcyclicCover_of_dag_mix [Fintype V] [DecidableEq V]
    {D : Digraph V} {m : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (α : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin m, α i ≤ θ)
    (μ : Fin m → Finset V → ℝ)
    (hμ_nn : ∀ i S, 0 ≤ μ i S)
    (hμ_acyc : ∀ i S, 0 < μ i S → D.IsAcyclic S)
    (hμ_sum : ∀ i, ∑ S : Finset V, μ i S = 1)
    (hcov : ∀ v : V, 1 ≤ ∑ i : Fin m, α i * ∑ S : Finset V, if v ∈ S then μ i S else 0) :
    HasRandomDAG D (1 / θ) ∧ D.HasFracAcyclicCover θ := by
  let x : Finset V → ℝ := fun S => ∑ i : Fin m, α i * μ i S
  have hx_nn : ∀ S, 0 ≤ x S := fun S =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hα_nn i) (hμ_nn i S)
  have hx_acyc : ∀ S, 0 < x S → D.IsAcyclic S := by
    intro S hpos
    by_contra hnot
    have h0 : x S = 0 := Finset.sum_eq_zero fun i _ => by
      have hμ0 : μ i S = 0 := by
        by_contra hne
        exact hnot (hμ_acyc i S (lt_of_le_of_ne (hμ_nn i S) (Ne.symm hne)))
      simp [hμ0]
    linarith
  have hx_sum : ∑ S : Finset V, x S ≤ θ := by
    calc ∑ S : Finset V, ∑ i : Fin m, α i * μ i S
        = ∑ i : Fin m, ∑ S : Finset V, α i * μ i S := Finset.sum_comm
      _ = ∑ i : Fin m, α i * ∑ S : Finset V, μ i S :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = ∑ i : Fin m, α i := Finset.sum_congr rfl fun i _ => by rw [hμ_sum i, mul_one]
      _ ≤ θ := hα_sum
  have hx_cov : ∀ v : V, 1 ≤ ∑ S : Finset V, if v ∈ S then x S else 0 := by
    intro v
    have hrew : ∑ S : Finset V, (if v ∈ S then x S else 0) =
        ∑ i : Fin m, α i * ∑ S : Finset V, if v ∈ S then μ i S else 0 := by
      have h1 : ∀ S : Finset V, (if v ∈ S then x S else 0) =
          ∑ i : Fin m, α i * (if v ∈ S then μ i S else 0) := by
        intro S; by_cases hv : v ∈ S <;> simp [hv, x]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    rw [hrew]
    exact hcov v
  have hfrac : D.HasFracAcyclicCover θ := by
    refine ⟨hθ, x, hx_nn, hx_acyc, hx_sum, fun v => ?_⟩
    rw [Finset.sum_filter]
    convert hx_cov v using 1
    refine Finset.sum_congr rfl fun S _ => by by_cases h : v ∈ S <;> simp [h]
  exact ⟨hasRandomDAG_of_hasFracAcyclicCover hfrac, hfrac⟩

private lemma isPartialKTree_induce_congr [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {s₁ s₂ : Set V} [hF1 : Fintype s₁] [hF2 : Fintype s₂]
    (h : ∀ v, v ∈ s₁ ↔ v ∈ s₂) (hG : IsPartialKTree (G.induce s₁) k) :
    IsPartialKTree (G.induce s₂) k := by
  have heq : s₁ = s₂ := Set.ext h
  subst heq
  have hFi : hF1 = hF2 := Subsingleton.elim hF1 hF2
  subst hFi; exact hG

/-- Gap-feasibility predicate for an outside vertex `v` in slot `g : Fin (k + 1)` relative to
topologically ordered apices `L : Fin k → V`: every earlier apex has no arc from `v` to it, and
every later apex has no arc from it to `v`. -/
def FitsGap (D : Digraph V) {k : ℕ} (L : Fin k → V) (v : V) (g : Fin (k + 1)) : Prop :=
  (∀ i : Fin k, i.val < g.val → ¬ D.adj v (L i)) ∧
  (∀ i : Fin k, g.val ≤ i.val → ¬ D.adj (L i) v)

/-- **Ordered-Apex Multi-Gap Random DAG Distribution:**
Given topologically ordered distinct apices `L : Fin k → V`, a disjoint core `C` inducing a partial
`2`-tree, and gap probabilities `p : Fin (k + 1) → ℝ` satisfying the partial `2`-tree multi-label
inequalities, produces a probability distribution on acyclic subsets of `D` including every `L i`
with probability `1` and every `v ∈ C` with probability at least `p g` for every gap `g` that `v`
fits. -/
private lemma orderedApex_gap_dist [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    {k : ℕ} (L : Fin k → V) (hLinj : Function.Injective L)
    (hL_topo : ∀ i j : Fin k, i < j → ¬ D.adj (L j) (L i))
    (C : Finset V) (hdisj : Disjoint C (Finset.univ.image L))
    (hC2 : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ∈ C}) 2)
    (p : Fin (k + 1) → ℝ)
    (hp_nn : ∀ g, 0 ≤ p g)
    (h3 : ∀ g₁ g₂ g₃, g₁ ≠ g₂ → g₂ ≠ g₃ → g₁ ≠ g₃ → p g₁ + p g₂ + p g₃ ≤ 1)
    (h2 : ∀ g₁ g₂, g₁ ≠ g₂ → 3 * p g₁ / 2 + p g₂ ≤ 1)
    (h1 : ∀ g, 3 * p g / 2 ≤ 1) :
    ∃ μ : Finset V → ℝ,
      (∀ S, 0 ≤ μ S) ∧
      (∀ S, 0 < μ S → D.IsAcyclic S) ∧
      (∑ S : Finset V, μ S = 1) ∧
      (∀ i : Fin k, ∑ S : Finset V, (if L i ∈ S then μ S else 0) = 1) ∧
      (∀ v ∈ C, ∀ g : Fin (k + 1), FitsGap D L v g →
        p g ≤ ∑ S : Finset V, if v ∈ S then μ S else 0) := by
  let Vc := {v : V // v ∈ C}
  let Gc : SimpleGraph Vc := (digraphUnderlying D).induce {v : V | v ∈ C}
  let Dc : Digraph Vc := ⟨fun a b => D.adj a.1 b.1, fun a h => D.loopless a.1 h⟩
  have hDc_or : Dc.IsOriented := fun a b h1 h2 => hOr a.1 b.1 h1 h2
  have hDc_le : digraphUnderlying Dc ≤ Gc := fun a b h => h
  -- For each `v ∈ C`, pick a feasible gap maximizing `p g`, or `none` if none fits.
  let fitSet (v : V) : Finset (Fin (k + 1)) := Finset.univ.filter (fun g => FitsGap D L v g)
  let lab : Vc → Option (Fin (k + 1)) := fun v =>
    if h : (fitSet v.1).Nonempty then
      some ((Finset.exists_max_image (fitSet v.1) p h).choose)
    else none
  have hlab_fit : ∀ (v : Vc) (g : Fin (k + 1)), lab v = some g → FitsGap D L v.1 g := by
    intro v g hg
    dsimp only [lab] at hg
    split_ifs at hg with hne
    have hspec := (Finset.exists_max_image (fitSet v.1) p hne).choose_spec
    have heq : (Finset.exists_max_image (fitSet v.1) p hne).choose = g := Option.some.inj hg
    rw [← heq]
    exact (Finset.mem_filter.mp hspec.1).2
  let pOpt : Option (Fin (k + 1)) → ℝ
    | none => 0
    | some g => p g
  have hlab_ge : ∀ (v : Vc) (g : Fin (k + 1)), FitsGap D L v.1 g → p g ≤ pOpt (lab v) := by
    intro v g hfg
    have hmem : g ∈ fitSet v.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfg⟩
    have hne : (fitSet v.1).Nonempty := ⟨g, hmem⟩
    dsimp only [lab]
    simp only [hne, ↓reduceDIte, pOpt]
    exact (Finset.exists_max_image (fitSet v.1) p hne).choose_spec.2 g hmem
  have hpOpt_nn : ∀ o, 0 ≤ pOpt o := fun o => by cases o <;> [exact le_rfl; exact hp_nn _]
  have hpOpt_1 : ∀ o, 3 * pOpt o / 2 ≤ 1 := fun o => by cases o <;> [norm_num [pOpt]; exact h1 _]
  have hpOpt_2 : ∀ o₁ o₂, o₁ ≠ o₂ → 3 * pOpt o₁ / 2 + pOpt o₂ ≤ 1 := by
    intro o₁ o₂ hne
    cases o₁ with
    | none => cases o₂ with
      | none => exact False.elim (hne rfl)
      | some g₂ => simp only [pOpt]; linarith [hp_nn g₂, h1 g₂]
    | some g₁ => cases o₂ with
      | none => simp only [pOpt]; linarith [h1 g₁]
      | some g₂ => exact h2 g₁ g₂ (fun h => hne (congrArg some h))
  have hpOpt_3 : ∀ o₁ o₂ o₃, o₁ ≠ o₂ → o₂ ≠ o₃ → o₁ ≠ o₃ → pOpt o₁ + pOpt o₂ + pOpt o₃ ≤ 1 := by
    intro o₁ o₂ o₃ h12 h23 h13
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact False.elim (h12 rfl)
      | some g₂ => cases o₃ with
        | none => exact False.elim (h13 rfl)
        | some g₃ =>
          simp only [pOpt, zero_add]
          have hne' : g₂ ≠ g₃ := fun h => h23 (congrArg some h)
          linarith [hp_nn g₂, h2 g₂ g₃ hne']
    | some g₁ =>
      cases o₂ with
      | none => cases o₃ with
        | none => exact False.elim (h23 rfl)
        | some g₃ =>
          simp only [pOpt, add_zero]
          have hne' : g₁ ≠ g₃ := fun h => h13 (congrArg some h)
          linarith [hp_nn g₁, h2 g₁ g₃ hne']
      | some g₂ => cases o₃ with
        | none =>
          simp only [pOpt, add_zero]
          have hne' : g₁ ≠ g₂ := fun h => h12 (congrArg some h)
          linarith [hp_nn g₁, h2 g₁ g₂ hne']
        | some g₃ =>
          exact h3 g₁ g₂ g₃ (fun h => h12 (congrArg some h))
            (fun h => h23 (congrArg some h)) (fun h => h13 (congrArg some h))
  obtain ⟨μc, hμc_nn, hμc_supp, hμc_sum, hμc_marg⟩ :=
    partialTwoTree_multilabel_forest_law hC2 lab pOpt hpOpt_nn hpOpt_3 hpOpt_2 hpOpt_1
  let Sap : Finset V := Finset.univ.image L
  let lift (S : Finset Vc) : Finset V := S.image Subtype.val ∪ Sap
  have hlift_inj : Function.Injective lift := by
    intro S₁ S₂ h
    ext ⟨v, hvC⟩
    have hv_not_Sap : v ∉ Sap := Finset.disjoint_left.mp hdisj hvC
    have hmem : v ∈ lift S₁ ↔ v ∈ lift S₂ := by rw [h]
    simp only [lift, Finset.mem_union, Finset.mem_image, hv_not_Sap, or_false] at hmem
    constructor
    · intro h1; rcases hmem.mp ⟨⟨v, hvC⟩, h1, rfl⟩ with ⟨⟨w, hw⟩, h2, hEq⟩
      have : (⟨v, hvC⟩ : Vc) = ⟨w, hw⟩ := Subtype.ext hEq.symm
      rwa [this]
    · intro h2; rcases hmem.mpr ⟨⟨v, hvC⟩, h2, rfl⟩ with ⟨⟨w, hw⟩, h1, hEq⟩
      have : (⟨v, hvC⟩ : Vc) = ⟨w, hw⟩ := Subtype.ext hEq.symm
      rwa [this]
  let μ : Finset V → ℝ := fun T =>
    ∑ S : Finset Vc, if lift S = T then μc S else 0
  have hsum_push : ∀ f : Finset V → ℝ, ∑ T : Finset V, f T * μ T = ∑ S : Finset Vc, f (lift S) * μc S := by
    intro f
    simp_rw [μ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_eq_single (lift S) (fun T _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro T; exact Finset.sum_nonneg fun S _ => by split_ifs; exact hμc_nn S; exact le_rfl
  · intro T hpos
    have hex : ∃ S : Finset Vc, lift S = T ∧ 0 < μc S := by
      by_contra hall
      push Not at hall
      have h0 : μ T = 0 := Finset.sum_eq_zero fun S _ => by
        split_ifs with hEq
        · exact le_antisymm (hall S hEq) (hμc_nn S)
        · rfl
      linarith
    obtain ⟨S, rfl, hSpos⟩ := hex
    obtain ⟨hS_acyc, hS_lab, hS_ppos⟩ := hμc_supp S hSpos
    have hDc_acyc : Dc.IsAcyclic S := hS_acyc Dc hDc_or hDc_le
    -- Define rank: `2 * i + 1` on `L i`, `2 * g` on `v ∈ C` with `lab v = some g`.
    let rk : V → ℕ := fun v =>
      if hL : ∃ i : Fin k, L i = v then 2 * hL.choose.val + 1
      else if hC : v ∈ C then
        match lab ⟨v, hC⟩ with
        | none => 0
        | some g => 2 * g.val
      else 0
    have hrk_L : ∀ i : Fin k, rk (L i) = 2 * i.val + 1 := by
      intro i
      have hexL : ∃ j : Fin k, L j = L i := ⟨i, rfl⟩
      dsimp only [rk]
      simp only [hexL, ↓reduceDIte]
      have hEq : hexL.choose = i := hLinj hexL.choose_spec
      rw [hEq]
    have hrk_C : ∀ (u : Vc), u ∈ S → ∃ g : Fin (k + 1), lab u = some g ∧ rk u.1 = 2 * g.val := by
      intro u huS
      have hppos := hS_ppos u huS
      cases hlu : lab u with
      | none => simp [pOpt, hlu] at hppos
      | some g =>
        refine ⟨g, rfl, ?_⟩
        have hnotL : ¬ ∃ i : Fin k, L i = u.1 := by
          rintro ⟨i, hi⟩
          exact Finset.disjoint_left.mp hdisj u.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        dsimp only [rk]
        simp only [hnotL, ↓reduceDIte, u.2]
        rw [show (⟨u.1, u.2⟩ : Vc) = u from rfl, hlu]
    refine isAcyclic_of_rank_monotone rk ?_ ?_
    · intro u hu v hv huv
      rcases Finset.mem_union.mp hu with huS | huAp <;>
      rcases Finset.mem_union.mp hv with hvS | hvAp
      · rcases Finset.mem_image.mp huS with ⟨u', hu'S, rfl⟩
        rcases Finset.mem_image.mp hvS with ⟨v', hv'S, rfl⟩
        obtain ⟨gu, hgu, hrku⟩ := hrk_C u' hu'S
        obtain ⟨gv, hgv, hrkv⟩ := hrk_C v' hv'S
        have hadjG : Gc.Adj u' v' := Or.inl huv
        have hleq : lab u' = lab v' := hS_lab u' hu'S v' hv'S hadjG
        rw [hgu, hgv] at hleq
        have : gu = gv := Option.some.inj hleq
        rw [hrku, hrkv, this]
      · rcases Finset.mem_image.mp huS with ⟨u', hu'S, rfl⟩
        rcases Finset.mem_image.mp hvAp with ⟨j, _, rfl⟩
        obtain ⟨gu, hgu, hrku⟩ := hrk_C u' hu'S
        have hfit := hlab_fit u' gu hgu
        have hge : gu.val ≤ j.val := by
          by_contra hlt
          exact hfit.1 j (Nat.lt_of_not_le hlt) huv
        rw [hrku, hrk_L j]; omega
      · rcases Finset.mem_image.mp huAp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hvS with ⟨v', hv'S, rfl⟩
        obtain ⟨gv, hgv, hrkv⟩ := hrk_C v' hv'S
        have hfit := hlab_fit v' gv hgv
        have hlt : i.val < gv.val := by
          by_contra hge
          exact hfit.2 i (Nat.le_of_not_lt hge) huv
        rw [hrk_L i, hrkv]; omega
      · rcases Finset.mem_image.mp huAp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hvAp with ⟨j, _, rfl⟩
        have hne : i ≠ j := fun h => D.loopless (L i) (h ▸ huv)
        have hlt : i < j := by
          rcases lt_or_gt_of_ne hne with h | h
          · exact h
          · exact False.elim (hL_topo j i h huv)
        rw [hrk_L i, hrk_L j]; omega
    · intro r
      -- Each rank fiber is either a singleton (odd `r`) or contained in `S.image Subtype.val` (even `r`).
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · -- Even rank: fiber lies inside `S.image Subtype.val`, which is acyclic via `hDc_acyc`.
        have hsub : (lift S).filter (fun v => rk v = t + t) ⊆ S.image Subtype.val := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvL, hrkv⟩
          rcases Finset.mem_union.mp hvL with hvS | hvAp
          · exact hvS
          · rcases Finset.mem_image.mp hvAp with ⟨i, _, rfl⟩
            rw [hrk_L i] at hrkv; omega
        refine Digraph.IsAcyclic.mono hsub ?_
        intro v hv_cyc
        have hv_mem : v ∈ S.image Subtype.val := by
          cases hv_cyc with
          | single h => exact h.1
          | tail _ h => exact h.2.1
        rcases Finset.mem_image.mp hv_mem with ⟨v', hv'S, rfl⟩
        have hpull : ∀ {a b : V}, Relation.TransGen (D.stepIn (S.image Subtype.val)) a b →
            ∀ (a' b' : Vc), a'.1 = a → b'.1 = b → Relation.TransGen (Dc.stepIn S) a' b' := by
          intro a b htr
          induction htr with
          | single hab =>
            intro a' b' ha hb
            rcases Finset.mem_image.mp hab.1 with ⟨a'', ha''S, ha''⟩
            rcases Finset.mem_image.mp hab.2.1 with ⟨b'', hb''S, hb''⟩
            have haEq : a' = a'' := Subtype.ext (ha.trans ha''.symm)
            have hbEq : b' = b'' := Subtype.ext (hb.trans hb''.symm)
            rw [haEq, hbEq]
            exact Relation.TransGen.single ⟨ha''S, hb''S, by simpa [Dc, ha'', hb''] using hab.2.2⟩
          | @tail b c _ hbc ih =>
            intro a' c' ha hc
            rcases Finset.mem_image.mp hbc.1 with ⟨b', hb'S, hb'⟩
            rcases Finset.mem_image.mp hbc.2.1 with ⟨c'', hc''S, hc''⟩
            have hcEq : c' = c'' := Subtype.ext (hc.trans hc''.symm)
            rw [hcEq]
            exact Relation.TransGen.tail (ih a' b' ha hb')
              ⟨hb'S, hc''S, by simpa [Dc, hb', hc''] using hbc.2.2⟩
        exact hDc_acyc v' (hpull hv_cyc v' v' rfl rfl)
      · -- Odd rank `2 * t + 1`: at most one vertex (`L ⟨t, _⟩`), hence acyclic!
        intro v hv_cyc
        have huniq : ∀ x ∈ (lift S).filter (fun z => rk z = 2 * t + 1),
            ∀ y ∈ (lift S).filter (fun z => rk z = 2 * t + 1), x = y := by
          intro x hx y hy
          rcases Finset.mem_filter.mp hx with ⟨hxL, hrx⟩
          rcases Finset.mem_filter.mp hy with ⟨hyL, hry⟩
          have hget : ∀ z ∈ lift S, rk z = 2 * t + 1 → ∃ i : Fin k, L i = z ∧ i.val = t := by
            intro z hzL hrz
            rcases Finset.mem_union.mp hzL with hzS | hzAp
            · rcases Finset.mem_image.mp hzS with ⟨z', hz'S, rfl⟩
              obtain ⟨g, _, hrk⟩ := hrk_C z' hz'S
              omega
            · rcases Finset.mem_image.mp hzAp with ⟨i, _, rfl⟩
              rw [hrk_L i] at hrz
              exact ⟨i, rfl, by omega⟩
          obtain ⟨ix, rfl, hix⟩ := hget x hxL hrx
          obtain ⟨iy, rfl, hiy⟩ := hget y hyL hry
          exact congrArg L (Fin.ext (hix.trans hiy.symm))
        cases hv_cyc with
        | single h => exact D.loopless v h.2.2
        | tail _ h =>
          have heq := huniq _ h.1 _ h.2.1
          rw [heq] at h
          exact D.loopless v h.2.2
  · have h := hsum_push (fun _ => 1)
    rw [← hμc_sum]
    simpa using h
  · intro i
    have h := hsum_push (fun T => if L i ∈ T then 1 else 0)
    have hlhs : ∑ T : Finset V, (if L i ∈ T then (1 : ℝ) else 0) * μ T =
        ∑ T : Finset V, if L i ∈ T then μ T else 0 :=
      Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
    have hrhs : ∑ S : Finset Vc, (if L i ∈ lift S then (1 : ℝ) else 0) * μc S = 1 := by
      have hmem : ∀ S : Finset Vc, L i ∈ lift S := fun S =>
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have h1 : ∑ S : Finset Vc, (if L i ∈ lift S then (1 : ℝ) else 0) * μc S =
          ∑ S : Finset Vc, μc S := Finset.sum_congr rfl fun S _ => by simp [hmem S]
      exact h1.trans (by convert hμc_sum)
    linarith
  · intro v hvC g hfg
    have h := hsum_push (fun T => if v ∈ T then 1 else 0)
    have hlhs : ∑ T : Finset V, (if v ∈ T then (1 : ℝ) else 0) * μ T =
        ∑ T : Finset V, if v ∈ T then μ T else 0 :=
      Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
    have hv_not_Sap : v ∉ Sap := Finset.disjoint_left.mp hdisj hvC
    have hrhs : ∑ S : Finset Vc, (if v ∈ lift S then (1 : ℝ) else 0) * μc S =
        pOpt (lab ⟨v, hvC⟩) := by
      have hiff : ∀ S : Finset Vc, v ∈ lift S ↔ (⟨v, hvC⟩ : Vc) ∈ S := by
        intro S
        simp only [lift, Finset.mem_union, Finset.mem_image, hv_not_Sap, or_false]
        exact ⟨fun ⟨w, hwS, hwEq⟩ => (Subtype.ext hwEq.symm : (⟨v, hvC⟩ : Vc) = w) ▸ hwS,
               fun hS => ⟨⟨v, hvC⟩, hS, rfl⟩⟩
      calc ∑ S : Finset Vc, (if v ∈ lift S then (1 : ℝ) else 0) * μc S
          = ∑ S : Finset Vc, if (⟨v, hvC⟩ : Vc) ∈ S then μc S else 0 :=
            Finset.sum_congr rfl fun S _ => by by_cases hv' : (⟨v, hvC⟩ : Vc) ∈ S <;> simp [hiff S, hv']
        _ = pOpt (lab ⟨v, hvC⟩) := hμc_marg ⟨v, hvC⟩
    have hge := hlab_ge ⟨v, hvC⟩ g hfg
    linarith

/-- **Independent-`F` Deterministic Repair Distribution:**
Given topologically ordered distinct apices `L : Fin k → V` and a disjoint independent set `F`, the
deterministic point mass on `image L ∪ {v ∈ F | ∃ g, FitsGap D L v g}` is supported on a single
acyclic set covering every `L i` and every compatible vertex of `F` with probability `1`. -/
private lemma orderedApex_indepF_dist [Fintype V] [DecidableEq V]
    {D : Digraph V} (_hOr : D.IsOriented)
    {k : ℕ} (L : Fin k → V) (hLinj : Function.Injective L)
    (hL_topo : ∀ i j : Fin k, i < j → ¬ D.adj (L j) (L i))
    (F : Finset V) (hdisj : Disjoint F (Finset.univ.image L))
    (hFindep : ∀ u ∈ F, ∀ v ∈ F, ¬ D.undirAdj u v) :
    ∃ μ : Finset V → ℝ,
      (∀ S, 0 ≤ μ S) ∧
      (∀ S, 0 < μ S → D.IsAcyclic S) ∧
      (∑ S : Finset V, μ S = 1) ∧
      (∀ i : Fin k, ∑ S : Finset V, (if L i ∈ S then μ S else 0) = 1) ∧
      (∀ v ∈ F, (∃ g : Fin (k + 1), FitsGap D L v g) →
        ∑ S : Finset V, (if v ∈ S then μ S else 0) = 1) := by
  let Sap : Finset V := Finset.univ.image L
  let Ffit : Finset V := F.filter (fun v => ∃ g : Fin (k + 1), FitsGap D L v g)
  let W : Finset V := Ffit ∪ Sap
  let μ : Finset V → ℝ := fun S => if S = W then 1 else 0
  have hW_acyc : D.IsAcyclic W := by
    let rk : V → ℕ := fun v =>
      if hL : ∃ i : Fin k, L i = v then 2 * hL.choose.val + 1
      else if hF : ∃ g : Fin (k + 1), FitsGap D L v g then 2 * hF.choose.val
      else 0
    have hrk_L : ∀ i : Fin k, rk (L i) = 2 * i.val + 1 := by
      intro i
      have hexL : ∃ j : Fin k, L j = L i := ⟨i, rfl⟩
      dsimp only [rk]
      simp only [hexL, ↓reduceDIte]
      rw [hLinj hexL.choose_spec]
    have hrk_F : ∀ v ∈ Ffit, ∃ g : Fin (k + 1), FitsGap D L v g ∧ rk v = 2 * g.val := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvF, hfit⟩
      have hnotL : ¬ ∃ i : Fin k, L i = v := by
        rintro ⟨i, hi⟩
        exact Finset.disjoint_left.mp hdisj hvF (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      refine ⟨hfit.choose, hfit.choose_spec, ?_⟩
      dsimp only [rk]
      simp only [hnotL, ↓reduceDIte, hfit]
    refine isAcyclic_of_rank_monotone rk ?_ ?_
    · intro u hu v hv huv
      rcases Finset.mem_union.mp hu with huF | huAp <;>
      rcases Finset.mem_union.mp hv with hvF | hvAp
      · exact False.elim (hFindep u (Finset.mem_filter.mp huF).1 v (Finset.mem_filter.mp hvF).1 (Or.inl huv))
      · rcases Finset.mem_image.mp hvAp with ⟨j, _, rfl⟩
        obtain ⟨gu, hgu, hrku⟩ := hrk_F u huF
        have hge : gu.val ≤ j.val := by
          by_contra hlt; exact hgu.1 j (Nat.lt_of_not_le hlt) huv
        rw [hrku, hrk_L j]; omega
      · rcases Finset.mem_image.mp huAp with ⟨i, _, rfl⟩
        obtain ⟨gv, hgv, hrkv⟩ := hrk_F v hvF
        have hlt : i.val < gv.val := by
          by_contra hge; exact hgv.2 i (Nat.le_of_not_lt hge) huv
        rw [hrk_L i, hrkv]; omega
      · rcases Finset.mem_image.mp huAp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hvAp with ⟨j, _, rfl⟩
        have hne : i ≠ j := fun h => D.loopless (L i) (h ▸ huv)
        have hlt : i < j := (lt_or_gt_of_ne hne).resolve_right (fun h => hL_topo j i h huv)
        rw [hrk_L i, hrk_L j]; omega
    · intro r
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · -- Even rank: subset of `Ffit ⊆ F`, which is independent, hence acyclic!
        intro v hv_cyc
        have hmemF : ∀ z ∈ W.filter (fun z => rk z = t + t), z ∈ F := by
          intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzW, hrz⟩
          rcases Finset.mem_union.mp hzW with hzF | hzAp
          · exact (Finset.mem_filter.mp hzF).1
          · rcases Finset.mem_image.mp hzAp with ⟨i, _, rfl⟩
            rw [hrk_L i] at hrz; omega
        cases hv_cyc with
        | single h => exact hFindep _ (hmemF _ h.1) _ (hmemF _ h.2.1) (Or.inl h.2.2)
        | tail _ h => exact hFindep _ (hmemF _ h.1) _ (hmemF _ h.2.1) (Or.inl h.2.2)
      · -- Odd rank: at most one vertex, hence acyclic!
        intro v hv_cyc
        have huniq : ∀ x ∈ W.filter (fun z => rk z = 2 * t + 1),
            ∀ y ∈ W.filter (fun z => rk z = 2 * t + 1), x = y := by
          intro x hx y hy
          have hget : ∀ z ∈ W.filter (fun z => rk z = 2 * t + 1), ∃ i : Fin k, L i = z ∧ i.val = t := by
            intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzW, hrz⟩
            rcases Finset.mem_union.mp hzW with hzF | hzAp
            · obtain ⟨g, _, hrk⟩ := hrk_F z hzF; omega
            · rcases Finset.mem_image.mp hzAp with ⟨i, _, rfl⟩
              rw [hrk_L i] at hrz; exact ⟨i, rfl, by omega⟩
          obtain ⟨ix, rfl, hix⟩ := hget x hx
          obtain ⟨iy, rfl, hiy⟩ := hget y hy
          exact congrArg L (Fin.ext (hix.trans hiy.symm))
        cases hv_cyc with
        | single h => exact D.loopless v h.2.2
        | tail _ h => rw [huniq _ h.1 _ h.2.1] at h; exact D.loopless v h.2.2
  refine ⟨μ, fun S => by dsimp only [μ]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_⟩
  · intro S hpos; dsimp only [μ] at hpos; split_ifs at hpos with hEq
    · exact hEq ▸ hW_acyc
    · linarith
  · simp [μ]
  · intro i
    have hiW : L i ∈ W := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [Finset.sum_eq_single W (fun S _ hne => by simp [μ, hne]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [μ, hiW]
  · intro v hvF hfit
    have hvW : v ∈ W := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvF, hfit⟩)
    rw [Finset.sum_eq_single W (fun S _ hne => by simp [μ, hne]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [μ, hvW]

/-- Full-contact set of a triple `S = {a, b, c}`: outside vertices adjacent to all three apices. -/
noncomputable def fullContact [Fintype V] [DecidableEq V] (D : Digraph V) (a b c : V) : Finset V :=
  Finset.univ.filter (fun v => v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
    D.undirAdj v a ∧ D.undirAdj v b ∧ D.undirAdj v c)

/-- Sign encoding of the arc relation between apex `x` and core vertex `v`:
`0` = nonadjacent, `1` = `x → v`, `2` = `v → x`. -/
private noncomputable def arcSign (D : Digraph V) (x v : V) : Fin 3 :=
  if D.adj x v then 1 else if D.adj v x then 2 else 0

private lemma arcSign_ne_two {D : Digraph V} (hOr : D.IsOriented) {x v : V}
    (h : arcSign D x v ≠ 2) : ¬ D.adj v x := by
  intro hvx
  have hnxv : ¬ D.adj x v := fun hxv => hOr x v hxv hvx
  apply h
  simp [arcSign, hnxv, hvx]

private lemma arcSign_ne_one {D : Digraph V} {x v : V}
    (h : arcSign D x v ≠ 1) : ¬ D.adj x v := by
  intro hxv
  apply h
  simp [arcSign, hxv]

private lemma arcSign_ne_zero {D : Digraph V} {x v : V}
    (h : arcSign D x v ≠ 0) : D.undirAdj v x := by
  dsimp only [arcSign] at h
  split_ifs at h with h1 h2
  · exact Or.inr h1
  · exact Or.inl h2
  · exact False.elim (h rfl)

/-- Best feasible gap weight in twelfths for `1`-apex vector `(8, 0)` (before `x`). -/
private def fit1L (sx : Fin 3) : ℕ := if sx ≠ 1 then 8 else 0
/-- Best feasible gap weight in twelfths for `1`-apex vector `(0, 8)` (after `x`). -/
private def fit1R (sx : Fin 3) : ℕ := if sx ≠ 2 then 8 else 0
/-- Best feasible gap weight in twelfths for `2`-apex vector `(3, 6, 3)` on `(x, y)`. -/
private def fit2 (sx sy : Fin 3) : ℕ :=
  max (if sx ≠ 1 ∧ sy ≠ 1 then 3 else 0)
    (max (if sx ≠ 2 ∧ sy ≠ 1 then 6 else 0) (if sx ≠ 2 ∧ sy ≠ 2 then 3 else 0))
/-- Best feasible gap weight in twelfths for `3`-apex vector `(3, 3, 6, 3)` on `(x, y, z)`. -/
private def fit3 (sx sy sz : Fin 3) : ℕ :=
  max (if sx ≠ 1 ∧ sy ≠ 1 ∧ sz ≠ 1 then 3 else 0)
    (max (if sx ≠ 2 ∧ sy ≠ 1 ∧ sz ≠ 1 then 3 else 0)
      (max (if sx ≠ 2 ∧ sy ≠ 2 ∧ sz ≠ 1 then 6 else 0)
           (if sx ≠ 2 ∧ sy ≠ 2 ∧ sz ≠ 2 then 3 else 0)))
/-- Indicator whether any gap is feasible for `2`-apex `(x, y)`. -/
private def hasFit2 (sx sy : Fin 3) : ℕ :=
  if (sx ≠ 1 ∧ sy ≠ 1) ∨ (sx ≠ 2 ∧ sy ≠ 1) ∨ (sx ≠ 2 ∧ sy ≠ 2) then 1 else 0

private theorem cyclic_base_arith_check :
    ∀ s0 s1 s2 : Fin 3, 8 * (fit2 s0 s1 + fit2 s1 s2 + fit2 s2 s0) + 120 ≥ 192 := by
  decide

private theorem cyclic_indepF_arith_check :
    ∀ s0 s1 s2 : Fin 3,
      let full := if s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0 then 1 else 0
      8 * (fit2 s0 s1 + fit2 s1 s2 + fit2 s2 s0) +
        12 * full * (hasFit2 s0 s1 + hasFit2 s1 s2 + hasFit2 s2 s0) + 120 ≥ 216 := by
  decide

private theorem transitive_349_arith_check :
    ∀ s0 s1 s2 : Fin 3,
      let full := if s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0 then 1 else 0
      117 * 8 + 36 * fit1L s0 + 36 * fit1R s2 +
        40 * fit2 s0 s1 + 40 * fit2 s1 s2 + 56 * fit3 s0 s1 s2 +
        10 * full * 12 + 14 * full * 12 * hasFit2 s0 s2 ≥ 146 * 12 := by
  decide

private lemma fit2_le_marg [Fintype V] [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
    {x y v : V} {μ : Finset V → ℝ}
    (hm : ∀ g : Fin 3, FitsGap D ![x, y] v g →
      (![(3 / 12 : ℝ), 6 / 12, 3 / 12] g) ≤ ∑ S : Finset V, if v ∈ S then μ S else 0)
    (hnn : 0 ≤ ∑ S : Finset V, if v ∈ S then μ S else 0) :
    ((fit2 (arcSign D x v) (arcSign D y v) : ℕ) : ℝ) / 12 ≤
      ∑ S : Finset V, if v ∈ S then μ S else 0 := by
  have hg0 : arcSign D x v ≠ 1 → arcSign D y v ≠ 1 → FitsGap D ![x, y] v 0 := by
    intro hx hy
    refine ⟨fun i hi => by simp at hi, fun i _ => ?_⟩
    fin_cases i
    · exact arcSign_ne_one hx
    · exact arcSign_ne_one hy
  have hg1 : arcSign D x v ≠ 2 → arcSign D y v ≠ 1 → FitsGap D ![x, y] v 1 := by
    intro hx hy
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · fin_cases i
      · exact arcSign_ne_two hOr hx
      · simp at hi
    · fin_cases i
      · simp at hi
      · exact arcSign_ne_one hy
  have hg2 : arcSign D x v ≠ 2 → arcSign D y v ≠ 2 → FitsGap D ![x, y] v 2 := by
    intro hx hy
    refine ⟨fun i _ => ?_, fun i hi => by fin_cases i <;> simp at hi⟩
    fin_cases i
    · exact arcSign_ne_two hOr hx
    · exact arcSign_ne_two hOr hy
  dsimp only [fit2]
  have h1 : ((if arcSign D x v ≠ 1 ∧ arcSign D y v ≠ 1 then (3 : ℕ) else 0) : ℝ) / 12 ≤
      ∑ S : Finset V, if v ∈ S then μ S else 0 := by
    split_ifs with h
    · simpa using hm 0 (hg0 h.1 h.2)
    · simpa using hnn
  have h2 : ((if arcSign D x v ≠ 2 ∧ arcSign D y v ≠ 1 then (6 : ℕ) else 0) : ℝ) / 12 ≤
      ∑ S : Finset V, if v ∈ S then μ S else 0 := by
    split_ifs with h
    · simpa using hm 1 (hg1 h.1 h.2)
    · simpa using hnn
  have h3 : ((if arcSign D x v ≠ 2 ∧ arcSign D y v ≠ 2 then (3 : ℕ) else 0) : ℝ) / 12 ≤
      ∑ S : Finset V, if v ∈ S then μ S else 0 := by
    split_ifs with h
    · simpa using hm 2 (hg2 h.1 h.2)
    · simpa using hnn
  push_cast
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12)] at h1 h2 h3
  exact max_le h1 (max_le h2 h3)

private lemma fit3_le_marg [Fintype V] [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
    {a b c v : V} {μ : Finset V → ℝ}
    (hm : ∀ g : Fin 4, FitsGap D ![a, b, c] v g →
      (if g = 2 then (6 / 12 : ℝ) else 3 / 12) ≤ ∑ S : Finset V, if v ∈ S then μ S else 0)
    (hnn : 0 ≤ ∑ S : Finset V, if v ∈ S then μ S else 0) :
    ((fit3 (arcSign D a v) (arcSign D b v) (arcSign D c v) : ℕ) : ℝ) / 12 ≤
      ∑ S : Finset V, if v ∈ S then μ S else 0 := by
  set s0 := arcSign D a v; set s1 := arcSign D b v; set s2 := arcSign D c v
  have h5_0 : ((if s0 ≠ 1 ∧ s1 ≠ 1 ∧ s2 ≠ 1 then (3 : ℕ) else 0) : ℝ) / 12 ≤
      ∑ S, if v ∈ S then μ S else 0 := by
    split_ifs with h
    · have hfg : FitsGap D ![a, b, c] v 0 := ⟨fun i hi => by simp at hi, fun i _ => by
        fin_cases i; exact arcSign_ne_one h.1; exact arcSign_ne_one h.2.1; exact arcSign_ne_one h.2.2⟩
      simpa using hm 0 hfg
    · simpa using hnn
  have h5_1 : ((if s0 ≠ 2 ∧ s1 ≠ 1 ∧ s2 ≠ 1 then (3 : ℕ) else 0) : ℝ) / 12 ≤
      ∑ S, if v ∈ S then μ S else 0 := by
    split_ifs with h
    · have hfg : FitsGap D ![a, b, c] v 1 := ⟨fun i hi => by
        fin_cases i; exact arcSign_ne_two hOr h.1; simp at hi; simp at hi,
        fun i hi => by fin_cases i; simp at hi; exact arcSign_ne_one h.2.1; exact arcSign_ne_one h.2.2⟩
      simpa using hm 1 hfg
    · simpa using hnn
  have h5_2 : ((if s0 ≠ 2 ∧ s1 ≠ 2 ∧ s2 ≠ 1 then (6 : ℕ) else 0) : ℝ) / 12 ≤
      ∑ S, if v ∈ S then μ S else 0 := by
    split_ifs with h
    · have hfg : FitsGap D ![a, b, c] v 2 := ⟨fun i hi => by
        fin_cases i; exact arcSign_ne_two hOr h.1; exact arcSign_ne_two hOr h.2.1; simp at hi,
        fun i hi => by fin_cases i; simp at hi; simp at hi; exact arcSign_ne_one h.2.2⟩
      simpa using hm 2 hfg
    · simpa using hnn
  have h5_3 : ((if s0 ≠ 2 ∧ s1 ≠ 2 ∧ s2 ≠ 2 then (3 : ℕ) else 0) : ℝ) / 12 ≤
      ∑ S, if v ∈ S then μ S else 0 := by
    split_ifs with h
    · have hfg : FitsGap D ![a, b, c] v 3 := ⟨fun i _ => by
        fin_cases i; exact arcSign_ne_two hOr h.1; exact arcSign_ne_two hOr h.2.1; exact arcSign_ne_two hOr h.2.2,
        fun i hi => by fin_cases i <;> simp at hi⟩
      simpa using hm 3 hfg
    · simpa using hnn
  dsimp only [fit3]; push_cast
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12)] at h5_0 h5_1 h5_2 h5_3 ⊢
  exact max_le h5_0 (max_le h5_1 (max_le h5_2 h5_3))

private lemma hasFit2_exists_gap {D : Digraph V} (hOr : D.IsOriented) {x y v : V}
    (h : hasFit2 (arcSign D x v) (arcSign D y v) = 1) :
    ∃ g : Fin 3, FitsGap D ![x, y] v g := by
  dsimp only [hasFit2] at h
  split_ifs at h with hcond
  rcases hcond with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨0, fun i hi => by simp at hi, fun i _ => ?_⟩
    fin_cases i; exact arcSign_ne_one hx; exact arcSign_ne_one hy
  · refine ⟨1, fun i hi => ?_, fun i hi => ?_⟩
    · fin_cases i; exact arcSign_ne_two hOr hx; simp at hi
    · fin_cases i; simp at hi; exact arcSign_ne_one hy
  · refine ⟨2, fun i _ => ?_, fun i hi => by fin_cases i <;> simp at hi⟩
    fin_cases i; exact arcSign_ne_two hOr hx; exact arcSign_ne_two hOr hy

/-- **Unconditional Cyclic `3`-Apex Partial `2`-Tree Bound (`vecChiF ≤ 39 / 16`):**
If deleting a directed triangle `a → b → c → a` leaves a partial `2`-tree, then `D` admits a
random induced DAG with marginal `16 / 39` (`HasFracAcyclicCover D (39 / 16)`), without planarity. -/
theorem cyclic_threeApex_partialTwoTree_39_16 [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    {a b c : V} (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a)
    (h2 : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ≠ a ∧ v ≠ b ∧ v ≠ c}) 2) :
    HasRandomDAG D (16 / 39) ∧ D.HasFracAcyclicCover (39 / 16) := by
  let C : Finset V := Finset.univ.filter (fun v => v ≠ a ∧ v ≠ b ∧ v ≠ c)
  have hC2 : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ∈ C}) 2 :=
    isPartialKTree_induce_congr (fun v => by
      change (v ≠ a ∧ v ≠ b ∧ v ≠ c) ↔ v ∈ C
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]) h2
  let p2 : Fin 3 → ℝ := ![3 / 12, 6 / 12, 3 / 12]
  have hp2_nn : ∀ g, 0 ≤ p2 g := fun g => by fin_cases g <;> norm_num [p2]
  have hp2_1 : ∀ g, 3 * p2 g / 2 ≤ 1 := fun g => by fin_cases g <;> norm_num [p2]
  have hp2_2 : ∀ g₁ g₂, g₁ ≠ g₂ → 3 * p2 g₁ / 2 + p2 g₂ ≤ 1 := fun g₁ g₂ hne => by
    fin_cases g₁ <;> fin_cases g₂ <;> first | exact absurd rfl hne | norm_num [p2]
  have hp2_3 : ∀ g₁ g₂ g₃, g₁ ≠ g₂ → g₂ ≠ g₃ → g₁ ≠ g₃ → p2 g₁ + p2 g₂ + p2 g₃ ≤ 1 :=
    fun g₁ g₂ g₃ h12 h23 h13 => by
      fin_cases g₁ <;> fin_cases g₂ <;> fin_cases g₃ <;>
        first | exact absurd rfl h12 | exact absurd rfl h23 | exact absurd rfl h13 | norm_num [p2]
  have hpair_dist : ∀ x y : V, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
      D.adj x y → ∃ μ : Finset V → ℝ,
        (∀ S, 0 ≤ μ S) ∧ (∀ S, 0 < μ S → D.IsAcyclic S) ∧ (∑ S, μ S = 1) ∧
        (∑ S, (if x ∈ S then μ S else 0) = 1) ∧ (∑ S, (if y ∈ S then μ S else 0) = 1) ∧
        (∀ v ∈ C, ((fit2 (arcSign D x v) (arcSign D y v) : ℕ) : ℝ) / 12 ≤
          ∑ S, if v ∈ S then μ S else 0) := by
    intro x y hx hy hxy
    have hxy_ne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
    have hLinj : Function.Injective ![x, y] := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have hLtopo : ∀ i j : Fin 2, i < j → ¬ D.adj (![x, y] j) (![x, y] i) := by
      intro i j hij; fin_cases i <;> fin_cases j
      · simp at hij
      · exact fun h => hOr x y hxy h
      · simp at hij
      · simp at hij
    have hdisj : Disjoint C (Finset.univ.image ![x, y]) := by
      rw [Finset.disjoint_left]
      intro v hvC hvImg
      rcases (Finset.mem_filter.mp hvC).2 with ⟨hva, hvb, hvc⟩
      rcases Finset.mem_image.mp hvImg with ⟨i, _, hi⟩
      fin_cases i
      · change x = v at hi; subst hi; simp [hva, hvb, hvc] at hx
      · change y = v at hi; subst hi; simp [hva, hvb, hvc] at hy
    obtain ⟨μ, hnn, hacyc, hsum, hL, hC⟩ :=
      orderedApex_gap_dist hOr ![x, y] hLinj hLtopo C hdisj hC2 p2 hp2_nn hp2_3 hp2_2 hp2_1
    refine ⟨μ, hnn, hacyc, hsum, by convert hL 0; rfl, by convert hL 1; rfl, fun v hvC => ?_⟩
    exact fit2_le_marg hOr (hC v hvC) (Finset.sum_nonneg fun S _ => by by_cases hv : v ∈ S <;> simp [hv, hnn S])
  obtain ⟨μ0, h0nn, h0ac, h0sum, h0a, h0b, h0C⟩ := hpair_dist a b (by simp) (by simp) hab
  obtain ⟨μ1, h1nn, h1ac, h1sum, h1b, h1c, h1C⟩ := hpair_dist b c (by simp) (by simp) hbc
  obtain ⟨μ2, h2nn, h2ac, h2sum, h2c, h2a, h2C⟩ := hpair_dist c a (by simp) (by simp) hca
  -- Pure core strategy (`2 / 3` on `C`).
  obtain ⟨μ3, h3nn, h3ac, h3sum, _, h3C⟩ :=
    orderedApex_gap_dist hOr (Fin.elim0 : Fin 0 → V) (fun i => i.elim0) (fun i => i.elim0)
      C (by simp) hC2 (fun _ => 2 / 3) (fun _ => by norm_num)
      (fun g₁ g₂ _ h => False.elim (h (Fin.ext (by omega))))
      (fun g₁ g₂ h => False.elim (h (Fin.ext (by omega))))
      (fun _ => by norm_num)
  let α : Fin 4 → ℝ := fun i => match i.val with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 15 / 16
  let μs : Fin 4 → Finset V → ℝ := fun i => match i.val with | 0 => μ0 | 1 => μ1 | 2 => μ2 | _ => μ3
  have hmix := hasFracAcyclicCover_of_dag_mix (D := D) (θ := 39 / 16) (by norm_num)
    α (fun i => by fin_cases i <;> norm_num [α])
    (by rw [Fin.sum_univ_four]; change (1/2 : ℝ) + 1/2 + 1/2 + 15/16 ≤ 39/16; norm_num)
    μs
    (fun i S => by fin_cases i; exact h0nn S; exact h1nn S; exact h2nn S; exact h3nn S)
    (fun i S h => by fin_cases i; exact h0ac S h; exact h1ac S h; exact h2ac S h; exact h3ac S h)
    (fun i => by fin_cases i; exact h0sum; exact h1sum; exact h2sum; exact h3sum)
    (fun v => by
      have hsum_v : ∑ i : Fin 4, α i * ∑ S : Finset V, (if v ∈ S then μs i S else 0) =
          (1 / 2 : ℝ) * (∑ S, if v ∈ S then μ0 S else 0) +
          (1 / 2 : ℝ) * (∑ S, if v ∈ S then μ1 S else 0) +
          (1 / 2 : ℝ) * (∑ S, if v ∈ S then μ2 S else 0) +
          (15 / 16 : ℝ) * (∑ S, if v ∈ S then μ3 S else 0) := by
        rw [Fin.sum_univ_four]; rfl
      rw [hsum_v]
      have hnn0 : 0 ≤ ∑ S : Finset V, if v ∈ S then μ0 S else 0 := Finset.sum_nonneg fun S _ => by split_ifs <;> [exact h0nn S; exact le_rfl]
      have hnn1 : 0 ≤ ∑ S : Finset V, if v ∈ S then μ1 S else 0 := Finset.sum_nonneg fun S _ => by split_ifs <;> [exact h1nn S; exact le_rfl]
      have hnn2 : 0 ≤ ∑ S : Finset V, if v ∈ S then μ2 S else 0 := Finset.sum_nonneg fun S _ => by split_ifs <;> [exact h2nn S; exact le_rfl]
      have hnn3 : 0 ≤ ∑ S : Finset V, if v ∈ S then μ3 S else 0 := Finset.sum_nonneg fun S _ => by split_ifs <;> [exact h3nn S; exact le_rfl]
      by_cases hva : v = a
      · subst hva; rw [h0a, h2a]; linarith
      · by_cases hvb : v = b
        · subst hvb; rw [h0b, h1b]; linarith
        · by_cases hvc : v = c
          · subst hvc; rw [h1c, h2c]; linarith
          · have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, hvb, hvc⟩
            have hC0 := h0C v hvC
            have hC1 := h1C v hvC
            have hC2' := h2C v hvC
            have hC3 : (2 / 3 : ℝ) ≤ ∑ S : Finset V, if v ∈ S then μ3 S else 0 :=
              h3C v hvC 0 ⟨fun i => i.elim0, fun i => i.elim0⟩
            have harith : (192 : ℝ) ≤ 8 * (((fit2 (arcSign D a v) (arcSign D b v) : ℕ) : ℝ) +
                ((fit2 (arcSign D b v) (arcSign D c v) : ℕ) : ℝ) +
                ((fit2 (arcSign D c v) (arcSign D a v) : ℕ) : ℝ)) + 120 := by
              exact_mod_cast cyclic_base_arith_check (arcSign D a v) (arcSign D b v) (arcSign D c v)
            linarith)
  refine ⟨?_, hmix.2⟩
  convert hmix.1 using 1
  norm_num

/-- **Planar / Independent-`F` Cyclic `3`-Apex Partial `2`-Tree Bound (`vecChiF ≤ 7 / 3`):**
If deleting a directed triangle `a → b → c → a` leaves a partial `2`-tree AND the full-contact set
`F = fullContact D a b c` is independent (automatic for every `K₅`-free / planar graph), then `D`
admits a random induced DAG with marginal `3 / 7` (`HasFracAcyclicCover D (7 / 3)`). -/
theorem cyclic_threeApex_indepF_7_3 [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    {a b c : V} (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a)
    (h2 : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ≠ a ∧ v ≠ b ∧ v ≠ c}) 2)
    (hFindep : ∀ u ∈ fullContact D a b c, ∀ v ∈ fullContact D a b c, ¬ D.undirAdj u v) :
    HasRandomDAG D (3 / 7) ∧ D.HasFracAcyclicCover (7 / 3) := by
  let C : Finset V := Finset.univ.filter (fun v => v ≠ a ∧ v ≠ b ∧ v ≠ c)
  let F : Finset V := fullContact D a b c
  have hC2 : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ∈ C}) 2 :=
    isPartialKTree_induce_congr (fun v => by
      change (v ≠ a ∧ v ≠ b ∧ v ≠ c) ↔ v ∈ C
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]) h2
  let p2 : Fin 3 → ℝ := ![3 / 12, 6 / 12, 3 / 12]
  have hp2_nn : ∀ g, 0 ≤ p2 g := fun g => by fin_cases g <;> norm_num [p2]
  have hp2_1 : ∀ g, 3 * p2 g / 2 ≤ 1 := fun g => by fin_cases g <;> norm_num [p2]
  have hp2_2 : ∀ g₁ g₂, g₁ ≠ g₂ → 3 * p2 g₁ / 2 + p2 g₂ ≤ 1 := fun g₁ g₂ hne => by
    fin_cases g₁ <;> fin_cases g₂ <;> first | exact absurd rfl hne | norm_num [p2]
  have hp2_3 : ∀ g₁ g₂ g₃, g₁ ≠ g₂ → g₂ ≠ g₃ → g₁ ≠ g₃ → p2 g₁ + p2 g₂ + p2 g₃ ≤ 1 :=
    fun g₁ g₂ g₃ h12 h23 h13 => by
      fin_cases g₁ <;> fin_cases g₂ <;> fin_cases g₃ <;>
        first | exact absurd rfl h12 | exact absurd rfl h23 | exact absurd rfl h13 | norm_num [p2]
  have hpair_both : ∀ x y : V, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
      D.adj x y →
      (∃ μ : Finset V → ℝ,
        (∀ S, 0 ≤ μ S) ∧ (∀ S, 0 < μ S → D.IsAcyclic S) ∧ (∑ S, μ S = 1) ∧
        (∑ S, (if x ∈ S then μ S else 0) = 1) ∧ (∑ S, (if y ∈ S then μ S else 0) = 1) ∧
        (∀ v ∈ C, ((fit2 (arcSign D x v) (arcSign D y v) : ℕ) : ℝ) / 12 ≤
          ∑ S, if v ∈ S then μ S else 0)) ∧
      (∃ ν : Finset V → ℝ,
        (∀ S, 0 ≤ ν S) ∧ (∀ S, 0 < ν S → D.IsAcyclic S) ∧ (∑ S, ν S = 1) ∧
        (∑ S, (if x ∈ S then ν S else 0) = 1) ∧ (∑ S, (if y ∈ S then ν S else 0) = 1) ∧
        (∀ v ∈ F, hasFit2 (arcSign D x v) (arcSign D y v) = 1 →
          ∑ S, (if v ∈ S then ν S else 0) = 1)) := by
    intro x y hx hy hxy
    have hxy_ne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
    have hLinj : Function.Injective ![x, y] := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have hLtopo : ∀ i j : Fin 2, i < j → ¬ D.adj (![x, y] j) (![x, y] i) := by
      intro i j hij; fin_cases i <;> fin_cases j
      · simp at hij
      · exact fun h => hOr x y hxy h
      · simp at hij
      · simp at hij
    have hdisjC : Disjoint C (Finset.univ.image ![x, y]) := by
      rw [Finset.disjoint_left]; intro v hvC hvImg
      rcases (Finset.mem_filter.mp hvC).2 with ⟨hva, hvb, hvc⟩
      rcases Finset.mem_image.mp hvImg with ⟨i, _, hi⟩
      fin_cases i
      · change x = v at hi; subst hi; simp [hva, hvb, hvc] at hx
      · change y = v at hi; subst hi; simp [hva, hvb, hvc] at hy
    have hdisjF : Disjoint F (Finset.univ.image ![x, y]) :=
      Finset.disjoint_of_subset_left (fun v hv => by
        rcases (Finset.mem_filter.mp hv).2 with ⟨hva, hvb, hvc, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, hvb, hvc⟩) hdisjC
    constructor
    · obtain ⟨μ, hnn, hacyc, hsum, hL, hC⟩ :=
        orderedApex_gap_dist hOr ![x, y] hLinj hLtopo C hdisjC hC2 p2 hp2_nn hp2_3 hp2_2 hp2_1
      refine ⟨μ, hnn, hacyc, hsum, by convert hL 0; rfl, by convert hL 1; rfl, fun v hvC => ?_⟩
      exact fit2_le_marg hOr (hC v hvC) (Finset.sum_nonneg fun S _ => by by_cases hv : v ∈ S <;> simp [hv, hnn S])
    · obtain ⟨ν, hnn, hacyc, hsum, hL, hF⟩ :=
        orderedApex_indepF_dist hOr ![x, y] hLinj hLtopo F hdisjF hFindep
      exact ⟨ν, hnn, hacyc, hsum, by convert hL 0; rfl, by convert hL 1; rfl,
        fun v hvF hfit => hF v hvF (hasFit2_exists_gap hOr hfit)⟩
  obtain ⟨⟨μ0, h0nn, h0ac, h0sum, h0a, h0b, h0C⟩, ⟨ν0, g0nn, g0ac, g0sum, g0a, g0b, g0F⟩⟩ :=
    hpair_both a b (by simp) (by simp) hab
  obtain ⟨⟨μ1, h1nn, h1ac, h1sum, h1b, h1c, h1C⟩, ⟨ν1, g1nn, g1ac, g1sum, g1b, g1c, g1F⟩⟩ :=
    hpair_both b c (by simp) (by simp) hbc
  obtain ⟨⟨μ2, h2nn, h2ac, h2sum, h2c, h2a, h2C⟩, ⟨ν2, g2nn, g2ac, g2sum, g2c, g2a, g2F⟩⟩ :=
    hpair_both c a (by simp) (by simp) hca
  obtain ⟨μ3, h3nn, h3ac, h3sum, _, h3C⟩ :=
    orderedApex_gap_dist hOr (Fin.elim0 : Fin 0 → V) (fun i => i.elim0) (fun i => i.elim0)
      C (by simp) hC2 (fun _ => 2 / 3) (fun _ => by norm_num)
      (fun g₁ g₂ _ h => False.elim (h (Fin.ext (by omega))))
      (fun g₁ g₂ h => False.elim (h (Fin.ext (by omega))))
      (fun _ => by norm_num)
  let α : Fin 7 → ℝ := fun i => match i.val with
    | 0 => 4 / 9 | 1 => 4 / 9 | 2 => 4 / 9 | 3 => 1 / 18 | 4 => 1 / 18 | 5 => 1 / 18 | _ => 5 / 6
  let μs : Fin 7 → Finset V → ℝ := fun i => match i.val with
    | 0 => μ0 | 1 => μ1 | 2 => μ2 | 3 => ν0 | 4 => ν1 | 5 => ν2 | _ => μ3
  have hmix := hasFracAcyclicCover_of_dag_mix (D := D) (θ := 7 / 3) (by norm_num)
    α (fun i => by fin_cases i <;> norm_num [α])
    (by rw [Fin.sum_univ_seven]; change (4/9 : ℝ) + 4/9 + 4/9 + 1/18 + 1/18 + 1/18 + 5/6 ≤ 7/3; norm_num)
    μs
    (fun i S => by fin_cases i; exact h0nn S; exact h1nn S; exact h2nn S; exact g0nn S; exact g1nn S; exact g2nn S; exact h3nn S)
    (fun i S h => by fin_cases i <;> [exact h0ac S h; exact h1ac S h; exact h2ac S h; exact g0ac S h; exact g1ac S h; exact g2ac S h; exact h3ac S h])
    (fun i => by fin_cases i; exact h0sum; exact h1sum; exact h2sum; exact g0sum; exact g1sum; exact g2sum; exact h3sum)
    (fun v => by
      have hsum_v : ∑ i : Fin 7, α i * ∑ S : Finset V, (if v ∈ S then μs i S else 0) =
          (4 / 9 : ℝ) * (∑ S, if v ∈ S then μ0 S else 0) +
          (4 / 9 : ℝ) * (∑ S, if v ∈ S then μ1 S else 0) +
          (4 / 9 : ℝ) * (∑ S, if v ∈ S then μ2 S else 0) +
          (1 / 18 : ℝ) * (∑ S, if v ∈ S then ν0 S else 0) +
          (1 / 18 : ℝ) * (∑ S, if v ∈ S then ν1 S else 0) +
          (1 / 18 : ℝ) * (∑ S, if v ∈ S then ν2 S else 0) +
          (5 / 6 : ℝ) * (∑ S, if v ∈ S then μ3 S else 0) := by
        rw [Fin.sum_univ_seven]; rfl
      rw [hsum_v]
      have hnn : ∀ (μ : Finset V → ℝ), (∀ S, 0 ≤ μ S) → 0 ≤ ∑ S : Finset V, if v ∈ S then μ S else 0 :=
        fun μ h => Finset.sum_nonneg fun S _ => by split_ifs <;> [exact h S; exact le_rfl]
      have hnn0 := hnn μ0 h0nn; have hnn1 := hnn μ1 h1nn; have hnn2 := hnn μ2 h2nn
      have hnn3 := hnn ν0 g0nn; have hnn4 := hnn ν1 g1nn; have hnn5 := hnn ν2 g2nn
      have hnn6 := hnn μ3 h3nn
      by_cases hva : v = a
      · subst hva; rw [h0a, h2a, g0a, g2a]; linarith
      · by_cases hvb : v = b
        · subst hvb; rw [h0b, h1b, g0b, g1b]; linarith
        · by_cases hvc : v = c
          · subst hvc; rw [h1c, h2c, g1c, g2c]; linarith
          · have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, hvb, hvc⟩
            have hC0 := h0C v hvC; have hC1 := h1C v hvC; have hC2' := h2C v hvC
            have hC3 : (2 / 3 : ℝ) ≤ ∑ S : Finset V, if v ∈ S then μ3 S else 0 :=
              h3C v hvC 0 ⟨fun i => i.elim0, fun i => i.elim0⟩
            set s0 := arcSign D a v; set s1 := arcSign D b v; set s2 := arcSign D c v
            set full : ℕ := if s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0 then 1 else 0
            have hF_bound : ∀ (x y : V) (sx sy : Fin 3) (ν : Finset V → ℝ),
                sx = arcSign D x v → sy = arcSign D y v →
                (0 ≤ ∑ S : Finset V, if v ∈ S then ν S else 0) →
                (v ∈ F → hasFit2 sx sy = 1 → ∑ S, (if v ∈ S then ν S else 0) = 1) →
                ((full * hasFit2 sx sy : ℕ) : ℝ) ≤ ∑ S : Finset V, if v ∈ S then ν S else 0 := by
              intro x y sx sy ν hsx hsy hνnn hνF
              by_cases hfull : s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0
              · have hvF : v ∈ F := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hva, hvb, hvc, arcSign_ne_zero hfull.1, arcSign_ne_zero hfull.2.1, arcSign_ne_zero hfull.2.2⟩
                by_cases hf : hasFit2 sx sy = 1
                · rw [hνF hvF hf]; simp [full, hfull, hf]
                · have hf0 : hasFit2 sx sy = 0 := by dsimp only [hasFit2] at hf ⊢; split_ifs at hf ⊢ <;> omega
                  simp [full, hfull, hf0, hνnn]
              · simp [full, hfull, hνnn]
            have hF0 := hF_bound a b s0 s1 ν0 rfl rfl hnn3 (g0F v)
            have hF1 := hF_bound b c s1 s2 ν1 rfl rfl hnn4 (g1F v)
            have hF2 := hF_bound c a s2 s0 ν2 rfl rfl hnn5 (g2F v)
            have harith : (216 : ℝ) ≤
                8 * (((fit2 s0 s1 : ℕ) : ℝ) + ((fit2 s1 s2 : ℕ) : ℝ) + ((fit2 s2 s0 : ℕ) : ℝ)) +
                12 * (((full * hasFit2 s0 s1 : ℕ) : ℝ) + ((full * hasFit2 s1 s2 : ℕ) : ℝ) +
                  ((full * hasFit2 s2 s0 : ℕ) : ℝ)) + 120 := by
              have hnat := cyclic_indepF_arith_check s0 s1 s2
              have hcast : (216 : ℝ) ≤ ((8 * (fit2 s0 s1 + fit2 s1 s2 + fit2 s2 s0) +
                  12 * full * (hasFit2 s0 s1 + hasFit2 s1 s2 + hasFit2 s2 s0) + 120 : ℕ) : ℝ) := by
                exact_mod_cast hnat
              push_cast at hcast ⊢
              linarith
            linarith)
  refine ⟨?_, hmix.2⟩
  convert hmix.1 using 1
  norm_num

/-- **Transitive `3`-Apex Partial `2`-Tree Bound with Independent `F` (`vecChiF ≤ 349 / 146`):**
Exact 8-row rational certificate (denominator `146`, checking all `27` incidence vectors) proving
`HasRandomDAG D (146 / 349)` and `HasFracAcyclicCover D (349 / 146)`. -/
theorem transitive_threeApex_indepF_349_146 [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    {a b c : V} (hab : D.adj a b) (hbc : D.adj b c) (hac : D.adj a c)
    (h2 : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ≠ a ∧ v ≠ b ∧ v ≠ c}) 2)
    (hFindep : ∀ u ∈ fullContact D a b c, ∀ v ∈ fullContact D a b c, ¬ D.undirAdj u v) :
    HasRandomDAG D (146 / 349) ∧ D.HasFracAcyclicCover (349 / 146) := by
  have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
  have hbc_ne : b ≠ c := fun h => D.loopless b (h ▸ hbc)
  have hac_ne : a ≠ c := fun h => D.loopless a (h ▸ hac)
  let C : Finset V := Finset.univ.filter (fun v => v ≠ a ∧ v ≠ b ∧ v ≠ c)
  let F : Finset V := fullContact D a b c
  have hC2 : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ∈ C}) 2 :=
    isPartialKTree_induce_congr (fun v => by
      change (v ≠ a ∧ v ≠ b ∧ v ≠ c) ↔ v ∈ C
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]) h2
  have hdisjC : ∀ {k : ℕ} (L : Fin k → V), (∀ i, L i ∈ ({a, b, c} : Finset V)) →
      Disjoint C (Finset.univ.image L) := by
    intro k L hL; rw [Finset.disjoint_left]; intro v hvC hvImg
    rcases (Finset.mem_filter.mp hvC).2 with ⟨hva, hvb, hvc⟩
    rcases Finset.mem_image.mp hvImg with ⟨i, _, rfl⟩
    have := hL i; simp [hva, hvb, hvc] at this
  have hdisjF : ∀ {k : ℕ} (L : Fin k → V), (∀ i, L i ∈ ({a, b, c} : Finset V)) →
      Disjoint F (Finset.univ.image L) := fun L hL =>
    Finset.disjoint_of_subset_left (fun v hv => by
      rcases (Finset.mem_filter.mp hv).2 with ⟨hva, hvb, hvc, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, hvb, hvc⟩) (hdisjC L hL)
  -- Row 0: pure core `(8/12)`, weight `117/146`
  obtain ⟨μ0, h0nn, h0ac, h0sum, _, h0C⟩ :=
    orderedApex_gap_dist hOr (Fin.elim0 : Fin 0 → V) (fun i => i.elim0) (fun i => i.elim0)
      C (by simp) hC2 (fun _ => 8 / 12) (fun _ => by norm_num)
      (fun g₁ g₂ _ h => False.elim (h (Fin.ext (by omega))))
      (fun g₁ g₂ h => False.elim (h (Fin.ext (by omega))))
      (fun _ => by norm_num)
  -- Row 1: `L = ![a]`, `p = ![8/12, 0]`, weight `36/146`
  let p1L : Fin 2 → ℝ := ![8 / 12, 0]
  obtain ⟨μ1, h1nn, h1ac, h1sum, h1L, h1C⟩ :=
    orderedApex_gap_dist hOr ![a] (fun i j _ => Fin.ext (by omega))
      (fun i j h => by fin_cases i; fin_cases j; simp at h)
      C (hdisjC ![a] (fun i => by fin_cases i; simp)) hC2 p1L
      (fun g => by fin_cases g <;> norm_num [p1L])
      (fun g₁ g₂ g₃ h12 h23 h13 => by fin_cases g₁ <;> fin_cases g₂ <;> fin_cases g₃ <;> omega)
      (fun g₁ g₂ h => by fin_cases g₁ <;> fin_cases g₂ <;> first | exact absurd rfl h | norm_num [p1L])
      (fun g => by fin_cases g <;> norm_num [p1L])
  -- Row 2: `L = ![c]`, `p = ![0, 8/12]`, weight `36/146`
  let p1R : Fin 2 → ℝ := ![0, 8 / 12]
  obtain ⟨μ2, h2nn, h2ac, h2sum, h2L, h2C⟩ :=
    orderedApex_gap_dist hOr ![c] (fun i j _ => Fin.ext (by omega))
      (fun i j h => by fin_cases i; fin_cases j; simp at h)
      C (hdisjC ![c] (fun i => by fin_cases i; simp)) hC2 p1R
      (fun g => by fin_cases g <;> norm_num [p1R])
      (fun g₁ g₂ g₃ h12 h23 h13 => by fin_cases g₁ <;> fin_cases g₂ <;> fin_cases g₃ <;> omega)
      (fun g₁ g₂ h => by fin_cases g₁ <;> fin_cases g₂ <;> first | exact absurd rfl h | norm_num [p1R])
      (fun g => by fin_cases g <;> norm_num [p1R])
  -- Rows 3 & 4: `L = ![a, b]` and `L = ![b, c]`, `p = ![3/12, 6/12, 3/12]`, weight `40/146` each
  let p2 : Fin 3 → ℝ := ![3 / 12, 6 / 12, 3 / 12]
  have hp2_nn : ∀ g, 0 ≤ p2 g := fun g => by fin_cases g <;> norm_num [p2]
  have hp2_1 : ∀ g, 3 * p2 g / 2 ≤ 1 := fun g => by fin_cases g <;> norm_num [p2]
  have hp2_2 : ∀ g₁ g₂, g₁ ≠ g₂ → 3 * p2 g₁ / 2 + p2 g₂ ≤ 1 := fun g₁ g₂ hne => by
    fin_cases g₁ <;> fin_cases g₂ <;> first | exact absurd rfl hne | norm_num [p2]
  have hp2_3 : ∀ g₁ g₂ g₃, g₁ ≠ g₂ → g₂ ≠ g₃ → g₁ ≠ g₃ → p2 g₁ + p2 g₂ + p2 g₃ ≤ 1 :=
    fun g₁ g₂ g₃ h12 h23 h13 => by
      fin_cases g₁ <;> fin_cases g₂ <;> fin_cases g₃ <;>
        first | exact absurd rfl h12 | exact absurd rfl h23 | exact absurd rfl h13 | norm_num [p2]
  obtain ⟨μ3, h3nn, h3ac, h3sum, h3L, h3C⟩ :=
    orderedApex_gap_dist hOr ![a, b]
      (fun i j hij => by clear * - hab_ne hij; fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j hij => by clear * - hOr hab hij; fin_cases i <;> fin_cases j <;> simp_all; exact fun h => hOr a b hab h)
      C (hdisjC ![a, b] (fun i => by fin_cases i <;> simp)) hC2 p2 hp2_nn hp2_3 hp2_2 hp2_1
  obtain ⟨μ4, h4nn, h4ac, h4sum, h4L, h4C⟩ :=
    orderedApex_gap_dist hOr ![b, c]
      (fun i j hij => by clear * - hbc_ne hij; fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j hij => by clear * - hOr hbc hij; fin_cases i <;> fin_cases j <;> simp_all; exact fun h => hOr b c hbc h)
      C (hdisjC ![b, c] (fun i => by fin_cases i <;> simp)) hC2 p2 hp2_nn hp2_3 hp2_2 hp2_1
  -- Row 5: `L = ![a, b, c]`, `p = ![3/12, 3/12, 6/12, 3/12]`, weight `56/146`
  let p3 : Fin 4 → ℝ := fun g => if g = 2 then 6 / 12 else 3 / 12
  obtain ⟨μ5, h5nn, h5ac, h5sum, h5L, h5C⟩ :=
    orderedApex_gap_dist hOr ![a, b, c]
      (fun i j hij => by clear * - hab_ne hbc_ne hac_ne hij; fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j hij => by
        clear * - hOr hab hbc hac hij
        fin_cases i <;> fin_cases j <;> simp_all
        · exact fun h => hOr a b hab h
        · exact fun h => hOr a c hac h
        · exact fun h => hOr b c hbc h)
      C (hdisjC ![a, b, c] (fun i => by fin_cases i <;> simp)) hC2 p3
      (fun g => by dsimp only [p3]; split_ifs <;> norm_num)
      (fun g₁ g₂ g₃ h12 h23 h13 => by
        dsimp only [p3]
        by_cases h1 : g₁ = 2 <;> by_cases h2 : g₂ = 2 <;> by_cases h3 : g₃ = 2
        · exact False.elim (h12 (h1.trans h2.symm))
        · exact False.elim (h12 (h1.trans h2.symm))
        · exact False.elim (h13 (h1.trans h3.symm))
        · simp [h1, h2, h3]; norm_num
        · exact False.elim (h23 (h2.trans h3.symm))
        · simp [h1, h2, h3]; norm_num
        · simp [h1, h2, h3]; norm_num
        · simp [h1, h2, h3]; norm_num)
      (fun g₁ g₂ hne => by
        dsimp only [p3]
        by_cases h1 : g₁ = 2 <;> by_cases h2 : g₂ = 2
        · exact False.elim (hne (h1.trans h2.symm))
        · simp [h1, h2]; norm_num
        · simp [h1, h2]; norm_num
        · simp [h1, h2]; norm_num)
      (fun g => by dsimp only [p3]; split_ifs <;> norm_num)
  -- Row 6: `L = ![b]` + independent `F`, weight `10/146`
  obtain ⟨μ6, h6nn, h6ac, h6sum, h6L, h6F⟩ :=
    orderedApex_indepF_dist hOr ![b] (fun i j _ => Fin.ext (by omega))
      (fun i j h => by fin_cases i; fin_cases j; simp at h)
      F (hdisjF ![b] (fun i => by fin_cases i; simp)) hFindep
  -- Row 7: `L = ![a, c]` + independent `F`, weight `14/146`
  obtain ⟨μ7, h7nn, h7ac, h7sum, h7L, h7F⟩ :=
    orderedApex_indepF_dist hOr ![a, c]
      (fun i j hij => by clear * - hac_ne hij; fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j hij => by clear * - hOr hac hij; fin_cases i <;> fin_cases j <;> simp_all; exact fun h => hOr a c hac h)
      F (hdisjF ![a, c] (fun i => by fin_cases i <;> simp)) hFindep
  let α : Fin 8 → ℝ := fun i => match i.val with
    | 0 => 117 / 146 | 1 => 36 / 146 | 2 => 36 / 146 | 3 => 40 / 146
    | 4 => 40 / 146 | 5 => 56 / 146 | 6 => 10 / 146 | _ => 14 / 146
  let μs : Fin 8 → Finset V → ℝ := fun i => match i.val with
    | 0 => μ0 | 1 => μ1 | 2 => μ2 | 3 => μ3 | 4 => μ4 | 5 => μ5 | 6 => μ6 | _ => μ7
  have hmix := hasFracAcyclicCover_of_dag_mix (D := D) (θ := 349 / 146) (by norm_num)
    α (fun i => by fin_cases i <;> norm_num [α])
    (by rw [Fin.sum_univ_eight]; change (117/146 : ℝ) + 36/146 + 36/146 + 40/146 + 40/146 + 56/146 + 10/146 + 14/146 ≤ 349/146; norm_num)
    μs
    (fun i S => by fin_cases i; exact h0nn S; exact h1nn S; exact h2nn S; exact h3nn S; exact h4nn S; exact h5nn S; exact h6nn S; exact h7nn S)
    (fun i S h => by
      fin_cases i <;> [exact h0ac S h; exact h1ac S h; exact h2ac S h; exact h3ac S h;
        exact h4ac S h; exact h5ac S h; exact h6ac S h; exact h7ac S h])
    (fun i => by fin_cases i; exact h0sum; exact h1sum; exact h2sum; exact h3sum; exact h4sum; exact h5sum; exact h6sum; exact h7sum)
    (fun v => by
      set M0 := ∑ S : Finset V, if v ∈ S then μ0 S else 0
      set M1 := ∑ S : Finset V, if v ∈ S then μ1 S else 0
      set M2 := ∑ S : Finset V, if v ∈ S then μ2 S else 0
      set M3 := ∑ S : Finset V, if v ∈ S then μ3 S else 0
      set M4 := ∑ S : Finset V, if v ∈ S then μ4 S else 0
      set M5 := ∑ S : Finset V, if v ∈ S then μ5 S else 0
      set M6 := ∑ S : Finset V, if v ∈ S then μ6 S else 0
      set M7 := ∑ S : Finset V, if v ∈ S then μ7 S else 0
      have hsum_v : ∑ i : Fin 8, α i * ∑ S : Finset V, (if v ∈ S then μs i S else 0) =
          (117 / 146 : ℝ) * M0 + (36 / 146 : ℝ) * M1 + (36 / 146 : ℝ) * M2 + (40 / 146 : ℝ) * M3 +
          (40 / 146 : ℝ) * M4 + (56 / 146 : ℝ) * M5 + (10 / 146 : ℝ) * M6 + (14 / 146 : ℝ) * M7 := by
        rw [Fin.sum_univ_eight]; rfl
      rw [hsum_v]
      have hnn : ∀ (μ : Finset V → ℝ), (∀ S, 0 ≤ μ S) → 0 ≤ ∑ S : Finset V, if v ∈ S then μ S else 0 :=
        fun μ h => Finset.sum_nonneg fun S _ => by by_cases hv : v ∈ S <;> simp [hv, h S]
      have hnn0 : 0 ≤ M0 := hnn μ0 h0nn; have hnn1 : 0 ≤ M1 := hnn μ1 h1nn
      have hnn2 : 0 ≤ M2 := hnn μ2 h2nn; have hnn3 : 0 ≤ M3 := hnn μ3 h3nn
      have hnn4 : 0 ≤ M4 := hnn μ4 h4nn; have hnn5 : 0 ≤ M5 := hnn μ5 h5nn
      have hnn6 : 0 ≤ M6 := hnn μ6 h6nn; have hnn7 : 0 ≤ M7 := hnn μ7 h7nn
      by_cases hva : v = a
      · have m1 : M1 = 1 := by dsimp only [M1]; rw [hva]; convert h1L 0; rfl
        have m3 : M3 = 1 := by dsimp only [M3]; rw [hva]; convert h3L 0; rfl
        have m5 : M5 = 1 := by dsimp only [M5]; rw [hva]; convert h5L 0; rfl
        have m7 : M7 = 1 := by dsimp only [M7]; rw [hva]; convert h7L 0; rfl
        linarith
      · by_cases hvb : v = b
        · have m3 : M3 = 1 := by dsimp only [M3]; rw [hvb]; convert h3L 1; rfl
          have m4 : M4 = 1 := by dsimp only [M4]; rw [hvb]; convert h4L 0; rfl
          have m5 : M5 = 1 := by dsimp only [M5]; rw [hvb]; convert h5L 1; rfl
          have m6 : M6 = 1 := by dsimp only [M6]; rw [hvb]; convert h6L 0; rfl
          linarith
        · by_cases hvc : v = c
          · have m2 : M2 = 1 := by dsimp only [M2]; rw [hvc]; convert h2L 0; rfl
            have m4 : M4 = 1 := by dsimp only [M4]; rw [hvc]; convert h4L 1; rfl
            have m5 : M5 = 1 := by dsimp only [M5]; rw [hvc]; convert h5L 2; rfl
            have m7 : M7 = 1 := by dsimp only [M7]; rw [hvc]; convert h7L 1; rfl
            linarith
          · have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, hvb, hvc⟩
            set s0 := arcSign D a v; set s1 := arcSign D b v; set s2 := arcSign D c v
            set full : ℕ := if s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0 then 1 else 0
            have hm0 : (8 / 12 : ℝ) ≤ M0 :=
              h0C v hvC 0 ⟨fun i => i.elim0, fun i => i.elim0⟩
            have hm1 : ((fit1L s0 : ℕ) : ℝ) / 12 ≤ M1 := by
              dsimp only [fit1L]; split_ifs with h
              · have hfg : FitsGap D ![a] v 0 := ⟨fun i hi => by simp at hi, fun i _ => by fin_cases i; exact arcSign_ne_one h⟩
                simpa [p1L] using h1C v hvC 0 hfg
              · simpa using hnn1
            have hm2 : ((fit1R s2 : ℕ) : ℝ) / 12 ≤ M2 := by
              dsimp only [fit1R]; split_ifs with h
              · have hfg : FitsGap D ![c] v 1 := ⟨fun i _ => by fin_cases i; exact arcSign_ne_two hOr h, fun i hi => by fin_cases i; simp at hi⟩
                simpa [p1R] using h2C v hvC 1 hfg
              · simpa using hnn2
            have hm3 : ((fit2 s0 s1 : ℕ) : ℝ) / 12 ≤ M3 := fit2_le_marg hOr (h3C v hvC) hnn3
            have hm4 : ((fit2 s1 s2 : ℕ) : ℝ) / 12 ≤ M4 := fit2_le_marg hOr (h4C v hvC) hnn4
            have hm5 : ((fit3 s0 s1 s2 : ℕ) : ℝ) / 12 ≤ M5 := fit3_le_marg hOr (h5C v hvC) hnn5
            have hm6 : (full : ℝ) ≤ M6 := by
              by_cases hfull : s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0
              · have hvF : v ∈ F := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hva, hvb, hvc, arcSign_ne_zero hfull.1, arcSign_ne_zero hfull.2.1, arcSign_ne_zero hfull.2.2⟩
                have hex6 : ∃ g : Fin 2, FitsGap D ![b] v g := by
                  by_cases hbv : D.adj b v
                  · exact ⟨1, fun i _ => by fin_cases i; exact fun h => hOr b v hbv h, fun i hi => by fin_cases i; simp at hi⟩
                  · exact ⟨0, fun i hi => by simp at hi, fun i _ => by fin_cases i; exact hbv⟩
                have h6eq : M6 = 1 := h6F v hvF hex6
                rw [h6eq]; simp [full, hfull]
              · simp [full, hfull, hnn6]
            have hm7 : ((full * hasFit2 s0 s2 : ℕ) : ℝ) ≤ M7 := by
              by_cases hfull : s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0
              · have hvF : v ∈ F := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hva, hvb, hvc, arcSign_ne_zero hfull.1, arcSign_ne_zero hfull.2.1, arcSign_ne_zero hfull.2.2⟩
                by_cases hf : hasFit2 s0 s2 = 1
                · have h7eq : M7 = 1 := h7F v hvF (hasFit2_exists_gap hOr hf)
                  rw [h7eq]; simp [full, hfull, hf]
                · have hf0 : hasFit2 s0 s2 = 0 := by dsimp only [hasFit2] at hf ⊢; split_ifs at hf ⊢ <;> omega
                  simp [full, hfull, hf0, hnn7]
              · simp [full, hfull, hnn7]
            have harith : (146 * 12 : ℝ) ≤
                117 * 8 + 36 * ((fit1L s0 : ℕ) : ℝ) + 36 * ((fit1R s2 : ℕ) : ℝ) +
                40 * ((fit2 s0 s1 : ℕ) : ℝ) + 40 * ((fit2 s1 s2 : ℕ) : ℝ) +
                56 * ((fit3 s0 s1 s2 : ℕ) : ℝ) +
                10 * (full : ℝ) * 12 + 14 * ((full * hasFit2 s0 s2 : ℕ) : ℝ) * 12 := by
              have hnat := transitive_349_arith_check s0 s1 s2
              have hcast : ((146 * 12 : ℕ) : ℝ) ≤ ((117 * 8 + 36 * fit1L s0 + 36 * fit1R s2 +
                  40 * fit2 s0 s1 + 40 * fit2 s1 s2 + 56 * fit3 s0 s1 s2 +
                  10 * full * 12 + 14 * full * 12 * hasFit2 s0 s2 : ℕ) : ℝ) := by
                exact_mod_cast hnat
              push_cast at hcast ⊢
              linarith
            linarith)
  refine ⟨?_, hmix.2⟩
  convert hmix.1 using 1
  norm_num

/-- **Complete Closure Across ALL `3`-Apex Orientations with Independent `F` (`vecChiF ≤ 39 / 16`):**
For ANY orientation on `3` distinct vertices `{a, b, c}` (cyclic, transitive, path, independent,
single-arc, or star) whose deletion leaves a partial `2`-tree and whose full-contact set `F` is
independent, `D` admits a random induced DAG with marginal `16 / 39` (`HasFracAcyclicCover D (39 / 16)`). -/
theorem all_threeApex_indepF_39_16 [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    {a b c : V} (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hac_ne : a ≠ c)
    (h2 : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ≠ a ∧ v ≠ b ∧ v ≠ c}) 2)
    (hFindep : ∀ u ∈ fullContact D a b c, ∀ v ∈ fullContact D a b c, ¬ D.undirAdj u v) :
    HasRandomDAG D (16 / 39) ∧ D.HasFracAcyclicCover (39 / 16) := by
  by_cases hcyc1 : D.adj a b ∧ D.adj b c ∧ D.adj c a
  · obtain ⟨_, hcov⟩ := cyclic_threeApex_indepF_7_3 hOr hcyc1.1 hcyc1.2.1 hcyc1.2.2 h2 hFindep
    have hcov' : D.HasFracAcyclicCover (39 / 16) :=
      hasFracAcyclicCover_mono_weight hcov (by norm_num)
    exact ⟨by convert hasRandomDAG_of_hasFracAcyclicCover hcov' using 1; norm_num, hcov'⟩
  · by_cases hcyc2 : D.adj a c ∧ D.adj c b ∧ D.adj b a
    · have h2' : IsPartialKTree ((digraphUnderlying D).induce {v : V | v ≠ a ∧ v ≠ c ∧ v ≠ b}) 2 :=
        isPartialKTree_induce_congr (fun v => by
          change (v ≠ a ∧ v ≠ b ∧ v ≠ c) ↔ (v ≠ a ∧ v ≠ c ∧ v ≠ b)
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨h1, h2, h3⟩⟩) h2
      have hF' : fullContact D a c b = fullContact D a b c := by
        ext v; simp only [fullContact, Finset.mem_filter]; tauto
      obtain ⟨_, hcov⟩ := cyclic_threeApex_indepF_7_3 hOr hcyc2.1 hcyc2.2.1 hcyc2.2.2 h2' (hF' ▸ hFindep)
      have hcov' : D.HasFracAcyclicCover (39 / 16) :=
        hasFracAcyclicCover_mono_weight hcov (by norm_num)
      exact ⟨by convert hasRandomDAG_of_hasFracAcyclicCover hcov' using 1; norm_num, hcov'⟩
    · -- Otherwise `{a, b, c}` has NO directed 3-cycle, so it admits a topological ordering `(x, y, z)`.
      have hset3 : ∀ x y z : V, (∀ u, u = x ∨ u = y ∨ u = z ↔ u = a ∨ u = b ∨ u = c) →
          ({x, y, z} : Finset V) = {a, b, c} := fun x y z h => by
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact h u
      have htopo : ∃ x y z : V,
          ({x, y, z} : Finset V) = {a, b, c} ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
          ¬ D.adj y x ∧ ¬ D.adj z y ∧ ¬ D.adj z x := by
        by_cases hba : D.adj b a <;> by_cases hcb : D.adj c b <;> by_cases hca : D.adj c a
        · exact ⟨c, b, a, hset3 _ _ _ (fun _ => ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩),
            hbc_ne.symm, hab_ne.symm, hac_ne.symm,
            fun h => hOr c b hcb h, fun h => hOr b a hba h, fun h => hOr c a hca h⟩
        · by_cases hac : D.adj a c
          · exact False.elim (hcyc2 ⟨hac, hcb, hba⟩)
          · exact ⟨c, b, a, hset3 _ _ _ (fun _ => ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩),
              hbc_ne.symm, hab_ne.symm, hac_ne.symm,
              fun h => hOr c b hcb h, fun h => hOr b a hba h, hac⟩
        · exact ⟨b, c, a, hset3 _ _ _ (fun _ => ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩),
            hbc_ne, hac_ne.symm, hab_ne.symm,
            hcb, fun h => hOr c a hca h, fun h => hOr b a hba h⟩
        · exact ⟨b, a, c, hset3 _ _ _ (fun _ => ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩),
            hab_ne.symm, hac_ne, hbc_ne,
            fun h => hOr b a hba h, hca, hcb⟩
        · exact ⟨c, a, b, hset3 _ _ _ (fun _ => ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩),
            hac_ne.symm, hab_ne, hbc_ne.symm,
            fun h => hOr c a hca h, hba, fun h => hOr c b hcb h⟩
        · exact ⟨a, c, b, hset3 _ _ _ (fun _ => ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩),
            hac_ne, hbc_ne.symm, hab_ne,
            hca, fun h => hOr c b hcb h, hba⟩
        · by_cases hab : D.adj a b
          · by_cases hbc : D.adj b c
            · exact False.elim (hcyc1 ⟨hab, hbc, hca⟩)
            · exact ⟨c, a, b, hset3 _ _ _ (fun _ => ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩),
                hac_ne.symm, hab_ne, hbc_ne.symm,
                fun h => hOr c a hca h, hba, hbc⟩
          · exact ⟨b, c, a, hset3 _ _ _ (fun _ => ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩),
              hbc_ne, hac_ne.symm, hab_ne.symm,
              hcb, fun h => hOr c a hca h, hab⟩
        · exact ⟨a, b, c, rfl, hab_ne, hbc_ne, hac_ne, hba, hcb, hca⟩
      obtain ⟨x, y, z, hset, hxy_ne, hyz_ne, hxz_ne, hyx, hzy, hzx⟩ := htopo
      have hmem_iff : ∀ v : V, (v ≠ x ∧ v ≠ y ∧ v ≠ z) ↔ (v ≠ a ∧ v ≠ b ∧ v ≠ c) := by
        intro v
        have h1 : v ∈ ({x, y, z} : Finset V) ↔ v ∈ ({a, b, c} : Finset V) := by rw [hset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        constructor
        · rintro ⟨hx, hy, hz⟩
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · rcases h1.mpr (Or.inl h) with h' | h' | h' <;> first | exact hx h' | exact hy h' | exact hz h'
          · rcases h1.mpr (Or.inr (Or.inl h)) with h' | h' | h' <;> first | exact hx h' | exact hy h' | exact hz h'
          · rcases h1.mpr (Or.inr (Or.inr h)) with h' | h' | h' <;> first | exact hx h' | exact hy h' | exact hz h'
        · rintro ⟨ha, hb, hc⟩
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · rcases h1.mp (Or.inl h) with h' | h' | h' <;> first | exact ha h' | exact hb h' | exact hc h'
          · rcases h1.mp (Or.inr (Or.inl h)) with h' | h' | h' <;> first | exact ha h' | exact hb h' | exact hc h'
          · rcases h1.mp (Or.inr (Or.inr h)) with h' | h' | h' <;> first | exact ha h' | exact hb h' | exact hc h'
      -- Complete `{x, y, z}` transitively without touching any arcs incident to `V \ {a, b, c}`.
      let D' : Digraph V :=
        { adj := fun u v => D.adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = z) ∨ (u = x ∧ v = z)
          loopless := fun u hu => by
            rcases hu with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact D.loopless u h
            · exact hxy_ne h
            · exact hyz_ne h
            · exact hxz_ne h }
      have hsub : ∀ u v, D.adj u v → D'.adj u v := fun _ _ h => Or.inl h
      have hOr' : D'.IsOriented := by
        intro u v h1 h2
        rcases h1 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact hOr u v h1 h2
        · exact hyx (h2a ▸ h2b ▸ h1)
        · exact hzy (h2a ▸ h2b ▸ h1)
        · exact hzx (h2a ▸ h2b ▸ h1)
        · exact hyx h2
        · exact hxy_ne h2a.symm
        · exact hxz_ne h2b
        · exact hxy_ne h2a.symm
        · exact hzy h2
        · exact hxz_ne h2a.symm
        · exact hyz_ne h2a.symm
        · exact hyz_ne h2b
        · exact hzx h2
        · exact hxz_ne h2a.symm
        · exact hyz_ne h2a.symm
        · exact hxz_ne h2a.symm
      have hD'_out : ∀ u v, (u ≠ x ∧ u ≠ y ∧ u ≠ z) → (D'.adj u v ↔ D.adj u v) ∧ (D'.adj v u ↔ D.adj v u) := by
        intro u v hu
        constructor <;> (constructor <;> [rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); intro h]) <;>
          first | exact h | exact Or.inl h | exact False.elim (hu.1 rfl) | exact False.elim (hu.2.1 rfl) | exact False.elim (hu.2.2 rfl)
      have h2' : IsPartialKTree ((digraphUnderlying D').induce {v : V | v ≠ x ∧ v ≠ y ∧ v ≠ z}) 2 := by
        have hGeq : (digraphUnderlying D').induce {v : V | v ≠ x ∧ v ≠ y ∧ v ≠ z} =
            (digraphUnderlying D).induce {v : V | v ≠ x ∧ v ≠ y ∧ v ≠ z} := by
          ext u v
          have hu := hD'_out u.1 v.1 u.2
          simp only [SimpleGraph.induce_adj, digraphUnderlying, Digraph.undirAdj, hu.1, hu.2]
        rw [hGeq]
        exact isPartialKTree_induce_congr (fun v => by
          change (v ≠ a ∧ v ≠ b ∧ v ≠ c) ↔ (v ≠ x ∧ v ≠ y ∧ v ≠ z)
          exact (hmem_iff v).symm) h2
      have hF' : fullContact D' x y z = fullContact D a b c := by
        ext v
        simp only [fullContact, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hvx, hvy, hvz, h1, h2', h3'⟩
          have hvabc := (hmem_iff v).mp ⟨hvx, hvy, hvz⟩
          have hconv : ∀ w, D'.undirAdj v w ↔ D.undirAdj v w := fun w => by
            have h := hD'_out v w ⟨hvx, hvy, hvz⟩; simp [Digraph.undirAdj, h.1, h.2]
          refine ⟨hvabc.1, hvabc.2.1, hvabc.2.2, ?_, ?_, ?_⟩
          · have ha : a ∈ ({x, y, z} : Finset V) := by rw [hset]; simp
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact (hconv _).mp h1
            · rcases Finset.mem_insert.mp ha with rfl | ha
              · exact (hconv _).mp h2'
              · rw [Finset.mem_singleton.mp ha]; exact (hconv _).mp h3'
          · have hb : b ∈ ({x, y, z} : Finset V) := by rw [hset]; simp
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact (hconv _).mp h1
            · rcases Finset.mem_insert.mp hb with rfl | hb
              · exact (hconv _).mp h2'
              · rw [Finset.mem_singleton.mp hb]; exact (hconv _).mp h3'
          · have hc : c ∈ ({x, y, z} : Finset V) := by rw [hset]; simp
            rcases Finset.mem_insert.mp hc with rfl | hc
            · exact (hconv _).mp h1
            · rcases Finset.mem_insert.mp hc with rfl | hc
              · exact (hconv _).mp h2'
              · rw [Finset.mem_singleton.mp hc]; exact (hconv _).mp h3'
        · rintro ⟨hva, hvb, hvc, h1, h2', h3'⟩
          have hvxyz := (hmem_iff v).mpr ⟨hva, hvb, hvc⟩
          have hconv : ∀ w, D'.undirAdj v w ↔ D.undirAdj v w := fun w => by
            have h := hD'_out v w hvxyz; simp [Digraph.undirAdj, h.1, h.2]
          refine ⟨hvxyz.1, hvxyz.2.1, hvxyz.2.2, ?_, ?_, ?_⟩
          · have hx : x ∈ ({a, b, c} : Finset V) := by rw [← hset]; simp
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact (hconv _).mpr h1
            · rcases Finset.mem_insert.mp hx with rfl | hx
              · exact (hconv _).mpr h2'
              · rw [Finset.mem_singleton.mp hx]; exact (hconv _).mpr h3'
          · have hy : y ∈ ({a, b, c} : Finset V) := by rw [← hset]; simp
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact (hconv _).mpr h1
            · rcases Finset.mem_insert.mp hy with rfl | hy
              · exact (hconv _).mpr h2'
              · rw [Finset.mem_singleton.mp hy]; exact (hconv _).mpr h3'
          · have hz : z ∈ ({a, b, c} : Finset V) := by rw [← hset]; simp
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact (hconv _).mpr h1
            · rcases Finset.mem_insert.mp hz with rfl | hz
              · exact (hconv _).mpr h2'
              · rw [Finset.mem_singleton.mp hz]; exact (hconv _).mpr h3'
      have hFindep' : ∀ u ∈ fullContact D' x y z, ∀ v ∈ fullContact D' x y z, ¬ D'.undirAdj u v := by
        intro u hu v hv
        have hu_out : u ≠ x ∧ u ≠ y ∧ u ≠ z := by
          rcases (Finset.mem_filter.mp hu).2 with ⟨h1, h2', h3', _⟩; exact ⟨h1, h2', h3'⟩
        have hconv := hD'_out u v hu_out
        rw [hF'] at hu hv
        intro hadj
        rcases hadj with h | h
        · exact hFindep u hu v hv (Or.inl (hconv.1.mp h))
        · exact hFindep u hu v hv (Or.inr (hconv.2.mp h))
      obtain ⟨_, hcov'⟩ := transitive_threeApex_indepF_349_146 hOr'
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h2' hFindep'
      have hcov : D.HasFracAcyclicCover (39 / 16) :=
        hasFracAcyclicCover_mono_weight (hasFracAcyclicCover_of_sub hsub hcov') (by norm_num)
      exact ⟨by convert hasRandomDAG_of_hasFracAcyclicCover hcov using 1; norm_num, hcov⟩

end ThreeApexPartialTwoTrees

/-! ## Section 3: All Oriented Partial `4`-Trees Possess a `(7, 3)`-Dicoloring (`vecChiF ≤ 7 / 3`) -/

section PartialFourTrees

/-- Base-16 digit extraction lemma: if `∀ d : Fin 16, a d < 16`, then
`(∑ d : Fin 16, a d * 16^d) / 16^k % 16 = a k`. -/
private lemma base16_digit_unique (a b : Fin 16 → ℕ)
    (ha : ∀ d, a d < 16) (hb : ∀ d, b d < 16)
    (heq : ∑ d : Fin 16, a d * 16 ^ d.val = ∑ d : Fin 16, b d * 16 ^ d.val) :
    a = b := by
  have hdigit : ∀ (f : Fin 16 → ℕ), (∀ d, f d < 16) → ∀ k : Fin 16,
      ((∑ d : Fin 16, f d * 16 ^ d.val) / 16 ^ k.val) % 16 = f k := by
    intro f hf k
    let S_lt := Finset.univ.filter (fun d : Fin 16 => d.val < k.val)
    let S_gt := Finset.univ.filter (fun d : Fin 16 => k.val < d.val)
    have hsplit : ∑ d : Fin 16, f d * 16 ^ d.val =
        (∑ d ∈ S_lt, f d * 16 ^ d.val) + f k * 16 ^ k.val +
        (∑ d ∈ S_gt, f d * 16 ^ d.val) := by
      have h1 : (Finset.univ : Finset (Fin 16)) = S_lt ∪ insert k S_gt := by
        ext d; simp only [S_lt, S_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy d.val k.val with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr h)
      have hd1 : Disjoint S_lt (insert k S_gt) := by
        rw [Finset.disjoint_left]; intro d hd1 hd2
        have hlt := (Finset.mem_filter.mp hd1).2
        rcases Finset.mem_insert.mp hd2 with rfl | hd2
        · omega
        · have := (Finset.mem_filter.mp hd2).2; omega
      have hnk : k ∉ S_gt := fun h => lt_irrefl _ (Finset.mem_filter.mp h).2
      conv_lhs => rw [h1]
      rw [Finset.sum_union hd1, Finset.sum_insert hnk]
      omega
    have hlt_bound : ∑ d ∈ S_lt, f d * 16 ^ d.val < 16 ^ k.val := by
      have hsum_le : ∑ d ∈ S_lt, f d * 16 ^ d.val ≤ ∑ d ∈ Finset.range k.val, 15 * 16 ^ d := by
        calc ∑ d ∈ S_lt, f d * 16 ^ d.val
            ≤ ∑ d ∈ S_lt, 15 * 16 ^ d.val :=
              Finset.sum_le_sum fun d _ => Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hf d))
          _ = ∑ m ∈ Finset.range k.val, 15 * 16 ^ m := by
              refine Finset.sum_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
              · intro d hd; exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
              · intro d1 _ d2 _ h; exact Fin.ext h
              · intro m hm
                have hm' := Finset.mem_range.mp hm
                exact ⟨⟨m, lt_trans hm' k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
              · intro _ _; rfl
      have hgeom : ∀ n : ℕ, ∑ m ∈ Finset.range n, 15 * 16 ^ m + 1 = 16 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have := hgeom k.val
      omega
    have hgt_dvd : ∃ q : ℕ, ∑ d ∈ S_gt, f d * 16 ^ d.val = q * 16 * 16 ^ k.val := by
      refine ⟨∑ d ∈ S_gt, f d * 16 ^ (d.val - (k.val + 1)), ?_⟩
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hlt : k.val < d.val := (Finset.mem_filter.mp hd).2
      have hexp : d.val = (d.val - (k.val + 1)) + 1 + k.val := by omega
      conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
      ring
    obtain ⟨q, hq⟩ := hgt_dvd
    rw [hsplit, hq]
    have hpos : 0 < 16 ^ k.val := Nat.pow_pos (by norm_num)
    have hrew : (∑ d ∈ S_lt, f d * 16 ^ d.val) + f k * 16 ^ k.val + q * 16 * 16 ^ k.val =
        (∑ d ∈ S_lt, f d * 16 ^ d.val) + 16 ^ k.val * (f k + q * 16) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt_bound, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf k)]
  funext k
  rw [← hdigit a ha k, ← hdigit b hb k, heq]

/-- Histogram equality on `Fin 7 → Fin 16` guarantees a color permutation `σ : Fin 7 ≃ Fin 7`. -/
private lemma hist_eq_imp_exists_perm (f g : Fin 7 → Fin 16)
    (heq : ∑ c : Fin 7, 16 ^ (f c).val = ∑ c : Fin 7, 16 ^ (g c).val) :
    ∃ σ : Fin 7 ≃ Fin 7, ∀ c : Fin 7, f (σ c) = g c := by
  let cntF : Fin 16 → ℕ := fun d => (Finset.univ.filter (fun c : Fin 7 => f c = d)).card
  let cntG : Fin 16 → ℕ := fun d => (Finset.univ.filter (fun c : Fin 7 => g c = d)).card
  have hsum_cnt : ∀ h : Fin 7 → Fin 16,
      ∑ c : Fin 7, 16 ^ (h c).val =
        ∑ d : Fin 16, (Finset.univ.filter (fun c : Fin 7 => h c = d)).card * 16 ^ d.val := by
    intro h
    rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := (Finset.univ : Finset (Fin 16)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hconst : ∑ c ∈ Finset.univ.filter (fun c : Fin 7 => h c = d), 16 ^ (h c).val =
        ∑ _ ∈ Finset.univ.filter (fun c : Fin 7 => h c = d), 16 ^ d.val :=
      Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
  have hcnt_lt : ∀ h : Fin 7 → Fin 16, ∀ d : Fin 16,
      (Finset.univ.filter (fun c : Fin 7 => h c = d)).card < 16 := fun h d =>
    lt_of_le_of_lt (Finset.card_le_univ _) (by decide)
  have hcnt_eq : cntF = cntG := by
    apply base16_digit_unique cntF cntG (hcnt_lt f) (hcnt_lt g)
    rw [← hsum_cnt f, ← hsum_cnt g, heq]
  have hfib_eq : ∀ d : Fin 16,
      Nonempty ({c : Fin 7 // g c = d} ≃ {c : Fin 7 // f c = d}) := by
    intro d
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (congrFun hcnt_eq d).symm
  let eFib (d : Fin 16) : {c : Fin 7 // g c = d} ≃ {c : Fin 7 // f c = d} :=
    Classical.choice (hfib_eq d)
  let σ : Fin 7 ≃ Fin 7 :=
    (Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨σ, fun c => ?_⟩
  change f (eFib (g c) ⟨c, rfl⟩).1 = g c
  exact (eFib (g c) ⟨c, rfl⟩).2

/-- State invariant on `(Fin 4 → Fin 4 → Prop) × (Fin 4 → Finset (Fin 7))` backed by the
`211`-state pure-kernel finite automaton `PartialFourTreesCert`. -/
private def Inv4 (T : Fin 4 → Fin 4 → Prop) (col : Fin 4 → Finset (Fin 7)) : Prop :=
  ∃ (k : Fin numStates) (π : Fin 4 ≃ Fin 4) (rev : Bool) (σ : Fin 7 ≃ Fin 7),
    (∀ a b : Fin 4, a ≠ b →
      ((if rev then T (π b) (π a) else T (π a) (π b)) ↔ repAdj (stateRep k.val) a.val b.val = true)) ∧
    (∀ (i : Fin 4) (c : Fin 7),
      c ∈ col (π i) ↔ (stateMask k.val (σ c).val >>> i.val) % 2 = 1)

/-- Helper decoding an arbitrary `4`-tournament `T` into its `6`-bit integer code in `0..63`. -/
private noncomputable def tourCode (T : Fin 4 → Fin 4 → Prop) : ℕ :=
  (if T 0 1 then 1 else 0) + (if T 0 2 then 2 else 0) + (if T 0 3 then 4 else 0) +
  (if T 1 2 then 8 else 0) + (if T 1 3 then 16 else 0) + (if T 2 3 then 32 else 0)

private lemma tourCode_lt (T : Fin 4 → Fin 4 → Prop) : tourCode T < 64 := by
  dsimp only [tourCode]; split_ifs <;> omega

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · exact ⟨fun _ heq => by subst heq; simp at h, fun _ => rfl⟩
  · have heq := Nat.beq_eq.mp h
    exact ⟨fun hf => Bool.noConfusion hf, fun hne => False.elim (hne heq)⟩

private lemma codeAdj_tourCode {T : Fin 4 → Fin 4 → Prop} (hT : IsTournamentOn T)
    (a b : Fin 4) (hab : a ≠ b) :
    (codeAdj (tourCode T) a.val b.val = true) ↔ T a b := by
  have hlt : ∀ (i j : Fin 4), i < j → ((tourCode T >>> pairBit i.val j.val) % 2 = 1 ↔ T i j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (simp at hij)
    all_goals
      simp only [tourCode, pairBit, Nat.shiftRight_eq_div_pow]
      split_ifs <;> simp_all
  rcases lt_or_gt_of_ne hab with h | h
  · have hlt_val : a.val < b.val := h
    have hblt : Nat.blt a.val b.val = true := Nat.blt_eq.mpr hlt_val
    simp only [codeAdj, hblt, ↓reduceIte, Nat.beq_eq]
    exact hlt a b h
  · have hlt_val : b.val < a.val := h
    have hblt1 : Nat.blt a.val b.val = false := by
      cases hb : Nat.blt a.val b.val
      · rfl
      · have := Nat.blt_eq.mp hb; omega
    have hblt2 : Nat.blt b.val a.val = true := Nat.blt_eq.mpr hlt_val
    simp only [codeAdj, hblt1, Bool.false_eq_true, ↓reduceIte, hblt2, Nat.beq_eq]
    rw [hT.2 a b hab]
    have hmod : (tourCode T >>> pairBit b.val a.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hiff := hlt b a h
    constructor
    · intro h0 hba; have := hiff.mpr hba; omega
    · intro hnba; by_contra hne; exact hnba (hiff.mp (by omega))

/-- Helper turning a pairwise-distinct `Fin 4 → Fin 4` map into an `Equiv.Perm (Fin 4)`. -/
private noncomputable def equivOfInjFin4 (f : Fin 4 → Fin 4) (hinj : Function.Injective f) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma fin4_inj_of_pairwise {f : Fin 4 → ℕ}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h03 : f 0 ≠ f 3)
    (h12 : f 1 ≠ f 2) (h13 : f 1 ≠ f 3) (h23 : f 2 ≠ f 3) :
    Function.Injective f := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private lemma bit_extract4 (i : Fin 4) (b0 b1 b2 b3 : ℕ)
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2) (hb3 : b3 < 2) :
    (((b0 + 2 * b1 + 4 * b2 + 8 * b3) >>> i.val) % 2 = 1) ↔
      ((match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) = 1) := by
  fin_cases i <;>
    (interval_cases b0 <;> interval_cases b1 <;> interval_cases b2 <;> interval_cases b3 <;> decide)

/-- **Paper 1 Flagship Theorem (`§4.1`) — All Oriented Partial `4`-Trees Possess a `(7, 3)`-Dicoloring:**
Every orientation of every finite partial `4`-tree (equivalently, treewidth `≤ 4`) admits a
`(7, 3)`-dicoloring. Proved via `DirectedTreewidth.kTree_cliqueExtension_dicoloring` backed by the
`211`-state pure-kernel `decide +kernel` automaton (`PartialFourTreesCert`). -/
theorem partialFourTree_seven_three_dicoloring [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (h4 : IsPartialKTree (digraphUnderlying D) 4) :
    HasPBDicoloring D 7 3 := by
  have hStAll : ∀ k < numStates, checkStateValid k = true := by
    have h := (Bool.and_eq_true ..).mp p4t_check_states |>.1
    exact allLt_elim h
  have hRepInit : ∀ r < 3, repInitIdx r < numStates ∧ stateRep (repInitIdx r) = r := by
    have h := (Bool.and_eq_true ..).mp p4t_check_states |>.2
    intro r hr
    have h1 := allLt_elim h r hr
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1
    exact h1
  refine kTree_cliqueExtension_dicoloring (k := 4) (p := 7) (b := 3) (by omega) Inv4 ?_ ?_ ?_ hOr h4
  · -- (a) Inhabitation on every `4`-tournament via `p4t_check_tourIso`.
    intro T hT
    let t := tourCode T
    have ht_lt : t < 64 := tourCode_lt T
    have hchk := allLt_elim p4t_check_tourIso t ht_lt
    simp only [checkTourIso, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_beq_false_iff] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hr_lt, hp01⟩, hp02⟩, hp03⟩, hp12⟩, hp13⟩, hp23⟩, hiso⟩
    let pf : Fin 4 → Fin 4 := fun i => ⟨tourIsoPerm t i.val, Nat.mod_lt _ (by omega)⟩
    have hpf_inj : Function.Injective pf := by
      intro a b hab
      have hval : tourIsoPerm t a.val = tourIsoPerm t b.val := congrArg Fin.val hab
      fin_cases a <;> fin_cases b <;> simp_all
    let π := equivOfInjFin4 pf hpf_inj
    let rev : Bool := tourIsoFlip t != 0
    obtain ⟨hk_lt, hk_rep⟩ := hRepInit (tourIsoRep t) hr_lt
    let k : Fin numStates := ⟨repInitIdx (tourIsoRep t), hk_lt⟩
    let col : Fin 4 → Finset (Fin 7) := fun v =>
      Finset.univ.filter (fun c : Fin 7 => (stateMask k.val c.val >>> (π.symm v).val) % 2 = 1)
    refine ⟨col, k, π, rev, Equiv.refl (Fin 7), ?_, ?_⟩
    · intro a b hab
      have h1 := allLt_elim (allLt_elim hiso a.val a.isLt) b.val b.isLt
      have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hbeq_f : Nat.beq a.val b.val = false := nat_beq_false_iff.mpr hne_val
      simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h1
      have hpa : (π a).val = tourIsoPerm t a.val := rfl
      have hpb : (π b).val = tourIsoPerm t b.val := rfl
      have hpab : π a ≠ π b := fun h => hab (π.injective h)
      have hfl_cases : tourIsoFlip t = 0 ∨ tourIsoFlip t = 1 := by
        have : tourIsoFlip t < 2 := Nat.mod_lt _ (by omega); omega
      rw [hk_rep]
      rcases hfl_cases with hfl | hfl
      · have hrev_f : rev = false := by simp [rev, hfl]
        have hfl_eq : Nat.beq (tourIsoFlip t) 0 = true := by rw [hfl]; rfl
        simp only [hfl_eq, ↓reduceIte] at h1
        rw [hrev_f]; simp only [Bool.false_eq_true, ↓reduceIte, ← h1, ← hpa, ← hpb]
        exact (codeAdj_tourCode hT (π a) (π b) hpab).symm
      · have hrev_t : rev = true := by simp [rev, hfl]
        have hfl_ne : Nat.beq (tourIsoFlip t) 0 = false := by rw [hfl]; rfl
        simp only [hfl_ne, Bool.false_eq_true, ↓reduceIte] at h1
        rw [hrev_t]; simp only [↓reduceIte, ← h1, ← hpa, ← hpb]
        exact (codeAdj_tourCode hT (π b) (π a) hpab.symm).symm
    · intro i c
      simp [col]
  · -- (b) Validity (`card = 3` and no monochromatic directed triangles) via `p4t_check_states`.
    intro T col hT ⟨k, π, rev, σ, hTiso, hcol⟩
    have hchk := hStAll k.val k.isLt
    simp only [checkStateValid, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨_, hdeg⟩, hnotri⟩
    constructor
    · intro v
      let i := π.symm v
      have hvi : π i = v := π.apply_symm_apply v
      have hdi := allLt_elim hdeg i.val i.isLt
      simp only [Nat.beq_eq] at hdi
      have hcard_eq : (col v).card =
          ∑ c : Fin 7, ((stateMask k.val (σ c).val >>> i.val) % 2) := by
        rw [← hvi]
        have h1 : (col (π i)).card = ∑ c : Fin 7, if c ∈ col (π i) then 1 else 0 := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl
        rw [h1]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hmod : (stateMask k.val (σ c).val >>> i.val) % 2 < 2 := Nat.mod_lt _ (by omega)
        by_cases hc : c ∈ col (π i)
        · simp only [hc, ↓reduceIte]; exact ((hcol i c).mp hc).symm
        · simp only [hc, ↓reduceIte]
          have hne : (stateMask k.val (σ c).val >>> i.val) % 2 ≠ 1 := fun h => hc ((hcol i c).mpr h)
          omega
      rw [hcard_eq, Equiv.sum_comp σ (fun c : Fin 7 => (stateMask k.val c.val >>> i.val) % 2),
        Fin.sum_univ_seven]
      exact hdi
    · intro x y z hxy hyz hzx c ⟨hcx, hcy, hcz⟩
      let a := π.symm x; let b := π.symm y; let d := π.symm z
      have hxa : π a = x := π.apply_symm_apply x
      have hyb : π b = y := π.apply_symm_apply y
      have hzd : π d = z := π.apply_symm_apply z
      have hab : a ≠ b := fun h => hT.1 y (by rw [← hxa, h, hyb] at hxy; exact hxy)
      have hbd : b ≠ d := fun h => hT.1 z (by rw [← hyb, h, hzd] at hyz; exact hyz)
      have hda : d ≠ a := fun h => hT.1 x (by rw [← hzd, h, hxa] at hzx; exact hzx)
      have hma : (stateMask k.val (σ c).val >>> a.val) % 2 = 1 := (hcol a c).mp (hxa.symm ▸ hcx)
      have hmb : (stateMask k.val (σ c).val >>> b.val) % 2 = 1 := (hcol b c).mp (hyb.symm ▸ hcy)
      have hmd : (stateMask k.val (σ c).val >>> d.val) % 2 = 1 := (hcol d c).mp (hzd.symm ▸ hcz)
      cases rev
      · have r1 : repAdj (stateRep k.val) a.val b.val = true :=
          (hTiso a b hab).mp (by simpa [hxa, hyb] using hxy)
        have r2 : repAdj (stateRep k.val) b.val d.val = true :=
          (hTiso b d hbd).mp (by simpa [hyb, hzd] using hyz)
        have r3 : repAdj (stateRep k.val) d.val a.val = true :=
          (hTiso d a hda).mp (by simpa [hzd, hxa] using hzx)
        have hnt := allLt_elim (allLt_elim (allLt_elim (allLt_elim hnotri (σ c).val (σ c).isLt)
          a.val a.isLt) b.val b.isLt) d.val d.isLt
        simp [hma, hmb, hmd, r1, r2, r3] at hnt
      · have r1 : repAdj (stateRep k.val) b.val a.val = true :=
          (hTiso b a hab.symm).mp (by simpa [hxa, hyb] using hxy)
        have r2 : repAdj (stateRep k.val) d.val b.val = true :=
          (hTiso d b hbd.symm).mp (by simpa [hyb, hzd] using hyz)
        have r3 : repAdj (stateRep k.val) a.val d.val = true :=
          (hTiso a d hda.symm).mp (by simpa [hzd, hxa] using hzx)
        have hnt := allLt_elim (allLt_elim (allLt_elim (allLt_elim hnotri (σ c).val (σ c).isLt)
          b.val b.isLt) a.val a.isLt) d.val d.isLt
        simp [hma, hmb, hmd, r1, r2, r3] at hnt
  · -- (c) Extension closure via `p4t_check_transitions`, `p4t_check_ok`, `p4t_check_facets`, `p4t_check_f4_remap`.
    intro T col hT ⟨k, π, rev, σ, hTiso, hcol⟩ dir
    let bitDir : Fin 4 → Bool := fun a => if rev then !(dir (π a)) else dir (π a)
    let pat : ℕ :=
      (if bitDir 0 then 1 else 0) + (if bitDir 1 then 2 else 0) +
      (if bitDir 2 then 4 else 0) + (if bitDir 3 then 8 else 0)
    have hpat_lt : pat < 16 := by dsimp only [pat]; split_ifs <;> omega
    have hpat_bit : ∀ a : Fin 4, ((pat >>> a.val) % 2 = 1) ↔ bitDir a = true := by
      intro a
      fin_cases a <;>
        (dsimp only [pat]; cases h0 : bitDir 0 <;> cases h1 : bitDir 1 <;> cases h2 : bitDir 2 <;> cases h3 : bitDir 3 <;>
          simp [h0, h1, h2, h3])
    have hpat_bit0 : ∀ a : Fin 4, ((pat >>> a.val) % 2 = 0) ↔ bitDir a = false := by
      intro a
      have hmod : (pat >>> a.val) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hb := hpat_bit a
      cases hbd : bitDir a
      · rw [hbd] at hb; simp only [Bool.false_eq_true, iff_false] at hb; simp; omega
      · rw [hbd] at hb; simp only [iff_true] at hb; simp [hb]
    have htr := allLt_elim (allLt_elim p4t_check_transitions k.val k.isLt) pat hpat_lt
    -- Unpack `checkOneTrans k.val pat = true`.
    dsimp only [checkOneTrans] at htr
    simp only [Bool.and_eq_true] at htr
    rcases htr with ⟨⟨⟨⟨⟨⟨⟨hord_ab, hord_bc⟩, hord_c7⟩, ⟨⟨hokA, hokB⟩, hokC⟩⟩, hf0⟩, hf1⟩, hf2⟩, hf3⟩
    have ha_lt_b : witCol0 k.val pat < witCol1 k.val pat := by
      simpa [witCol0, witCol1, witRaw, Nat.blt_eq] using hord_ab
    have hb_lt_c : witCol1 k.val pat < witCol2 k.val pat := by
      simpa [witCol1, witCol2, witRaw, Nat.blt_eq] using hord_bc
    have hc_lt_7 : witCol2 k.val pat < 7 := by
      simpa [witCol2, witRaw, Nat.blt_eq] using hord_c7
    let ca : Fin 7 := ⟨witCol0 k.val pat, by omega⟩
    let cb : Fin 7 := ⟨witCol1 k.val pat, by omega⟩
    let cc : Fin 7 := ⟨witCol2 k.val pat, by omega⟩
    have hcab : ca ≠ cb := fun h => by have hv := congrArg Fin.val h; dsimp only [ca, cb] at hv; omega
    have hcbc : cb ≠ cc := fun h => by have hv := congrArg Fin.val h; dsimp only [cb, cc] at hv; omega
    have hcac : ca ≠ cc := fun h => by have hv := congrArg Fin.val h; dsimp only [ca, cc] at hv; omega
    let cw : Finset (Fin 7) := {σ.symm ca, σ.symm cb, σ.symm cc}
    have hcw_mem : ∀ c : Fin 7, c ∈ cw ↔ σ c = ca ∨ σ c = cb ∨ σ c = cc := by
      intro c
      simp only [cw, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp,
             by rintro (h | h | h) <;> [left; right; right] <;>
               first | exact (Equiv.eq_symm_apply σ).mpr h | (right; exact (Equiv.eq_symm_apply σ).mpr h) | (left; exact (Equiv.eq_symm_apply σ).mpr h)⟩
    have hr_lt : stateRep k.val < 3 := by
      have hst := hStAll k.val k.isLt
      simp only [checkStateValid, Bool.and_eq_true, Nat.blt_eq] at hst
      exact hst.1.1.1.1
    refine ⟨cw, ?_, ?_, ?_⟩
    · -- `cw.card = 3`
      have h1 : σ.symm ca ≠ σ.symm cb := fun h => hcab (σ.symm.injective h)
      have h2 : σ.symm cb ≠ σ.symm cc := fun h => hcbc (σ.symm.injective h)
      have h3 : σ.symm ca ≠ σ.symm cc := fun h => hcac (σ.symm.injective h)
      rw [Finset.card_insert_of_notMem (by simp [h1, h3]),
        Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]
    · -- No monochromatic directed triangle with new vertex `w` (`p4t_check_ok`).
      intro x y hxy hdirY hdirX c ⟨hcx, hcy, hcw⟩
      let a := π.symm x; let b := π.symm y
      have hxa : π a = x := π.apply_symm_apply x
      have hyb : π b = y := π.apply_symm_apply y
      have hab : a ≠ b := fun h => hT.1 y (by rw [← hxa, h, hyb] at hxy; exact hxy)
      have hma : (stateMask k.val (σ c).val >>> a.val) % 2 = 1 := (hcol a c).mp (hxa.symm ▸ hcx)
      have hmb : (stateMask k.val (σ c).val >>> b.val) % 2 = 1 := (hcol b c).mp (hyb.symm ▸ hcy)
      have hmc_lt : stateMask k.val (σ c).val < 16 := Nat.mod_lt _ (by omega)
      have hok_c : ((okTable >>> ((stateRep k.val * 16 + pat) * 16 + stateMask k.val (σ c).val)) % 2) = 1 := by
        have hok_shift : ∀ i : ℕ, (stateMasksTable >>> (k.val * 32) >>> (2 + i * 4)) % 16 = stateMask k.val i := by
          intro i; simp only [stateMask, Nat.shiftRight_add, Nat.add_assoc]
        have hshift_ok : ∀ m : ℕ, m < 16 →
            (((okTable >>> ((stateRep k.val * 16 + pat) * 16)) % 65536) >>> m) % 2 =
              (okTable >>> ((stateRep k.val * 16 + pat) * 16 + m)) % 2 := by
          intro m hm
          rw [Nat.shiftRight_add]
          have h1 : ∀ N : ℕ, ((N % 2 ^ 16) >>> m) % 2 = (N >>> m) % 2 := by
            intro N
            simp only [Nat.shiftRight_eq_div_pow]
            have hsplit : 2 ^ 16 = 2 ^ m * 2 * 2 ^ (15 - m) := by
              rw [← pow_succ, ← pow_add]; congr 1; omega
            rw [hsplit]
            have hdiv : (N % (2 ^ m * 2 * 2 ^ (15 - m))) / 2 ^ m = (N / 2 ^ m) % (2 * 2 ^ (15 - m)) := by
              rw [mul_assoc, Nat.mod_mul_right_div_self]
            rw [hdiv, Nat.mod_mul_right_mod]
          rw [show (65536 : ℕ) = 2 ^ 16 by norm_num]
          exact h1 _
        rcases (hcw_mem c).mp hcw with h | h | h
        · rw [h]
          have h' := Nat.beq_eq.mp hokA
          rw [hok_shift] at h'
          change (((okTable >>> ((stateRep k.val * 16 + pat) * 16)) % 65536) >>> stateMask k.val ca.val) % 2 = 1 at h'
          rw [hshift_ok (stateMask k.val ca.val) (Nat.mod_lt _ (by omega))] at h'; exact h'
        · rw [h]
          have h' := Nat.beq_eq.mp hokB
          rw [hok_shift] at h'
          change (((okTable >>> ((stateRep k.val * 16 + pat) * 16)) % 65536) >>> stateMask k.val cb.val) % 2 = 1 at h'
          rw [hshift_ok (stateMask k.val cb.val) (Nat.mod_lt _ (by omega))] at h'; exact h'
        · rw [h]
          have h' := Nat.beq_eq.mp hokC
          rw [hok_shift] at h'
          change (((okTable >>> ((stateRep k.val * 16 + pat) * 16)) % 65536) >>> stateMask k.val cc.val) % 2 = 1 at h'
          rw [hshift_ok (stateMask k.val cc.val) (Nat.mod_lt _ (by omega))] at h'; exact h'
      have hok_snd := allLt_elim (allLt_elim (allLt_elim p4t_check_ok (stateRep k.val) hr_lt) pat hpat_lt)
        (stateMask k.val (σ c).val) hmc_lt
      have hok_c_beq : Nat.beq ((okTable >>> ((stateRep k.val * 16 + pat) * 16 + stateMask k.val (σ c).val)) % 2) 1 = true := by
        rw [hok_c]; rfl
      simp only [checkOkSound, hok_c_beq, ↓reduceIte] at hok_snd
      cases rev
      · have hrab : repAdj (stateRep k.val) a.val b.val = true :=
          (hTiso a b hab).mp (by simpa [hxa, hyb] using hxy)
        have hpb1 : (pat >>> b.val) % 2 = 1 := (hpat_bit b).mpr (by simpa [bitDir, hyb] using hdirY)
        have hpa0 : (pat >>> a.val) % 2 = 0 := (hpat_bit0 a).mpr (by simpa [bitDir, hxa] using hdirX)
        have hbad := allLt_elim (allLt_elim hok_snd a.val a.isLt) b.val b.isLt
        simp [hma, hmb, hrab, hpb1, hpa0] at hbad
      · have hrba : repAdj (stateRep k.val) b.val a.val = true :=
          (hTiso b a hab.symm).mp (by simpa [hxa, hyb] using hxy)
        have hpa1 : (pat >>> a.val) % 2 = 1 := (hpat_bit a).mpr (by simpa [bitDir, hxa] using hdirX)
        have hpb0 : (pat >>> b.val) % 2 = 0 := (hpat_bit0 b).mpr (by simpa [bitDir, hyb] using hdirY)
        have hbad := allLt_elim (allLt_elim hok_snd b.val b.isLt) a.val a.isLt
        simp [hma, hmb, hrba, hpa1, hpb0] at hbad
    · -- All 4 new `4`-facets satisfy `Inv4`!
      intro j'
      let j : Fin 4 := π.symm j'
      have hj' : π j = j' := π.apply_symm_apply j'
      let nk_nat := witNext k.val pat j.val
      let ch_nat := witChoice k.val pat j.val
      -- Extract `checkFacetTrans ... j.val nk_nat ch_nat = true` from `hf0..hf3`.
      let eM (ci : ℕ) : ℕ :=
        if ci = ca.val ∨ ci = cb.val ∨ ci = cc.val then stateMask k.val ci + 16 else stateMask k.val ci
      have hfj : checkFacetTrans (stateRep k.val) pat (eM 0) (eM 1) (eM 2) (eM 3) (eM 4) (eM 5) (eM 6)
          j.val nk_nat ch_nat = true := by
        have heq_e : ∀ ci : ℕ,
            (match Nat.beq (witCol0 k.val pat) ci || Nat.beq (witCol1 k.val pat) ci || Nat.beq (witCol2 k.val pat) ci with
             | true => ((stateMasksTable >>> (k.val * 32)) >>> (2 + ci * 4)) % 16 + 16
             | false => ((stateMasksTable >>> (k.val * 32)) >>> (2 + ci * 4)) % 16) = eM ci := by
          intro ci
          have hsm : ((stateMasksTable >>> (k.val * 32)) >>> (2 + ci * 4)) % 16 = stateMask k.val ci := by
            simp only [stateMask, Nat.shiftRight_add, Nat.add_assoc]
          rw [hsm]
          dsimp only [eM, ca, cb, cc]
          by_cases h : ci = witCol0 k.val pat ∨ ci = witCol1 k.val pat ∨ ci = witCol2 k.val pat
          · simp only [h, ↓reduceIte]
            rcases h with rfl | rfl | rfl <;> simp
          · simp only [h, ↓reduceIte]
            push Not at h
            have h1 : Nat.beq (witCol0 k.val pat) ci = false := nat_beq_false_iff.mpr (Ne.symm h.1)
            have h2 : Nat.beq (witCol1 k.val pat) ci = false := nat_beq_false_iff.mpr (Ne.symm h.2.1)
            have h3 : Nat.beq (witCol2 k.val pat) ci = false := nat_beq_false_iff.mpr (Ne.symm h.2.2)
            simp [h1, h2, h3]
        have he_val : ∀ (ci s : ℕ), s = 2 + ci * 4 →
            (match Nat.beq (witTable >>> ((k.val * 16 + pat) * 52) % 8) ci ||
                   Nat.beq (witTable >>> ((k.val * 16 + pat) * 52) >>> 3 % 8) ci ||
                   Nat.beq (witTable >>> ((k.val * 16 + pat) * 52) >>> 6 % 8) ci with
             | true => ((stateMasksTable >>> (k.val * 32)) >>> s) % 16 + 16
             | false => ((stateMasksTable >>> (k.val * 32)) >>> s) % 16) = eM ci := by
          intro ci s hs; rw [hs]; exact heq_e ci
        have hcong : ∀ (r' e0 e1 e2 e3 e4 e5 e6 jj nn cc' : ℕ),
            r' = stateRep k.val →
            e0 = eM 0 → e1 = eM 1 → e2 = eM 2 → e3 = eM 3 → e4 = eM 4 → e5 = eM 5 → e6 = eM 6 →
            jj = j.val → nn = nk_nat → cc' = ch_nat →
            checkFacetTrans r' pat e0 e1 e2 e3 e4 e5 e6 jj nn cc' = true →
            checkFacetTrans (stateRep k.val) pat (eM 0) (eM 1) (eM 2) (eM 3) (eM 4) (eM 5) (eM 6)
              j.val nk_nat ch_nat = true := by
          rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h; exact h
        have hj4 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
        rcases hj4 with hjv | hjv | hjv | hjv
        · exact hcong _ _ _ _ _ _ _ _ _ _ _ rfl
            (he_val 0 2 rfl) (he_val 1 6 rfl) (he_val 2 10 rfl) (he_val 3 14 rfl)
            (he_val 4 18 rfl) (he_val 5 22 rfl) (he_val 6 26 rfl)
            hjv.symm (by dsimp only [nk_nat, witNext, witRaw]; rw [hjv])
            (by dsimp only [ch_nat, witChoice, witRaw]; rw [hjv]) hf0
        · exact hcong _ _ _ _ _ _ _ _ _ _ _ rfl
            (he_val 0 2 rfl) (he_val 1 6 rfl) (he_val 2 10 rfl) (he_val 3 14 rfl)
            (he_val 4 18 rfl) (he_val 5 22 rfl) (he_val 6 26 rfl)
            hjv.symm (by dsimp only [nk_nat, witNext, witRaw]; rw [hjv])
            (by dsimp only [ch_nat, witChoice, witRaw]; rw [hjv]) hf1
        · exact hcong _ _ _ _ _ _ _ _ _ _ _ rfl
            (he_val 0 2 rfl) (he_val 1 6 rfl) (he_val 2 10 rfl) (he_val 3 14 rfl)
            (he_val 4 18 rfl) (he_val 5 22 rfl) (he_val 6 26 rfl)
            hjv.symm (by dsimp only [nk_nat, witNext, witRaw]; rw [hjv])
            (by dsimp only [ch_nat, witChoice, witRaw]; rw [hjv]) hf2
        · exact hcong _ _ _ _ _ _ _ _ _ _ _ rfl
            (he_val 0 2 rfl) (he_val 1 6 rfl) (he_val 2 10 rfl) (he_val 3 14 rfl)
            (he_val 4 18 rfl) (he_val 5 22 rfl) (he_val 6 26 rfl)
            hjv.symm (by dsimp only [nk_nat, witNext, witRaw]; rw [hjv])
            (by dsimp only [ch_nat, witChoice, witRaw]; rw [hjv]) hf3
      -- Unpack `checkFacetTrans = true`.
      dsimp only [checkFacetTrans] at hfj
      set tr := facetTargetRep (stateRep k.val) pat j.val ch_nat
      set pid := facetF4Id (stateRep k.val) pat j.val ch_nat
      set fl := facetFlip (stateRep k.val) pat j.val ch_nat
      have hcond_t : (Nat.blt nk_nat numStates && Nat.blt ch_nat 3 && Nat.beq (stateRepT nk_nat) tr) = true := by
        change (match Nat.blt nk_nat numStates && Nat.blt ch_nat 3 && Nat.beq (stateRepT nk_nat) tr with
          | false => false | true => _) = true at hfj
        cases hb : (Nat.blt nk_nat numStates && Nat.blt ch_nat 3 && Nat.beq (stateRepT nk_nat) tr)
        · rw [hb] at hfj; exact Bool.noConfusion hfj
        · rfl
      have hhist_eq :
          16 ^ ((remapTable >>> (pid * 128 + eM 0 * 4)) % 16) +
          16 ^ ((remapTable >>> (pid * 128 + eM 1 * 4)) % 16) +
          16 ^ ((remapTable >>> (pid * 128 + eM 2 * 4)) % 16) +
          16 ^ ((remapTable >>> (pid * 128 + eM 3 * 4)) % 16) +
          16 ^ ((remapTable >>> (pid * 128 + eM 4 * 4)) % 16) +
          16 ^ ((remapTable >>> (pid * 128 + eM 5 * 4)) % 16) +
          16 ^ ((remapTable >>> (pid * 128 + eM 6 * 4)) % 16) = stateHistT nk_nat := by
        change (match Nat.blt nk_nat numStates && Nat.blt ch_nat 3 && Nat.beq (stateRepT nk_nat) tr with
          | false => false | true => _) = true at hfj
        rw [hcond_t] at hfj
        exact Nat.beq_eq.mp hfj
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcond_t
      rcases hcond_t with ⟨⟨hnk_lt, hch_lt⟩, hnr_eq⟩
      let nk : Fin numStates := ⟨nk_nat, hnk_lt⟩
      -- Get state consistency for `nk`, facet soundness for `(r, pat, j, ch)`, and remap soundness for `pid`.
      have hnk_st := hStAll nk_nat hnk_lt
      simp only [checkStateValid, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hnk_st
      have hnk_rep_eq : stateRep nk_nat = tr := hnk_st.1.1.1.2.symm.trans hnr_eq
      have hnk_hist_eq : stateHistT nk_nat =
          16 ^ stateMask nk_nat 0 + 16 ^ stateMask nk_nat 1 + 16 ^ stateMask nk_nat 2 +
          16 ^ stateMask nk_nat 3 + 16 ^ stateMask nk_nat 4 + 16 ^ stateMask nk_nat 5 +
          16 ^ stateMask nk_nat 6 := hnk_st.1.1.2
      have hfsnd := allLt_elim (allLt_elim (allLt_elim (allLt_elim p4t_check_facets
        (stateRep k.val) hr_lt) pat hpat_lt) j.val j.isLt) ch_nat hch_lt
      simp only [checkFacetSound, Bool.and_eq_true, Nat.blt_eq] at hfsnd
      rcases hfsnd with ⟨⟨⟨_, hpid_lt⟩, hne_j⟩, hfiso⟩
      have hrm := allLt_elim p4t_check_f4_remap pid hpid_lt
      simp only [checkF4Remap, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_beq_false_iff] at hrm
      rcases hrm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf0_5, hf1_5⟩, hf2_5⟩, hf3_5⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hrm_map⟩
      -- Build the facet vertex map `f : Fin 4 → Fin 5` and pull it back through `Φ` and `facetMap j'`.
      have hf_lt5 : ∀ a : Fin 4, f4Entry pid a.val < 5 := fun a => by fin_cases a <;> assumption
      have hf_ne_j : ∀ a : Fin 4, f4Entry pid a.val ≠ j.val := fun a => by
        have h := allLt_elim hne_j a.val a.isLt
        simp only [Bool.not_eq_true', nat_beq_false_iff] at h
        exact h
      have hf_inj : Function.Injective (fun a : Fin 4 => f4Entry pid a.val) :=
        fin4_inj_of_pairwise (f := fun a : Fin 4 => f4Entry pid a.val) h01 h02 h03 h12 h13 h23
      -- Define `π_new : Fin 4 ≃ Fin 4` so that `facetMap j' (π_new a) = Φ (f a)`, where `Φ(u<4) = (π u).castSucc`, `Φ(4) = last 4`.
      let π_new_fn : Fin 4 → Fin 4 := fun a =>
        if h4' : f4Entry pid a.val < 4 then π ⟨f4Entry pid a.val, h4'⟩ else j'
      have hπnew_inj : Function.Injective π_new_fn := by
        intro a b hab
        dsimp only [π_new_fn] at hab
        split_ifs at hab with ha hb hb
        · have hEq : (⟨f4Entry pid a.val, ha⟩ : Fin 4) = ⟨f4Entry pid b.val, hb⟩ := π.injective hab
          exact hf_inj (congrArg Fin.val hEq)
        · rw [← hj'] at hab
          exact False.elim (hf_ne_j a (congrArg Fin.val (π.injective hab)))
        · rw [← hj'] at hab
          exact False.elim (hf_ne_j b (congrArg Fin.val (π.injective hab.symm)))
        · have ha4 : f4Entry pid a.val = 4 := by have := hf_lt5 a; omega
          have hb4 : f4Entry pid b.val = 4 := by have := hf_lt5 b; omega
          exact hf_inj (ha4.trans hb4.symm)
      let π_new : Fin 4 ≃ Fin 4 := equivOfInjFin4 π_new_fn hπnew_inj
      let rev_new : Bool := xor rev (fl != 0)
      -- Verify `extTour T dir (facetMap j' (π_new a)) (facetMap j' (π_new b))` matches `extAdj`.
      have hfacet_eq_ext : ∀ a b : Fin 4, a ≠ b →
          ((if rev then extTour T dir (facetMap j' (π_new b)) (facetMap j' (π_new a))
            else extTour T dir (facetMap j' (π_new a)) (facetMap j' (π_new b))) ↔
           extAdj (stateRep k.val) pat (f4Entry pid a.val) (f4Entry pid b.val) = true) := by
        intro a b hab
        have hfm : ∀ u : Fin 4,
            facetMap j' (π_new u) =
              if hu : f4Entry pid u.val < 4 then (π ⟨f4Entry pid u.val, hu⟩).castSucc else Fin.last 4 := by
          intro u
          dsimp only [facetMap]
          rw [show π_new u = π_new_fn u from Equiv.ofBijective_apply _ _ u]
          dsimp only [π_new_fn]
          by_cases hu : f4Entry pid u.val < 4
          · simp only [hu, ↓reduceDIte]
            have hne : π ⟨f4Entry pid u.val, hu⟩ ≠ j' := fun hEq => by
              rw [← hj'] at hEq
              exact hf_ne_j u (congrArg Fin.val (π.injective hEq))
            simp only [hne, ↓reduceIte]
          · simp only [hu, ↓reduceDIte, ↓reduceIte]
        rw [hfm a, hfm b]
        have ha5 := hf_lt5 a; have hb5 := hf_lt5 b
        by_cases ha4 : f4Entry pid a.val < 4 <;> by_cases hb4 : f4Entry pid b.val < 4 <;>
          simp only [ha4, hb4, ↓reduceDIte]
        · -- Both `< 4`
          let ua : Fin 4 := ⟨f4Entry pid a.val, ha4⟩
          let ub : Fin 4 := ⟨f4Entry pid b.val, hb4⟩
          have huab : ua ≠ ub := fun h => hab (hf_inj (congrArg Fin.val h))
          have hext_simp : ∀ x y : Fin 4, extTour T dir x.castSucc y.castSucc = T x y := by
            intro x y; simp [extTour, x.isLt, y.isLt]
          have hea : extAdj (stateRep k.val) pat (f4Entry pid a.val) (f4Entry pid b.val) =
              repAdj (stateRep k.val) ua.val ub.val := by
            simp [extAdj, Nat.blt_eq, ha4, hb4, ua, ub]
          rw [hea]
          cases rev
          · simpa [hext_simp] using hTiso ua ub huab
          · simpa [hext_simp] using hTiso ua ub huab
        · -- `a < 4`, `b = 4`
          have hb4eq : f4Entry pid b.val = 4 := by omega
          let ua : Fin 4 := ⟨f4Entry pid a.val, ha4⟩
          have hea : extAdj (stateRep k.val) pat (f4Entry pid a.val) (f4Entry pid b.val) =
              Nat.beq ((pat >>> ua.val) % 2) 1 := by
            simp [extAdj, Nat.blt_eq, ha4, hb4eq, ua]
          rw [hea, Nat.beq_eq, hpat_bit ua]
          cases rev
          · simp [extTour, bitDir, ua]
          · simp [extTour, bitDir, ua]
        · -- `a = 4`, `b < 4`
          have ha4eq : f4Entry pid a.val = 4 := by omega
          let ub : Fin 4 := ⟨f4Entry pid b.val, hb4⟩
          have hea : extAdj (stateRep k.val) pat (f4Entry pid a.val) (f4Entry pid b.val) =
              Nat.beq ((pat >>> ub.val) % 2) 0 := by
            simp [extAdj, Nat.blt_eq, ha4eq, hb4, ub]
          rw [hea, Nat.beq_eq, hpat_bit0 ub]
          cases rev
          · simp [extTour, bitDir, ub]
          · simp [extTour, bitDir, ub]
        · -- Both `= 4`, impossible since `a ≠ b` and `f` is injective!
          have ha4eq : f4Entry pid a.val = 4 := by omega
          have hb4eq : f4Entry pid b.val = 4 := by omega
          exact False.elim (hab (hf_inj (ha4eq.trans hb4eq.symm)))
      -- Match histograms via `hist_eq_imp_exists_perm` to get `σ_new : Fin 7 ≃ Fin 7`!
      let newCol : Fin 4 → Finset (Fin 7) := fun x => if x = j' then cw else col x
      let fMask : Fin 7 → Fin 16 := fun c =>
        ⟨(remapTable >>> (pid * 128 + eM (σ c).val * 4)) % 16, Nat.mod_lt _ (by omega)⟩
      let gMask : Fin 7 → Fin 16 := fun c =>
        ⟨stateMask nk_nat c.val, Nat.mod_lt _ (by omega)⟩
      have hfg_hist : ∑ c : Fin 7, 16 ^ (fMask c).val = ∑ c : Fin 7, 16 ^ (gMask c).val := by
        rw [Equiv.sum_comp σ (fun ci : Fin 7 => 16 ^ ((remapTable >>> (pid * 128 + eM ci.val * 4)) % 16)),
          Fin.sum_univ_seven, Fin.sum_univ_seven]
        exact hhist_eq.trans hnk_hist_eq
      obtain ⟨σ_inv, hσ_inv⟩ := hist_eq_imp_exists_perm fMask gMask hfg_hist
      let σ_new : Fin 7 ≃ Fin 7 := σ_inv.symm
      refine ⟨nk, π_new, rev_new, σ_new, ?_, ?_⟩
      · -- Tournament isomorphism for facet `j'`
        intro a b hab
        have hiso_ab := allLt_elim (allLt_elim hfiso a.val a.isLt) b.val b.isLt
        have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hbeq_f : Nat.beq a.val b.val = false := nat_beq_false_iff.mpr hne_val
        simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hiso_ab
        change (if Nat.beq fl 0 = true then extAdj (stateRep k.val) pat (f4Entry pid a.val) (f4Entry pid b.val)
          else extAdj (stateRep k.val) pat (f4Entry pid b.val) (f4Entry pid a.val)) = repAdj tr a.val b.val at hiso_ab
        have hfl_cases : fl = 0 ∨ fl = 1 := by
          have : fl < 2 := Nat.mod_lt _ (by omega); omega
        rw [hnk_rep_eq]
        rcases hfl_cases with hfl | hfl
        · have hfl_eq : Nat.beq fl 0 = true := by rw [hfl]; rfl
          simp only [hfl_eq, ↓reduceIte] at hiso_ab
          have hrev_eq : rev_new = rev := by simp [rev_new, hfl]
          rw [hrev_eq, ← hiso_ab]
          exact hfacet_eq_ext a b hab
        · have hfl_ne : Nat.beq fl 0 = false := by rw [hfl]; rfl
          simp only [hfl_ne, Bool.false_eq_true, ↓reduceIte] at hiso_ab
          have hrev_eq : rev_new = !rev := by simp [rev_new, hfl]
          rw [hrev_eq, ← hiso_ab]
          cases rev
          · simpa using hfacet_eq_ext b a hab.symm
          · simpa using hfacet_eq_ext b a hab.symm
      · -- Color-mask preservation for facet `j'`!
        intro i c
        have hmask_eq : (fMask c).val = stateMask nk_nat (σ_new c).val := by
          have h := congrArg Fin.val (hσ_inv (σ_new c))
          simpa [σ_new, gMask] using h
        rw [← hmask_eq]
        have heM_lt : eM (σ c).val < 32 := by
          dsimp only [eM]
          have h16 : stateMask k.val (σ c).val < 16 := Nat.mod_lt _ (by omega)
          split_ifs <;> omega
        have hrm_c := Nat.beq_eq.mp (allLt_elim hrm_map (eM (σ c).val) heM_lt)
        change c ∈ newCol (π_new i) ↔ (((remapTable >>> (pid * 128 + eM (σ c).val * 4)) % 16) >>> i.val) % 2 = 1
        rw [hrm_c]
        rw [bit_extract4 i _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
        have hmatch_f : (match i.val with
            | 0 => (eM (σ c).val >>> f4Entry pid 0) % 2
            | 1 => (eM (σ c).val >>> f4Entry pid 1) % 2
            | 2 => (eM (σ c).val >>> f4Entry pid 2) % 2
            | _ => (eM (σ c).val >>> f4Entry pid 3) % 2) =
            (eM (σ c).val >>> f4Entry pid i.val) % 2 := by
          fin_cases i <;> rfl
        rw [hmatch_f]
        -- Relate bit `f4Entry pid i.val` of `eM (σ c)` to `c ∈ newCol (π_new i)`.
        dsimp only [newCol]
        rw [show π_new i = π_new_fn i from Equiv.ofBijective_apply _ _ i]
        dsimp only [π_new_fn]
        by_cases hi4 : f4Entry pid i.val < 4
        · simp only [hi4, ↓reduceDIte]
          have hne : π ⟨f4Entry pid i.val, hi4⟩ ≠ j' := fun hEq => by
            rw [← hj'] at hEq
            exact hf_ne_j i (congrArg Fin.val (π.injective hEq))
          simp only [hne, ↓reduceIte]
          rw [hcol ⟨f4Entry pid i.val, hi4⟩ c]
          have hbit_low : ∀ m s : ℕ, m < 16 → s < 4 → ((m + 16) >>> s) % 2 = (m >>> s) % 2 := by
            intro m s hm hs
            interval_cases s <;> simp [Nat.shiftRight_eq_div_pow] <;> omega
          dsimp only [eM]
          split_ifs
          · rw [hbit_low (stateMask k.val (σ c).val) (f4Entry pid i.val) (Nat.mod_lt _ (by omega)) hi4]
          · rfl
        · -- `f4Entry pid i.val = 4`, so `π_new i = j'` and `newCol j' = cw`!
          simp only [hi4, ↓reduceDIte]
          simp only [↓reduceIte]
          have hi4eq : f4Entry pid i.val = 4 := by have := hf_lt5 i; omega
          rw [hi4eq, hcw_mem c]
          dsimp only [eM]
          have h16 : stateMask k.val (σ c).val < 16 := Nat.mod_lt _ (by omega)
          have hdiv0 : (stateMask k.val (σ c).val >>> 4) % 2 = 0 := by
            simp [Nat.shiftRight_eq_div_pow]; omega
          have hdiv1 : ((stateMask k.val (σ c).val + 16) >>> 4) % 2 = 1 := by
            simp [Nat.shiftRight_eq_div_pow]; omega
          split_ifs with h
          · simp only [hdiv1, iff_true]
            rcases h with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          · simp only [hdiv0, Nat.zero_ne_one, iff_false]
            rintro (h' | h' | h') <;> exact h (by simp [h'])

/-- **Paper 1 Flagship Corollary (`§4.1`) — Fractional Dichromatic Bound for Partial `4`-Trees:**
Every orientation of every finite partial `4`-tree admits a random induced DAG with marginal `3 / 7`
and `HasFracAcyclicCover D (7 / 3)` (`vecChiF ≤ 7 / 3`). -/
theorem partialFourTree_vecChiF_le_seven_thirds [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (h4 : IsPartialKTree (digraphUnderlying D) 4) :
    HasRandomDAG D (3 / 7) ∧ D.HasFracAcyclicCover (7 / 3) := by
  have hcol := partialFourTree_seven_three_dicoloring hOr h4
  refine ⟨?_, ?_⟩
  · simpa using hasRandomDAG_of_hasPBDicoloring (by omega) hcol
  · simpa using hasFracAcyclicCover_of_hasPBDicoloring (by omega) (by omega) hcol

end PartialFourTrees

/-! ## Section 4: Small Triangle Packing (`ν_C3 ≤ 2 ⇒ 7/3`) & `2`-Vertex Hitting (`29/12`) -/

section SmallPackingAndTwoVertexHit

/-- A subset `U` has a `1`-vertex directed-triangle hit if at most one vertex meets every directed
triangle inside `U` (including the triangle-free case `S = ∅`). -/
def HasOneVertexTriHitOn (D : Digraph V) (U : Finset V) : Prop :=
  ∃ S : Finset V, S.card ≤ 1 ∧
    ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, D.adj u v → D.adj v w → D.adj w u →
      u ∈ S ∨ v ∈ S ∨ w ∈ S

/-- **Li–Mohar 1-Vertex-Hit Hypothesis (`Li–Mohar 2017, Thm 1.2`):**
Every induced subdigraph `D[U]` whose directed triangles are hit by at most one vertex admits an
acyclic `2`-coloring (`U ⊆ A ∪ B` with `A, B ⊆ U` both acyclic). -/
def LiMoharHypothesis (D : Digraph V) : Prop :=
  ∀ U : Finset V, HasOneVertexTriHitOn D U →
    ∃ A B : Finset V, A ⊆ U ∧ B ⊆ U ∧ (∀ v ∈ U, v ∈ A ∨ v ∈ B) ∧ D.IsAcyclic A ∧ D.IsAcyclic B

/-- Under `LiMoharHypothesis D`, every induced subdigraph `U` with a `1`-vertex triangle hit
contains an acyclic subset capturing at least half of any nonnegative vertex weighting on `U`. -/
lemma acyclic_weight_half_of_liMohar [DecidableEq V] {D : Digraph V}
    (hLM : LiMoharHypothesis D) {U : Finset V} (hhit : HasOneVertexTriHitOn D U)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ A : Finset V, A ⊆ U ∧ D.IsAcyclic A ∧ (1 / 2 : ℝ) * ∑ v ∈ U, w v ≤ ∑ v ∈ A, w v := by
  obtain ⟨A, B, hAU, hBU, hUAB, hA, hB⟩ := hLM U hhit
  have hsubAB : U ⊆ A ∪ B := fun v hv => by
    rcases hUAB v hv with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  have hle : ∑ v ∈ U, w v ≤ ∑ v ∈ A, w v + ∑ v ∈ B, w v := by
    calc ∑ v ∈ U, w v
        ≤ ∑ v ∈ A ∪ B, w v := Finset.sum_le_sum_of_subset_of_nonneg hsubAB fun v _ _ => hw v
      _ ≤ ∑ v ∈ A, w v + ∑ v ∈ B, w v := by
          have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
          have hnn : 0 ≤ ∑ v ∈ A ∩ B, w v := Finset.sum_nonneg fun v _ => hw v
          linarith
  by_cases hAB : ∑ v ∈ A, w v ≤ ∑ v ∈ B, w v
  · exact ⟨B, hBU, hB, by linarith⟩
  · exact ⟨A, hAU, hA, by linarith⟩

/-- `DecidableEq`-compatible wrapper for `Digraph.isAcyclic_insert_of_no_out`. -/
private lemma isAcyclic_insert_no_out [DecidableEq V] {D : Digraph V} {S : Finset V} {v : V}
    (hA : D.IsAcyclic S) (hout : ∀ u ∈ S, ¬ D.adj v u) :
    D.IsAcyclic (insert v S) := by
  convert D.isAcyclic_insert_of_no_out (v := v) hA hout using 1
  ext; simp

/-- `DecidableEq`-compatible wrapper for `Digraph.isAcyclic_insert_of_no_in`. -/
private lemma isAcyclic_insert_no_in [DecidableEq V] {D : Digraph V} {S : Finset V} {v : V}
    (hA : D.IsAcyclic S) (hin : ∀ u ∈ S, ¬ D.adj u v) :
    D.IsAcyclic (insert v S) := by
  convert D.isAcyclic_insert_of_no_in (v := v) hA hin using 1
  ext; simp

/-- Any pair of vertices `{x, y}` in an oriented digraph is acyclic. -/
private lemma isAcyclic_pair_of_oriented [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
    (x y : V) : D.IsAcyclic ({x, y} : Finset V) := by
  have hx : D.IsAcyclic ({x} : Finset V) := by
    have h1 := isAcyclic_insert_no_out (v := x) D.isAcyclic_empty
      (fun u hu => absurd hu (Finset.notMem_empty u))
    simpa using h1
  by_cases hxy : D.adj y x
  · have hnox : ∀ u ∈ ({y} : Finset V), ¬ D.adj x u := by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact hOr y x hxy
    have hy : D.IsAcyclic ({y} : Finset V) := by
      have h1 := isAcyclic_insert_no_out (v := y) D.isAcyclic_empty
        (fun u hu => absurd hu (Finset.notMem_empty u))
      simpa using h1
    have h := isAcyclic_insert_no_out (v := x) hy hnox
    simpa [Finset.pair_comm] using h
  · have hnoy : ∀ u ∈ ({x} : Finset V), ¬ D.adj y u := by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact hxy
    have h := isAcyclic_insert_no_out (v := y) hx hnoy
    simpa [Finset.pair_comm] using h

/-- A triple `{x, y, z}` in an oriented digraph is acyclic iff it induces neither cyclic orientation
of a directed triangle. -/
private lemma isAcyclic_triple_of_no_dirTri [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
    {x y z : V}
    (h1 : ¬ (D.adj x y ∧ D.adj y z ∧ D.adj z x))
    (h2 : ¬ (D.adj x z ∧ D.adj z y ∧ D.adj y x)) :
    D.IsAcyclic ({x, y, z} : Finset V) := by
  by_cases hxy : x = y
  · subst hxy
    have hset : ({x, x, z} : Finset V) = {x, z} := by ext v; simp
    rw [hset]; exact isAcyclic_pair_of_oriented hOr x z
  by_cases hxz : x = z
  · subst hxz
    have hset : ({x, y, x} : Finset V) = {x, y} := by ext v; simp [or_comm]
    rw [hset]; exact isAcyclic_pair_of_oriented hOr x y
  by_cases hyz : y = z
  · subst hyz
    have hset : ({x, y, y} : Finset V) = {x, y} := by ext v; simp
    rw [hset]; exact isAcyclic_pair_of_oriented hOr x y
  by_cases hx_out : ¬ D.adj x y ∧ ¬ D.adj x z
  · exact isAcyclic_insert_no_out (v := x) (isAcyclic_pair_of_oriented hOr y z) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hx_out.1
      · rw [Finset.mem_singleton.mp hu']; exact hx_out.2)
  by_cases hy_out : ¬ D.adj y x ∧ ¬ D.adj y z
  · have h := isAcyclic_insert_no_out (v := y) (isAcyclic_pair_of_oriented hOr x z) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hy_out.1
      · rw [Finset.mem_singleton.mp hu']; exact hy_out.2)
    have hset : insert y ({x, z} : Finset V) = {x, y, z} := by ext v; simp [or_left_comm]
    rwa [hset] at h
  by_cases hz_out : ¬ D.adj z x ∧ ¬ D.adj z y
  · have h := isAcyclic_insert_no_out (v := z) (isAcyclic_pair_of_oriented hOr x y) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hz_out.1
      · rw [Finset.mem_singleton.mp hu']; exact hz_out.2)
    have hset : insert z ({x, y} : Finset V) = {x, y, z} := by ext v; simp [or_comm, or_left_comm]
    rwa [hset] at h
  exfalso
  have hx' : D.adj x y ∨ D.adj x z := by tauto
  have hy' : D.adj y x ∨ D.adj y z := by tauto
  have hz' : D.adj z x ∨ D.adj z y := by tauto
  rcases hx' with hax | hax
  · have hnyx : ¬ D.adj y x := hOr x y hax
    have hyz_a : D.adj y z := hy'.resolve_left hnyx
    have hnzy : ¬ D.adj z y := hOr y z hyz_a
    have hzx_a : D.adj z x := hz'.resolve_right hnzy
    exact h1 ⟨hax, hyz_a, hzx_a⟩
  · have hnzx : ¬ D.adj z x := hOr x z hax
    have hzy_a : D.adj z y := hz'.resolve_left hnzx
    have hnyz : ¬ D.adj y z := hOr z y hzy_a
    have hyx_a : D.adj y x := hy'.resolve_right hnyz
    exact h2 ⟨hax, hzy_a, hyx_a⟩

/-- **Four-Vertex Acyclic Triple Lemma:** In ANY oriented digraph, among any four vertices
`a, b, c, d`, at least one of `{a, b, c}`, `{a, b, d}`, `{b, c, d}` is acyclic! -/
theorem four_vertices_has_acyclic_triple [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
    (a b c d : V) :
    D.IsAcyclic ({a, b, c} : Finset V) ∨
    D.IsAcyclic ({a, b, d} : Finset V) ∨
    D.IsAcyclic ({b, c, d} : Finset V) := by
  by_cases h1 : D.IsAcyclic ({a, b, c} : Finset V)
  · exact Or.inl h1
  by_cases h2 : D.IsAcyclic ({a, b, d} : Finset V)
  · exact Or.inr (Or.inl h2)
  by_cases h3 : D.IsAcyclic ({b, c, d} : Finset V)
  · exact Or.inr (Or.inr h3)
  exfalso
  have ht1 : (D.adj a b ∧ D.adj b c ∧ D.adj c a) ∨ (D.adj a c ∧ D.adj c b ∧ D.adj b a) := by
    by_contra h
    rcases not_or.mp h with ⟨hn1, hn2⟩
    exact h1 (isAcyclic_triple_of_no_dirTri hOr hn1 hn2)
  have ht2 : (D.adj a b ∧ D.adj b d ∧ D.adj d a) ∨ (D.adj a d ∧ D.adj d b ∧ D.adj b a) := by
    by_contra h
    rcases not_or.mp h with ⟨hn1, hn2⟩
    exact h2 (isAcyclic_triple_of_no_dirTri hOr hn1 hn2)
  have ht3 : (D.adj b c ∧ D.adj c d ∧ D.adj d b) ∨ (D.adj b d ∧ D.adj d c ∧ D.adj c b) := by
    by_contra h
    rcases not_or.mp h with ⟨hn1, hn2⟩
    exact h3 (isAcyclic_triple_of_no_dirTri hOr hn1 hn2)
  rcases ht1 with ⟨hab, hbc, _⟩ | ⟨_, hcb, hba⟩
  · have hbd : D.adj b d := by
      rcases ht2 with ⟨_, hbd, _⟩ | ⟨_, _, hba⟩
      · exact hbd
      · exact absurd hba (hOr a b hab)
    have hdb : D.adj d b := by
      rcases ht3 with ⟨_, _, hdb⟩ | ⟨_, _, hcb⟩
      · exact hdb
      · exact absurd hcb (hOr b c hbc)
    exact hOr b d hbd hdb
  · have hdb : D.adj d b := by
      rcases ht2 with ⟨hab, _, _⟩ | ⟨_, hdb, _⟩
      · exact absurd hab (hOr b a hba)
      · exact hdb
    have hbd : D.adj b d := by
      rcases ht3 with ⟨hbc, _, _⟩ | ⟨hbd, _, _⟩
      · exact absurd hbc (hOr c b hcb)
      · exact hbd
    exact hOr b d hbd hdb

/-- **Paper 1 Theorem (`§2.1`) — Planar Small Triangle Packing (`ν_{C₃} ≤ 2 ⇒ vecChiF ≤ 7/3`):**
For any finite oriented digraph `D` admitting a `PlanarTriangleSystem` representation of its
directed triangles with integral triangle-packing number `ν_{C₃} ≤ 2` and satisfying the Li–Mohar
`1`-vertex-hit hypothesis, `D` admits a random induced DAG with marginal `3 / 7` and
`HasFracAcyclicCover D (7 / 3)`. -/
theorem planar_nu_le_two_7_3 [Fintype V] [Nonempty V] [DecidableEq V]
    {T A : Type*} [Fintype T] [Fintype A] [DecidableEq T] [DecidableEq A]
    {D : Digraph V} (hOr : D.IsOriented) (hLM : LiMoharHypothesis D)
    (sys : PlanarTriangleSystem T A) (src dst : A → V)
    (harc : ∀ e : A, D.adj (src e) (dst e))
    (hnonempty : ∀ t : T, ∃ e : A, sys.mem t e)
    (hrep : ∀ u v w : V, D.adj u v → D.adj v w → D.adj w u →
      ∃ t : T, ∀ e : A, sys.mem t e →
        src e ∈ ({u, v, w} : Finset V) ∧ dst e ∈ ({u, v, w} : Finset V))
    (hnu : nuInt sys.incidenceMatrix (fun _ => 1) (fun _ => 1) ≤ 2) :
    HasRandomDAG D (3 / 7) ∧ D.HasFracAcyclicCover (7 / 3) := by
  have hmin := sys.weighted_minimax (fun _ => 1) (fun _ => 1) (fun t _ => hnonempty t)
  obtain ⟨x, y, hx_cov, hy_pak, hxy_eq⟩ := hmin.1
  have hy_le_nu : ∑ t : T, 1 * y t ≤ nuInt sys.incidenceMatrix (fun _ => 1) (fun _ => 1) := by
    have hbdd : BddAbove {v : ℕ | ∃ y' : T → ℕ,
        IsIntPacking sys.incidenceMatrix (fun _ => 1) y' ∧ ∑ t : T, 1 * y' t = v} := by
      refine ⟨∑ e : A, 1 * x e, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      have hweak := weak_packing_covering_le (isFracCover_of_isIntCover hx_cov)
        (isFracPacking_of_isIntPacking hy')
      have hR : ((∑ t : T, 1 * y' t : ℕ) : ℝ) ≤ ((∑ e : A, 1 * x e : ℕ) : ℝ) := by
        simpa using hweak
      exact_mod_cast hR
    exact le_csSup hbdd ⟨y, hy_pak, rfl⟩
  have hx_sum_le : ∑ e : A, x e ≤ 2 := by
    have h1 : ∑ e : A, 1 * x e = ∑ e : A, x e := by simp
    rw [h1] at hxy_eq
    omega
  let Ecov : Finset A := Finset.univ.filter (fun e : A => 0 < x e)
  have hEcov_card : Ecov.card ≤ 2 := by
    have h1 : Ecov.card ≤ ∑ e ∈ Ecov, x e := by
      calc Ecov.card = ∑ _e ∈ Ecov, (1 : ℕ) := by simp
        _ ≤ ∑ e ∈ Ecov, x e := Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
    have h2 : ∑ e ∈ Ecov, x e ≤ ∑ e : A, x e :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ Ecov)
    omega
  have hEcov_hit : ∀ u v w : V, D.adj u v → D.adj v w → D.adj w u →
      ∃ e ∈ Ecov, src e ∈ ({u, v, w} : Finset V) ∧ dst e ∈ ({u, v, w} : Finset V) := by
    intro u v w huv hvw hwu
    obtain ⟨t, ht⟩ := hrep u v w huv hvw hwu
    have hcov_t := hx_cov t
    have hex : ∃ e : A, sys.mem t e ∧ 0 < x e := by
      by_contra hno
      push Not at hno
      have h0 : ∑ e : A, sys.incidenceMatrix t e * (x e : ℤ) = 0 :=
        Finset.sum_eq_zero fun e _ => by
          by_cases hm : sys.mem t e
          · have hx0 : x e = 0 := Nat.eq_zero_of_not_pos (by have := hno e hm; omega)
            simp [hx0]
          · simp [PlanarTriangleSystem.incidenceMatrix, hm]
      rw [h0] at hcov_t
      exact absurd hcov_t (by norm_num)
    obtain ⟨e, hme, hpos⟩ := hex
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩, ht e hme⟩
  have hrand : HasRandomDAG D (3 / 7) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 3 / 7)]
    intro w hw hsum
    -- Helper: if some single vertex hits all triangles, Li–Mohar gives `≥ 1/2 ≥ 3/7`.
    have h_of_oneHit : HasOneVertexTriHitOn D Finset.univ →
        ∃ S : Finset V, D.IsAcyclic S ∧ (3 / 7 : ℝ) ≤ ∑ v ∈ S, w v := by
      intro hhit
      obtain ⟨S, _, hS, hwS⟩ := acyclic_weight_half_of_liMohar hLM hhit w hw
      exact ⟨S, hS, by linarith⟩
    by_cases hcard0 : Ecov.card = 0
    · apply h_of_oneHit
      refine ⟨∅, by simp, fun u _ v _ w' _ huv hvw hwu => ?_⟩
      obtain ⟨e, he, _⟩ := hEcov_hit u v w' huv hvw hwu
      rw [Finset.card_eq_zero.mp hcard0] at he
      exact absurd he (Finset.notMem_empty e)
    by_cases hcard1 : Ecov.card = 1
    · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hcard1
      apply h_of_oneHit
      refine ⟨{src e₁}, by simp, fun u _ v _ w' _ huv hvw hwu => ?_⟩
      obtain ⟨e, he, hsrc, _⟩ := hEcov_hit u v w' huv hvw hwu
      rw [he₁, Finset.mem_singleton] at he
      subst he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc ⊢
      rcases hsrc with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    have hcard2 : Ecov.card = 2 := by omega
    obtain ⟨e₁, e₂, hene, hEcov_eq⟩ := Finset.card_eq_two.mp hcard2
    let a := src e₁
    let b := dst e₁
    let c := src e₂
    let d := dst e₂
    have hab : a ≠ b := fun h => D.loopless b (by simpa [a, b, h] using harc e₁)
    have hcd : c ≠ d := fun h => D.loopless d (by simpa [c, d, h] using harc e₂)
    -- If `{a, b}` and `{c, d}` share a vertex `z`, then `{z}` hits all directed triangles.
    by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
    · have hex_z : ∃ z : V, (z = a ∨ z = b) ∧ (z = c ∨ z = d) := by
        rcases hshare with h | h | h | h
        · exact ⟨a, Or.inl rfl, Or.inl h⟩
        · exact ⟨a, Or.inl rfl, Or.inr h⟩
        · exact ⟨b, Or.inr rfl, Or.inl h⟩
        · exact ⟨b, Or.inr rfl, Or.inr h⟩
      obtain ⟨z, hz1, hz2⟩ := hex_z
      apply h_of_oneHit
      refine ⟨{z}, by simp, fun u _ v _ w' _ huv hvw hwu => ?_⟩
      obtain ⟨e, he, hsrc, hdst⟩ := hEcov_hit u v w' huv hvw hwu
      rw [hEcov_eq, Finset.mem_insert, Finset.mem_singleton] at he
      have hz_mem : z ∈ ({u, v, w'} : Finset V) := by
        rcases he with rfl | rfl
        · rcases hz1 with rfl | rfl <;> assumption
        · rcases hz2 with rfl | rfl <;> assumption
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem ⊢
      rcases hz_mem with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    push Not at hshare
    rcases hshare with ⟨hac, had, hbc, hbd⟩
    by_contra hno
    push Not at hno
    -- Deleting any of `a, b, c, d` leaves a 1-vertex triangle hit, forcing each weight `> 1 / 7`.
    have hgt : ∀ z : V, (z = a ∨ z = b ∨ z = c ∨ z = d) → (1 / 7 : ℝ) < w z := by
      intro z hz
      have hhit_z : HasOneVertexTriHitOn D (Finset.univ.erase z) := by
        rcases hz with rfl | rfl | rfl | rfl
        · refine ⟨{c}, by simp, fun u hu v hv w' hw' huv hvw hwu => ?_⟩
          obtain ⟨e, he, hsrc, _⟩ := hEcov_hit u v w' huv hvw hwu
          rw [hEcov_eq, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc
            rcases hsrc with h | h | h
            · exact (Finset.ne_of_mem_erase hu) h.symm
            · exact (Finset.ne_of_mem_erase hv) h.symm
            · exact (Finset.ne_of_mem_erase hw') h.symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc ⊢
            rcases hsrc with h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr h.symm)
        · refine ⟨{c}, by simp, fun u hu v hv w' hw' huv hvw hwu => ?_⟩
          obtain ⟨e, he, hsrc, hdst⟩ := hEcov_hit u v w' huv hvw hwu
          rw [hEcov_eq, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hdst
            rcases hdst with h | h | h
            · exact (Finset.ne_of_mem_erase hu) h.symm
            · exact (Finset.ne_of_mem_erase hv) h.symm
            · exact (Finset.ne_of_mem_erase hw') h.symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc ⊢
            rcases hsrc with h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr h.symm)
        · refine ⟨{a}, by simp, fun u hu v hv w' hw' huv hvw hwu => ?_⟩
          obtain ⟨e, he, hsrc, _⟩ := hEcov_hit u v w' huv hvw hwu
          rw [hEcov_eq, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc ⊢
            rcases hsrc with h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr h.symm)
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc
            rcases hsrc with h | h | h
            · exact (Finset.ne_of_mem_erase hu) h.symm
            · exact (Finset.ne_of_mem_erase hv) h.symm
            · exact (Finset.ne_of_mem_erase hw') h.symm
        · refine ⟨{a}, by simp, fun u hu v hv w' hw' huv hvw hwu => ?_⟩
          obtain ⟨e, he, hsrc, hdst⟩ := hEcov_hit u v w' huv hvw hwu
          rw [hEcov_eq, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc ⊢
            rcases hsrc with h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr h.symm)
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hdst
            rcases hdst with h | h | h
            · exact (Finset.ne_of_mem_erase hu) h.symm
            · exact (Finset.ne_of_mem_erase hv) h.symm
            · exact (Finset.ne_of_mem_erase hw') h.symm
      obtain ⟨S, _, hS, hwS⟩ := acyclic_weight_half_of_liMohar hLM hhit_z w hw
      have hlt : ∑ v ∈ S, w v < 3 / 7 := hno S hS
      have herase : ∑ v ∈ Finset.univ.erase z, w v = 1 - w z := by
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ z)
        linarith
      rw [herase] at hwS
      linarith
    have hwa : (1 / 7 : ℝ) < w a := hgt a (Or.inl rfl)
    have hwb : (1 / 7 : ℝ) < w b := hgt b (Or.inr (Or.inl rfl))
    have hwc : (1 / 7 : ℝ) < w c := hgt c (Or.inr (Or.inr (Or.inl rfl)))
    have hwd : (1 / 7 : ℝ) < w d := hgt d (Or.inr (Or.inr (Or.inr rfl)))
    rcases four_vertices_has_acyclic_triple hOr a b c d with hT | hT | hT
    · have hsumT : ∑ v ∈ ({a, b, c} : Finset V), w v = w a + w b + w c := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
      linarith [hno {a, b, c} hT]
    · have hsumT : ∑ v ∈ ({a, b, d} : Finset V), w v = w a + w b + w d := by
        rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]; ring
      linarith [hno {a, b, d} hT]
    · have hsumT : ∑ v ∈ ({b, c, d} : Finset V), w v = w b + w c + w d := by
        rw [Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; ring
      linarith [hno {b, c, d} hT]
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 3 / 7) hrand
  convert hfrac using 1
  norm_num

/-- **Paper 1 Theorem (`§2.1`) — `2`-Vertex Triangle Hitting (`vecChiF ≤ 29 / 12`):**
If two vertices `x, y` hit every directed triangle of `D`, `D` satisfies `LiMoharHypothesis D`,
and whenever `x` and `y` are joined by an arc `u → v` the reverse-path set `{z | v → z → u}` is
acyclic (automatic in every planar / `K₅`-minor-free graph), then `D` admits a random induced DAG
with marginal `12 / 29` and `HasFracAcyclicCover D (29 / 12)`. -/
theorem twoVertex_triHit_29_12 [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (hLM : LiMoharHypothesis D)
    {x y : V}
    (hhit : ∀ u v w : V, D.adj u v → D.adj v w → D.adj w u →
      u = x ∨ u = y ∨ v = x ∨ v = y ∨ w = x ∨ w = y)
    (hB_acyc : ∀ u v : V, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) → D.adj u v →
      D.IsAcyclic (Finset.univ.filter (fun z : V => D.adj v z ∧ D.adj z u))) :
    HasRandomDAG D (12 / 29) ∧ D.HasFracAcyclicCover (29 / 12) := by
  have hrand : HasRandomDAG D (12 / 29) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 12 / 29)]
    intro w hw hsum
    -- If `x = y`, a single vertex hits all directed triangles and Li–Mohar gives `1 / 2 ≥ 12 / 29`.
    by_cases hxy_eq : x = y
    · subst hxy_eq
      have hhit1 : HasOneVertexTriHitOn D Finset.univ := by
        refine ⟨{x}, by simp, fun u _ v _ w' _ huv hvw hwu => ?_⟩
        rcases hhit u v w' huv hvw hwu with h | h | h | h | h | h <;> simp [h]
      obtain ⟨S, _, hS, hwS⟩ := acyclic_weight_half_of_liMohar hLM hhit1 w hw
      exact ⟨S, hS, by linarith⟩
    by_contra hno
    push Not at hno
    -- Deleting `x` or `y` leaves a 1-vertex hit, so `w x + w y > 10 / 29`.
    have hhit_ex : HasOneVertexTriHitOn D (Finset.univ.erase x) := by
      refine ⟨{y}, by simp, fun u hu v hv w' hw' huv hvw hwu => ?_⟩
      rcases hhit u v w' huv hvw hwu with h | h | h | h | h | h
      · exact absurd h (Finset.ne_of_mem_erase hu)
      · exact Or.inl (Finset.mem_singleton.mpr h)
      · exact absurd h (Finset.ne_of_mem_erase hv)
      · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h))
      · exact absurd h (Finset.ne_of_mem_erase hw')
      · exact Or.inr (Or.inr (Finset.mem_singleton.mpr h))
    have hhit_ey : HasOneVertexTriHitOn D (Finset.univ.erase y) := by
      refine ⟨{x}, by simp, fun u hu v hv w' hw' huv hvw hwu => ?_⟩
      rcases hhit u v w' huv hvw hwu with h | h | h | h | h | h
      · exact Or.inl (Finset.mem_singleton.mpr h)
      · exact absurd h (Finset.ne_of_mem_erase hu)
      · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h))
      · exact absurd h (Finset.ne_of_mem_erase hv)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mpr h))
      · exact absurd h (Finset.ne_of_mem_erase hw')
    obtain ⟨Sx, _, hSx, hwSx⟩ := acyclic_weight_half_of_liMohar hLM hhit_ex w hw
    obtain ⟨Sy, _, hSy, hwSy⟩ := acyclic_weight_half_of_liMohar hLM hhit_ey w hw
    have hex_sum : ∑ v ∈ Finset.univ.erase x, w v = 1 - w x := by
      linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ x)]
    have hey_sum : ∑ v ∈ Finset.univ.erase y, w v = 1 - w y := by
      linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ y)]
    rw [hex_sum] at hwSx
    rw [hey_sum] at hwSy
    have hltSx : ∑ v ∈ Sx, w v < 12 / 29 := hno Sx hSx
    have hltSy : ∑ v ∈ Sy, w v < 12 / 29 := hno Sy hSy
    set m : ℝ := w x + w y
    have hm_gt : (10 / 29 : ℝ) < m := by linarith
    -- Helper: any subset `Q` disjoint from `{x, y}` has no directed triangles, hence Li–Mohar half-DAG.
    have hhalf_out : ∀ Q : Finset V, x ∉ Q → y ∉ Q →
        ∃ A : Finset V, A ⊆ Q ∧ D.IsAcyclic A ∧ (1 / 2 : ℝ) * ∑ v ∈ Q, w v ≤ ∑ v ∈ A, w v := by
      intro Q hxQ hyQ
      refine acyclic_weight_half_of_liMohar hLM ?_ w hw
      refine ⟨∅, by simp, fun u hu v hv w' hw' huv hvw hwu => ?_⟩
      rcases hhit u v w' huv hvw hwu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hu hxQ
      · exact absurd hu hyQ
      · exact absurd hv hxQ
      · exact absurd hv hyQ
      · exact absurd hw' hxQ
      · exact absurd hw' hyQ
    -- Helper for adjacent case `D.adj u v` where `{u, v} = {x, y}`:
    have hadj_contra : ∀ u v : V, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) → D.adj u v → False := by
      intro u v huv_eq huv
      have huv_ne : u ≠ v := fun h => D.loopless u (h ▸ huv)
      have hm_uv : w u + w v = m := by
        rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact add_comm (w u) (w v)
      let B : Finset V := Finset.univ.filter (fun z : V => D.adj v z ∧ D.adj z u)
      have hB : D.IsAcyclic B := hB_acyc u v huv_eq huv
      have huB : u ∉ B := fun h => D.loopless u (Finset.mem_filter.mp h).2.2
      have hvB : v ∉ B := fun h => D.loopless v (Finset.mem_filter.mp h).2.1
      have huB_acyc : D.IsAcyclic (insert u B) :=
        isAcyclic_insert_no_out (v := u) hB fun z hz => hOr z u (Finset.mem_filter.mp hz).2.2
      have hvB_acyc : D.IsAcyclic (insert v B) :=
        isAcyclic_insert_no_in (v := v) hB fun z hz => hOr v z (Finset.mem_filter.mp hz).2.1
      set b : ℝ := ∑ z ∈ B, w z
      have hlt_uB : w u + b < 12 / 29 := by
        simpa [Finset.sum_insert huB, b] using hno (insert u B) huB_acyc
      have hlt_vB : w v + b < 12 / 29 := by
        simpa [Finset.sum_insert hvB, b] using hno (insert v B) hvB_acyc
      let R : Finset V := Finset.univ \ (B ∪ {u, v})
      let P₁ : Finset V := R.filter (fun z => ¬ D.adj u z ∧ ¬ D.adj v z)
      let P₂ : Finset V := R.filter (fun z => ¬ D.adj z u ∧ ¬ D.adj v z)
      let P₃ : Finset V := R.filter (fun z => ¬ D.adj z u ∧ ¬ D.adj z v)
      have hR_cov : R ⊆ P₁ ∪ P₂ ∪ P₃ := by
        intro z hz
        have hzB : z ∉ B := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
        have hnotB : ¬ (D.adj v z ∧ D.adj z u) := fun h =>
          hzB (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
        simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter]
        by_cases hvz : D.adj v z
        · exact Or.inr ⟨hz, fun hzu => hnotB ⟨hvz, hzu⟩, hOr v z hvz⟩
        · by_cases huz : D.adj u z
          · exact Or.inl (Or.inr ⟨hz, hOr u z huz, hvz⟩)
          · exact Or.inl (Or.inl ⟨hz, huz, hvz⟩)
      have hdisj_xy : ∀ P : Finset V, P ⊆ R → x ∉ P ∧ y ∉ P := by
        intro P hPR
        have hsub : ∀ z ∈ P, z ≠ u ∧ z ≠ v := fun z hz => by
          have hns := (Finset.mem_sdiff.mp (hPR hz)).2
          exact ⟨fun h => hns (Finset.mem_union_right _ (by simp [h])),
                 fun h => hns (Finset.mem_union_right _ (by simp [h]))⟩
        rcases huv_eq with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
        · exact ⟨fun h => (hsub x h).1 hux.symm, fun h => (hsub y h).2 hvy.symm⟩
        · exact ⟨fun h => (hsub x h).2 hvx.symm, fun h => (hsub y h).1 huy.symm⟩
      have hsub1 : P₁ ⊆ R := Finset.filter_subset _ _
      have hsub2 : P₂ ⊆ R := Finset.filter_subset _ _
      have hsub3 : P₃ ⊆ R := Finset.filter_subset _ _
      obtain ⟨A₁, hA₁P, hA₁, hwA₁⟩ := hhalf_out P₁ (hdisj_xy P₁ hsub1).1 (hdisj_xy P₁ hsub1).2
      obtain ⟨A₂, hA₂P, hA₂, hwA₂⟩ := hhalf_out P₂ (hdisj_xy P₂ hsub2).1 (hdisj_xy P₂ hsub2).2
      obtain ⟨A₃, hA₃P, hA₃, hwA₃⟩ := hhalf_out P₃ (hdisj_xy P₃ hsub3).1 (hdisj_xy P₃ hsub3).2
      have hnot_uv : ∀ A : Finset V, A ⊆ R → u ∉ A ∧ v ∉ A := fun A hAR =>
        ⟨fun h => (Finset.mem_sdiff.mp (hAR h)).2 (Finset.mem_union_right _ (by simp)),
         fun h => (Finset.mem_sdiff.mp (hAR h)).2 (Finset.mem_union_right _ (by simp))⟩
      have hA₁_uv := hnot_uv A₁ (hA₁P.trans hsub1)
      have hA₂_uv := hnot_uv A₂ (hA₂P.trans hsub2)
      have hA₃_uv := hnot_uv A₃ (hA₃P.trans hsub3)
      -- Each `Aᵢ ∪ {u, v}` is acyclic by `isAcyclic_of_rank_monotone`.
      have hA₁_full : D.IsAcyclic (insert u (insert v A₁)) := by
        refine isAcyclic_of_rank_monotone (fun z => if z = v then 2 else if z = u then 1 else 0) ?_ ?_
        · intro p hp q hq hpq
          have hpuv : p ≠ u → p ≠ v → p ∈ A₁ := fun h1 h2 => by simpa [h1, h2] using hp
          have hquv : q ≠ u → q ≠ v → q ∈ A₁ := fun h1 h2 => by simpa [h1, h2] using hq
          by_cases hpv : p = v
          · rw [hpv] at hpq
            by_cases hqv : q = v
            · rw [hqv] at hpq; exact absurd hpq (D.loopless v)
            by_cases hqu : q = u
            · rw [hqu] at hpq; exact absurd hpq (hOr u v huv)
            exact absurd hpq (Finset.mem_filter.mp (hA₁P (hquv hqu hqv))).2.2
          by_cases hpu : p = u
          · rw [hpu] at hpq
            by_cases hqv : q = v
            · simp [hpu, huv_ne, hqv]
            by_cases hqu : q = u
            · rw [hqu] at hpq; exact absurd hpq (D.loopless u)
            exact absurd hpq (Finset.mem_filter.mp (hA₁P (hquv hqu hqv))).2.1
          simp only [hpv, hpu, ↓reduceIte]; omega
        · intro r
          have hsub_r : (insert u (insert v A₁)).filter
              (fun z => (if z = v then 2 else if z = u then 1 else 0) = r) ⊆
              if r = 2 then {v} else if r = 1 then {u} else A₁ := by
            intro z hz
            obtain ⟨hzM, hzr⟩ := Finset.mem_filter.mp hz
            by_cases hzv : z = v
            · simp only [hzv, ↓reduceIte] at hzr; subst hzr; simp [hzv]
            by_cases hzu : z = u
            · simp only [hzu, huv_ne, ↓reduceIte] at hzr; subst hzr; simp [hzu]
            simp only [hzv, hzu, ↓reduceIte] at hzr; subst hzr
            simp only [OfNat.zero_ne_ofNat, ↓reduceIte, zero_ne_one]
            simpa [hzu, hzv] using hzM
          refine (?_ : D.IsAcyclic _).mono hsub_r
          split_ifs
          · simpa using isAcyclic_pair_of_oriented hOr v v
          · simpa using isAcyclic_pair_of_oriented hOr u u
          · exact hA₁
      have hA₂_full : D.IsAcyclic (insert u (insert v A₂)) := by
        refine isAcyclic_of_rank_monotone (fun z => if z = v then 2 else if z = u then 0 else 1) ?_ ?_
        · intro p hp q hq hpq
          have hpuv : p ≠ u → p ≠ v → p ∈ A₂ := fun h1 h2 => by simpa [h1, h2] using hp
          have hquv : q ≠ u → q ≠ v → q ∈ A₂ := fun h1 h2 => by simpa [h1, h2] using hq
          by_cases hpv : p = v
          · rw [hpv] at hpq
            by_cases hqv : q = v
            · rw [hqv] at hpq; exact absurd hpq (D.loopless v)
            by_cases hqu : q = u
            · rw [hqu] at hpq; exact absurd hpq (hOr u v huv)
            exact absurd hpq (Finset.mem_filter.mp (hA₂P (hquv hqu hqv))).2.2
          by_cases hpu : p = u
          · simp only [hpu, huv_ne, ↓reduceIte]; omega
          by_cases hqu : q = u
          · rw [hqu] at hpq; exact absurd hpq (Finset.mem_filter.mp (hA₂P (hpuv hpu hpv))).2.1
          by_cases hqv : q = v
          · simp [hpv, hpu, hqv]
          simp [hpv, hpu, hqv, hqu]
        · intro r
          have hsub_r : (insert u (insert v A₂)).filter
              (fun z => (if z = v then 2 else if z = u then 0 else 1) = r) ⊆
              if r = 2 then {v} else if r = 0 then {u} else A₂ := by
            intro z hz
            obtain ⟨hzM, hzr⟩ := Finset.mem_filter.mp hz
            by_cases hzv : z = v
            · simp only [hzv, ↓reduceIte] at hzr; subst hzr; simp [hzv]
            by_cases hzu : z = u
            · simp only [hzu, huv_ne, ↓reduceIte] at hzr; subst hzr; simp [hzu]
            simp only [hzv, hzu, ↓reduceIte] at hzr; subst hzr
            simp only [OfNat.one_ne_ofNat, ↓reduceIte, one_ne_zero]
            simpa [hzu, hzv] using hzM
          refine (?_ : D.IsAcyclic _).mono hsub_r
          split_ifs
          · simpa using isAcyclic_pair_of_oriented hOr v v
          · simpa using isAcyclic_pair_of_oriented hOr u u
          · exact hA₂
      have hA₃_full : D.IsAcyclic (insert u (insert v A₃)) := by
        refine isAcyclic_of_rank_monotone (fun z => if z = u then 0 else if z = v then 1 else 2) ?_ ?_
        · intro p hp q hq hpq
          have hpuv : p ≠ u → p ≠ v → p ∈ A₃ := fun h1 h2 => by simpa [h1, h2] using hp
          by_cases hpu : p = u
          · simp only [hpu, ↓reduceIte]; omega
          by_cases hpv : p = v
          · rw [hpv] at hpq
            by_cases hqu : q = u
            · rw [hqu] at hpq; exact absurd hpq (hOr u v huv)
            by_cases hqv : q = v
            · rw [hqv] at hpq; exact absurd hpq (D.loopless v)
            simp [hpv, huv_ne.symm, hqu, hqv]
          by_cases hqu : q = u
          · rw [hqu] at hpq; exact absurd hpq (Finset.mem_filter.mp (hA₃P (hpuv hpu hpv))).2.1
          by_cases hqv : q = v
          · rw [hqv] at hpq; exact absurd hpq (Finset.mem_filter.mp (hA₃P (hpuv hpu hpv))).2.2
          simp [hpu, hpv, hqu, hqv]
        · intro r
          have hsub_r : (insert u (insert v A₃)).filter
              (fun z => (if z = u then 0 else if z = v then 1 else 2) = r) ⊆
              if r = 0 then {u} else if r = 1 then {v} else A₃ := by
            intro z hz
            obtain ⟨hzM, hzr⟩ := Finset.mem_filter.mp hz
            by_cases hzu : z = u
            · simp only [hzu, ↓reduceIte] at hzr; subst hzr; simp [hzu]
            by_cases hzv : z = v
            · simp only [hzv, huv_ne.symm, ↓reduceIte] at hzr; subst hzr; simp [hzv]
            simp only [hzu, hzv, ↓reduceIte] at hzr; subst hzr
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            simpa [hzu, hzv] using hzM
          refine (?_ : D.IsAcyclic _).mono hsub_r
          split_ifs
          · simpa using isAcyclic_pair_of_oriented hOr u u
          · simpa using isAcyclic_pair_of_oriented hOr v v
          · exact hA₃
      have hsum_ins : ∀ A : Finset V, u ∉ A → v ∉ A →
          ∑ z ∈ insert u (insert v A), w z = m + ∑ z ∈ A, w z := fun A huA hvA => by
        rw [Finset.sum_insert (by simp [huv_ne, huA]), Finset.sum_insert hvA]; linarith
      have hlt1 : m + ∑ z ∈ A₁, w z < 12 / 29 := by
        rw [← hsum_ins A₁ hA₁_uv.1 hA₁_uv.2]; exact hno _ hA₁_full
      have hlt2 : m + ∑ z ∈ A₂, w z < 12 / 29 := by
        rw [← hsum_ins A₂ hA₂_uv.1 hA₂_uv.2]; exact hno _ hA₂_full
      have hlt3 : m + ∑ z ∈ A₃, w z < 12 / 29 := by
        rw [← hsum_ins A₃ hA₃_uv.1 hA₃_uv.2]; exact hno _ hA₃_full
      have hR_sum : ∑ z ∈ R, w z = 1 - m - b := by
        have hdisj_Buv : Disjoint B ({u, v} : Finset V) :=
          Finset.disjoint_right.mpr fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact huB
            · rw [Finset.mem_singleton.mp hz']; exact hvB
        have hBuv : ∑ z ∈ B ∪ {u, v}, w z = b + m := by
          rw [Finset.sum_union hdisj_Buv, Finset.sum_pair huv_ne]; linarith
        have htot := Finset.sum_sdiff (Finset.subset_univ (B ∪ {u, v})) (f := w)
        dsimp only [R]
        linarith
      have hP_sum : ∑ z ∈ R, w z ≤ ∑ z ∈ P₁, w z + ∑ z ∈ P₂, w z + ∑ z ∈ P₃, w z := by
        calc ∑ z ∈ R, w z
            ≤ ∑ z ∈ P₁ ∪ P₂ ∪ P₃, w z :=
                Finset.sum_le_sum_of_subset_of_nonneg hR_cov fun z _ _ => hw z
          _ ≤ ∑ z ∈ P₁ ∪ P₂, w z + ∑ z ∈ P₃, w z := by
                have := Finset.sum_union_inter (s₁ := P₁ ∪ P₂) (s₂ := P₃) (f := w)
                have hnn : 0 ≤ ∑ z ∈ (P₁ ∪ P₂) ∩ P₃, w z := Finset.sum_nonneg fun z _ => hw z
                linarith
          _ ≤ ∑ z ∈ P₁, w z + ∑ z ∈ P₂, w z + ∑ z ∈ P₃, w z := by
                have := Finset.sum_union_inter (s₁ := P₁) (s₂ := P₂) (f := w)
                have hnn : 0 ≤ ∑ z ∈ P₁ ∩ P₂, w z := Finset.sum_nonneg fun z _ => hw z
                linarith
      linarith
    by_cases hxy : D.adj x y
    · exact hadj_contra x y (Or.inl ⟨rfl, rfl⟩) hxy
    by_cases hyx : D.adj y x
    · exact hadj_contra y x (Or.inr ⟨rfl, rfl⟩) hyx
    -- Nonadjacent case: `¬ D.adj x y ∧ ¬ D.adj y x`, 4 source/sink buckets give `a ≥ 5 / 12 > 12 / 29`.
    let R : Finset V := Finset.univ \ {x, y}
    let Q₀₀ : Finset V := R.filter (fun z => ¬ D.adj z x ∧ ¬ D.adj z y)
    let Q₀₁ : Finset V := R.filter (fun z => ¬ D.adj z x ∧ ¬ D.adj y z)
    let Q₁₀ : Finset V := R.filter (fun z => ¬ D.adj x z ∧ ¬ D.adj z y)
    let Q₁₁ : Finset V := R.filter (fun z => ¬ D.adj x z ∧ ¬ D.adj y z)
    have hR_cov : R ⊆ (Q₀₀ ∪ Q₀₁) ∪ (Q₁₀ ∪ Q₁₁) := by
      intro z hz
      simp only [Q₀₀, Q₀₁, Q₁₀, Q₁₁, Finset.mem_union, Finset.mem_filter]
      by_cases hzx : D.adj z x
      · have hnxz : ¬ D.adj x z := hOr z x hzx
        by_cases hzy : D.adj z y
        · exact Or.inr (Or.inr ⟨hz, hnxz, hOr z y hzy⟩)
        · exact Or.inr (Or.inl ⟨hz, hnxz, hzy⟩)
      · by_cases hzy : D.adj z y
        · exact Or.inl (Or.inr ⟨hz, hzx, hOr z y hzy⟩)
        · exact Or.inl (Or.inl ⟨hz, hzx, hzy⟩)
    have hdisjR : ∀ Q : Finset V, Q ⊆ R → x ∉ Q ∧ y ∉ Q := fun Q hQR =>
      ⟨fun h => (Finset.mem_sdiff.mp (hQR h)).2 (by simp),
       fun h => (Finset.mem_sdiff.mp (hQR h)).2 (by simp)⟩
    obtain ⟨A₀₀, hA₀₀Q, hA₀₀, hwA₀₀⟩ :=
      hhalf_out Q₀₀ (hdisjR Q₀₀ (Finset.filter_subset _ _)).1 (hdisjR Q₀₀ (Finset.filter_subset _ _)).2
    obtain ⟨A₀₁, hA₀₁Q, hA₀₁, hwA₀₁⟩ :=
      hhalf_out Q₀₁ (hdisjR Q₀₁ (Finset.filter_subset _ _)).1 (hdisjR Q₀₁ (Finset.filter_subset _ _)).2
    obtain ⟨A₁₀, hA₁₀Q, hA₁₀, hwA₁₀⟩ :=
      hhalf_out Q₁₀ (hdisjR Q₁₀ (Finset.filter_subset _ _)).1 (hdisjR Q₁₀ (Finset.filter_subset _ _)).2
    obtain ⟨A₁₁, hA₁₁Q, hA₁₁, hwA₁₁⟩ :=
      hhalf_out Q₁₁ (hdisjR Q₁₁ (Finset.filter_subset _ _)).1 (hdisjR Q₁₁ (Finset.filter_subset _ _)).2
    have hsum_ins : ∀ A : Finset V, A ⊆ R →
        ∑ z ∈ insert x (insert y A), w z = m + ∑ z ∈ A, w z := fun A hAR => by
      have hd := hdisjR A hAR
      rw [Finset.sum_insert (by simp [hxy_eq, hd.1]), Finset.sum_insert hd.2]; dsimp only [m]; ring
    have hacyc_00 : D.IsAcyclic (insert x (insert y A₀₀)) := by
      refine isAcyclic_of_rank_monotone (fun z => if z = x ∨ z = y then 0 else 1) ?_ ?_
      · intro a ha b hb hab
        by_cases ha0 : a = x ∨ a = y
        · simp only [ha0, ↓reduceIte]; omega
        push Not at ha0
        have haA : a ∈ A₀₀ := by simpa [ha0.1, ha0.2] using ha
        have hqa := (Finset.mem_filter.mp (hA₀₀Q haA)).2
        by_cases hb0 : b = x ∨ b = y
        · rcases hb0 with rfl | rfl
          · exact absurd hab hqa.1
          · exact absurd hab hqa.2
        simp [ha0, hb0]
      · intro r
        have hsub : (insert x (insert y A₀₀)).filter
            (fun z => (if z = x ∨ z = y then 0 else 1) = r) ⊆
            if r = 0 then {x, y} else A₀₀ := by
          intro z hz
          obtain ⟨hzM, hzr⟩ := Finset.mem_filter.mp hz
          by_cases hz0 : z = x ∨ z = y
          · simp only [hz0, ↓reduceIte] at hzr; subst hzr
            rcases hz0 with rfl | rfl <;> simp
          · simp only [hz0, ↓reduceIte] at hzr; subst hzr
            push Not at hz0
            simp only [one_ne_zero, ↓reduceIte]
            simpa [hz0.1, hz0.2] using hzM
        refine (?_ : D.IsAcyclic _).mono hsub
        split_ifs
        · exact isAcyclic_pair_of_oriented hOr x y
        · exact hA₀₀
    have hxy_ne : x ≠ y := hxy_eq
    have hacyc_01 : D.IsAcyclic (insert x (insert y A₀₁)) := by
      refine isAcyclic_of_rank_monotone (fun z => if z = x then 0 else if z = y then 2 else 1) ?_ ?_
      · intro p hp q hq hpq
        by_cases hpx : p = x
        · simp only [hpx, ↓reduceIte]; omega
        by_cases hpy : p = y
        · rw [hpy] at hpq
          by_cases hqx : q = x
          · rw [hqx] at hpq; exact absurd hpq hyx
          by_cases hqy : q = y
          · rw [hqy] at hpq; exact absurd hpq (D.loopless y)
          have hqA : q ∈ A₀₁ := by simpa [hqx, hqy] using hq
          exact absurd hpq (Finset.mem_filter.mp (hA₀₁Q hqA)).2.2
        have hpA : p ∈ A₀₁ := by simpa [hpx, hpy] using hp
        by_cases hqx : q = x
        · rw [hqx] at hpq; exact absurd hpq (Finset.mem_filter.mp (hA₀₁Q hpA)).2.1
        by_cases hqy : q = y
        · simp [hpx, hpy, hqy, hxy_ne.symm]
        simp [hpx, hpy, hqx, hqy]
      · intro r
        have hsub : (insert x (insert y A₀₁)).filter
            (fun z => (if z = x then 0 else if z = y then 2 else 1) = r) ⊆
            if r = 0 then {x} else if r = 2 then {y} else A₀₁ := by
          intro z hz
          obtain ⟨hzM, hzr⟩ := Finset.mem_filter.mp hz
          by_cases hzx : z = x
          · simp only [hzx, ↓reduceIte] at hzr; subst hzr; simp [hzx]
          by_cases hzy : z = y
          · simp only [hzy, hxy_ne.symm, ↓reduceIte] at hzr; subst hzr; simp [hzy]
          simp only [hzx, hzy, ↓reduceIte] at hzr; subst hzr
          simp only [one_ne_zero, ↓reduceIte, OfNat.one_ne_ofNat]
          simpa [hzx, hzy] using hzM
        refine (?_ : D.IsAcyclic _).mono hsub
        split_ifs
        · simpa using isAcyclic_pair_of_oriented hOr x x
        · simpa using isAcyclic_pair_of_oriented hOr y y
        · exact hA₀₁
    have hacyc_10 : D.IsAcyclic (insert x (insert y A₁₀)) := by
      refine isAcyclic_of_rank_monotone (fun z => if z = y then 0 else if z = x then 2 else 1) ?_ ?_
      · intro p hp q hq hpq
        by_cases hpy : p = y
        · simp only [hpy, ↓reduceIte]; omega
        by_cases hpx : p = x
        · rw [hpx] at hpq
          by_cases hqy : q = y
          · rw [hqy] at hpq; exact absurd hpq hxy
          by_cases hqx : q = x
          · rw [hqx] at hpq; exact absurd hpq (D.loopless x)
          have hqA : q ∈ A₁₀ := by simpa [hqx, hqy] using hq
          exact absurd hpq (Finset.mem_filter.mp (hA₁₀Q hqA)).2.1
        have hpA : p ∈ A₁₀ := by simpa [hpx, hpy] using hp
        by_cases hqy : q = y
        · rw [hqy] at hpq; exact absurd hpq (Finset.mem_filter.mp (hA₁₀Q hpA)).2.2
        by_cases hqx : q = x
        · simp [hpx, hpy, hqx, hxy_ne]
        simp [hpx, hpy, hqx, hqy]
      · intro r
        have hsub : (insert x (insert y A₁₀)).filter
            (fun z => (if z = y then 0 else if z = x then 2 else 1) = r) ⊆
            if r = 0 then {y} else if r = 2 then {x} else A₁₀ := by
          intro z hz
          obtain ⟨hzM, hzr⟩ := Finset.mem_filter.mp hz
          by_cases hzy : z = y
          · simp only [hzy, ↓reduceIte] at hzr; subst hzr; simp [hzy]
          by_cases hzx : z = x
          · simp only [hzx, hxy_ne, ↓reduceIte] at hzr; subst hzr; simp [hzx]
          simp only [hzy, hzx, ↓reduceIte] at hzr; subst hzr
          simp only [one_ne_zero, ↓reduceIte, OfNat.one_ne_ofNat]
          simpa [hzx, hzy] using hzM
        refine (?_ : D.IsAcyclic _).mono hsub
        split_ifs
        · simpa using isAcyclic_pair_of_oriented hOr y y
        · simpa using isAcyclic_pair_of_oriented hOr x x
        · exact hA₁₀
    have hacyc_11 : D.IsAcyclic (insert x (insert y A₁₁)) := by
      refine isAcyclic_of_rank_monotone (fun z => if z = x ∨ z = y then 1 else 0) ?_ ?_
      · intro a ha b hb hab
        by_cases ha1 : a = x ∨ a = y
        · by_cases hb1 : b = x ∨ b = y
          · simp [ha1, hb1]
          push Not at hb1
          have hbA : b ∈ A₁₁ := by simpa [hb1.1, hb1.2] using hb
          have hqb := (Finset.mem_filter.mp (hA₁₁Q hbA)).2
          rcases ha1 with rfl | rfl
          · exact absurd hab hqb.1
          · exact absurd hab hqb.2
        · simp only [ha1, ↓reduceIte]; omega
      · intro r
        have hsub : (insert x (insert y A₁₁)).filter
            (fun z => (if z = x ∨ z = y then 1 else 0) = r) ⊆
            if r = 1 then {x, y} else A₁₁ := by
          intro z hz
          obtain ⟨hzM, hzr⟩ := Finset.mem_filter.mp hz
          by_cases hz1 : z = x ∨ z = y
          · simp only [hz1, ↓reduceIte] at hzr; subst hzr
            rcases hz1 with rfl | rfl <;> simp
          · simp only [hz1, ↓reduceIte] at hzr; subst hzr
            push Not at hz1
            simp only [zero_ne_one, ↓reduceIte]
            simpa [hz1.1, hz1.2] using hzM
        refine (?_ : D.IsAcyclic _).mono hsub
        split_ifs
        · exact isAcyclic_pair_of_oriented hOr x y
        · exact hA₁₁
    have hlt00 : m + ∑ z ∈ A₀₀, w z < 12 / 29 := by
      rw [← hsum_ins A₀₀ (hA₀₀Q.trans (Finset.filter_subset _ _))]; exact hno _ hacyc_00
    have hlt01 : m + ∑ z ∈ A₀₁, w z < 12 / 29 := by
      rw [← hsum_ins A₀₁ (hA₀₁Q.trans (Finset.filter_subset _ _))]; exact hno _ hacyc_01
    have hlt10 : m + ∑ z ∈ A₁₀, w z < 12 / 29 := by
      rw [← hsum_ins A₁₀ (hA₁₀Q.trans (Finset.filter_subset _ _))]; exact hno _ hacyc_10
    have hlt11 : m + ∑ z ∈ A₁₁, w z < 12 / 29 := by
      rw [← hsum_ins A₁₁ (hA₁₁Q.trans (Finset.filter_subset _ _))]; exact hno _ hacyc_11
    have hR_sum : ∑ z ∈ R, w z = 1 - m := by
      have htot := Finset.sum_sdiff (Finset.subset_univ ({x, y} : Finset V)) (f := w)
      have hpair : ∑ z ∈ ({x, y} : Finset V), w z = m := Finset.sum_pair hxy_eq
      dsimp only [R]
      linarith
    have hQ_sum : ∑ z ∈ R, w z ≤
        ∑ z ∈ Q₀₀, w z + ∑ z ∈ Q₀₁, w z + ∑ z ∈ Q₁₀, w z + ∑ z ∈ Q₁₁, w z := by
      have hsub_u : ∀ S₁ S₂ : Finset V, ∑ z ∈ S₁ ∪ S₂, w z ≤ ∑ z ∈ S₁, w z + ∑ z ∈ S₂, w z := by
        intro S₁ S₂
        have := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := w)
        have hnn : 0 ≤ ∑ z ∈ S₁ ∩ S₂, w z := Finset.sum_nonneg fun z _ => hw z
        linarith
      calc ∑ z ∈ R, w z
          ≤ ∑ z ∈ (Q₀₀ ∪ Q₀₁) ∪ (Q₁₀ ∪ Q₁₁), w z :=
              Finset.sum_le_sum_of_subset_of_nonneg hR_cov fun z _ _ => hw z
        _ ≤ ∑ z ∈ Q₀₀ ∪ Q₀₁, w z + ∑ z ∈ Q₁₀ ∪ Q₁₁, w z := hsub_u _ _
        _ ≤ (∑ z ∈ Q₀₀, w z + ∑ z ∈ Q₀₁, w z) + (∑ z ∈ Q₁₀, w z + ∑ z ∈ Q₁₁, w z) :=
              add_le_add (hsub_u _ _) (hsub_u _ _)
        _ = ∑ z ∈ Q₀₀, w z + ∑ z ∈ Q₀₁, w z + ∑ z ∈ Q₁₀, w z + ∑ z ∈ Q₁₁, w z := by ring
    linarith
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 12 / 29) hrand
  convert hfrac using 1
  norm_num

end SmallPackingAndTwoVertexHit

/-! ## Section 5: Global Stability (`§5.1`), `MAD ≤ 5` (`42/17`, `§5.3`), & `4`-Color `12/5` (`§5.4`) -/

section GlobalStabilityAndDensity

/-- **Paper 1 Theorem (`§5.1`) — Borodin Ten-Pair Finite Stability Gap (Weighted Form):**
From ANY `5`-coloring whose every `2`-color union is acyclic and ANY `5`-degenerate ordering
(e.g. every finite planar orientation via Borodin's acyclic `5`-coloring + Euler's formula),
every probability weighting `w` on `V` admits an induced DAG of weight at least
`2 / 5 + 1 / (10 * (2 ^ |V| - 1))`. -/
theorem borodin_tenPair_weighted_stability [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (c : V → Fin 5)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter (fun v : V => c v = i ∨ c v = j)))
    (ord : Fin (Fintype.card V) ≃ V)
    (hdeg : ∀ k : Fin (Fintype.card V),
      (Finset.univ.filter (fun j : Fin (Fintype.card V) =>
        k.val < j.val ∧ (D.adj (ord k) (ord j) ∨ D.adj (ord j) (ord k)))).card ≤ 5)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) (hsum : ∑ v : V, w v = 1) :
    ∃ A : Finset V, D.IsAcyclic A ∧
      2 / 5 + 1 / (10 * ((2 : ℝ) ^ Fintype.card V - 1)) ≤ ∑ v ∈ A, w v := by
  let n : ℕ := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_pos
    linarith [pow_one (2 : ℝ)]
  set ε : ℝ := 1 / (10 * ((2 : ℝ) ^ n - 1))
  set p₀ : ℝ := 2 / 5 + ε
  have hε_pos : 0 < ε := by positivity
  by_contra hno
  push Not at hno
  let pairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)
  have hpairs_card : pairs.card = 10 := by decide
  let Vpair (p : Fin 5 × Fin 5) : Finset V :=
    Finset.univ.filter (fun v : V => c v = p.1 ∨ c v = p.2)
  let δ (p : Fin 5 × Fin 5) : ℝ := p₀ - ∑ v ∈ Vpair p, w v
  have hδ_pos : ∀ p ∈ pairs, 0 < δ p := fun p _ => by
    dsimp only [δ]
    linarith [hno (Vpair p) (hacyc p.1 p.2)]
  have hsum_Vpair : ∑ p ∈ pairs, ∑ v ∈ Vpair p, w v = 4 := by
    have h1 : ∑ p ∈ pairs, ∑ v ∈ Vpair p, w v =
        ∑ v : V, ∑ p ∈ pairs, (if c v = p.1 ∨ c v = p.2 then w v else 0) := by
      simp_rw [Vpair, Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1]
    have hcnt : ∀ c₀ : Fin 5,
        (pairs.filter (fun p : Fin 5 × Fin 5 => c₀ = p.1 ∨ c₀ = p.2)).card = 4 := by
      decide
    have h2 : ∀ v : V,
        ∑ p ∈ pairs, (if c v = p.1 ∨ c v = p.2 then w v else 0) = 4 * w v := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt (c v)]
      norm_num
    simp_rw [h2, ← Finset.mul_sum, hsum]
    ring
  have hsum_δ : ∑ p ∈ pairs, δ p = 10 * ε := by
    simp_rw [δ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hpairs_card, hsum_Vpair]
    dsimp only [p₀]; ring
  have hδ_le : ∀ p ∈ pairs, δ p ≤ 10 * ε := fun p hp => by
    rw [← hsum_δ]
    exact Finset.single_le_sum (fun q hq => le_of_lt (hδ_pos q hq)) hp
  -- Key step: for every `k : Fin n`, `w (ord k) < ∑_{j < k} w (ord j) + 10 * ε`.
  have hstep : ∀ k : Fin n,
      w (ord k) < (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), w (ord j)) + 10 * ε := by
    intro k
    let Out : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k.val < j.val ∧ D.adj (ord k) (ord j))
    let In : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k.val < j.val ∧ D.adj (ord j) (ord k))
    have hdisj : Disjoint Out In := Finset.disjoint_left.mpr fun j hjO hjI =>
      hOr (ord k) (ord j) (Finset.mem_filter.mp hjO).2.2 (Finset.mem_filter.mp hjI).2.2
    have hsubU : Out ∪ In ⊆ Finset.univ.filter (fun j : Fin n =>
        k.val < j.val ∧ (D.adj (ord k) (ord j) ∨ D.adj (ord j) (ord k))) := by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp h).2.1,
          Or.inl (Finset.mem_filter.mp h).2.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp h).2.1,
          Or.inr (Finset.mem_filter.mp h).2.2⟩
    have hcard_sum : Out.card + In.card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card hsubU).trans (hdeg k)
    -- Helper: given a bad-color set `Bad` of card `≤ 3` containing `c (ord k)`, pick `p ∈ pairs` avoiding `Bad`.
    have hpick : ∀ Bad : Finset (Fin 5), Bad.card ≤ 3 → c (ord k) ∈ Bad →
        ∃ p ∈ pairs, p.1 ∉ Bad ∧ p.2 ∉ Bad := by
      intro Bad hBad _
      let Good : Finset (Fin 5) := Finset.univ \ Bad
      have hGood : 2 ≤ Good.card := by
        have h1 : Good.card = 5 - Bad.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < Good.card)
      have hiB : i ∉ Bad := (Finset.mem_sdiff.mp hi).2
      have hjB : j ∉ Bad := (Finset.mem_sdiff.mp hj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hiB, hjB⟩
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hjB, hiB⟩
    let Earlier : Finset V := (Finset.univ.filter (fun j : Fin n => j.val < k.val)).image ord
    let Later : Finset V := (Finset.univ.filter (fun j : Fin n => k.val < j.val)).image ord
    have hEarlier_sum : ∑ u ∈ Earlier, w u =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), w (ord j) :=
      Finset.sum_image fun _ _ _ _ h => ord.injective h
    have hbound_of_pair : ∀ p ∈ pairs, c (ord k) ≠ p.1 → c (ord k) ≠ p.2 →
        D.IsAcyclic (insert (ord k) (Vpair p ∩ Later)) →
        w (ord k) < (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), w (ord j)) + 10 * ε := by
      intro p hp hc1 hc2 hS
      have hk_not : ord k ∉ Vpair p ∩ Later := fun h => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2 with h1 | h2
        · exact hc1 h1
        · exact hc2 h2
      have hV_sub : Vpair p ⊆ (Vpair p ∩ Later) ∪ Earlier := by
        intro u hu
        have hne : ord.symm u ≠ k := by
          intro heq
          have hu_eq : u = ord k := by rw [← heq, ord.apply_symm_apply]
          subst hu_eq
          rcases (Finset.mem_filter.mp hu).2 with h1 | h2
          · exact hc1 h1
          · exact hc2 h2
        rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨ord.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ord.apply_symm_apply u⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, Finset.mem_image.mpr
            ⟨ord.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ord.apply_symm_apply u⟩⟩)
      have hV_le : ∑ u ∈ Vpair p, w u ≤ ∑ u ∈ Vpair p ∩ Later, w u + ∑ u ∈ Earlier, w u := by
        calc ∑ u ∈ Vpair p, w u
            ≤ ∑ u ∈ (Vpair p ∩ Later) ∪ Earlier, w u :=
                Finset.sum_le_sum_of_subset_of_nonneg hV_sub fun u _ _ => hw u
          _ ≤ ∑ u ∈ Vpair p ∩ Later, w u + ∑ u ∈ Earlier, w u := by
                have := Finset.sum_union_inter (s₁ := Vpair p ∩ Later) (s₂ := Earlier) (f := w)
                have hnn : 0 ≤ ∑ u ∈ (Vpair p ∩ Later) ∩ Earlier, w u :=
                  Finset.sum_nonneg fun u _ => hw u
                linarith
      have hlt_S : w (ord k) + ∑ u ∈ Vpair p ∩ Later, w u < p₀ := by
        simpa [Finset.sum_insert hk_not] using hno (insert (ord k) (Vpair p ∩ Later)) hS
      have hδp : δ p ≤ 10 * ε := hδ_le p hp
      dsimp only [δ] at hδp
      linarith
    by_cases hOut : Out.card ≤ 2
    · let Bad : Finset (Fin 5) := insert (c (ord k)) (Out.image (fun j => c (ord j)))
      have hBad : Bad.card ≤ 3 := by
        calc Bad.card ≤ (Out.image (fun j => c (ord j))).card + 1 := Finset.card_insert_le _ _
          _ ≤ Out.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ 3 := by omega
      obtain ⟨p, hp, hp1, hp2⟩ := hpick Bad hBad (Finset.mem_insert_self _ _)
      have hc1 : c (ord k) ≠ p.1 := fun h => hp1 (h ▸ Finset.mem_insert_self _ _)
      have hc2 : c (ord k) ≠ p.2 := fun h => hp2 (h ▸ Finset.mem_insert_self _ _)
      refine hbound_of_pair p hp hc1 hc2 ?_
      refine isAcyclic_insert_no_out (v := ord k)
        ((hacyc p.1 p.2).mono Finset.inter_subset_left) ?_
      intro u hu hadj
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hu).2 with ⟨j, hj, rfl⟩
      have hjO : j ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2, hadj⟩
      have hcm : c (ord j) ∈ Bad :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjO, rfl⟩)
      rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2 with h1 | h2
      · exact hp1 (h1 ▸ hcm)
      · exact hp2 (h2 ▸ hcm)
    · have hIn : In.card ≤ 2 := by omega
      let Bad : Finset (Fin 5) := insert (c (ord k)) (In.image (fun j => c (ord j)))
      have hBad : Bad.card ≤ 3 := by
        calc Bad.card ≤ (In.image (fun j => c (ord j))).card + 1 := Finset.card_insert_le _ _
          _ ≤ In.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ 3 := by omega
      obtain ⟨p, hp, hp1, hp2⟩ := hpick Bad hBad (Finset.mem_insert_self _ _)
      have hc1 : c (ord k) ≠ p.1 := fun h => hp1 (h ▸ Finset.mem_insert_self _ _)
      have hc2 : c (ord k) ≠ p.2 := fun h => hp2 (h ▸ Finset.mem_insert_self _ _)
      refine hbound_of_pair p hp hc1 hc2 ?_
      refine isAcyclic_insert_no_in (v := ord k)
        ((hacyc p.1 p.2).mono Finset.inter_subset_left) ?_
      intro u hu hadj
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hu).2 with ⟨j, hj, rfl⟩
      have hjI : j ∈ In := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2, hadj⟩
      have hcm : c (ord j) ∈ Bad :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjI, rfl⟩)
      rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2 with h1 | h2
      · exact hp1 (h1 ▸ hcm)
      · exact hp2 (h2 ▸ hcm)
  -- Prefix induction: `∑_{j < m} w (ord j) < ((2 : ℝ) ^ m - 1) * (10 * ε)` for `1 ≤ m ≤ n`.
  have hpref : ∀ m : ℕ, m ≤ n →
      (m = 0 ∧ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), w (ord j) = 0) ∨
      (0 < m ∧ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), w (ord j) <
        ((2 : ℝ) ^ m - 1) * (10 * ε)) := by
    intro m
    induction m with
    | zero => intro _; left; exact ⟨rfl, by simp⟩
    | succ m ih =>
      intro hmn
      right
      refine ⟨Nat.succ_pos m, ?_⟩
      let km : Fin n := ⟨m, by omega⟩
      have hfilt : Finset.univ.filter (fun j : Fin n => j.val < m + 1) =
          insert km (Finset.univ.filter (fun j : Fin n => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, km, Fin.ext_iff]
        omega
      have hnot : km ∉ Finset.univ.filter (fun j : Fin n => j.val < m) := by simp [km]
      rw [hfilt, Finset.sum_insert hnot]
      have hkm := hstep km
      have hkm_eq : Finset.univ.filter (fun j : Fin n => j.val < km.val) =
          Finset.univ.filter (fun j : Fin n => j.val < m) := rfl
      rw [hkm_eq] at hkm
      have hpow_succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ, mul_comm]
      rcases ih (by omega) with ⟨rfl, h0⟩ | ⟨_, hlt⟩
      · rw [h0] at hkm ⊢; norm_num at *; linarith
      · have halg : ((2 : ℝ) ^ (m + 1) - 1) * (10 * ε) =
            2 * (((2 : ℝ) ^ m - 1) * (10 * ε)) + 10 * ε := by rw [hpow_succ]; ring
        linarith
  rcases hpref n le_rfl with ⟨hn0, _⟩ | ⟨_, hlt_n⟩
  · omega
  have hall : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
    ext j; simp
  rw [hall, Equiv.sum_comp ord w, hsum] at hlt_n
  have hprod : ((2 : ℝ) ^ n - 1) * (10 * ε) = 1 := by
    dsimp only [ε]
    have hne : (10 : ℝ) * ((2 : ℝ) ^ n - 1) ≠ 0 := by positivity
    field_simp [hne]
  linarith

/-- **Paper 1 Corollary (`§5.1`) — Borodin Ten-Pair Finite Gap (`HasRandomDAG` & `HasFracAcyclicCover`):** -/
theorem borodin_tenPair_finite_gap [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (c : V → Fin 5)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter (fun v : V => c v = i ∨ c v = j)))
    (ord : Fin (Fintype.card V) ≃ V)
    (hdeg : ∀ k : Fin (Fintype.card V),
      (Finset.univ.filter (fun j : Fin (Fintype.card V) =>
        k.val < j.val ∧ (D.adj (ord k) (ord j) ∨ D.adj (ord j) (ord k)))).card ≤ 5) :
    HasRandomDAG D (2 / 5 + 1 / (10 * ((2 : ℝ) ^ Fintype.card V - 1))) ∧
    D.HasFracAcyclicCover (1 / (2 / 5 + 1 / (10 * ((2 : ℝ) ^ Fintype.card V - 1)))) := by
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ Fintype.card V := by
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ Fintype.card V :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_pos
    linarith [pow_one (2 : ℝ)]
  have hp_pos : 0 < 2 / 5 + 1 / (10 * ((2 : ℝ) ^ Fintype.card V - 1)) := by positivity
  have hrand : HasRandomDAG D (2 / 5 + 1 / (10 * ((2 : ℝ) ^ Fintype.card V - 1))) := by
    rw [hasRandomDAG_iff_weighted_stability D hp_pos]
    exact fun w hw hsum => borodin_tenPair_weighted_stability hOr c hacyc ord hdeg w hw hsum
  exact ⟨hrand, hasFracAcyclicCover_of_hasRandomDAG hp_pos hrand⟩

/-! ### Weighted Bipartite Matching Duality & Layer-Sum Density Bound -/

/-- **Weighted Bipartite Matching Duality (via `DPCG.vonNeumann_minimax` + `TotalUnimodularity`):**
On disjoint finite sets `U, W ⊆ V` with relation `adj : V → V → Prop` and nonnegative vertex
capacities `w : V → ℝ`, if every vertex cover `C ⊆ U ∪ W` of `{(u, v) ∈ U × W | adj u v}` has
weight `≥ τ`, then there exists a fractional matching `f : V → V → ℝ` supported on
`{(u, v) ∈ U × W | adj u v}` respecting vertex capacities `w` with total value `≥ τ`. -/
private lemma weighted_bipartite_matching_duality [Fintype V] [DecidableEq V]
    {U W : Finset V} (hUW : Disjoint U W) (adj : V → V → Prop)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) {τ : ℝ}
    (hcov : ∀ C : Finset V, C ⊆ U ∪ W →
      (∀ u ∈ U, ∀ v ∈ W, adj u v → u ∈ C ∨ v ∈ C) → τ ≤ ∑ v ∈ C, w v) :
    ∃ f : V → V → ℝ,
      (∀ u v, 0 ≤ f u v) ∧
      (∀ u v, ¬ (u ∈ U ∧ v ∈ W ∧ adj u v) → f u v = 0) ∧
      (∀ u ∈ U, ∑ v ∈ W, f u v ≤ w u) ∧
      (∀ v ∈ W, ∑ u ∈ U, f u v ≤ w v) ∧
      τ ≤ ∑ u ∈ U, ∑ v ∈ W, f u v := by
  by_cases hτ0 : τ ≤ 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, fun u _ => by simpa using hw u,
      fun v _ => by simpa using hw v, by simpa using hτ0⟩
  push Not at hτ0
  let SV : Finset V := (U ∪ W).filter (fun v => 0 < w v)
  let SE : Finset (V × V) := (U ×ˢ W).filter (fun e => adj e.1 e.2 ∧ 0 < w e.1 ∧ 0 < w e.2)
  let Z : Finset V := (U ∪ W).filter (fun v => w v = 0)
  have hZ_sum : ∑ v ∈ Z, w v = 0 :=
    Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2
  -- Every cover `C' ⊆ SV` of `SE` extends by `Z` (zero weight) to a full cover of `U × W`, hence `τ ≤ w(C')`.
  have hcov_pos : ∀ C' : Finset V, C' ⊆ SV →
      (∀ e ∈ SE, e.1 ∈ C' ∨ e.2 ∈ C') → τ ≤ ∑ v ∈ C', w v := by
    intro C' hC' hhit
    have hsub : C' ∪ Z ⊆ U ∪ W :=
      Finset.union_subset (hC'.trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hfull : ∀ u ∈ U, ∀ v ∈ W, adj u v → u ∈ C' ∪ Z ∨ v ∈ C' ∪ Z := by
      intro u hu v hv huv
      by_cases hwu : w u = 0
      · exact Or.inl (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hu, hwu⟩))
      by_cases hwv : w v = 0
      · exact Or.inr (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hv, hwv⟩))
      have he : (u, v) ∈ SE := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
        huv, lt_of_le_of_ne (hw u) (Ne.symm hwu), lt_of_le_of_ne (hw v) (Ne.symm hwv)⟩
      rcases hhit (u, v) he with h1 | h2
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inr (Finset.mem_union_left _ h2)
    have h1 := hcov (C' ∪ Z) hsub hfull
    have hdisj : Disjoint C' Z := Finset.disjoint_left.mpr fun v hvC hvZ => by
      have hpos : 0 < w v := (Finset.mem_filter.mp (hC' hvC)).2
      have hz0 : w v = 0 := (Finset.mem_filter.mp hvZ).2
      linarith
    rw [Finset.sum_union hdisj, hZ_sum, add_zero] at h1
    exact h1
  have hSE_ne : SE.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := hcov_pos ∅ (Finset.empty_subset _) (fun e he => by rw [h] at he; exact absurd he (Finset.notMem_empty e))
    simp only [Finset.sum_empty] at h0
    linarith
  have hSV_ne : SV.Nonempty := by
    obtain ⟨e, he⟩ := hSE_ne
    have hmem := Finset.mem_filter.mp he
    exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mp hmem.1).1, hmem.2.2.1⟩⟩
  let _instNE_SE : Nonempty {e // e ∈ SE} := ⟨⟨hSE_ne.choose, hSE_ne.choose_spec⟩⟩
  let _instNE_SV : Nonempty {v // v ∈ SV} := ⟨⟨hSV_ne.choose, hSV_ne.choose_spec⟩⟩
  let M : {e // e ∈ SE} → {v // v ∈ SV} → ℝ := fun e v =>
    (if v.1 = e.1.1 ∨ v.1 = e.1.2 then (1 : ℝ) else 0) / w v.1
  -- Primal optimum `x ∈ Δ(SV)` gives a fractional vertex cover of weight `≤ 1 / γ`, rounded by bipartite TU!
  obtain ⟨x, hx⟩ := exists_rowMin_eq_vPrimal M
  obtain ⟨y, hy⟩ := exists_colMax_eq_vDual M
  have hminimax : vPrimal M = vDual M := vonNeumann_minimax M
  set γ : ℝ := vPrimal M
  have hγ_pos : 0 < γ := by
    have hkap : 0 < kappa M := by
      rw [kappa_eq]
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
      rw [Finset.lt_inf'_iff]
      intro e _
      have he1_SV : e.1.1 ∈ SV :=
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1,
          (Finset.mem_filter.mp e.2).2.2.1⟩
      have hterm : 0 < M e ⟨e.1.1, he1_SV⟩ := by
        dsimp only [M]
        simp only [true_or, ↓reduceIte]
        exact div_pos zero_lt_one (Finset.mem_filter.mp he1_SV).2
      have hnn : ∀ v : {v // v ∈ SV}, 0 ≤ M e v := fun v =>
        div_nonneg (by split_ifs <;> norm_num) (le_of_lt (Finset.mem_filter.mp v.2).2)
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := M e) (fun v _ => hnn v) (Finset.mem_univ (⟨e.1.1, he1_SV⟩ : {v // v ∈ SV})))
    exact lt_of_lt_of_le hkap (kappa_le_vPrimal M)
  -- Bipartite edge-vertex incidence matrix `B_inc : Matrix SE SV ℤ` is TU via `±1` signing on `U / W`!
  let B_inc : Matrix {e // e ∈ SE} {v // v ∈ SV} ℤ := fun e v =>
    if v.1 = e.1.1 ∨ v.1 = e.1.2 then 1 else 0
  have hB_tu : IsTotallyUnimodular B_inc := by
    have hT : HasEquitableRowSigning B_inc.transpose := by
      intro S _
      refine ⟨fun v => if v.1 ∈ U then 1 else -1, fun v _ => by dsimp only; split_ifs <;> simp, fun e => ?_⟩
      have heU : e.1.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
      have heW : e.1.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2
      have he_ne : e.1.1 ≠ e.1.2 := fun h =>
        Finset.disjoint_left.mp hUW heU (h ▸ heW)
      have he2_notU : e.1.2 ∉ U := fun h => Finset.disjoint_left.mp hUW h heW
      have he1_SV : e.1.1 ∈ SV :=
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heU, (Finset.mem_filter.mp e.2).2.2.1⟩
      have he2_SV : e.1.2 ∈ SV :=
        Finset.mem_filter.mpr ⟨Finset.mem_union_right _ heW, (Finset.mem_filter.mp e.2).2.2.2⟩
      let v1 : {v // v ∈ SV} := ⟨e.1.1, he1_SV⟩
      let v2 : {v // v ∈ SV} := ⟨e.1.2, he2_SV⟩
      have hv_ne : v1 ≠ v2 := fun h => he_ne (congrArg Subtype.val h)
      have hsum_eq : ∑ v ∈ S, (if v.1 ∈ U then (1 : ℤ) else -1) * B_inc.transpose v e =
          (if v1 ∈ S then (1 : ℤ) else 0) + (if v2 ∈ S then (-1 : ℤ) else 0) := by
        have hsub : S ∩ {v1, v2} ⊆ S := Finset.inter_subset_left
        rw [← Finset.sum_subset hsub]
        · have hinter : S ∩ ({v1, v2} : Finset _) = ({v1, v2} : Finset _).filter (fun v => v ∈ S) := by
            ext v; simp [and_comm]
          rw [hinter, Finset.sum_filter, Finset.sum_pair hv_ne]
          change (if v1 ∈ S then (if v1.1 ∈ U then (1 : ℤ) else -1) * B_inc e v1 else 0) +
              (if v2 ∈ S then (if v2.1 ∈ U then (1 : ℤ) else -1) * B_inc e v2 else 0) = _
          simp [v1, v2, B_inc, heU, he2_notU]
        · intro v hvS hnot
          have h1 : v ≠ v1 := fun h => hnot (Finset.mem_inter.mpr ⟨hvS, by simp [h]⟩)
          have h2 : v ≠ v2 := fun h => hnot (Finset.mem_inter.mpr ⟨hvS, by simp [h]⟩)
          have hn1 : v.1 ≠ e.1.1 := fun h => h1 (Subtype.ext h)
          have hn2 : v.1 ≠ e.1.2 := fun h => h2 (Subtype.ext h)
          change (if v.1 ∈ U then (1 : ℤ) else -1) * B_inc e v = 0
          simp [B_inc, hn1, hn2]
      rw [hsum_eq, mem_pm_one_zero_iff]
      split_ifs <;> omega
    exact (isTotallyUnimodular_of_equitableRowSigning hT).transpose
  -- Build fractional cover `z ∈ BoxPoly B_inc 0 1 1 2` from `x`.
  let z : {v // v ∈ SV} → ℝ := fun v => min 1 (x v / (γ * w v.1))
  have hz_mem : z ∈ BoxPoly B_inc (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 2) := by
    refine ⟨fun v => ⟨?_, ?_⟩, fun e => ?_⟩
    · dsimp only [z]
      simp only [Int.cast_zero]
      exact le_min zero_le_one (div_nonneg (x.nonneg v)
        (mul_nonneg (le_of_lt hγ_pos) (le_of_lt (Finset.mem_filter.mp v.2).2)))
    · dsimp only [z]; simp only [Int.cast_one]; exact min_le_left _ _
    have heU : e.1.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
    have heW : e.1.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2
    have he_ne : e.1.1 ≠ e.1.2 := fun h => Finset.disjoint_left.mp hUW heU (h ▸ heW)
    have he1_SV : e.1.1 ∈ SV :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heU, (Finset.mem_filter.mp e.2).2.2.1⟩
    have he2_SV : e.1.2 ∈ SV :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ heW, (Finset.mem_filter.mp e.2).2.2.2⟩
    let v1 : {v // v ∈ SV} := ⟨e.1.1, he1_SV⟩
    let v2 : {v // v ∈ SV} := ⟨e.1.2, he2_SV⟩
    have hv_ne : v1 ≠ v2 := fun h => he_ne (congrArg Subtype.val h)
    have hsum_B : ∑ v : {v // v ∈ SV}, (B_inc e v : ℝ) * z v = z v1 + z v2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({v1, v2} : Finset _))]
      · rw [Finset.sum_pair hv_ne]; simp [B_inc, v1, v2]
      · intro v _ hnot
        have hn1 : v.1 ≠ e.1.1 := fun h => hnot (by have : v = v1 := Subtype.ext h; simp [this])
        have hn2 : v.1 ≠ e.1.2 := fun h => hnot (by have : v = v2 := Subtype.ext h; simp [this])
        simp [B_inc, hn1, hn2]
    have hsum_M : matVec M x e = x v1 / w v1.1 + x v2 / w v2.1 := by
      unfold matVec
      rw [← Finset.sum_subset (Finset.subset_univ ({v1, v2} : Finset _))]
      · rw [Finset.sum_pair hv_ne]
        simp only [M, v1, v2, true_or, or_true, ↓reduceIte, one_div]
        ring
      · intro v _ hnot
        have hn1 : v.1 ≠ e.1.1 := fun h => hnot (by have : v = v1 := Subtype.ext h; simp [this])
        have hn2 : v.1 ≠ e.1.2 := fun h => hnot (by have : v = v2 := Subtype.ext h; simp [this])
        simp [M, hn1, hn2]
    have hrow : γ ≤ x v1 / w v1.1 + x v2 / w v2.1 := by
      rw [← hsum_M, ← hx]; exact rowMin_le M x e
    have hdiv_ge : 1 ≤ x v1 / (γ * w v1.1) + x v2 / (γ * w v2.1) := by
      have h1 : (x v1 / w v1.1 + x v2 / w v2.1) / γ = x v1 / (γ * w v1.1) + x v2 / (γ * w v2.1) := by
        field_simp [ne_of_gt hγ_pos, ne_of_gt (Finset.mem_filter.mp he1_SV).2,
          ne_of_gt (Finset.mem_filter.mp he2_SV).2]
      rw [← h1, one_le_div hγ_pos]; exact hrow
    rw [hsum_B]
    have h01_1 : z v1 ≤ 1 := min_le_left _ _
    have h01_2 : z v2 ≤ 1 := min_le_left _ _
    have hge1 : 1 ≤ z v1 + z v2 := by
      have ha : 0 ≤ x v1 / (γ * w v1.1) := div_nonneg (x.nonneg v1)
        (mul_nonneg (le_of_lt hγ_pos) (le_of_lt (Finset.mem_filter.mp he1_SV).2))
      have hb : 0 ≤ x v2 / (γ * w v2.1) := div_nonneg (x.nonneg v2)
        (mul_nonneg (le_of_lt hγ_pos) (le_of_lt (Finset.mem_filter.mp he2_SV).2))
      dsimp only [z]
      rcases le_total 1 (x v1 / (γ * w v1.1)) with h1 | h1 <;>
        rcases le_total 1 (x v2 / (γ * w v2.1)) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]; linarith
      · rw [min_eq_left h1, min_eq_right h2]; linarith
      · rw [min_eq_right h1, min_eq_left h2]; linarith
      · rw [min_eq_right h1, min_eq_right h2]; exact hdiv_ge
    exact ⟨by simpa using hge1, by norm_num; linarith⟩
  -- Round `z` to an integral cover `c_int` via `tu_box_polytope_exists_int_min`, obtaining `τ ≤ 1 / γ`!
  obtain ⟨c_int, hc_mem, hc_min⟩ := tu_box_polytope_exists_int_min hB_tu
    (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun v => w v.1) ⟨z, hz_mem⟩
  let C' : Finset V := (Finset.univ.filter (fun v : {v // v ∈ SV} => c_int v = 1)).image Subtype.val
  have hC'_sub : C' ⊆ SV := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨v', _, rfl⟩
    exact v'.2
  have hC'_hit : ∀ e ∈ SE, e.1 ∈ C' ∨ e.2 ∈ C' := by
    intro e he
    let e' : {e // e ∈ SE} := ⟨e, he⟩
    have heU : e.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have heW : e.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    have he_ne : e.1 ≠ e.2 := fun h => Finset.disjoint_left.mp hUW heU (h ▸ heW)
    have he1_SV : e.1 ∈ SV :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heU, (Finset.mem_filter.mp he).2.2.1⟩
    have he2_SV : e.2 ∈ SV :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ heW, (Finset.mem_filter.mp he).2.2.2⟩
    let v1 : {v // v ∈ SV} := ⟨e.1, he1_SV⟩
    let v2 : {v // v ∈ SV} := ⟨e.2, he2_SV⟩
    have hv_ne : v1 ≠ v2 := fun h => he_ne (congrArg Subtype.val h)
    have hrow := (hc_mem.2 e').1
    have hsum_B : ∑ v : {v // v ∈ SV}, (B_inc e' v : ℝ) * (c_int v : ℝ) =
        (c_int v1 : ℝ) + (c_int v2 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({v1, v2} : Finset _))]
      · rw [Finset.sum_pair hv_ne]; simp [B_inc, e', v1, v2]
      · intro v _ hnot
        have hn1 : v.1 ≠ e.1 := fun h => hnot (by
          have : v = v1 := Subtype.ext h
          simp [this])
        have hn2 : v.1 ≠ e.2 := fun h => hnot (by
          have : v = v2 := Subtype.ext h
          simp [this])
        simp [B_inc, e', hn1, hn2]
    rw [hsum_B] at hrow
    have h01 : ∀ v : {v // v ∈ SV}, c_int v = 0 ∨ c_int v = 1 := fun v => by
      have hb := hc_mem.1 v
      dsimp only at hb
      have h0 : (0 : ℤ) ≤ c_int v := by exact_mod_cast hb.1
      have h1 : c_int v ≤ 1 := by exact_mod_cast hb.2
      omega
    have hge : 1 ≤ c_int v1 + c_int v2 := by
      have : ((1 : ℤ) : ℝ) ≤ ((c_int v1 + c_int v2 : ℤ) : ℝ) := by simpa using hrow
      exact_mod_cast this
    rcases h01 v1 with h1 | h1
    · have h2 : c_int v2 = 1 := by rcases h01 v2 with h | h <;> omega
      exact Or.inr (Finset.mem_image.mpr ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
  have hC'_sum : ∑ v ∈ C', w v = ∑ v : {v // v ∈ SV}, w v.1 * (c_int v : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hb := hc_mem.1 v
    dsimp only at hb
    have h0 : (0 : ℤ) ≤ c_int v := by exact_mod_cast hb.1
    have h1 : c_int v ≤ 1 := by exact_mod_cast hb.2
    by_cases hc1 : c_int v = 1
    · simp [hc1]
    · have hc0 : c_int v = 0 := by omega
      simp [hc0]
  have hτ_le_invγ : τ ≤ 1 / γ := by
    calc τ ≤ ∑ v ∈ C', w v := hcov_pos C' hC'_sub hC'_hit
      _ = ∑ v : {v // v ∈ SV}, w v.1 * (c_int v : ℝ) := hC'_sum
      _ ≤ ∑ v : {v // v ∈ SV}, w v.1 * z v := hc_min z hz_mem
      _ ≤ ∑ v : {v // v ∈ SV}, w v.1 * (x v / (γ * w v.1)) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw v.1)
      _ = ∑ v : {v // v ∈ SV}, x v / γ := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hwv : w v.1 ≠ 0 := ne_of_gt (Finset.mem_filter.mp v.2).2
            field_simp [hwv, ne_of_gt hγ_pos]
      _ = (∑ v : {v // v ∈ SV}, x v) / γ := by rw [Finset.sum_div]
      _ = 1 / γ := by rw [x.sum_eq_one]
  -- Extract fractional matching `f u v = y (u, v) / γ` from the dual optimum `y ∈ Δ(SE)`!
  let f : V → V → ℝ := fun u v => if h : (u, v) ∈ SE then y ⟨(u, v), h⟩ / γ else 0
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [f]
    split_ifs with h
    · exact div_nonneg (y.nonneg ⟨(u, v), h⟩) (le_of_lt hγ_pos)
    · exact le_rfl
  · intro u v hnot
    dsimp only [f]
    have hnSE : (u, v) ∉ SE := fun h => by
      have hm := Finset.mem_filter.mp h
      have hp := Finset.mem_product.mp hm.1
      exact hnot ⟨hp.1, hp.2, hm.2.1⟩
    simp [hnSE]
  · intro u hu
    by_cases hwu : 0 < w u
    · have hu_SV : u ∈ SV := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hu, hwu⟩
      have hcol := (le_colMax M y ⟨u, hu_SV⟩).trans (by rw [hy, ← hminimax])
      unfold matTVec at hcol
      have hsum_f : ∑ v ∈ W, f u v =
          (∑ e : {e // e ∈ SE}, if u = e.1.1 ∨ u = e.1.2 then y e else 0) / γ := by
        rw [Finset.sum_div]
        have h1 : ∑ e : {e // e ∈ SE}, (if u = e.1.1 ∨ u = e.1.2 then y e else 0) / γ =
            ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ SE} => e.1.1 = u), y e / γ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hne2 : u ≠ e.1.2 := fun h =>
            Finset.disjoint_left.mp hUW hu (h ▸ (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2)
          by_cases h1 : e.1.1 = u
          · simp [h1]
          · simp [h1, Ne.symm h1, hne2]
        rw [h1]
        have h2 : ∑ v ∈ W, f u v = ∑ v ∈ W.filter (fun v => (u, v) ∈ SE), f u v := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => by
            dsimp only [f]; split_ifs <;> rfl
        rw [h2]
        refine Finset.sum_bij (fun v hv => ⟨(u, v), (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro v₁ _ v₂ _ heq; exact congrArg (fun x => x.1.2) heq
        · intro e he
          have he1 : e.1.1 = u := (Finset.mem_filter.mp he).2
          have heW : e.1.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2
          refine ⟨e.1.2, Finset.mem_filter.mpr ⟨heW, ?_⟩, ?_⟩
          · rw [← he1]; exact e.2
          · apply Subtype.ext; apply Prod.ext; exact he1.symm; rfl
        · intro v hv
          have hmem : (u, v) ∈ SE := (Finset.mem_filter.mp hv).2
          simp [f, hmem]
      rw [hsum_f]
      have hcol' : (∑ e : {e // e ∈ SE}, if u = e.1.1 ∨ u = e.1.2 then y e else 0) / w u ≤ γ := by
        rw [Finset.sum_div]
        refine le_trans ?_ hcol
        refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
        dsimp only [M]
        split_ifs <;> ring
      rw [div_le_iff₀ hγ_pos]
      rw [div_le_iff₀ hwu] at hcol'
      linarith
    · have h0 : ∑ v ∈ W, f u v = 0 := Finset.sum_eq_zero fun v _ => by
        have hnSE : (u, v) ∉ SE := fun h => hwu (Finset.mem_filter.mp h).2.2.1
        simp [f, hnSE]
      rw [h0]; exact hw u
  · intro v hv
    by_cases hwv : 0 < w v
    · have hv_SV : v ∈ SV := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hv, hwv⟩
      have hcol := (le_colMax M y ⟨v, hv_SV⟩).trans (by rw [hy, ← hminimax])
      unfold matTVec at hcol
      have hsum_f : ∑ u ∈ U, f u v =
          (∑ e : {e // e ∈ SE}, if v = e.1.1 ∨ v = e.1.2 then y e else 0) / γ := by
        rw [Finset.sum_div]
        have h1 : ∑ e : {e // e ∈ SE}, (if v = e.1.1 ∨ v = e.1.2 then y e else 0) / γ =
            ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ SE} => e.1.2 = v), y e / γ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hne1 : v ≠ e.1.1 := fun h =>
            Finset.disjoint_right.mp hUW hv (h ▸ (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1)
          by_cases h2 : e.1.2 = v
          · simp [h2]
          · simp [h2, hne1, Ne.symm h2]
        rw [h1]
        have h2 : ∑ u ∈ U, f u v = ∑ u ∈ U.filter (fun u => (u, v) ∈ SE), f u v := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => by
            dsimp only [f]; split_ifs <;> rfl
        rw [h2]
        refine Finset.sum_bij (fun u hu => ⟨(u, v), (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
        · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro u₁ _ u₂ _ heq; exact congrArg (fun x => x.1.1) heq
        · intro e he
          have he2 : e.1.2 = v := (Finset.mem_filter.mp he).2
          have heU : e.1.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
          refine ⟨e.1.1, Finset.mem_filter.mpr ⟨heU, ?_⟩, ?_⟩
          · rw [← he2]; exact e.2
          · apply Subtype.ext; apply Prod.ext; rfl; exact he2.symm
        · intro u hu
          have hmem : (u, v) ∈ SE := (Finset.mem_filter.mp hu).2
          simp [f, hmem]
      rw [hsum_f]
      have hcol' : (∑ e : {e // e ∈ SE}, if v = e.1.1 ∨ v = e.1.2 then y e else 0) / w v ≤ γ := by
        rw [Finset.sum_div]
        refine le_trans ?_ hcol
        refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
        dsimp only [M]
        split_ifs <;> ring
      rw [div_le_iff₀ hγ_pos]
      rw [div_le_iff₀ hwv] at hcol'
      linarith
    · have h0 : ∑ u ∈ U, f u v = 0 := Finset.sum_eq_zero fun u _ => by
        have hnSE : (u, v) ∉ SE := fun h => hwv (Finset.mem_filter.mp h).2.2.2
        simp [f, hnSE]
      rw [h0]; exact hw v
  · have htot : ∑ u ∈ U, ∑ v ∈ W, f u v = 1 / γ := by
      rw [← Finset.sum_product']
      have h1 : ∑ e ∈ U ×ˢ W, f e.1 e.2 = ∑ e ∈ SE, f e.1 e.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ hn => ?_
        simp [f, hn]
      rw [h1]
      have h2 : ∑ e ∈ SE, f e.1 e.2 = (∑ e : {e // e ∈ SE}, y e) / γ := by
        rw [Finset.sum_div, ← Finset.sum_attach SE]
        refine Finset.sum_congr rfl fun e _ => by simp [f, e.2]
      rw [h2, y.sum_eq_one]
    rw [htot]
    exact hτ_le_invγ

/-- Every finite type `V` admits an enumeration `e : Fin (Fintype.card V) ≃ V` along which
a real function `w : V → ℝ` is monotonically nondecreasing. -/
private lemma exists_monotone_equiv [Fintype V] (w : V → ℝ) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j : Fin (Fintype.card V), i ≤ j → w (e i) ≤ w (e j) := by
  classical
  have hgen : ∀ n : ℕ, ∀ (S : Finset V), S.card = n →
      ∃ e : Fin n ≃ {v // v ∈ S}, ∀ i j : Fin n, i ≤ j → w (e i).1 ≤ w (e j).1 := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hempty : S = ∅ := Finset.card_eq_zero.mp hS
      refine ⟨⟨fun i => Fin.elim0 i, fun v => by
          rcases v with ⟨v, hv⟩; rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v),
        fun i => Fin.elim0 i, fun v => by
          rcases v with ⟨v, hv⟩; rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v)⟩,
        fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image S w hSne
      have hcard' : (S.erase m).card = n := by rw [Finset.card_erase_of_mem hmS, hS]; simp
      obtain ⟨e', he'_mono⟩ := ih (S.erase m) hcard'
      let toFun : Fin (n + 1) → {v // v ∈ S} := fun i =>
        if h0 : i.val = 0 then ⟨m, hmS⟩
        else ⟨(e' ⟨i.val - 1, by omega⟩).1, Finset.mem_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2⟩
      let invFun : {v // v ∈ S} → Fin (n + 1) := fun v =>
        if hv : v.1 = m then ⟨0, Nat.succ_pos n⟩
        else ⟨(e'.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).val + 1, by omega⟩
      have hleft : Function.LeftInverse invFun toFun := by
        intro i
        dsimp only [toFun, invFun]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]
          exact Fin.ext h0.symm
        · simp only [h0, ↓reduceDIte]
          have hne : (e' ⟨i.val - 1, by omega⟩).1 ≠ m :=
            Finset.ne_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2
          simp only [hne, ↓reduceDIte]
          have heq : e'.symm ⟨(e' ⟨i.val - 1, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2⟩⟩ =
              ⟨i.val - 1, by omega⟩ := e'.symm_apply_apply _
          apply Fin.ext
          dsimp only
          rw [heq]
          dsimp only
          omega
      have hright : Function.RightInverse invFun toFun := by
        intro v
        dsimp only [toFun, invFun]
        by_cases hv : v.1 = m
        · simp only [hv, ↓reduceDIte]
          exact Subtype.ext hv.symm
        · simp only [hv, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          apply Subtype.ext
          dsimp only
          rw [Fin.eta]
          exact congrArg Subtype.val (e'.apply_symm_apply ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩)
      refine ⟨⟨toFun, invFun, hleft, hright⟩, fun i j hij => ?_⟩
      change w (toFun i).1 ≤ w (toFun j).1
      dsimp only [toFun]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceDIte]; exact le_rfl
        · simp only [hj0, ↓reduceDIte]
          exact hm_min _ (Finset.mem_of_mem_erase (e' ⟨j.val - 1, by omega⟩).2)
      · have hj0 : j.val ≠ 0 := by have : i.val ≤ j.val := hij; omega
        simp only [hi0, hj0, ↓reduceDIte]
        exact he'_mono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
          (show i.val - 1 ≤ j.val - 1 by have : i.val ≤ j.val := hij; omega)
  obtain ⟨e, he⟩ := hgen (Fintype.card V) Finset.univ Finset.card_univ
  let eV : {v : V // v ∈ (Finset.univ : Finset V)} ≃ V :=
    ⟨Subtype.val, fun v => ⟨v, Finset.mem_univ v⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e.trans eV, fun i j hij => he i j hij⟩

/-- **Discrete Layer-Sum Density Bound:**
If every induced subgraph `S` has directed-edge count `∑ u ∈ S, ∑ v ∈ S, [adj u v] ≤ d * |S|`,
then for every nonnegative vertex weighting `w : V → ℝ`:
`∑ u, ∑ v, [adj u v] min(w u, w v) ≤ d * ∑ v, w v`. -/
private lemma layer_sum_edge_le [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] {d : ℝ}
    (hdeg : ∀ S : Finset V, (∑ u ∈ S, ∑ v ∈ S, if adj u v then (1 : ℝ) else 0) ≤ d * (S.card : ℝ))
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    (∑ u : V, ∑ v : V, if adj u v then min (w u) (w v) else 0) ≤ d * ∑ v : V, w v := by
  let n : ℕ := Fintype.card V
  obtain ⟨e, he_mono⟩ := exists_monotone_equiv w
  let Δ : Fin n → ℝ := fun k =>
    if hk : k.val = 0 then w (e k) else w (e k) - w (e ⟨k.val - 1, by omega⟩)
  have hΔ_nn : ∀ k : Fin n, 0 ≤ Δ k := by
    intro k
    dsimp only [Δ]
    split_ifs with hk
    · exact hw (e k)
    · have hle : (⟨k.val - 1, by omega⟩ : Fin n) ≤ k := by
        show k.val - 1 ≤ k.val; omega
      linarith [he_mono _ _ hle]
  have hw_eq : ∀ m : Fin n, w (e m) = ∑ k : Fin n, if k ≤ m then Δ k else 0 := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin n)]
      · simp [Δ]
      · intro k _ hkne
        have hgt : ¬ k ≤ ⟨0, hm⟩ := fun h => hkne (Fin.ext (Nat.eq_zero_of_le_zero h))
        simp [hgt]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      have hprev := ih (by omega)
      have hsplit : (∑ k : Fin n, if k ≤ (⟨m + 1, hm⟩ : Fin n) then Δ k else 0) =
          Δ ⟨m + 1, hm⟩ + ∑ k : Fin n, if k ≤ (⟨m, by omega⟩ : Fin n) then Δ k else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have hset : Finset.univ.filter (fun k : Fin n => k ≤ ⟨m + 1, hm⟩) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun k : Fin n => k ≤ ⟨m, by omega⟩)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff]
          omega
        have hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n => k ≤ ⟨m, by omega⟩) := by
          simp [Fin.le_def]
        rw [hset, Finset.sum_insert hnot]
      rw [hsplit, ← hprev]
      dsimp only [Δ]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      ring
  have hmin_eq : ∀ i j : Fin n,
      min (w (e i)) (w (e j)) = ∑ k : Fin n, if k ≤ i ∧ k ≤ j then Δ k else 0 := by
    intro i j
    rcases le_total i j with hij | hji
    · rw [min_eq_left (he_mono i j hij), hw_eq i]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k ≤ i
      · simp [hki, hki.trans hij]
      · simp [hki]
    · rw [min_eq_right (he_mono j i hji), hw_eq j]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkj : k ≤ j
      · simp [hkj, hkj.trans hji]
      · simp [hkj]
  have hL : (∑ u : V, ∑ v : V, if adj u v then min (w u) (w v) else 0) =
      ∑ k : Fin n, Δ k * ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j), if adj (e i) (e j) then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    calc ∑ i : Fin n, ∑ j : Fin n, (if adj (e i) (e j) then min (w (e i)) (w (e j)) else 0)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (if k ≤ i ∧ k ≤ j then Δ k * (if adj (e i) (e j) then (1 : ℝ) else 0) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hadj : adj (e i) (e j)
          · simp [hadj, hmin_eq i j]
          · simp [hadj]
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            (if k ≤ i ∧ k ≤ j then Δ k * (if adj (e i) (e j) then (1 : ℝ) else 0) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (if k ≤ i ∧ k ≤ j then Δ k * (if adj (e i) (e j) then (1 : ℝ) else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ k : Fin n, Δ k * ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j),
              if adj (e i) (e j) then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hki : k ≤ i
          · simp only [hki, true_and, ↓reduceIte]
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by by_cases hkj : k ≤ j <;> simp [hkj]
          · simp [hki]
  rw [hL]
  have hstep_le : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j),
          if adj (e i) (e j) then (1 : ℝ) else 0) ≤
      d * ((Finset.univ.filter (fun i : Fin n => k ≤ i)).card : ℝ) := by
    intro k
    let Sk : Finset V := (Finset.univ.filter (fun i : Fin n => k ≤ i)).image e
    have hcard : Sk.card = (Finset.univ.filter (fun i : Fin n => k ≤ i)).card :=
      Finset.card_image_of_injective _ e.injective
    have hsum_img : ∑ u ∈ Sk, ∑ v ∈ Sk, (if adj u v then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j),
            if adj (e i) (e j) then (1 : ℝ) else 0 := by
      dsimp only [Sk]
      rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_image (fun _ _ _ _ h => e.injective h)
    rw [← hsum_img, ← hcard]
    exact hdeg Sk
  calc (∑ k : Fin n, Δ k * ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j), if adj (e i) (e j) then (1 : ℝ) else 0)
      ≤ ∑ k : Fin n, Δ k * (d * ((Finset.univ.filter (fun i : Fin n => k ≤ i)).card : ℝ)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hstep_le k) (hΔ_nn k)
    _ = d * ∑ k : Fin n, ∑ i : Fin n, if k ≤ i then Δ k else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    _ = d * ∑ i : Fin n, w (e i) := by
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (hw_eq i).symm
    _ = d * ∑ v : V, w v := by rw [Equiv.sum_comp e w]

/-! ### Exact Transport-Multiplier Certificate (`§5.3`, `β = (0, 36, 44, 28, 24)`) -/

/-- Exact 12-entry integer transport multiplier `L(H, P, j, l)` (`§5.3`):
row = `|P ∩ H|` (`0, 1, 2`), col = `2 * [j ∈ H] + [l ∈ H]`. -/
def multTable (r c : ℕ) : ℤ :=
  match r, c with
  | 0, 0 => 9
  | 0, 1 => 19
  | 0, 2 => 7
  | 0, 3 => 21
  | 1, 0 => -1
  | 1, 1 => 1
  | 1, 2 => -1
  | 1, 3 => 9
  | 2, 0 => -11
  | 2, 1 => -3
  | 2, 2 => -7
  | 2, 3 => 1
  | _, _ => 0

/-- Exact integer bonus vector `β = (0, 36, 44, 28, 24)` (`§5.3`). -/
def bonusInt (t : ℕ) : ℤ :=
  match t with
  | 0 => 0
  | 1 => 36
  | 2 => 44
  | 3 => 28
  | 4 => 24
  | _ => 0

/-- Multiplier `L(H, P, j, l)` on `Finset (Fin 5)`. -/
def multInt (H P : Finset (Fin 5)) (j l : Fin 5) : ℤ :=
  multTable (P ∩ H).card ((if j ∈ H then 2 else 0) + (if l ∈ H then 1 else 0))

private lemma multTable_le_21 (r c : ℕ) : multTable r c ≤ 21 := by
  rcases r with _ | _ | _ | r <;> rcases c with _ | _ | _ | _ | c <;> simp [multTable]

private lemma multInt_le_21 (H P : Finset (Fin 5)) (j l : Fin 5) : multInt H P j l ≤ 21 :=
  multTable_le_21 _ _

private lemma bonusInt_nonneg (t : ℕ) : 0 ≤ bonusInt t := by
  rcases t with _ | _ | _ | _ | _ | t <;> simp [bonusInt]

/-- Bitmask evaluation of `multInt` for fast pure-kernel verification of the 16 role identities
and 128 edge inequalities (pure-kernel verified). -/
private def maskMem (m : ℕ) (c : Fin 5) : Bool := (m >>> c.val) % 2 == 1

private def maskCard (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin 5 => maskMem m c = true)).card

private def maskInterCard (m1 m2 : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin 5 => maskMem m1 c = true ∧ maskMem m2 c = true)).card

private def multMask (hm pm : ℕ) (j l : Fin 5) : ℤ :=
  multTable (maskInterCard pm hm) ((if maskMem hm j then 2 else 0) + (if maskMem hm l then 1 else 0))

private def bitOf (c : Fin 5) : ℕ := 1 <<< c.val

private lemma p53_role_id_zero :
    ∀ h : Fin 16,
      let hm : ℕ := 2 * h.val
      (∑ j : Fin 5, ∑ l : Fin 5,
        if j ≠ 0 ∧ l ≠ 0 ∧ j ≠ l then
          multMask hm (31 - bitOf 0 - bitOf j - bitOf l) j l
        else 0) + (maskCard hm : ℤ) * bonusInt (maskCard hm) = 108 := by
  decide +kernel

private lemma p53_edge_ineq_01 :
    ∀ h : Fin 8, ∀ k : Fin 16,
      let hm : ℕ := 2 + 4 * h.val
      let km : ℕ := (k.val % 2) + 4 * (k.val / 2)
      bonusInt (maskCard hm) +
        (∑ j : Fin 5, ∑ k' : Fin 5, ∑ l : Fin 5,
          if j.val ≥ 2 ∧ k'.val ≥ 2 ∧ l.val ≥ 2 ∧ j ≠ k' ∧ j ≠ l ∧ k' ≠ l then
            max (0 : ℤ) (multMask hm (bitOf 1 + bitOf k') j l + multMask km (bitOf 0 + bitOf j) k' l)
          else 0) ≤ 84 := by
  decide +kernel

private lemma multInt_map_perm (σ : Equiv.Perm (Fin 5)) (H P : Finset (Fin 5)) (j l : Fin 5) :
    multInt (H.map σ.toEmbedding) (P.map σ.toEmbedding) (σ j) (σ l) = multInt H P j l := by
  have hinter : (P.map σ.toEmbedding ∩ H.map σ.toEmbedding).card = (P ∩ H).card := by
    have : P.map σ.toEmbedding ∩ H.map σ.toEmbedding = (P ∩ H).map σ.toEmbedding := by
      ext x; simp
    rw [this, Finset.card_map]
  simp only [multInt, hinter, Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- Encoding a `Finset (Fin 5)` as a 5-bit mask `∑ c ∈ S, 2 ^ c.val`. -/
private def setMask (S : Finset (Fin 5)) : ℕ := ∑ c ∈ S, 1 <<< c.val

private lemma maskMem_setMask (S : Finset (Fin 5)) (c : Fin 5) :
    maskMem (setMask S) c = decide (c ∈ S) := by
  have h1 : ∀ c : Fin 5, ∀ S : Finset (Fin 5),
      ((∑ x ∈ S, 1 <<< x.val) >>> c.val) % 2 = if c ∈ S then 1 else 0 := by
    intro c S
    have hpow : ∀ x : Fin 5, 1 <<< x.val = 2 ^ x.val := fun x => by fin_cases x <;> decide
    simp_rw [hpow]
    have hsplit : (∑ x ∈ S, 2 ^ x.val) =
        (∑ x ∈ S.filter (fun x : Fin 5 => x.val < c.val), 2 ^ x.val) +
        (if c ∈ S then 2 ^ c.val else 0) +
        (∑ x ∈ S.filter (fun x : Fin 5 => c.val < x.val), 2 ^ x.val) := by
      have h1 : S = (S.filter (fun x : Fin 5 => x.val < c.val)) ∪
          (S.filter (fun x : Fin 5 => x.val = c.val)) ∪
          (S.filter (fun x : Fin 5 => c.val < x.val)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro hx; rcases lt_trichotomy x.val c.val with h | h | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd1 : Disjoint (S.filter (fun x : Fin 5 => x.val < c.val))
          (S.filter (fun x : Fin 5 => x.val = c.val)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint ((S.filter (fun x : Fin 5 => x.val < c.val)) ∪
          (S.filter (fun x : Fin 5 => x.val = c.val)))
          (S.filter (fun x : Fin 5 => c.val < x.val)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have hc := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with h | h
          · have := (Finset.mem_filter.mp h).2; omega
          · have := (Finset.mem_filter.mp h).2; omega
      conv_lhs => rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
      congr 2
      have hfilt : S.filter (fun x : Fin 5 => x.val = c.val) = if c ∈ S then {c} else ∅ := by
        ext x
        split_ifs with hc
        · simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
          exact ⟨fun h => h.2, fun h => ⟨(Fin.ext h) ▸ hc, h⟩⟩
        · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hx h; exact hc ((Fin.ext h) ▸ hx)
      rw [hfilt]; split_ifs <;> simp
    have hlow : (∑ x ∈ S.filter (fun x : Fin 5 => x.val < c.val), 2 ^ x.val) < 2 ^ c.val := by
      calc (∑ x ∈ S.filter (fun x : Fin 5 => x.val < c.val), 2 ^ x.val)
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => x.val < c.val), 2 ^ x.val :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ < 2 ^ c.val := by fin_cases c <;> decide
    have hhi : ∃ q : ℕ, (∑ x ∈ S.filter (fun x : Fin 5 => c.val < x.val), 2 ^ x.val) =
        2 ^ (c.val + 1) * q := by
      have hdiv : ∀ x ∈ S.filter (fun x : Fin 5 => c.val < x.val), 2 ^ (c.val + 1) ∣ 2 ^ x.val :=
        fun x hx => Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2)
      exact Finset.dvd_sum hdiv
    obtain ⟨q, hq⟩ := hhi
    rw [hsplit, hq, Nat.shiftRight_eq_div_pow]
    have hpos : 0 < 2 ^ c.val := by positivity
    have hpow2 : 2 ^ (c.val + 1) * q = 2 ^ c.val * (2 * q) := by rw [pow_succ]; ring
    rw [hpow2, Nat.add_mul_div_left _ _ hpos]
    by_cases hc : c ∈ S
    · simp only [hc, ↓reduceIte]
      have h1 : ((∑ x ∈ S.filter (fun x : Fin 5 => x.val < c.val), 2 ^ x.val) + 2 ^ c.val) / 2 ^ c.val = 1 := by
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlow]
      rw [h1]; omega
    · simp only [hc, ↓reduceIte, add_zero, Nat.div_eq_of_lt hlow]; omega
  dsimp only [maskMem, setMask]
  rw [h1 c S]
  by_cases hc : c ∈ S <;> simp [hc]

private lemma setMask_lt_32 (S : Finset (Fin 5)) : setMask S < 32 := by
  have h1 : setMask S ≤ setMask Finset.univ :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have h2 : setMask Finset.univ = 31 := by decide
  omega

private lemma maskCard_setMask (S : Finset (Fin 5)) : maskCard (setMask S) = S.card := by
  dsimp only [maskCard]
  congr 1
  ext c
  simp [maskMem_setMask]

private lemma multMask_setMask (H P : Finset (Fin 5)) (j l : Fin 5) :
    multMask (setMask H) (setMask P) j l = multInt H P j l := by
  dsimp only [multMask, multInt, maskInterCard]
  have hinter : Finset.univ.filter (fun c : Fin 5 =>
      maskMem (setMask P) c = true ∧ maskMem (setMask H) c = true) = P ∩ H := by
    ext c; simp [maskMem_setMask]
  rw [hinter, maskMem_setMask, maskMem_setMask]
  by_cases hj : j ∈ H <;> by_cases hl : l ∈ H <;> simp [hj, hl]

/-- **Vertex-Role Identity (all 5 colors `c₀`, all 16 subsets `H` avoiding `c₀`):**
The 12 role multipliers plus `|H| * bonus(|H|)` sum to `108`. -/
private lemma p53_role_sum (c₀ : Fin 5) (H : Finset (Fin 5)) (hc₀ : c₀ ∉ H) :
    (∑ j : Fin 5, ∑ l : Fin 5,
      if j ≠ c₀ ∧ l ≠ c₀ ∧ j ≠ l then
        multInt H (Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l)) j l
      else 0) + (H.card : ℤ) * bonusInt H.card = 108 := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap c₀ 0
  let H' : Finset (Fin 5) := H.map σ.toEmbedding
  have h0H' : (0 : Fin 5) ∉ H' := by
    intro h
    rcases Finset.mem_map.mp h with ⟨x, hx, hxeq⟩
    have : x = c₀ := σ.injective (hxeq.trans (Equiv.swap_apply_left c₀ 0).symm)
    exact hc₀ (this ▸ hx)
  have hH'_card : H'.card = H.card := Finset.card_map _
  have hmask_even : setMask H' % 2 = 0 := by
    have hm := maskMem_setMask H' 0
    simp only [h0H', decide_false] at hm
    change ((setMask H' >>> 0) % 2 == 1) = false at hm
    simp only [Nat.shiftRight_zero, beq_eq_false_iff_ne] at hm
    omega
  have hlt : setMask H' / 2 < 16 := by have := setMask_lt_32 H'; omega
  have hbase := p53_role_id_zero ⟨setMask H' / 2, hlt⟩
  have hm_eq : 2 * (setMask H' / 2) = setMask H' := by omega
  dsimp only at hbase
  rw [hm_eq, maskCard_setMask, hH'_card] at hbase
  rw [← hbase]
  congr 1
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc0_eq : σ.symm 0 = c₀ := Equiv.swap_apply_right c₀ 0
  have hcond : (σ.symm j ≠ c₀ ∧ σ.symm l ≠ c₀ ∧ σ.symm j ≠ σ.symm l) ↔ (j ≠ 0 ∧ l ≠ 0 ∧ j ≠ l) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun h => h1 (h ▸ hc0_eq), fun h => h2 (h ▸ hc0_eq), fun h => h3 (congrArg σ.symm h)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun h => h1 (σ.symm.injective (h.trans hc0_eq.symm)),
             fun h => h2 (σ.symm.injective (h.trans hc0_eq.symm)),
             fun h => h3 (σ.symm.injective h)⟩
  split_ifs with h1 h2 h3
  · rw [← multInt_map_perm σ]
    simp only [Equiv.apply_symm_apply]
    have hP_map : (Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ σ.symm j ∧ x ≠ σ.symm l)).map
        σ.toEmbedding = Finset.univ.filter (fun x : Fin 5 => x ≠ 0 ∧ x ≠ j ∧ x ≠ l) := by
      ext y
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun h0 => h1 (h0 ▸ hc0_eq), fun hj => h2 (congrArg σ.symm hj), fun hl => h3 (congrArg σ.symm hl)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun h0 => h1 (σ.symm.injective (h0.trans hc0_eq.symm)),
               fun hj => h2 (σ.symm.injective hj), fun hl => h3 (σ.symm.injective hl)⟩
    rw [hP_map, ← multMask_setMask]
    congr 1
    have hset_sub : setMask (Finset.univ.filter (fun x : Fin 5 => x ≠ 0 ∧ x ≠ j ∧ x ≠ l)) =
        31 - bitOf 0 - bitOf j - bitOf l := by
      rcases h2 with ⟨hj0, hl0, hjl⟩
      clear * - hj0 hl0 hjl
      fin_cases j <;> fin_cases l <;> first | contradiction | decide
    exact hset_sub
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h3) h1
  · rfl

/-- **Crossing-Arc Inequality (all distinct `c₀ ≠ c₁`, all `H` with `c₀ ∉ H, c₁ ∈ H`, all `K` with `c₁ ∉ K`):**
`bonus(|H|) + ∑_{(j,k,l) ∈ Perm(others)} max 0 (L(H, {c₁, k}, j, l) + L(K, {c₀, j}, k, l)) ≤ 84`. -/
private lemma p53_edge_bound (c₀ c₁ : Fin 5) (hcne : c₀ ≠ c₁)
    (H K : Finset (Fin 5)) (hc₀H : c₀ ∉ H) (hc₁H : c₁ ∈ H) (hc₁K : c₁ ∉ K) :
    bonusInt H.card +
      (∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        if j ≠ c₀ ∧ j ≠ c₁ ∧ k ≠ c₀ ∧ k ≠ c₁ ∧ l ≠ c₀ ∧ l ≠ c₁ ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
          max (0 : ℤ) (multInt H ({c₁, k} : Finset (Fin 5)) j l +
            multInt K ({c₀, j} : Finset (Fin 5)) k l)
        else 0) ≤ 84 := by
  -- Build a permutation `σ : Equiv.Perm (Fin 5)` sending `c₀ ↦ 0` and `c₁ ↦ 1`.
  let τ : Equiv.Perm (Fin 5) := Equiv.swap c₀ 0
  let σ : Equiv.Perm (Fin 5) := τ.trans (Equiv.swap (τ c₁) 1)
  have hτc1_ne0 : τ c₁ ≠ 0 := fun h => hcne (τ.injective (h.trans (Equiv.swap_apply_left c₀ 0).symm)).symm
  have hσ0 : σ c₀ = 0 := by
    dsimp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_left c₀ 0, Equiv.swap_apply_of_ne_of_ne hτc1_ne0.symm (by decide)]
  have hσ1 : σ c₁ = 1 := by
    dsimp only [σ, Equiv.trans_apply]
    exact Equiv.swap_apply_left (τ c₁) 1
  let H' : Finset (Fin 5) := H.map σ.toEmbedding
  let K' : Finset (Fin 5) := K.map σ.toEmbedding
  have h0H' : (0 : Fin 5) ∉ H' := by
    intro h; rcases Finset.mem_map.mp h with ⟨x, hx, hxeq⟩
    exact hc₀H ((σ.injective (hxeq.trans hσ0.symm)) ▸ hx)
  have h1H' : (1 : Fin 5) ∈ H' := Finset.mem_map.mpr ⟨c₁, hc₁H, hσ1⟩
  have h1K' : (1 : Fin 5) ∉ K' := by
    intro h; rcases Finset.mem_map.mp h with ⟨x, hx, hxeq⟩
    exact hc₁K ((σ.injective (hxeq.trans hσ1.symm)) ▸ hx)
  have hmH0 : setMask H' % 2 = 0 := by
    have hm := maskMem_setMask H' 0
    simp only [h0H', decide_false] at hm
    change ((setMask H' >>> 0) % 2 == 1) = false at hm
    simp only [Nat.shiftRight_zero, beq_eq_false_iff_ne] at hm; omega
  have hmH1 : (setMask H' / 2) % 2 = 1 := by
    have hm := maskMem_setMask H' 1
    simp only [h1H', decide_true] at hm
    change ((setMask H' >>> 1) % 2 == 1) = true at hm
    simp only [Nat.shiftRight_eq_div_pow, pow_one, beq_iff_eq] at hm
    exact hm
  have hmK1 : (setMask K' / 2) % 2 = 0 := by
    have hm := maskMem_setMask K' 1
    simp only [h1K', decide_false] at hm
    change ((setMask K' >>> 1) % 2 == 1) = false at hm
    simp only [Nat.shiftRight_eq_div_pow, pow_one, beq_eq_false_iff_ne] at hm
    omega
  have hH'_lt : setMask H' / 4 < 8 := by have := setMask_lt_32 H'; omega
  have hK'_idx_lt : setMask K' % 2 + 2 * (setMask K' / 4) < 16 := by
    have := setMask_lt_32 K'; omega
  have hbase := p53_edge_ineq_01 ⟨setMask H' / 4, hH'_lt⟩
    ⟨setMask K' % 2 + 2 * (setMask K' / 4), hK'_idx_lt⟩
  dsimp only at hbase
  have hH_rec : 2 + 4 * (setMask H' / 4) = setMask H' := by omega
  have hK_rec : (setMask K' % 2 + 2 * (setMask K' / 4)) % 2 +
      4 * ((setMask K' % 2 + 2 * (setMask K' / 4)) / 2) = setMask K' := by omega
  rw [hH_rec, hK_rec, maskCard_setMask, Finset.card_map] at hbase
  refine le_trans ?_ hbase
  refine le_of_eq (congrArg (bonusInt H.card + ·) ?_)
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hσs0 : σ.symm 0 = c₀ := by rw [← hσ0, Equiv.symm_apply_apply]
  have hσs1 : σ.symm 1 = c₁ := by rw [← hσ1, Equiv.symm_apply_apply]
  have hne0 : ∀ x : Fin 5, σ.symm x ≠ c₀ ↔ x ≠ 0 := fun x => by
    constructor <;> intro h h'
    · exact h (h' ▸ hσs0)
    · exact h (σ.symm.injective (h'.trans hσs0.symm))
  have hne1 : ∀ x : Fin 5, σ.symm x ≠ c₁ ↔ x ≠ 1 := fun x => by
    constructor <;> intro h h'
    · exact h (h' ▸ hσs1)
    · exact h (σ.symm.injective (h'.trans hσs1.symm))
  have hge2 : ∀ x : Fin 5, (x ≠ 0 ∧ x ≠ 1) ↔ x.val ≥ 2 := fun x => by
    fin_cases x <;> decide
  have hcond : (σ.symm j ≠ c₀ ∧ σ.symm j ≠ c₁ ∧ σ.symm k ≠ c₀ ∧ σ.symm k ≠ c₁ ∧
      σ.symm l ≠ c₀ ∧ σ.symm l ≠ c₁ ∧ σ.symm j ≠ σ.symm k ∧ σ.symm j ≠ σ.symm l ∧
      σ.symm k ≠ σ.symm l) ↔
      (j.val ≥ 2 ∧ k.val ≥ 2 ∧ l.val ≥ 2 ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) := by
    simp only [hne0, hne1, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    have hj := hge2 j; have hk := hge2 k; have hl := hge2 l
    tauto
  split_ifs with h1 h2 h3
  · congr 1
    rw [← multInt_map_perm σ H ({c₁, σ.symm k} : Finset (Fin 5)),
        ← multInt_map_perm σ K ({c₀, σ.symm j} : Finset (Fin 5))]
    simp only [Equiv.apply_symm_apply]
    have hP1 : ({c₁, σ.symm k} : Finset (Fin 5)).map σ.toEmbedding = {1, k} := by
      ext y; simp [hσ1]
    have hP2 : ({c₀, σ.symm j} : Finset (Fin 5)).map σ.toEmbedding = {0, j} := by
      ext y; simp [hσ0]
    rw [hP1, hP2, ← multMask_setMask, ← multMask_setMask]
    have hm1 : setMask ({1, k} : Finset (Fin 5)) = bitOf 1 + bitOf k := by
      have hk1 : (1 : Fin 5) ≠ k := by omega
      simp [setMask, Finset.sum_pair hk1, bitOf]
    have hm2 : setMask ({0, j} : Finset (Fin 5)) = bitOf 0 + bitOf j := by
      have hj0 : (0 : Fin 5) ≠ j := by omega
      simp [setMask, Finset.sum_pair hj0, bitOf]
    rw [hm1, hm2]
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h3) h1
  · rfl

/-- Auxiliary Fin 5 color-pair combinatorial bijection lemmas for `mad_le_five_42_17`
(proved purely structurally, avoiding recursion-depth blowups on `Finset (Fin 5)`). -/
private def p53Pairs2 : Finset (Finset (Fin 5)) :=
  Finset.univ.filter (fun P : Finset (Fin 5) => P.card = 2)

private def p53OrdPairs : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  (p53Pairs2 ×ˢ p53Pairs2).filter (fun AB => Disjoint AB.1 AB.2)

private def p53PairOf (c₀ j l : Fin 5) : Finset (Fin 5) × Finset (Fin 5) :=
  ({c₀, j}, Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l))

private def p53Triples (c₀ c₁ : Fin 5) : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun t =>
    t.1 ≠ c₀ ∧ t.1 ≠ c₁ ∧ t.2.1 ≠ c₀ ∧ t.2.1 ≠ c₁ ∧
    t.2.2 ≠ c₀ ∧ t.2.2 ≠ c₁ ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private lemma p53_pairOf_mem (c₀ j l : Fin 5) (hj : j ≠ c₀) (hl : l ≠ c₀) (hjl : j ≠ l) :
    p53PairOf c₀ j l ∈ p53OrdPairs ∧ c₀ ∈ (p53PairOf c₀ j l).1 := by
  have hcard1 : ({c₀, j} : Finset (Fin 5)).card = 2 := Finset.card_pair hj.symm
  have hcard2 : (Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l)).card = 2 := by
    have heq : Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l) =
        Finset.univ \ ({c₀, j, l} : Finset (Fin 5)) := by
      ext x; simp [not_or]
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h3 : ({c₀, j, l} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hj.symm, hl.symm]), Finset.card_pair hjl]
    omega
  have hdisj : Disjoint ({c₀, j} : Finset (Fin 5))
      (Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have hm := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact hm.1 rfl
      · exact hm.2.1 (Finset.mem_singleton.mp h1')
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard1⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2⟩⟩, hdisj⟩, by simp [p53PairOf]⟩

private lemma p53_pairOf_inj (c₀ j₁ l₁ j₂ l₂ : Fin 5)
    (hj₁ : j₁ ≠ c₀) (hl₁ : l₁ ≠ c₀) (hjl₁ : j₁ ≠ l₁)
    (hj₂ : j₂ ≠ c₀) (_hl₂ : l₂ ≠ c₀) (_hjl₂ : j₂ ≠ l₂)
    (heq : p53PairOf c₀ j₁ l₁ = p53PairOf c₀ j₂ l₂) : j₁ = j₂ ∧ l₁ = l₂ := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp only [p53PairOf] at h1 h2
  have hj_eq : j₁ = j₂ := by
    have hmem : j₁ ∈ ({c₀, j₂} : Finset (Fin 5)) := h1 ▸ by simp
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd h hj₁
    · exact Finset.mem_singleton.mp h
  subst hj_eq
  have hl_eq : l₁ = l₂ := by
    by_contra hne
    have hmem : l₁ ∈ Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j₁ ∧ x ≠ l₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₁, hjl₁.symm, hne⟩
    rw [← h2] at hmem
    exact (Finset.mem_filter.mp hmem).2.2.2 rfl
  exact ⟨rfl, hl_eq⟩

private lemma p53_pairOf_surj (c₀ : Fin 5) (AB : Finset (Fin 5) × Finset (Fin 5))
    (hAB : AB ∈ p53OrdPairs) (hc₀ : c₀ ∈ AB.1) :
    ∃ j l : Fin 5, j ≠ c₀ ∧ l ≠ c₀ ∧ j ≠ l ∧ p53PairOf c₀ j l = AB := by
  have hABm := Finset.mem_filter.mp hAB
  have hABp := Finset.mem_product.mp hABm.1
  have hcard1 : AB.1.card = 2 := (Finset.mem_filter.mp hABp.1).2
  have hcard2 : AB.2.card = 2 := (Finset.mem_filter.mp hABp.2).2
  have herase : (AB.1.erase c₀).card = 1 := by rw [Finset.card_erase_of_mem hc₀, hcard1]
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp herase
  have hj_mem : j ∈ AB.1.erase c₀ := hj_eq ▸ Finset.mem_singleton_self j
  have hj_ne : j ≠ c₀ := Finset.ne_of_mem_erase hj_mem
  have hA_eq : ({c₀, j} : Finset (Fin 5)) = AB.1 := by
    have h1 : insert c₀ (AB.1.erase c₀) = AB.1 := Finset.insert_erase hc₀
    rw [hj_eq] at h1; exact h1
  have hrem_card : (Finset.univ \ (AB.1 ∪ AB.2)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hABm.2, hcard1, hcard2]
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hl_mem : l ∈ Finset.univ \ (AB.1 ∪ AB.2) := hl_eq ▸ Finset.mem_singleton_self l
  have hl_not : l ∉ AB.1 ∪ AB.2 := (Finset.mem_sdiff.mp hl_mem).2
  have hl_ne_c0 : l ≠ c₀ := fun h => hl_not (Finset.mem_union_left _ (h ▸ hc₀))
  have hl_ne_j : j ≠ l := fun h => hl_not (Finset.mem_union_left _ (h ▸ Finset.mem_of_mem_erase hj_mem))
  have hB_eq : Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l) = AB.2 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx0, hxj, hxl⟩
      have hxA : x ∉ AB.1 := by rw [← hA_eq]; simp [hx0, hxj]
      have hx_in : x ∈ AB.1 ∪ AB.2 := by
        by_contra hnot
        have : x ∈ Finset.univ \ (AB.1 ∪ AB.2) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
        rw [hl_eq, Finset.mem_singleton] at this
        exact hxl this
      exact (Finset.mem_union.mp hx_in).resolve_left hxA
    · intro hxB
      have hxA : x ∉ AB.1 := Finset.disjoint_right.mp hABm.2 hxB
      exact ⟨fun h => hxA (h ▸ hc₀),
             fun h => hxA (h ▸ Finset.mem_of_mem_erase hj_mem),
             fun h => hl_not (Finset.mem_union_right _ (h ▸ hxB))⟩
  exact ⟨j, l, hj_ne, hl_ne_c0, hl_ne_j, Prod.ext hA_eq hB_eq⟩

private lemma p53_triples_bij (c₀ c₁ : Fin 5) (hc01 : c₀ ≠ c₁)
    (g : Finset (Fin 5) × Finset (Fin 5) → ℝ) :
    (∑ AB ∈ p53OrdPairs.filter (fun AB => c₀ ∈ AB.1 ∧ c₁ ∈ AB.2), g AB) =
      ∑ t ∈ p53Triples c₀ c₁, g ({c₀, t.1}, {c₁, t.2.1}) := by
  symm
  refine Finset.sum_bij (fun t _ => ({c₀, t.1}, {c₁, t.2.1})) ?_ ?_ ?_ ?_
  · intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3, h4, _, _, h7, _, _⟩
    have hdisj : Disjoint ({c₀, t.1} : Finset (Fin 5)) ({c₁, t.2.1} : Finset (Fin 5)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hc01 h
        · exact h3 h.symm
        · exact h2 h
        · exact h7 h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h1.symm⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h4.symm⟩⟩, hdisj⟩, by simp⟩
  · intro t1 ht1 t2 ht2 heq
    rcases (Finset.mem_filter.mp ht1).2 with ⟨h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
    rcases (Finset.mem_filter.mp ht2).2 with ⟨h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    have hf1 := congrArg Prod.fst heq
    have hf2 := congrArg Prod.snd heq
    dsimp only at hf1 hf2
    have hj : t1.1 = t2.1 := by
      have hm : t1.1 ∈ ({c₀, t2.1} : Finset (Fin 5)) := hf1 ▸ by simp
      rcases Finset.mem_insert.mp hm with h | h
      · exact absurd h h11
      · exact Finset.mem_singleton.mp h
    have hk : t1.2.1 = t2.2.1 := by
      have hm : t1.2.1 ∈ ({c₁, t2.2.1} : Finset (Fin 5)) := hf2 ▸ by simp
      rcases Finset.mem_insert.mp hm with h | h
      · exact absurd h h14
      · exact Finset.mem_singleton.mp h
    have hl : t1.2.2 = t2.2.2 := by
      have hcard : ({c₀, c₁, t1.1, t1.2.1} : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hc01, h11.symm, h13.symm]),
            Finset.card_insert_of_notMem (by simp [h12.symm, h14.symm]),
            Finset.card_pair h17]
      have hrem : (Finset.univ \ ({c₀, c₁, t1.1, t1.2.1} : Finset (Fin 5))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem
      have h1z : t1.2.2 = z := by
        have hm : t1.2.2 ∈ Finset.univ \ ({c₀, c₁, t1.1, t1.2.1} : Finset (Fin 5)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h15, h16, h18.symm, h19.symm]⟩
        rw [hz, Finset.mem_singleton] at hm; exact hm
      have h2z : t2.2.2 = z := by
        have hm : t2.2.2 ∈ Finset.univ \ ({c₀, c₁, t1.1, t1.2.1} : Finset (Fin 5)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hj, hk, h25, h26, h28.symm, h29.symm]⟩
        rw [hz, Finset.mem_singleton] at hm; exact hm
      exact h1z.trans h2z.symm
    exact Prod.ext hj (Prod.ext hk hl)
  · intro AB hAB
    have hABm := Finset.mem_filter.mp hAB
    obtain ⟨j, l, hj0, hl0, hjl, hEq⟩ := p53_pairOf_surj c₀ AB hABm.1 hABm.2.1
    have hABf := Finset.mem_filter.mp hABm.1
    have hABp := Finset.mem_product.mp hABf.1
    have hcard2 : AB.2.card = 2 := (Finset.mem_filter.mp hABp.2).2
    have her2 : (AB.2.erase c₁).card = 1 := by rw [Finset.card_erase_of_mem hABm.2.2, hcard2]
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp her2
    have hk_mem : k ∈ AB.2.erase c₁ := hk_eq ▸ Finset.mem_singleton_self k
    have hk1 : k ≠ c₁ := Finset.ne_of_mem_erase hk_mem
    have hB_eq : ({c₁, k} : Finset (Fin 5)) = AB.2 := by
      have h1 := Finset.insert_erase hABm.2.2; rw [hk_eq] at h1; exact h1
    have hA_eq : ({c₀, j} : Finset (Fin 5)) = AB.1 := congrArg Prod.fst hEq
    have hB_filt : Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l) = AB.2 :=
      congrArg Prod.snd hEq
    have hc1_filt := (Finset.mem_filter.mp (hB_filt.symm ▸ hABm.2.2)).2
    have hk_filt := (Finset.mem_filter.mp (hB_filt.symm ▸ Finset.mem_of_mem_erase hk_mem)).2
    refine ⟨(j, k, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hj0, hc1_filt.2.1.symm, hk_filt.1, hk1, hl0, hc1_filt.2.2.symm,
      hk_filt.2.1.symm, hjl, hk_filt.2.2⟩, Prod.ext hA_eq hB_eq⟩
  · intro _ _; rfl

private lemma p53_triples_pairOf1 (c₀ c₁ : Fin 5) (hc01 : c₀ ≠ c₁)
    (t : Fin 5 × Fin 5 × Fin 5) (ht : t ∈ p53Triples c₀ c₁) :
    p53PairOf c₀ t.1 t.2.2 = ({c₀, t.1}, {c₁, t.2.1}) := by
  rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp only [p53PairOf]
  refine Prod.ext rfl ?_
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hx0, hxj, hxl⟩
    have hcard : ({c₀, c₁, t.1, t.2.1, t.2.2} : Finset (Fin 5)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hc01, h1.symm, h3.symm, h5.symm]),
          Finset.card_insert_of_notMem (by simp [h2.symm, h4.symm, h6.symm]),
          Finset.card_insert_of_notMem (by simp [h7, h8]),
          Finset.card_pair h9]
    have hall : ({c₀, c₁, t.1, t.2.1, t.2.2} : Finset (Fin 5)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hx : x ∈ ({c₀, c₁, t.1, t.2.1, t.2.2} : Finset (Fin 5)) := hall ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  · rintro (rfl | rfl)
    · exact ⟨hc01.symm, h2.symm, h6.symm⟩
    · exact ⟨h3, h7.symm, h9⟩

private lemma p53_triples_pairOf2 (c₀ c₁ : Fin 5) (hc01 : c₀ ≠ c₁)
    (t : Fin 5 × Fin 5 × Fin 5) (ht : t ∈ p53Triples c₀ c₁) :
    p53PairOf c₁ t.2.1 t.2.2 = ({c₁, t.2.1}, {c₀, t.1}) := by
  rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have ht' : (t.2.1, t.1, t.2.2) ∈ p53Triples c₁ c₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, h3, h2, h1, h6, h5, h7.symm, h9, h8⟩
  exact p53_triples_pairOf1 c₁ c₀ hc01.symm (t.2.1, t.1, t.2.2) ht'

/-- **Paper 1 Flagship Theorem (`§5.3`) — `MAD ≤ 5` Crossing-Edge Bound (`vecChiF ≤ 42 / 17`):**
Let `D` be any finite oriented digraph with a `5`-coloring `c : V → Fin 5` whose every `2`-color
union is acyclic, and whose crossing-edge undirected graph has maximum average degree at most `5`
(i.e. `∀ S, 2 |E_cross(S)| ≤ 5 |S|`). Then `D` admits a random induced DAG with marginal `17 / 42`
and `HasFracAcyclicCover D (42 / 17)`. -/
theorem mad_le_five_42_17 [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (c : V → Fin 5)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter (fun v : V => c v = i ∨ c v = j)))
    (hmad : ∀ S : Finset V,
      (∑ u ∈ S, ∑ v ∈ S, if (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v then (1 : ℝ) else 0) ≤
        5 * (S.card : ℝ)) :
    HasRandomDAG D (17 / 42) ∧ D.HasFracAcyclicCover (42 / 17) := by
  have hrand : HasRandomDAG D (17 / 42) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 17 / 42)]
    intro w hw hsum
    -- Let `a` be the maximum acyclic subset weight under `w`.
    let Acyc : Finset (Finset V) := Finset.univ.filter D.IsAcyclic
    have hAcyc_ne : Acyc.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, D.isAcyclic_empty⟩⟩
    let a : ℝ := Acyc.sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
    obtain ⟨Aopt, hAopt_mem, hAopt_eq⟩ :=
      Finset.exists_mem_eq_sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
    have hAopt_acyc : D.IsAcyclic Aopt := (Finset.mem_filter.mp hAopt_mem).2
    have hle_a : ∀ X : Finset V, D.IsAcyclic X → ∑ v ∈ X, w v ≤ a := fun X hX =>
      Finset.le_sup' (fun S => ∑ v ∈ S, w v) (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩)
    -- Show `17 / 42 ≤ a`; then `Aopt` witnesses weighted stability!
    suffices ha_ge : (17 / 42 : ℝ) ≤ a by
      exact ⟨Aopt, hAopt_acyc, by linarith⟩
    set ε : ℝ := a - 2 / 5
    -- Index all 10 unordered color pairs as `P ∈ p53Pairs2`.
    let pairs2 := p53Pairs2
    have hpairs2_card : pairs2.card = 10 := by decide
    let Vof (P : Finset (Fin 5)) : Finset V := Finset.univ.filter (fun v : V => c v ∈ P)
    have hVof_acyc : ∀ P ∈ pairs2, D.IsAcyclic (Vof P) := by
      intro P hP
      obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hP).2
      have hEq : Vof ({i, j} : Finset (Fin 5)) = Finset.univ.filter (fun v : V => c v = i ∨ c v = j) := by
        ext v; simp [Vof]
      rw [hEq]
      exact hacyc i j
    let δ (P : Finset (Fin 5)) : ℝ := a - ∑ v ∈ Vof P, w v
    have hsum_Vof : ∑ P ∈ pairs2, ∑ v ∈ Vof P, w v = 4 := by
      have h1 : ∑ P ∈ pairs2, ∑ v ∈ Vof P, w v =
          ∑ v : V, ∑ P ∈ pairs2, (if c v ∈ P then w v else 0) := by
        simp_rw [Vof, Finset.sum_filter]
        exact Finset.sum_comm
      rw [h1]
      have hcnt : ∀ c₀ : Fin 5, (pairs2.filter (fun P : Finset (Fin 5) => c₀ ∈ P)).card = 4 := by
        decide
      have h2 : ∀ v : V, ∑ P ∈ pairs2, (if c v ∈ P then w v else 0) = 4 * w v := by
        intro v
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt (c v)]
        norm_num
      simp_rw [h2, ← Finset.mul_sum, hsum]
      ring
    have hsum_δ : ∑ P ∈ pairs2, δ P = 10 * ε := by
      simp_rw [δ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hpairs2_card, hsum_Vof]
      dsimp only [ε]; ring
    -- Ordered disjoint pairs `(A, B)` of 2-color sets (30 total).
    let ordPairs := p53OrdPairs
    -- Extract a fractional bipartite matching `f AB` for each `(A, B) ∈ ordPairs` with value `≥ w(V_A) + w(V_B) - a`.
    have hex_match : ∀ AB : Finset (Fin 5) × Finset (Fin 5), AB ∈ ordPairs →
        ∃ f : V → V → ℝ,
          (∀ u v, 0 ≤ f u v) ∧
          (∀ u v, ¬ (u ∈ Vof AB.1 ∧ v ∈ Vof AB.2 ∧ D.adj u v) → f u v = 0) ∧
          (∀ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f u v ≤ w u) ∧
          (∀ v ∈ Vof AB.2, ∑ u ∈ Vof AB.1, f u v ≤ w v) ∧
          (∑ u ∈ Vof AB.1, w u) + (∑ v ∈ Vof AB.2, w v) - a ≤
            ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f u v := by
      intro AB hAB
      have hABm := Finset.mem_filter.mp hAB
      have hABp := Finset.mem_product.mp hABm.1
      have hdisj_V : Disjoint (Vof AB.1) (Vof AB.2) :=
        Finset.disjoint_left.mpr fun v h1 h2 =>
          Finset.disjoint_left.mp hABm.2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      refine weighted_bipartite_matching_duality hdisj_V D.adj w hw ?_
      intro C hC hhit
      let R : Finset V := (Vof AB.1 ∪ Vof AB.2) \ C
      have hR_acyc : D.IsAcyclic R := by
        refine isAcyclic_of_rank_monotone (fun v => if v ∈ Vof AB.2 then 0 else 1) ?_ ?_
        · intro u hu v hv huv
          have huR := Finset.mem_sdiff.mp hu
          have hvR := Finset.mem_sdiff.mp hv
          by_cases hu2 : u ∈ Vof AB.2
          · simp only [hu2, ↓reduceIte]; omega
          have hu1 : u ∈ Vof AB.1 := (Finset.mem_union.mp huR.1).resolve_right hu2
          by_cases hv2 : v ∈ Vof AB.2
          · exfalso
            rcases hhit u hu1 v hv2 huv with huC | hvC
            · exact huR.2 huC
            · exact hvR.2 hvC
          simp [hu2, hv2]
        · intro r
          have hsub : R.filter (fun v => (if v ∈ Vof AB.2 then 0 else 1) = r) ⊆
              if r = 0 then Vof AB.2 else Vof AB.1 := by
            intro v hv
            obtain ⟨hvR, hvr⟩ := Finset.mem_filter.mp hv
            by_cases hv2 : v ∈ Vof AB.2
            · simp only [hv2, ↓reduceIte] at hvr; subst hvr; simp [hv2]
            · simp only [hv2, ↓reduceIte] at hvr; subst hvr
              simp only [one_ne_zero, ↓reduceIte]
              exact (Finset.mem_union.mp (Finset.mem_sdiff.mp hvR).1).resolve_right hv2
          refine (?_ : D.IsAcyclic _).mono hsub
          split_ifs
          · exact hVof_acyc AB.2 hABp.2
          · exact hVof_acyc AB.1 hABp.1
      have hRa : ∑ v ∈ R, w v ≤ a := hle_a R hR_acyc
      have htot := Finset.sum_sdiff hC (f := w)
      rw [Finset.sum_union hdisj_V] at htot
      dsimp only [R] at hRa
      linarith
    choose f_raw hf_nn hf_supp hf_out hf_in hf_val using hex_match
    let f (AB : Finset (Fin 5) × Finset (Fin 5)) (u v : V) : ℝ :=
      if h : AB ∈ ordPairs then f_raw AB h u v else 0
    have hf_nn' : ∀ AB u v, 0 ≤ f AB u v := fun AB u v => by
      dsimp only [f]; split_ifs with h; exact hf_nn AB h u v; exact le_rfl
    have hf_le_min : ∀ AB u v, f AB u v ≤ min (w u) (w v) := fun AB u v => by
      dsimp only [f]
      split_ifs with h
      · by_cases huv : u ∈ Vof AB.1 ∧ v ∈ Vof AB.2 ∧ D.adj u v
        · refine le_min ?_ ?_
          · calc f_raw AB h u v ≤ ∑ v' ∈ Vof AB.2, f_raw AB h u v' :=
                  Finset.single_le_sum (fun v' _ => hf_nn AB h u v') huv.2.1
              _ ≤ w u := hf_out AB h u huv.1
          · calc f_raw AB h u v ≤ ∑ u' ∈ Vof AB.1, f_raw AB h u' v :=
                  Finset.single_le_sum (fun u' _ => hf_nn AB h u' v) huv.1
              _ ≤ w v := hf_in AB h v huv.2.1
        · rw [hf_supp AB h u v huv]; exact le_min (hw u) (hw v)
      · exact le_min (hw u) (hw v)
    -- Order vertices by nondecreasing weight: `e : Fin n ≃ V`.
    let n : ℕ := Fintype.card V
    obtain ⟨e, he_mono⟩ := exists_monotone_equiv w
    have hlt_le : ∀ u v : V, (e.symm u).val < (e.symm v).val → w u ≤ w v := fun u v hlt => by
      have h1 := he_mono (e.symm u) (e.symm v) (le_of_lt hlt)
      simpa using h1
    -- Role sets `Htail u` and `Hhead u` of distinct colors seen at higher neighbors in each role.
    let Htail (u : V) : Finset (Fin 5) :=
      (Finset.univ.filter (fun v : V => (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v)).image c
    let Hhead (u : V) : Finset (Fin 5) :=
      (Finset.univ.filter (fun v : V => (e.symm u).val < (e.symm v).val ∧ D.adj v u ∧ c u ≠ c v)).image c
    have hcu_not_Htail : ∀ u : V, c u ∉ Htail u := fun u h => by
      rcases Finset.mem_image.mp h with ⟨v, hv, hcv⟩
      exact (Finset.mem_filter.mp hv).2.2.2 hcv.symm
    have hcu_not_Hhead : ∀ u : V, c u ∉ Hhead u := fun u h => by
      rcases Finset.mem_image.mp h with ⟨v, hv, hcv⟩
      exact (Finset.mem_filter.mp hv).2.2.2 hcv.symm
    -- Helper mapping `(c₀, j, l)` (`j ≠ c₀, l ≠ c₀, j ≠ l`) to `(A, B) = ({c₀, j}, others)`.
    let pairOf := p53PairOf
    let coeffTail (u : V) (AB : Finset (Fin 5) × Finset (Fin 5)) : ℝ :=
      ∑ j : Fin 5, ∑ l : Fin 5,
        if j ≠ c u ∧ l ≠ c u ∧ j ≠ l ∧ pairOf (c u) j l = AB then
          (multInt (Htail u) AB.2 j l : ℝ)
        else 0
    let coeffHead (v : V) (AB : Finset (Fin 5) × Finset (Fin 5)) : ℝ :=
      ∑ k : Fin 5, ∑ l : Fin 5,
        if k ≠ c v ∧ l ≠ c v ∧ k ≠ l ∧ pairOf (c v) k l = (AB.2, AB.1) then
          (multInt (Hhead v) AB.1 k l : ℝ)
        else 0
    have hpairOf_mem := p53_pairOf_mem
    have hpairOf_inj := p53_pairOf_inj
    have hpairOf_surj := p53_pairOf_surj
    have hcoeffTail_eq : ∀ u : V, ∀ j l : Fin 5, j ≠ c u → l ≠ c u → j ≠ l →
        coeffTail u (pairOf (c u) j l) = (multInt (Htail u) (pairOf (c u) j l).2 j l : ℝ) := by
      intro u j l hj hl hjl
      dsimp only [coeffTail]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single l]
        · simp [hj, hl, hjl]
        · intro l' _ hl'
          split_ifs with hc
          · exact absurd (hpairOf_inj (c u) j l' j l hc.1 hc.2.1 hc.2.2.1 hj hl hjl hc.2.2.2).2 hl'
          · rfl
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun l' _ => ?_
        split_ifs with hc
        · exact absurd (hpairOf_inj (c u) j' l' j l hc.1 hc.2.1 hc.2.2.1 hj hl hjl hc.2.2.2).1 hj'
        · rfl
      · intro h; exact absurd (Finset.mem_univ j) h
    have hcoeffHead_eq : ∀ v : V, ∀ k l : Fin 5, k ≠ c v → l ≠ c v → k ≠ l →
        coeffHead v ((pairOf (c v) k l).2, (pairOf (c v) k l).1) =
          (multInt (Hhead v) (pairOf (c v) k l).2 k l : ℝ) := by
      intro v k l hk hl hkl
      dsimp only [coeffHead]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · simp [hk, hl, hkl]
        · intro l' _ hl'
          split_ifs with hc
          · exact absurd (hpairOf_inj (c v) k l' k l hc.1 hc.2.1 hc.2.2.1 hk hl hkl hc.2.2.2).2 hl'
          · rfl
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun l' _ => ?_
        split_ifs with hc
        · exact absurd (hpairOf_inj (c v) k' l' k l hc.1 hc.2.1 hc.2.2.1 hk hl hkl hc.2.2.2).1 hk'
        · rfl
      · intro h; exact absurd (Finset.mem_univ k) h
    have hcoeffTail_le21 : ∀ u : V, ∀ AB ∈ ordPairs, u ∈ Vof AB.1 → coeffTail u AB ≤ 21 := by
      intro u AB hAB hu
      obtain ⟨j, l, hj, hl, hjl, rfl⟩ := hpairOf_surj (c u) AB hAB (Finset.mem_filter.mp hu).2
      rw [hcoeffTail_eq u j l hj hl hjl]
      exact_mod_cast multInt_le_21 _ _ _ _
    have hcoeffHead_le21 : ∀ v : V, ∀ AB ∈ ordPairs, v ∈ Vof AB.2 → coeffHead v AB ≤ 21 := by
      intro v AB hAB hv
      have hswap : (AB.2, AB.1) ∈ ordPairs := by
        have hm := Finset.mem_filter.mp hAB
        have hp := Finset.mem_product.mp hm.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.2, hp.1⟩, hm.2.symm⟩
      obtain ⟨k, l, hk, hl, hkl, hEq⟩ := hpairOf_surj (c v) (AB.2, AB.1) hswap (Finset.mem_filter.mp hv).2
      have hAB_eq : AB = ((pairOf (c v) k l).2, (pairOf (c v) k l).1) := by
        rcases AB with ⟨A, B⟩
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        exact Prod.ext h2.symm h1.symm
      rw [hAB_eq, hcoeffHead_eq v k l hk hl hkl]
      exact_mod_cast multInt_le_21 _ _ _ _
    -- Grand sum `S`:
    let S : ℝ :=
      (∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2,
        (coeffTail u AB + coeffHead v AB) * f AB u v) +
      ∑ u : V, (((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) +
        ((Hhead u).card : ℝ) * (bonusInt (Hhead u).card : ℝ)) * w u
    -- **Part 1 (Lower bound):** `216 - 1260 * ε ≤ S`.
    have hS_lower : 216 - 1260 * ε ≤ S := by
      -- Split matching sum into tail part + head part.
      have hsplit : (∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2,
          (coeffTail u AB + coeffHead v AB) * f AB u v) =
          (∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v) +
          (∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · calc ∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, coeffTail u AB * f AB u v
              = ∑ AB ∈ ordPairs, ∑ u : V, if c u ∈ AB.1 then coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v else 0 := by
                refine Finset.sum_congr rfl fun AB _ => ?_
                dsimp only [Vof]; rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [Finset.mul_sum]
            _ = ∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
                  coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => (Finset.sum_filter _ _).symm
        · calc ∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, coeffHead v AB * f AB u v
              = ∑ AB ∈ ordPairs, ∑ v ∈ Vof AB.2, coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v := by
                refine Finset.sum_congr rfl fun AB _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
            _ = ∑ AB ∈ ordPairs, ∑ v : V, if c v ∈ AB.2 then coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v else 0 := by
                refine Finset.sum_congr rfl fun AB _ => ?_
                dsimp only [Vof]; rw [Finset.sum_filter]
            _ = ∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
                  coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
      -- For every vertex `u`, tail role + bonus ≥ `108 * w u - 21 * ∑_{AB : c u ∈ AB.1} (w u - outMatch)`.
      have htail_u : ∀ u : V,
          108 * w u - 21 * (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            (w u - ∑ v ∈ Vof AB.2, f AB u v)) ≤
          (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v) +
          ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u := by
        intro u
        have hstep1 : ∀ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            coeffTail u AB * w u - 21 * (w u - ∑ v ∈ Vof AB.2, f AB u v) ≤
            coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v := by
          intro AB hAB
          have hABm := Finset.mem_filter.mp hAB
          have hle21 := hcoeffTail_le21 u AB hABm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hABm.2⟩)
          have hout : ∑ v ∈ Vof AB.2, f AB u v ≤ w u := by
            simp only [f, hABm.1, ↓reduceDIte]
            exact hf_out AB hABm.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hABm.2⟩)
          nlinarith
        have hsum_step := Finset.sum_le_sum hstep1
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_step
        -- Evaluate `∑_{AB : c u ∈ AB.1} coeffTail u AB + |Htail u| * bonus(|Htail u|) = 108`!
        have hrole : (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1), coeffTail u AB) +
            ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) = 108 := by
          have hbij : ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1), coeffTail u AB =
              ∑ j : Fin 5, ∑ l : Fin 5,
                if j ≠ c u ∧ l ≠ c u ∧ j ≠ l then
                  (multInt (Htail u) (Finset.univ.filter (fun x : Fin 5 => x ≠ c u ∧ x ≠ j ∧ x ≠ l)) j l : ℝ)
                else 0 := by
            symm
            rw [← Finset.sum_product', ← Finset.sum_filter]
            refine Finset.sum_bij (fun p _ => pairOf (c u) p.1 p.2) ?_ ?_ ?_ ?_
            · intro p hp
              have hpm := (Finset.mem_filter.mp hp).2
              have hpm' := hpairOf_mem (c u) p.1 p.2 hpm.1 hpm.2.1 hpm.2.2
              exact Finset.mem_filter.mpr ⟨hpm'.1, hpm'.2⟩
            · intro p1 hp1 p2 hp2 heq
              have h1 := (Finset.mem_filter.mp hp1).2
              have h2 := (Finset.mem_filter.mp hp2).2
              have hinj := hpairOf_inj (c u) p1.1 p1.2 p2.1 p2.2 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 heq
              exact Prod.ext hinj.1 hinj.2
            · intro AB hAB
              have hABm := Finset.mem_filter.mp hAB
              obtain ⟨j, l, hj, hl, hjl, heq⟩ := hpairOf_surj (c u) AB hABm.1 hABm.2
              exact ⟨(j, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hl, hjl⟩, heq⟩
            · intro p hp
              have hpm := (Finset.mem_filter.mp hp).2
              rw [hcoeffTail_eq u p.1 p.2 hpm.1 hpm.2.1 hpm.2.2]
              rfl
          rw [hbij]
          have hid := p53_role_sum (c u) (Htail u) (hcu_not_Htail u)
          have hidR : (((∑ j : Fin 5, ∑ l : Fin 5,
              if j ≠ c u ∧ l ≠ c u ∧ j ≠ l then
                multInt (Htail u) (Finset.univ.filter (fun x : Fin 5 => x ≠ c u ∧ x ≠ j ∧ x ≠ l)) j l
              else 0) + ((Htail u).card : ℤ) * bonusInt (Htail u).card : ℤ) : ℝ) = (108 : ℝ) := by
            exact_mod_cast hid
          simpa using hidR
        have hmul : ((∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1), coeffTail u AB) +
            ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ)) * w u = 108 * w u := by
          rw [hrole]
        linarith
      -- Symmetrically for head role at every vertex `v`:
      have hhead_v : ∀ v : V,
          108 * w v - 21 * (∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            (w v - ∑ u ∈ Vof AB.1, f AB u v)) ≤
          (∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v) +
          ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v := by
        intro v
        have hstep1 : ∀ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            coeffHead v AB * w v - 21 * (w v - ∑ u ∈ Vof AB.1, f AB u v) ≤
            coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v := by
          intro AB hAB
          have hABm := Finset.mem_filter.mp hAB
          have hle21 := hcoeffHead_le21 v AB hABm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hABm.2⟩)
          have hin : ∑ u ∈ Vof AB.1, f AB u v ≤ w v := by
            simp only [f, hABm.1, ↓reduceDIte]
            exact hf_in AB hABm.1 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hABm.2⟩)
          nlinarith
        have hsum_step := Finset.sum_le_sum hstep1
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_step
        have hrole : (∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2), coeffHead v AB) +
            ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) = 108 := by
          have hbij : ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2), coeffHead v AB =
              ∑ k : Fin 5, ∑ l : Fin 5,
                if k ≠ c v ∧ l ≠ c v ∧ k ≠ l then
                  (multInt (Hhead v) (Finset.univ.filter (fun x : Fin 5 => x ≠ c v ∧ x ≠ k ∧ x ≠ l)) k l : ℝ)
                else 0 := by
            symm
            rw [← Finset.sum_product', ← Finset.sum_filter]
            refine Finset.sum_bij (fun p _ => ((pairOf (c v) p.1 p.2).2, (pairOf (c v) p.1 p.2).1))
              ?_ ?_ ?_ ?_
            · intro p hp
              have hpm := (Finset.mem_filter.mp hp).2
              have hpm' := hpairOf_mem (c v) p.1 p.2 hpm.1 hpm.2.1 hpm.2.2
              have hABm := Finset.mem_filter.mp hpm'.1
              have hABp := Finset.mem_product.mp hABm.1
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hABp.2, hABp.1⟩, hABm.2.symm⟩, hpm'.2⟩
            · intro p1 hp1 p2 hp2 heq
              have h1 := (Finset.mem_filter.mp hp1).2
              have h2 := (Finset.mem_filter.mp hp2).2
              have heq' : pairOf (c v) p1.1 p1.2 = pairOf (c v) p2.1 p2.2 :=
                Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
              have hinj := hpairOf_inj (c v) p1.1 p1.2 p2.1 p2.2 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 heq'
              exact Prod.ext hinj.1 hinj.2
            · intro AB hAB
              have hABm := Finset.mem_filter.mp hAB
              have hABf := Finset.mem_filter.mp hABm.1
              have hABp := Finset.mem_product.mp hABf.1
              have hswap : (AB.2, AB.1) ∈ ordPairs :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hABp.2, hABp.1⟩, hABf.2.symm⟩
              obtain ⟨k, l, hk, hl, hkl, heq⟩ := hpairOf_surj (c v) (AB.2, AB.1) hswap hABm.2
              refine ⟨(k, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hl, hkl⟩, ?_⟩
              rcases AB with ⟨A, B⟩
              exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
            · intro p hp
              have hpm := (Finset.mem_filter.mp hp).2
              rw [hcoeffHead_eq v p.1 p.2 hpm.1 hpm.2.1 hpm.2.2]
              rfl
          rw [hbij]
          have hid := p53_role_sum (c v) (Hhead v) (hcu_not_Hhead v)
          have hidR : (((∑ k : Fin 5, ∑ l : Fin 5,
              if k ≠ c v ∧ l ≠ c v ∧ k ≠ l then
                multInt (Hhead v) (Finset.univ.filter (fun x : Fin 5 => x ≠ c v ∧ x ≠ k ∧ x ≠ l)) k l
              else 0) + ((Hhead v).card : ℤ) * bonusInt (Hhead v).card : ℤ) : ℝ) = (108 : ℝ) := by
            exact_mod_cast hid
          simpa using hidR
        have hmul : ((∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2), coeffHead v AB) +
            ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ)) * w v = 108 * w v := by
          rw [hrole]
        linarith
      -- Bound total unused capacity across all 30 ordered pairs by `60 * ε`!
      have hslack_tail : ∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
          (w u - ∑ v ∈ Vof AB.2, f AB u v) ≤ 30 * ε := by
        have hrew : ∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            (w u - ∑ v ∈ Vof AB.2, f AB u v) =
            ∑ AB ∈ ordPairs, ((∑ u ∈ Vof AB.1, w u) - ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun AB _ => ?_
          rw [← Finset.sum_filter, Finset.sum_sub_distrib]
        rw [hrew]
        calc ∑ AB ∈ ordPairs, ((∑ u ∈ Vof AB.1, w u) - ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v)
            ≤ ∑ AB ∈ ordPairs, δ AB.2 := by
              refine Finset.sum_le_sum fun AB hAB => ?_
              have hv : (∑ u ∈ Vof AB.1, w u) + (∑ v ∈ Vof AB.2, w v) - a ≤
                  ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v := by
                simp only [f, hAB, ↓reduceDIte]
                exact hf_val AB hAB
              dsimp only [δ]; linarith
          _ = 3 * ∑ B ∈ pairs2, δ B := by
              have hcntB : ∀ B ∈ pairs2, (pairs2.filter (fun A => Disjoint A B)).card = 3 := by
                decide
              calc ∑ AB ∈ ordPairs, δ AB.2
                  = ∑ A ∈ pairs2, ∑ B ∈ pairs2, if Disjoint A B then δ B else 0 := by
                    dsimp only [ordPairs, p53OrdPairs, pairs2]
                    rw [Finset.sum_filter, Finset.sum_product]
                _ = ∑ B ∈ pairs2, ∑ A ∈ pairs2.filter (fun A => Disjoint A B), δ B := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun B _ => (Finset.sum_filter _ _).symm
                _ = ∑ B ∈ pairs2, 3 * δ B := by
                    refine Finset.sum_congr rfl fun B hB => ?_
                    rw [Finset.sum_const, nsmul_eq_mul, hcntB B hB]; norm_num
                _ = 3 * ∑ B ∈ pairs2, δ B := by rw [← Finset.mul_sum]
          _ = 30 * ε := by rw [hsum_δ]; ring
      have hslack_head : ∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
          (w v - ∑ u ∈ Vof AB.1, f AB u v) ≤ 30 * ε := by
        have hrew : ∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            (w v - ∑ u ∈ Vof AB.1, f AB u v) =
            ∑ AB ∈ ordPairs, ((∑ v ∈ Vof AB.2, w v) - ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun AB _ => ?_
          rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_comm]
        rw [hrew]
        calc ∑ AB ∈ ordPairs, ((∑ v ∈ Vof AB.2, w v) - ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v)
            ≤ ∑ AB ∈ ordPairs, δ AB.1 := by
              refine Finset.sum_le_sum fun AB hAB => ?_
              have hv : (∑ u ∈ Vof AB.1, w u) + (∑ v ∈ Vof AB.2, w v) - a ≤
                  ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v := by
                simp only [f, hAB, ↓reduceDIte]
                exact hf_val AB hAB
              dsimp only [δ]; linarith
          _ = 3 * ∑ A ∈ pairs2, δ A := by
              have hcntA : ∀ A ∈ pairs2, (pairs2.filter (fun B => Disjoint A B)).card = 3 := by
                decide
              calc ∑ AB ∈ ordPairs, δ AB.1
                  = ∑ A ∈ pairs2, ∑ B ∈ pairs2, if Disjoint A B then δ A else 0 := by
                    dsimp only [ordPairs, p53OrdPairs, pairs2]
                    rw [Finset.sum_filter, Finset.sum_product]
                _ = ∑ A ∈ pairs2, ∑ B ∈ pairs2.filter (fun B => Disjoint A B), δ A := by
                    refine Finset.sum_congr rfl fun A _ => (Finset.sum_filter _ _).symm
                _ = ∑ A ∈ pairs2, 3 * δ A := by
                    refine Finset.sum_congr rfl fun A hA => ?_
                    rw [Finset.sum_const, nsmul_eq_mul, hcntA A hA]; norm_num
                _ = 3 * ∑ A ∈ pairs2, δ A := by rw [← Finset.mul_sum]
          _ = 30 * ε := by rw [hsum_δ]; ring
      have hsum_t := Finset.sum_le_sum (s := Finset.univ) fun u _ => htail_u u
      have hsum_h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hhead_v v
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, Finset.sum_add_distrib] at hsum_t hsum_h
      have hS_eq : S =
          ((∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
              coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v) +
            ∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u) +
          ((∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
              coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v) +
            ∑ v : V, ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v) := by
        dsimp only [S]
        rw [hsplit]
        have hbon : ∑ u : V, (((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) +
            ((Hhead u).card : ℝ) * (bonusInt (Hhead u).card : ℝ)) * w u =
            (∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u) +
            (∑ u : V, ((Hhead u).card : ℝ) * (bonusInt (Hhead u).card : ℝ) * w u) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [hbon]; ring
      linarith
    -- **Part 2 (Upper bound):** `S ≤ 84 * M_w ≤ 210`.
    have hS_upper : S ≤ 210 := by
      -- Charge `|Htail u| * bonus(|Htail u|) * w u` onto higher out-crossing arcs `u → v`,
      -- and `|Hhead v| * bonus(|Hhead v|) * w v` onto higher in-crossing arcs `u → v` (with `v` lower).
      have hbon_tail : ∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u ≤
          ∑ u : V, ∑ v : V,
            if (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v then
              (bonusInt (Htail u).card : ℝ) * w u
            else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Htail u).card ≤
            (Finset.univ.filter (fun v : V => (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v)).card :=
          Finset.card_image_le
        have hcardR : ((Htail u).card : ℝ) ≤
            ((Finset.univ.filter (fun v : V => (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v)).card : ℝ) := by
          exact_mod_cast hcard
        have hbn : (0 : ℝ) ≤ (bonusInt (Htail u).card : ℝ) * w u :=
          mul_nonneg (by exact_mod_cast bonusInt_nonneg _) (hw u)
        nlinarith
      have hbon_head : ∑ v : V, ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v ≤
          ∑ u : V, ∑ v : V,
            if (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c u ≠ c v then
              (bonusInt (Hhead v).card : ℝ) * w v
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt_eq : Finset.univ.filter (fun u : V => (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c u ≠ c v) =
            Finset.univ.filter (fun u : V => (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c v ≠ c u) := by
          ext u; simp [ne_comm]
        rw [hfilt_eq]
        have hcard : (Hhead v).card ≤
            (Finset.univ.filter (fun u : V => (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c v ≠ c u)).card :=
          Finset.card_image_le
        have hcardR : ((Hhead v).card : ℝ) ≤
            ((Finset.univ.filter (fun u : V => (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c v ≠ c u)).card : ℝ) := by
          exact_mod_cast hcard
        have hbn : (0 : ℝ) ≤ (bonusInt (Hhead v).card : ℝ) * w v :=
          mul_nonneg (by exact_mod_cast bonusInt_nonneg _) (hw v)
        nlinarith
      -- Group matching sum by crossing arc `(u, v)` with `D.adj u v ∧ c u ≠ c v`.
      have hmatch_group : (∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2,
          (coeffTail u AB + coeffHead v AB) * f AB u v) =
          ∑ u : V, ∑ v : V,
            if D.adj u v ∧ c u ≠ c v then
              ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                (coeffTail u AB + coeffHead v AB) * f AB u v
            else 0 := by
        have h1 : ∀ AB ∈ ordPairs,
            (∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, (coeffTail u AB + coeffHead v AB) * f AB u v) =
            ∑ u : V, ∑ v : V,
              if D.adj u v ∧ c u ≠ c v ∧ c u ∈ AB.1 ∧ c v ∈ AB.2 then
                (coeffTail u AB + coeffHead v AB) * f AB u v
              else 0 := by
          intro AB hAB
          have hdisjAB : Disjoint AB.1 AB.2 := (Finset.mem_filter.mp hAB).2
          dsimp only [Vof]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : c u ∈ AB.1
          · simp only [hu, ↓reduceIte]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : c v ∈ AB.2
            · have hcne : c u ≠ c v := fun h => Finset.disjoint_left.mp hdisjAB hu (h ▸ hv)
              by_cases hadj : D.adj u v
              · simp [hv, hadj, hcne]
              · have hf0 : f AB u v = 0 := by
                  simp only [f, hAB, ↓reduceDIte]
                  exact hf_supp AB hAB u v (fun h => hadj h.2.2)
                simp [hv, hadj, hf0]
            · simp [hv]
          · simp only [hu, ↓reduceIte]
            symm
            exact Finset.sum_eq_zero fun v _ => by simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : D.adj u v ∧ c u ≠ c v
        · have htrue : (D.adj u v ∧ c u ≠ c v) = True := eq_true h
          simp only [htrue, ↓reduceIte]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun AB _ => by simp [h.1, h.2]
        · simp only [h, ↓reduceIte]
          exact Finset.sum_eq_zero fun AB _ => by
            have hn : ¬ (D.adj u v ∧ c u ≠ c v ∧ c u ∈ AB.1 ∧ c v ∈ AB.2) := fun hx =>
              h ⟨hx.1, hx.2.1⟩
            simp [hn]
      -- Per crossing arc `(u, v)`, bound its combined matching + bonus contribution by `84 * min (w u) (w v)`!
      have harc_bound : ∀ u v : V, D.adj u v → c u ≠ c v →
          (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
              (coeffTail u AB + coeffHead v AB) * f AB u v) +
          (if (e.symm u).val < (e.symm v).val then (bonusInt (Htail u).card : ℝ) * w u else 0) +
          (if (e.symm v).val < (e.symm u).val then (bonusInt (Hhead v).card : ℝ) * w v else 0) ≤
          84 * min (w u) (w v) := by
        intro u v huv hcne
        have huv_ne : u ≠ v := fun h => hcne (congrArg c h)
        have hidx_ne : (e.symm u).val ≠ (e.symm v).val := fun h =>
          huv_ne (e.symm.injective (Fin.ext h))
        let triples := p53Triples
        have hbij_arc := p53_triples_bij
        have hterm_le : ∀ AB : Finset (Fin 5) × Finset (Fin 5),
            (coeffTail u AB + coeffHead v AB) * f AB u v ≤
            max 0 (coeffTail u AB + coeffHead v AB) * min (w u) (w v) := fun AB => by
          calc (coeffTail u AB + coeffHead v AB) * f AB u v
              ≤ max 0 (coeffTail u AB + coeffHead v AB) * f AB u v :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (hf_nn' AB u v)
            _ ≤ max 0 (coeffTail u AB + coeffHead v AB) * min (w u) (w v) :=
                mul_le_mul_of_nonneg_left (hf_le_min AB u v) (le_max_left _ _)
        have hsum_le : (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
              (coeffTail u AB + coeffHead v AB) * f AB u v) ≤
            (∑ t ∈ triples (c u) (c v),
              max 0 (coeffTail u ({c u, t.1}, {c v, t.2.1}) +
                coeffHead v ({c u, t.1}, {c v, t.2.1}))) * min (w u) (w v) := by
          calc (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  (coeffTail u AB + coeffHead v AB) * f AB u v)
              ≤ ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  max 0 (coeffTail u AB + coeffHead v AB) * min (w u) (w v) :=
                Finset.sum_le_sum fun AB _ => hterm_le AB
            _ = (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  max 0 (coeffTail u AB + coeffHead v AB)) * min (w u) (w v) := by
                rw [← Finset.sum_mul]
            _ = (∑ t ∈ triples (c u) (c v),
                  max 0 (coeffTail u ({c u, t.1}, {c v, t.2.1}) +
                    coeffHead v ({c u, t.1}, {c v, t.2.1}))) * min (w u) (w v) := by
                rw [hbij_arc (c u) (c v) hcne]
        have hpair_eq1 : ∀ t ∈ triples (c u) (c v),
            pairOf (c u) t.1 t.2.2 = ({c u, t.1}, {c v, t.2.1}) :=
          p53_triples_pairOf1 (c u) (c v) hcne
        have hpair_eq2 : ∀ t ∈ triples (c u) (c v),
            pairOf (c v) t.2.1 t.2.2 = ({c v, t.2.1}, {c u, t.1}) :=
          p53_triples_pairOf2 (c u) (c v) hcne
        have hcoeff_sum_eq : (∑ t ∈ triples (c u) (c v),
              max 0 (coeffTail u ({c u, t.1}, {c v, t.2.1}) +
                coeffHead v ({c u, t.1}, {c v, t.2.1}))) =
            ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
              if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                max (0 : ℝ) ((multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ) +
                  (multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ))
              else 0 := by
          have htri_sum : ∀ F : Fin 5 → Fin 5 → Fin 5 → ℝ,
              (∑ t ∈ triples (c u) (c v), F t.1 t.2.1 t.2.2) =
              ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
                if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                  F j k l
                else 0 := by
            intro F
            dsimp only [triples, p53Triples]
            rw [Finset.sum_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Fintype.sum_prod_type]
          rw [← htri_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have htm := (Finset.mem_filter.mp ht).2
          have h1 := hpair_eq1 t ht
          have h2 := hpair_eq2 t ht
          have hct : coeffTail u ({c u, t.1}, {c v, t.2.1}) =
              (multInt (Htail u) ({c v, t.2.1} : Finset (Fin 5)) t.1 t.2.2 : ℝ) := by
            rw [← h1, hcoeffTail_eq u t.1 t.2.2 htm.1 htm.2.2.2.2.1 htm.2.2.2.2.2.2.2.1, h1]
          have hch : coeffHead v ({c u, t.1}, {c v, t.2.1}) =
              (multInt (Hhead v) ({c u, t.1} : Finset (Fin 5)) t.2.1 t.2.2 : ℝ) := by
            have hswap : ({c u, t.1}, {c v, t.2.1}) =
                ((pairOf (c v) t.2.1 t.2.2).2, (pairOf (c v) t.2.1 t.2.2).1) := by
              rw [h2]
            rw [hswap, hcoeffHead_eq v t.2.1 t.2.2 htm.2.2.2.1 htm.2.2.2.2.2.1 htm.2.2.2.2.2.2.2.2, h2]
          rw [hct, hch]
        have hmin_nn : 0 ≤ min (w u) (w v) := le_min (hw u) (hw v)
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · -- `u` is lower, `v` is higher: `w u = min (w u) (w v)` and `c v ∈ Htail u`!
          have hmin_eq : min (w u) (w v) = w u := min_eq_left (hlt_le u v hlt)
          have hnotgt : ¬ (e.symm v).val < (e.symm u).val := by omega
          simp only [hlt, hnotgt, ↓reduceIte, add_zero]
          have hcv_Htail : c v ∈ Htail u :=
            Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt, huv, hcne⟩, rfl⟩
          have heb := p53_edge_bound (c u) (c v) hcne (Htail u) (Hhead v)
            (hcu_not_Htail u) hcv_Htail (hcu_not_Hhead v)
          have hebR : (bonusInt (Htail u).card : ℝ) +
              (∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
                if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                  max (0 : ℝ) ((multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ) +
                    (multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ))
                else 0) ≤ 84 := by
            have hcast : ((bonusInt (Htail u).card +
                ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
                  if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                    max (0 : ℤ) (multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l +
                      multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l)
                  else 0 : ℤ) : ℝ) ≤ (84 : ℝ) := by exact_mod_cast heb
            simpa [Int.cast_max] using hcast
          rw [hcoeff_sum_eq, hmin_eq] at hsum_le
          rw [hmin_eq]
          nlinarith [hw u]
        · -- `v` is lower, `u` is higher: `w v = min (w u) (w v)` and `c u ∈ Hhead v`!
          have hmin_eq : min (w u) (w v) = w v := min_eq_right (hlt_le v u hgt)
          have hnotlt : ¬ (e.symm u).val < (e.symm v).val := by omega
          simp only [hnotlt, hgt, ↓reduceIte, add_zero]
          have hcu_Hhead : c u ∈ Hhead v :=
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgt, huv, hcne.symm⟩, rfl⟩
          have heb := p53_edge_bound (c v) (c u) hcne.symm (Hhead v) (Htail u)
            (hcu_not_Hhead v) hcu_Hhead (hcu_not_Htail u)
          have hebR : (bonusInt (Hhead v).card : ℝ) +
              (∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
                if k ≠ c v ∧ k ≠ c u ∧ j ≠ c v ∧ j ≠ c u ∧ l ≠ c v ∧ l ≠ c u ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l then
                  max (0 : ℝ) ((multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ) +
                    (multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ))
                else 0) ≤ 84 := by
            have hcast : ((bonusInt (Hhead v).card +
                ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
                  if k ≠ c v ∧ k ≠ c u ∧ j ≠ c v ∧ j ≠ c u ∧ l ≠ c v ∧ l ≠ c u ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l then
                    max (0 : ℤ) (multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l +
                      multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l)
                  else 0 : ℤ) : ℝ) ≤ (84 : ℝ) := by exact_mod_cast heb
            simpa [Int.cast_max] using hcast
          have hcomm_sum :
              (∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
                if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                  max (0 : ℝ) ((multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ) +
                    (multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ))
                else 0) =
              ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
                if k ≠ c v ∧ k ≠ c u ∧ j ≠ c v ∧ j ≠ c u ∧ l ≠ c v ∧ l ≠ c u ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l then
                  max (0 : ℝ) ((multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ) +
                    (multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ))
                else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun l _ => ?_
            have hiff : (j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ↔
                (k ≠ c v ∧ k ≠ c u ∧ j ≠ c v ∧ j ≠ c u ∧ l ≠ c v ∧ l ≠ c u ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l) :=
              ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h4, h3, h2, h1, h6, h5, h7.symm, h9, h8⟩,
               fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h4, h3, h2, h1, h6, h5, h7.symm, h9, h8⟩⟩
            split_ifs with h1 h2 h3
            · rw [add_comm]
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h3) h1
            · rfl
          rw [hcoeff_sum_eq, hcomm_sum, hmin_eq] at hsum_le
          rw [hmin_eq]
          nlinarith [hw v]
      -- Assemble `S ≤ 84 * ∑_{u, v : D.adj u v ∧ c u ≠ c v} min (w u) (w v) ≤ 210`!
      have hS_le_Mw : S ≤ 84 * ∑ u : V, ∑ v : V,
          if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0 := by
        have hbon_split : ∑ u : V, (((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) +
            ((Hhead u).card : ℝ) * (bonusInt (Hhead u).card : ℝ)) * w u =
            (∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u) +
            (∑ v : V, ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
        calc S = (∑ u : V, ∑ v : V,
              if D.adj u v ∧ c u ≠ c v then
                ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  (coeffTail u AB + coeffHead v AB) * f AB u v
              else 0) +
              (∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u) +
              (∑ v : V, ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v) := by
                dsimp only [S]; rw [hmatch_group, hbon_split]; ring
          _ ≤ (∑ u : V, ∑ v : V,
              if D.adj u v ∧ c u ≠ c v then
                ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  (coeffTail u AB + coeffHead v AB) * f AB u v
              else 0) +
              (∑ u : V, ∑ v : V,
                if (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v then
                  (bonusInt (Htail u).card : ℝ) * w u
                else 0) +
              (∑ u : V, ∑ v : V,
                if (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c u ≠ c v then
                  (bonusInt (Hhead v).card : ℝ) * w v
                else 0) := by linarith
          _ = ∑ u : V, ∑ v : V,
              ((if D.adj u v ∧ c u ≠ c v then
                  ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                    (coeffTail u AB + coeffHead v AB) * f AB u v
                else 0) +
               (if (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v then
                  (bonusInt (Htail u).card : ℝ) * w u
                else 0) +
               (if (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c u ≠ c v then
                  (bonusInt (Hhead v).card : ℝ) * w v
                else 0)) := by
              simp_rw [← Finset.sum_add_distrib]
          _ ≤ ∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then 84 * min (w u) (w v) else 0 := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
              by_cases h : D.adj u v ∧ c u ≠ c v
              · have htrue : (D.adj u v ∧ c u ≠ c v) = True := eq_true h
                simp only [htrue, and_true, ↓reduceIte]
                exact harc_bound u v h.1 h.2
              · have hfalse : (D.adj u v ∧ c u ≠ c v) = False := eq_false h
                simp only [hfalse, and_false, ↓reduceIte]
                norm_num
          _ = 84 * ∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      -- Apply `layer_sum_edge_le` with `d = 5` to the undirected crossing graph!
      have hlayer := layer_sum_edge_le (fun u v => (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v)
        hmad w hw
      rw [hsum, mul_one] at hlayer
      have hdouble : 2 * (∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0) =
          ∑ u : V, ∑ v : V, if (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v then min (w u) (w v) else 0 := by
        have hswap : (∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0) =
            ∑ u : V, ∑ v : V, if D.adj v u ∧ c u ≠ c v then min (w u) (w v) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simp [ne_comm, min_comm]
        calc 2 * (∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0)
            = (∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0) +
              (∑ u : V, ∑ v : V, if D.adj v u ∧ c u ≠ c v then min (w u) (w v) else 0) := by
              rw [← hswap]; ring
          _ = ∑ u : V, ∑ v : V,
              ((if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0) +
               (if D.adj v u ∧ c u ≠ c v then min (w u) (w v) else 0)) := by
              simp_rw [← Finset.sum_add_distrib]
          _ = ∑ u : V, ∑ v : V,
              if (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v then min (w u) (w v) else 0 := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              by_cases h1 : D.adj u v
              · have h2 : ¬ D.adj v u := hOr u v h1
                by_cases hc : c u ≠ c v <;> simp [h1, h2, hc]
              · by_cases h2 : D.adj v u <;> by_cases hc : c u ≠ c v <;> simp [h1, h2, hc]
      linarith
    -- Combine `216 - 1260 * ε ≤ S ≤ 210` ⇒ `ε ≥ 1 / 210` ⇒ `a ≥ 17 / 42`!
    dsimp only [ε] at hS_lower
    linarith
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 17 / 42) hrand
  convert hfrac using 1
  norm_num

/-! ### `4`-Color No-Bichromatic-`C₄` Criterion (`§5.4`, `vecChiF ≤ 12 / 5`) -/

/-- A simple directed cycle of length `len ≥ 1` inside `D[U]`. -/
structure SimpleDirCycleOn (D : Digraph V) (U : Finset V) where
  len : ℕ
  len_pos : 0 < len
  vert : Fin len → V
  inj : Function.Injective vert
  mem_U : ∀ r : Fin len, vert r ∈ U
  step : ∀ r : Fin len, D.adj (vert r) (vert ⟨(r.val + 1) % len, Nat.mod_lt _ len_pos⟩)

/-- The set of directed arcs of a `SimpleDirCycleOn`. -/
def SimpleDirCycleOn.arcSet [DecidableEq V] {D : Digraph V} {U : Finset V}
    (γ : SimpleDirCycleOn D U) : Finset (V × V) :=
  Finset.univ.image fun r : Fin γ.len =>
    (γ.vert r, γ.vert ⟨(r.val + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩)

lemma SimpleDirCycleOn.arcSet_card [DecidableEq V] {D : Digraph V} {U : Finset V}
    (γ : SimpleDirCycleOn D U) : γ.arcSet.card = γ.len := by
  dsimp only [arcSet]
  rw [Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ heq
    exact γ.inj (congrArg Prod.fst heq)

/-- **Planar Cycle-Packing / Feedback-Arc-Set Duality on `U` (`Schrijver §8`):**
Under arc capacities `min (w u) (w v)`, there exist a feedback arc set `F` of `D[U]` (whose removal
leaves `D[U]` acyclic) and a finite fractional packing of simple directed cycles in `D[U]` whose
total packing value is at least `∑ e ∈ F, min (w e.1) (w e.2)`. -/
def HasCyclePackingDualityOn [DecidableEq V] (D : Digraph V) (U : Finset V) (w : V → ℝ) : Prop :=
  ∃ (F : Finset (V × V)) (m : ℕ) (γ : Fin m → SimpleDirCycleOn D U) (y : Fin m → ℝ),
    (∀ e ∈ F, e.1 ∈ U ∧ e.2 ∈ U ∧ D.adj e.1 e.2) ∧
    (Digraph.mk (fun u v => D.adj u v ∧ (u, v) ∉ F) (fun v h => D.loopless v h.1)).IsAcyclic U ∧
    (∀ idx : Fin m, 0 ≤ y idx) ∧
    (∀ u ∈ U, ∀ v ∈ U, D.adj u v →
      (∑ idx : Fin m, if (u, v) ∈ (γ idx).arcSet then y idx else 0) ≤ min (w u) (w v)) ∧
    (∑ e ∈ F, min (w e.1) (w e.2)) ≤ ∑ idx : Fin m, y idx

/-- **Paper 1 Theorem (`§5.4`) — `4`-Color No-Bichromatic-`C₄` Bound (`vecChiF ≤ 12 / 5`):**
If `D` is oriented, admits a proper `4`-coloring `c : V → Fin 4` with NO bichromatic directed
`4`-cycle, satisfies the planar edge-density bound `2|E(S)| ≤ 6|S|`, and satisfies planar
directed-cycle packing duality on each of the `6` bichromatic pairs, then `D` admits a random
induced DAG with marginal `5 / 12` and `HasFracAcyclicCover D (12 / 5)`. -/
theorem fourCol_noBichromC4_12_5 [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (c : V → Fin 4)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hnoC4 : ∀ u₁ u₂ u₃ u₄ : V,
      D.adj u₁ u₂ → D.adj u₂ u₃ → D.adj u₃ u₄ → D.adj u₄ u₁ →
      ¬ (c u₁ = c u₃ ∧ c u₂ = c u₄))
    (hplanar : ∀ S : Finset V,
      (∑ u ∈ S, ∑ v ∈ S, if D.adj u v ∨ D.adj v u then (1 : ℝ) else 0) ≤ 6 * (S.card : ℝ))
    (hdual : ∀ i j : Fin 4, i < j → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → (∑ v : V, w v = 1) →
      HasCyclePackingDualityOn D (Finset.univ.filter (fun v : V => c v = i ∨ c v = j)) w) :
    HasRandomDAG D (5 / 12) ∧ D.HasFracAcyclicCover (12 / 5) := by
  have hrand : HasRandomDAG D (5 / 12) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 5 / 12)]
    intro w hw hsum
    let Acyc : Finset (Finset V) := Finset.univ.filter D.IsAcyclic
    have hAcyc_ne : Acyc.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, D.isAcyclic_empty⟩⟩
    let a : ℝ := Acyc.sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
    obtain ⟨Aopt, hAopt_mem, hAopt_eq⟩ :=
      Finset.exists_mem_eq_sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
    have hAopt_acyc : D.IsAcyclic Aopt := (Finset.mem_filter.mp hAopt_mem).2
    have hle_a : ∀ X : Finset V, D.IsAcyclic X → ∑ v ∈ X, w v ≤ a := fun X hX =>
      Finset.le_sup' (fun S => ∑ v ∈ S, w v) (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩)
    suffices ha_ge : (5 / 12 : ℝ) ≤ a by
      exact ⟨Aopt, hAopt_acyc, by linarith⟩
    let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)
    have hpairs_card : pairs.card = 6 := by decide
    let Vp (p : Fin 4 × Fin 4) : Finset V := Finset.univ.filter (fun v : V => c v = p.1 ∨ c v = p.2)
    -- Every simple directed cycle inside `Vp p` has length `≥ 6`!
    have hlen_ge6 : ∀ p ∈ pairs, ∀ γ : SimpleDirCycleOn D (Vp p), 6 ≤ γ.len := by
      intro p hp γ
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      -- Parity coloring along `γ`: `c (γ.vert r)` alternates between `p.1` and `p.2`!
      let c0 : Fin 4 := c (γ.vert ⟨0, γ.len_pos⟩)
      let c1 : Fin 4 := if c0 = p.1 then p.2 else p.1
      have hc01 : c0 ≠ c1 := by
        dsimp only [c1]; split_ifs with h
        · rw [h]; exact ne_of_lt hp_lt
        · exact fun heq => h heq
      have hmem_pair : ∀ r : Fin γ.len, c (γ.vert r) = c0 ∨ c (γ.vert r) = c1 := fun r => by
        have h1 := (Finset.mem_filter.mp (γ.mem_U r)).2
        dsimp only [c1]
        by_cases h0 : c0 = p.1
        · simp only [h0, ↓reduceIte]; exact h0.symm ▸ h1
        · have h02 : c0 = p.2 := by
            rcases (Finset.mem_filter.mp (γ.mem_U ⟨0, γ.len_pos⟩)).2 with h | h
            · exact absurd h h0
            · exact h
          simp only [h0, ↓reduceIte]; rcases h1 with h | h
          · exact Or.inr h
          · exact Or.inl (h.trans h02.symm)
      have halt : ∀ r : ℕ, (hr : r < γ.len) →
          c (γ.vert ⟨r, hr⟩) = if r % 2 = 0 then c0 else c1 := by
        intro r
        induction r with
        | zero => intro _; simp [c0]
        | succ r ih =>
          intro hr
          have hprev := ih (by omega)
          have hstep := γ.step ⟨r, by omega⟩
          have hmod : (r + 1) % γ.len = r + 1 := Nat.mod_eq_of_lt hr
          have hstep' : D.adj (γ.vert ⟨r, by omega⟩) (γ.vert ⟨r + 1, hr⟩) := by
            convert hstep using 2; exact Fin.ext hmod.symm
          have hne := hproper _ _ hstep'
          rcases hmem_pair ⟨r + 1, hr⟩ with h | h
          · by_cases hp2 : r % 2 = 0
            · simp only [hp2, ↓reduceIte] at hprev
              exact absurd (hprev.trans h.symm) hne
            · have hp2' : (r + 1) % 2 = 0 := by omega
              simp only [hp2', ↓reduceIte]; exact h
          · by_cases hp2 : r % 2 = 0
            · have hp2' : (r + 1) % 2 ≠ 0 := by omega
              simp only [hp2', ↓reduceIte]; exact h
            · simp only [hp2, ↓reduceIte] at hprev
              exact absurd (hprev.trans h.symm) hne
      -- Wrap-around step `len - 1 → 0` forces `len` to be even!
      have hpos := γ.len_pos
      have heven : γ.len % 2 = 0 := by
        have hstep := γ.step ⟨γ.len - 1, by omega⟩
        have hwrap : (γ.len - 1 + 1) % γ.len = 0 := by
          rw [Nat.sub_add_cancel hpos, Nat.mod_self]
        have hstep' : D.adj (γ.vert ⟨γ.len - 1, by omega⟩) (γ.vert ⟨0, hpos⟩) := by
          convert hstep using 2; exact Fin.ext hwrap.symm
        have hne := hproper _ _ hstep'
        have hlast := halt (γ.len - 1) (by omega)
        by_contra hodd
        have hm0 : (γ.len - 1) % 2 = 0 := by omega
        simp only [hm0, ↓reduceIte] at hlast
        exact hne hlast
      have hne2 : γ.len ≠ 2 := by
        intro h2
        have h01 := γ.step ⟨0, by omega⟩
        have h10 := γ.step ⟨1, by omega⟩
        have h01' : D.adj (γ.vert ⟨0, by omega⟩) (γ.vert ⟨1, by omega⟩) := by
          convert h01 using 2; apply Fin.ext; simp [h2]
        have h10' : D.adj (γ.vert ⟨1, by omega⟩) (γ.vert ⟨0, by omega⟩) := by
          convert h10 using 2; apply Fin.ext; simp [h2]
        exact hOr _ _ h01' h10'
      have hne4 : γ.len ≠ 4 := by
        intro h4
        have h01 : D.adj (γ.vert ⟨0, by omega⟩) (γ.vert ⟨1, by omega⟩) := by
          convert γ.step ⟨0, by omega⟩ using 2; apply Fin.ext; simp [h4]
        have h12 : D.adj (γ.vert ⟨1, by omega⟩) (γ.vert ⟨2, by omega⟩) := by
          convert γ.step ⟨1, by omega⟩ using 2; apply Fin.ext; simp [h4]
        have h23 : D.adj (γ.vert ⟨2, by omega⟩) (γ.vert ⟨3, by omega⟩) := by
          convert γ.step ⟨2, by omega⟩ using 2; apply Fin.ext; simp [h4]
        have h30 : D.adj (γ.vert ⟨3, by omega⟩) (γ.vert ⟨0, by omega⟩) := by
          convert γ.step ⟨3, by omega⟩ using 2; apply Fin.ext; simp [h4]
        have hc02 : c (γ.vert ⟨0, by omega⟩) = c (γ.vert ⟨2, by omega⟩) := by
          rw [halt 0 (by omega), halt 2 (by omega)]
        have hc13 : c (γ.vert ⟨1, by omega⟩) = c (γ.vert ⟨3, by omega⟩) := by
          rw [halt 1 (by omega), halt 3 (by omega)]
        exact hnoC4 _ _ _ _ h01 h12 h23 h30 ⟨hc02, hc13⟩
      omega
    -- On each bichromatic pair `p`, obtain `P_p` with `w(Vp p) - P_p ≤ a` and `6 * P_p ≤ M_w(p)`.
    have hpair_bound : ∀ p ∈ pairs,
        a ≥ (∑ v ∈ Vp p, w v) - (1 / 6 : ℝ) *
          (∑ u ∈ Vp p, ∑ v ∈ Vp p, if D.adj u v then min (w u) (w v) else 0) := by
      intro p hp
      obtain ⟨F, m, γ, y, hF_mem, hF_acyc, hy_nn, hy_cap, hF_le⟩ :=
        hdual p.1 p.2 (Finset.mem_filter.mp hp).2 w hw hsum
      -- Delete a lighter endpoint of each arc in `F` to obtain an acyclic `A ⊆ Vp p`.
      let del : Finset V := F.image (fun e => if w e.1 ≤ w e.2 then e.1 else e.2)
      let A : Finset V := Vp p \ del
      have hA_acyc : D.IsAcyclic A := by
        intro v hv
        have hlift : ∀ {x y' : V}, Relation.TransGen (D.stepIn A) x y' →
            Relation.TransGen ((Digraph.mk (fun u v => D.adj u v ∧ (u, v) ∉ F)
              (fun z h => D.loopless z h.1)).stepIn (Vp p)) x y' := by
          intro x y' h
          induction h with
          | @single b' hxy =>
            have hxA := Finset.mem_sdiff.mp hxy.1
            have hyA := Finset.mem_sdiff.mp hxy.2.1
            have hnF : (x, b') ∉ F := fun hmem => by
              by_cases hwle : w x ≤ w b'
              · exact hxA.2 (Finset.mem_image.mpr ⟨(x, b'), hmem, by simp [hwle]⟩)
              · exact hyA.2 (Finset.mem_image.mpr ⟨(x, b'), hmem, by simp [hwle]⟩)
            exact Relation.TransGen.single ⟨hxA.1, hyA.1, ⟨hxy.2.2, hnF⟩⟩
          | @tail b' c' _ hbc ih =>
            have hbA := Finset.mem_sdiff.mp hbc.1
            have hcA := Finset.mem_sdiff.mp hbc.2.1
            have hnF : (b', c') ∉ F := fun hmem => by
              by_cases hwle : w b' ≤ w c'
              · exact hbA.2 (Finset.mem_image.mpr ⟨(b', c'), hmem, by simp [hwle]⟩)
              · exact hcA.2 (Finset.mem_image.mpr ⟨(b', c'), hmem, by simp [hwle]⟩)
            exact Relation.TransGen.tail ih ⟨hbA.1, hcA.1, ⟨hbc.2.2, hnF⟩⟩
        exact hF_acyc v (hlift hv)
      have hdel_le : ∑ v ∈ del, w v ≤ ∑ e ∈ F, min (w e.1) (w e.2) := by
        calc ∑ v ∈ del, w v
            ≤ ∑ e ∈ F, w (if w e.1 ≤ w e.2 then e.1 else e.2) :=
              Finset.sum_image_le_of_nonneg fun e _ => hw _
          _ = ∑ e ∈ F, min (w e.1) (w e.2) :=
              Finset.sum_congr rfl fun e _ => by
                split_ifs with h
                · exact (min_eq_left h).symm
                · exact (min_eq_right (le_of_not_ge h)).symm
      have hA_weight : ∑ v ∈ Vp p, w v - ∑ v ∈ del, w v ≤ ∑ v ∈ A, w v := by
        have h1 : Vp p ⊆ A ∪ del := fun v hv => by
          by_cases hd : v ∈ del
          · exact Finset.mem_union_right _ hd
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hd⟩)
        have h2 : ∑ v ∈ Vp p, w v ≤ ∑ v ∈ A, w v + ∑ v ∈ del, w v := by
          calc ∑ v ∈ Vp p, w v
              ≤ ∑ v ∈ A ∪ del, w v := Finset.sum_le_sum_of_subset_of_nonneg h1 fun v _ _ => hw v
            _ ≤ ∑ v ∈ A, w v + ∑ v ∈ del, w v := by
                have := Finset.sum_union_inter (s₁ := A) (s₂ := del) (f := w)
                have hnn : 0 ≤ ∑ v ∈ A ∩ del, w v := Finset.sum_nonneg fun v _ => hw v
                linarith
        linarith
      -- Bound `6 * ∑ idx, y idx ≤ ∑ u ∈ Vp p, ∑ v ∈ Vp p, [D.adj u v] min (w u) (w v)`.
      have hpack_le : 6 * ∑ idx : Fin m, y idx ≤
          ∑ u ∈ Vp p, ∑ v ∈ Vp p, if D.adj u v then min (w u) (w v) else 0 := by
        calc 6 * ∑ idx : Fin m, y idx
            = ∑ idx : Fin m, (6 : ℝ) * y idx := by rw [Finset.mul_sum]
          _ ≤ ∑ idx : Fin m, ((γ idx).len : ℝ) * y idx := by
              refine Finset.sum_le_sum fun idx _ =>
                mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_ge6 p hp (γ idx)) (hy_nn idx)
          _ = ∑ idx : Fin m, ∑ u ∈ Vp p, ∑ v ∈ Vp p,
                if D.adj u v ∧ (u, v) ∈ (γ idx).arcSet then y idx else 0 := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              have harc_sub : (γ idx).arcSet ⊆ (Vp p ×ˢ Vp p).filter (fun e => D.adj e.1 e.2) := by
                intro e he
                rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(γ idx).mem_U r, (γ idx).mem_U _⟩, (γ idx).step r⟩
              have h1 : (∑ u ∈ Vp p, ∑ v ∈ Vp p, if D.adj u v ∧ (u, v) ∈ (γ idx).arcSet then y idx else 0) =
                  ∑ e ∈ (γ idx).arcSet, y idx := by
                calc (∑ u ∈ Vp p, ∑ v ∈ Vp p, if D.adj u v ∧ (u, v) ∈ (γ idx).arcSet then y idx else 0)
                    = ∑ e ∈ Vp p ×ˢ Vp p, if D.adj e.1 e.2 ∧ e ∈ (γ idx).arcSet then y idx else 0 :=
                      (Finset.sum_product' _ _ _).symm
                  _ = ∑ e ∈ (γ idx).arcSet, if D.adj e.1 e.2 ∧ e ∈ (γ idx).arcSet then y idx else 0 := by
                      symm
                      refine Finset.sum_subset (harc_sub.trans (Finset.filter_subset _ _)) fun e _ hnot => ?_
                      have hnot' : ¬ (D.adj e.1 e.2 ∧ e ∈ (γ idx).arcSet) := fun h => hnot h.2
                      simp [hnot']
                  _ = ∑ e ∈ (γ idx).arcSet, y idx := by
                      refine Finset.sum_congr rfl fun e he => ?_
                      have hd : D.adj e.1 e.2 := (Finset.mem_filter.mp (harc_sub he)).2
                      simp [hd, he]
              rw [h1, Finset.sum_const, nsmul_eq_mul, (γ idx).arcSet_card]
          _ = ∑ u ∈ Vp p, ∑ v ∈ Vp p,
                if D.adj u v then (∑ idx : Fin m, if (u, v) ∈ (γ idx).arcSet then y idx else 0) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases huv : D.adj u v
              · simp [huv]
              · simp [huv]
          _ ≤ ∑ u ∈ Vp p, ∑ v ∈ Vp p, if D.adj u v then min (w u) (w v) else 0 := by
              refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
              by_cases huv : D.adj u v
              · simp only [huv, ↓reduceIte]; exact hy_cap u hu v hv huv
              · simp [huv]
      have hAa := hle_a A hA_acyc
      linarith
    -- Sum `hpair_bound` over all 6 pairs `p ∈ pairs`!
    have hsum6 := Finset.sum_le_sum fun p hp => hpair_bound p hp
    rw [Finset.sum_const, nsmul_eq_mul, hpairs_card, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum6
    have hsum_V : ∑ p ∈ pairs, ∑ v ∈ Vp p, w v = 3 := by
      have h1 : ∑ p ∈ pairs, ∑ v ∈ Vp p, w v =
          ∑ v : V, ∑ p ∈ pairs, if c v = p.1 ∨ c v = p.2 then w v else 0 := by
        simp_rw [Vp, Finset.sum_filter]; exact Finset.sum_comm
      rw [h1]
      have hcnt : ∀ c₀ : Fin 4, (pairs.filter (fun p : Fin 4 × Fin 4 => c₀ = p.1 ∨ c₀ = p.2)).card = 3 := by
        decide
      have h2 : ∀ v : V, ∑ p ∈ pairs, (if c v = p.1 ∨ c v = p.2 then w v else 0) = 3 * w v := fun v => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt (c v)]; norm_num
      simp_rw [h2, ← Finset.mul_sum, hsum]; ring
    have hsum_M : (∑ p ∈ pairs, ∑ u ∈ Vp p, ∑ v ∈ Vp p, if D.adj u v then min (w u) (w v) else 0) =
        ∑ u : V, ∑ v : V, if D.adj u v then min (w u) (w v) else 0 := by
      have h1 : (∑ p ∈ pairs, ∑ u ∈ Vp p, ∑ v ∈ Vp p, if D.adj u v then min (w u) (w v) else 0) =
          ∑ u : V, ∑ v : V, ∑ p ∈ pairs,
            if D.adj u v ∧ (c u = p.1 ∨ c u = p.2) ∧ (c v = p.1 ∨ c v = p.2) then min (w u) (w v) else 0 := by
        calc (∑ p ∈ pairs, ∑ u ∈ Vp p, ∑ v ∈ Vp p, if D.adj u v then min (w u) (w v) else 0)
            = ∑ p ∈ pairs, ∑ u : V, ∑ v : V,
                if D.adj u v ∧ (c u = p.1 ∨ c u = p.2) ∧ (c v = p.1 ∨ c v = p.2) then min (w u) (w v) else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              dsimp only [Vp]; rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : c u = p.1 ∨ c u = p.2
              · simp only [hu, true_and, ↓reduceIte]
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun v _ => by
                  by_cases hv : c v = p.1 ∨ c v = p.2 <;> by_cases huv : D.adj u v <;> simp [hv, huv]
              · simp only [hu, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
          _ = ∑ u : V, ∑ v : V, ∑ p ∈ pairs,
                if D.adj u v ∧ (c u = p.1 ∨ c u = p.2) ∧ (c v = p.1 ∨ c v = p.2) then min (w u) (w v) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : D.adj u v
      · have hne : c u ≠ c v := hproper u v huv
        have huniq : ∀ c1 c2 : Fin 4, c1 ≠ c2 →
            (pairs.filter (fun p : Fin 4 × Fin 4 => (c1 = p.1 ∨ c1 = p.2) ∧ (c2 = p.1 ∨ c2 = p.2))).card = 1 := by
          decide
        simp only [huv, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, huniq (c u) (c v) hne]
        simp
      · simp [huv]
    -- Apply `layer_sum_edge_le` with `d = 6` (`hplanar`): `2 * M_w ≤ 6 ⇒ M_w ≤ 3`!
    have hlayer := layer_sum_edge_le (fun u v => D.adj u v ∨ D.adj v u) hplanar w hw
    rw [hsum, mul_one] at hlayer
    have hdouble : 2 * (∑ u : V, ∑ v : V, if D.adj u v then min (w u) (w v) else 0) =
        ∑ u : V, ∑ v : V, if D.adj u v ∨ D.adj v u then min (w u) (w v) else 0 := by
      have hswap : (∑ u : V, ∑ v : V, if D.adj u v then min (w u) (w v) else 0) =
          ∑ u : V, ∑ v : V, if D.adj v u then min (w u) (w v) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp [min_comm]
      calc 2 * (∑ u : V, ∑ v : V, if D.adj u v then min (w u) (w v) else 0)
          = (∑ u : V, ∑ v : V, if D.adj u v then min (w u) (w v) else 0) +
            (∑ u : V, ∑ v : V, if D.adj v u then min (w u) (w v) else 0) := by rw [← hswap]; ring
        _ = ∑ u : V, ∑ v : V, ((if D.adj u v then min (w u) (w v) else 0) +
            (if D.adj v u then min (w u) (w v) else 0)) := by simp_rw [← Finset.sum_add_distrib]
        _ = ∑ u : V, ∑ v : V, if D.adj u v ∨ D.adj v u then min (w u) (w v) else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            by_cases h1 : D.adj u v
            · simp [h1, hOr u v h1]
            · by_cases h2 : D.adj v u <;> simp [h1, h2]
    rw [hsum_V, hsum_M] at hsum6
    norm_num at hsum6
    linarith
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 5 / 12) hrand
  convert hfrac using 1
  norm_num

end GlobalStabilityAndDensity

/-! ## Section 6: Shared-Arc Tuza Gluing for Unit Demands (`§6.2`) -/

section SharedArcTuzaGluing

/-- Helper: capping a unit-demand cover of a `{0, 1}` matrix at `1` preserves covering feasibility. -/
private lemma isIntCover_cap_one {T A : Type*} [Fintype A]
    {N : Matrix T A ℤ} (h01 : ∀ t e, N t e = 0 ∨ N t e = 1)
    {x : A → ℕ} (hx : IsIntCover N (fun _ => 1) x) :
    IsIntCover N (fun _ => 1) (fun e => min (x e) 1) := by
  intro t
  have ht := hx t
  have hex : ∃ e : A, N t e = 1 ∧ 1 ≤ x e := by
    by_contra hno
    push Not at hno
    have h0 : ∑ e : A, N t e * (x e : ℤ) = 0 := Finset.sum_eq_zero fun e _ => by
      rcases h01 t e with h | h
      · simp [h]
      · have hx0 : x e = 0 := Nat.lt_one_iff.mp (hno e h)
        simp [hx0]
    rw [h0] at ht
    exact absurd ht (by norm_num)
  obtain ⟨e₀, he₀, hx₀⟩ := hex
  have hterm : (1 : ℤ) ≤ N t e₀ * (min (x e₀) 1 : ℕ) := by
    rw [he₀, min_eq_right hx₀]; norm_num
  have hnn : ∀ e : A, (0 : ℤ) ≤ N t e * (min (x e) 1 : ℕ) := fun e => by
    rcases h01 t e with h | h
    · simp [h]
    · rw [h]; positivity
  exact hterm.trans (Finset.single_le_sum (fun e _ => hnn e) (Finset.mem_univ e₀))

/-- Helper: `tauInt` for a row-nonempty `{0, 1}` matrix is attained by a `{0, 1}` cover. -/
private lemma exists_opt_bool_cover {T A : Type*} [Fintype A]
    {N : Matrix T A ℤ} (h01 : ∀ t e, N t e = 0 ∨ N t e = 1)
    (hne : ∀ t : T, ∃ e : A, N t e = 1) (c : A → ℕ) :
    ∃ x : A → ℕ, (∀ e, x e ≤ 1) ∧ IsIntCover N (fun _ => 1) x ∧
      ∑ e : A, c e * x e = tauInt N c (fun _ => 1) := by
  let S : Set ℕ := {v : ℕ | ∃ x : A → ℕ, IsIntCover N (fun _ => 1) x ∧ ∑ e : A, c e * x e = v}
  have hSne : S.Nonempty := by
    refine ⟨∑ e : A, c e * 1, fun _ => 1, fun t => ?_, rfl⟩
    obtain ⟨e₀, he₀⟩ := hne t
    have hnn : ∀ e : A, (0 : ℤ) ≤ N t e * (1 : ℕ) := fun e => by
      rcases h01 t e with h | h <;> simp [h]
    have h1 : (1 : ℤ) ≤ N t e₀ * (1 : ℕ) := by simp [he₀]
    exact h1.trans (Finset.single_le_sum (fun e _ => hnn e) (Finset.mem_univ e₀))
  obtain ⟨x, hx_cov, hx_eq⟩ := Nat.sInf_mem hSne
  let x' : A → ℕ := fun e => min (x e) 1
  have hx'_cov : IsIntCover N (fun _ => 1) x' := isIntCover_cap_one h01 hx_cov
  have hle : ∑ e : A, c e * x' e ≤ ∑ e : A, c e * x e :=
    Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left (c e) (min_le_left _ _)
  have hge : sInf S ≤ ∑ e : A, c e * x' e := Nat.sInf_le ⟨x', hx'_cov, rfl⟩
  refine ⟨x', fun e => min_le_right _ _, hx'_cov, ?_⟩
  change ∑ e : A, c e * x' e = sInf S
  change ∑ e : A, c e * x e = sInf S at hx_eq
  omega

/-- Helper: `nuInt` for a row-nonempty `{0, 1}` matrix is attained by an integer packing. -/
private lemma exists_opt_int_packing {T A : Type*} [Fintype T] [Fintype A]
    {N : Matrix T A ℤ} (h01 : ∀ t e, N t e = 0 ∨ N t e = 1)
    (hne : ∀ t : T, ∃ e : A, N t e = 1) (c : A → ℕ) :
    ∃ y : T → ℕ, IsIntPacking N c y ∧ ∑ t : T, y t = nuInt N c (fun _ => 1) := by
  let S : Set ℕ := {v : ℕ | ∃ y : T → ℕ, IsIntPacking N c y ∧ ∑ t : T, 1 * y t = v}
  have hSne : S.Nonempty := ⟨0, fun _ => 0, fun j => by simp, by simp⟩
  have hSbdd : BddAbove S := by
    refine ⟨Fintype.card T * ∑ e : A, c e, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    calc ∑ t : T, 1 * y t = ∑ t : T, y t := by simp
      _ ≤ ∑ _t : T, ∑ e : A, c e := by
          refine Finset.sum_le_sum fun t _ => ?_
          obtain ⟨e₀, he₀⟩ := hne t
          have h1 : (y t : ℤ) ≤ (c e₀ : ℤ) := by
            calc (y t : ℤ) = N t e₀ * (y t : ℤ) := by simp [he₀]
              _ ≤ ∑ r : T, N r e₀ * (y r : ℤ) :=
                  Finset.single_le_sum (f := fun r : T => N r e₀ * (y r : ℤ))
                    (fun r _ => by rcases h01 r e₀ with h | h; { simp [h] }; { rw [h]; positivity })
                    (Finset.mem_univ t)
              _ ≤ (c e₀ : ℤ) := hy e₀
          have h1N : y t ≤ c e₀ := by exact_mod_cast h1
          exact h1N.trans (Finset.single_le_sum (fun e _ => Nat.zero_le (c e)) (Finset.mem_univ e₀))
      _ = Fintype.card T * ∑ e : A, c e := by simp
  obtain ⟨y, hy, hy_eq⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨y, hy, ?_⟩
  change ∑ t : T, y t = sSup S
  simpa using hy_eq

private lemma tauInt_le_of_cover {T A : Type*} [Fintype A]
    {N : Matrix T A ℤ} {c : A → ℕ} {x : A → ℕ} (hx : IsIntCover N (fun _ => 1) x) :
    tauInt N c (fun _ => 1) ≤ ∑ e : A, c e * x e :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- Helper: exact threshold formula `tauInt N (update c e₀ t) 1 = d + min t Δ` for all `t ≤ b`,
where `d = tauInt N (update c e₀ 0) 1` and `Δ = tauInt N (update c e₀ b) 1 - d`. -/
private lemma tauInt_update_eq_min {T A : Type*} [Fintype A] [DecidableEq A]
    {N : Matrix T A ℤ} (h01 : ∀ t e, N t e = 0 ∨ N t e = 1)
    (hne : ∀ t : T, ∃ e : A, N t e = 1)
    (c : A → ℕ) (e₀ : A) (b : ℕ) :
    let d := tauInt N (Function.update c e₀ 0) (fun _ => 1)
    let Δ := tauInt N (Function.update c e₀ b) (fun _ => 1) - d
    d ≤ tauInt N (Function.update c e₀ b) (fun _ => 1) ∧
    ∀ t : ℕ, t ≤ b → tauInt N (Function.update c e₀ t) (fun _ => 1) = d + min t Δ := by
  intro d Δ
  have hsum_upd : ∀ (s : ℕ) (x : A → ℕ),
      ∑ e : A, Function.update c e₀ s e * x e =
        (∑ e ∈ Finset.univ.erase e₀, c e * x e) + s * x e₀ := by
    intro s x
    rw [← Finset.add_sum_erase Finset.univ (fun e => Function.update c e₀ s e * x e) (Finset.mem_univ e₀)]
    rw [Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hmono : ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ →
      tauInt N (Function.update c e₀ s₁) (fun _ => 1) ≤
        tauInt N (Function.update c e₀ s₂) (fun _ => 1) := by
    intro s₁ s₂ hs
    obtain ⟨x, _, hxc, hxeq⟩ := exists_opt_bool_cover h01 hne (Function.update c e₀ s₂)
    rw [← hxeq]
    refine (tauInt_le_of_cover hxc).trans ?_
    rw [hsum_upd s₁ x, hsum_upd s₂ x]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
  have hd_le : d ≤ tauInt N (Function.update c e₀ b) (fun _ => 1) := hmono 0 b (Nat.zero_le b)
  refine ⟨hd_le, fun t ht => ?_⟩
  -- Upper bound 1: `tau(t) ≤ d + t`.
  have hle_dt : tauInt N (Function.update c e₀ t) (fun _ => 1) ≤ d + t := by
    obtain ⟨x0, hx0_01, hx0_cov, hx0_eq⟩ := exists_opt_bool_cover h01 hne (Function.update c e₀ 0)
    have h1 : tauInt N (Function.update c e₀ t) (fun _ => 1) ≤
        ∑ e : A, Function.update c e₀ t e * x0 e := Nat.sInf_le ⟨x0, hx0_cov, rfl⟩
    rw [hsum_upd t x0] at h1
    rw [hsum_upd 0 x0, zero_mul, add_zero] at hx0_eq
    have hx0e : x0 e₀ ≤ 1 := hx0_01 e₀
    have htx : t * x0 e₀ ≤ t := by nlinarith
    change ∑ e ∈ Finset.univ.erase e₀, c e * x0 e = d at hx0_eq
    omega
  -- Upper bound 2: `tau(t) ≤ tau(b) = d + Δ`.
  have hle_b : tauInt N (Function.update c e₀ t) (fun _ => 1) ≤ d + Δ := by
    have h1 := hmono t b ht
    dsimp only [Δ]
    omega
  -- Lower bound: take optimal `{0, 1}` cover `xt` at `t` and split on `xt e₀ = 0` vs `xt e₀ = 1`!
  obtain ⟨xt, hxt_01, hxt_cov, hxt_eq⟩ := exists_opt_bool_cover h01 hne (Function.update c e₀ t)
  have hxte : xt e₀ = 0 ∨ xt e₀ = 1 := by have := hxt_01 e₀; omega
  rcases hxte with h0 | h1
  · -- `xt e₀ = 0`, so `xt` has the exact same cost at `b`, giving `d + Δ = tau(b) ≤ tau(t)`!
    have hge_b : tauInt N (Function.update c e₀ b) (fun _ => 1) ≤
        tauInt N (Function.update c e₀ t) (fun _ => 1) := by
      rw [← hxt_eq]
      refine (tauInt_le_of_cover hxt_cov).trans ?_
      rw [hsum_upd b xt, hsum_upd t xt, h0, mul_zero, mul_zero]
    dsimp only [Δ] at hle_b ⊢
    omega
  · -- `xt e₀ = 1`, so `xt` at cost `0` has cost `tau(t) - t ≥ d`, giving `d + t ≤ tau(t)`!
    have hge_0 : d ≤ ∑ e ∈ Finset.univ.erase e₀, c e * xt e := by
      have := Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover N (fun _ => 1) x ∧
        ∑ e : A, Function.update c e₀ 0 e * x e = v}) ⟨xt, hxt_cov, rfl⟩
      rw [hsum_upd 0 xt, zero_mul, add_zero] at this
      exact this
    rw [hsum_upd t xt, h1, mul_one] at hxt_eq
    omega

private lemma isIntCover_update_one {T A : Type*} [Fintype A] [DecidableEq A]
    {N : Matrix T A ℤ} (h01N : ∀ t e, N t e = 0 ∨ N t e = 1)
    {x : A → ℕ} (e₀ : A) (hx : IsIntCover N (fun _ => 1) x) (hx01 : ∀ e, x e ≤ 1) :
    IsIntCover N (fun _ => 1) (Function.update x e₀ 1) := by
  intro t
  refine (hx t).trans (Finset.sum_le_sum fun e _ => ?_)
  have hnn : 0 ≤ N t e := by rcases h01N t e with h | h <;> omega
  by_cases hee : e = e₀
  · subst hee; rw [Function.update_self]
    have hle : (x e : ℤ) ≤ 1 := by exact_mod_cast hx01 e
    simp only [Nat.cast_one]
    nlinarith
  · rw [Function.update_of_ne hee]

/-- **Paper 1 Theorem (`§6.2`) — Shared-Arc Tuza Gluing (Unit Demands):**
If two `{0, 1}` incidence matrices `M₁, M₂` share at most one column `e₀` in their arc supports,
and each satisfies the uniform covering-to-packing ratio `τ ≤ α * ν` for unit demands across all
nonnegative integer arc capacities, then their glued matrix `Sum.elim M₁ M₂` satisfies the exact
same ratio `τ ≤ α * ν` for EVERY nonnegative integer arc capacity `c : A → ℕ`! -/
theorem sharedArc_tuza_gluing {T₁ T₂ A : Type*}
    [Fintype T₁] [Fintype T₂] [Fintype A] [DecidableEq T₁] [DecidableEq T₂] [DecidableEq A]
    (M₁ : Matrix T₁ A ℤ) (M₂ : Matrix T₂ A ℤ) (e₀ : A)
    (h01₁ : ∀ t e, M₁ t e = 0 ∨ M₁ t e = 1)
    (h01₂ : ∀ t e, M₂ t e = 0 ∨ M₂ t e = 1)
    (hne₁ : ∀ t : T₁, ∃ e : A, M₁ t e = 1)
    (hne₂ : ∀ t : T₂, ∃ e : A, M₂ t e = 1)
    (hshare : ∀ e : A, e ≠ e₀ → (∀ t : T₁, M₁ t e = 0) ∨ (∀ t : T₂, M₂ t e = 0))
    {α : ℝ} (hα : 0 ≤ α)
    (hα₁ : ∀ c' : A → ℕ, (tauInt M₁ c' (fun _ => 1) : ℝ) ≤ α * (nuInt M₁ c' (fun _ => 1) : ℝ))
    (hα₂ : ∀ c' : A → ℕ, (tauInt M₂ c' (fun _ => 1) : ℝ) ≤ α * (nuInt M₂ c' (fun _ => 1) : ℝ))
    (c : A → ℕ) :
    (tauInt (Sum.elim M₁ M₂) c (fun _ => 1) : ℝ) ≤
      α * (nuInt (Sum.elim M₁ M₂) c (fun _ => 1) : ℝ) := by
  let M : Matrix (T₁ ⊕ T₂) A ℤ := Sum.elim M₁ M₂
  have h01M : ∀ t e, M t e = 0 ∨ M t e = 1 := fun t e => by
    cases t with
    | inl t₁ => exact h01₁ t₁ e
    | inr t₂ => exact h01₂ t₂ e
  have hneM : ∀ t : T₁ ⊕ T₂, ∃ e : A, M t e = 1 := fun t => by
    cases t with
    | inl t₁ => exact hne₁ t₁
    | inr t₂ => exact hne₂ t₂
  set b : ℕ := c e₀
  have hup_b : Function.update c e₀ b = c := Function.update_eq_self e₀ c
  have ht₁ := tauInt_update_eq_min h01₁ hne₁ c e₀ b
  have ht₂ := tauInt_update_eq_min h01₂ hne₂ c e₀ b
  set d₁ : ℕ := tauInt M₁ (Function.update c e₀ 0) (fun _ => 1)
  set Δ₁ : ℕ := tauInt M₁ (Function.update c e₀ b) (fun _ => 1) - d₁
  set d₂ : ℕ := tauInt M₂ (Function.update c e₀ 0) (fun _ => 1)
  set Δ₂ : ℕ := tauInt M₂ (Function.update c e₀ b) (fun _ => 1) - d₂
  -- Helper: `x` covers `M` iff it covers both `M₁` and `M₂`.
  have hcov_iff : ∀ x : A → ℕ,
      IsIntCover M (fun _ => 1) x ↔ IsIntCover M₁ (fun _ => 1) x ∧ IsIntCover M₂ (fun _ => 1) x := fun x =>
    ⟨fun h => ⟨fun t₁ => h (Sum.inl t₁), fun t₂ => h (Sum.inr t₂)⟩,
     fun ⟨h1, h2⟩ t => by cases t with | inl t₁ => exact h1 t₁ | inr t₂ => exact h2 t₂⟩
  -- Step 1: `tauInt M c 1 ≤ d₁ + d₂ + min b (Δ₁ + Δ₂)`.
  have htauM_le : tauInt M c (fun _ => 1) ≤ d₁ + d₂ + min b (Δ₁ + Δ₂) := by
    have hsum_upd : ∀ (s : ℕ) (x : A → ℕ),
        ∑ e : A, Function.update c e₀ s e * x e =
          (∑ e ∈ Finset.univ.erase e₀, c e * x e) + s * x e₀ := by
      intro s x
      rw [← Finset.add_sum_erase Finset.univ (fun e => Function.update c e₀ s e * x e) (Finset.mem_univ e₀)]
      rw [Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
    -- Partition `univ.erase e₀` into arcs used by `M₁` vs `M₂` (disjoint by `hshare`!).
    let A₁ : Finset A := (Finset.univ.erase e₀).filter (fun e => ∃ t : T₁, M₁ t e = 1)
    let A₂ : Finset A := (Finset.univ.erase e₀).filter (fun e => ∃ t : T₂, M₂ t e = 1)
    have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun e h1 h2 => by
      have hne0 : e ≠ e₀ := Finset.ne_of_mem_erase (Finset.mem_filter.mp h1).1
      obtain ⟨t₁, ht₁e⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨t₂, ht₂e⟩ := (Finset.mem_filter.mp h2).2
      rcases hshare e hne0 with hz | hz
      · have := hz t₁; omega
      · have := hz t₂; omega
    -- Restricting a cover of `M₁` to `A₁ ∪ {e₀}` preserves covering and does not increase cost.
    have hglue : ∀ x₁ x₂ : A → ℕ,
        IsIntCover M₁ (fun _ => 1) x₁ → IsIntCover M₂ (fun _ => 1) x₂ →
        x₁ e₀ = x₂ e₀ →
        tauInt M c (fun _ => 1) ≤
          (∑ e ∈ Finset.univ.erase e₀, c e * x₁ e) +
          (∑ e ∈ Finset.univ.erase e₀, c e * x₂ e) + b * x₁ e₀ := by
      intro x₁ x₂ hx₁ hx₂ he0
      let x : A → ℕ := fun e => if e = e₀ then x₁ e₀ else if e ∈ A₁ then x₁ e else if e ∈ A₂ then x₂ e else 0
      have hx_cov : IsIntCover M (fun _ => 1) x := by
        rw [hcov_iff]
        constructor
        · intro t₁
          have h := hx₁ t₁
          refine h.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
          by_cases hM0 : M₁ t₁ e = 0
          · simp [hM0]
          · have hM1 : M₁ t₁ e = 1 := (h01₁ t₁ e).resolve_left hM0
            by_cases hee : e = e₀
            · subst hee; simp [x]
            · have heA1 : e ∈ A₁ := Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hee, Finset.mem_univ e⟩, t₁, hM1⟩
              simp [x, hee, heA1]
        · intro t₂
          have h := hx₂ t₂
          refine h.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
          by_cases hM0 : M₂ t₂ e = 0
          · simp [hM0]
          · have hM1 : M₂ t₂ e = 1 := (h01₂ t₂ e).resolve_left hM0
            by_cases hee : e = e₀
            · subst hee; simp [x, he0]
            · have heA2 : e ∈ A₂ := Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hee, Finset.mem_univ e⟩, t₂, hM1⟩
              have henotA1 : e ∉ A₁ := Finset.disjoint_right.mp hA_disj heA2
              simp [x, hee, henotA1, heA2]
      have hcost : ∑ e : A, c e * x e ≤
          (∑ e ∈ Finset.univ.erase e₀, c e * x₁ e) +
          (∑ e ∈ Finset.univ.erase e₀, c e * x₂ e) + b * x₁ e₀ := by
        rw [← Finset.add_sum_erase Finset.univ (fun e => c e * x e) (Finset.mem_univ e₀)]
        have hx0 : c e₀ * x e₀ = b * x₁ e₀ := by simp [x, b]
        rw [hx0, add_comm]
        have hrest : ∑ e ∈ Finset.univ.erase e₀, c e * x e =
            (∑ e ∈ A₁, c e * x₁ e) + ∑ e ∈ A₂, c e * x₂ e := by
          have hsub : A₁ ∪ A₂ ⊆ Finset.univ.erase e₀ :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_union hA_disj]
            congr 1
            · refine Finset.sum_congr rfl fun e he => by
                have hne0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp he).1
                simp [x, hne0, he]
            · refine Finset.sum_congr rfl fun e he => by
                have hne0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp he).1
                have hn1 := Finset.disjoint_right.mp hA_disj he
                simp [x, hne0, hn1, he]
          · intro e he hnot
            have hne0 := Finset.ne_of_mem_erase he
            have hn1 : e ∉ A₁ := fun h => hnot (Finset.mem_union_left _ h)
            have hn2 : e ∉ A₂ := fun h => hnot (Finset.mem_union_right _ h)
            simp [x, hne0, hn1, hn2]
        rw [hrest]
        have h1 : ∑ e ∈ A₁, c e * x₁ e ≤ ∑ e ∈ Finset.univ.erase e₀, c e * x₁ e :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h2 : ∑ e ∈ A₂, c e * x₂ e ≤ ∑ e ∈ Finset.univ.erase e₀, c e * x₂ e :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        omega
      exact (tauInt_le_of_cover hx_cov).trans hcost
    -- Bound 1: `tauInt M c 1 ≤ d₁ + d₂ + b` (take optimal covers at `t = 0`, raising `x e₀` to `1`).
    have hle_b : tauInt M c (fun _ => 1) ≤ d₁ + d₂ + b := by
      obtain ⟨x₁, hx₁_01, hx₁_cov, hx₁_eq⟩ := exists_opt_bool_cover h01₁ hne₁ (Function.update c e₀ 0)
      obtain ⟨x₂, hx₂_01, hx₂_cov, hx₂_eq⟩ := exists_opt_bool_cover h01₂ hne₂ (Function.update c e₀ 0)
      have hg := hglue (Function.update x₁ e₀ 1) (Function.update x₂ e₀ 1)
        (isIntCover_update_one h01₁ e₀ hx₁_cov hx₁_01)
        (isIntCover_update_one h01₂ e₀ hx₂_cov hx₂_01) (by simp)
      have h1 : ∑ e ∈ Finset.univ.erase e₀, c e * Function.update x₁ e₀ 1 e = d₁ := by
        dsimp only [d₁]
        rw [← hx₁_eq, hsum_upd 0 x₁, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
      have h2 : ∑ e ∈ Finset.univ.erase e₀, c e * Function.update x₂ e₀ 1 e = d₂ := by
        dsimp only [d₂]
        rw [← hx₂_eq, hsum_upd 0 x₂, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
      rw [h1, h2, Function.update_self, mul_one] at hg
      exact hg
    -- Bound 2: `tauInt M c 1 ≤ d₁ + d₂ + Δ₁ + Δ₂` (if `Δ₁ + Δ₂ < b`, then optimal covers at `b` have `x₁ e₀ = x₂ e₀ = 0`!).
    by_cases hΔlt : Δ₁ + Δ₂ < b
    · obtain ⟨x₁, hx₁_01, hx₁_cov, hx₁_eq⟩ := exists_opt_bool_cover h01₁ hne₁ (Function.update c e₀ b)
      obtain ⟨x₂, hx₂_01, hx₂_cov, hx₂_eq⟩ := exists_opt_bool_cover h01₂ hne₂ (Function.update c e₀ b)
      have hx₁_e0 : x₁ e₀ = 0 := by
        by_contra hne0
        have h1 : x₁ e₀ = 1 := by have := hx₁_01 e₀; omega
        rw [hsum_upd b x₁, h1, mul_one] at hx₁_eq
        have hge : d₁ ≤ ∑ e ∈ Finset.univ.erase e₀, c e * x₁ e := by
          have := Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover M₁ (fun _ => 1) x ∧
            ∑ e : A, Function.update c e₀ 0 e * x e = v}) ⟨x₁, hx₁_cov, rfl⟩
          rw [hsum_upd 0 x₁, zero_mul, add_zero] at this
          exact this
        have : Δ₁ = tauInt M₁ (Function.update c e₀ b) (fun _ => 1) - d₁ := rfl
        omega
      have hx₂_e0 : x₂ e₀ = 0 := by
        by_contra hne0
        have h1 : x₂ e₀ = 1 := by have := hx₂_01 e₀; omega
        rw [hsum_upd b x₂, h1, mul_one] at hx₂_eq
        have hge : d₂ ≤ ∑ e ∈ Finset.univ.erase e₀, c e * x₂ e := by
          have := Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover M₂ (fun _ => 1) x ∧
            ∑ e : A, Function.update c e₀ 0 e * x e = v}) ⟨x₂, hx₂_cov, rfl⟩
          rw [hsum_upd 0 x₂, zero_mul, add_zero] at this
          exact this
        have : Δ₂ = tauInt M₂ (Function.update c e₀ b) (fun _ => 1) - d₂ := rfl
        omega
      have hg := hglue x₁ x₂ hx₁_cov hx₂_cov (by rw [hx₁_e0, hx₂_e0])
      rw [hsum_upd b x₁, hx₁_e0, mul_zero, add_zero] at hx₁_eq
      rw [hsum_upd b x₂, hx₂_e0, mul_zero, add_zero] at hx₂_eq
      rw [hx₁_e0, mul_zero, add_zero, hx₁_eq, hx₂_eq] at hg
      have hd1 := ht₁.1; have hd2 := ht₂.1
      dsimp only [Δ₁, Δ₂] at hΔlt ⊢
      omega
    · omega
  -- Step 2: Set `t* = min b Δ₁`, so `tau₁(t*) + tau₂(b - t*) = d₁ + d₂ + min b (Δ₁ + Δ₂) ≥ tauInt M c 1`!
  let tStar : ℕ := min b Δ₁
  have htStar_le : tStar ≤ b := min_le_left _ _
  have hrem_le : b - tStar ≤ b := Nat.sub_le _ _
  have htau_split : tauInt M c (fun _ => 1) ≤
      tauInt M₁ (Function.update c e₀ tStar) (fun _ => 1) +
      tauInt M₂ (Function.update c e₀ (b - tStar)) (fun _ => 1) := by
    rw [ht₁.2 tStar htStar_le, ht₂.2 (b - tStar) hrem_le]
    have hcomb : d₁ + min tStar Δ₁ + (d₂ + min (b - tStar) Δ₂) = d₁ + d₂ + min b (Δ₁ + Δ₂) := by
      dsimp only [tStar]; omega
    omega
  -- Step 3: Superadditivity of integer packings: `nu₁(t*) + nu₂(b - t*) ≤ nuInt M c 1`!
  have hnu_split : nuInt M₁ (Function.update c e₀ tStar) (fun _ => 1) +
      nuInt M₂ (Function.update c e₀ (b - tStar)) (fun _ => 1) ≤
      nuInt M c (fun _ => 1) := by
    obtain ⟨y₁, hy₁_pak, hy₁_eq⟩ := exists_opt_int_packing h01₁ hne₁ (Function.update c e₀ tStar)
    obtain ⟨y₂, hy₂_pak, hy₂_eq⟩ := exists_opt_int_packing h01₂ hne₂ (Function.update c e₀ (b - tStar))
    let y : T₁ ⊕ T₂ → ℕ := Sum.elim y₁ y₂
    have hy_pak : IsIntPacking M c y := by
      intro e
      rw [Fintype.sum_sum_type]
      by_cases hee : e = e₀
      · subst hee
        have h1 := hy₁_pak e
        have h2 := hy₂_pak e
        rw [Function.update_self] at h1 h2
        have hsum_t : (tStar : ℤ) + ((b - tStar : ℕ) : ℤ) = (c e : ℤ) := by
          have : tStar + (b - tStar) = c e := by dsimp only [b]; omega
          exact_mod_cast this
        have : ∑ r : T₁, M (Sum.inl r) e * (y (Sum.inl r) : ℤ) +
            ∑ r : T₂, M (Sum.inr r) e * (y (Sum.inr r) : ℤ) =
            ∑ r : T₁, M₁ r e * (y₁ r : ℤ) + ∑ r : T₂, M₂ r e * (y₂ r : ℤ) := rfl
        rw [this]; linarith
      · rcases hshare e hee with hz₁ | hz₂
        · have h0 : ∑ r : T₁, M (Sum.inl r) e * (y (Sum.inl r) : ℤ) = 0 :=
            Finset.sum_eq_zero fun r _ => by change M₁ r e * (y₁ r : ℤ) = 0; simp [hz₁ r]
          have h2 := hy₂_pak e
          rw [Function.update_of_ne hee] at h2
          rw [h0, zero_add]; exact h2
        · have h0 : ∑ r : T₂, M (Sum.inr r) e * (y (Sum.inr r) : ℤ) = 0 :=
            Finset.sum_eq_zero fun r _ => by change M₂ r e * (y₂ r : ℤ) = 0; simp [hz₂ r]
          have h1 := hy₁_pak e
          rw [Function.update_of_ne hee] at h1
          rw [h0, add_zero]; exact h1
    have hSbdd : BddAbove {v : ℕ | ∃ y' : T₁ ⊕ T₂ → ℕ, IsIntPacking M c y' ∧ ∑ r : T₁ ⊕ T₂, 1 * y' r = v} := by
      refine ⟨Fintype.card (T₁ ⊕ T₂) * ∑ e : A, c e, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      calc ∑ r : T₁ ⊕ T₂, 1 * y' r = ∑ r, y' r := by simp
        _ ≤ ∑ _r : T₁ ⊕ T₂, ∑ e : A, c e := by
            refine Finset.sum_le_sum fun r _ => ?_
            obtain ⟨e', he'⟩ := hneM r
            have h1 : (y' r : ℤ) ≤ (c e' : ℤ) := by
              calc (y' r : ℤ) = M r e' * (y' r : ℤ) := by simp [he']
                _ ≤ ∑ r' : T₁ ⊕ T₂, M r' e' * (y' r' : ℤ) :=
                    Finset.single_le_sum (f := fun r' : T₁ ⊕ T₂ => M r' e' * (y' r' : ℤ))
                      (fun r' _ => by rcases h01M r' e' with h | h; { simp [h] }; { rw [h]; positivity })
                      (Finset.mem_univ r)
                _ ≤ (c e' : ℤ) := hy' e'
            have h1N : y' r ≤ c e' := by exact_mod_cast h1
            exact h1N.trans (Finset.single_le_sum (fun e _ => Nat.zero_le (c e)) (Finset.mem_univ e'))
        _ = Fintype.card (T₁ ⊕ T₂) * ∑ e : A, c e := by simp
    have hy_sum : ∑ r : T₁ ⊕ T₂, 1 * y r =
        nuInt M₁ (Function.update c e₀ tStar) (fun _ => 1) +
        nuInt M₂ (Function.update c e₀ (b - tStar)) (fun _ => 1) := by
      rw [Fintype.sum_sum_type]
      simp [y, hy₁_eq, hy₂_eq]
    rw [← hy_sum]
    exact le_csSup hSbdd ⟨y, hy_pak, rfl⟩
  -- Combine Steps 1–3 with `hα₁`, `hα₂`!
  have h1 := hα₁ (Function.update c e₀ tStar)
  have h2 := hα₂ (Function.update c e₀ (b - tStar))
  have htauR : (tauInt M c (fun _ => 1) : ℝ) ≤
      (tauInt M₁ (Function.update c e₀ tStar) (fun _ => 1) : ℝ) +
      (tauInt M₂ (Function.update c e₀ (b - tStar)) (fun _ => 1) : ℝ) := by
    exact_mod_cast htau_split
  have hnuR : (nuInt M₁ (Function.update c e₀ tStar) (fun _ => 1) : ℝ) +
      (nuInt M₂ (Function.update c e₀ (b - tStar)) (fun _ => 1) : ℝ) ≤
      (nuInt M c (fun _ => 1) : ℝ) := by
    exact_mod_cast hnu_split
  nlinarith

end SharedArcTuzaGluing

end DATG.Targets.NL.PartialFourTrees
