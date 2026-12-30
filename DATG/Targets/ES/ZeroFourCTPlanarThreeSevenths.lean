/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.DPCG
import DATG.Core.Bridges
import DATG.Core.PlanarDuality
import DATG.Core.MapContraction
import DATG.Core.Discharging
import DATG.Core.ListColoring
import DATG.Targets.ES.TotalBipartite
import DATG.Targets.ES.BrooksAndPlanar
import DATG.Targets.ES.BoundedTreewidth
import DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
import Mathlib.Tactic

/-!
# DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths — Unconditional Zero-4CT Planar `H_{7,3}` (`γ_bip ≥ 3/7`, `v_QK ≤ 4/7`)

Formalizes **Neon #112 Objective 1**: the **Global Zero-4CT Planar 3-Fold 7-Bipartite Coloring
(`G → H_{7,3}`)** on finite planar combinatorial maps (`PlanarDuality.CombMap`), yielding
unconditional `γ_bip(G) ≥ 3/7`, `γ_KP(D) ≥ 3/7`, `γ_cov(D) ≥ 3/7`, and (when sink-free)
`v_QK(D) ≤ 4/7` (`7 * q₂(D) ≤ 4 * |V(D)|` and weighted `7 * ∑_{v ∈ Q} w v ≤ 4 * ∑_v w v`) for ALL
finite sink-free planar digraphs (arbitrary digons, unbounded `Δ⁻`, **ZERO Four-Color Theorem**!),
together with:

1. **Section 1 — Target Graph `H_{7,3}` (`ThreeFoldSevenBipartite`), Bipartite/KP/QK Bridges &
   `KG(9, 2)` Exact `5/12` Wall:**
   - `H73Vertex` (`280` vertices = 3-shade subsets of `Fin 7 × Bool` with injective color projection)
     and `ThreeFoldSevenBipartite` (`Disjoint u.1 v.1`).
   - Exact bipartite cover fraction `3 / 7` (`threeFoldSevenBipartite_bipartite_cover_three_sevenths`,
     `threeFoldSevenBipartite_maxBipartite_ge`, `threeFoldSevenBipartite_weighted_bipartite_ge`),
     beating `α_bip(KG(9, 2)) = 15 / 36 = 5 / 12` (`maxBipartiteInduced_kneser92_eq_15`).
   - Full `ES-QK` bridge (`threeFoldSevenBipartite_es_qk_four_sevenths`) for arbitrary-digon digraphs.
2. **Section 2 — Closed-Form `(3:2)` Integer-Weight Union-Bound Star Extension
   (`extend_star_threeFoldSevenBipartite`):**
   - Exact leaf survival classification (`Type A / B / C`), exact closed-form `(3:2)` integer-weight
     sums `wTot`, `wKillC`, `wKillB`, pure-kernel `decide +kernel` certificate over all `12` minimal
     profiles (`m ∈ {0, 1, 2}`), and universal star extension preserving the precoloring outside the
     vacated star `insert v L`.
3. **Section 3 — Zero-4CT Precolored-Triangle Extension on Planar `CombMap`s, Strict
   Precolored-Triangle Discharging (`+72` Slack) & Global Unconditional Planar Theorems.**
4. **Section 4 — Sharp Arithmetic Optimality of `(a, b) = (7, 3)` (Theorem 1.2).**
5. **Section 5 — Zero-Kill Local Survival Law `K_{7,3}(π)` & Engine #51 High-Girth Planar Bridges
   with Certified `K_2` and `C_7` Refutations of `3 * q₂ ≤ |V|` at Girth `≥ 6` (Theorem 1.3).**
-/

namespace DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths

open scoped BigOperators Classical
open DATG.Core
open DATG.Core.Bridges
open DATG.Core.PlanarDuality
open DATG.Core.MapContraction
open DATG.Core.Discharging
open DATG.Core.ListColoring
open DATG.Targets.ES.BrooksAndPlanar
open DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar

/-! ## Section 1: Target Graph `H_{7,3}` (`ThreeFoldSevenBipartite`), Bipartite/KP/QK Bridges & `KG(9, 2)` Wall -/

section TargetGraphH73

/-- A valid `H_{7,3}` shade set: a `3`-element subset of `Fin 7 × Bool` whose color projections
(`Prod.fst`) are pairwise distinct (equivalently, `(s.image Prod.fst).card = 3`). -/
def IsValidH73ShadeSet (s : Finset (Fin 7 × Bool)) : Prop :=
  s.card = 3 ∧ (s.image Prod.fst).card = 3

instance (s : Finset (Fin 7 × Bool)) : Decidable (IsValidH73ShadeSet s) := by
  unfold IsValidH73ShadeSet; infer_instance

/-- Vertex type of `H_{7,3}` (`280` vertices). -/
abbrev H73Vertex : Type := { s : Finset (Fin 7 × Bool) // IsValidH73ShadeSet s }

lemma H73Vertex.injOn_fst (u : H73Vertex) : Set.InjOn Prod.fst (u.1 : Set (Fin 7 × Bool)) :=
  Finset.injOn_of_card_image_eq (u.2.2.trans u.2.1.symm)

lemma H73Vertex.not_both_shades (u : H73Vertex) (c : Fin 7) :
    ¬ ((c, false) ∈ u.1 ∧ (c, true) ∈ u.1) := by
  rintro ⟨h0, h1⟩
  have hEq := u.injOn_fst h0 h1 rfl
  exact Bool.false_ne_true (Prod.mk.inj hEq).2

/-- Canonical `H_{7,3}` vertices forming a `K_3` inside `H_{7,3}` (with pairwise disjoint shade sets),
useful as default precoloring or isolated-vertex color. -/
def baseH73 (i : Fin 3) : H73Vertex :=
  match i with
  | ⟨0, _⟩ => ⟨{(0, false), (1, false), (2, false)}, by decide⟩
  | ⟨1, _⟩ => ⟨{(3, false), (4, false), (5, false)}, by decide⟩
  | ⟨2, _⟩ => ⟨{(0, true), (1, true), (6, false)}, by decide⟩

/-- The `3`-fold `7`-bipartite target graph `H_{7,3}` (`280` vertices):
two vertices are adjacent iff their `3`-shade sets are disjoint. -/
def ThreeFoldSevenBipartite : SimpleGraph H73Vertex where
  Adj u v := Disjoint u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [u.2.1]; decide)
    exact Finset.disjoint_left.mp h hp hp⟩

lemma baseH73_adj {i j : Fin 3} (hij : i ≠ j) :
    ThreeFoldSevenBipartite.Adj (baseH73 i) (baseH73 j) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals (change Disjoint _ _; rw [Finset.disjoint_iff_inter_eq_empty]; decide)

/-- Exact vertex count `|V(H_{7,3})| = C(7, 3) * 2^3 = 280`. -/
theorem card_H73Vertex : Fintype.card H73Vertex = 280 := by
  let C3 := { C : Finset (Fin 7) // C.card = 3 }
  let e : H73Vertex ≃ Σ C : C3, (C.1 → Bool) :=
    { toFun := fun u => ⟨⟨u.1.image Prod.fst, u.2.2⟩, fun c => decide ((c.1, true) ∈ u.1)⟩
      invFun := fun ⟨C, b⟩ =>
        ⟨C.1.attach.image (fun c => (c.1, b c)), by
          have hinj1 : Function.Injective (fun c : C.1 => (c.1, b c)) := fun x y h =>
            Subtype.ext (Prod.mk.inj h).1
          have hcard : (C.1.attach.image (fun c => (c.1, b c))).card = 3 := by
            rw [Finset.card_image_of_injective _ hinj1, Finset.card_attach, C.2]
          have himg : (C.1.attach.image (fun c => (c.1, b c))).image Prod.fst = C.1 := by
            ext x
            simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
            · intro hx; exact ⟨(x, b ⟨x, hx⟩), ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨hcard, by rw [himg, C.2]⟩⟩
      left_inv := fun u => by
        apply Subtype.ext
        ext ⟨c, b⟩
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨a, ha, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases ha with ⟨⟨a', b'⟩, hab, hfst⟩
          dsimp only at hfst; subst hfst
          by_cases ht : (a', true) ∈ u.1
          · simp [ht]
          · cases b' with
            | false => simpa [ht] using hab
            | true => exact False.elim (ht hab)
        · intro hmem
          refine ⟨c, ⟨(c, b), hmem, rfl⟩, ?_⟩
          cases b with
          | true => simp [hmem]
          | false =>
            have hnt : (c, true) ∉ u.1 := fun ht => u.not_both_shades c ⟨hmem, ht⟩
            simp [hnt]
      right_inv := fun ⟨C, b⟩ => by
        have himg : (C.1.attach.image (fun c => (c.1, b c))).image Prod.fst = C.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
          · intro hx; exact ⟨(x, b ⟨x, hx⟩), ⟨x, hx, rfl⟩, rfl⟩
        refine Sigma.ext (Subtype.ext himg) ?_
        refine Function.hfunext (congrArg (fun S : Finset (Fin 7) => (S : Type)) himg) fun x₁ x₂ hx => ?_
        have hxval : x₁.1 = x₂.1 := by
          have hpair : ∀ {S₁ S₂ : Finset (Fin 7)} (hS : S₁ = S₂) (a : S₁) (b : S₂),
              HEq a b → a.1 = b.1 := by
            intro S₁ S₂ hS a b hab; subst hS; exact congrArg Subtype.val (eq_of_heq hab)
          exact hpair himg x₁ x₂ hx
        apply heq_of_eq
        dsimp only
        have hiff : (x₁.1, true) ∈ C.1.attach.image (fun c => (c.1, b c)) ↔ b x₂ = true := by
          rw [hxval]
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Prod.mk.injEq]
          constructor
          · rintro ⟨a, ha, hEq, hb⟩
            have ha2 : (⟨a, ha⟩ : C.1) = x₂ := Subtype.ext hEq
            rw [← ha2, hb]
          · intro hb; exact ⟨x₂.1, x₂.2, rfl, hb⟩
        cases hb : b x₂ <;> simp [hiff, hb] }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ C : C3, Fintype.card (C.1 → Bool) = 8 := fun C => by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, C.2]; norm_num
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hC3 : Fintype.card C3 = 35 := by
    have hbij : Fintype.card C3 = ((Finset.univ : Finset (Fin 7)).powersetCard 3).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun C => ⟨C.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, C.2⟩⟩
          invFun := fun C => ⟨C.1, (Finset.mem_powersetCard.mp C.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  rw [hC3]

/-- Predicate: a vertex subset `S` induces a bipartite subgraph of `G` (admits a proper `2`-coloring). -/
def IsBipartiteSubset {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ col : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v

/-- Maximum cardinality `α_bip(G)` of an induced bipartite subgraph of a finite simple graph `G`. -/
noncomputable def maxBipartiteInduced {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.sup ((Finset.univ : Finset V).powerset.filter (IsBipartiteSubset G)) Finset.card

/-- Fractional bipartite-cover lower bound `γ_bip(G) ≥ θ`: there exists a probability distribution
over induced bipartite subsets of `G` covering every vertex with marginal probability `≥ θ`. -/
def HasBipartiteCoverProb {V : Type*} [Fintype V] (G : SimpleGraph V) (θ : ℝ) : Prop :=
  let Bip := (Finset.univ : Finset V).powerset.filter (IsBipartiteSubset G)
  ∃ μ : Finset V → ℝ,
    (∀ S ∈ Bip, 0 ≤ μ S) ∧
    (∀ S, S ∉ Bip → μ S = 0) ∧
    (∑ S ∈ Bip, μ S = 1) ∧
    ∀ v : V, θ ≤ ∑ S ∈ Bip, if v ∈ S then μ S else 0

/-- Bipartite color class `B_c(φ) = {v ∈ T | (c, false) ∈ φ v ∨ (c, true) ∈ φ v}` induced by a
homomorphism `φ : G →g H_{7,3}`. -/
def h73BipartiteClass {V : Type*} (T : Finset V) (φ : V → H73Vertex) (c : Fin 7) : Finset V :=
  T.filter fun v => (c, false) ∈ (φ v).1 ∨ (c, true) ∈ (φ v).1

lemma mem_h73BipartiteClass_iff {V : Type*} (T : Finset V) (φ : V → H73Vertex) (c : Fin 7) (v : V) :
    v ∈ h73BipartiteClass T φ c ↔ v ∈ T ∧ c ∈ (φ v).1.image Prod.fst := by
  simp only [h73BipartiteClass, Finset.mem_filter, Finset.mem_image, Prod.exists, Bool.exists_bool,
    and_congr_right_iff]
  intro _
  constructor
  · rintro (h | h)
    · exact ⟨c, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨c, Or.inr ⟨h, rfl⟩⟩
  · rintro ⟨a, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr h

lemma isBipartiteSubset_h73BipartiteClass {V : Type*} [Fintype V] {G : SimpleGraph V}
    (φ : G →g ThreeFoldSevenBipartite) (c : Fin 7) :
    IsBipartiteSubset G (h73BipartiteClass Finset.univ φ c) := by
  refine ⟨fun v => decide ((c, true) ∈ (φ v).1), fun u hu v hv hadj heq => ?_⟩
  have hdisj : Disjoint (φ u).1 (φ v).1 := φ.map_rel' hadj
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  by_cases hut : (c, true) ∈ (φ u).1
  · have hvt : (c, true) ∈ (φ v).1 := by
      have : decide ((c, true) ∈ (φ v).1) = true := by simpa [hut] using heq.symm
      exact decide_eq_true_eq.mp this
    exact Finset.disjoint_left.mp hdisj hut hvt
  · have hvt : (c, true) ∉ (φ v).1 := by
      intro hvt
      have : decide ((c, true) ∈ (φ u).1) = true := by simpa [hvt] using heq
      exact hut (decide_eq_true_eq.mp this)
    exact Finset.disjoint_left.mp hdisj (hu'.resolve_right hut) (hv'.resolve_right hvt)

lemma card_colors_hitting_h73 {V : Type*} (T : Finset V) (φ : V → H73Vertex) {v : V} (hv : v ∈ T) :
    (Finset.univ.filter fun c : Fin 7 => v ∈ h73BipartiteClass T φ c).card = 3 := by
  have heq : Finset.univ.filter (fun c : Fin 7 => v ∈ h73BipartiteClass T φ c) =
      (φ v).1.image Prod.fst := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_h73BipartiteClass_iff, hv]
  rw [heq, (φ v).2.2]

/-- **Bipartite Cover Fraction `γ_bip(G) ≥ 3 / 7` from `G → H_{7,3}`:**
Sampling a uniform color `c ∈ Fin 7` yields a probability distribution over induced bipartite
subgraphs covering every vertex with exact probability `3 / 7`. -/
theorem threeFoldSevenBipartite_bipartite_cover_three_sevenths {V : Type*} [Fintype V]
    {G : SimpleGraph V} (φ : G →g ThreeFoldSevenBipartite) :
    HasBipartiteCoverProb G (3 / 7 : ℝ) := by
  let Bip : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter (IsBipartiteSubset G)
  let B (c : Fin 7) : Finset V := h73BipartiteClass Finset.univ φ c
  have hB_mem : ∀ c : Fin 7, B c ∈ Bip := fun c =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      isBipartiteSubset_h73BipartiteClass φ c⟩
  let μ : Finset V → ℝ := fun S => ((Finset.univ.filter fun c : Fin 7 => B c = S).card : ℝ) / 7
  refine ⟨μ, fun S _ => by dsimp only [μ]; positivity, fun S hS => ?_, ?_, fun v => ?_⟩
  · have hemp : Finset.univ.filter (fun c : Fin 7 => B c = S) = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hEq; exact hS (hEq ▸ hB_mem c)
    simp [μ, hemp]
  · have hpart : Bip.biUnion (fun S => Finset.univ.filter fun c : Fin 7 => B c = S) = Finset.univ := by
      ext c; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨B c, hB_mem c, rfl⟩
    have hd : Set.PairwiseDisjoint (↑Bip : Set (Finset V))
        (fun S => Finset.univ.filter fun c : Fin 7 => B c = S) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun c h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hc : ∑ S ∈ Bip, (Finset.univ.filter fun c : Fin 7 => B c = S).card = 7 := by
      rw [← Finset.card_biUnion hd, hpart, Finset.card_univ, Fintype.card_fin]
    change ∑ S ∈ Bip, ((Finset.univ.filter fun c : Fin 7 => B c = S).card : ℝ) / 7 = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, hc]; norm_num
  · have hpart_v : (Bip.filter fun S => v ∈ S).biUnion
        (fun S => Finset.univ.filter fun c : Fin 7 => B c = S) =
        Finset.univ.filter fun c : Fin 7 => v ∈ B c := by
      ext c; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨_, hvS⟩, hEq⟩ => hEq ▸ hvS, fun hvB => ⟨B c, ⟨hB_mem c, hvB⟩, rfl⟩⟩
    have hd_v : Set.PairwiseDisjoint (↑(Bip.filter fun S => v ∈ S) : Set (Finset V))
        (fun S => Finset.univ.filter fun c : Fin 7 => B c = S) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun c h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_v : ∑ S ∈ Bip, (if v ∈ S then μ S else 0) =
        ((Finset.univ.filter fun c : Fin 7 => v ∈ B c).card : ℝ) / 7 := by
      rw [← Finset.sum_filter, ← Finset.sum_div]
      congr 1; exact_mod_cast (Finset.card_biUnion hd_v).symm.trans (congrArg Finset.card hpart_v)
    rw [hsum_v, card_colors_hitting_h73 Finset.univ φ (Finset.mem_univ v)]
    norm_num

/-- **Weighted Induced-Bipartite Subgraph Bound (`3 * ∑ w ≤ 7 * ∑_{v ∈ S} w`) from `G → H_{7,3}`:** -/
theorem threeFoldSevenBipartite_weighted_bipartite_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} (φ : G →g ThreeFoldSevenBipartite)
    (w : V → ℝ) :
    ∃ S : Finset V, IsBipartiteSubset G S ∧ 3 * ∑ v : V, w v ≤ 7 * ∑ v ∈ S, w v := by
  let B (c : Fin 7) : Finset V := h73BipartiteClass Finset.univ φ c
  have hsum : ∑ c : Fin 7, ∑ v ∈ B c, w v = 3 * ∑ v : V, w v := by
    have h1 : ∀ c : Fin 7, ∑ v ∈ B c, w v = ∑ v : V, if v ∈ B c then w v else 0 := fun c => by
      rw [← Finset.sum_filter]; congr 1; ext v; simp [B]
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
    have h2 : ∀ v : V, (∑ c : Fin 7, if v ∈ B c then w v else 0) = 3 * w v := fun v => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_colors_hitting_h73 Finset.univ φ (Finset.mem_univ v)]
      norm_num
    rw [Finset.sum_congr rfl fun v _ => h2 v, ← Finset.mul_sum]
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image Finset.univ (fun c : Fin 7 => ∑ v ∈ B c, w v)
    ⟨0, Finset.mem_univ 0⟩
  refine ⟨B c₀, isBipartiteSubset_h73BipartiteClass φ c₀, ?_⟩
  have hle : ∑ c : Fin 7, ∑ v ∈ B c, w v ≤ ∑ _c : Fin 7, ∑ v ∈ B c₀, w v :=
    Finset.sum_le_sum fun c _ => hc₀_max c (Finset.mem_univ c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  norm_num at hle
  linarith

/-- **Unweighted Maximum Induced-Bipartite Subgraph Bound (`3 * |V| ≤ 7 * α_bip(G)`) from `G → H_{7,3}`:** -/
theorem threeFoldSevenBipartite_maxBipartite_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} (φ : G →g ThreeFoldSevenBipartite) :
    3 * Fintype.card V ≤ 7 * maxBipartiteInduced G := by
  obtain ⟨S, hSbip, hSw⟩ := threeFoldSevenBipartite_weighted_bipartite_ge φ (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hSw
  have hS_nat : 3 * Fintype.card V ≤ 7 * S.card := by exact_mod_cast hSw
  have hS_le : S.card ≤ maxBipartiteInduced G :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hSbip⟩)
  omega

/-- **Kernel-Perfect Cover Distribution `γ_KP(D[T]) ≥ 3 / 7` from `U(D) → H_{7,3}` (Arbitrary Digons!):**
On ANY induced subdigraph `D[T]` (digons and sinks allowed!), each of the `7` bipartite color
classes `B_c ∩ T` is hereditarily kernel-perfect, giving exact marginal KP coverage `3 / 7`. -/
theorem threeFoldSevenBipartite_kp_cover_three_sevenths {V : Type*} [Fintype V]
    (D : HoleRotation.Digraph V) (T : Finset V) (φ : undirSimpleGraph D →g ThreeFoldSevenBipartite) :
    HasKPCoverProb D T (3 / 7 : ℝ) := by
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let B (c : Fin 7) : Finset V := h73BipartiteClass T φ c
  have hshade_ind : ∀ (c : Fin 7) (b : Bool), D.IsIndep (T.filter fun v => (c, b) ∈ (φ v).1) := by
    intro c b u hu v hv hadj
    exact Finset.disjoint_left.mp (φ.map_rel' (Or.inl hadj))
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hB_kp : ∀ c : Fin 7, D.IsKernelPerfect (B c) := by
    intro c
    have hEq : B c = (T.filter fun v => (c, false) ∈ (φ v).1) ∪ (T.filter fun v => (c, true) ∈ (φ v).1) := by
      ext v; simp only [B, h73BipartiteClass, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hEq]
    exact TotalBipartite.isKernelPerfect_of_bipartite D (hshade_ind c false) (hshade_ind c true)
  have hB_mem : ∀ c : Fin 7, B c ∈ KP := fun c =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ T), hB_kp c⟩
  let μ : Finset V → ℝ := fun K => ((Finset.univ.filter fun c : Fin 7 => B c = K).card : ℝ) / 7
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; positivity, fun K hK => ?_, ?_⟩
    · have hemp : Finset.univ.filter (fun c : Fin 7 => B c = K) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hEq; exact hK (hEq ▸ hB_mem c)
      simp [μ, hemp]
    · have hpart : KP.biUnion (fun K => Finset.univ.filter fun c : Fin 7 => B c = K) = Finset.univ := by
        ext c; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨B c, hB_mem c, rfl⟩
      have hd : Set.PairwiseDisjoint (↑KP : Set (Finset V))
          (fun K => Finset.univ.filter fun c : Fin 7 => B c = K) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun c h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hc : ∑ K ∈ KP, (Finset.univ.filter fun c : Fin 7 => B c = K).card = 7 := by
        rw [← Finset.card_biUnion hd, hpart, Finset.card_univ, Fintype.card_fin]
      simp only [μ, ← Finset.sum_div, ← Nat.cast_sum, hc]; norm_num
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hpart_v : (KP.filter fun K => v ∈ K).biUnion (fun K => Finset.univ.filter fun c : Fin 7 => B c = K) =
      Finset.univ.filter fun c : Fin 7 => v ∈ B c := by
    ext c; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨_, hvK⟩, hEq⟩ => hEq ▸ hvK, fun hvB => ⟨B c, ⟨hB_mem c, hvB⟩, rfl⟩⟩
  have hd_v : Set.PairwiseDisjoint (↑(KP.filter fun K => v ∈ K) : Set (Finset V))
      (fun K => Finset.univ.filter fun c : Fin 7 => B c = K) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun c h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) =
      ((Finset.univ.filter fun c : Fin 7 => v ∈ B c).card : ℝ) / 7 := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1; exact_mod_cast (Finset.card_biUnion hd_v).symm.trans (congrArg Finset.card hpart_v)
  rw [hsum_v, card_colors_hitting_h73 T φ hvT]
  norm_num

/-- **Full `ES-QK` Bridge from `U(D) → H_{7,3}` (`γ_KP ≥ 3/7`, `γ_cov ≥ 3/7`, `v_QK ≤ 4/7`, Arbitrary Digons!):** -/
theorem threeFoldSevenBipartite_es_qk_four_sevenths {V : Type*} [Fintype V]
    (D : HoleRotation.Digraph V) (φ : undirSimpleGraph D →g ThreeFoldSevenBipartite) :
    HasBipartiteCoverProb (undirSimpleGraph D) (3 / 7 : ℝ) ∧
    3 * Fintype.card V ≤ 7 * maxBipartiteInduced (undirSimpleGraph D) ∧
    HasKPCoverProb D Finset.univ (3 / 7 : ℝ) ∧
    (∀ [DecidableEq V], (hrToCov D).HasCovGe (3 / 7 : ℝ) ∧ (3 / 7 : ℝ) ≤ (hrToCov D).gammaCov) ∧
    (D.IsSinkFree →
      HasQKLoadLe D (4 / 7 : ℝ) ∧
      (∀ [DecidableEq V], 7 * (hrToCov D).q2 ≤ 4 * Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 7 * ∑ v ∈ Q, w v ≤ 4 * ∑ v : V, w v) ∧
      (∀ [DecidableEq V] [Nonempty V] [DecidableRel (hrToDPCG D).adj]
        [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)],
        DPCG.vQK (hrToDPCG D) 2 ≤ 4 / 7)) := by
  have hbip := threeFoldSevenBipartite_bipartite_cover_three_sevenths φ
  have hmaxBip := threeFoldSevenBipartite_maxBipartite_ge φ
  have hkp : HasKPCoverProb D Finset.univ (3 / 7 : ℝ) :=
    threeFoldSevenBipartite_kp_cover_three_sevenths D Finset.univ φ
  have hcov_all : ∀ [DecidableEq V], (hrToCov D).HasCovGe (3 / 7 : ℝ) ∧ (3 / 7 : ℝ) ≤ (hrToCov D).gammaCov := by
    intro _
    have hcov : (hrToCov D).HasCovGe (3 / 7 : ℝ) := by
      intro w hw
      rcases hkp with ⟨μ, hμ_prob, hμ_cov⟩
      let KP : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter D.IsKernelPerfect
      have hKP_ne : KP.Nonempty := by
        refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun U hU => ?_⟩⟩
        rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
      obtain ⟨K, hK_mem, hK_max⟩ := KP.exists_max_image (fun K => ∑ v ∈ K, w v) hKP_ne
      have havg : (3 / 7 : ℝ) * (∑ v : V, w v) ≤ ∑ v ∈ K, w v := by
        have hswap : ∑ K' ∈ KP, μ K' * (∑ v ∈ K', w v) =
            ∑ v : V, w v * (∑ K' ∈ KP, if v ∈ K' then μ K' else 0) := by
          have h1 : ∀ K' ∈ KP, μ K' * (∑ v ∈ K', w v) = ∑ v : V, if v ∈ K' then w v * μ K' else 0 := fun K' _ => by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hf : Finset.univ.filter (fun v => v ∈ K') = K' := by ext v; simp
            rw [hf]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K' _ => by split_ifs <;> ring
        calc (3 / 7 : ℝ) * (∑ v : V, w v)
            = ∑ v : V, w v * (3 / 7 : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
          _ ≤ ∑ v : V, w v * (∑ K' ∈ KP, if v ∈ K' then μ K' else 0) :=
              Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                ((hμ_cov v (Finset.mem_univ v)).trans_eq (Finset.sum_congr rfl fun K' _ => by split_ifs <;> rfl))
                (hw v)
          _ = ∑ K' ∈ KP, μ K' * (∑ v ∈ K', w v) := hswap.symm
          _ ≤ ∑ K' ∈ KP, μ K' * (∑ v ∈ K, w v) :=
              Finset.sum_le_sum fun K' hK' => mul_le_mul_of_nonneg_left (hK_max K' hK') (hμ_prob.1 K' hK')
          _ = (∑ K' ∈ KP, μ K') * (∑ v ∈ K, w v) := (Finset.sum_mul _ _ _).symm
          _ = ∑ v ∈ K, w v := by rw [hμ_prob.2.2, one_mul]
      obtain ⟨Q, hQ_qk, hK_cl, _⟩ := target_lemma_global_kp D K (Finset.mem_filter.mp hK_mem).2
      refine ⟨Q, (hrToCov_isQuasiKernel_iff D Q).mpr hQ_qk, havg.trans ?_⟩
      have hsub : K ⊆ (hrToCov D).closedIn Q := by
        intro v hv
        have := hK_cl hv
        rw [D.mem_closedIn] at this
        rcases this with hvQ | ⟨q, hq, hvq⟩
        · exact (hrToCov D).subset_closedIn Q hvQ
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hq, hvq⟩⟩)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v
    refine ⟨hcov, ?_⟩
    by_cases hE : IsEmpty V
    · rw [Coverage.Digraph.gammaCov_of_isEmpty]; norm_num
    · have : Nonempty V := not_isEmpty_iff.mp hE
      exact ((hrToCov D).hasCovGe_iff_le_gammaCov _).mp hcov
  refine ⟨hbip, hmaxBip, hkp, hcov_all, fun hsf => ?_⟩
  have hload : HasQKLoadLe D (4 / 7 : ℝ) := by
    have h1 : (4 / 7 : ℝ) = 1 - (3 / 7 : ℝ) := by norm_num
    rw [h1]
    exact kp_cover_exit_vQK_dist D hsf (by norm_num : (3 / 7 : ℝ) ≤ 1 / 2)
      (fun S _ ex _ => threeFoldSevenBipartite_kp_cover_three_sevenths D (S.image ex) φ)
  refine ⟨hload, ?_, ?_, ?_⟩
  · intro _
    have hq := q2_le_of_hr_probDist (hrToCov D) hload
    have hq7 : (7 * (hrToCov D).q2 : ℝ) ≤ (4 * Fintype.card V : ℝ) := by linarith
    exact_mod_cast hq7
  · intro w hw
    rcases hload with ⟨μ, hprob, hmarg⟩
    obtain ⟨Q, hQ, hQw⟩ := BoundedTreewidth.weighted_qk_of_membership_dist D hprob hmarg w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (hrToDPCG D) hload

/-! ### Exact `KG(9, 2)` Bipartite-Cover Wall (`α_bip(KG(9, 2)) = 15`, `15 / 36 = 5 / 12 < 3 / 7`) -/

/-- Vertex type of the Kneser graph `KG(9, 2)` (`36` vertices = `2`-subsets of `Fin 9`). -/
abbrev Kneser92Vertex : Type := { s : Finset (Fin 9) // s.card = 2 }

/-- The Kneser graph `KG(9, 2)`: two `2`-subsets of `Fin 9` are adjacent iff disjoint. -/
def Kneser92 : SimpleGraph Kneser92Vertex where
  Adj u v := Disjoint u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [u.2]; decide)
    exact Finset.disjoint_left.mp h hp hp⟩

lemma card_Kneser92Vertex : Fintype.card Kneser92Vertex = 36 := by
  have hbij : Fintype.card Kneser92Vertex = ((Finset.univ : Finset (Fin 9)).powersetCard 2).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private lemma kneser92_indep_star_or_le_three (I : Finset Kneser92Vertex)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ Kneser92.Adj u v) :
    (∃ c : Fin 9, ∀ u ∈ I, c ∈ u.1) ∨ I.card ≤ 3 := by
  by_cases h1 : I.card ≤ 1
  · exact Or.inr (by omega)
  · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    have hnd : ¬ Disjoint u.1 v.1 := hI u hu v hv
    obtain ⟨a, hau, hav⟩ := Finset.not_disjoint_iff.mp hnd
    by_cases hstar : ∀ w ∈ I, a ∈ w.1
    · exact Or.inl ⟨a, hstar⟩
    · right
      push Not at hstar
      obtain ⟨w, hw, haw⟩ := hstar
      obtain ⟨b, hbu, hba⟩ : ∃ b ∈ u.1, b ≠ a := by
        have hpos : 0 < (u.1.erase a).card := by rw [Finset.card_erase_of_mem hau, u.2]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
        exact ⟨b, Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb⟩
      obtain ⟨c, hcv, hca⟩ : ∃ c ∈ v.1, c ≠ a := by
        have hpos : 0 < (v.1.erase a).card := by rw [Finset.card_erase_of_mem hav, v.2]; omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        exact ⟨c, Finset.mem_of_mem_erase hc, Finset.ne_of_mem_erase hc⟩
      have hu_eq : u.1 = {a, b} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [u.2, Finset.card_pair hba.symm]
      have hv_eq : v.1 = {a, c} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [v.2, Finset.card_pair hca.symm]
      have hbc : b ≠ c := fun hEq => huv (Subtype.ext (by rw [hu_eq, hv_eq, hEq]))
      have hbw : b ∈ w.1 := by
        obtain ⟨x, hxu, hxw⟩ := Finset.not_disjoint_iff.mp (hI u hu w hw)
        rw [hu_eq, Finset.mem_insert, Finset.mem_singleton] at hxu
        rcases hxu with rfl | rfl
        · exact False.elim (haw hxw)
        · exact hxw
      have hcw : c ∈ w.1 := by
        obtain ⟨x, hxv, hxw⟩ := Finset.not_disjoint_iff.mp (hI v hv w hw)
        rw [hv_eq, Finset.mem_insert, Finset.mem_singleton] at hxv
        rcases hxv with rfl | rfl
        · exact False.elim (haw hxw)
        · exact hxw
      have hw_eq : w.1 = {b, c} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [w.2, Finset.card_pair hbc]
      have hsub3 : I ⊆ {u, v, w} := by
        intro z hz
        obtain ⟨x1, hx1u, hx1z⟩ := Finset.not_disjoint_iff.mp (hI u hu z hz)
        obtain ⟨x2, hx2v, hx2z⟩ := Finset.not_disjoint_iff.mp (hI v hv z hz)
        obtain ⟨x3, hx3w, hx3z⟩ := Finset.not_disjoint_iff.mp (hI w hw z hz)
        rw [hu_eq, Finset.mem_insert, Finset.mem_singleton] at hx1u
        rw [hv_eq, Finset.mem_insert, Finset.mem_singleton] at hx2v
        rw [hw_eq, Finset.mem_insert, Finset.mem_singleton] at hx3w
        have hpair : ∀ p q : Fin 9, p ≠ q → p ∈ z.1 → q ∈ z.1 → z.1 = {p, q} := fun p q hpq hp hq =>
          (Finset.eq_of_subset_of_card_le (fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption) (by rw [z.2, Finset.card_pair hpq])).symm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx1u with hx1a | hx1b
        · rcases hx3w with hx3b | hx3c
          · exact Or.inl (Subtype.ext ((hpair a b hba.symm (hx1a ▸ hx1z) (hx3b ▸ hx3z)).trans hu_eq.symm))
          · exact Or.inr (Or.inl (Subtype.ext ((hpair a c hca.symm (hx1a ▸ hx1z) (hx3c ▸ hx3z)).trans hv_eq.symm)))
        · rcases hx2v with hx2a | hx2c
          · exact Or.inl (Subtype.ext ((hpair a b hba.symm (hx2a ▸ hx2z) (hx1b ▸ hx1z)).trans hu_eq.symm))
          · exact Or.inr (Or.inr (Subtype.ext ((hpair b c hbc (hx1b ▸ hx1z) (hx2c ▸ hx2z)).trans hw_eq.symm)))
      calc I.card ≤ ({u, v, w} : Finset Kneser92Vertex).card := Finset.card_le_card hsub3
        _ ≤ 3 := (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

private lemma card_kneser92_star (c : Fin 9) :
    (Finset.univ.filter fun u : Kneser92Vertex => c ∈ u.1).card = 8 := by
  have hne : ∀ u : Kneser92Vertex, c ∈ u.1 → (u.1.erase c).Nonempty := fun u hc =>
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc, u.2]; omega)
  have hbij : (Finset.univ.filter fun u : Kneser92Vertex => c ∈ u.1).card =
      (Finset.univ.erase c).card := by
    refine Finset.card_bij (fun u hu => (u.1.erase c).min' (hne u (Finset.mem_filter.mp hu).2)) ?_ ?_ ?_
    · intro u hu
      have hmin := Finset.min'_mem (u.1.erase c) (hne u (Finset.mem_filter.mp hu).2)
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hmin, Finset.mem_univ _⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      have hc₁ : c ∈ u₁.1 := (Finset.mem_filter.mp hu₁).2
      have hc₂ : c ∈ u₂.1 := (Finset.mem_filter.mp hu₂).2
      have h1 : (u₁.1.erase c).card = 1 := by rw [Finset.card_erase_of_mem hc₁, u₁.2]
      have h2 : (u₂.1.erase c).card = 1 := by rw [Finset.card_erase_of_mem hc₂, u₂.2]
      obtain ⟨b₁, hb₁⟩ := Finset.card_eq_one.mp h1
      obtain ⟨b₂, hb₂⟩ := Finset.card_eq_one.mp h2
      have hm1 : (u₁.1.erase c).min' (hne u₁ hc₁) = b₁ := by simp [hb₁]
      have hm2 : (u₂.1.erase c).min' (hne u₂ hc₂) = b₂ := by simp [hb₂]
      have hbb : b₁ = b₂ := hm1.symm.trans (hEq.trans hm2)
      apply Subtype.ext
      rw [← Finset.insert_erase hc₁, ← Finset.insert_erase hc₂, hb₁, hb₂, hbb]
    · intro b hb
      have hbc : b ≠ c := Finset.ne_of_mem_erase hb
      let u : Kneser92Vertex := ⟨{c, b}, Finset.card_pair hbc.symm⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.mem_insert_self c {b}⟩, ?_⟩
      have her : u.1.erase c = {b} := by
        ext x; simp only [u, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxc, hx1 | hx2⟩
          · exact False.elim (hxc hx1)
          · exact hx2
        · rintro rfl; exact ⟨hbc, Or.inr rfl⟩
      simp [her]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]

/-- **Exact `KG(9, 2)` Bipartite-Cover Wall (`α_bip(KG(9, 2)) = 15`, `15 / 36 = 5 / 12 < 3 / 7`):**
Any 2-fold 9-coloring (`G → KG(9, 2)`) is strictly capped at bipartite cover fraction `5 / 12`,
explaining why surpassing `5 / 12` requires moving from `KG(9, 2)` to `H_{7,3}` (`3 / 7 > 5 / 12`). -/
theorem maxBipartiteInduced_kneser92_eq_15 :
    maxBipartiteInduced Kneser92 = 15 ∧ (15 : ℝ) / (Fintype.card Kneser92Vertex : ℝ) = 5 / 12 ∧
    (5 / 12 : ℝ) < 3 / 7 := by
  have hle : maxBipartiteInduced Kneser92 ≤ 15 := by
    refine Finset.sup_le fun S hS => ?_
    rcases (Finset.mem_filter.mp hS).2 with ⟨col, hcol⟩
    let I₀ : Finset Kneser92Vertex := S.filter fun u => col u = false
    let I₁ : Finset Kneser92Vertex := S.filter fun u => col u = true
    have hI₀ : ∀ u ∈ I₀, ∀ v ∈ I₀, ¬ Kneser92.Adj u v := fun u hu v hv hadj =>
      hcol u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    have hI₁ : ∀ u ∈ I₁, ∀ v ∈ I₁, ¬ Kneser92.Adj u v := fun u hu v hv hadj =>
      hcol u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    have hS_eq : S = I₀ ∪ I₁ := by
      ext u; simp only [I₀, I₁, Finset.mem_union, Finset.mem_filter]
      cases col u <;> simp
    have hstar_le : ∀ (c : Fin 9) (I : Finset Kneser92Vertex), (∀ u ∈ I, c ∈ u.1) → I.card ≤ 8 := fun c I h => by
      calc I.card ≤ (Finset.univ.filter fun u : Kneser92Vertex => c ∈ u.1).card :=
            Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, h u hu⟩
        _ = 8 := card_kneser92_star c
    rcases kneser92_indep_star_or_le_three I₀ hI₀ with ⟨a, ha⟩ | h03 <;>
    rcases kneser92_indep_star_or_le_three I₁ hI₁ with ⟨b, hb⟩ | h13
    · by_cases hab : a = b
      · subst hab
        have hsub : S ⊆ Finset.univ.filter fun u : Kneser92Vertex => a ∈ u.1 := fun u hu => by
          rw [hS_eq, Finset.mem_union] at hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.elim (ha u) (hb u)⟩
        exact (Finset.card_le_card hsub).trans (by rw [card_kneser92_star a]; omega)
      · let Sa := Finset.univ.filter fun u : Kneser92Vertex => a ∈ u.1
        let Sb := Finset.univ.filter fun u : Kneser92Vertex => b ∈ u.1
        have hsub : S ⊆ Sa ∪ Sb := fun u hu => by
          rw [hS_eq, Finset.mem_union] at hu
          exact hu.elim
            (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ha u h⟩))
            (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hb u h⟩))
        have hinter_ne : (Sa ∩ Sb).Nonempty :=
          ⟨⟨{a, b}, Finset.card_pair hab⟩, Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩⟩
        have hcard_u : (Sa ∪ Sb).card + (Sa ∩ Sb).card = Sa.card + Sb.card :=
          Finset.card_union_add_card_inter Sa Sb
        have hcard_a : Sa.card = 8 := card_kneser92_star a
        have hcard_b : Sb.card = 8 := card_kneser92_star b
        have hpos : 1 ≤ (Sa ∩ Sb).card := Finset.card_pos.mpr hinter_ne
        have hleS := Finset.card_le_card hsub
        omega
    · have h0 := hstar_le a I₀ ha
      have hu := Finset.card_union_le I₀ I₁
      rw [hS_eq]; omega
    · have h1 := hstar_le b I₁ hb
      have hu := Finset.card_union_le I₀ I₁
      rw [hS_eq]; omega
    · have hu := Finset.card_union_le I₀ I₁
      rw [hS_eq]; omega
  have hge : 15 ≤ maxBipartiteInduced Kneser92 := by
    let S0 := Finset.univ.filter fun u : Kneser92Vertex => (0 : Fin 9) ∈ u.1
    let S1 := Finset.univ.filter fun u : Kneser92Vertex => (1 : Fin 9) ∈ u.1
    have hbip : IsBipartiteSubset Kneser92 (S0 ∪ S1) := by
      refine ⟨fun u => decide ((0 : Fin 9) ∈ u.1), fun u hu v hv hadj heq => ?_⟩
      by_cases hu0 : (0 : Fin 9) ∈ u.1
      · have hv0 : (0 : Fin 9) ∈ v.1 := decide_eq_true_eq.mp (by simpa [hu0] using heq.symm)
        exact Finset.disjoint_left.mp hadj hu0 hv0
      · have hv0 : (0 : Fin 9) ∉ v.1 := fun hv0 => hu0 (decide_eq_true_eq.mp (by simpa [hv0] using heq))
        have hu1 : (1 : Fin 9) ∈ u.1 :=
          (Finset.mem_filter.mp ((Finset.mem_union.mp hu).resolve_left fun h => hu0 (Finset.mem_filter.mp h).2)).2
        have hv1 : (1 : Fin 9) ∈ v.1 :=
          (Finset.mem_filter.mp ((Finset.mem_union.mp hv).resolve_left fun h => hv0 (Finset.mem_filter.mp h).2)).2
        exact Finset.disjoint_left.mp hadj hu1 hv1
    have hinter : S0 ∩ S1 = {⟨{0, 1}, by decide⟩} := by
      ext u
      simp only [S0, S1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1⟩
        apply Subtype.ext
        exact (Finset.eq_of_subset_of_card_le (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption) (by rw [u.2]; decide)).symm
      · rintro rfl; exact ⟨by decide, by decide⟩
    have hcard : (S0 ∪ S1).card = 15 := by
      have hu := Finset.card_union_add_card_inter S0 S1
      rw [card_kneser92_star 0, card_kneser92_star 1, hinter, Finset.card_singleton] at hu
      omega
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hbip⟩)
  refine ⟨by omega, ?_, by norm_num⟩
  rw [card_Kneser92Vertex]; norm_num

end TargetGraphH73

/-! ## Section 2: Closed-Form `(3:2)` Integer-Weight Union-Bound Star Extension (`extend_star_threeFoldSevenBipartite`) -/

section StarExtensionH73

/-- Color projection of a shade set `F ⊆ Fin 7 × Bool`. -/
def colorsOf (F : Finset (Fin 7 × Bool)) : Finset (Fin 7) :=
  F.image Prod.fst

/-- Full colors in `F`: colors `c ∈ Fin 7` having BOTH `(c, false)` and `(c, true)` in `F`. -/
def fullColors (F : Finset (Fin 7 × Bool)) : Finset (Fin 7) :=
  Finset.univ.filter fun c => (c, false) ∈ F ∧ (c, true) ∈ F

/-- Half colors in `F`: colors `c ∈ Fin 7` having EXACTLY ONE shade in `F`. -/
def halfColors (F : Finset (Fin 7 × Bool)) : Finset (Fin 7) :=
  Finset.univ.filter fun c => ((c, false) ∈ F ∧ (c, true) ∉ F) ∨ ((c, false) ∉ F ∧ (c, true) ∈ F)

/-- Half shades in `F`: shades `(c, b) ∈ F` whose color `c` lies in `halfColors F`. -/
def halfShades (F : Finset (Fin 7 × Bool)) : Finset (Fin 7 × Bool) :=
  F.filter fun p => p.1 ∈ halfColors F

lemma disjoint_fullColors_halfColors (F : Finset (Fin 7 × Bool)) :
    Disjoint (fullColors F) (halfColors F) := by
  refine Finset.disjoint_left.mpr fun c hf hh => ?_
  rcases (Finset.mem_filter.mp hf).2 with ⟨h0, h1⟩
  rcases (Finset.mem_filter.mp hh).2 with ⟨_, h1n⟩ | ⟨h0n, _⟩
  · exact h1n h1
  · exact h0n h0

lemma fullColors_union_halfColors (F : Finset (Fin 7 × Bool)) :
    fullColors F ∪ halfColors F = colorsOf F := by
  ext c
  simp only [fullColors, halfColors, colorsOf, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image, Prod.exists, Bool.exists_bool]
  constructor
  · rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩)
    · exact ⟨c, Or.inl ⟨h0, rfl⟩⟩
    · exact ⟨c, Or.inl ⟨h0, rfl⟩⟩
    · exact ⟨c, Or.inr ⟨h1, rfl⟩⟩
  · rintro ⟨a, ⟨h0, rfl⟩ | ⟨h1, rfl⟩⟩
    · by_cases h1 : (a, true) ∈ F
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (Or.inl ⟨h0, h1⟩)
    · by_cases h0 : (a, false) ∈ F
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (Or.inr ⟨h0, h1⟩)

lemma card_colorsOf_eq (F : Finset (Fin 7 × Bool)) :
    (colorsOf F).card = (fullColors F).card + (halfColors F).card := by
  rw [← fullColors_union_halfColors, Finset.card_union_of_disjoint (disjoint_fullColors_halfColors F)]

lemma card_eq_two_mul_fullColors_add_halfColors (F : Finset (Fin 7 × Bool)) :
    F.card = 2 * (fullColors F).card + (halfColors F).card := by
  let F₂ := F.filter fun p => p.1 ∈ fullColors F
  have hpart : F₂ ∪ halfShades F = F := by
    ext ⟨c, b⟩
    simp only [F₂, halfShades, fullColors, halfColors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      cases b with
      | false =>
        by_cases ht : (c, true) ∈ F
        · exact Or.inl ⟨h, h, ht⟩
        · exact Or.inr ⟨h, Or.inl ⟨h, ht⟩⟩
      | true =>
        by_cases hf : (c, false) ∈ F
        · exact Or.inl ⟨h, hf, h⟩
        · exact Or.inr ⟨h, Or.inr ⟨hf, h⟩⟩
  have hdisj : Disjoint F₂ (halfShades F) :=
    Finset.disjoint_left.mpr fun p h1 h2 =>
      Finset.disjoint_left.mp (disjoint_fullColors_halfColors F)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hF₂_eq : F₂ = (fullColors F) ×ˢ (Finset.univ : Finset Bool) := by
    ext ⟨c, b⟩
    simp only [F₂, fullColors, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨_, h0, h1⟩; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩; cases b <;> exact ⟨by assumption, h0, h1⟩
  have hF₂_card : F₂.card = 2 * (fullColors F).card := by
    rw [hF₂_eq, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hF₁_card : (halfShades F).card = (halfColors F).card := by
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_
    · intro ⟨c₁, b₁⟩ h1 ⟨c₂, b₂⟩ h2 hEq
      dsimp only at hEq; subst hEq
      rcases Finset.mem_filter.mp h1 with ⟨hm1, hh1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hm2, _⟩
      rcases (Finset.mem_filter.mp hh1).2 with ⟨_, hnt⟩ | ⟨hnf, _⟩
      · cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hnt hm1) | exact False.elim (hnt hm2)
      · cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hnf hm1) | exact False.elim (hnf hm2)
    · intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hf, _⟩ | ⟨_, ht⟩
      · exact ⟨(c, false), Finset.mem_filter.mpr ⟨hf, hc⟩, rfl⟩
      · exact ⟨(c, true), Finset.mem_filter.mpr ⟨ht, hc⟩, rfl⟩
  conv_lhs => rw [← hpart]
  rw [Finset.card_union_of_disjoint hdisj, hF₂_card, hF₁_card]

lemma injOn_fst_halfShades (F : Finset (Fin 7 × Bool)) :
    Set.InjOn Prod.fst (halfShades F : Set (Fin 7 × Bool)) := by
  rintro ⟨c₁, b₁⟩ h1 ⟨c₂, b₂⟩ h2 hEq
  dsimp only at hEq; subst hEq
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp h1) with ⟨hm1, hh1⟩
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp h2) with ⟨hm2, _⟩
  rcases (Finset.mem_filter.mp hh1).2 with ⟨_, hnt⟩ | ⟨hnf, _⟩
  · cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hnt hm1) | exact False.elim (hnt hm2)
  · cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hnf hm1) | exact False.elim (hnf hm2)

lemma card_halfShades_eq (F : Finset (Fin 7 × Bool)) :
    (halfShades F).card = (halfColors F).card := by
  have himg : (halfShades F).image Prod.fst = halfColors F := by
    ext c
    simp only [halfShades, Finset.mem_image, Finset.mem_filter, Prod.exists, Bool.exists_bool]
    constructor
    · rintro ⟨a, ⟨⟨_, ha⟩, rfl⟩ | ⟨⟨_, ha⟩, rfl⟩⟩ <;> exact ha
    · intro hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hf, _⟩ | ⟨_, ht⟩
      · exact ⟨c, Or.inl ⟨⟨hf, hc⟩, rfl⟩⟩
      · exact ⟨c, Or.inr ⟨⟨ht, hc⟩, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injOn (injOn_fst_halfShades F)]

lemma exists_h73_subset_iff (F : Finset (Fin 7 × Bool)) :
    (∃ u : H73Vertex, u.1 ⊆ F) ↔ 3 ≤ (colorsOf F).card := by
  constructor
  · rintro ⟨u, hu⟩
    calc 3 = (u.1.image Prod.fst).card := u.2.2.symm
      _ ≤ (colorsOf F).card := Finset.card_le_card (Finset.image_subset_image hu)
  · intro h3
    obtain ⟨C, hCF, hC3⟩ := Finset.exists_subset_card_eq h3
    let pick (c : Fin 7) : Fin 7 × Bool := if (c, false) ∈ F then (c, false) else (c, true)
    have hpick_fst : ∀ c : Fin 7, (pick c).1 = c := fun c => by dsimp only [pick]; split_ifs <;> rfl
    have hpick_inj : Function.Injective pick := fun a b h => by
      have := congrArg Prod.fst h; simpa [hpick_fst] using this
    let s : Finset (Fin 7 × Bool) := C.image pick
    have hs_sub : s ⊆ F := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨c, hcC, rfl⟩
      rcases Finset.mem_image.mp (hCF hcC) with ⟨⟨a, b⟩, hab, hfst⟩
      dsimp only at hfst; subst hfst
      dsimp only [pick]
      split_ifs with h0
      · exact h0
      · cases b with
        | false => exact False.elim (h0 hab)
        | true => exact hab
    have hs_card : s.card = 3 := by rw [Finset.card_image_of_injective _ hpick_inj, hC3]
    have hs_fst : s.image Prod.fst = C := by
      ext c; simp only [s, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [hpick_fst]
      · intro hc; exact ⟨pick c, ⟨c, hc, rfl⟩, hpick_fst c⟩
    exact ⟨⟨s, hs_card, by rw [hs_fst, hC3]⟩, hs_sub⟩

/-- Greedy existence: any shade set `F ⊆ Fin 7 × Bool` of size `≥ 5` spans `≥ 3` distinct colors,
hence contains a valid `H_{7,3}` vertex! -/
lemma exists_h73_of_card_ge_five {F : Finset (Fin 7 × Bool)} (h5 : 5 ≤ F.card) :
    ∃ u : H73Vertex, u.1 ⊆ F := by
  rw [exists_h73_subset_iff]
  have h1 := card_colorsOf_eq F
  have h2 := card_eq_two_mul_fullColors_add_halfColors F
  omega

/-- Exact color-survival identity after removing a valid `H_{7,3}` vertex `s` from `F`:
every full color retains at least one shade, while a half color is lost iff `s` hits its unique
half shade. -/
lemma colorsOf_sdiff_h73 (F : Finset (Fin 7 × Bool)) (s : H73Vertex) :
    colorsOf (F \ s.1) = colorsOf F \ (s.1 ∩ halfShades F).image Prod.fst := by
  ext c
  simp only [colorsOf, Finset.mem_sdiff, Finset.mem_image, Finset.mem_inter, Prod.exists, Bool.exists_bool]
  constructor
  · rintro ⟨a, ⟨⟨hF, hns⟩, rfl⟩ | ⟨⟨hF, hns⟩, rfl⟩⟩
    · refine ⟨⟨a, Or.inl ⟨hF, rfl⟩⟩, ?_⟩
      rintro ⟨x, ⟨⟨hxs, hxh⟩, rfl⟩ | ⟨⟨hxs, hxh⟩, rfl⟩⟩
      · exact hns hxs
      · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hxh).2).2 with ⟨_, hnt⟩ | ⟨hnf, _⟩
        · exact hnt (Finset.mem_filter.mp hxh).1
        · exact hnf hF
    · refine ⟨⟨a, Or.inr ⟨hF, rfl⟩⟩, ?_⟩
      rintro ⟨x, ⟨⟨hxs, hxh⟩, rfl⟩ | ⟨⟨hxs, hxh⟩, rfl⟩⟩
      · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hxh).2).2 with ⟨_, hnt⟩ | ⟨hnf, _⟩
        · exact hnt hF
        · exact hnf (Finset.mem_filter.mp hxh).1
      · exact hns hxs
  · rintro ⟨⟨a, ⟨h0, rfl⟩ | ⟨h1, rfl⟩⟩, hnot⟩
    · by_cases h1 : (a, true) ∈ F
      · by_cases hs0 : (a, false) ∈ s.1
        · have hs1 : (a, true) ∉ s.1 := fun ht => s.not_both_shades a ⟨hs0, ht⟩
          exact ⟨a, Or.inr ⟨⟨h1, hs1⟩, rfl⟩⟩
        · exact ⟨a, Or.inl ⟨⟨h0, hs0⟩, rfl⟩⟩
      · have hs0 : (a, false) ∉ s.1 := fun hs0 => hnot ⟨a, Or.inl ⟨⟨hs0, Finset.mem_filter.mpr
          ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inl ⟨h0, h1⟩⟩⟩⟩, rfl⟩⟩
        exact ⟨a, Or.inl ⟨⟨h0, hs0⟩, rfl⟩⟩
    · by_cases h0 : (a, false) ∈ F
      · by_cases hs0 : (a, false) ∈ s.1
        · have hs1 : (a, true) ∉ s.1 := fun ht => s.not_both_shades a ⟨hs0, ht⟩
          exact ⟨a, Or.inr ⟨⟨h1, hs1⟩, rfl⟩⟩
        · exact ⟨a, Or.inl ⟨⟨h0, hs0⟩, rfl⟩⟩
      · have hs1 : (a, true) ∉ s.1 := fun hs1 => hnot ⟨a, Or.inr ⟨⟨hs1, Finset.mem_filter.mpr
          ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inr ⟨h0, h1⟩⟩⟩⟩, rfl⟩⟩
        exact ⟨a, Or.inr ⟨⟨h1, hs1⟩, rfl⟩⟩

/-- Exact leaf extension criterion: `s : H73Vertex` leaves a valid `H_{7,3}` choice inside `F \ s.1`
iff `(s.1 ∩ halfShades F).card + 3 ≤ (colorsOf F).card`. -/
lemma exists_h73_sdiff_iff (F : Finset (Fin 7 × Bool)) (s : H73Vertex) :
    (∃ t : H73Vertex, t.1 ⊆ F \ s.1) ↔ (s.1 ∩ halfShades F).card + 3 ≤ (colorsOf F).card := by
  rw [exists_h73_subset_iff, colorsOf_sdiff_h73]
  have hsub : (s.1 ∩ halfShades F).image Prod.fst ⊆ colorsOf F := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
    exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).1, rfl⟩
  have hcard_img : ((s.1 ∩ halfShades F).image Prod.fst).card = (s.1 ∩ halfShades F).card :=
    Finset.card_image_of_injOn (s.injOn_fst.mono (by intro p hp; exact (Finset.mem_inter.mp hp).1))
  rw [Finset.card_sdiff_of_subset hsub, hcard_img]
  have hle : (s.1 ∩ halfShades F).card ≤ (colorsOf F).card := hcard_img ▸ Finset.card_le_card hsub
  omega

/-- **Exact Leaf Constraint Classification (`F.card ≥ 5`):**
Every leaf with `≥ 5` available shades imposes either:
- no constraint (trivial),
- **Type A:** forbids a single shade `h ∈ Fin 7 × Bool`,
- **Type B:** forbids `2 ≤ (s.1 ∩ H).card` for some `H` with `H.card ≤ 3` and `InjOn Prod.fst H`, or
- **Type C:** forbids `3 ≤ (s.1 ∩ H).card` for some `H` with `H.card ≤ 5` and `InjOn Prod.fst H`. -/
lemma leaf_constraint_classify {F : Finset (Fin 7 × Bool)} (h5 : 5 ≤ F.card) :
    (∀ s : H73Vertex, ∃ t : H73Vertex, t.1 ⊆ F \ s.1) ∨
    (∃ h : Fin 7 × Bool, ∀ s : H73Vertex, h ∉ s.1 → ∃ t : H73Vertex, t.1 ⊆ F \ s.1) ∨
    (∃ H : Finset (Fin 7 × Bool), H.card ≤ 3 ∧ Set.InjOn Prod.fst (H : Set (Fin 7 × Bool)) ∧
      ∀ s : H73Vertex, (s.1 ∩ H).card < 2 → ∃ t : H73Vertex, t.1 ⊆ F \ s.1) ∨
    (∃ H : Finset (Fin 7 × Bool), H.card ≤ 5 ∧ Set.InjOn Prod.fst (H : Set (Fin 7 × Bool)) ∧
      ∀ s : H73Vertex, (s.1 ∩ H).card < 3 → ∃ t : H73Vertex, t.1 ⊆ F \ s.1) := by
  have hc := card_colorsOf_eq F
  have hF := card_eq_two_mul_fullColors_add_halfColors F
  have hH := card_halfShades_eq F
  by_cases hge6 : 6 ≤ (colorsOf F).card
  · left; intro s; rw [exists_h73_sdiff_iff]
    have hs : (s.1 ∩ halfShades F).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (by rw [s.2.1])
    omega
  · by_cases hc1_0 : (halfColors F).card = 0
    · left; intro s; rw [exists_h73_sdiff_iff]
      have hs : (s.1 ∩ halfShades F).card = 0 := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := s.1) (s₂ := halfShades F))
        omega
      omega
    · have hcol_cases : (colorsOf F).card = 3 ∨ (colorsOf F).card = 4 ∨ (colorsOf F).card = 5 := by omega
      rcases hcol_cases with h3 | h4 | h5c
      · right; left
        have hh1 : (halfShades F).card = 1 := by omega
        obtain ⟨h, hh_eq⟩ := Finset.card_eq_one.mp hh1
        refine ⟨h, fun s hns => ?_⟩
        rw [exists_h73_sdiff_iff, hh_eq]
        have hemp : s.1 ∩ {h} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hxs, rfl⟩; exact hns hxs
        rw [hemp, Finset.card_empty, h3]
      · right; right; left
        refine ⟨halfShades F, by omega, injOn_fst_halfShades F, fun s hlt => ?_⟩
        rw [exists_h73_sdiff_iff, h4]; omega
      · right; right; right
        refine ⟨halfShades F, by omega, injOn_fst_halfShades F, fun s hlt => ?_⟩
        rw [exists_h73_sdiff_iff, h5c]; omega

/-! ### Closed-Form `(3:2)` Integer-Weight Sums & Pure-Kernel Certificate Over All 12 Profiles -/

/-- Valid `H_{7,3}` vertices contained in `F`. -/
def h73Choices (F : Finset (Fin 7 × Bool)) : Finset H73Vertex :=
  Finset.univ.filter fun s : H73Vertex => s.1 ⊆ F

/-- `(3:2)` integer weight `3^{|C(s) ∩ V₂|} * 2^{|C(s) ∩ V₁|}` on `H_{7,3}` vertices. -/
def h73Weight (F : Finset (Fin 7 × Bool)) (s : H73Vertex) : ℕ :=
  3 ^ (s.1.image Prod.fst ∩ fullColors F).card * 2 ^ (s.1.image Prod.fst ∩ halfColors F).card

/-- Closed-form total `(3:2)` weight `∑_{s ∈ h73Choices F} h73Weight F s` for `(v₂, v₁)`. -/
def wTot (v₂ v₁ : ℕ) : ℕ :=
  ∑ s₂ ∈ Finset.range 4, v₂.choose s₂ * v₁.choose (3 - s₂) * 6 ^ s₂ * 2 ^ (3 - s₂)

/-- Closed-form killed weight for Type-C (`|s ∩ H'| = 3`) with `(a, b) = (|H' ∩ V₂|, |H' ∩ V₁|)`. -/
def wKillC (a b : ℕ) : ℕ :=
  ∑ t₂ ∈ Finset.range 4, a.choose t₂ * b.choose (3 - t₂) * 3 ^ t₂ * 2 ^ (3 - t₂)

/-- Closed-form killed weight for exact `|s ∩ H'| = 2`. -/
def wKill2 (v₂ v₁ a b : ℕ) : ℕ :=
  ∑ t₂ ∈ Finset.range 3,
    a.choose t₂ * b.choose (2 - t₂) * 3 ^ t₂ * 2 ^ (2 - t₂) *
      (3 * (a - t₂) + 6 * (v₂ - a) + 2 * (v₁ - b))

/-- Closed-form killed weight for Type-B (`2 ≤ |s ∩ H'|`). -/
def wKillB (v₂ v₁ a b : ℕ) : ℕ :=
  wKill2 v₂ v₁ a b + wKillC a b

/-- **Pure-Kernel Certificate Across All 12 Minimal Profiles (`m ∈ {0, 1, 2}`):**
For every `(v₂, v₁)` with `2 * v₂ + v₁ = 8 - m` and `v₂ + v₁ ≤ 7`, and every `(a, b)` with
`a ≤ v₂`, `b ≤ v₁`:
- Type B (`a + b ≤ 3`): `(3 - m) * wKillB v₂ v₁ a b < wTot v₂ v₁`;
- Type C (`a + b ≤ 5`): `(3 - m) * wKillC a b < wTot v₂ v₁`. -/
theorem cert_star_weight_bounds :
    ∀ (m : Fin 3) (v₂ v₁ a b : Fin 8),
      2 * v₂.1 + v₁.1 = 8 - m.1 → v₂.1 + v₁.1 ≤ 7 →
      a.1 ≤ v₂.1 → b.1 ≤ v₁.1 →
      (a.1 + b.1 ≤ 3 → (3 - m.1) * wKillB v₂.1 v₁.1 a.1 b.1 < wTot v₂.1 v₁.1) ∧
      (a.1 + b.1 ≤ 5 → (3 - m.1) * wKillC a.1 b.1 < wTot v₂.1 v₁.1) := by
  decide +kernel

private lemma card_pair_powersetCard {α : Type*} [DecidableEq α] (A B : Finset α)
    (hAB : Disjoint A B) (k : ℕ) (t : ℕ) (ht : t ≤ k) :
    (((A ∪ B).powersetCard k).filter fun C => (C ∩ A).card = t).card =
      A.card.choose t * B.card.choose (k - t) := by
  have hbij : (((A ∪ B).powersetCard k).filter fun C => (C ∩ A).card = t).card =
      ((A.powersetCard t) ×ˢ (B.powersetCard (k - t))).card := by
    refine Finset.card_bij (fun C _ => (C ∩ A, C ∩ B)) ?_ ?_ ?_
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCk, hCA⟩
      rcases Finset.mem_powersetCard.mp hCk with ⟨hCsub, hCcard⟩
      have hdisjC : Disjoint (C ∩ A) (C ∩ B) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          Finset.disjoint_left.mp hAB (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hun : (C ∩ A) ∪ (C ∩ B) = C := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hCsub]
      have hCB : (C ∩ B).card = k - t := by
        have hsum := Finset.card_union_of_disjoint hdisjC
        rw [hun, hCcard, hCA] at hsum; omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hCA⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hCB⟩⟩
    · intro C₁ h1 C₂ h2 hEq
      have h1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
      have h2sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1
      have hA : C₁ ∩ A = C₂ ∩ A := congrArg Prod.fst hEq
      have hB : C₁ ∩ B = C₂ ∩ B := congrArg Prod.snd hEq
      calc C₁ = (C₁ ∩ A) ∪ (C₁ ∩ B) := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr h1sub]
        _ = (C₂ ∩ A) ∪ (C₂ ∩ B) := by rw [hA, hB]
        _ = C₂ := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr h2sub]
    · rintro ⟨X, Y⟩ hXY
      rcases Finset.mem_product.mp hXY with ⟨hX, hY⟩
      rcases Finset.mem_powersetCard.mp hX with ⟨hXA, hXc⟩
      rcases Finset.mem_powersetCard.mp hY with ⟨hYB, hYc⟩
      have hXYd : Disjoint X Y := hAB.mono hXA hYB
      have hIA : (X ∪ Y) ∩ A = X := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hz, hA⟩ => hz.resolve_right fun hY' => Finset.disjoint_left.mp hAB hA (hYB hY'),
          fun hX' => ⟨Or.inl hX', hXA hX'⟩⟩
      have hIB : (X ∪ Y) ∩ B = Y := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hz, hB⟩ => hz.resolve_left fun hX' => Finset.disjoint_left.mp hAB (hXA hX') hB,
          fun hY' => ⟨Or.inr hY', hYB hY'⟩⟩
      refine ⟨X ∪ Y, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (hXA.trans Finset.subset_union_left) (hYB.trans Finset.subset_union_right),
          by rw [Finset.card_union_of_disjoint hXYd, hXc, hYc]; omega⟩,
        by rw [hIA, hXc]⟩, Prod.ext hIA hIB⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]

private lemma card_h73Choices_fiber (F : Finset (Fin 7 × Bool)) {C : Finset (Fin 7)}
    (hCF : C ⊆ colorsOf F) (hC3 : C.card = 3) :
    ((h73Choices F).filter fun s => s.1.image Prod.fst = C).card = 2 ^ (C ∩ fullColors F).card := by
  let fib := (h73Choices F).filter fun s => s.1.image Prod.fst = C
  have hbij : fib.card = Fintype.card (↥(C ∩ fullColors F) → Bool) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s c => decide ((c.1, true) ∈ s.1.1)
        invFun := fun b =>
          let pick (c : Fin 7) : Fin 7 × Bool :=
            if h : c ∈ C ∩ fullColors F then (c, b ⟨c, h⟩)
            else if (c, false) ∈ F then (c, false) else (c, true)
          have hpf : ∀ c, (pick c).1 = c := fun c => by dsimp only [pick]; split_ifs <;> rfl
          have hpi : Function.Injective pick := fun x y h => by
            have := congrArg Prod.fst h; simpa [hpf] using this
          let s : Finset (Fin 7 × Bool) := C.image pick
          have hs_fst : s.image Prod.fst = C := by
            ext c; simp only [s, Finset.mem_image]
            exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ => by rw [← hEq, hpf]; exact ha,
              fun hc => ⟨pick c, ⟨c, hc, rfl⟩, hpf c⟩⟩
          have hs_card : s.card = 3 := by rw [Finset.card_image_of_injective _ hpi, hC3]
          have hs_sub : s ⊆ F := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨c, hcC, rfl⟩
            dsimp only [pick]
            split_ifs with hfull h0
            · have hf := (Finset.mem_filter.mp (Finset.mem_inter.mp hfull).2).2
              cases b ⟨c, hfull⟩ <;> [exact hf.1; exact hf.2]
            · exact h0
            · rcases Finset.mem_image.mp (hCF hcC) with ⟨⟨a, d⟩, had, hfst⟩
              dsimp only at hfst; subst hfst
              cases d with
              | false => exact False.elim (h0 had)
              | true => exact had
          ⟨⟨s, hs_card, by rw [hs_fst, hC3]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_sub⟩, hs_fst⟩⟩
        left_inv := fun ⟨s, hs⟩ => by
          rcases Finset.mem_filter.mp hs with ⟨hsF, hsC⟩
          have hsSub : s.1 ⊆ F := (Finset.mem_filter.mp hsF).2
          apply Subtype.ext; apply Subtype.ext
          ext ⟨c, d⟩
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨a, haC, hEq⟩
            have hac : a = c := by
              have := congrArg Prod.fst hEq
              dsimp only at this; split_ifs at this <;> exact this
            subst hac
            by_cases hfull : a ∈ C ∩ fullColors F
            · simp only [hfull, ↓reduceDIte, Prod.mk.injEq, true_and] at hEq
              subst hEq
              by_cases ht : (a, true) ∈ s.1
              · simp [ht]
              · have ha_img : a ∈ s.1.image Prod.fst := hsC.symm ▸ haC
                rcases Finset.mem_image.mp ha_img with ⟨⟨x, y⟩, hxy, hfst⟩
                dsimp only at hfst; rw [hfst] at hxy
                cases y with
                | false => simpa [ht] using hxy
                | true => exact False.elim (ht hxy)
            · simp only [hfull, ↓reduceDIte] at hEq
              have ha_img : a ∈ s.1.image Prod.fst := hsC.symm ▸ haC
              rcases Finset.mem_image.mp ha_img with ⟨⟨x, y⟩, hxy, hfst⟩
              dsimp only at hfst; rw [hfst] at hxy
              have hnf : a ∉ fullColors F := fun hf => hfull (Finset.mem_inter.mpr ⟨haC, hf⟩)
              by_cases h0 : (a, false) ∈ F
              · simp only [h0, ↓reduceIte, Prod.mk.injEq, true_and] at hEq; subst hEq
                cases y with
                | false => exact hxy
                | true =>
                  exact False.elim (hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0, hsSub hxy⟩))
              · simp only [h0, ↓reduceIte, Prod.mk.injEq, true_and] at hEq; subst hEq
                cases y with
                | false => exact False.elim (h0 (hsSub hxy))
                | true => exact hxy
          · intro hmem
            have hcC : c ∈ C := hsC ▸ Finset.mem_image.mpr ⟨(c, d), hmem, rfl⟩
            refine ⟨c, hcC, ?_⟩
            by_cases hfull : c ∈ C ∩ fullColors F
            · simp only [hfull, ↓reduceDIte, Prod.mk.injEq, true_and]
              cases d with
              | true => simp [hmem]
              | false => simp [show (c, true) ∉ s.1 from fun ht => s.not_both_shades c ⟨hmem, ht⟩]
            · simp only [hfull, ↓reduceDIte]
              have hnf : c ∉ fullColors F := fun hf => hfull (Finset.mem_inter.mpr ⟨hcC, hf⟩)
              cases d with
              | false => simp [hsSub hmem]
              | true =>
                have hn0 : (c, false) ∉ F := fun h0 => hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0, hsSub hmem⟩)
                simp [hn0]
        right_inv := fun b => by
          funext ⟨c, hc⟩
          have hiff : (c, true) ∈ C.image (fun x =>
              if h : x ∈ C ∩ fullColors F then (x, b ⟨x, h⟩)
              else if (x, false) ∈ F then (x, false) else (x, true)) ↔ b ⟨c, hc⟩ = true := by
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨a, _, hEq⟩
              have hac : a = c := by
                have := congrArg Prod.fst hEq; dsimp only at this; split_ifs at this <;> exact this
              subst hac
              simp only [hc, ↓reduceDIte, Prod.mk.injEq, true_and] at hEq
              exact hEq
            · intro hb
              exact ⟨c, (Finset.mem_inter.mp hc).1, by simp [hc, hb]⟩
          change decide ((c, true) ∈ C.image _) = b ⟨c, hc⟩
          cases hb : b ⟨c, hc⟩
          · exact decide_eq_false (mt hiff.mp (by rw [hb]; decide))
          · exact decide_eq_true (hiff.mpr hb) }
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Exact total `(3:2)` weight identity: `∑_{s ∈ h73Choices F} h73Weight F s = wTot v₂ v₁`. -/
lemma sum_h73Weight_choices (F : Finset (Fin 7 × Bool)) :
    ∑ s ∈ h73Choices F, h73Weight F s = wTot (fullColors F).card (halfColors F).card := by
  let C3 := (colorsOf F).powersetCard 3
  have hpart : ∑ s ∈ h73Choices F, h73Weight F s =
      ∑ C ∈ C3, ∑ s ∈ (h73Choices F).filter (fun s => s.1.image Prod.fst = C), h73Weight F s := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext s
      simp only [Finset.mem_biUnion, Finset.mem_filter, C3, Finset.mem_powersetCard, h73Choices,
        Finset.mem_univ, true_and]
      constructor
      · intro hs
        exact ⟨s.1.image Prod.fst, ⟨Finset.image_subset_image hs, s.2.2⟩, hs, rfl⟩
      · rintro ⟨_, _, hs, _⟩; exact hs
    · intro C₁ _ C₂ _ hne
      exact Finset.disjoint_left.mpr fun s h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib : ∀ C ∈ C3,
      ∑ s ∈ (h73Choices F).filter (fun s => s.1.image Prod.fst = C), h73Weight F s =
      6 ^ (C ∩ fullColors F).card * 2 ^ (3 - (C ∩ fullColors F).card) := by
    intro C hC
    rcases Finset.mem_powersetCard.mp hC with ⟨hCF, hC3⟩
    have hconst : ∀ s ∈ (h73Choices F).filter (fun s => s.1.image Prod.fst = C),
        h73Weight F s = 3 ^ (C ∩ fullColors F).card * 2 ^ (3 - (C ∩ fullColors F).card) := by
      intro s hs
      have hEq := (Finset.mem_filter.mp hs).2
      unfold h73Weight
      rw [hEq]
      have hdisj : Disjoint (C ∩ fullColors F) (C ∩ halfColors F) :=
        (disjoint_fullColors_halfColors F).mono Finset.inter_subset_right Finset.inter_subset_right
      have hun : (C ∩ fullColors F) ∪ (C ∩ halfColors F) = C := by
        rw [← Finset.inter_union_distrib_left, fullColors_union_halfColors, Finset.inter_eq_left.mpr hCF]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hun, hC3] at hsum
      rw [show (C ∩ halfColors F).card = 3 - (C ∩ fullColors F).card by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      card_h73Choices_fiber F hCF hC3]
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hpart, Finset.sum_congr rfl hfib]
  have hgroup : ∑ C ∈ C3, 6 ^ (C ∩ fullColors F).card * 2 ^ (3 - (C ∩ fullColors F).card) =
      ∑ s₂ ∈ Finset.range 4, ∑ C ∈ C3.filter (fun C => (C ∩ fullColors F).card = s₂),
        6 ^ (C ∩ fullColors F).card * 2 ^ (3 - (C ∩ fullColors F).card) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext C
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hC
        have hle : (C ∩ fullColors F).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (by rw [(Finset.mem_powersetCard.mp hC).2])
        exact ⟨(C ∩ fullColors F).card, by omega, hC, rfl⟩
      · rintro ⟨_, _, hC, _⟩; exact hC
    · intro a _ b _ hne
      exact Finset.disjoint_left.mpr fun C h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hgroup]
  unfold wTot
  refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
  have hs₂_le : s₂ ≤ 3 := by have := Finset.mem_range.mp hs₂; omega
  have hcon : ∀ C ∈ C3.filter (fun C => (C ∩ fullColors F).card = s₂),
      6 ^ (C ∩ fullColors F).card * 2 ^ (3 - (C ∩ fullColors F).card) = 6 ^ s₂ * 2 ^ (3 - s₂) :=
    fun C hC => by rw [(Finset.mem_filter.mp hC).2]
  rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
  have hcard : (C3.filter fun C => (C ∩ fullColors F).card = s₂).card =
      (fullColors F).card.choose s₂ * (halfColors F).card.choose (3 - s₂) := by
    dsimp only [C3]
    rw [← fullColors_union_halfColors]
    exact card_pair_powersetCard (fullColors F) (halfColors F) (disjoint_fullColors_halfColors F) 3 s₂ hs₂_le
  rw [hcard]; ring

/-- Exact killed weight for Type-C (`|s ∩ H| = 3`, i.e., `s ⊆ H ∩ F`). -/
lemma sum_h73Weight_killedC (F H : Finset (Fin 7 × Bool))
    (hH_inj : Set.InjOn Prod.fst (H : Set (Fin 7 × Bool))) :
    let H' := H ∩ F
    let A₂ := H'.image Prod.fst ∩ fullColors F
    let A₁ := H'.image Prod.fst ∩ halfColors F
    ∑ s ∈ (h73Choices F).filter (fun s => 3 ≤ (s.1 ∩ H).card), h73Weight F s =
      wKillC A₂.card A₁.card := by
  intro H' A₂ A₁
  have hH'_inj : Set.InjOn Prod.fst (H' : Set (Fin 7 × Bool)) :=
    hH_inj.mono (by intro p hp; exact (Finset.mem_inter.mp hp).1)
  have hA_disj : Disjoint A₂ A₁ :=
    (disjoint_fullColors_halfColors F).mono Finset.inter_subset_right Finset.inter_subset_right
  have hA_un : A₂ ∪ A₁ = H'.image Prod.fst := by
    rw [← Finset.inter_union_distrib_left, fullColors_union_halfColors, Finset.inter_eq_left.mpr]
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
    exact Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp hp).2, rfl⟩
  have hset_eq : (h73Choices F).filter (fun s => 3 ≤ (s.1 ∩ H).card) =
      Finset.univ.filter (fun s : H73Vertex => s.1 ⊆ H') := by
    ext s
    simp only [h73Choices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hsF, h3⟩
      have heq : s.1 ∩ H = s.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s.2.1]; exact h3)
      intro p hp
      have hpH : p ∈ H := (Finset.mem_inter.mp (heq.symm ▸ hp)).2
      exact Finset.mem_inter.mpr ⟨hpH, hsF hp⟩
    · intro hsH'
      have hsF : s.1 ⊆ F := hsH'.trans Finset.inter_subset_right
      have hsH : s.1 ⊆ H := hsH'.trans Finset.inter_subset_left
      exact ⟨hsF, by rw [Finset.inter_eq_left.mpr hsH, s.2.1]⟩
  rw [hset_eq]
  -- Biject `{s : H73Vertex | s.1 ⊆ H'}` with `3`-subsets of `A₂ ∪ A₁ = H'.image Prod.fst`!
  have hsum_bij : ∑ s ∈ Finset.univ.filter (fun s : H73Vertex => s.1 ⊆ H'), h73Weight F s =
      ∑ T ∈ (A₂ ∪ A₁).powersetCard 3, 3 ^ (T ∩ A₂).card * 2 ^ (3 - (T ∩ A₂).card) := by
    refine Finset.sum_nbij (fun s => s.1.image Prod.fst) ?_ ?_ ?_ ?_
    · intro s hs
      have hsH' : s.1 ⊆ H' := (Finset.mem_filter.mp hs).2
      rw [hA_un]
      exact Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image hsH', s.2.2⟩
    · intro s₁ hs₁ s₂ hs₂ hEq
      dsimp only at hEq
      have h1 : s₁.1 ⊆ H' := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
      have h2 : s₂.1 ⊆ H' := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
      apply Subtype.ext; ext p
      constructor <;> intro hp
      · have : p.1 ∈ s₂.1.image Prod.fst := hEq ▸ Finset.mem_image_of_mem Prod.fst hp
        rcases Finset.mem_image.mp this with ⟨q, hq, hqf⟩
        have hqp : q = p := hH'_inj (h2 hq) (h1 hp) hqf
        rwa [← hqp]
      · have : p.1 ∈ s₁.1.image Prod.fst := hEq.symm ▸ Finset.mem_image_of_mem Prod.fst hp
        rcases Finset.mem_image.mp this with ⟨q, hq, hqf⟩
        have hqp : q = p := hH'_inj (h1 hq) (h2 hp) hqf
        rwa [← hqp]
    · intro T hT
      rcases Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT) with ⟨hTsub, hT3⟩
      rw [hA_un] at hTsub
      let sSet : Finset (Fin 7 × Bool) := H'.filter fun p => p.1 ∈ T
      have himg : sSet.image Prod.fst = T := by
        ext c; simp only [sSet, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨p, ⟨_, hpT⟩, rfl⟩; exact hpT
        · intro hcT
          rcases Finset.mem_image.mp (hTsub hcT) with ⟨p, hpH', rfl⟩
          exact ⟨p, ⟨hpH', hcT⟩, rfl⟩
      have hcard : sSet.card = 3 := by
        rw [← Finset.card_image_of_injOn (hH'_inj.mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)),
          himg, hT3]
      refine ⟨⟨sSet, hcard, by rw [himg, hT3]⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.filter_subset _ _⟩), himg⟩
    · intro s hs
      have hsH' : s.1 ⊆ H' := (Finset.mem_filter.mp hs).2
      have hsubA : s.1.image Prod.fst ⊆ A₂ ∪ A₁ := hA_un.symm ▸ Finset.image_subset_image hsH'
      have hI2 : s.1.image Prod.fst ∩ fullColors F = s.1.image Prod.fst ∩ A₂ := by
        ext c; simp only [A₂, Finset.mem_inter]
        exact ⟨fun ⟨hc, hf⟩ => ⟨hc, hA_un ▸ hsubA hc, hf⟩, fun ⟨hc, _, hf⟩ => ⟨hc, hf⟩⟩
      have hI1 : s.1.image Prod.fst ∩ halfColors F = s.1.image Prod.fst ∩ A₁ := by
        ext c; simp only [A₁, Finset.mem_inter]
        exact ⟨fun ⟨hc, hf⟩ => ⟨hc, hA_un ▸ hsubA hc, hf⟩, fun ⟨hc, _, hf⟩ => ⟨hc, hf⟩⟩
      have hdisjS : Disjoint (s.1.image Prod.fst ∩ A₂) (s.1.image Prod.fst ∩ A₁) :=
        hA_disj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hunS : (s.1.image Prod.fst ∩ A₂) ∪ (s.1.image Prod.fst ∩ A₁) = s.1.image Prod.fst := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsubA]
      have hsum := Finset.card_union_of_disjoint hdisjS
      rw [hunS, s.2.2] at hsum
      unfold h73Weight
      rw [hI2, hI1, show (s.1.image Prod.fst ∩ A₁).card = 3 - (s.1.image Prod.fst ∩ A₂).card by omega]
  rw [hsum_bij]
  have hgroup : ∑ T ∈ (A₂ ∪ A₁).powersetCard 3, 3 ^ (T ∩ A₂).card * 2 ^ (3 - (T ∩ A₂).card) =
      ∑ t₂ ∈ Finset.range 4, ∑ T ∈ ((A₂ ∪ A₁).powersetCard 3).filter (fun T => (T ∩ A₂).card = t₂),
        3 ^ (T ∩ A₂).card * 2 ^ (3 - (T ∩ A₂).card) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext T
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hT
        have hle : (T ∩ A₂).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (by rw [(Finset.mem_powersetCard.mp hT).2])
        exact ⟨(T ∩ A₂).card, by omega, hT, rfl⟩
      · rintro ⟨_, _, hT, _⟩; exact hT
    · intro a _ b _ hne
      exact Finset.disjoint_left.mpr fun T h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hgroup]; unfold wKillC
  refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
  have ht₂_le : t₂ ≤ 3 := by have := Finset.mem_range.mp ht₂; omega
  have hcon : ∀ T ∈ ((A₂ ∪ A₁).powersetCard 3).filter (fun T => (T ∩ A₂).card = t₂),
      3 ^ (T ∩ A₂).card * 2 ^ (3 - (T ∩ A₂).card) = 3 ^ t₂ * 2 ^ (3 - t₂) :=
    fun T hT => by rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul,
    card_pair_powersetCard A₂ A₁ hA_disj 3 t₂ ht₂_le]
  ring

/-- Exact killed weight for `|s ∩ H| = 2`. -/
lemma sum_h73Weight_killed2 (F H : Finset (Fin 7 × Bool))
    (hH_inj : Set.InjOn Prod.fst (H : Set (Fin 7 × Bool))) :
    let H' := H ∩ F
    let A₂ := H'.image Prod.fst ∩ fullColors F
    let A₁ := H'.image Prod.fst ∩ halfColors F
    ∑ s ∈ (h73Choices F).filter (fun s => (s.1 ∩ H).card = 2), h73Weight F s =
      wKill2 (fullColors F).card (halfColors F).card A₂.card A₁.card := by
  intro H' A₂ A₁
  have hH'_inj : Set.InjOn Prod.fst (H' : Set (Fin 7 × Bool)) :=
    hH_inj.mono (by intro p hp; exact (Finset.mem_inter.mp hp).1)
  have hA_disj : Disjoint A₂ A₁ :=
    (disjoint_fullColors_halfColors F).mono Finset.inter_subset_right Finset.inter_subset_right
  have hA_un : A₂ ∪ A₁ = H'.image Prod.fst := by
    rw [← Finset.inter_union_distrib_left, fullColors_union_halfColors, Finset.inter_eq_left.mpr]
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
    exact Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp hp).2, rfl⟩
  let S2 := (h73Choices F).filter fun s => (s.1 ∩ H).card = 2
  -- Partition `S2` by the 2-element color set `T = (s ∩ H').image Prod.fst`!
  have hpart : ∑ s ∈ S2, h73Weight F s =
      ∑ T ∈ (A₂ ∪ A₁).powersetCard 2,
        ∑ s ∈ S2.filter (fun s => (s.1 ∩ H').image Prod.fst = T), h73Weight F s := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext s
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · intro hs
        have hsF : s.1 ⊆ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        have hIH : s.1 ∩ H' = s.1 ∩ H := by
          ext p; simp only [H', Finset.mem_inter]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hsF h1⟩⟩
        have hcard : ((s.1 ∩ H').image Prod.fst).card = 2 := by
          rw [Finset.card_image_of_injOn (s.injOn_fst.mono (by intro p hp; exact (Finset.mem_inter.mp hp).1)),
            hIH, (Finset.mem_filter.mp hs).2]
        exact ⟨(s.1 ∩ H').image Prod.fst, ⟨hA_un.symm ▸ Finset.image_subset_image Finset.inter_subset_right, hcard⟩, hs, rfl⟩
      · rintro ⟨_, _, hs, _⟩; exact hs
    · intro T₁ _ T₂ _ hne
      exact Finset.disjoint_left.mpr fun s h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Evaluate the inner sum for a fixed `T ∈ (A₂ ∪ A₁).powersetCard 2`:
  have hinner : ∀ T ∈ (A₂ ∪ A₁).powersetCard 2,
      ∑ s ∈ S2.filter (fun s => (s.1 ∩ H').image Prod.fst = T), h73Weight F s =
      3 ^ (T ∩ A₂).card * 2 ^ (2 - (T ∩ A₂).card) *
        (3 * (A₂.card - (T ∩ A₂).card) + 6 * ((fullColors F).card - A₂.card) +
          2 * ((halfColors F).card - A₁.card)) := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hT2⟩
    let I_T : Finset (Fin 7 × Bool) := H'.filter fun p => p.1 ∈ T
    have hIT_img : I_T.image Prod.fst = T := by
      ext c; simp only [I_T, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hpT⟩, rfl⟩; exact hpT
      · intro hcT
        rcases Finset.mem_image.mp (hA_un ▸ hTsub hcT) with ⟨p, hpH', rfl⟩
        exact ⟨p, ⟨hpH', hcT⟩, rfl⟩
    have hIT_card : I_T.card = 2 := by
      rw [← Finset.card_image_of_injOn (hH'_inj.mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)),
        hIT_img, hT2]
    let Q_T : Finset (Fin 7 × Bool) := (F \ H').filter fun q => q.1 ∉ T
    let qWt (q : Fin 7 × Bool) : ℕ := if q.1 ∈ fullColors F then 3 else 2
    -- Biject the fiber with `Q_T` via `q ↦ insert q I_T`!
    have hvalid_ins : ∀ q ∈ Q_T, IsValidH73ShadeSet (insert q I_T) := fun q hq => by
      have hqT : q.1 ∉ T := (Finset.mem_filter.mp hq).2
      have hq_not_IT : q ∉ I_T := fun hm => hqT (Finset.mem_filter.mp hm).2
      have hcard3 : (insert q I_T).card = 3 := by rw [Finset.card_insert_of_notMem hq_not_IT, hIT_card]
      have himg3 : ((insert q I_T).image Prod.fst).card = 3 := by
        rw [Finset.image_insert, hIT_img, Finset.card_insert_of_notMem hqT, hT2]
      exact ⟨hcard3, himg3⟩
    let mkV (q : Fin 7 × Bool) : H73Vertex :=
      if h : q ∈ Q_T then ⟨insert q I_T, hvalid_ins q h⟩ else baseH73 0
    have hfib_eq : ∑ s ∈ S2.filter (fun s => (s.1 ∩ H').image Prod.fst = T), h73Weight F s =
        ∑ q ∈ Q_T, 3 ^ (T ∩ A₂).card * 2 ^ (2 - (T ∩ A₂).card) * qWt q := by
      symm
      refine Finset.sum_nbij mkV ?_ ?_ ?_ ?_
      · intro q hq
        have hmk : (mkV q).1 = insert q I_T := by simp [mkV, hq]
        rcases Finset.mem_filter.mp hq with ⟨hqFH, hqT⟩
        rcases Finset.mem_sdiff.mp hqFH with ⟨hqF, hqH'⟩
        have hqH : q ∉ H := fun h => hqH' (Finset.mem_inter.mpr ⟨h, hqF⟩)
        have hIT_subF : I_T ⊆ F := (Finset.filter_subset _ _).trans Finset.inter_subset_right
        have hIT_subH : I_T ⊆ H := (Finset.filter_subset _ _).trans Finset.inter_subset_left
        have hIT_subH' : I_T ⊆ H' := Finset.filter_subset _ _
        have hinterH : insert q I_T ∩ H = I_T := by
          ext p; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left (fun hpq => hqH (hpq ▸ h2)), fun hp => ⟨Or.inr hp, hIT_subH hp⟩⟩
        have hinterH' : insert q I_T ∩ H' = I_T := by
          ext p; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left (fun hpq => hqH' (hpq ▸ h2)), fun hp => ⟨Or.inr hp, hIT_subH' hp⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk.symm ▸ Finset.insert_subset hqF hIT_subF⟩,
            by rw [hmk, hinterH, hIT_card]⟩,
          by rw [hmk, hinterH', hIT_img]⟩
      · intro q₁ h1 q₂ h2 hEq
        have hq1m : q₁ ∈ Q_T := Finset.mem_coe.mp h1
        have hq2m : q₂ ∈ Q_T := Finset.mem_coe.mp h2
        have hEq1 : insert q₁ I_T = insert q₂ I_T := by
          have := congrArg Subtype.val hEq
          simpa [mkV, hq1m, hq2m] using this
        have hq1_not : q₁ ∉ I_T := fun hm => (Finset.mem_filter.mp hq1m).2 (Finset.mem_filter.mp hm).2
        have hmem : q₁ ∈ insert q₂ I_T := hEq1 ▸ Finset.mem_insert_self q₁ I_T
        exact (Finset.mem_insert.mp hmem).resolve_right hq1_not
      · intro s hs
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs) with ⟨hsS2, hsT⟩
        rcases Finset.mem_filter.mp hsS2 with ⟨hsF, hs2⟩
        have hsSub : s.1 ⊆ F := (Finset.mem_filter.mp hsF).2
        have hIH_eq : s.1 ∩ H' = I_T := by
          ext p; simp only [I_T, Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨hps, hpH'⟩
            exact ⟨hpH', hsT ▸ Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hps, hpH'⟩, rfl⟩⟩
          · rintro ⟨hpH', hpT⟩
            rcases Finset.mem_image.mp (hsT.symm ▸ hpT) with ⟨q, hq, hqf⟩
            have hqp : q = p := hH'_inj (Finset.mem_inter.mp hq).2 hpH' hqf
            exact ⟨hqp ▸ (Finset.mem_inter.mp hq).1, hpH'⟩
        have hdiff_card : (s.1 \ H').card = 1 := by
          have h1 := Finset.card_sdiff_add_card_inter s.1 H'
          rw [hIH_eq, hIT_card, s.2.1] at h1; omega
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hqs : q ∈ s.1 := (Finset.mem_sdiff.mp (hq_eq.symm ▸ Finset.mem_singleton_self q)).1
        have hqH' : q ∉ H' := (Finset.mem_sdiff.mp (hq_eq.symm ▸ Finset.mem_singleton_self q)).2
        have hqT : q.1 ∉ T := by
          intro hm
          rcases Finset.mem_image.mp (hsT.symm ▸ hm) with ⟨p, hp, hpf⟩
          have hpq : p = q := s.injOn_fst (Finset.mem_inter.mp hp).1 hqs hpf
          exact hqH' (hpq ▸ (Finset.mem_inter.mp hp).2)
        have hs_eq : insert q I_T = s.1 := by
          ext p; simp only [Finset.mem_insert]
          rw [← hIH_eq]
          constructor
          · rintro (hpq | hp)
            · exact hpq ▸ hqs
            · exact (Finset.mem_inter.mp hp).1
          · intro hp
            by_cases hH' : p ∈ H'
            · exact Or.inr (Finset.mem_inter.mpr ⟨hp, hH'⟩)
            · exact Or.inl (Finset.mem_singleton.mp (hq_eq ▸ Finset.mem_sdiff.mpr ⟨hp, hH'⟩))
        have hq_mem : q ∈ Q_T := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsSub hqs, hqH'⟩, hqT⟩
        refine ⟨q, Finset.mem_coe.mpr hq_mem, Subtype.ext ?_⟩
        simpa [mkV, hq_mem] using hs_eq
      · intro q hq
        have hmk : (mkV q).1 = insert q I_T := by simp [mkV, hq]
        rcases Finset.mem_filter.mp hq with ⟨hqFH, hqT⟩
        have hqF : q ∈ F := (Finset.mem_sdiff.mp hqFH).1
        have himg_eq : (mkV q).1.image Prod.fst = insert q.1 T := by
          rw [hmk, Finset.image_insert, hIT_img]
        have hT_I2 : T ∩ fullColors F = T ∩ A₂ := by
          ext c; simp only [A₂, Finset.mem_inter]
          exact ⟨fun ⟨hc, hf⟩ => ⟨hc, hA_un ▸ hTsub hc, hf⟩, fun ⟨hc, _, hf⟩ => ⟨hc, hf⟩⟩
        have hT_I1 : T ∩ halfColors F = T ∩ A₁ := by
          ext c; simp only [A₁, Finset.mem_inter]
          exact ⟨fun ⟨hc, hf⟩ => ⟨hc, hA_un ▸ hTsub hc, hf⟩, fun ⟨hc, _, hf⟩ => ⟨hc, hf⟩⟩
        have hT_sum : (T ∩ A₂).card + (T ∩ A₁).card = 2 := by
          have hd := hA_disj.mono (Finset.inter_subset_right (s₁ := T)) (Finset.inter_subset_right (s₁ := T))
          rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
            Finset.inter_eq_left.mpr hTsub, hT2]
        have hT1_eq : (T ∩ A₁).card = 2 - (T ∩ A₂).card := by omega
        unfold h73Weight qWt
        rw [himg_eq]
        by_cases hqf : q.1 ∈ fullColors F
        · have hqnh : q.1 ∉ halfColors F := Finset.disjoint_left.mp (disjoint_fullColors_halfColors F) hqf
          have h1 : insert q.1 T ∩ fullColors F = insert q.1 (T ∩ fullColors F) := by
            ext c; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h, hf⟩ => h.elim Or.inl (fun hc => Or.inr ⟨hc, hf⟩),
              fun h => h.elim (fun h1 => ⟨Or.inl h1, h1.symm ▸ hqf⟩) (fun ⟨hc, hf⟩ => ⟨Or.inr hc, hf⟩)⟩
          have h2 : insert q.1 T ∩ halfColors F = T ∩ halfColors F := by
            ext c; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hc, hh⟩ => ⟨hc.resolve_left (fun hcq => hqnh (hcq ▸ hh)), hh⟩,
              fun ⟨hc, hh⟩ => ⟨Or.inr hc, hh⟩⟩
          rw [h1, h2, Finset.card_insert_of_notMem (fun hm => hqT (Finset.mem_inter.mp hm).1),
            hT_I2, hT_I1, hT1_eq, ite_eq_left hqf, pow_succ]
          ring
        · have hqh : q.1 ∈ halfColors F := by
            have hcol : q.1 ∈ colorsOf F := Finset.mem_image.mpr ⟨q, hqF, rfl⟩
            rw [← fullColors_union_halfColors, Finset.mem_union] at hcol
            exact hcol.resolve_left hqf
          have h1 : insert q.1 T ∩ fullColors F = T ∩ fullColors F := by
            ext c; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hc, hf⟩ => ⟨hc.resolve_left (fun hcq => hqf (hcq ▸ hf)), hf⟩,
              fun ⟨hc, hf⟩ => ⟨Or.inr hc, hf⟩⟩
          have h2 : insert q.1 T ∩ halfColors F = insert q.1 (T ∩ halfColors F) := by
            ext c; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h, hh⟩ => h.elim Or.inl (fun hc => Or.inr ⟨hc, hh⟩),
              fun h => h.elim (fun h1 => ⟨Or.inl h1, h1.symm ▸ hqh⟩) (fun ⟨hc, hh⟩ => ⟨Or.inr hc, hh⟩)⟩
          rw [h1, h2, Finset.card_insert_of_notMem (fun hm => hqT (Finset.mem_inter.mp hm).1),
            hT_I2, hT_I1, hT1_eq, ite_eq_right hqf, pow_succ]
          ring
    rw [hfib_eq, ← Finset.mul_sum]
    congr 1
    -- Now compute `∑ q ∈ Q_T, qWt q = 3 * (|A₂| - |T ∩ A₂|) + 6 * (|V₂| - |A₂|) + 2 * (|V₁| - |A₁|)`!
    let Q1 := Q_T.filter fun q => q.1 ∈ A₂ \ T
    let Q2 := Q_T.filter fun q => q.1 ∈ fullColors F \ A₂
    let Q3 := Q_T.filter fun q => q.1 ∈ halfColors F \ A₁
    have hQ12 : Disjoint Q1 Q2 := Finset.disjoint_left.mpr fun q h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2).2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).1
    have hQ13 : Disjoint Q1 Q3 := Finset.disjoint_left.mpr fun q h1 h3 =>
      Finset.disjoint_left.mp (disjoint_fullColors_halfColors F)
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).1).2
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).2).1
    have hQ23 : Disjoint Q2 Q3 := Finset.disjoint_left.mpr fun q h2 h3 =>
      Finset.disjoint_left.mp (disjoint_fullColors_halfColors F)
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2).1
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).2).1
    have hQ_part : Q1 ∪ Q2 ∪ Q3 = Q_T := by
      ext q
      simp only [Q1, Q2, Q3, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hq
        rcases Finset.mem_filter.mp hq with ⟨hqFH, hqT⟩
        rcases Finset.mem_sdiff.mp hqFH with ⟨hqF, hqH'⟩
        have hqc : q.1 ∈ fullColors F ∪ halfColors F := by
          rw [fullColors_union_halfColors]; exact Finset.mem_image.mpr ⟨q, hqF, rfl⟩
        rcases Finset.mem_union.mp hqc with hqf | hqh
        · by_cases hqA : q.1 ∈ A₂
          · exact Or.inl (Or.inl ⟨hq, hqA, hqT⟩)
          · exact Or.inl (Or.inr ⟨hq, hqf, hqA⟩)
        · right
          refine ⟨hq, hqh, fun hqA1 => ?_⟩
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hqA1).1 with ⟨p, hpH', hpf⟩
          have hpF : p ∈ F := (Finset.mem_inter.mp hpH').2
          have hpq : p = q := injOn_fst_halfShades F
            (Finset.mem_filter.mpr ⟨hpF, hpf ▸ hqh⟩) (Finset.mem_filter.mpr ⟨hqF, hqh⟩) hpf
          exact hqH' (hpq ▸ hpH')
    have hQ1_card : Q1.card = A₂.card - (T ∩ A₂).card := by
      have hbij : Q1.card = (A₂ \ T).card := by
        refine Finset.card_bij (fun q _ => q.1) (fun q hq => (Finset.mem_filter.mp hq).2) ?_ ?_
        · intro ⟨c₁, b₁⟩ h1 ⟨c₂, b₂⟩ h2 hEq
          dsimp only at hEq; subst hEq
          rcases Finset.mem_filter.mp h1 with ⟨hq1, hA1⟩
          rcases Finset.mem_filter.mp h2 with ⟨hq2, _⟩
          have hn1 : (c₁, b₁) ∉ H' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq1).1).2
          have hn2 : (c₁, b₂) ∉ H' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq2).1).2
          rcases Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hA1).1).1 with ⟨⟨x, d⟩, hxH', hxf⟩
          dsimp only at hxf; subst hxf
          cases d <;> cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hn1 hxH') | exact False.elim (hn2 hxH')
        · intro c hc
          rcases Finset.mem_sdiff.mp hc with ⟨hcA2, hcT⟩
          rcases Finset.mem_inter.mp hcA2 with ⟨hcImg, hcFull⟩
          rcases Finset.mem_image.mp hcImg with ⟨⟨x, d⟩, hxH', hxf⟩
          dsimp only at hxf; subst hxf
          have hFboth := (Finset.mem_filter.mp hcFull).2
          have hnot_opp : (x, !d) ∉ H' := fun hopp => by
            have := hH'_inj hopp hxH' rfl
            cases d <;> simp at this
          have hmemF : (x, !d) ∈ F := by cases d <;> [exact hFboth.2; exact hFboth.1]
          refine ⟨(x, !d), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmemF, hnot_opp⟩, hcT⟩, hc⟩, rfl⟩
      have hsd := Finset.card_sdiff_add_card_inter A₂ T
      rw [Finset.inter_comm] at hsd
      rw [hbij]; omega
    have hQ2_card : Q2.card = 2 * ((fullColors F).card - A₂.card) := by
      have hEq : Q2 = (fullColors F \ A₂) ×ˢ (Finset.univ : Finset Bool) := by
        ext ⟨c, b⟩
        simp only [Q2, Q_T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨_, hcf, hcA⟩; exact ⟨hcf, hcA⟩
        · rintro ⟨hcf, hcA⟩
          have hfb := (Finset.mem_filter.mp hcf).2
          have hcbF : (c, b) ∈ F := by cases b <;> [exact hfb.1; exact hfb.2]
          have hcbH' : (c, b) ∉ H' := fun hm =>
            hcA (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨(c, b), hm, rfl⟩, hcf⟩)
          have hcT : c ∉ T := fun hm => by
            have hmem : c ∈ H'.image Prod.fst := hA_un ▸ hTsub hm
            exact hcA (Finset.mem_inter.mpr ⟨hmem, hcf⟩)
          exact ⟨⟨⟨hcbF, hcbH'⟩, hcT⟩, hcf, hcA⟩
      rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm,
        Finset.card_sdiff_of_subset Finset.inter_subset_right]
    have hQ3_card : Q3.card = (halfColors F).card - A₁.card := by
      have hbij : Q3.card = (halfColors F \ A₁).card := by
        refine Finset.card_bij (fun q _ => q.1) (fun q hq => (Finset.mem_filter.mp hq).2) ?_ ?_
        · intro q₁ h1 q₂ h2 hEq
          have hf1 : q₁ ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
          have hf2 : q₂ ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
          have hh1 : q₁.1 ∈ halfColors F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).1
          have hh2 : q₂.1 ∈ halfColors F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2).1
          exact injOn_fst_halfShades F (Finset.mem_filter.mpr ⟨hf1, hh1⟩) (Finset.mem_filter.mpr ⟨hf2, hh2⟩) hEq
        · intro c hc
          rcases Finset.mem_sdiff.mp hc with ⟨hch, hcA1⟩
          have hcT : c ∉ T := fun hm => hcA1 (Finset.mem_inter.mpr ⟨hA_un ▸ hTsub hm, hch⟩)
          rcases (Finset.mem_filter.mp hch).2 with ⟨h0, _⟩ | ⟨_, h1⟩
          · have hnH' : (c, false) ∉ H' := fun hm =>
              hcA1 (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨(c, false), hm, rfl⟩, hch⟩)
            exact ⟨(c, false), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h0, hnH'⟩, hcT⟩, hc⟩, rfl⟩
          · have hnH' : (c, true) ∉ H' := fun hm =>
              hcA1 (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨(c, true), hm, rfl⟩, hch⟩)
            exact ⟨(c, true), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1, hnH'⟩, hcT⟩, hc⟩, rfl⟩
      rw [hbij, Finset.card_sdiff_of_subset Finset.inter_subset_right]
    rw [← hQ_part, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hQ13, hQ23⟩),
      Finset.sum_union hQ12]
    have hs1 : ∑ q ∈ Q1, qWt q = 3 * Q1.card := by
      rw [Finset.sum_congr rfl fun q hq => ite_eq_left (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).2).1).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs2 : ∑ q ∈ Q2, qWt q = 3 * Q2.card := by
      rw [Finset.sum_congr rfl fun q hq => ite_eq_left (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).2).1,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs3 : ∑ q ∈ Q3, qWt q = 2 * Q3.card := by
      rw [Finset.sum_congr rfl fun q hq => ite_eq_right (Finset.disjoint_right.mp (disjoint_fullColors_halfColors F)
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).2).1),
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs1, hs2, hs3, hQ1_card, hQ2_card, hQ3_card]; ring
  rw [hpart, Finset.sum_congr rfl hinner]
  have hgroup : ∑ T ∈ (A₂ ∪ A₁).powersetCard 2,
        3 ^ (T ∩ A₂).card * 2 ^ (2 - (T ∩ A₂).card) *
          (3 * (A₂.card - (T ∩ A₂).card) + 6 * ((fullColors F).card - A₂.card) +
            2 * ((halfColors F).card - A₁.card)) =
      ∑ t₂ ∈ Finset.range 3,
        ∑ T ∈ ((A₂ ∪ A₁).powersetCard 2).filter (fun T => (T ∩ A₂).card = t₂),
          3 ^ (T ∩ A₂).card * 2 ^ (2 - (T ∩ A₂).card) *
            (3 * (A₂.card - (T ∩ A₂).card) + 6 * ((fullColors F).card - A₂.card) +
              2 * ((halfColors F).card - A₁.card)) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext T
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hT
        have hle : (T ∩ A₂).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (by rw [(Finset.mem_powersetCard.mp hT).2])
        exact ⟨(T ∩ A₂).card, by omega, hT, rfl⟩
      · rintro ⟨_, _, hT, _⟩; exact hT
    · intro a _ b _ hne
      exact Finset.disjoint_left.mpr fun T h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hgroup]; unfold wKill2
  refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
  have ht₂_le : t₂ ≤ 2 := by have := Finset.mem_range.mp ht₂; omega
  have hcon : ∀ T ∈ ((A₂ ∪ A₁).powersetCard 2).filter (fun T => (T ∩ A₂).card = t₂),
      3 ^ (T ∩ A₂).card * 2 ^ (2 - (T ∩ A₂).card) *
        (3 * (A₂.card - (T ∩ A₂).card) + 6 * ((fullColors F).card - A₂.card) +
          2 * ((halfColors F).card - A₁.card)) =
      3 ^ t₂ * 2 ^ (2 - t₂) *
        (3 * (A₂.card - t₂) + 6 * ((fullColors F).card - A₂.card) +
          2 * ((halfColors F).card - A₁.card)) :=
    fun T hT => by rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul,
    card_pair_powersetCard A₂ A₁ hA_disj 2 t₂ ht₂_le]
  ring

/-- Exact killed weight for Type-B (`2 ≤ |s ∩ H|`). -/
lemma sum_h73Weight_killedB (F H : Finset (Fin 7 × Bool))
    (hH_inj : Set.InjOn Prod.fst (H : Set (Fin 7 × Bool))) :
    let H' := H ∩ F
    let A₂ := H'.image Prod.fst ∩ fullColors F
    let A₁ := H'.image Prod.fst ∩ halfColors F
    ∑ s ∈ (h73Choices F).filter (fun s => 2 ≤ (s.1 ∩ H).card), h73Weight F s =
      wKillB (fullColors F).card (halfColors F).card A₂.card A₁.card := by
  intro H' A₂ A₁
  have hdisj : Disjoint ((h73Choices F).filter fun s => (s.1 ∩ H).card = 2)
      ((h73Choices F).filter fun s => 3 ≤ (s.1 ∩ H).card) :=
    Finset.disjoint_left.mpr fun s h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hun : (h73Choices F).filter (fun s => (s.1 ∩ H).card = 2) ∪
      (h73Choices F).filter (fun s => 3 ≤ (s.1 ∩ H).card) =
      (h73Choices F).filter (fun s => 2 ≤ (s.1 ∩ H).card) := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, h2⟩ | ⟨h, h3⟩) <;> exact ⟨h, by omega⟩
    · rintro ⟨h, hge⟩
      by_cases h2 : (s.1 ∩ H).card = 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, by omega⟩
  rw [← hun, Finset.sum_union hdisj, sum_h73Weight_killed2 F H hH_inj, sum_h73Weight_killedC F H hH_inj]
  rfl

/-- **Universal Zero-4CT Star Extension Lemma for `H_{7,3}` (`extend_star_threeFoldSevenBipartite`):**
Given a graph `G`, a center `v` and an independent set of `≤ 3` leaves `L` (`v ∉ L`), and a
precoloring `f₀ : V → H73Vertex` proper outside `Del = insert v L` such that:
- `v` sees `≤ 2` distinct external colors outside `Del` (hence `≥ 14 - 6 = 8` available shades), and
- every leaf `u ∈ L` sees `≤ 3` distinct external colors outside `Del` (hence `≥ 14 - 9 = 5` shades),
there exists a proper `H_{7,3}`-coloring `φ : G →g ThreeFoldSevenBipartite` **agreeing with `f₀` on
every vertex `x ∉ insert v L`**! -/
theorem extend_star_threeFoldSevenBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (L : Finset V) (hL_card : L.card ≤ 3) (hvL : v ∉ L)
    (hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ G.Adj a b)
    (f₀ : V → H73Vertex)
    (hf₀_prop : ∀ x y : V, x ∉ insert v L → y ∉ insert v L → G.Adj x y → Disjoint (f₀ x).1 (f₀ y).1)
    (hv_ext : ((Finset.univ.filter fun w => w ∉ insert v L ∧ G.Adj v w).image f₀).card ≤ 2)
    (hL_ext : ∀ u ∈ L, ((Finset.univ.filter fun w => w ∉ insert v L ∧ G.Adj u w).image f₀).card ≤ 3) :
    ∃ φ : G →g ThreeFoldSevenBipartite, ∀ x : V, x ∉ insert v L → φ x = f₀ x := by
  let Del : Finset V := insert v L
  let extShades (x : V) : Finset (Fin 7 × Bool) :=
    ((Finset.univ.filter fun w => w ∉ Del ∧ G.Adj x w).image f₀).biUnion (fun c => c.1)
  let avail (x : V) : Finset (Fin 7 × Bool) := Finset.univ \ extShades x
  have havail_v : 8 ≤ (avail v).card := by
    have hused : (extShades v).card ≤ 6 := by
      calc (extShades v).card
          ≤ ∑ c ∈ (Finset.univ.filter fun w => w ∉ Del ∧ G.Adj v w).image f₀, c.1.card := Finset.card_biUnion_le
        _ = ∑ _c ∈ (Finset.univ.filter fun w => w ∉ Del ∧ G.Adj v w).image f₀, 3 :=
            Finset.sum_congr rfl fun c _ => c.2.1
        _ = 3 * ((Finset.univ.filter fun w => w ∉ Del ∧ G.Adj v w).image f₀).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 6 := by change 3 * ((Finset.univ.filter fun w => w ∉ insert v L ∧ G.Adj v w).image f₀).card ≤ 6; omega
    rw [show (avail v).card = (Finset.univ : Finset (Fin 7 × Bool)).card - (extShades v).card from
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega
  have havail_L : ∀ u ∈ L, 5 ≤ (avail u).card := fun u hu => by
    have hused : (extShades u).card ≤ 9 := by
      calc (extShades u).card
          ≤ ∑ c ∈ (Finset.univ.filter fun w => w ∉ Del ∧ G.Adj u w).image f₀, c.1.card := Finset.card_biUnion_le
        _ = ∑ _c ∈ (Finset.univ.filter fun w => w ∉ Del ∧ G.Adj u w).image f₀, 3 :=
            Finset.sum_congr rfl fun c _ => c.2.1
        _ = 3 * ((Finset.univ.filter fun w => w ∉ Del ∧ G.Adj u w).image f₀).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 9 := by
            have := hL_ext u hu
            change 3 * ((Finset.univ.filter fun w => w ∉ insert v L ∧ G.Adj u w).image f₀).card ≤ 9
            omega
    rw [show (avail u).card = (Finset.univ : Finset (Fin 7 × Bool)).card - (extShades u).card from
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega
  -- Step 1: find `sv : H73Vertex` with `sv.1 ⊆ avail v` such that every `u ∈ L` has `tu : H73Vertex` in `avail u \ sv.1`!
  suffices hsv : ∃ sv : H73Vertex, sv.1 ⊆ avail v ∧ ∀ u ∈ L, ∃ tu : H73Vertex, tu.1 ⊆ avail u \ sv.1 by
    obtain ⟨sv, hsv_sub, hL_ok⟩ := hsv
    have hex_tu : ∀ u : V, ∃ t : H73Vertex, u ∈ L → t.1 ⊆ avail u \ sv.1 := fun u => by
      by_cases hu : u ∈ L
      · obtain ⟨t, ht⟩ := hL_ok u hu; exact ⟨t, fun _ => ht⟩
      · exact ⟨baseH73 0, fun h => False.elim (hu h)⟩
    choose tu htu using hex_tu
    let φFn : V → H73Vertex := fun x =>
      if x = v then sv else if x ∈ L then tu x else f₀ x
    have hφ_out : ∀ x : V, x ∉ Del → φFn x = f₀ x := fun x hx => by
      have hxv : x ≠ v := fun h => hx (h ▸ Finset.mem_insert_self v L)
      have hxL : x ∉ L := fun h => hx (Finset.mem_insert_of_mem h)
      simp [φFn, hxv, hxL]
    have hφ_L : ∀ u ∈ L, φFn u = tu u := fun u hu => by
      have huv : u ≠ v := fun h => hvL (h ▸ hu)
      simp [φFn, huv, hu]
    have htu_spec : ∀ u ∈ L, (tu u).1 ⊆ avail u \ sv.1 := fun u hu => htu u hu
    have hdisj_avail : ∀ x w : V, w ∉ Del → G.Adj x w → ∀ c : H73Vertex, c.1 ⊆ avail x → Disjoint c.1 (f₀ w).1 :=
      fun x w hw hxw c hc => Finset.disjoint_left.mpr fun p hpc hpw =>
        (Finset.mem_sdiff.mp (hc hpc)).2 (Finset.mem_biUnion.mpr
          ⟨f₀ w, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hxw⟩, rfl⟩, hpw⟩)
    refine ⟨⟨φFn, fun {x y} hxy => ?_⟩, hφ_out⟩
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (G.ne_of_adj hxy).symm
      by_cases hyL : y ∈ L
      · simp only [φFn, ↓reduceIte, hyv, hyL]
        exact Finset.disjoint_right.mpr fun p hpy => (Finset.mem_sdiff.mp (htu_spec y hyL hpy)).2
      · rw [show φFn x = sv by simp [φFn], hφ_out y (by simp [Del, hyv, hyL])]
        exact hdisj_avail x y (by simp [Del, hyv, hyL]) hxy sv hsv_sub
    · by_cases hyv : y = v
      · subst hyv
        by_cases hxL : x ∈ L
        · simp only [φFn, hxv, hxL, ↓reduceIte]
          exact Finset.disjoint_left.mpr fun p hpx => (Finset.mem_sdiff.mp (htu_spec x hxL hpx)).2
        · rw [show φFn y = sv by simp [φFn], hφ_out x (by simp [Del, hxv, hxL])]
          exact (hdisj_avail y x (by simp [Del, hxv, hxL]) hxy.symm sv hsv_sub).symm
      · by_cases hxL : x ∈ L
        · by_cases hyL : y ∈ L
          · exact False.elim (hL_ind x hxL y hyL hxy)
          · rw [hφ_L x hxL, hφ_out y (by simp [Del, hyv, hyL])]
            exact hdisj_avail x y (by simp [Del, hyv, hyL]) hxy (tu x)
              ((htu_spec x hxL).trans Finset.sdiff_subset)
        · by_cases hyL : y ∈ L
          · rw [hφ_out x (by simp [Del, hxv, hxL]), hφ_L y hyL]
            exact (hdisj_avail y x (by simp [Del, hxv, hxL]) hxy.symm (tu y)
              ((htu_spec y hyL).trans Finset.sdiff_subset)).symm
          · rw [hφ_out x (by simp [Del, hxv, hxL]), hφ_out y (by simp [Del, hyv, hyL])]
            exact hf₀_prop x y (by simp [hxv, hxL]) (by simp [hyv, hyL]) hxy
  -- Step 2: classify each leaf in `L` into Trivial, Type A, Type B, or Type C!
  let isTriv (u : V) : Prop := ∀ s : H73Vertex, ∃ t : H73Vertex, t.1 ⊆ avail u \ s.1
  let isTypeA (u : V) : Prop := ¬ isTriv u ∧
    ∃ h : Fin 7 × Bool, ∀ s : H73Vertex, h ∉ s.1 → ∃ t : H73Vertex, t.1 ⊆ avail u \ s.1
  let LA : Finset V := L.filter isTypeA
  let LBC : Finset V := L.filter fun u => ¬ isTriv u ∧ ¬ isTypeA u
  have hLA_LBC_disj : Disjoint LA LBC :=
    Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hLA_LBC_card : LA.card + LBC.card ≤ 3 := by
    calc LA.card + LBC.card = (LA ∪ LBC).card := (Finset.card_union_of_disjoint hLA_LBC_disj).symm
      _ ≤ L.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ ≤ 3 := hL_card
  -- Pick the forbidden shade `hA u` for each `u ∈ LA`:
  let hA (u : V) : Fin 7 × Bool :=
    if h : isTypeA u then h.2.choose else (0, false)
  have hhA_spec : ∀ u ∈ LA, ∀ s : H73Vertex, hA u ∉ s.1 → ∃ t : H73Vertex, t.1 ⊆ avail u \ s.1 := fun u hu => by
    have hA' : isTypeA u := (Finset.mem_filter.mp hu).2
    simpa [hA, hA'] using hA'.2.choose_spec
  let ForbA : Finset (Fin 7 × Bool) := LA.image hA
  let F' : Finset (Fin 7 × Bool) := avail v \ ForbA
  have hForbA_le : ForbA.card ≤ LA.card := Finset.card_image_le
  have hF'_card : 8 - LA.card ≤ F'.card := by
    have h1 := Finset.card_sdiff_add_card_inter (avail v) ForbA
    have h2 : (avail v ∩ ForbA).card ≤ LA.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans hForbA_le
    change 8 - LA.card ≤ (avail v \ ForbA).card
    omega
  -- If `LBC = ∅`, then `F'.card ≥ 5`, so pick any `sv` in `F'`!
  by_cases hLBC_emp : LBC = ∅
  · have h5 : 5 ≤ F'.card := by omega
    obtain ⟨sv, hsv⟩ := exists_h73_of_card_ge_five h5
    refine ⟨sv, hsv.trans Finset.sdiff_subset, fun u hu => ?_⟩
    by_cases htr : isTriv u
    · exact htr sv
    · by_cases hta : isTypeA u
      · have huA : u ∈ LA := Finset.mem_filter.mpr ⟨hu, hta⟩
        exact hhA_spec u huA sv fun hm =>
          (Finset.mem_sdiff.mp (hsv hm)).2 (Finset.mem_image_of_mem hA huA)
      · exact False.elim (Finset.notMem_empty u (hLBC_emp ▸ Finset.mem_filter.mpr ⟨hu, htr, hta⟩))
  · -- `LBC.Nonempty`, so `m := LA.card ≤ 2`!
    have hLBC_ne : LBC.Nonempty := Finset.nonempty_iff_ne_empty.mpr hLBC_emp
    have hLBC_pos : 1 ≤ LBC.card := Finset.card_pos.mpr hLBC_ne
    have hm_lt3 : LA.card < 3 := by omega
    -- Shrink `F'` to exact size `8 - LA.card`!
    obtain ⟨F'', hF''_sub, hF''_card⟩ := Finset.exists_subset_card_eq hF'_card
    have hv_sum : 2 * (fullColors F'').card + (halfColors F'').card = 8 - LA.card := by
      rw [← card_eq_two_mul_fullColors_add_halfColors, hF''_card]
    have hv_col_le : (fullColors F'').card + (halfColors F'').card ≤ 7 := by
      rw [← card_colorsOf_eq]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    -- For each `u ∈ LBC`, its killed set inside `h73Choices F''` has `(3 - LA.card) * killedWt < wTot`!
    let killed (u : V) : Finset H73Vertex :=
      (h73Choices F'').filter fun s => ¬ ∃ t : H73Vertex, t.1 ⊆ avail u \ s.1
    have hkill_lt : ∀ u ∈ LBC,
        (3 - LA.card) * (∑ s ∈ killed u, h73Weight F'' s) <
          wTot (fullColors F'').card (halfColors F'').card := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huL, hntr, hnta⟩
      have hcls := leaf_constraint_classify (havail_L u huL)
      have hbc := (hcls.resolve_left hntr).resolve_left fun h => hnta ⟨hntr, h⟩
      rcases hbc with ⟨H, hH3, hH_inj, hH_ok⟩ | ⟨H, hH5, hH_inj, hH_ok⟩
      · -- Type B: `killed u ⊆ (h73Choices F'').filter (2 ≤ (s.1 ∩ H).card)`
        have hsub : killed u ⊆ (h73Choices F'').filter fun s => 2 ≤ (s.1 ∩ H).card := by
          intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsF, hno⟩
          refine Finset.mem_filter.mpr ⟨hsF, ?_⟩
          by_contra hlt; exact hno (hH_ok s (by omega))
        have hle := Finset.sum_le_sum_of_subset (f := h73Weight F'') hsub
        rw [sum_h73Weight_killedB F'' H hH_inj] at hle
        let H' := H ∩ F''
        let A₂ := H'.image Prod.fst ∩ fullColors F''
        let A₁ := H'.image Prod.fst ∩ halfColors F''
        have hA₂_le : A₂.card ≤ (fullColors F'').card := Finset.card_le_card Finset.inter_subset_right
        have hA₁_le : A₁.card ≤ (halfColors F'').card := Finset.card_le_card Finset.inter_subset_right
        have hA_sum : A₂.card + A₁.card ≤ 3 := by
          have hd : Disjoint A₂ A₁ :=
            (disjoint_fullColors_halfColors F'').mono Finset.inter_subset_right Finset.inter_subset_right
          rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
            fullColors_union_halfColors]
          exact ((Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le).trans
            ((Finset.card_le_card Finset.inter_subset_left).trans hH3)
        have hcert := (cert_star_weight_bounds ⟨LA.card, hm_lt3⟩
          ⟨(fullColors F'').card, by omega⟩ ⟨(halfColors F'').card, by omega⟩
          ⟨A₂.card, by omega⟩ ⟨A₁.card, by omega⟩
          hv_sum hv_col_le hA₂_le hA₁_le).1 hA_sum
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hcert
      · -- Type C: `killed u ⊆ (h73Choices F'').filter (3 ≤ (s.1 ∩ H).card)`
        have hsub : killed u ⊆ (h73Choices F'').filter fun s => 3 ≤ (s.1 ∩ H).card := by
          intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsF, hno⟩
          refine Finset.mem_filter.mpr ⟨hsF, ?_⟩
          by_contra hlt; exact hno (hH_ok s (by omega))
        have hle := Finset.sum_le_sum_of_subset (f := h73Weight F'') hsub
        rw [sum_h73Weight_killedC F'' H hH_inj] at hle
        let H' := H ∩ F''
        let A₂ := H'.image Prod.fst ∩ fullColors F''
        let A₁ := H'.image Prod.fst ∩ halfColors F''
        have hA₂_le : A₂.card ≤ (fullColors F'').card := Finset.card_le_card Finset.inter_subset_right
        have hA₁_le : A₁.card ≤ (halfColors F'').card := Finset.card_le_card Finset.inter_subset_right
        have hA_sum : A₂.card + A₁.card ≤ 5 := by
          have hd : Disjoint A₂ A₁ :=
            (disjoint_fullColors_halfColors F'').mono Finset.inter_subset_right Finset.inter_subset_right
          rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
            fullColors_union_halfColors]
          exact ((Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le).trans
            ((Finset.card_le_card Finset.inter_subset_left).trans hH5)
        have hcert := (cert_star_weight_bounds ⟨LA.card, hm_lt3⟩
          ⟨(fullColors F'').card, by omega⟩ ⟨(halfColors F'').card, by omega⟩
          ⟨A₂.card, by omega⟩ ⟨A₁.card, by omega⟩
          hv_sum hv_col_le hA₂_le hA₁_le).2 hA_sum
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hcert
    -- Union bound over `LBC`: total killed weight is STRICTLY LESS than `wTot`!
    have hmul_lt : (3 - LA.card) * ∑ u ∈ LBC, ∑ s ∈ killed u, h73Weight F'' s <
        (3 - LA.card) * wTot (fullColors F'').card (halfColors F'').card := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ LBC, (3 - LA.card) * ∑ s ∈ killed u, h73Weight F'' s
          < ∑ _u ∈ LBC, wTot (fullColors F'').card (halfColors F'').card :=
            Finset.sum_lt_sum_of_nonempty hLBC_ne hkill_lt
        _ = LBC.card * wTot (fullColors F'').card (halfColors F'').card := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (3 - LA.card) * wTot (fullColors F'').card (halfColors F'').card :=
            Nat.mul_le_mul_right _ (by omega)
    have hsum_lt : ∑ u ∈ LBC, ∑ s ∈ killed u, h73Weight F'' s <
        ∑ s ∈ h73Choices F'', h73Weight F'' s := by
      rw [sum_h73Weight_choices]
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hbiU_le : ∑ s ∈ LBC.biUnion killed, h73Weight F'' s ≤ ∑ u ∈ LBC, ∑ s ∈ killed u, h73Weight F'' s := by
      refine Finset.induction_on LBC (by simp) fun a s ha ih => ?_
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu : ∑ x ∈ killed a ∪ s.biUnion killed, h73Weight F'' x ≤
          (∑ x ∈ killed a, h73Weight F'' x) + ∑ x ∈ s.biUnion killed, h73Weight F'' x := by
        have h := Finset.sum_union_inter (s₁ := killed a) (s₂ := s.biUnion killed) (f := h73Weight F'')
        omega
      omega
    have hbiU_lt : ∑ s ∈ LBC.biUnion killed, h73Weight F'' s < ∑ s ∈ h73Choices F'', h73Weight F'' s :=
      lt_of_le_of_lt hbiU_le hsum_lt
    have hex_surv : ∃ sv ∈ h73Choices F'', sv ∉ LBC.biUnion killed := by
      by_contra hall; push Not at hall
      have hle := Finset.sum_le_sum_of_subset (s := h73Choices F'') (t := LBC.biUnion killed)
        (f := h73Weight F'') hall
      omega
    obtain ⟨sv, hsv_ch, hsv_surv⟩ := hex_surv
    have hsv_sub'' : sv.1 ⊆ F'' := (Finset.mem_filter.mp hsv_ch).2
    have hsv_sub' : sv.1 ⊆ F' := hsv_sub''.trans hF''_sub
    refine ⟨sv, hsv_sub'.trans Finset.sdiff_subset, fun u hu => ?_⟩
    by_cases htr : isTriv u
    · exact htr sv
    · by_cases hta : isTypeA u
      · have huA : u ∈ LA := Finset.mem_filter.mpr ⟨hu, hta⟩
        exact hhA_spec u huA sv fun hm =>
          (Finset.mem_sdiff.mp (hsv_sub' hm)).2 (Finset.mem_image_of_mem hA huA)
      · have huBC : u ∈ LBC := Finset.mem_filter.mpr ⟨hu, htr, hta⟩
        have hnk : sv ∉ killed u := fun hk => hsv_surv (Finset.mem_biUnion.mpr ⟨u, huBC, hk⟩)
        by_contra hno
        exact hnk (Finset.mem_filter.mpr ⟨hsv_ch, hno⟩)

end StarExtensionH73

/-! ## Section 3: Zero-4CT Precolored-Triangle Extension on Planar `CombMap`s & Strict Discharging (`+72` Slack) -/

section PlanarPrecoloredTriangleH73

private lemma perm_apply_inv_h73 {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

private lemma perm_inv_apply_h73 {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

private lemma eqvGen_false_eq_h73 {α : Type*} {R : α → α → Prop}
    (hfalse : ∀ u v, ¬ R u v) {x y : α} (h : Relation.EqvGen R x y) : x = y := by
  induction h with
  | rel u v hr => exact False.elim (hfalse u v hr)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma card_neighbors_eq_vertexDeg_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (v : M.Vertex) :
    (Finset.univ.filter fun w : M.Vertex => M.toSimpleGraph.Adj v w).card = M.vertexDeg v := by
  unfold CombMap.vertexDeg orbitSize
  symm
  refine Finset.card_bij (fun d _ => M.vertOf (M.α d)) ?_ ?_ ?_
  · intro d hd
    have hdv : M.vertOf d = v := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d, hdv, rfl⟩⟩
  · intro d₁ h1 d₂ h2 hEq
    exact hS.2 d₁ d₂ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hEq
  · intro w hw
    obtain ⟨d, hdv, hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp (Finset.mem_filter.mp hw).2
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdv⟩, hdw⟩

private lemma orbit_pow_mem_vertOf_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (k : Fin m) :
    M.vertOf ((M.σ ^ k.1) d₀) = M.vertOf d₀ :=
  ((orbit_pow_bijection M.σ d₀).2.2 _).mpr ⟨⟨k.1, hm.symm ▸ k.2⟩, rfl⟩

private lemma orbit_pow_inj_of_deg_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) :
    Function.Injective (fun k : Fin m => (M.σ ^ k.1) d₀) := fun i j h => by
  have h2 := (orbit_pow_bijection M.σ d₀).1 (a₁ := ⟨i.1, hm.symm ▸ i.2⟩) (a₂ := ⟨j.1, hm.symm ▸ j.2⟩) h
  exact Fin.ext (by simpa using congrArg Fin.val h2)

private lemma vertOf_sigma_pow_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) (k : ℕ) : M.vertOf ((M.σ ^ k) d₀) = M.vertOf d₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ih]

private lemma sigma_pow_mod_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (n : ℕ) :
    (M.σ ^ n) d₀ = (M.σ ^ (n % m)) d₀ := by
  have h := sigma_pow_shift M d₀ hm 0 n
  simpa using h

private lemma revMap_sigma_pow_shift_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (s k : ℕ) (hk : k ≤ m) :
    ((revMap M).σ ^ k) ((M.σ ^ s) d₀) = (M.σ ^ ((s + m - k) % m)) d₀ := by
  have hm1 : M.vertexDeg (M.vertOf ((M.σ ^ s) d₀)) = m := by rw [vertOf_sigma_pow_h73, hm]
  have hrev := revMap_sigma_pow_eq M ((M.σ ^ s) d₀) k (by rw [hm1]; exact hk)
  rw [hm1] at hrev
  rw [hrev, ← Equiv.Perm.mul_apply, ← pow_add, sigma_pow_mod_h73 M d₀ hm]
  have hnat : m - k + s = s + m - k := by omega
  rw [hnat]

private lemma vertOf_alpha_sigma_pow_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) (k : ℕ) :
    M.vertOf (M.α (M.σ ((M.σ ^ k) d₀))) = M.vertOf (M.α ((M.σ ^ (k + 1)) d₀)) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

private lemma adj_iff_exists_ring_dart_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m)
    (w : M.Vertex) (hadj : M.toSimpleGraph.Adj (M.vertOf d₀) w) :
    ∃ k : Fin m, M.vertOf (M.α ((M.σ ^ k.1) d₀)) = w := by
  have horb := orbit_pow_bijection M.σ d₀
  obtain ⟨d, hdv, hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj
  obtain ⟨k, hk⟩ := (horb.2.2 d).mp hdv
  exact ⟨⟨k.1, hm ▸ k.2⟩, (congrArg (fun z => M.vertOf (M.α z)) hk).trans hdw⟩

private lemma nonAdj_of_chordless_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (a b : ℕ)
    (ha : a < m) (hb : b < m) (hab : a ≠ b) (h1 : (a + 1) % m ≠ b) (h2 : (b + 1) % m ≠ a) :
    ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ a) d₀))) (M.vertOf (M.α ((M.σ ^ b) d₀))) :=
  hchordless d₀ ⟨a, hm.symm ▸ ha⟩ ⟨b, hm.symm ▸ hb⟩
    (fun h => hab (congrArg Fin.val h)) (by convert h1) (by convert h2)

private lemma card_le_two_of_sub_h73 {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (h : s ⊆ {a, b}) : s.card ≤ 2 :=
  (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans (by simp))

private lemma card_le_three_of_sub_h73 {α : Type*} [DecidableEq α] {s : Finset α} {a b c : α}
    (h : s ⊆ {a, b, c}) : s.card ≤ 3 :=
  (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))

private lemma eqvGen_three_disjoint_groups_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (es : List D) (G₁ G₂ G₃ : Finset M.Vertex)
    (h12 : Disjoint G₁ G₂) (h13 : Disjoint G₁ G₃) (h23 : Disjoint G₂ G₃)
    (hes : ∀ d ∈ es, (M.vertOf d ∈ G₁ ∧ M.vertOf (M.α d) ∈ G₁) ∨
      (M.vertOf d ∈ G₂ ∧ M.vertOf (M.α d) ∈ G₂) ∨
      (M.vertOf d ∈ G₃ ∧ M.vertOf (M.α d) ∈ G₃)) :
    ∀ {a b : M.Vertex}, dartListEqv M es a b →
      a = b ∨ (a ∈ G₁ ∧ b ∈ G₁) ∨ (a ∈ G₂ ∧ b ∈ G₂) ∨ (a ∈ G₃ ∧ b ∈ G₃) := by
  intro a b h
  induction h with
  | rel u v huv =>
    rcases huv with ⟨d, hd, rfl, rfl⟩
    exact Or.inr (hes d hd)
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩ | ⟨hx3, hy3⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨_, hz1⟩ | ⟨hy2', _⟩ | ⟨hy3', _⟩
      · exact Or.inr (Or.inl ⟨hx1, hy1⟩)
      · exact Or.inr (Or.inl ⟨hx1, hz1⟩)
      · exact False.elim (Finset.disjoint_left.mp h12 hy1 hy2')
      · exact False.elim (Finset.disjoint_left.mp h13 hy1 hy3')
    · rcases ih2 with rfl | ⟨hy1', _⟩ | ⟨_, hz2⟩ | ⟨hy3', _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx2, hy2⟩))
      · exact False.elim (Finset.disjoint_left.mp h12 hy1' hy2)
      · exact Or.inr (Or.inr (Or.inl ⟨hx2, hz2⟩))
      · exact False.elim (Finset.disjoint_left.mp h23 hy2 hy3')
    · rcases ih2 with rfl | ⟨hy1', _⟩ | ⟨hy2', _⟩ | ⟨_, hz3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hx3, hy3⟩))
      · exact False.elim (Finset.disjoint_left.mp h13 hy1' hy3)
      · exact False.elim (Finset.disjoint_left.mp h23 hy2' hy3)
      · exact Or.inr (Or.inr (Or.inr ⟨hx3, hz3⟩))

/-! ### Part 3A: Corner Edge Insertion (`addEdgeAtCornersH73`) & `T₀`-Preservation Lemma -/

private def addEdgeAtCornersH73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) : CombMap (D ⊕ Bool) where
  α :=
    { toFun := fun x => match x with
        | Sum.inl d => Sum.inl (M.α d)
        | Sum.inr b => Sum.inr (!b)
      invFun := fun x => match x with
        | Sum.inl d => Sum.inl (M.α d)
        | Sum.inr b => Sum.inr (!b)
      left_inv := fun x => by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
      right_inv := fun x => by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl }
  σ :=
    { toFun := fun x => match x with
        | Sum.inl d => if d = d₁ then Sum.inr false else if d = d₂ then Sum.inr true else Sum.inl (M.σ d)
        | Sum.inr false => Sum.inl (M.σ d₁)
        | Sum.inr true => Sum.inl (M.σ d₂)
      invFun := fun x => match x with
        | Sum.inl d => if d = M.σ d₁ then Sum.inr false else if d = M.σ d₂ then Sum.inr true else Sum.inl (M.σ⁻¹ d)
        | Sum.inr false => Sum.inl d₁
        | Sum.inr true => Sum.inl d₂
      left_inv := fun x => by
        cases x with
        | inl d =>
          dsimp only
          by_cases h1 : d = d₁
          · subst h1; simp
          · by_cases h2 : d = d₂
            · subst h2; simp [h1]
            · have hs1 : M.σ d ≠ M.σ d₁ := fun h => h1 (M.σ.injective h)
              have hs2 : M.σ d ≠ M.σ d₂ := fun h => h2 (M.σ.injective h)
              simp [h1, h2, hs1, hs2]
        | inr b =>
          cases b with
          | false => simp
          | true =>
            have hsne : M.σ d₂ ≠ M.σ d₁ := fun h => hne (M.σ.injective h).symm
            simp [hsne]
      right_inv := fun x => by
        cases x with
        | inl d =>
          dsimp only
          by_cases h1 : d = M.σ d₁
          · subst h1; simp
          · by_cases h2 : d = M.σ d₂
            · subst h2; simp [h1]
            · have hs1 : M.σ⁻¹ d ≠ d₁ := fun h => h1 (by rw [← h]; exact (M.σ.apply_symm_apply d).symm)
              have hs2 : M.σ⁻¹ d ≠ d₂ := fun h => h2 (by rw [← h]; exact (M.σ.apply_symm_apply d).symm)
              simp only [h1, h2, hs1, hs2, ↓reduceIte]
              exact congrArg Sum.inl (M.σ.apply_symm_apply d)
        | inr b =>
          cases b with
          | false => simp
          | true => simp [hne.symm] }
  α_invol x := by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
  α_ne x h := by cases x with | inl d => exact M.α_ne d (Sum.inl.inj h) | inr b => cases b <;> simp at h

private lemma faceOf_eq_imp_compOf_eq_h73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) {x y : D} (h : M.faceOf x = M.faceOf y) : M.compOf x = M.compOf y := by
  obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.φ x y).mp (orbitOf_eq_iff.mp h)
  rw [← hn]; clear hn h y
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, M.compOf_φ, ih]

private lemma addEdgeAtCornersH73_props {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) {d₁ d₂ : D} (hne : d₁ ≠ d₂) :
    let M' := addEdgeAtCornersH73 M d₁ d₂ hne
    M'.numVertices = M.numVertices ∧
    M'.numEdges = M.numEdges + 1 ∧
    (∀ x y : D, M'.vertOf (Sum.inl x) = M'.vertOf (Sum.inl y) ↔ M.vertOf x = M.vertOf y) ∧
    M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inl d₁) ∧
    M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inl d₂) ∧
    M'.φ (Sum.inr false) = Sum.inl d₂ ∧
    M'.φ (Sum.inr true) = Sum.inl d₁ ∧
    (∀ x : D, M'.φ (Sum.inl x) =
      if M.φ x = d₁ then Sum.inr false else if M.φ x = d₂ then Sum.inr true else Sum.inl (M.φ x)) ∧
    (M.IsPlanarMap → (M.faceOf d₁ = M.faceOf d₂ ∨ M.compOf d₁ ≠ M.compOf d₂) → M'.IsPlanarMap) ∧
    (M.faceOf d₁ = M.faceOf d₂ → M'.numComps = M.numComps) ∧
    (M.IsSimpleMap → M.vertOf d₁ ≠ M.vertOf d₂ → ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₂) → M'.IsSimpleMap) ∧
    ∃ ι : M.Vertex ≃ M'.Vertex,
      (∀ d : D, ι (M.vertOf d) = M'.vertOf (Sum.inl d)) ∧
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → M'.toSimpleGraph.Adj (ι u) (ι v)) := by
  intro M'
  let e₀ : D ⊕ Bool := Sum.inr false
  let e₁ : D ⊕ Bool := Sum.inr true
  have hαe₀ : M'.α e₀ = e₁ := rfl
  let eDel : D ≃ {x : D ⊕ Bool // x ≠ e₀ ∧ x ≠ e₁} :=
    { toFun := fun d => ⟨Sum.inl d, by simp [e₀], by simp [e₁]⟩
      invFun := fun x => match h : x.1 with
        | Sum.inl d => d
        | Sum.inr false => False.elim (x.2.1 h)
        | Sum.inr true => False.elim (x.2.2 h)
      left_inv := fun _ => rfl
      right_inv := fun x => by
        rcases x with ⟨v, h0, h1⟩
        cases v with
        | inl d => rfl
        | inr b => cases b with | false => exact False.elim (h0 rfl) | true => exact False.elim (h1 rfl) }
  have hdel_eq : M'.deleteEdge e₀ = combMapTransport M eDel := by
    have hα_sub : (M'.deleteEdge e₀).α = (combMapTransport M eDel).α := by
      ext ⟨v, h0, h1⟩; cases v with
      | inl d => rfl
      | inr b => cases b with | false => exact False.elim (h0 rfl) | true => exact False.elim (h1 rfl)
    have hσ_sub : (M'.deleteEdge e₀).σ = (combMapTransport M eDel).σ := by
      ext ⟨v, h0, h1⟩
      cases v with
      | inl d =>
        change ((spliceOutPair M'.σ (M'.α_ne e₀).symm) ⟨Sum.inl d, h0, h1⟩).1 = Sum.inl (M.σ d)
        rw [spliceOutPair_apply_val]
        by_cases hd1 : d = d₁
        · subst hd1
          have hstep : M'.σ (Sum.inl d) = e₀ := by simp [M', addEdgeAtCornersH73, e₀]
          have hstep0 : M'.σ e₀ = Sum.inl (M.σ d) := rfl
          have hne1 : Sum.inl (M.σ d) ≠ M'.α e₀ := by simp [hαe₀, e₁]
          rw [hstep, ite_eq_left rfl, hstep0, ite_eq_right hne1]
        · by_cases hd2 : d = d₂
          · subst hd2
            have hstep : M'.σ (Sum.inl d) = M'.α e₀ := by rw [hαe₀]; simp [M', addEdgeAtCornersH73, hd1, e₁]
            have hne0 : M'.α e₀ ≠ e₀ := M'.α_ne e₀
            have hstep1 : M'.σ (M'.α e₀) = Sum.inl (M.σ d) := rfl
            have hne0' : Sum.inl (M.σ d) ≠ e₀ := by simp [e₀]
            rw [hstep, ite_eq_right hne0, ite_eq_left rfl, hstep1, ite_eq_right hne0']
          · have hstep : M'.σ (Sum.inl d) = Sum.inl (M.σ d) := by simp [M', addEdgeAtCornersH73, hd1, hd2]
            rw [hstep, ite_eq_right (by simp [e₀]), ite_eq_right (by simp [hαe₀, e₁])]
      | inr b => cases b with | false => exact False.elim (h0 rfl) | true => exact False.elim (h1 rfl)
    cases h1 : M'.deleteEdge e₀
    cases h2 : combMapTransport M eDel
    rw [h1, h2] at hα_sub hσ_sub; dsimp only at hα_sub hσ_sub; subst hα_sub; subst hσ_sub; rfl
  have hinv := combMapTransport_props M eDel
  dsimp only at hinv
  rw [← hdel_eq] at hinv
  have hσ_ne0 : M'.σ e₀ ≠ e₀ := by simp [M', addEdgeAtCornersH73, e₀]
  have hσ_ne1 : M'.σ (M'.α e₀) ≠ M'.α e₀ := by rw [hαe₀]; simp [M', addEdgeAtCornersH73, e₁]
  have hσ_no2 : ¬ (M'.σ e₀ = M'.α e₀ ∧ M'.σ (M'.α e₀) = e₀) := by rw [hαe₀]; simp [M', addEdgeAtCornersH73, e₀, e₁]
  have hV : M'.numVertices = M.numVertices := by
    have hsp := numOrbits_spliceOutPair M'.σ (M'.α_ne e₀).symm
    simp only [hσ_ne0, hσ_ne1, hσ_no2, and_false, false_and, or_self, ite_false] at hsp
    have hVdel : (M'.deleteEdge e₀).numVertices = M.numVertices := hinv.1
    change (M'.numVertices : ℤ) - ((M'.deleteEdge e₀).numVertices : ℤ) = 0 at hsp
    omega
  have hE : M'.numEdges = M.numEdges + 1 := by
    have := M'.deleteEdge_numEdges e₀; have hEdel : (M'.deleteEdge e₀).numEdges = M.numEdges := hinv.2.1; omega
  have hφ_e0 : M'.φ e₀ = Sum.inl d₂ := rfl
  have hφ_e1 : M'.φ e₁ = Sum.inl d₁ := rfl
  have hφ_inl : ∀ x : D, M'.φ (Sum.inl x) =
      if M.φ x = d₁ then e₀ else if M.φ x = d₂ then e₁ else Sum.inl (M.φ x) := fun x => by
    change (M'.σ⁻¹ (Sum.inl (M.α x))) = _
    change (if M.α x = M.σ d₁ then e₀ else if M.α x = M.σ d₂ then e₁ else Sum.inl (M.σ⁻¹ (M.α x))) = _
    have h1 : M.α x = M.σ d₁ ↔ M.φ x = d₁ := by
      rw [CombMap.φ_apply]; exact ⟨fun h => by rw [h]; exact M.σ.symm_apply_apply d₁,
        fun h => by rw [← h]; exact (M.σ.apply_symm_apply (M.α x)).symm⟩
    have h2 : M.α x = M.σ d₂ ↔ M.φ x = d₂ := by
      rw [CombMap.φ_apply]; exact ⟨fun h => by rw [h]; exact M.σ.symm_apply_apply d₂,
        fun h => by rw [← h]; exact (M.σ.apply_symm_apply (M.α x)).symm⟩
    simp only [h1, h2, CombMap.φ_apply]; rfl
  have hF : (M'.numFaces : ℤ) = (M.numFaces : ℤ) + (if M.faceOf d₁ = M.faceOf d₂ then 1 else -1) := by
    let ψ : Equiv.Perm (D ⊕ Bool) := M'.φ * Equiv.swap e₀ e₁
    have hψ_e0 : ψ e₀ = Sum.inl d₁ := by simp [ψ, Equiv.Perm.mul_apply, hφ_e1]
    have hψ_e1 : ψ e₁ = Sum.inl d₂ := by simp [ψ, Equiv.Perm.mul_apply, hφ_e0]
    have hψ_ne0 : ψ e₀ ≠ e₀ := by rw [hψ_e0]; simp [e₀]
    have hψ_ne1 : ψ e₁ ≠ e₁ := by rw [hψ_e1]; simp [e₁]
    have hψ_no2 : ¬ (ψ e₀ = e₁ ∧ ψ e₁ = e₀) := by rw [hψ_e0]; simp [e₁]
    have hsp := numOrbits_spliceOutPair ψ (show e₀ ≠ e₁ by simp [e₀, e₁])
    simp only [hψ_ne0, hψ_ne1, hψ_no2, and_false, false_and, or_self, ite_false] at hsp
    have hdelφ : (M'.deleteEdge e₀).φ = spliceOutPair ψ (show e₀ ≠ e₁ by simp [e₀, e₁]) := M'.deleteEdge_φ e₀
    have hψ_orb : numOrbits ψ = M.numFaces := by
      have hFdel : (M'.deleteEdge e₀).numFaces = M.numFaces := hinv.2.2.1
      rw [← hdelφ] at hsp
      change (numOrbits ψ : ℤ) - ((M'.deleteEdge e₀).numFaces : ℤ) = 0 at hsp
      omega
    have hback : M'.φ = ψ * Equiv.swap e₀ e₁ := by ext z; simp [ψ]
    have hsw := numOrbits_mul_swap ψ (show e₀ ≠ e₁ by simp [e₀, e₁])
    rw [← hback, hψ_orb] at hsw
    have hsc_iff : ψ.SameCycle e₀ e₁ ↔ M.faceOf d₁ = M.faceOf d₂ := by
      have h1 : ψ.SameCycle e₀ e₁ ↔ ψ.SameCycle (Sum.inl d₁) (Sum.inl d₂) := by
        constructor
        · intro h; exact ((hψ_e0 ▸ sameCycle_apply ψ e₀).symm.trans h).trans (hψ_e1 ▸ sameCycle_apply ψ e₁)
        · intro h; exact ((hψ_e0 ▸ sameCycle_apply ψ e₀).trans h).trans (hψ_e1 ▸ sameCycle_apply ψ e₁).symm
      rw [h1]
      change ψ.SameCycle (eDel d₁).1 (eDel d₂).1 ↔ _
      rw [← spliceOutPair_sameCycle_iff ψ (show e₀ ≠ e₁ by simp [e₀, e₁]) (eDel d₁) (eDel d₂), ← hdelφ]
      let φtr : Equiv.Perm {x : D ⊕ Bool // x ≠ e₀ ∧ x ≠ e₁} := eDel.symm.trans (M.φ.trans eDel)
      have hφ_tr : (M'.deleteEdge e₀).φ = φtr := by
        rw [hdel_eq]; apply Equiv.ext; intro x
        have hinvσ : (combMapTransport M eDel).σ⁻¹ = eDel.symm.trans (M.σ⁻¹.trans eDel) :=
          (eq_inv_of_mul_eq_one_right (by ext z; simp [combMapTransport])).symm
        change (combMapTransport M eDel).σ⁻¹ ((combMapTransport M eDel).α x) = eDel (M.σ⁻¹ (M.α (eDel.symm x)))
        rw [hinvσ]
        change eDel (M.σ⁻¹ (eDel.symm (eDel (M.α (eDel.symm x))))) = eDel (M.σ⁻¹ (M.α (eDel.symm x)))
        rw [eDel.symm_apply_apply]
      rw [hφ_tr, CombMap.faceOf, CombMap.faceOf, orbitOf_eq_iff,
        sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
      have hpow : ∀ n : ℕ, (φtr ^ n) (eDel d₁) = eDel ((M.φ ^ n) d₁) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp [φtr]
      constructor <;> rintro ⟨n, hn⟩
      · exact ⟨n, eDel.injective ((hpow n).symm.trans hn)⟩
      · exact ⟨n, (hpow n).trans (congrArg eDel hn)⟩
    by_cases hc : M.faceOf d₁ = M.faceOf d₂
    · simp only [hc, hsc_iff.mpr hc, ite_true] at hsw ⊢; exact hsw
    · simp only [hc, mt hsc_iff.mp hc, ite_false] at hsw ⊢; exact hsw
  have hvert_inl : ∀ x y : D, M'.vertOf (Sum.inl x) = M'.vertOf (Sum.inl y) ↔ M.vertOf x = M.vertOf y := by
    intro x y
    change M'.vertOf (eDel x).1 = M'.vertOf (eDel y).1 ↔ _
    rw [← M'.deleteEdge_vertOf_eq_iff e₀ (eDel x) (eDel y), hdel_eq]
    change orbitOf (combMapTransport M eDel).σ (eDel x) = orbitOf (combMapTransport M eDel).σ (eDel y) ↔
      orbitOf M.σ x = orbitOf M.σ y
    rw [orbitOf_eq_iff, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    have hpow : ∀ n : ℕ, ((combMapTransport M eDel).σ ^ n) (eDel x) = eDel ((M.σ ^ n) x) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp [combMapTransport]
    constructor <;> rintro ⟨n, hn⟩
    · exact ⟨n, eDel.injective ((hpow n).symm.trans hn)⟩
    · exact ⟨n, (hpow n).trans (congrArg eDel hn)⟩
  have hve0 : M'.vertOf e₀ = M'.vertOf (Sum.inl d₁) := by
    have : M'.σ (Sum.inl d₁) = e₀ := by simp [M', addEdgeAtCornersH73, e₀]
    rw [← this, M'.vertOf_σ]
  have hve1 : M'.vertOf e₁ = M'.vertOf (Sum.inl d₂) := by
    have : M'.σ (Sum.inl d₂) = e₁ := by simp [M', addEdgeAtCornersH73, hne.symm, e₁]
    rw [← this, M'.vertOf_σ]
  have hcomp_lift : ∀ x y : D, M.compRel x y → M'.compRel (Sum.inl x) (Sum.inl y) := fun x y h => by
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · by_cases hu1 : u = d₁
        · subst hu1
          have h1 : M'.σ (Sum.inl u) = e₀ := by simp [M', addEdgeAtCornersH73, e₀]
          have h2 : M'.σ e₀ = Sum.inl (M.σ u) := rfl
          exact Relation.EqvGen.trans _ e₀ _ (h1 ▸ M'.compRel_σ (Sum.inl u)) (h2 ▸ M'.compRel_σ e₀)
        · by_cases hu2 : u = d₂
          · subst hu2
            have h1 : M'.σ (Sum.inl u) = e₁ := by simp [M', addEdgeAtCornersH73, hu1, e₁]
            have h2 : M'.σ e₁ = Sum.inl (M.σ u) := rfl
            exact Relation.EqvGen.trans _ e₁ _ (h1 ▸ M'.compRel_σ (Sum.inl u)) (h2 ▸ M'.compRel_σ e₁)
          · have h1 : M'.σ (Sum.inl u) = Sum.inl (M.σ u) := by simp [M', addEdgeAtCornersH73, hu1, hu2]
            exact h1 ▸ M'.compRel_σ (Sum.inl u)
      · exact M'.compRel_α (Sum.inl u)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hce0 : M'.compOf e₀ = M'.compOf (Sum.inl d₁) := by
    have : M'.σ (Sum.inl d₁) = e₀ := by simp [M', addEdgeAtCornersH73, e₀]
    rw [← this, M'.compOf_σ]
  have hce1 : M'.compOf e₁ = M'.compOf (Sum.inl d₂) := by
    have : M'.σ (Sum.inl d₂) = e₁ := by simp [M', addEdgeAtCornersH73, hne.symm, e₁]
    rw [← this, M'.compOf_σ]
  have hcd12 : M'.compOf (Sum.inl d₁) = M'.compOf (Sum.inl d₂) := by
    rw [← hce0, ← hce1, ← hαe₀, M'.compOf_α]
  let proj : D ⊕ Bool → M.Comp := fun x => match x with
    | Sum.inl d => M.compOf d
    | Sum.inr false => M.compOf d₁
    | Sum.inr true => M.compOf d₂
  have hC_same : M.compOf d₁ = M.compOf d₂ → M'.numComps = M.numComps := fun hcd => Fintype.card_congr
    { toFun := Quotient.lift proj fun x y h => by
        induction h with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · cases u with
            | inl d =>
              dsimp only [M', addEdgeAtCornersH73]
              by_cases h1 : d = d₁
              · subst h1; simp [proj]
              · by_cases h2 : d = d₂
                · subst h2; simp [h1, proj]
                · simp [h1, h2, proj, M.compOf_σ]
            | inr b => cases b with
              | false => simp [M', addEdgeAtCornersH73, proj, M.compOf_σ]
              | true => simp [M', addEdgeAtCornersH73, proj, M.compOf_σ]
          · cases u with
            | inl d => simp [M', addEdgeAtCornersH73, proj, M.compOf_α]
            | inr b => cases b with | false => exact hcd | true => exact hcd.symm
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      invFun := Quotient.lift (fun d => M'.compOf (Sum.inl d)) fun x y h => M'.compOf_eq_iff.mpr (hcomp_lift x y h)
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := M'.compOf_surjective c
        cases x with
        | inl d => rfl
        | inr b => cases b with | false => exact hce0.symm | true => exact hce1.symm
      right_inv := fun c => by obtain ⟨d, rfl⟩ := M.compOf_surjective c; rfl }
  have hC_diff : M.compOf d₁ ≠ M.compOf d₂ → M'.numComps + 1 = M.numComps := fun hcd => by
    let q : M.Comp → {c : M.Comp // c ≠ M.compOf d₂} := fun c =>
      if h : c = M.compOf d₂ then ⟨M.compOf d₁, hcd⟩ else ⟨c, h⟩
    have hq_inv : ∀ x y : D ⊕ Bool, M'.compRel x y → q (proj x) = q (proj y) := fun x y h => by
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · cases u with
          | inl d =>
            dsimp only [M', addEdgeAtCornersH73]
            by_cases h1 : d = d₁
            · subst h1; simp [proj]
            · by_cases h2 : d = d₂
              · subst h2; simp [h1, proj]
              · simp [h1, h2, proj, M.compOf_σ]
          | inr b => cases b with
            | false => simp [M', addEdgeAtCornersH73, proj, M.compOf_σ]
            | true => simp [M', addEdgeAtCornersH73, proj, M.compOf_σ]
        · cases u with
          | inl d => simp [M', addEdgeAtCornersH73, proj, M.compOf_α]
          | inr b => cases b with
            | false => simp [M', addEdgeAtCornersH73, proj, q, hcd]
            | true => simp [M', addEdgeAtCornersH73, proj, q, hcd]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hcard := Fintype.card_congr (α := M'.Comp) (β := {c : M.Comp // c ≠ M.compOf d₂})
      { toFun := Quotient.lift (fun x => q (proj x)) hq_inv
        invFun := fun ⟨c, _⟩ => Quotient.lift (fun d => M'.compOf (Sum.inl d))
          (fun x y h => M'.compOf_eq_iff.mpr (hcomp_lift x y h)) c
        left_inv := fun c => by
          obtain ⟨x, rfl⟩ := M'.compOf_surjective c
          cases x with
          | inl d =>
            change Quotient.lift _ _ (q (M.compOf d)).1 = M'.compOf (Sum.inl d)
            dsimp only [q]; split_ifs with h
            · exact hcd12.trans (M'.compOf_eq_iff.mpr (hcomp_lift d₂ d (M.compOf_eq_iff.mp h.symm)))
            · rfl
          | inr b =>
            cases b with
            | false =>
              change Quotient.lift _ _ (q (M.compOf d₁)).1 = M'.compOf e₀
              simp only [q, hcd, ↓reduceDIte]; exact hce0.symm
            | true =>
              change Quotient.lift _ _ (q (M.compOf d₂)).1 = M'.compOf e₁
              simp only [q, ↓reduceDIte]; exact hcd12.trans hce1.symm
        right_inv := fun ⟨c, hc⟩ => by
          obtain ⟨d, rfl⟩ := M.compOf_surjective c
          change q (M.compOf d) = ⟨M.compOf d, hc⟩
          simp [q, hc] }
    have hc2 := Fintype.card_subtype_compl (p := fun c : M.Comp => c = M.compOf d₂)
    have hpos : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₂⟩
    change M'.numComps = Fintype.card {c : M.Comp // c ≠ M.compOf d₂} at hcard
    have hc1 : Fintype.card {c : M.Comp // c = M.compOf d₂} = 1 := Fintype.card_unique
    rw [hc1] at hc2
    change Fintype.card {c : M.Comp // c ≠ M.compOf d₂} = M.numComps - 1 at hc2
    omega
  have hP' : M.IsPlanarMap → (M.faceOf d₁ = M.faceOf d₂ ∨ M.compOf d₁ ≠ M.compOf d₂) → M'.IsPlanarMap := by
    intro hP hcase
    unfold CombMap.IsPlanarMap CombMap.eulerChar at hP ⊢
    rcases hcase with hf | hc
    · have hCs := hC_same (faceOf_eq_imp_compOf_eq_h73 M hf)
      simp only [hf, ite_true] at hF
      omega
    · have hnf : M.faceOf d₁ ≠ M.faceOf d₂ := fun hf => hc (faceOf_eq_imp_compOf_eq_h73 M hf)
      have hCd := hC_diff hc
      simp only [hnf, ite_false] at hF
      omega
  have hS' : M.IsSimpleMap → M.vertOf d₁ ≠ M.vertOf d₂ → ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₂) → M'.IsSimpleMap := by
    intro hS hneV hna
    have hne_end : M'.vertOf e₀ ≠ M'.vertOf e₁ := fun h => hneV ((hvert_inl d₁ d₂).mp (hve0.symm.trans (h.trans hve1)))
    refine ⟨fun x => ?_, fun x y h1 h2 => ?_⟩
    · cases x with
      | inl d => exact fun h => hS.1 d ((hvert_inl d (M.α d)).mp h)
      | inr b => cases b with | false => exact hne_end | true => exact hne_end.symm
    · cases x with
      | inl dx =>
        cases y with
        | inl dy =>
          exact congrArg Sum.inl (hS.2 dx dy ((hvert_inl dx dy).mp h1) ((hvert_inl (M.α dx) (M.α dy)).mp h2))
        | inr by_ =>
          exfalso; cases by_ with
          | false =>
            exact hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨dx, (hvert_inl dx d₁).mp (h1.trans hve0),
              (hvert_inl (M.α dx) d₂).mp (h2.trans hve1)⟩)
          | true =>
            exact hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨M.α dx, (hvert_inl (M.α dx) d₁).mp (h2.trans hve0),
              by rw [M.α_invol]; exact (hvert_inl dx d₂).mp (h1.trans hve1)⟩)
      | inr bx =>
        cases y with
        | inl dy =>
          exfalso; cases bx with
          | false =>
            exact hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨dy, (hvert_inl dy d₁).mp (h1.symm.trans hve0),
              (hvert_inl (M.α dy) d₂).mp (h2.symm.trans hve1)⟩)
          | true =>
            exact hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨M.α dy, (hvert_inl (M.α dy) d₁).mp (h2.symm.trans hve0),
              by rw [M.α_invol]; exact (hvert_inl dy d₂).mp (h1.symm.trans hve1)⟩)
        | inr by_ =>
          cases bx <;> cases by_
          · rfl
          · exact False.elim (hne_end h1)
          · exact False.elim (hne_end.symm h1)
          · rfl
  let invFn : D ⊕ Bool → M.Vertex := fun x =>
    match x with
    | Sum.inl d => M.vertOf d
    | Sum.inr false => M.vertOf d₁
    | Sum.inr true => M.vertOf d₂
  let ι : M.Vertex ≃ M'.Vertex :=
    { toFun := Quotient.lift (fun d => M'.vertOf (Sum.inl d)) fun a b h => (hvert_inl a b).mpr (orbitOf_eq_iff.mpr h)
      invFun := Quotient.lift invFn (fun x y h => by
        have hEq : M'.vertOf x = M'.vertOf y := orbitOf_eq_iff.mpr h
        cases x with
        | inl dx =>
          cases y with
          | inl dy => exact (hvert_inl dx dy).mp hEq
          | inr b => cases b with
            | false => exact (hvert_inl dx d₁).mp (hEq.trans hve0)
            | true => exact (hvert_inl dx d₂).mp (hEq.trans hve1)
        | inr bx =>
          cases y with
          | inl dy => cases bx with
            | false => exact (hvert_inl d₁ dy).mp (hve0.symm.trans hEq)
            | true => exact (hvert_inl d₂ dy).mp (hve1.symm.trans hEq)
          | inr by_ =>
            cases bx <;> cases by_
            · rfl
            · exact (hvert_inl d₁ d₂).mp (hve0.symm.trans (hEq.trans hve1))
            · exact (hvert_inl d₂ d₁).mp (hve1.symm.trans (hEq.trans hve0))
            · rfl)
      left_inv := fun v => by obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v; rfl
      right_inv := fun v => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ v
        cases x with
        | inl d => rfl
        | inr b => cases b with | false => exact hve0.symm | true => exact hve1.symm }
  have hι_adj : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → M'.toSimpleGraph.Adj (ι u) (ι v) := by
    rintro u v ⟨hne', d, rfl, rfl⟩
    exact ⟨fun h => hne' (ι.injective h), Sum.inl d, rfl, rfl⟩
  exact ⟨hV, hE, hvert_inl, hve0, hve1, hφ_e0, hφ_e1, hφ_inl, hP',
    fun hf => hC_same (faceOf_eq_imp_compOf_eq_h73 M hf), hS', ⟨ι, fun _ => rfl, hι_adj⟩⟩

/-- **`T₀`-Preservation Lemma (Vacated-Disk Contraction Preserving Precolored Triangle):**
Built directly on `Discharging.planar_vacatedDisk_quotient`. If `Del` is nonempty and disjoint
from a precolored triangle `{t₀, t₁, t₂}`, and `es` touches `Del` with independent equivalence
classes on `V \ Del`, ALL three edges of `{t₀, t₁, t₂}` survive non-collapsed into the strictly
smaller planar quotient `M'`, so `ihV` produces `f₀` proper outside `Del`, constant on
`dartListEqv M es`-classes outside `Del`, and preserving `f₀ tᵢ = cᵢ`. -/
private lemma planar_dartList_contraction_precolored_H73 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (Del : Finset M.Vertex) (hDel_ne : Del.Nonempty)
    (ht0_out : t₀ ∉ Del) (ht1_out : t₁ ∉ Del) (ht2_out : t₂ ∉ Del)
    (es : List D)
    (hes_in : ∀ d ∈ es, M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del)
    (hind : ∀ x y : M.Vertex, x ∉ Del → y ∉ Del →
      dartListEqv M es x y → ¬ M.toSimpleGraph.Adj x y) :
    ∃ f₀ : M.Vertex → H73Vertex,
      (∀ x y : M.Vertex, x ∉ Del → y ∉ Del → M.toSimpleGraph.Adj x y → Disjoint (f₀ x).1 (f₀ y).1) ∧
      (∀ x y : M.Vertex, x ∉ Del → y ∉ Del → dartListEqv M es x y → f₀ x = f₀ y) ∧
      f₀ t₀ = c₀ ∧ f₀ t₁ = c₁ ∧ f₀ t₂ = c₂ := by
  obtain ⟨D', _, _, M', π, hP', _, hV_lt, hπ_adj, hπ_eqv⟩ :=
    planar_vacatedDisk_quotient M hP Del hDel_ne es hes_in hind
  let a₀ : M'.Vertex := π ⟨t₀, ht0_out⟩
  let a₁ : M'.Vertex := π ⟨t₁, ht1_out⟩
  let a₂ : M'.Vertex := π ⟨t₂, ht2_out⟩
  obtain ⟨φ', hφ0, hφ1, hφ2⟩ := ihV M' hP' hV_lt a₀ a₁ a₂ c₀ c₁ c₂
    (hπ_adj ⟨t₀, ht0_out⟩ ⟨t₁, ht1_out⟩ ht01)
    (hπ_adj ⟨t₁, ht1_out⟩ ⟨t₂, ht2_out⟩ ht12)
    (hπ_adj ⟨t₂, ht2_out⟩ ⟨t₀, ht0_out⟩ ht20)
    hc01 hc12 hc20
  let f₀ : M.Vertex → H73Vertex := fun v =>
    if h : v ∉ Del then φ' (π ⟨v, h⟩) else baseH73 0
  refine ⟨f₀, fun x y hx hy hxy => ?_, fun x y hx hy heqv => ?_, ?_, ?_, ?_⟩
  · dsimp only [f₀]; rw [dite_eq_left hx, dite_eq_left hy]
    exact φ'.map_rel' (hπ_adj ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  · dsimp only [f₀]; rw [dite_eq_left hx, dite_eq_left hy]
    exact congrArg φ' (hπ_eqv ⟨x, hx⟩ ⟨y, hy⟩ heqv)
  · dsimp only [f₀]; rw [dite_eq_left ht0_out]; exact hφ0
  · dsimp only [f₀]; rw [dite_eq_left ht1_out]; exact hφ1
  · dsimp only [f₀]; rw [dite_eq_left ht2_out]; exact hφ2

/-! ### Part 3B: Minimal Counterexample Structure for Precolored-Triangle Extension (`min_counterexample_structure_T0`) -/

set_option maxHeartbeats 800000 in
private lemma min_counterexample_structure_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) (hV5 : 5 ≤ M.numVertices)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (ihE : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.IsSimpleMap → M'.numVertices = M.numVertices → M.numEdges < M'.numEdges →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂) :
    M.numComps = 1 ∧
    (∀ f : M.Face, M.faceDeg f = 3) ∧
    (∀ d : D, M.φ (M.φ (M.φ d)) = d) ∧
    (∀ v : M.Vertex, 4 ≤ M.vertexDeg v) ∧
    (∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v) ∧
    (∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j →
      (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀)))) := by
  have hD_ne : Nonempty D := by
    by_contra hE; rw [not_nonempty_iff] at hE
    have hV0 : M.numVertices = 0 := by
      have hcard := M.sum_vertex_deg_eq_two_edges
      have h2 := M.two_mul_numEdges_eq_card
      have h0 : Fintype.card D = 0 := Fintype.card_eq_zero
      have hpos : ∀ v : M.Vertex, 1 ≤ M.vertexDeg v := fun v => by
        obtain ⟨d, hd⟩ := orbitOf_surjective M.σ v
        exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
      have hle : M.numVertices ≤ ∑ v : M.Vertex, M.vertexDeg v := by
        calc M.numVertices = ∑ _v : M.Vertex, 1 := by simp [CombMap.numVertices, numOrbits]
          _ ≤ ∑ v : M.Vertex, M.vertexDeg v := Finset.sum_le_sum fun v _ => hpos v
      omega
    omega
  -- Helper: pull back any precolored extension along `addEdgeAtCornersH73`:
  have hadd_contra : ∀ {d₁ d₂ : D} (hne : d₁ ≠ d₂),
      (M.faceOf d₁ = M.faceOf d₂ ∨ M.compOf d₁ ≠ M.compOf d₂) →
      M.vertOf d₁ ≠ M.vertOf d₂ →
      ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₂) → False := by
    intro d₁ d₂ hne hcase hneV hna
    obtain ⟨hV', hE', _, _, _, _, _, _, hP'fn, _, hS'fn, ⟨ι, _, hι_adj⟩⟩ := addEdgeAtCornersH73_props M hne
    obtain ⟨φ', hφ0, hφ1, hφ2⟩ := ihE (addEdgeAtCornersH73 M d₁ d₂ hne) (hP'fn hP hcase)
      (hS'fn hS hneV hna) hV' (by omega) (ι t₀) (ι t₁) (ι t₂) c₀ c₁ c₂
      (hι_adj t₀ t₁ ht01) (hι_adj t₁ t₂ ht12) (hι_adj t₂ t₀ ht20) hc01 hc12 hc20
    exact hno ⟨⟨fun v => φ' (ι v), fun {u w} huv => φ'.map_rel' (hι_adj u w huv)⟩, hφ0, hφ1, hφ2⟩
  -- 1. Connected (`M.numComps = 1`):
  have hconn : M.numComps = 1 := by
    by_contra hne1
    obtain ⟨d₀⟩ := hD_ne
    have hpos : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
    have hex2 : ∃ d₁ : D, M.compOf d₁ ≠ M.compOf d₀ := by
      by_contra hall; push Not at hall
      have hsub : Subsingleton M.Comp := ⟨fun c₁ c₂ => by
        obtain ⟨x₁, rfl⟩ := M.compOf_surjective c₁; obtain ⟨x₂, rfl⟩ := M.compOf_surjective c₂
        exact (hall x₁).trans (hall x₂).symm⟩
      have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨d₁, hcd⟩ := hex2
    have hdne : d₁ ≠ d₀ := fun h => hcd (congrArg M.compOf h)
    have hvne : M.vertOf d₁ ≠ M.vertOf d₀ := fun h => hcd
      (M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h)))
    have hna : ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₀) := by
      rintro ⟨_, d, h1, h2⟩
      have hc1 : M.compOf d₁ = M.compOf d := M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h1.symm))
      have hc2 : M.compOf (M.α d) = M.compOf d₀ := M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h2))
      exact hcd (hc1.trans ((M.compOf_α d).symm.trans hc2))
    exact hadd_contra hdne (Or.inr hcd) hvne hna
  -- 2. Every vertex outside `T₀` has degree `≥ 4` (greedy extension for `deg ≤ 3`):
  have hdeg4_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 4 ≤ M.vertexDeg v := by
    intro v hv0 hv1 hv2
    by_contra hlt
    obtain ⟨f₀, hf₀prop, _, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV
      {v} (Finset.singleton_nonempty v) (Finset.notMem_singleton.mpr hv0.symm)
      (Finset.notMem_singleton.mpr hv1.symm) (Finset.notMem_singleton.mpr hv2.symm) []
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun u w _ _ heq hadj =>
        M.toSimpleGraph.ne_of_adj hadj (eqvGen_false_eq_h73 (fun _ _ ⟨_, hm, _⟩ => List.not_mem_nil hm) heq))
    let Nv : Finset M.Vertex := Finset.univ.filter fun w => M.toSimpleGraph.Adj v w
    have hNv_card : Nv.card ≤ 3 := by rw [card_neighbors_eq_vertexDeg_h73 M hS v]; omega
    let used : Finset (Fin 7 × Bool) := Nv.biUnion fun w => (f₀ w).1
    have hused_le : used.card ≤ 9 := by
      calc used.card ≤ ∑ w ∈ Nv, (f₀ w).1.card := Finset.card_biUnion_le
        _ = ∑ _w ∈ Nv, 3 := Finset.sum_congr rfl fun w _ => (f₀ w).2.1
        _ = 3 * Nv.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 9 := by omega
    have havail : 5 ≤ (Finset.univ \ used).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    obtain ⟨fv, hfv_sub⟩ := exists_h73_of_card_ge_five havail
    apply hno
    refine ⟨⟨fun u => if u = v then fv else f₀ u, fun {u w} huw => ?_⟩,
      by simp [hv0.symm, hf0], by simp [hv1.symm, hf1], by simp [hv2.symm, hf2]⟩
    by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := (M.toSimpleGraph.ne_of_adj huw).symm
      simp only [↓reduceIte, hwv]
      exact Finset.disjoint_left.mpr fun p hpf hpw =>
        (Finset.mem_sdiff.mp (hfv_sub hpf)).2 (Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩, hpw⟩)
    · by_cases hwv : w = v
      · subst hwv
        simp only [huv, ↓reduceIte]
        exact Finset.disjoint_right.mpr fun p hpf hpu =>
          (Finset.mem_sdiff.mp (hfv_sub hpf)).2 (Finset.mem_biUnion.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw.symm⟩, hpu⟩)
      · simp only [huv, hwv, ↓reduceIte]
        exact hf₀prop u w (Finset.notMem_singleton.mpr huv) (Finset.notMem_singleton.mpr hwv) huw
  -- Every vertex (including `T₀`) has degree `≥ 2` (needed for `simple_faceDeg_ge_three`):
  have hdeg2_all : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v := by
    intro v
    by_cases h0 : v = t₀
    · subst h0
      rw [← card_neighbors_eq_vertexDeg_h73 M hS v]
      have hsub : ({t₁, t₂} : Finset M.Vertex) ⊆ Finset.univ.filter (M.toSimpleGraph.Adj v) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht01⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht20.symm⟩
      calc 2 = ({t₁, t₂} : Finset M.Vertex).card := (Finset.card_pair (M.toSimpleGraph.ne_of_adj ht12)).symm
        _ ≤ _ := Finset.card_le_card hsub
    · by_cases h1 : v = t₁
      · subst h1
        rw [← card_neighbors_eq_vertexDeg_h73 M hS v]
        have hsub : ({t₀, t₂} : Finset M.Vertex) ⊆ Finset.univ.filter (M.toSimpleGraph.Adj v) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht01.symm⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht12⟩
        calc 2 = ({t₀, t₂} : Finset M.Vertex).card := (Finset.card_pair (M.toSimpleGraph.ne_of_adj ht20).symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      · by_cases h2 : v = t₂
        · subst h2
          rw [← card_neighbors_eq_vertexDeg_h73 M hS v]
          have hsub : ({t₀, t₁} : Finset M.Vertex) ⊆ Finset.univ.filter (M.toSimpleGraph.Adj v) := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht20⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht12.symm⟩
          calc 2 = ({t₀, t₁} : Finset M.Vertex).card := (Finset.card_pair (M.toSimpleGraph.ne_of_adj ht01)).symm
            _ ≤ _ := Finset.card_le_card hsub
        · have := hdeg4_out v h0 h1 h2; omega
  -- 3. Simple face boundaries:
  have hface_simple : ∀ d₁ d₂ : D, M.faceOf d₁ = M.faceOf d₂ → M.vertOf d₁ = M.vertOf d₂ → d₁ = d₂ := by
    intro d₁ d₂ hf hv
    by_contra hdne
    obtain ⟨_, _, hvert', hve0, hve1, hφe0, hφe1, _, hP'fn, hC'fn, _, _⟩ := addEdgeAtCornersH73_props M hdne
    let M' := addEdgeAtCornersH73 M d₁ d₂ hdne
    have hP' : M'.IsPlanarMap := hP'fn hP (Or.inl hf)
    have hC' : M'.numComps = 1 := (hC'fn hf).trans hconn
    have hv01 : M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inr true) :=
      hve0.trans (((hvert' d₁ d₂).mpr hv).trans hve1.symm)
    obtain ⟨U, hU_cyc, hU_wall, _, hU_sep⟩ := simple_dicycle_dual_dicut_separation M' hC' hP' (m := 1) le_rfl
      (fun _ => Sum.inr false) (fun k => by fin_cases k; exact hv01.symm)
      (fun i j _ => by fin_cases i; fin_cases j; rfl) (fun i j h => by cases h)
    have hf_d2_in : M'.faceOf (Sum.inl d₂) ∈ U := by
      have h1 : M'.faceOf (M'.φ (Sum.inr false)) = M'.faceOf (Sum.inr false) := orbitOf_apply M'.φ _
      rw [hφe0] at h1; rw [h1]; exact (hU_cyc 0).1
    have hf_d1_out : M'.faceOf (Sum.inl d₁) ∉ U := by
      have h1 : M'.faceOf (M'.φ (Sum.inr true)) = M'.faceOf (Sum.inr true) := orbitOf_apply M'.φ _
      rw [hφe1] at h1; rw [h1]; exact (hU_cyc 0).2
    have hαd2_in : M'.faceOf (M'.α (Sum.inl d₂)) ∈ U :=
      (hU_wall (Sum.inl d₂) (fun _ h => by cases h) (fun _ h => by cases h)).mp hf_d2_in
    have hαd1_out : M'.faceOf (M'.α (Sum.inl d₁)) ∉ U := fun h =>
      hf_d1_out ((hU_wall (Sum.inl d₁) (fun _ h => by cases h) (fun _ h => by cases h)).mpr h)
    have hnot_c2 : ∀ k : Fin 1, M'.vertOf (M'.α (Sum.inl d₂)) ≠ M'.vertOf (Sum.inr false) := fun _ h =>
      hS.1 d₂ ((hvert' d₂ (M.α d₂)).mp (hve1.symm.trans (hv01.symm.trans h.symm)))
    have hnot_c1 : ∀ k : Fin 1, M'.vertOf (M'.α (Sum.inl d₁)) ≠ M'.vertOf (Sum.inr false) := fun _ h =>
      hS.1 d₁ ((hvert' d₁ (M.α d₁)).mp (hve0.symm.trans h.symm))
    obtain ⟨hne_u', hna_u'⟩ := hU_sep (M'.α (Sum.inl d₂)) (M'.α (Sum.inl d₁)) hnot_c2 hnot_c1 hαd2_in hαd1_out
    have hvφ : ∀ d : D, M.vertOf (M.φ d) = M.vertOf (M.α d) := fun d => by
      rw [CombMap.φ_apply, CombMap.vertOf, CombMap.vertOf, orbitOf_eq_iff]; exact ⟨1, by simp⟩
    have hne_u : M.vertOf (M.φ d₂) ≠ M.vertOf (M.φ d₁) := fun h =>
      hne_u' ((hvert' (M.α d₂) (M.α d₁)).mpr ((hvφ d₂).symm.trans (h.trans (hvφ d₁))))
    have hna_u : ¬ M.toSimpleGraph.Adj (M.vertOf (M.φ d₂)) (M.vertOf (M.φ d₁)) := by
      rintro ⟨_, e, he2, he1⟩
      exact hna_u' ⟨hne_u', Sum.inl e, (hvert' e (M.α d₂)).mpr (he2.trans (hvφ d₂)),
        (hvert' (M.α e) (M.α d₁)).mpr (he1.trans (hvφ d₁))⟩
    have hdφ_ne : M.φ d₂ ≠ M.φ d₁ := fun h => hne_u (congrArg M.vertOf h)
    have hfφ : M.faceOf (M.φ d₂) = M.faceOf (M.φ d₁) := by
      rw [CombMap.faceOf, CombMap.faceOf, orbitOf_apply, orbitOf_apply]; exact hf.symm
    exact hadd_contra hdφ_ne (Or.inl hfφ) hne_u hna_u
  -- 4. Triangulation (`faceDeg f = 3` and `φ³ = id`):
  have hface3 : ∀ f : M.Face, M.faceDeg f = 3 := by
    intro f
    have hge3 : 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS hdeg2_all f
    by_contra hne3
    have hge4 : 4 ≤ M.faceDeg f := by omega
    obtain ⟨d₀, rfl⟩ := orbitOf_surjective M.φ f
    have horb := orbit_pow_bijection M.φ d₀
    have hm4 : 4 ≤ orbitSize M.φ (orbitOf M.φ d₀) := hge4
    let fd (i : Fin 4) : D := (M.φ ^ i.1) d₀
    have hfd_inj : Function.Injective fd := fun i j h => by
      have := horb.1 (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have hfd_face : ∀ i : Fin 4, M.faceOf (fd i) = M.faceOf d₀ := fun i =>
      (horb.2.2 (fd i)).mpr ⟨⟨i.1, by omega⟩, rfl⟩
    have hv_inj : Function.Injective (fun i : Fin 4 => M.vertOf (fd i)) := fun i j h =>
      hfd_inj (hface_simple _ _ ((hfd_face i).trans (hfd_face j).symm) h)
    have hφ01 : M.φ (fd 0) = fd 1 := by simp [fd]
    have hφ23 : M.φ (fd 2) = fd 3 := by dsimp only [fd]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl
    have hadj02 : M.toSimpleGraph.Adj (M.vertOf (fd 0)) (M.vertOf (fd 2)) := by
      by_contra hna
      exact hadd_contra (show fd 0 ≠ fd 2 from fun h => absurd (hfd_inj h) (by decide))
        (Or.inl ((hfd_face 0).trans (hfd_face 2).symm))
        (fun h => absurd (hv_inj h) (by decide)) hna
    have hadj13 : M.toSimpleGraph.Adj (M.vertOf (fd 1)) (M.vertOf (fd 3)) := by
      by_contra hna
      exact hadd_contra (show fd 1 ≠ fd 3 from fun h => absurd (hfd_inj h) (by decide))
        (Or.inl ((hfd_face 1).trans (hfd_face 3).symm))
        (fun h => absurd (hv_inj h) (by decide)) hna
    obtain ⟨_, e02, he02_s, he02_t⟩ := hadj02
    have hne02 : fd 0 ≠ fd 2 := fun h => absurd (hfd_inj h) (by decide)
    obtain ⟨_, _, hvert', hve0, hve1, hφe0, hφe1, hφinl, hP'fn, hC'fn, _, _⟩ := addEdgeAtCornersH73_props M hne02
    let M' := addEdgeAtCornersH73 M (fd 0) (fd 2) hne02
    have hP' : M'.IsPlanarMap := hP'fn hP (Or.inl ((hfd_face 0).trans (hfd_face 2).symm))
    have hC' : M'.numComps = 1 := (hC'fn ((hfd_face 0).trans (hfd_face 2).symm)).trans hconn
    let cyc : Fin 2 → D ⊕ Bool := ![Sum.inr false, Sum.inl (M.α e02)]
    obtain ⟨U, hU_cyc, _, _, hU_sep⟩ := simple_dicycle_dual_dicut_separation M' hC' hP' (m := 2) (by omega) cyc
      (fun k => by
        fin_cases k
        · change M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inl (M.α e02))
          exact hve1.trans ((hvert' (fd 2) (M.α e02)).mpr he02_t.symm)
        · change M'.vertOf (Sum.inl (M.α (M.α e02))) = M'.vertOf (Sum.inr false)
          rw [M.α_invol]; exact ((hvert' e02 (fd 0)).mpr he02_s).trans hve0.symm)
      (fun i j h => by
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso; change M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inl (M.α e02)) at h
          have := (hvert' (fd 0) (M.α e02)).mp (hve0.symm.trans h)
          exact absurd (hv_inj (this.trans he02_t)) (by decide)
        · exfalso; change M'.vertOf (Sum.inl (M.α e02)) = M'.vertOf (Sum.inr false) at h
          have := (hvert' (fd 0) (M.α e02)).mp (hve0.symm.trans h.symm)
          exact absurd (hv_inj (this.trans he02_t)) (by decide)
        · rfl)
      (fun i j h => by
        fin_cases i <;> fin_cases j <;> simp [cyc, M', addEdgeAtCornersH73] at h
        exact M.α_ne e02 h.symm)
    have hfd3_in : M'.faceOf (Sum.inl (fd 3)) ∈ U := by
      have h2 : M'.φ (Sum.inl (fd 2)) = Sum.inl (fd 3) := by
        rw [hφinl (fd 2), hφ23]
        have hn0 : fd 3 ≠ fd 0 := fun h => absurd (hfd_inj h) (by decide)
        have hn2 : fd 3 ≠ fd 2 := fun h => absurd (hfd_inj h) (by decide)
        simp [hn0, hn2]
      have hf3 : M'.faceOf (Sum.inl (fd 3)) = M'.faceOf (Sum.inr false) := by
        calc M'.faceOf (Sum.inl (fd 3)) = M'.faceOf (M'.φ (Sum.inl (fd 2))) := by rw [h2]
          _ = M'.faceOf (Sum.inl (fd 2)) := orbitOf_apply M'.φ _
          _ = M'.faceOf (M'.φ (Sum.inr false)) := by rw [hφe0]
          _ = M'.faceOf (Sum.inr false) := orbitOf_apply M'.φ _
      rw [hf3]; exact (hU_cyc 0).1
    have hfd1_out : M'.faceOf (Sum.inl (fd 1)) ∉ U := by
      have h2 : M'.φ (Sum.inl (fd 0)) = Sum.inl (fd 1) := by
        rw [hφinl (fd 0), hφ01]
        have hn0 : fd 1 ≠ fd 0 := fun h => absurd (hfd_inj h) (by decide)
        have hn2 : fd 1 ≠ fd 2 := fun h => absurd (hfd_inj h) (by decide)
        simp [hn0, hn2]
      have hf1 : M'.faceOf (Sum.inl (fd 1)) = M'.faceOf (Sum.inr true) := by
        calc M'.faceOf (Sum.inl (fd 1)) = M'.faceOf (M'.φ (Sum.inl (fd 0))) := by rw [h2]
          _ = M'.faceOf (Sum.inl (fd 0)) := orbitOf_apply M'.φ _
          _ = M'.faceOf (M'.φ (Sum.inr true)) := by rw [hφe1]
          _ = M'.faceOf (Sum.inr true) := orbitOf_apply M'.φ _
      rw [hf1]; exact (hU_cyc 0).2
    have hnot3 : ∀ k : Fin 2, M'.vertOf (Sum.inl (fd 3)) ≠ M'.vertOf (cyc k) := fun k h => by
      fin_cases k
      · exact absurd (hv_inj ((hvert' (fd 3) (fd 0)).mp (h.trans hve0))) (by decide)
      · exact absurd (hv_inj (((hvert' (fd 3) (M.α e02)).mp h).trans he02_t)) (by decide)
    have hnot1 : ∀ k : Fin 2, M'.vertOf (Sum.inl (fd 1)) ≠ M'.vertOf (cyc k) := fun k h => by
      fin_cases k
      · exact absurd (hv_inj ((hvert' (fd 1) (fd 0)).mp (h.trans hve0))) (by decide)
      · exact absurd (hv_inj (((hvert' (fd 1) (M.α e02)).mp h).trans he02_t)) (by decide)
    obtain ⟨hne31, hna31⟩ := hU_sep (Sum.inl (fd 3)) (Sum.inl (fd 1)) hnot3 hnot1 hfd3_in hfd1_out
    obtain ⟨_, e13, he13_s, he13_t⟩ := hadj13
    exact hna31 ⟨hne31, Sum.inl (M.α e13), (hvert' (M.α e13) (fd 3)).mpr he13_t,
      by change M'.vertOf (Sum.inl (M.α (M.α e13))) = _; rw [M.α_invol]; exact (hvert' e13 (fd 1)).mpr he13_s⟩
  have hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d := triangulation_phi_cubed M hface3
  -- 5. No separating triangle (gluing directly on the common triangle `C`, ZERO `K₃`-transitivity!):
  have hno_sep_tri : ∀ (c : Fin 3 → D),
      (∀ k : Fin 3, M.vertOf (M.α (c k)) = M.vertOf (c ⟨(k.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)) →
      Function.Injective (fun k => M.vertOf (c k)) →
      ∀ U : Finset M.Face,
        (∀ k : Fin 3, M.faceOf (c k) ∈ U ∧ M.faceOf (M.α (c k)) ∉ U) →
        (∀ x : D, (∀ k : Fin 3, x ≠ c k) → (∀ k : Fin 3, M.α x ≠ c k) → (M.faceOf x ∈ U ↔ M.faceOf (M.α x) ∈ U)) →
        (∀ x y : D, M.vertOf x = M.vertOf y → (∀ k : Fin 3, M.vertOf x ≠ M.vertOf (c k)) → (M.faceOf x ∈ U ↔ M.faceOf y ∈ U)) →
        (∀ x y : D, (∀ k : Fin 3, M.vertOf x ≠ M.vertOf (c k)) → (∀ k : Fin 3, M.vertOf y ≠ M.vertOf (c k)) →
          M.faceOf x ∈ U → M.faceOf y ∉ U → M.vertOf x ≠ M.vertOf y ∧ ¬ M.toSimpleGraph.Adj (M.vertOf x) (M.vertOf y)) →
        ¬ ((∃ x : D, (∀ k : Fin 3, M.vertOf x ≠ M.vertOf (c k)) ∧ M.faceOf x ∈ U) ∧
           (∃ y : D, (∀ k : Fin 3, M.vertOf y ≠ M.vertOf (c k)) ∧ M.faceOf y ∉ U)) := by
    rintro c hc_step hc_inj U _ _ hU_rot hU_sep ⟨⟨x_in, hx_not, hx_U⟩, ⟨x_out, hy_not, hy_U⟩⟩
    let Vin : Finset M.Vertex := Finset.univ.filter fun v =>
      (∀ k : Fin 3, v ≠ M.vertOf (c k)) ∧ ∃ x : D, M.vertOf x = v ∧ M.faceOf x ∈ U
    let Vout : Finset M.Vertex := Finset.univ.filter fun v =>
      (∀ k : Fin 3, v ≠ M.vertOf (c k)) ∧ ∃ y : D, M.vertOf y = v ∧ M.faceOf y ∉ U
    have hVin_ne : Vin.Nonempty := ⟨M.vertOf x_in, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_not, x_in, rfl, hx_U⟩⟩
    have hVout_ne : Vout.Nonempty := ⟨M.vertOf x_out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_not, x_out, rfl, hy_U⟩⟩
    have hc_not_in : ∀ k : Fin 3, M.vertOf (c k) ∉ Vin := fun k h => (Finset.mem_filter.mp h).2.1 k rfl
    have hc_not_out : ∀ k : Fin 3, M.vertOf (c k) ∉ Vout := fun k h => (Finset.mem_filter.mp h).2.1 k rfl
    have hc_adj : ∀ i j : Fin 3, i ≠ j → M.toSimpleGraph.Adj (M.vertOf (c i)) (M.vertOf (c j)) := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 0, rfl, hc_step 0⟩
      · exact ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 2, rfl, hc_step 2⟩).symm
      · exact ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 0, rfl, hc_step 0⟩).symm
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 1, rfl, hc_step 1⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 2, rfl, hc_step 2⟩
      · exact ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 1, rfl, hc_step 1⟩).symm
    have hno_cross : ∀ u ∈ Vin, ∀ w ∈ Vout, ¬ M.toSimpleGraph.Adj u w := fun u hu w hw => by
      rcases (Finset.mem_filter.mp hu).2 with ⟨hunot, x, rfl, hxU⟩
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwnot, y, rfl, hyU⟩
      exact (hU_sep x y hunot hwnot hxU hyU).2
    have hnot_in_not_out : ∀ v : M.Vertex, v ∉ Vout → v ∉ Vin → ∃ k : Fin 3, v = M.vertOf (c k) := fun v hnoO hnoI => by
      by_contra hnone; push Not at hnone
      obtain ⟨d, hd⟩ := orbitOf_surjective M.σ v
      by_cases hfU : M.faceOf d ∈ U
      · exact hnoI (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnone, d, hd, hfU⟩)
      · exact hnoO (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnone, d, hd, hfU⟩)
    have hdisj_IO : Disjoint Vin Vout := Finset.disjoint_left.mpr fun v hI hO => by
      rcases (Finset.mem_filter.mp hI).2 with ⟨hnot, x, hxv, hxU⟩
      rcases (Finset.mem_filter.mp hO).2 with ⟨_, y, hyv, hyU⟩
      exact hyU ((hU_rot x y (hxv.trans hyv.symm) (hxv.symm ▸ hnot)).mp hxU)
    -- `T₀` is a clique, so it is disjoint from `Vout` OR disjoint from `Vin`!
    have hT0_side : (t₀ ∉ Vout ∧ t₁ ∉ Vout ∧ t₂ ∉ Vout) ∨ (t₀ ∉ Vin ∧ t₁ ∉ Vin ∧ t₂ ∉ Vin) := by
      by_cases ho0 : t₀ ∈ Vout
      · right; exact ⟨Finset.disjoint_right.mp hdisj_IO ho0,
          fun hi1 => hno_cross t₁ hi1 t₀ ho0 ht01.symm, fun hi2 => hno_cross t₂ hi2 t₀ ho0 ht20⟩
      · by_cases ho1 : t₁ ∈ Vout
        · right; exact ⟨fun hi0 => hno_cross t₀ hi0 t₁ ho1 ht01,
            Finset.disjoint_right.mp hdisj_IO ho1, fun hi2 => hno_cross t₂ hi2 t₁ ho1 ht12.symm⟩
        · by_cases ho2 : t₂ ∈ Vout
          · right; exact ⟨fun hi0 => hno_cross t₀ hi0 t₂ ho2 ht20.symm,
              fun hi1 => hno_cross t₁ hi1 t₂ ho2 ht12, Finset.disjoint_right.mp hdisj_IO ho2⟩
          · left; exact ⟨ho0, ho1, ho2⟩
    have hnil_ind : ∀ (Del : Finset M.Vertex) (x y : M.Vertex), x ∉ Del → y ∉ Del →
        dartListEqv M [] x y → ¬ M.toSimpleGraph.Adj x y := fun _ _ _ _ _ heq hadj =>
      M.toSimpleGraph.ne_of_adj hadj (eqvGen_false_eq_h73 (fun _ _ ⟨_, hm, _⟩ => List.not_mem_nil hm) heq)
    rcases hT0_side with ⟨ht0O, ht1O, ht2O⟩ | ⟨ht0I, ht1I, ht2I⟩
    · -- `T₀ ⊆ V \ Vout`: first color `V \ Vout` extending `(T₀, c)`, then extend `V \ Vin` from `C`!
      obtain ⟨f₁, hf₁prop, _, hf₁0, hf₁1, hf₁2⟩ := planar_dartList_contraction_precolored_H73 M hP
        t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV
        Vout hVout_ne ht0O ht1O ht2O [] (fun _ h => False.elim (List.not_mem_nil h)) (hnil_ind Vout)
      obtain ⟨f₂, hf₂prop, _, hf₂0, hf₂1, hf₂2⟩ := planar_dartList_contraction_precolored_H73 M hP
        (M.vertOf (c 0)) (M.vertOf (c 1)) (M.vertOf (c 2))
        (f₁ (M.vertOf (c 0))) (f₁ (M.vertOf (c 1))) (f₁ (M.vertOf (c 2)))
        (hc_adj 0 1 (by decide)) (hc_adj 1 2 (by decide)) (hc_adj 2 0 (by decide))
        (hf₁prop _ _ (hc_not_out 0) (hc_not_out 1) (hc_adj 0 1 (by decide)))
        (hf₁prop _ _ (hc_not_out 1) (hc_not_out 2) (hc_adj 1 2 (by decide)))
        (hf₁prop _ _ (hc_not_out 2) (hc_not_out 0) (hc_adj 2 0 (by decide))) ihV
        Vin hVin_ne (hc_not_in 0) (hc_not_in 1) (hc_not_in 2) []
        (fun _ h => False.elim (List.not_mem_nil h)) (hnil_ind Vin)
      have hf₂_eq : ∀ k : Fin 3, f₂ (M.vertOf (c k)) = f₁ (M.vertOf (c k)) := fun k => by
        fin_cases k <;> [exact hf₂0; exact hf₂1; exact hf₂2]
      apply hno
      refine ⟨⟨fun v => if v ∈ Vout then f₂ v else f₁ v, fun {u w} huw => ?_⟩,
        by simp [ht0O, hf₁0], by simp [ht1O, hf₁1], by simp [ht2O, hf₁2]⟩
      by_cases huO : u ∈ Vout <;> by_cases hwO : w ∈ Vout
      · simp only [huO, hwO, ↓reduceIte]
        exact hf₂prop u w (Finset.disjoint_right.mp hdisj_IO huO) (Finset.disjoint_right.mp hdisj_IO hwO) huw
      · simp only [huO, hwO, ↓reduceIte]
        by_cases hwI : w ∈ Vin
        · exact False.elim (hno_cross w hwI u huO huw.symm)
        · obtain ⟨k, rfl⟩ := hnot_in_not_out w hwO hwI
          rw [← hf₂_eq k]
          exact hf₂prop u _ (Finset.disjoint_right.mp hdisj_IO huO) (hc_not_in k) huw
      · simp only [huO, hwO, ↓reduceIte]
        by_cases huI : u ∈ Vin
        · exact False.elim (hno_cross u huI w hwO huw)
        · obtain ⟨k, rfl⟩ := hnot_in_not_out u huO huI
          rw [← hf₂_eq k]
          exact hf₂prop _ w (hc_not_in k) (Finset.disjoint_right.mp hdisj_IO hwO) huw
      · simp only [huO, hwO, ↓reduceIte]
        exact hf₁prop u w huO hwO huw
    · -- `T₀ ⊆ V \ Vin`: symmetric!
      obtain ⟨f₂, hf₂prop, _, hf₂0, hf₂1, hf₂2⟩ := planar_dartList_contraction_precolored_H73 M hP
        t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV
        Vin hVin_ne ht0I ht1I ht2I [] (fun _ h => False.elim (List.not_mem_nil h)) (hnil_ind Vin)
      obtain ⟨f₁, hf₁prop, _, hf₁0, hf₁1, hf₁2⟩ := planar_dartList_contraction_precolored_H73 M hP
        (M.vertOf (c 0)) (M.vertOf (c 1)) (M.vertOf (c 2))
        (f₂ (M.vertOf (c 0))) (f₂ (M.vertOf (c 1))) (f₂ (M.vertOf (c 2)))
        (hc_adj 0 1 (by decide)) (hc_adj 1 2 (by decide)) (hc_adj 2 0 (by decide))
        (hf₂prop _ _ (hc_not_in 0) (hc_not_in 1) (hc_adj 0 1 (by decide)))
        (hf₂prop _ _ (hc_not_in 1) (hc_not_in 2) (hc_adj 1 2 (by decide)))
        (hf₂prop _ _ (hc_not_in 2) (hc_not_in 0) (hc_adj 2 0 (by decide))) ihV
        Vout hVout_ne (hc_not_out 0) (hc_not_out 1) (hc_not_out 2) []
        (fun _ h => False.elim (List.not_mem_nil h)) (hnil_ind Vout)
      have hf₁_eq : ∀ k : Fin 3, f₁ (M.vertOf (c k)) = f₂ (M.vertOf (c k)) := fun k => by
        fin_cases k <;> [exact hf₁0; exact hf₁1; exact hf₁2]
      apply hno
      refine ⟨⟨fun v => if v ∈ Vin then f₁ v else f₂ v, fun {u w} huw => ?_⟩,
        by simp [ht0I, hf₂0], by simp [ht1I, hf₂1], by simp [ht2I, hf₂2]⟩
      by_cases huI : u ∈ Vin <;> by_cases hwI : w ∈ Vin
      · simp only [huI, hwI, ↓reduceIte]
        exact hf₁prop u w (Finset.disjoint_left.mp hdisj_IO huI) (Finset.disjoint_left.mp hdisj_IO hwI) huw
      · simp only [huI, hwI, ↓reduceIte]
        by_cases hwO : w ∈ Vout
        · exact False.elim (hno_cross u huI w hwO huw)
        · obtain ⟨k, rfl⟩ := hnot_in_not_out w hwO hwI
          rw [← hf₁_eq k]
          exact hf₁prop u _ (Finset.disjoint_left.mp hdisj_IO huI) (hc_not_out k) huw
      · simp only [huI, hwI, ↓reduceIte]
        by_cases huO : u ∈ Vout
        · exact False.elim (hno_cross w hwI u huO huw.symm)
        · obtain ⟨k, rfl⟩ := hnot_in_not_out u huO huI
          rw [← hf₁_eq k]
          exact hf₁prop _ w (hc_not_out k) (Finset.disjoint_left.mp hdisj_IO hwI) huw
      · simp only [huI, hwI, ↓reduceIte]
        exact hf₂prop u w huI hwI huw
  -- 6. ALL vertices (including `T₀`) have degree `≥ 4` (since `|V| ≥ 5` and no separating triangle!):
  have hdeg4_all : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v := by
    intro v
    by_contra hlt
    have h23 : M.vertexDeg v = 2 ∨ M.vertexDeg v = 3 := by have := hdeg2_all v; omega
    obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
    have hdv : M.vertOf d₀ = v := hd₀
    have hσ_of_φ2 : ∀ x : D, M.σ x = M.α (M.φ (M.φ x)) := fun x => by
      have h1 := hφ3 x
      have h2 : M.σ (M.φ (M.φ (M.φ x))) = M.σ x := congrArg M.σ h1
      rw [CombMap.φ_apply, perm_apply_inv_h73] at h2
      exact h2.symm
    rcases h23 with hv2 | hv3
    · -- `deg v = 2` forces a closed `K₃` component (`|V| ≤ 3 < 5`)!
      have hd0_2 : M.vertexDeg (M.vertOf d₀) = 2 := hdv.symm ▸ hv2
      let r0 := d₀
      let r1 := M.σ d₀
      have hσ1 : M.σ r1 = r0 := by
        have hfix : (M.σ ^ 2) d₀ = d₀ := by
          have := (orbit_pow_bijection M.σ d₀).2.1
          change (M.σ ^ M.vertexDeg (M.vertOf d₀)) d₀ = d₀ at this; rwa [hd0_2] at this
        simpa [r0, r1, pow_two, Equiv.Perm.mul_apply] using hfix
      have hσi0 : M.σ⁻¹ r0 = r1 := M.σ.injective (by rw [perm_apply_inv_h73, hσ1])
      have hσi1 : M.σ⁻¹ r1 = r0 := M.σ.injective (by rw [perm_apply_inv_h73])
      let e := M.σ (M.α r0)
      have ht0 := triangulation_ring_step M hS hφ3 r0
      have ht1 := triangulation_ring_step M hS hφ3 r1
      have he_eq : M.σ⁻¹ (M.α r0) = e := by
        have hv_l : M.vertOf (M.σ⁻¹ (M.α r0)) = M.vertOf e := by
          rw [show M.vertOf (M.σ⁻¹ (M.α r0)) = M.vertOf (M.α r0) from
            (M.vertOf_σ (M.σ⁻¹ (M.α r0))).symm.trans (by rw [perm_apply_inv_h73])]
          exact (M.vertOf_σ (M.α r0)).symm
        exact hS.2 _ _ hv_l (ht0.1.trans ((by rw [hσi0] : M.vertOf (M.α r1) = M.vertOf (M.α (M.σ⁻¹ r0))).trans ht0.2.1.symm))
      have hσe : M.σ e = M.α r0 := by rw [← he_eq, perm_apply_inv_h73]
      have hαe_eq1 : M.σ⁻¹ (M.α r1) = M.α e := by
        have hv_l : M.vertOf (M.σ⁻¹ (M.α r1)) = M.vertOf (M.α e) := by
          rw [show M.vertOf (M.σ⁻¹ (M.α r1)) = M.vertOf (M.α r1) from
            (M.vertOf_σ (M.σ⁻¹ (M.α r1))).symm.trans (by rw [perm_apply_inv_h73])]
          exact (by rw [hσi0] at ht0; exact ht0.2.1.symm)
        have hv_r : M.vertOf (M.α (M.σ⁻¹ (M.α r1))) = M.vertOf (M.α (M.α e)) := by
          rw [ht1.1, hσ1, M.α_invol]; exact (M.vertOf_σ (M.α r0)).symm
        exact hS.2 _ _ hv_l hv_r
      have hαe_eq2 : M.σ (M.α r1) = M.α e := by
        have hv_l : M.vertOf (M.σ (M.α r1)) = M.vertOf (M.α e) := by
          rw [M.vertOf_σ]
          exact (by rw [hσi0] at ht0; exact ht0.2.1.symm)
        have hv_r : M.vertOf (M.α (M.σ (M.α r1))) = M.vertOf (M.α (M.α e)) := by
          rw [ht1.2.1, hσi1, M.α_invol]; exact (M.vertOf_σ (M.α r0)).symm
        exact hS.2 _ _ hv_l hv_r
      have hσαe : M.σ (M.α e) = M.α r1 := by rw [← hαe_eq1, perm_apply_inv_h73]
      let K6 : Finset D := {r0, r1, M.α r0, e, M.α r1, M.α e}
      have hK6_σ : ∀ d : D, d ∈ K6 ↔ M.σ d ∈ K6 := fun d => by
        have hfw : ∀ x ∈ K6, M.σ x ∈ K6 := fun x hx => by
          simp only [K6, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hσ1
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inl hσe))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hαe_eq2))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hσαe))))
        refine ⟨hfw d, fun hσd => ?_⟩
        have hinv_mem : ∀ x ∈ K6, M.σ⁻¹ x ∈ K6 := fun x hx => by
          simp only [K6, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl hσi0)
          · exact Or.inl hσi1
          · exact Or.inr (Or.inr (Or.inr (Or.inl he_eq)))
          · exact Or.inr (Or.inr (Or.inl (perm_inv_apply_h73 M.σ (M.α r0))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hαe_eq1))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hαe_eq2, perm_inv_apply_h73])))))
        simpa [perm_inv_apply_h73] using hinv_mem (M.σ d) hσd
      have hK6_α : ∀ d : D, d ∈ K6 ↔ M.α d ∈ K6 := fun d => by
        have hfw : ∀ x ∈ K6, M.α x ∈ K6 := fun x hx => by
          simp only [K6, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (M.α_invol r0)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inl (M.α_invol r1))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (M.α_invol e))))
        exact ⟨hfw d, fun hαd => by simpa [M.α_invol] using hfw (M.α d) hαd⟩
      have hsub3 : (Finset.univ : Finset M.Vertex) ⊆ {v, M.vertOf (M.α r0), M.vertOf (M.α r1)} := by
        intro w _
        obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ w
        have hsubC : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (by unfold CombMap.numComps at hconn; omega)
        have hrel : M.compRel r0 d := M.compOf_eq_iff.mp (hsubC.elim _ _)
        have hdK : d ∈ K6 := (M.compRel_invariant hK6_σ hK6_α hrel).mp (by simp [K6])
        simp only [K6, Finset.mem_insert, Finset.mem_singleton] at hdK
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hdK with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl hdv
        · exact Or.inl ((M.vertOf_σ d₀).trans hdv)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl (M.vertOf_σ (M.α r0)))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr (by rw [hσi0] at ht0; exact ht0.2.1))
      have hcard3 : M.numVertices ≤ 3 :=
        (Finset.card_le_card hsub3).trans (card_le_three_of_sub_h73 Finset.Subset.rfl)
      omega
    · -- `deg v = 3`: facial boundary `cyc k = M.φ (r k)` is either a separating triangle or `K₄` (`|V| ≤ 4 < 5`)!
      have hd0_3 : M.vertexDeg (M.vertOf d₀) = 3 := hdv.symm ▸ hv3
      let r (k : Fin 3) : D := (M.σ ^ k.1) d₀
      let u (k : Fin 3) : M.Vertex := M.vertOf (M.α (r k))
      let cyc (k : Fin 3) : D := M.φ (r k)
      have hr_vert : ∀ k : Fin 3, M.vertOf (r k) = v := fun k => (orbit_pow_mem_vertOf_h73 M d₀ hd0_3 k).trans hdv
      have hu_inj : Function.Injective u := fun a b h =>
        orbit_pow_inj_of_deg_h73 M d₀ hd0_3 (hS.2 (r a) (r b) ((hr_vert a).trans (hr_vert b).symm) h)
      have hu_ne_v : ∀ k : Fin 3, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
      have hσ_r : ∀ k : Fin 3, M.σ (r k) = r ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩ := fun k => by
        simpa [r] using sigma_pow_shift M d₀ hd0_3 k.1 1
      have hcyc_vert : ∀ k : Fin 3, M.vertOf (cyc k) = u k := fun k => by
        dsimp only [cyc]; rw [CombMap.φ_apply]
        exact (M.vertOf_σ (M.σ⁻¹ (M.α (r k)))).symm.trans (by rw [perm_apply_inv_h73])
      have hcyc_step : ∀ k : Fin 3, M.vertOf (M.α (cyc k)) = M.vertOf (cyc ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩) := fun k => by
        rw [hcyc_vert]; dsimp only [cyc]; rw [CombMap.φ_apply]
        exact (triangulation_ring_step M hS hφ3 (r k)).1.trans (congrArg (fun z => M.vertOf (M.α z)) (hσ_r k))
      have hcyc_inj : Function.Injective (fun k => M.vertOf (cyc k)) := fun a b h =>
        hu_inj ((hcyc_vert a).symm.trans (h.trans (hcyc_vert b)))
      have hcyc_no_opp : ∀ a b : Fin 3, cyc a ≠ M.α (cyc b) := fun a b h => by
        have h1 := hcyc_inj ((congrArg M.vertOf h).trans (hcyc_step b))
        have h2 := hcyc_inj ((congrArg M.vertOf (by rw [← M.α_invol (cyc b), ← h])).symm.trans (hcyc_step a))
        fin_cases a <;> fin_cases b <;> simp at h1 h2
      obtain ⟨U, hU_cyc, hU_wall, hU_rot, hU_sep⟩ :=
        simple_dicycle_dual_dicut_separation M hconn hP (m := 3) (by omega) cyc hcyc_step hcyc_inj hcyc_no_opp
      have hr0_in : M.faceOf (r 0) ∈ U := by
        have hf : M.faceOf (cyc 0) = M.faceOf (r 0) := orbitOf_apply M.φ (r 0)
        rw [← hf]; exact (hU_cyc 0).1
      have hr0_not : ∀ k : Fin 3, M.vertOf (r 0) ≠ M.vertOf (cyc k) := fun k h =>
        hu_ne_v k ((hcyc_vert k).symm.trans (h.symm.trans (hr_vert 0)))
      let x_out : D := M.φ (M.φ (M.α (cyc 0)))
      have hx_face : M.faceOf x_out = M.faceOf (M.α (cyc 0)) := by
        dsimp only [x_out]; rw [CombMap.faceOf, orbitOf_apply, orbitOf_apply]; rfl
      have hx_out_U : M.faceOf x_out ∉ U := hx_face.symm ▸ (hU_cyc 0).2
      have hx_ne0 : M.vertOf x_out ≠ u 0 := by
        intro h
        have hv1 : M.vertOf (M.φ (M.α (cyc 0))) = u 0 := by
          rw [CombMap.φ_apply]
          have h1 : M.vertOf (M.σ⁻¹ (M.α (M.α (cyc 0)))) = M.vertOf (cyc 0) := by
            rw [M.α_invol]
            exact (M.vertOf_σ (M.σ⁻¹ (cyc 0))).symm.trans (by rw [perm_apply_inv_h73])
          exact h1.trans (hcyc_vert 0)
        have hfeq : M.faceOf x_out = M.faceOf (M.φ (M.α (cyc 0))) := by
          dsimp only [x_out]; rw [CombMap.faceOf, orbitOf_apply]; rfl
        have hd_eq : x_out = M.φ (M.α (cyc 0)) := hface_simple _ _ hfeq (h.trans hv1.symm)
        have hfix : M.φ (M.α (cyc 0)) = M.α (cyc 0) := M.φ.injective (by
          calc M.φ (M.φ (M.α (cyc 0))) = x_out := rfl
            _ = M.φ (M.α (cyc 0)) := hd_eq)
        have hfd1 : M.faceDeg (M.faceOf (M.α (cyc 0))) = 1 := by
          have horb := orbit_pow_bijection M.φ (M.α (cyc 0))
          have h3f : orbitSize M.φ (orbitOf M.φ (M.α (cyc 0))) = 3 := hface3 _
          have h01 := horb.1 (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using hfix)
          exact False.elim (by have h := congrArg Fin.val h01; dsimp only at h; omega)
        have := hface3 (M.faceOf (M.α (cyc 0))); omega
      have hx_ne1 : M.vertOf x_out ≠ u 1 := by
        intro h
        have hv1 : M.vertOf (M.α (cyc 0)) = u 1 := (hcyc_step 0).trans (hcyc_vert 1)
        have hd_eq : x_out = M.α (cyc 0) := hface_simple _ _ hx_face (h.trans hv1.symm)
        have hfix : M.φ (M.α (cyc 0)) = M.α (cyc 0) := by
          have h1 := congrArg M.φ hd_eq
          dsimp only [x_out] at h1; rw [hφ3] at h1; exact h1.symm
        have horb := orbit_pow_bijection M.φ (M.α (cyc 0))
        have h3f : orbitSize M.φ (orbitOf M.φ (M.α (cyc 0))) = 3 := hface3 _
        have h01 := horb.1 (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using hfix)
        have h := congrArg Fin.val h01; dsimp only at h; omega
      by_cases hx_eq2 : M.vertOf x_out = u 2
      · -- Outer face is `(u 1, u 0, u 2)`, closing `K₄` on `12` darts (`|V| ≤ 4 < 5`)!
        have hvφ : ∀ d : D, M.vertOf (M.φ d) = M.vertOf (M.α d) := fun d => by
          rw [CombMap.φ_apply]
          exact (M.vertOf_σ (M.σ⁻¹ (M.α d))).symm.trans (by rw [perm_apply_inv_h73])
        have hcs0 : M.vertOf (M.α (cyc 0)) = u 1 := by simpa [hcyc_vert] using hcyc_step 0
        have hcs1 : M.vertOf (M.α (cyc 1)) = u 2 := by simpa [hcyc_vert] using hcyc_step 1
        have hcs2 : M.vertOf (M.α (cyc 2)) = u 0 := by simpa [hcyc_vert] using hcyc_step 2
        have hφ_α0 : M.φ (M.α (cyc 0)) = M.α (cyc 2) := by
          have h1 : M.vertOf (M.φ (M.α (cyc 0))) = M.vertOf (M.α (cyc 2)) := by
            rw [hvφ, M.α_invol, hcyc_vert 0, hcs2]
          have h2 : M.vertOf (M.α (M.φ (M.α (cyc 0)))) = M.vertOf (M.α (M.α (cyc 2))) := by
            rw [M.α_invol, hcyc_vert 2, ← hvφ (M.φ (M.α (cyc 0)))]; exact hx_eq2
          exact hS.2 _ _ h1 h2
        have hφ_α2 : M.φ (M.α (cyc 2)) = M.α (cyc 1) := by
          have h1 : M.vertOf (M.φ (M.α (cyc 2))) = M.vertOf (M.α (cyc 1)) := by
            rw [← hφ_α0]; change M.vertOf x_out = _; rw [hx_eq2, hcs1]
          have h2 : M.vertOf (M.α (M.φ (M.α (cyc 2)))) = M.vertOf (M.α (M.α (cyc 1))) := by
            rw [M.α_invol, hcyc_vert 1, ← hvφ (M.φ (M.α (cyc 2))), ← hφ_α0, hφ3, hcs0]
          exact hS.2 _ _ h1 h2
        have hφ_α1 : M.φ (M.α (cyc 1)) = M.α (cyc 0) := by
          rw [← hφ_α2, ← hφ_α0, hφ3]
        have hφ_cyc : ∀ k : Fin 3, M.φ (cyc k) = M.α (r ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩) := fun k => by
          dsimp only [cyc]; rw [← hσ_r k, hσ_of_φ2 (r k), M.α_invol]
        have hφ_αr : ∀ k : Fin 3, M.φ (M.α (r k)) = r ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩ := fun k => by
          let p : Fin 3 := ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩
          have hp : (⟨(p.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = k := Fin.ext (by dsimp only [p]; omega)
          have h1 := hφ_cyc p; rw [hp] at h1
          rw [← h1]; exact hφ3 (r p)
        let K12 : Finset D :=
          {r 0, r 1, r 2, M.α (r 0), M.α (r 1), M.α (r 2),
           cyc 0, cyc 1, cyc 2, M.α (cyc 0), M.α (cyc 1), M.α (cyc 2)}
        have hK12_α : ∀ d : D, d ∈ K12 ↔ M.α d ∈ K12 := fun d => by
          have hfw : ∀ x ∈ K12, M.α x ∈ K12 := fun x hx => by
            simp only [K12, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with h | h | h | h | h | h | h | h | h | h | h | h <;>
              (rw [h]; simp [M.α_invol])
          exact ⟨hfw d, fun hαd => by simpa [M.α_invol] using hfw (M.α d) hαd⟩
        have hK12_φ : ∀ x ∈ K12, M.φ x ∈ K12 := fun x hx => by
          simp only [K12, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
          · simp [cyc]
          · simp [cyc]
          · simp [cyc]
          · rw [hφ_αr 0]; simp
          · rw [hφ_αr 1]; simp
          · rw [hφ_αr 2]; simp
          · rw [hφ_cyc 0]; simp
          · rw [hφ_cyc 1]; simp
          · rw [hφ_cyc 2]; simp
          · rw [hφ_α0]; simp
          · rw [hφ_α1]; simp
          · rw [hφ_α2]; simp
        have hK12_σ : ∀ d : D, d ∈ K12 ↔ M.σ d ∈ K12 := fun d => by
          have hfw : ∀ x ∈ K12, M.σ x ∈ K12 := fun x hx => by
            rw [hσ_of_φ2 x]; exact (hK12_α _).mp (hK12_φ _ (hK12_φ _ hx))
          refine ⟨hfw d, fun hσd => ?_⟩
          have hinv_mem : M.σ⁻¹ (M.σ d) ∈ K12 := by
            have hinv_eq : M.σ⁻¹ (M.σ d) = M.φ (M.α (M.σ d)) := by rw [CombMap.φ_apply, M.α_invol]
            rw [hinv_eq]; exact hK12_φ _ ((hK12_α _).mp hσd)
          simpa [perm_inv_apply_h73] using hinv_mem
        have hsub4 : (Finset.univ : Finset M.Vertex) ⊆ {v, u 0, u 1, u 2} := by
          intro w _
          obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ w
          have hsubC : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (by unfold CombMap.numComps at hconn; omega)
          have hrel : M.compRel (r 0) d := M.compOf_eq_iff.mp (hsubC.elim _ _)
          have hdK : d ∈ K12 := (M.compRel_invariant hK12_σ hK12_α hrel).mp (by simp [K12])
          simp only [K12, Finset.mem_insert, Finset.mem_singleton] at hdK
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hdK with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
          · exact Or.inl (hr_vert 0)
          · exact Or.inl (hr_vert 1)
          · exact Or.inl (hr_vert 2)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl (hcyc_vert 0))
          · exact Or.inr (Or.inr (Or.inl (hcyc_vert 1)))
          · exact Or.inr (Or.inr (Or.inr (hcyc_vert 2)))
          · exact Or.inr (Or.inr (Or.inl hcs0))
          · exact Or.inr (Or.inr (Or.inr hcs1))
          · exact Or.inr (Or.inl hcs2)
        have hcard4 : M.numVertices ≤ 4 :=
          (Finset.card_le_card hsub4).trans
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_le_three_of_sub_h73 Finset.Subset.rfl) 1))
        omega
      · -- `x_out` is outside `{u 0, u 1, u 2}` on `Uᶜ`, contradicting `hno_sep_tri`!
        have hx_not_c : ∀ k : Fin 3, M.vertOf x_out ≠ M.vertOf (cyc k) := fun k h => by
          rw [hcyc_vert k] at h; fin_cases k <;> [exact hx_ne0 h; exact hx_ne1 h; exact hx_eq2 h]
        exact hno_sep_tri cyc hcyc_step hcyc_inj U hU_cyc hU_wall hU_rot hU_sep
          ⟨⟨r 0, hr0_not, hr0_in⟩, ⟨x_out, hx_not_c, hx_out_U⟩⟩
  -- 7. Chordless neighbor rings (on ALL vertices, including `T₀`!):
  have hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j →
      (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))) := by
    intro d₀ i j hij hni hnj hadj
    let d := M.vertexDeg (M.vertOf d₀)
    have horb := orbit_pow_bijection M.σ d₀
    let r (k : Fin d) : D := (M.σ ^ k.1) d₀
    let u (k : Fin d) : M.Vertex := M.vertOf (M.α (r k))
    have hr_vert : ∀ k : Fin d, M.vertOf (r k) = M.vertOf d₀ := fun k => (horb.2.2 (r k)).mpr ⟨k, rfl⟩
    have hr_inj : Function.Injective r := horb.1
    have hu_inj : Function.Injective u := fun a b h =>
      hr_inj (hS.2 (r a) (r b) ((hr_vert a).trans (hr_vert b).symm) h)
    have hu_ne_v : ∀ k : Fin d, u k ≠ M.vertOf d₀ := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
    obtain ⟨_, e, hes, het⟩ := hadj
    let cyc : Fin 3 → D := ![r i, e, M.α (r j)]
    have hcyc_step : ∀ k : Fin 3, M.vertOf (M.α (cyc k)) = M.vertOf (cyc ⟨(k.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
      intro k; fin_cases k
      · exact hes.symm
      · exact het
      · simp [cyc, M.α_invol, hr_vert]
    have hcyc_inj : Function.Injective (fun k => M.vertOf (cyc k)) := by
      intro a b h; fin_cases a <;> fin_cases b
      · rfl
      · exfalso; change M.vertOf (r i) = M.vertOf e at h; exact hu_ne_v i (hes.symm.trans (h.symm.trans (hr_vert i)))
      · exfalso; change M.vertOf (r i) = M.vertOf (M.α (r j)) at h; exact hu_ne_v j (h.symm.trans (hr_vert i))
      · exfalso; change M.vertOf e = M.vertOf (r i) at h; exact hu_ne_v i (hes.symm.trans (h.trans (hr_vert i)))
      · rfl
      · exfalso; change M.vertOf e = M.vertOf (M.α (r j)) at h; exact hij (hu_inj (hes.symm.trans h))
      · exfalso; change M.vertOf (M.α (r j)) = M.vertOf (r i) at h; exact hu_ne_v j (h.trans (hr_vert i))
      · exfalso; change M.vertOf (M.α (r j)) = M.vertOf e at h; exact hij (hu_inj (hes.symm.trans h.symm))
      · rfl
    have hcyc_no_opp : ∀ a b : Fin 3, cyc a ≠ M.α (cyc b) := fun a b h => by
      have hv1 := hcyc_inj ((congrArg M.vertOf h).trans (hcyc_step b))
      have hv2 := hcyc_inj ((congrArg M.vertOf (by rw [← M.α_invol (cyc b), ← h])).symm.trans (hcyc_step a))
      fin_cases a <;> fin_cases b <;> simp at hv1 hv2
    obtain ⟨U, hU_cyc, hU_wall, hU_rot, hU_sep⟩ :=
      simple_dicycle_dual_dicut_separation M hconn hP (m := 3) (by omega) cyc hcyc_step hcyc_inj hcyc_no_opp
    let i1 : Fin d := ⟨(i.1 + 1) % d, Nat.mod_lt _ (by have := hdeg4_all (M.vertOf d₀); omega)⟩
    let j1 : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ (by have := hdeg4_all (M.vertOf d₀); omega)⟩
    have hσ_r : ∀ k : Fin d, M.σ (r k) = r ⟨(k.1 + 1) % d, Nat.mod_lt _ (by have := hdeg4_all (M.vertOf d₀); omega)⟩ := fun k => by
      simpa [r] using sigma_pow_shift M d₀ rfl k.1 1
    have hi1_in : M.faceOf (M.α (r i1)) ∈ U := by
      rw [← hσ_r i, M.faceOf_α_σ (r i)]; exact (hU_cyc 0).1
    have hj1_out : M.faceOf (M.α (r j1)) ∉ U := by
      rw [← hσ_r j, M.faceOf_α_σ (r j)]
      have h2 : M.faceOf (M.α (cyc 2)) ∉ U := (hU_cyc 2).2
      simpa [cyc, M.α_invol] using h2
    have hi1_not : ∀ k : Fin 3, M.vertOf (M.α (r i1)) ≠ M.vertOf (cyc k) := fun k h => by
      fin_cases k
      · exact hu_ne_v i1 (h.trans (hr_vert i))
      · have : i1 = i := hu_inj (h.trans hes)
        have hlt := i.2; have hd4 := hdeg4_all (M.vertOf d₀)
        have hval := congrArg Fin.val this; dsimp only [i1] at hval
        by_cases hl : i.1 + 1 = d
        · rw [hl, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exact hni (congrArg Fin.val (hu_inj h))
    have hj1_not : ∀ k : Fin 3, M.vertOf (M.α (r j1)) ≠ M.vertOf (cyc k) := fun k h => by
      fin_cases k
      · exact hu_ne_v j1 (h.trans (hr_vert i))
      · exact hnj (congrArg Fin.val (hu_inj (h.trans hes)))
      · have : j1 = j := hu_inj h
        have hlt := j.2; have hd4 := hdeg4_all (M.vertOf d₀)
        have hval := congrArg Fin.val this; dsimp only [j1] at hval
        by_cases hl : j.1 + 1 = d
        · rw [hl, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    exact hno_sep_tri cyc hcyc_step hcyc_inj U hU_cyc hU_wall hU_rot hU_sep
      ⟨⟨M.α (r i1), hi1_not, hi1_in⟩, ⟨M.α (r j1), hj1_not, hj1_out⟩⟩
  -- 8. Every vertex outside `T₀` has degree `≥ 5`:
  have hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v := by
    intro v hv0 hv1 hv2
    have h4 := hdeg4_all v
    by_contra hlt
    have hv4 : M.vertexDeg v = 4 := by omega
    obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
    have hdv : M.vertOf d₀ = v := hd₀
    have hd0_deg : M.vertexDeg (M.vertOf d₀) = 4 := by rw [hdv, hv4]
    let r (k : Fin 4) : D := (M.σ ^ k.1) d₀
    let u (k : Fin 4) : M.Vertex := M.vertOf (M.α (r k))
    have hr_vert : ∀ k : Fin 4, M.vertOf (r k) = v := fun k => (orbit_pow_mem_vertOf_h73 M d₀ hd0_deg k).trans hdv
    have hu02_na : ¬ M.toSimpleGraph.Adj (u 0) (u 2) :=
      nonAdj_of_chordless_h73 M hchordless d₀ hd0_deg 0 2 (by omega) (by omega) (by omega) (by decide) (by decide)
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV
      {v} (Finset.singleton_nonempty v) (Finset.notMem_singleton.mpr hv0.symm)
      (Finset.notMem_singleton.mpr hv1.symm) (Finset.notMem_singleton.mpr hv2.symm) [r 0, r 2]
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h <;> exact Or.inl (by rw [h, hr_vert]; exact Finset.mem_singleton_self v))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M [r 0, r 2] {v, u 0, u 2} ∅ ∅
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
          (fun d hd => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h
            · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | exact hx (Finset.mem_singleton_self _)
            | exact hy (Finset.mem_singleton_self _)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hu02_na hadj | exact hu02_na hadj.symm
        · exact Finset.notMem_empty _ h1
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq (u 0) (u 2)
      (Finset.notMem_singleton.mpr fun h => hS.1 (r 0) ((hr_vert 0).trans h.symm))
      (Finset.notMem_singleton.mpr fun h => hS.1 (r 2) ((hr_vert 2).trans h.symm))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, List.mem_cons_self, (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, List.mem_cons_of_mem _ List.mem_cons_self, (hr_vert 2).symm, rfl⟩))
    let Nv : Finset M.Vertex := Finset.univ.filter fun w => M.toSimpleGraph.Adj v w
    have hcols_le : (Nv.image f₀).card ≤ 3 :=
      card_le_three_of_sub_h73 (a := f₀ (u 0)) (b := f₀ (u 1)) (c := f₀ (u 3)) fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS d₀ hd0_deg w (hdv.symm ▸ (Finset.mem_filter.mp hw).2)
        fin_cases k
        · change f₀ (u 0) ∈ _; simp
        · change f₀ (u 1) ∈ _; simp
        · change f₀ (u 2) ∈ _; rw [← hf02]; simp
        · change f₀ (u 3) ∈ _; simp
    let used : Finset (Fin 7 × Bool) := (Nv.image f₀).biUnion fun c => c.1
    have hused_le : used.card ≤ 9 := by
      calc used.card ≤ ∑ c ∈ Nv.image f₀, c.1.card := Finset.card_biUnion_le
        _ = ∑ _c ∈ Nv.image f₀, 3 := Finset.sum_congr rfl fun c _ => c.2.1
        _ = 3 * (Nv.image f₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 9 := by omega
    have havail : 5 ≤ (Finset.univ \ used).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    obtain ⟨fv, hfv_sub⟩ := exists_h73_of_card_ge_five havail
    apply hno
    refine ⟨⟨fun u => if u = v then fv else f₀ u, fun {u w} huw => ?_⟩,
      by simp [hv0.symm, hf0], by simp [hv1.symm, hf1], by simp [hv2.symm, hf2]⟩
    by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := (M.toSimpleGraph.ne_of_adj huw).symm
      simp only [↓reduceIte, hwv]
      exact Finset.disjoint_left.mpr fun p hpf hpw =>
        (Finset.mem_sdiff.mp (hfv_sub hpf)).2 (Finset.mem_biUnion.mpr
          ⟨f₀ w, Finset.mem_image_of_mem f₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩), hpw⟩)
    · by_cases hwv : w = v
      · subst hwv
        simp only [huv, ↓reduceIte]
        exact Finset.disjoint_right.mpr fun p hpf hpu =>
          (Finset.mem_sdiff.mp (hfv_sub hpf)).2 (Finset.mem_biUnion.mpr
            ⟨f₀ u, Finset.mem_image_of_mem f₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw.symm⟩), hpu⟩)
      · simp only [huv, hwv, ↓reduceIte]
        exact hf₀prop u w (Finset.notMem_singleton.mpr huv) (Finset.notMem_singleton.mpr hwv) huw
  exact ⟨hconn, hface3, hφ3, hdeg4_all, hdeg5_out, hchordless⟩

/-! ### Part 3C: Precolored-Triangle Forbidden Star Configurations (`forbid_row1..4_T0` & `forbid_star_deg5/6/7_T0`) -/

/-- Helper: in a simple triangulation with chordless rings, every internal neighbor
`x = M.vertOf (M.α ((M.σ ^ k) (M.α d)))` (`2 ≤ k ≤ deg U - 2`) of a leaf `U = M.vertOf (M.α d)`
lies strictly outside `{v} ∪ N(v)` whenever `5 ≤ M.vertexDeg v`! -/
private lemma internal_leaf_not_on_ring_T0 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (d : D) {v : M.Vertex} (hdv : M.vertOf d = v) (hv5 : 5 ≤ M.vertexDeg v) (k : ℕ) (hk1 : 2 ≤ k)
    (hk2 : k + 2 ≤ M.vertexDeg (M.vertOf (M.α d))) :
    let x := M.vertOf (M.α ((M.σ ^ k) (M.α d)))
    x ≠ v ∧ ¬ M.toSimpleGraph.Adj v x := by
  subst hdv
  intro x
  let dU := M.vertexDeg (M.vertOf (M.α d))
  have hk2' : k + 2 ≤ dU := hk2
  have horbU := orbit_pow_bijection M.σ (M.α d)
  have hU_vert : ∀ i : Fin dU, M.vertOf ((M.σ ^ i.1) (M.α d)) = M.vertOf (M.α d) := fun i =>
    (horbU.2.2 _).mpr ⟨i, rfl⟩
  have hU_inj : Function.Injective (fun i : Fin dU => M.vertOf (M.α ((M.σ ^ i.1) (M.α d)))) := fun i j h =>
    horbU.1 (hS.2 _ _ ((hU_vert i).trans (hU_vert j).symm) h)
  have hne_v : x ≠ M.vertOf d := by
    intro h
    have h0 : M.vertOf (M.α ((M.σ ^ (0 : ℕ)) (M.α d))) = M.vertOf d := by simp [M.α_invol]
    have hEq := hU_inj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨0, by omega⟩) (h.trans h0.symm)
    have := congrArg Fin.val hEq; simp at this; omega
  refine ⟨hne_v, fun hadj => ?_⟩
  have horbV := orbit_pow_bijection M.σ d
  let dV := M.vertexDeg (M.vertOf d)
  have hdV5 : 5 ≤ dV := hv5
  obtain ⟨e, hev, hex⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj
  obtain ⟨j, hj⟩ := (horbV.2.2 e).mp hev
  have hx_eq_j : x = M.vertOf (M.α ((M.σ ^ j.1) d)) := hex.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hj.symm)
  have hUx : M.toSimpleGraph.Adj (M.vertOf (M.α d)) x :=
    (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k) (M.α d), hU_vert ⟨k, by omega⟩, rfl⟩
  have hU_eq_0 : M.vertOf (M.α d) = M.vertOf (M.α ((M.σ ^ (0 : ℕ)) d)) := by simp
  have hj_ne0 : j ≠ ⟨0, by change 0 < dV; omega⟩ := fun h => by
    have : x = M.vertOf (M.α d) := hx_eq_j.trans (by rw [h]; exact hU_eq_0.symm)
    exact M.toSimpleGraph.ne_of_adj hUx this.symm
  have hj_cons : j.1 = 1 ∨ j.1 = dV - 1 := by
    by_contra hnot
    have h1 : (0 + 1) % dV ≠ j.1 := by rw [Nat.mod_eq_of_lt (by omega)]; intro h; exact hnot (Or.inl h.symm)
    have h2 : (j.1 + 1) % dV ≠ 0 := by
      have hjlt : j.1 < dV := j.2
      by_cases hlast : j.1 + 1 = dV
      · exact False.elim (hnot (Or.inr (by omega)))
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact hchordless d ⟨0, by change 0 < dV; omega⟩ j (Ne.symm hj_ne0) h1 h2 (hU_eq_0 ▸ hx_eq_j ▸ hUx)
  have htri := triangulation_ring_step M hS hφ3 d
  rcases hj_cons with hj1 | hjlast
  · have hR_eq : M.vertOf (M.α ((M.σ ^ (dU - 1)) (M.α d))) = M.vertOf (M.α (M.σ d)) := by
      rw [sigma_pow_deg_sub_one M (M.α d) rfl (by omega)]; exact htri.1
    have hEq := hU_inj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨dU - 1, by omega⟩)
      (hx_eq_j.trans ((by rw [hj1]; simp : M.vertOf (M.α ((M.σ ^ j.1) d)) = M.vertOf (M.α (M.σ d))).trans hR_eq.symm))
    have := congrArg Fin.val hEq; dsimp only at this; omega
  · have hL_eq : M.vertOf (M.α ((M.σ ^ (1 : ℕ)) (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) := by
      simpa using htri.2.1
    have hpowV : (M.σ ^ (dV - 1)) d = M.σ⁻¹ d := sigma_pow_deg_sub_one M d rfl (by omega)
    have hEq := hU_inj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨1, by omega⟩)
      (hx_eq_j.trans ((by rw [hjlast, hpowV] : M.vertOf (M.α ((M.σ ^ j.1) d)) = M.vertOf (M.α (M.σ⁻¹ d))).trans hL_eq.symm))
    have := congrArg Fin.val hEq; dsimp only at this; omega

/-- **Adjacent-Leaf Collision Lemma (`adj_leaf_y_ne_x1_x3_T0`):**
Requires ONLY `5 ≤ M.vertexDeg h` on the intervening rim vertex `h = M.vertOf (M.α (M.σ dU))`! -/
private lemma adj_leaf_y_ne_x1_x3_T0 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (dU : D) (hU6 : M.vertexDeg (M.vertOf (M.α dU)) = 6)
    (hh5 : 5 ≤ M.vertexDeg (M.vertOf (M.α (M.σ dU)))) :
    let dW := M.σ (M.σ dU)
    let x₁ := M.vertOf (M.α ((M.σ ^ 2) (M.α dU)))
    let x₃ := M.vertOf (M.α ((M.σ ^ 4) (M.α dU)))
    let y := M.vertOf (M.α ((M.σ ^ 2) (M.α dW)))
    y ≠ x₁ ∧ y ≠ x₃ := by
  intro dW x₁ x₃ y
  let dh := M.σ dU
  let h := M.vertOf (M.α dh)
  have h1W : M.vertOf (M.α (M.σ (M.α dW))) = h := by
    have htri := (triangulation_ring_step M hS hφ3 dW).2.1
    have hs : M.σ⁻¹ dW = dh := perm_inv_apply_h73 M.σ dh
    rwa [hs] at htri
  have hhy : M.toSimpleGraph.Adj h y := by
    have hadj := (triangulation_ring_step M hS hφ3 (M.σ (M.α dW))).2.2
    rw [h1W] at hadj
    simpa [y, pow_succ', Equiv.Perm.mul_apply] using hadj
  have h5U : M.vertOf (M.α ((M.σ ^ 5) (M.α dU))) = h := by
    rw [sigma_pow_deg_sub_one M (M.α dU) hU6 (by omega)]
    exact (triangulation_ring_step M hS hφ3 dU).1
  have hne1 : y ≠ x₁ := by
    intro hEq
    have hna := nonAdj_of_chordless_h73 M hchordless (M.α dU) hU6 5 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h5U] at hna
    exact hna (show M.toSimpleGraph.Adj h x₁ from hEq ▸ hhy)
  have hne3 : y ≠ x₃ := by
    intro hEq
    have hinv_v : ∀ z : D, M.vertOf (M.σ⁻¹ z) = M.vertOf z := fun z =>
      (M.vertOf_σ (M.σ⁻¹ z)).symm.trans (by rw [perm_apply_inv_h73])
    have hd_U_h : M.σ (M.α dh) = M.α (M.σ⁻¹ (M.α dU)) := by
      have h1 : M.vertOf (M.σ (M.α dh)) = h := M.vertOf_σ (M.α dh)
      have h2 : M.vertOf (M.α (M.σ⁻¹ (M.α dU))) = h := (triangulation_ring_step M hS hφ3 dU).1
      have h3 : M.vertOf (M.α (M.σ (M.α dh))) = M.vertOf (M.α dU) := by
        have ht := (triangulation_ring_step M hS hφ3 dh).2.1
        have hs : M.σ⁻¹ dh = dU := perm_inv_apply_h73 M.σ dU
        rwa [hs] at ht
      have h4 : M.vertOf (M.α (M.α (M.σ⁻¹ (M.α dU)))) = M.vertOf (M.α dU) := by
        rw [M.α_invol]; exact hinv_v (M.α dU)
      exact hS.2 _ _ (h1.trans h2.symm) (h3.trans h4.symm)
    have hσ2_x3 : M.vertOf (M.α ((M.σ ^ 2) (M.α dh))) = x₃ := by
      have hpow2 : (M.σ ^ 2) (M.α dh) = M.σ (M.α (M.σ⁻¹ (M.α dU))) := by
        rw [pow_two, Equiv.Perm.mul_apply, hd_U_h]
      rw [hpow2, (triangulation_ring_step M hS hφ3 (M.σ⁻¹ (M.α dU))).2.1]
      have h4 : (M.σ ^ 4) (M.α dU) = M.σ⁻¹ (M.σ⁻¹ (M.α dU)) := by
        have h5 := sigma_pow_deg_sub_one M (M.α dU) hU6 (by omega)
        exact M.σ.injective (by rw [perm_apply_inv_h73, ← h5, ← Equiv.Perm.mul_apply, ← pow_succ'])
      rw [← h4]
    have hd_W_h : M.σ⁻¹ (M.α dh) = M.α (M.σ (M.α dW)) := by
      have h1 : M.vertOf (M.σ⁻¹ (M.α dh)) = h := hinv_v (M.α dh)
      have h2 : M.vertOf (M.α (M.σ (M.α dW))) = h := h1W
      have h3 : M.vertOf (M.α (M.σ⁻¹ (M.α dh))) = M.vertOf (M.α dW) := (triangulation_ring_step M hS hφ3 dh).1
      have h4 : M.vertOf (M.α (M.α (M.σ (M.α dW)))) = M.vertOf (M.α dW) := by
        rw [M.α_invol]; exact M.vertOf_σ (M.α dW)
      exact hS.2 _ _ (h1.trans h2.symm) (h3.trans h4.symm)
    have hσm2_y : M.vertOf (M.α (M.σ⁻¹ (M.σ⁻¹ (M.α dh)))) = y := by
      rw [hd_W_h, (triangulation_ring_step M hS hφ3 (M.σ (M.α dW))).1]
      simp [y, pow_two, Equiv.Perm.mul_apply]
    have hsame_dart : (M.σ ^ 2) (M.α dh) = M.σ⁻¹ (M.σ⁻¹ (M.α dh)) := by
      have hv1 : M.vertOf ((M.σ ^ 2) (M.α dh)) = h := by
        rw [pow_two, Equiv.Perm.mul_apply, M.vertOf_σ, M.vertOf_σ]
      have hv2 : M.vertOf (M.σ⁻¹ (M.σ⁻¹ (M.α dh))) = h := (hinv_v _).trans (hinv_v _)
      exact hS.2 _ _ (hv1.trans hv2.symm) (hσ2_x3.trans (hEq.symm.trans hσm2_y.symm))
    have h4fix : (M.σ ^ 4) (M.α dh) = M.α dh := by
      have hstep := congrArg (fun z => (M.σ ^ (2 : ℕ)) z) hsame_dart
      rw [← Equiv.Perm.mul_apply, ← pow_add] at hstep
      rw [hstep, pow_two, Equiv.Perm.mul_apply, perm_apply_inv_h73, perm_apply_inv_h73]
    have horbh := orbit_pow_bijection M.σ (M.α dh)
    have hdh5 : 5 ≤ M.vertexDeg h := hh5
    have h04 := horbh.1 (a₁ := ⟨4, by change 4 < M.vertexDeg h; omega⟩) (a₂ := ⟨0, by change 0 < M.vertexDeg h; omega⟩)
      (by simpa using h4fix)
    have := congrArg Fin.val h04; simp at this
  exact ⟨hne1, hne3⟩

/-- **Row-4 4-Cycle Separation Helper (`row4_four_cycle_sep_T0`):**
Requires NO `hdeg5` assumption beyond `deg v = 7`, `deg U₁ = 6`, `deg U₃ = 5`! -/
private lemma row4_four_cycle_sep_T0 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hU1_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 6)
    (hU3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₀))) = 5) :
    let r (k : Fin 7) : D := (M.σ ^ k.1) d₀
    let e₁ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 1))
    let f₃ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 5))
    let c := M.vertOf (M.α (r 4))
    let d := M.vertOf (M.α (r 6))
    let x₁ := M.vertOf (M.α (e₁ 2))
    let x₂ := M.vertOf (M.α (e₁ 3))
    let x₃ := M.vertOf (M.α (e₁ 4))
    let y := M.vertOf (M.α (f₃ 2))
    (y = x₁ → d ≠ x₃ ∧ ¬ M.toSimpleGraph.Adj d x₃) ∧
    (y = x₃ → x₂ ≠ c ∧ ¬ M.toSimpleGraph.Adj x₂ c) := by
  intro r e₁ f₃ c d x₁ x₂ x₃ y
  let v := M.vertOf d₀
  let u (k : Fin 7) : M.Vertex := M.vertOf (M.α (r k))
  have hr_vert : ∀ k : Fin 7, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf_h73 M d₀ hv7 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg_h73 M d₀ hv7 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 7, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hU1 : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_6
  have hU3 : M.vertexDeg (M.vertOf (M.α (r 5))) = 5 := hU3_5
  have he1_vert : ∀ k : Fin 6, M.vertOf (e₁ k) = u 1 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 1)) hU1 k
  have he1_u_inj : Function.Injective (fun k : Fin 6 => M.vertOf (M.α (e₁ k))) := fun i j h =>
    orbit_pow_inj_of_deg_h73 M (M.α (r 1)) hU1 (hS.2 (e₁ i) (e₁ j) ((he1_vert i).trans (he1_vert j).symm) h)
  have hf3_vert : ∀ k : Fin 5, M.vertOf (f₃ k) = u 5 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 5)) hU3 k
  have hv5 : 5 ≤ M.vertexDeg v := by dsimp only [v]; omega
  have hy_out : y ≠ v ∧ ¬ M.toSimpleGraph.Adj v y :=
    internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 5) (hr_vert 5) hv5 2 (by omega) (by have := hU3; omega)
  have hx2_out : x₂ ≠ v ∧ ¬ M.toSimpleGraph.Adj v x₂ :=
    internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5 3 (by omega) (by have := hU1; omega)
  have hx3_out : x₃ ≠ v ∧ ¬ M.toSimpleGraph.Adj v x₃ :=
    internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5 4 (by omega) (by have := hU1; omega)
  have hout_ne_u : ∀ (z : M.Vertex), ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 7, z ≠ u k := fun z hna k h =>
    hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
  have hcyc_run : ∀ (j : Fin 6), (j = 2 ∨ j = 4) → y = M.vertOf (M.α (e₁ j)) →
      ∃ U : Finset M.Face,
        M.faceOf (M.α (r 6)) ∉ U ∧
        M.faceOf (M.α (r 4)) ∈ U ∧
        (j = 2 → M.faceOf (M.α (e₁ 4)) ∈ U) ∧
        (j = 4 → M.faceOf (M.α (e₁ 3)) ∉ U) ∧
        (∀ x w : D,
          (M.vertOf x ≠ v ∧ M.vertOf x ≠ u 1 ∧ M.vertOf x ≠ y ∧ M.vertOf x ≠ u 5) →
          (M.vertOf w ≠ v ∧ M.vertOf w ≠ u 1 ∧ M.vertOf w ≠ y ∧ M.vertOf w ≠ u 5) →
          M.faceOf x ∈ U → M.faceOf w ∉ U →
          M.vertOf x ≠ M.vertOf w ∧ ¬ M.toSimpleGraph.Adj (M.vertOf x) (M.vertOf w)) := by
    intro j hj24 hyj
    let cyc : Fin 4 → D := ![r 1, e₁ j, M.α (f₃ 2), f₃ 0]
    have hcv0 : M.vertOf (cyc 0) = v := hr_vert 1
    have hcv1 : M.vertOf (cyc 1) = u 1 := he1_vert j
    have hcv2 : M.vertOf (cyc 2) = y := rfl
    have hcv3 : M.vertOf (cyc 3) = u 5 := hf3_vert 0
    have hcyc_step : ∀ k : Fin 4, M.vertOf (M.α (cyc k)) = M.vertOf (cyc ⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
      intro k; fin_cases k
      · exact (he1_vert j).symm
      · exact hyj.symm
      · change M.vertOf (M.α (M.α (f₃ 2))) = M.vertOf (f₃ 0); rw [M.α_invol, hf3_vert 2, hf3_vert 0]
      · change M.vertOf (M.α (M.α (r 5))) = M.vertOf (r 1); rw [M.α_invol, hr_vert 5, hr_vert 1]
    have hcv_eq : ∀ k : Fin 4, M.vertOf (cyc k) =
        match k with | 0 => v | 1 => u 1 | 2 => y | 3 => u 5 := fun k => by
      fin_cases k <;> [exact hcv0; exact hcv1; exact hcv2; exact hcv3]
    have hcyc_inj : Function.Injective (fun k : Fin 4 => M.vertOf (cyc k)) := by
      intro a b h; dsimp only at h; rw [hcv_eq a, hcv_eq b] at h
      fin_cases a <;> fin_cases b <;> dsimp only at h <;> first | rfl | (
        exfalso; first
        | exact hu_ne_v 1 h.symm | exact hu_ne_v 5 h.symm | exact hy_out.1 h.symm
        | exact hu_ne_v 1 h | exact hu_ne_v 5 h | exact hy_out.1 h
        | exact absurd (hu_inj h) (by decide)
        | exact hout_ne_u y hy_out.2 1 h | exact hout_ne_u y hy_out.2 1 h.symm
        | exact hout_ne_u y hy_out.2 5 h | exact hout_ne_u y hy_out.2 5 h.symm)
    have hcyc_no_opp : ∀ a b : Fin 4, cyc a ≠ M.α (cyc b) := fun a b h => by
      have h1 := hcyc_inj ((congrArg M.vertOf h).trans (hcyc_step b))
      have h2 := hcyc_inj ((congrArg M.vertOf (by rw [← M.α_invol (cyc b), ← h])).symm.trans (hcyc_step a))
      fin_cases a <;> fin_cases b <;> simp at h1 h2
    obtain ⟨U, hU_cyc, hU_wall, _, hU_sep⟩ :=
      simple_dicycle_dual_dicut_separation M hconn hP (m := 4) (by omega) cyc hcyc_step hcyc_inj hcyc_no_opp
    have hnot_cyc_dart : ∀ z : D, M.vertOf z = v → (∀ k : Fin 7, z = r k → k ≠ 1 ∧ k ≠ 5) →
        (∀ m : Fin 4, z ≠ cyc m) ∧ (∀ m : Fin 4, M.α z ≠ cyc m) := fun z hzv hne15 => by
      have hne_c : ∀ m : Fin 4, z ≠ cyc m := fun m h => by
        fin_cases m
        · exact (hne15 1 h).1 rfl
        · exact hu_ne_v 1 (hcv1.symm.trans ((congrArg M.vertOf h.symm).trans hzv))
        · exact hy_out.1 (hcv2.symm.trans ((congrArg M.vertOf h.symm).trans hzv))
        · exact hu_ne_v 5 (hcv3.symm.trans ((congrArg M.vertOf h.symm).trans hzv))
      have hne_αc : ∀ m : Fin 4, M.α z ≠ cyc m := fun m h => by
        have hzv_eq : M.vertOf (cyc ⟨(m.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) = v :=
          (hcyc_step m).symm.trans ((congrArg M.vertOf (by rw [← M.α_invol z, h])).symm.trans hzv)
        fin_cases m
        · exact hu_ne_v 1 (hcv1.symm.trans hzv_eq)
        · exact hy_out.1 (hcv2.symm.trans hzv_eq)
        · exact hu_ne_v 5 (hcv3.symm.trans hzv_eq)
        · exact (hne15 5 (M.α.injective (h.trans (by simp [cyc, f₃])))).2 rfl
      exact ⟨hne_c, hne_αc⟩
    have hr_inj : Function.Injective r := fun a b h => hu_inj (congrArg (fun z => M.vertOf (M.α z)) h)
    have hr2_eq : M.σ (r 1) = r 2 := by change M.σ ((M.σ ^ 1) d₀) = (M.σ ^ (1 + 1)) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hr3_eq : M.σ (r 2) = r 3 := by change M.σ ((M.σ ^ 2) d₀) = (M.σ ^ (2 + 1)) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hr4_eq : M.σ (r 3) = r 4 := by change M.σ ((M.σ ^ 3) d₀) = (M.σ ^ (3 + 1)) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hr6_eq : M.σ (r 5) = r 6 := by change M.σ ((M.σ ^ 5) d₀) = (M.σ ^ (5 + 1)) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hr6_out : M.faceOf (M.α (r 6)) ∉ U := by
      rw [← hr6_eq, M.faceOf_α_σ (r 5)]; have h3 := (hU_cyc 3).2; simpa [cyc, f₃, M.α_invol] using h3
    have hr4_in : M.faceOf (M.α (r 4)) ∈ U := by
      have h2_in : M.faceOf (M.α (r 2)) ∈ U := by rw [← hr2_eq, M.faceOf_α_σ (r 1)]; exact (hU_cyc 0).1
      have h2_nc := hnot_cyc_dart (r 2) (hr_vert 2) (fun k hk => by have := hr_inj hk; subst this; exact ⟨by decide, by decide⟩)
      have h2_r_in : M.faceOf (r 2) ∈ U := (hU_wall (r 2) h2_nc.1 h2_nc.2).mpr h2_in
      have h3_in : M.faceOf (M.α (r 3)) ∈ U := by rw [← hr3_eq, M.faceOf_α_σ (r 2)]; exact h2_r_in
      have h3_nc := hnot_cyc_dart (r 3) (hr_vert 3) (fun k hk => by have := hr_inj hk; subst this; exact ⟨by decide, by decide⟩)
      have h3_r_in : M.faceOf (r 3) ∈ U := (hU_wall (r 3) h3_nc.1 h3_nc.2).mpr h3_in
      rw [← hr4_eq, M.faceOf_α_σ (r 3)]; exact h3_r_in
    have he1_inj : Function.Injective e₁ := fun a b h => he1_u_inj (congrArg (fun z => M.vertOf (M.α z)) h)
    have hnot_cyc_e1 : ∀ i : Fin 6, i ≠ 0 → i ≠ j →
        (∀ m : Fin 4, e₁ i ≠ cyc m) ∧ (∀ m : Fin 4, M.α (e₁ i) ≠ cyc m) := fun i hi0 hij => by
      have hne_c : ∀ m : Fin 4, e₁ i ≠ cyc m := fun m h => by
        fin_cases m
        · exact hu_ne_v 1 ((he1_vert i).symm.trans ((congrArg M.vertOf h).trans hcv0))
        · exact hij (he1_inj h)
        · exact hout_ne_u y hy_out.2 1 (hcv2.symm.trans ((congrArg M.vertOf h.symm).trans (he1_vert i)))
        · exact absurd (hu_inj ((he1_vert i).symm.trans ((congrArg M.vertOf h).trans hcv3))) (by decide)
      have hne_αc : ∀ m : Fin 4, M.α (e₁ i) ≠ cyc m := fun m h => by
        have hzv_eq : M.vertOf (cyc ⟨(m.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) = u 1 :=
          (hcyc_step m).symm.trans ((congrArg M.vertOf (by rw [← M.α_invol (e₁ i), h])).symm.trans (he1_vert i))
        fin_cases m
        · exact hi0 (he1_inj (M.α.injective (h.trans (by simp [cyc, e₁, M.α_invol]))))
        · exact hout_ne_u y hy_out.2 1 (hcv2.symm.trans hzv_eq)
        · exact absurd (hu_inj (hcv3.symm.trans hzv_eq)) (by decide)
        · exact hu_ne_v 1 (hcv0.symm.trans hzv_eq).symm
      exact ⟨hne_c, hne_αc⟩
    have he1_1_eq : M.σ (e₁ 0) = e₁ 1 := by change M.σ ((M.σ ^ 0) _) = (M.σ ^ (0 + 1)) _; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have he1_2_eq : M.σ (e₁ 1) = e₁ 2 := by change M.σ ((M.σ ^ 1) _) = (M.σ ^ (1 + 1)) _; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have he1_3_eq : M.σ (e₁ 2) = e₁ 3 := by change M.σ ((M.σ ^ 2) _) = (M.σ ^ (2 + 1)) _; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have he1_4_eq : M.σ (e₁ 3) = e₁ 4 := by change M.σ ((M.σ ^ 3) _) = (M.σ ^ (3 + 1)) _; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have he4_in : j = 2 → M.faceOf (M.α (e₁ 4)) ∈ U := fun hj2 => by
      have h3_in : M.faceOf (M.α (e₁ 3)) ∈ U := by
        rw [← he1_3_eq, M.faceOf_α_σ (e₁ 2)]; have h1 := (hU_cyc 1).1; simpa [cyc, hj2] using h1
      have h3_nc := hnot_cyc_e1 3 (by decide) (by rw [hj2]; decide)
      have h3_e_in : M.faceOf (e₁ 3) ∈ U := (hU_wall (e₁ 3) h3_nc.1 h3_nc.2).mpr h3_in
      rw [← he1_4_eq, M.faceOf_α_σ (e₁ 3)]; exact h3_e_in
    have he3_out : j = 4 → M.faceOf (M.α (e₁ 3)) ∉ U := fun hj4 => by
      have h1_out : M.faceOf (M.α (e₁ 1)) ∉ U := by
        rw [← he1_1_eq, M.faceOf_α_σ (e₁ 0)]; have h0 := (hU_cyc 0).2; simpa [cyc, e₁] using h0
      have h1_nc := hnot_cyc_e1 1 (by decide) (by rw [hj4]; decide)
      have h1_e_out : M.faceOf (e₁ 1) ∉ U := fun h => h1_out ((hU_wall (e₁ 1) h1_nc.1 h1_nc.2).mp h)
      have h2_out : M.faceOf (M.α (e₁ 2)) ∉ U := by rw [← he1_2_eq, M.faceOf_α_σ (e₁ 1)]; exact h1_e_out
      have h2_nc := hnot_cyc_e1 2 (by decide) (by rw [hj4]; decide)
      have h2_e_out : M.faceOf (e₁ 2) ∉ U := fun h => h2_out ((hU_wall (e₁ 2) h2_nc.1 h2_nc.2).mp h)
      rw [← he1_3_eq, M.faceOf_α_σ (e₁ 2)]; exact h2_e_out
    refine ⟨U, hr6_out, hr4_in, he4_in, he3_out, fun x w hx hw hxU hwU => hU_sep x w (fun m => by
      fin_cases m <;> [exact hcv0.symm ▸ hx.1; exact hcv1.symm ▸ hx.2.1; exact hcv2.symm ▸ hx.2.2.1; exact hcv3.symm ▸ hx.2.2.2])
      (fun m => by
      fin_cases m <;> [exact hcv0.symm ▸ hw.1; exact hcv1.symm ▸ hw.2.1; exact hcv2.symm ▸ hw.2.2.1; exact hcv3.symm ▸ hw.2.2.2])
      hxU hwU⟩
  constructor
  · intro hy1
    obtain ⟨U, hd_out, _, hx3_in, _, hsep⟩ := hcyc_run 2 (Or.inl rfl) hy1
    have hd_not : M.vertOf (M.α (r 6)) ≠ v ∧ M.vertOf (M.α (r 6)) ≠ u 1 ∧ M.vertOf (M.α (r 6)) ≠ y ∧ M.vertOf (M.α (r 6)) ≠ u 5 :=
      ⟨hu_ne_v 6, fun h => absurd (hu_inj h) (by decide), (hout_ne_u y hy_out.2 6).symm, fun h => absurd (hu_inj h) (by decide)⟩
    have hx3_not : M.vertOf (M.α (e₁ 4)) ≠ v ∧ M.vertOf (M.α (e₁ 4)) ≠ u 1 ∧ M.vertOf (M.α (e₁ 4)) ≠ y ∧ M.vertOf (M.α (e₁ 4)) ≠ u 5 :=
      ⟨hx3_out.1, hout_ne_u x₃ hx3_out.2 1, fun h => absurd (he1_u_inj (h.trans hy1)) (by decide), hout_ne_u x₃ hx3_out.2 5⟩
    have hres := hsep (M.α (e₁ 4)) (M.α (r 6)) hx3_not hd_not (hx3_in rfl) hd_out
    exact ⟨hres.1.symm, fun h => hres.2 h.symm⟩
  · intro hy3
    obtain ⟨U, _, hc_in, _, hx2_out_U, hsep⟩ := hcyc_run 4 (Or.inr rfl) hy3
    have hc_not : M.vertOf (M.α (r 4)) ≠ v ∧ M.vertOf (M.α (r 4)) ≠ u 1 ∧ M.vertOf (M.α (r 4)) ≠ y ∧ M.vertOf (M.α (r 4)) ≠ u 5 :=
      ⟨hu_ne_v 4, fun h => absurd (hu_inj h) (by decide), (hout_ne_u y hy_out.2 4).symm, fun h => absurd (hu_inj h) (by decide)⟩
    have hx2_not : M.vertOf (M.α (e₁ 3)) ≠ v ∧ M.vertOf (M.α (e₁ 3)) ≠ u 1 ∧ M.vertOf (M.α (e₁ 3)) ≠ y ∧ M.vertOf (M.α (e₁ 3)) ≠ u 5 :=
      ⟨hx2_out.1, hout_ne_u x₂ hx2_out.2 1, fun h => absurd (he1_u_inj (h.trans hy3)) (by decide), hout_ne_u x₂ hx2_out.2 5⟩
    have hres := hsep (M.α (r 4)) (M.α (e₁ 3)) hc_not hx2_not hc_in (hx2_out_U rfl)
    exact ⟨hres.1.symm, fun h => hres.2 h.symm⟩

/-- **Forbidden Configuration Row 1 (Precolored-Triangle `H_{7,3}`):**
`v, U₁, U₂ ∉ T₀`, `deg v = 6`, `deg U₁ = 5`, `deg U₂ ≤ 6` (opposite slots `1, 4`). -/
private lemma forbid_row1_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv6 : M.vertexDeg (M.vertOf d₀) = 6)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (hU1_out : M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₂)
    (hU2_out : M.vertOf (M.α ((M.σ ^ 4) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 4) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 4) d₀)) ≠ t₂)
    (hU1_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 5)
    (hU2_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₀))) ≤ 6) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 6) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 6) : M.Vertex := M.vertOf (M.α (r k))
  let e₁ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 1))
  have hr_vert : ∀ k : Fin 6, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf_h73 M d₀ hv6 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg_h73 M d₀ hv6 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 6, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 6, i ≠ j → (i.1 + 1) % 6 ≠ j.1 → (j.1 + 1) % 6 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless_h73 M hchordless d₀ hv6 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have he1_vert : ∀ k : Fin 5, M.vertOf (e₁ k) = u 1 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 1)) hU1_5 k
  have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
    have ht := (triangulation_ring_step M hS hφ3 (r 1)).2.1
    have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply_h73 M.σ d₀
    simpa [e₁, hs] using ht
  have he1_4 : M.vertOf (M.α (e₁ 4)) = u 2 := by
    have hpow : e₁ 4 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_5 (by omega)
    rw [hpow, (triangulation_ring_step M hS hφ3 (r 1)).1]; simp [u, r, pow_two, Equiv.Perm.mul_apply]
  let L : Finset M.Vertex := {u 1, u 4}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 := (Finset.card_insert_le _ _).trans (by simp)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with h | h <;> exact hu_ne_v _ h.symm
  have ht0_out : t₀ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.1.symm, hU1_out.1.symm, hU2_out.1.symm⟩
  have ht1_out : t₁ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.1.symm, hU1_out.2.1.symm, hU2_out.2.1.symm⟩
  have ht2_out : t₂ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.2.symm, hU1_out.2.2.symm, hU2_out.2.2.symm⟩
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
      | exact fun h => M.toSimpleGraph.ne_of_adj h rfl
      | exact hna_v 1 4 (by decide) (by decide) (by decide)
      | exact hna_v 4 1 (by decide) (by decide) (by decide)
  have hdegU2_cases : M.vertexDeg (u 4) = 5 ∨ M.vertexDeg (u 4) = 6 := by
    have h6 : M.vertexDeg (u 4) ≤ 6 := hU2_6
    have := hdeg5_out (u 4) hU2_out.1 hU2_out.2.1 hU2_out.2.2; omega
  have hG12_disj : Disjoint ({u 1, u 0, u 2} : Finset M.Vertex) ({v, u 3, u 5} : Finset M.Vertex) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        first | exact hu_ne_v _ h | exact absurd (hu_inj h) (by decide)
  have hfinish : ∀ f₀ : M.Vertex → H73Vertex,
      (∀ x y, x ∉ Del → y ∉ Del → M.toSimpleGraph.Adj x y → Disjoint (f₀ x).1 (f₀ y).1) →
      f₀ t₀ = c₀ → f₀ t₁ = c₁ → f₀ t₂ = c₂ →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 3) = f₀ (u 5) →
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 4) w).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀prop hf0 hf1 hf2 hf02 hf35 hU2_ext
    obtain ⟨φ, hφ_out⟩ := extend_star_threeFoldSevenBipartite M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀prop
      (card_le_two_of_sub_h73 (a := f₀ (u 0)) (b := f₀ (u 3)) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS d₀ hv6 w hvw
        fin_cases k
        · exact Finset.mem_insert_self _ _
        · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
        · exact hf02 ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact False.elim (hwDel (by change u 4 ∈ Del; simp [Del, L]))
        · exact hf35 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (fun U hU => by
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · refine card_le_three_of_sub_h73 (a := f₀ (u 0)) (b := f₀ (M.vertOf (M.α (e₁ 2)))) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => ?_
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 1)) hU1_5 w hUw
          fin_cases k
          · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                                        exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
          · change f₀ (M.vertOf (M.α (e₁ 2))) ∈ _; simp
          · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
          · change f₀ (M.vertOf (M.α (e₁ 4))) ∈ _; rw [he1_4, ← hf02]; simp
        · exact hU2_ext)
    exact hno ⟨φ, (hφ_out t₀ ht0_out).trans hf0, (hφ_out t₁ ht1_out).trans hf1, (hφ_out t₂ ht2_out).trans hf2⟩
  rcases hdegU2_cases with hU2_5 | hU2_eq6
  · let es : List D := [e₁ 1, e₁ 4, r 3, r 5]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h
        · exact Or.inl (by rw [h, he1_vert 1]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, hr_vert 3]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 5]; simp [Del]))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {u 1, u 0, u 2} {v, u 3, u 5} ∅ hG12_disj
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h
          · exact Or.inl ⟨by rw [h, he1_vert 1]; simp, by rw [h, he1_1]; simp⟩
          · exact Or.inl ⟨by rw [h, he1_vert 4]; simp, by rw [h, he1_4]; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, hr_vert 3]; simp, by rw [h]; change u 3 ∈ _; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, hr_vert 5]; simp, by rw [h]; change u 5 ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hy; simp [Del, L]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hy; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 3 5 (by decide) (by decide) (by decide) hadj
            | exact hna_v 5 3 (by decide) (by decide) (by decide) hadj
        · exact Finset.notMem_empty _ h1)
    have hu_out : ∀ k : Fin 6, k ≠ 1 → k ≠ 4 → u k ∉ Del := fun k h1 h4 h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hu_ne_v k h
      · exact h1 (hu_inj h)
      · exact h4 (hu_inj h)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide)) (hu_out 2 (by decide) (by decide))
      (Relation.EqvGen.trans _ (u 1) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 1, by simp [es], (he1_vert 1).symm, he1_1.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, he1_4.symm⟩))
    have hf35 : f₀ (u 3) = f₀ (u 5) := hf₀eq _ _ (hu_out 3 (by decide) (by decide)) (hu_out 5 (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 3, by simp [es], (hr_vert 3).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 5, by simp [es], (hr_vert 5).symm, rfl⟩))
    let e₂ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 4))
    have he2_1 : M.vertOf (M.α (e₂ 1)) = u 3 := by
      have ht := (triangulation_ring_step M hS hφ3 (r 4)).2.1
      have hs : M.σ⁻¹ (r 4) = r 3 := M.σ.injective (by rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
      simpa [e₂, hs] using ht
    have he2_4 : M.vertOf (M.α (e₂ 4)) = u 5 := by
      have hpow : e₂ 4 = M.σ⁻¹ (M.α (r 4)) := sigma_pow_deg_sub_one M (M.α (r 4)) hU2_5 (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r 4)).1]
      exact vertOf_alpha_sigma_pow_h73 M d₀ 4
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf35 (card_le_three_of_sub_h73
      (a := f₀ (u 3)) (b := f₀ (M.vertOf (M.α (e₂ 2)))) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 4)) hU2_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 4]
                                      exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
        · change f₀ (M.vertOf (M.α (e₂ 2))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 4))) ∈ _; rw [he2_4, ← hf35]; simp)
  · let e₂ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 4))
    let x₁ := M.vertOf (M.α (e₂ 2))
    let x₃ := M.vertOf (M.α (e₂ 4))
    have he2_vert : ∀ k : Fin 6, M.vertOf (e₂ k) = u 4 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 4)) hU2_eq6 k
    have hv5 : 5 ≤ M.vertexDeg v := by dsimp only [v]; omega
    have hx1_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 4) (hr_vert 4) hv5 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 4))) = 6 := hU2_eq6; omega)
    have hx3_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 4) (hr_vert 4) hv5 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 4))) = 6 := hU2_eq6; omega)
    have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 6, z ≠ u k := fun z hna k h =>
      hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
    have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
      nonAdj_of_chordless_h73 M hchordless (M.α (r 4)) hU2_eq6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hG13_disj : Disjoint ({u 1, u 0, u 2} : Finset M.Vertex) ({u 4, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h1 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
        rcases h1 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact absurd (hu_inj h) (by decide) | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
    have hG23_disj : Disjoint ({v, u 3, u 5} : Finset M.Vertex) ({u 4, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h2 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
        rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact hu_ne_v 4 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
          | exact absurd (hu_inj h) (by decide) | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
    let es : List D := [e₁ 1, e₁ 4, r 3, r 5, e₂ 2, e₂ 4]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h | h
        · exact Or.inl (by rw [h, he1_vert 1]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, hr_vert 3]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 5]; simp [Del])
        · exact Or.inl (by rw [h, he2_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he2_vert 4]; simp [Del, L]))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {u 1, u 0, u 2} {v, u 3, u 5} {u 4, x₁, x₃}
          hG12_disj hG13_disj hG23_disj (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h
          · exact Or.inl ⟨by rw [h, he1_vert 1]; simp, by rw [h, he1_1]; simp⟩
          · exact Or.inl ⟨by rw [h, he1_vert 4]; simp, by rw [h, he1_4]; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, hr_vert 3]; simp, by rw [h]; change u 3 ∈ _; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, hr_vert 5]; simp, by rw [h]; change u 5 ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he2_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he2_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hy; simp [Del, L]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hy; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 3 5 (by decide) (by decide) (by decide) hadj
            | exact hna_v 5 3 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hy; simp [Del, L]; done)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl | exact hx13_na hadj | exact hx13_na hadj.symm)
    have hu_out : ∀ k : Fin 6, k ≠ 1 → k ≠ 4 → u k ∉ Del := fun k h1 h4 h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hu_ne_v k h
      · exact h1 (hu_inj h)
      · exact h4 (hu_inj h)
    have hx1_notDel : x₁ ∉ Del := fun h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hx1_out.1 h
      · exact hout_ne_u x₁ hx1_out.2 1 h
      · exact hout_ne_u x₁ hx1_out.2 4 h
    have hx3_notDel : x₃ ∉ Del := fun h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hx3_out.1 h
      · exact hout_ne_u x₃ hx3_out.2 1 h
      · exact hout_ne_u x₃ hx3_out.2 4 h
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide)) (hu_out 2 (by decide) (by decide))
      (Relation.EqvGen.trans _ (u 1) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 1, by simp [es], (he1_vert 1).symm, he1_1.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, he1_4.symm⟩))
    have hf35 : f₀ (u 3) = f₀ (u 5) := hf₀eq _ _ (hu_out 3 (by decide) (by decide)) (hu_out 5 (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 3, by simp [es], (hr_vert 3).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 5, by simp [es], (hr_vert 5).symm, rfl⟩))
    have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ hx1_notDel hx3_notDel (Relation.EqvGen.trans _ (u 4) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂ 2, by simp [es], (he2_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨e₂ 4, by simp [es], (he2_vert 4).symm, rfl⟩))
    have he2_1 : M.vertOf (M.α (e₂ 1)) = u 3 := by
      have ht := (triangulation_ring_step M hS hφ3 (r 4)).2.1
      have hs : M.σ⁻¹ (r 4) = r 3 := M.σ.injective (by rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
      simpa [e₂, hs] using ht
    have he2_5 : M.vertOf (M.α (e₂ 5)) = u 5 := by
      have hpow : e₂ 5 = M.σ⁻¹ (M.α (r 4)) := sigma_pow_deg_sub_one M (M.α (r 4)) hU2_eq6 (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r 4)).1]
      exact vertOf_alpha_sigma_pow_h73 M d₀ 4
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf35 (card_le_three_of_sub_h73
      (a := f₀ (u 3)) (b := f₀ x₁) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 4)) hU2_eq6 w hUw
        fin_cases k
        · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 4]
                                      exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
        · change f₀ x₁ ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
        · change f₀ x₃ ∈ _; rw [← hfx13]; simp
        · change f₀ (M.vertOf (M.α (e₂ 5))) ∈ _; rw [he2_5, ← hf35]; simp)

/-- **Forbidden Configuration Row 2 (Precolored-Triangle `H_{7,3}`):**
`v, U₁, U₂ ∉ T₀`, `deg v = 6`, `deg U₁ ≤ 6`, `deg U₂ = 5` (gap-2 slots `1, 3`). -/
private lemma forbid_row2_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv6 : M.vertexDeg (M.vertOf d₀) = 6)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (hU1_out : M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₂)
    (hU2_out : M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₂)
    (hU1_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) ≤ 6)
    (hU2_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) = 5) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 6) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 6) : M.Vertex := M.vertOf (M.α (r k))
  let e₂ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 3))
  have hr_vert : ∀ k : Fin 6, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf_h73 M d₀ hv6 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg_h73 M d₀ hv6 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 6, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 6, i ≠ j → (i.1 + 1) % 6 ≠ j.1 → (j.1 + 1) % 6 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless_h73 M hchordless d₀ hv6 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have he2_1 : M.vertOf (M.α (e₂ 1)) = u 2 := by
    have ht := (triangulation_ring_step M hS hφ3 (r 3)).2.1
    have hs : M.σ⁻¹ (r 3) = r 2 := M.σ.injective (by rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
    simpa [e₂, hs] using ht
  have he2_4 : M.vertOf (M.α (e₂ 4)) = u 4 := by
    have hpow : e₂ 4 = M.σ⁻¹ (M.α (r 3)) := sigma_pow_deg_sub_one M (M.α (r 3)) hU2_5 (by omega)
    rw [hpow, (triangulation_ring_step M hS hφ3 (r 3)).1]
    exact vertOf_alpha_sigma_pow_h73 M d₀ 3
  let L : Finset M.Vertex := {u 1, u 3}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 := (Finset.card_insert_le _ _).trans (by simp)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with h | h <;> exact hu_ne_v _ h.symm
  have ht0_out : t₀ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.1.symm, hU1_out.1.symm, hU2_out.1.symm⟩
  have ht1_out : t₁ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.1.symm, hU1_out.2.1.symm, hU2_out.2.1.symm⟩
  have ht2_out : t₂ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.2.symm, hU1_out.2.2.symm, hU2_out.2.2.symm⟩
  have hu_out : ∀ k : Fin 6, k ≠ 1 → k ≠ 3 → u k ∉ Del := fun k h1 h3 h => by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hu_ne_v k h
    · exact h1 (hu_inj h)
    · exact h3 (hu_inj h)
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
      | exact fun h => M.toSimpleGraph.ne_of_adj h rfl
      | exact hna_v 1 3 (by decide) (by decide) (by decide)
      | exact hna_v 3 1 (by decide) (by decide) (by decide)
  have hfinish : ∀ f₀ : M.Vertex → H73Vertex,
      (∀ x y, x ∉ Del → y ∉ Del → M.toSimpleGraph.Adj x y → Disjoint (f₀ x).1 (f₀ y).1) →
      f₀ t₀ = c₀ → f₀ t₁ = c₁ → f₀ t₂ = c₂ →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 2) = f₀ (u 4) →
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 1) w).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 hU1_ext
    obtain ⟨φ, hφ_out⟩ := extend_star_threeFoldSevenBipartite M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀prop
      (card_le_two_of_sub_h73 (a := f₀ (u 0)) (b := f₀ (u 5)) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS d₀ hv6 w hvw
        fin_cases k
        · change f₀ (u 0) ∈ _; simp
        · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
        · change f₀ (u 2) ∈ _; rw [← hf02]; simp
        · exact False.elim (hwDel (by change u 3 ∈ Del; simp [Del, L]))
        · change f₀ (u 4) ∈ _; rw [← hf24, ← hf02]; simp
        · change f₀ (u 5) ∈ _; simp)
      (fun U hU => by
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · exact hU1_ext
        · refine card_le_three_of_sub_h73 (a := f₀ (u 2)) (b := f₀ (M.vertOf (M.α (e₂ 2)))) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => ?_
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 3)) hU2_5 w hUw
          fin_cases k
          · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 3]
                                        exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
          · change f₀ (M.vertOf (M.α (e₂ 2))) ∈ _; simp
          · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
          · change f₀ (M.vertOf (M.α (e₂ 4))) ∈ _; rw [he2_4, ← hf24]; simp)
    exact hno ⟨φ, (hφ_out t₀ ht0_out).trans hf0, (hφ_out t₁ ht1_out).trans hf1, (hφ_out t₂ ht2_out).trans hf2⟩
  rcases (show M.vertexDeg (u 1) = 5 ∨ M.vertexDeg (u 1) = 6 by
    have h6 : M.vertexDeg (u 1) ≤ 6 := hU1_6
    have := hdeg5_out (u 1) hU1_out.1 hU1_out.2.1 hU1_out.2.2; omega) with hU1_5 | hU1_eq6
  · let es : List D := [r 0, r 2, r 4]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h <;> exact Or.inl (by rw [h, hr_vert]; simp [Del]))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 0, u 2, u 4} ∅ ∅
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hy; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
            | exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
            | exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
            | exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
        · exact Finset.notMem_empty _ h1
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide)) (hu_out 2 (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (hu_out 2 (by decide) (by decide)) (hu_out 4 (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
    let e₁ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 1))
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (triangulation_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply_h73 M.σ d₀
      simpa [e₁, hs] using ht
    have he1_4 : M.vertOf (M.α (e₁ 4)) = u 2 := by
      have hpow : e₁ 4 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_5 (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r 1)).1]
      simp [u, r, pow_two, Equiv.Perm.mul_apply]
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 (card_le_three_of_sub_h73
      (a := f₀ (u 0)) (b := f₀ (M.vertOf (M.α (e₁ 2)))) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 1)) hU1_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                                      exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ (M.vertOf (M.α (e₁ 2))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 4))) ∈ _; rw [he1_4, ← hf02]; simp)
  · let e₁ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 1))
    let x₁ := M.vertOf (M.α (e₁ 2))
    let x₃ := M.vertOf (M.α (e₁ 4))
    have he1_vert : ∀ k : Fin 6, M.vertOf (e₁ k) = u 1 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 1)) hU1_eq6 k
    have hv5 : 5 ≤ M.vertexDeg v := by dsimp only [v]; omega
    have hx1_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_eq6; omega)
    have hx3_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_eq6; omega)
    have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 6, z ≠ u k := fun z hna k h =>
      hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
    have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
      nonAdj_of_chordless_h73 M hchordless (M.α (r 1)) hU1_eq6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hG12_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
          | exact hu_ne_v 1 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
    let es : List D := [r 0, r 2, r 4, e₁ 2, e₁ 4]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
        · exact Or.inl (by rw [h, he1_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L]))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 0, u 2, u 4} {u 1, x₁, x₃} ∅
          hG12_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, he1_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, he1_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hy; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
            | exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
            | exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
            | exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hy; simp [Del, L]; done)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl | exact hx13_na hadj | exact hx13_na hadj.symm
        · exact Finset.notMem_empty _ h1)
    have hx1_notDel : x₁ ∉ Del := fun h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hx1_out.1 h
      · exact hout_ne_u x₁ hx1_out.2 1 h
      · exact hout_ne_u x₁ hx1_out.2 3 h
    have hx3_notDel : x₃ ∉ Del := fun h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hx3_out.1 h
      · exact hout_ne_u x₃ hx3_out.2 1 h
      · exact hout_ne_u x₃ hx3_out.2 3 h
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide)) (hu_out 2 (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (hu_out 2 (by decide) (by decide)) (hu_out 4 (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
    have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ hx1_notDel hx3_notDel (Relation.EqvGen.trans _ (u 1) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 2, by simp [es], (he1_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, rfl⟩))
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (triangulation_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply_h73 M.σ d₀
      simpa [e₁, hs] using ht
    have he1_5 : M.vertOf (M.α (e₁ 5)) = u 2 := by
      have hpow : e₁ 5 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_eq6 (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r 1)).1]
      simp [u, r, pow_two, Equiv.Perm.mul_apply]
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 (card_le_three_of_sub_h73
      (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 1)) hU1_eq6 w hUw
        fin_cases k
        · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                                      exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ x₁ ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ x₃ ∈ _; rw [← hfx13]; simp
        · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)

/-- **Forbidden Configuration Row 3 (Precolored-Triangle `H_{7,3}`):**
`v, U₁, U₂ ∉ T₀`, `deg v = 5`, `deg U₁ ≤ 6`, `deg U₂ = 5`, and intervening rim vertex `u 2` has `deg ≥ 5`! -/
private lemma forbid_row3_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv5 : M.vertexDeg (M.vertOf d₀) = 5)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (hU1_out : M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₂)
    (hU2_out : M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₂)
    (hmid5 : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₀))))
    (hU1_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) ≤ 6)
    (hU2_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) = 5) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 5) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 5) : M.Vertex := M.vertOf (M.α (r k))
  let e₂ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 3))
  let y := M.vertOf (M.α (e₂ 2))
  have hr_vert : ∀ k : Fin 5, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf_h73 M d₀ hv5 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg_h73 M d₀ hv5 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 5, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 5, i ≠ j → (i.1 + 1) % 5 ≠ j.1 → (j.1 + 1) % 5 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless_h73 M hchordless d₀ hv5 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have he2_vert : ∀ k : Fin 5, M.vertOf (e₂ k) = u 3 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 3)) hU2_5 k
  have he2_1 : M.vertOf (M.α (e₂ 1)) = u 2 := by
    have ht := (triangulation_ring_step M hS hφ3 (r 3)).2.1
    have hs : M.σ⁻¹ (r 3) = r 2 := M.σ.injective (by rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
    simpa [e₂, hs] using ht
  have he2_4 : M.vertOf (M.α (e₂ 4)) = u 4 := by
    have hpow : e₂ 4 = M.σ⁻¹ (M.α (r 3)) := sigma_pow_deg_sub_one M (M.α (r 3)) hU2_5 (by omega)
    rw [hpow, (triangulation_ring_step M hS hφ3 (r 3)).1]
    exact vertOf_alpha_sigma_pow_h73 M d₀ 3
  have hv5' : 5 ≤ M.vertexDeg v := by dsimp only [v]; omega
  have hy_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 3) (hr_vert 3) hv5' 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 3))) = 5 := hU2_5; omega)
  have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 5, z ≠ u k := fun z hna k h =>
    hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
  have hcy_na : ¬ M.toSimpleGraph.Adj (u 4) y := by
    have h := nonAdj_of_chordless_h73 M hchordless (M.α (r 3)) hU2_5 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    change ¬ M.toSimpleGraph.Adj (M.vertOf (M.α (e₂ 4))) y at h; rwa [he2_4] at h
  let L : Finset M.Vertex := {u 1, u 3}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 := (Finset.card_insert_le _ _).trans (by simp)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with h | h <;> exact hu_ne_v _ h.symm
  have ht0_out : t₀ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.1.symm, hU1_out.1.symm, hU2_out.1.symm⟩
  have ht1_out : t₁ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.1.symm, hU1_out.2.1.symm, hU2_out.2.1.symm⟩
  have ht2_out : t₂ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.2.symm, hU1_out.2.2.symm, hU2_out.2.2.symm⟩
  have hu_out : ∀ k : Fin 5, k ≠ 1 → k ≠ 3 → u k ∉ Del := fun k h1 h3 h => by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hu_ne_v k h
    · exact h1 (hu_inj h)
    · exact h3 (hu_inj h)
  have hy_notDel : y ∉ Del := fun h => by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hy_out.1 h
    · exact hout_ne_u y hy_out.2 1 h
    · exact hout_ne_u y hy_out.2 3 h
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
      | exact fun h => M.toSimpleGraph.ne_of_adj h rfl
      | exact hna_v 1 3 (by decide) (by decide) (by decide)
      | exact hna_v 3 1 (by decide) (by decide) (by decide)
  have hG12_disj : Disjoint ({v, u 0, u 2} : Finset M.Vertex) ({u 3, u 4, y} : Finset M.Vertex) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
        | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm
        | exact absurd (hu_inj h) (by decide) | exact hout_ne_u y hy_out.2 _ h.symm
  have hfinish : ∀ f₀ : M.Vertex → H73Vertex,
      (∀ x y, x ∉ Del → y ∉ Del → M.toSimpleGraph.Adj x y → Disjoint (f₀ x).1 (f₀ y).1) →
      f₀ t₀ = c₀ → f₀ t₁ = c₁ → f₀ t₂ = c₂ →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 4) = f₀ y →
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 1) w).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀prop hf0 hf1 hf2 hf02 hf4y hU1_ext
    obtain ⟨φ, hφ_out⟩ := extend_star_threeFoldSevenBipartite M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀prop
      (card_le_two_of_sub_h73 (a := f₀ (u 0)) (b := f₀ (u 4)) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS d₀ hv5 w hvw
        fin_cases k
        · change f₀ (u 0) ∈ _; simp
        · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
        · change f₀ (u 2) ∈ _; rw [← hf02]; simp
        · exact False.elim (hwDel (by change u 3 ∈ Del; simp [Del, L]))
        · change f₀ (u 4) ∈ _; simp)
      (fun U hU => by
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · exact hU1_ext
        · refine card_le_three_of_sub_h73 (a := f₀ (u 2)) (b := f₀ (u 4)) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => ?_
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 3)) hU2_5 w hUw
          fin_cases k
          · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 3]
                                        exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
          · change f₀ y ∈ _; rw [← hf4y]; simp
          · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
          · change f₀ (M.vertOf (M.α (e₂ 4))) ∈ _; rw [he2_4]; simp)
    exact hno ⟨φ, (hφ_out t₀ ht0_out).trans hf0, (hφ_out t₁ ht1_out).trans hf1, (hφ_out t₂ ht2_out).trans hf2⟩
  rcases (show M.vertexDeg (u 1) = 5 ∨ M.vertexDeg (u 1) = 6 by
    have h6 : M.vertexDeg (u 1) ≤ 6 := hU1_6
    have := hdeg5_out (u 1) hU1_out.1 hU1_out.2.1 hU1_out.2.2; omega) with hU1_5 | hU1_eq6
  · let es : List D := [r 0, r 2, e₂ 4, e₂ 2]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, he2_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, he2_vert 2]; simp [Del, L]))
      (fun x w hx hw heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 0, u 2} {u 3, u 4, y} ∅
          hG12_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, he2_vert 4]; simp, by rw [h, he2_4]; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, he2_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hw; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hcy_na hadj | exact hcy_na hadj.symm
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide)) (hu_out 2 (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf4y : f₀ (u 4) = f₀ y := hf₀eq _ _ (hu_out 4 (by decide) (by decide)) hy_notDel
      (Relation.EqvGen.trans _ (u 3) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂ 4, by simp [es], (he2_vert 4).symm, he2_4.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨e₂ 2, by simp [es], (he2_vert 2).symm, rfl⟩))
    let e₁ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 1))
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (triangulation_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply_h73 M.σ d₀
      simpa [e₁, hs] using ht
    have he1_4 : M.vertOf (M.α (e₁ 4)) = u 2 := by
      have hpow : e₁ 4 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_5 (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r 1)).1]
      simp [u, r, pow_two, Equiv.Perm.mul_apply]
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf4y (card_le_three_of_sub_h73
      (a := f₀ (u 0)) (b := f₀ (M.vertOf (M.α (e₁ 2)))) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 1)) hU1_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                                      exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ (M.vertOf (M.α (e₁ 2))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 4))) ∈ _; rw [he1_4, ← hf02]; simp)
  · let e₁ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 1))
    let x₁ := M.vertOf (M.α (e₁ 2))
    let x₃ := M.vertOf (M.α (e₁ 4))
    have he1_vert : ∀ k : Fin 6, M.vertOf (e₁ k) = u 1 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 1)) hU1_eq6 k
    have hx1_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5' 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_eq6; omega)
    have hx3_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5' 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_eq6; omega)
    have hcoll : y ≠ x₁ ∧ y ≠ x₃ := by
      have hss : M.σ (M.σ (r 1)) = r 3 := by dsimp only [r]; simp [pow_succ', Equiv.Perm.mul_apply]
      have hs1 : M.σ (r 1) = r 2 := by dsimp only [r]; simp [pow_succ', Equiv.Perm.mul_apply]
      have h := adj_leaf_y_ne_x1_x3_T0 M hS hφ3 hchordless (r 1) hU1_eq6 (by rw [hs1]; exact hmid5)
      simpa [hss, y, x₁, x₃, e₁, e₂] using h
    have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
      nonAdj_of_chordless_h73 M hchordless (M.α (r 1)) hU1_eq6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hG13_disj : Disjoint ({v, u 0, u 2} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h1 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
        rcases h1 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact hu_ne_v 1 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
    have hG23_disj : Disjoint ({u 3, u 4, y} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h2 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
        rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
          | exact hout_ne_u y hy_out.2 1 h | exact hcoll.1 h | exact hcoll.2 h
    let es : List D := [r 0, r 2, e₂ 4, e₂ 2, e₁ 2, e₁ 4]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, he2_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, he2_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L]))
      (fun x w hx hw heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 0, u 2} {u 3, u 4, y} {u 1, x₁, x₃}
          hG12_disj hG13_disj hG23_disj (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, he2_vert 4]; simp, by rw [h, he2_4]; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, he2_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he1_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he1_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hw; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hcy_na hadj | exact hcy_na hadj.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hx13_na hadj | exact hx13_na hadj.symm)
    have hx1_notDel : x₁ ∉ Del := fun h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hx1_out.1 h
      · exact hout_ne_u x₁ hx1_out.2 1 h
      · exact hout_ne_u x₁ hx1_out.2 3 h
    have hx3_notDel : x₃ ∉ Del := fun h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hx3_out.1 h
      · exact hout_ne_u x₃ hx3_out.2 1 h
      · exact hout_ne_u x₃ hx3_out.2 3 h
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide)) (hu_out 2 (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf4y : f₀ (u 4) = f₀ y := hf₀eq _ _ (hu_out 4 (by decide) (by decide)) hy_notDel
      (Relation.EqvGen.trans _ (u 3) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂ 4, by simp [es], (he2_vert 4).symm, he2_4.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨e₂ 2, by simp [es], (he2_vert 2).symm, rfl⟩))
    have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ hx1_notDel hx3_notDel (Relation.EqvGen.trans _ (u 1) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 2, by simp [es], (he1_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, rfl⟩))
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (triangulation_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply_h73 M.σ d₀
      simpa [e₁, hs] using ht
    have he1_5 : M.vertOf (M.α (e₁ 5)) = u 2 := by
      have hpow : e₁ 5 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_eq6 (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r 1)).1]
      simp [u, r, pow_two, Equiv.Perm.mul_apply]
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf4y (card_le_three_of_sub_h73
      (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 1)) hU1_eq6 w hUw
        fin_cases k
        · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                                      exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ x₁ ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ x₃ ∈ _; rw [← hfx13]; simp
        · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)

set_option maxHeartbeats 600000 in
private lemma forbid_row4_u1_five_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (hU1_out : M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₂)
    (hU2_out : M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₂)
    (hU3_out : M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₂)
    (hmid4 : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₀))))
    (hU3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₀))) = 5)
    (hU1_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 5)
    (hU2_le6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) ≤ 6) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 7) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 7) : M.Vertex := M.vertOf (M.α (r k))
  let f₃ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 5))
  let y := M.vertOf (M.α (f₃ 2))
  have hr_vert : ∀ k : Fin 7, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf_h73 M d₀ hv7 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg_h73 M d₀ hv7 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 7, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 7, i ≠ j → (i.1 + 1) % 7 ≠ j.1 → (j.1 + 1) % 7 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless_h73 M hchordless d₀ hv7 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have hf3_vert : ∀ k : Fin 5, M.vertOf (f₃ k) = u 5 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 5)) hU3_5 k
  have hf3_1 : M.vertOf (M.α (f₃ 1)) = u 4 := by
    have ht := (triangulation_ring_step M hS hφ3 (r 5)).2.1
    have hs : M.σ⁻¹ (r 5) = r 4 := M.σ.injective (by rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
    simpa [f₃, hs] using ht
  have hf3_4 : M.vertOf (M.α (f₃ 4)) = u 6 := by
    have hpow : f₃ 4 = M.σ⁻¹ (M.α (r 5)) := sigma_pow_deg_sub_one M (M.α (r 5)) hU3_5 (by omega)
    rw [hpow, (triangulation_ring_step M hS hφ3 (r 5)).1]
    exact vertOf_alpha_sigma_pow_h73 M d₀ 5
  have hv5 : 5 ≤ M.vertexDeg v := by dsimp only [v]; omega
  have hy_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 5) (hr_vert 5) hv5 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 5))) = 5 := hU3_5; omega)
  have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 7, z ≠ u k := fun z hna k h =>
    hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
  have hdy_na : ¬ M.toSimpleGraph.Adj (u 6) y := by
    have h := nonAdj_of_chordless_h73 M hchordless (M.α (r 5)) hU3_5 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    change ¬ M.toSimpleGraph.Adj (M.vertOf (M.α (f₃ 4))) y at h; rwa [hf3_4] at h
  let L : Finset M.Vertex := {u 1, u 3, u 5}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with h | h | h <;> exact hu_ne_v _ h.symm
  have ht0_out : t₀ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.1.symm, hU1_out.1.symm, hU2_out.1.symm, hU3_out.1.symm⟩
  have ht1_out : t₁ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.1.symm, hU1_out.2.1.symm, hU2_out.2.1.symm, hU3_out.2.1.symm⟩
  have ht2_out : t₂ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.2.symm, hU1_out.2.2.symm, hU2_out.2.2.symm, hU3_out.2.2.symm⟩
  have hu_out : ∀ k : Fin 7, k ≠ 1 → k ≠ 3 → k ≠ 5 → u k ∉ Del := fun k h1 h3 h5 h => by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hu_ne_v k h
    · exact h1 (hu_inj h)
    · exact h3 (hu_inj h)
    · exact h5 (hu_inj h)
  have hy_notDel : y ∉ Del := fun h => by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hy_out.1 h
    · exact hout_ne_u y hy_out.2 1 h
    · exact hout_ne_u y hy_out.2 3 h
    · exact hout_ne_u y hy_out.2 5 h
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
      | exact fun h => M.toSimpleGraph.ne_of_adj h rfl
      | exact hna_v 1 3 (by decide) (by decide) (by decide)
      | exact hna_v 3 1 (by decide) (by decide) (by decide)
      | exact hna_v 1 5 (by decide) (by decide) (by decide)
      | exact hna_v 5 1 (by decide) (by decide) (by decide)
      | exact hna_v 3 5 (by decide) (by decide) (by decide)
      | exact hna_v 5 3 (by decide) (by decide) (by decide)
  have hG12_base_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 5, u 6, y} : Finset M.Vertex) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
        | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm
        | exact absurd (hu_inj h) (by decide) | exact hout_ne_u y hy_out.2 _ h.symm
  have hdeg5_leaf_ext : ∀ (f₀ : M.Vertex → H73Vertex) (i : Fin 5)
      (hdeg : M.vertexDeg (u ⟨i.1 + 1, by omega⟩) = 5)
      (hpair : f₀ (u ⟨i.1, by omega⟩) = f₀ (u ⟨i.1 + 2, by omega⟩)),
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u ⟨i.1 + 1, by omega⟩) w).image f₀).card ≤ 3 := by
    intro f₀ i hdeg hpair
    let e (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r ⟨i.1 + 1, by omega⟩))
    have he1 : M.vertOf (M.α (e 1)) = u ⟨i.1, by omega⟩ := by
      have ht := (triangulation_ring_step M hS hφ3 (r ⟨i.1 + 1, by omega⟩)).2.1
      have hs : M.σ⁻¹ (r ⟨i.1 + 1, by omega⟩) = r ⟨i.1, by omega⟩ := M.σ.injective (by
        rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ'])
      simpa [e, hs] using ht
    have he4 : M.vertOf (M.α (e 4)) = u ⟨i.1 + 2, by omega⟩ := by
      have hpow : e 4 = M.σ⁻¹ (M.α (r ⟨i.1 + 1, by omega⟩)) := sigma_pow_deg_sub_one M (M.α (r ⟨i.1 + 1, by omega⟩)) hdeg (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r ⟨i.1 + 1, by omega⟩)).1]
      exact vertOf_alpha_sigma_pow_h73 M d₀ (i.1 + 1)
    refine card_le_three_of_sub_h73 (a := f₀ (u ⟨i.1, by omega⟩))
      (b := f₀ (M.vertOf (M.α (e 2)))) (c := f₀ (M.vertOf (M.α (e 3)))) fun s hs => ?_
    rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
    obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r ⟨i.1 + 1, by omega⟩)) hdeg w hUw
    fin_cases k
    · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e 0)) = v := by simp [e, M.α_invol, hr_vert ⟨i.1 + 1, by omega⟩]
                                  exact h0 ▸ Finset.mem_insert_self v L))
    · change f₀ (M.vertOf (M.α (e 1))) ∈ _; rw [he1]; simp
    · change f₀ (M.vertOf (M.α (e 2))) ∈ _; simp
    · change f₀ (M.vertOf (M.α (e 3))) ∈ _; simp
    · change f₀ (M.vertOf (M.α (e 4))) ∈ _; rw [he4, ← hpair]; simp
  have hfinish : ∀ f₀ : M.Vertex → H73Vertex,
      (∀ x w, x ∉ Del → w ∉ Del → M.toSimpleGraph.Adj x w → Disjoint (f₀ x).1 (f₀ w).1) →
      f₀ t₀ = c₀ → f₀ t₁ = c₁ → f₀ t₂ = c₂ →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 2) = f₀ (u 4) → f₀ (u 6) = f₀ y →
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 1) w).image f₀).card ≤ 3 →
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 3) w).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 hf6y hU1_ext hU2_ext
    obtain ⟨φ, hφ_out⟩ := extend_star_threeFoldSevenBipartite M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀prop
      (card_le_two_of_sub_h73 (a := f₀ (u 0)) (b := f₀ (u 6)) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS d₀ hv7 w hvw
        fin_cases k
        · change f₀ (u 0) ∈ _; simp
        · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
        · change f₀ (u 2) ∈ _; rw [← hf02]; simp
        · exact False.elim (hwDel (by change u 3 ∈ Del; simp [Del, L]))
        · change f₀ (u 4) ∈ _; rw [← hf24, ← hf02]; simp
        · exact False.elim (hwDel (by change u 5 ∈ Del; simp [Del, L]))
        · change f₀ (u 6) ∈ _; simp)
      (fun U hU => by
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl | rfl
        · exact hU1_ext
        · exact hU2_ext
        · refine card_le_three_of_sub_h73 (a := f₀ (u 4)) (b := f₀ (u 6)) (c := f₀ (M.vertOf (M.α (f₃ 3)))) fun s hs => ?_
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 5)) hU3_5 w hUw
          fin_cases k
          · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (f₃ 0)) = v := by simp [f₃, M.α_invol, hr_vert 5]
                                        exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (f₃ 1))) ∈ _; rw [hf3_1]; simp
          · change f₀ y ∈ _; rw [← hf6y]; simp
          · change f₀ (M.vertOf (M.α (f₃ 3))) ∈ _; simp
          · change f₀ (M.vertOf (M.α (f₃ 4))) ∈ _; rw [hf3_4]; simp)
    exact hno ⟨φ, (hφ_out t₀ ht0_out).trans hf0, (hφ_out t₁ ht1_out).trans hf1, (hφ_out t₂ ht2_out).trans hf2⟩
  have hG1_ind : ∀ x w : M.Vertex, x ∉ Del → w ∉ Del →
      x ∈ ({v, u 0, u 2, u 4} : Finset M.Vertex) → w ∈ ({v, u 0, u 2, u 4} : Finset M.Vertex) →
      ¬ M.toSimpleGraph.Adj x w := fun x w hx hw h1 h2 hadj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> first
      | exact hx (Finset.mem_insert_self v L) | exact hw (Finset.mem_insert_self v L)
      | exact M.toSimpleGraph.ne_of_adj hadj rfl
      | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
      | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
      | exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
      | exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
      | exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
      | exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
  have hG2_ind : ∀ x w : M.Vertex, x ∉ Del → w ∉ Del →
      x ∈ ({u 5, u 6, y} : Finset M.Vertex) → w ∈ ({u 5, u 6, y} : Finset M.Vertex) →
      ¬ M.toSimpleGraph.Adj x w := fun x w hx hw h1 h2 hadj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
      | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done)
      | exact M.toSimpleGraph.ne_of_adj hadj rfl | exact hdy_na hadj | exact hdy_na hadj.symm
  rcases (show M.vertexDeg (u 3) = 5 ∨ M.vertexDeg (u 3) = 6 by
    have h6 : M.vertexDeg (u 3) ≤ 6 := hU2_le6
    have := hdeg5_out (u 3) hU2_out.1 hU2_out.2.1 hU2_out.2.2; omega) with hU2_5 | hU2_6
  · let es : List D := [r 0, r 2, r 4, f₃ 4, f₃ 2]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
        · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L]))
      (fun x w hx hw heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 0, u 2, u 4} {u 5, u 6, y} ∅
          hG12_base_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · exact hG1_ind x w hx hw h1 h2 hadj
        · exact hG2_ind x w hx hw h1 h2 hadj
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide) (by decide)) (hu_out 2 (by decide) (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (hu_out 2 (by decide) (by decide) (by decide)) (hu_out 4 (by decide) (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
    have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (hu_out 6 (by decide) (by decide) (by decide)) hy_notDel
      (Relation.EqvGen.trans _ (u 5) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 hf6y
      (hdeg5_leaf_ext f₀ 0 hU1_5 hf02) (hdeg5_leaf_ext f₀ 2 hU2_5 hf24)
  · let e₂ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 3))
    let x₁ := M.vertOf (M.α (e₂ 2))
    let x₃ := M.vertOf (M.α (e₂ 4))
    have he2_vert : ∀ k : Fin 6, M.vertOf (e₂ k) = u 3 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 3)) hU2_6 k
    have hx1_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 3) (hr_vert 3) hv5 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 3))) = 6 := hU2_6; omega)
    have hx3_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 3) (hr_vert 3) hv5 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 3))) = 6 := hU2_6; omega)
    have hcoll : y ≠ x₁ ∧ y ≠ x₃ := by
      have hss : M.σ (M.σ (r 3)) = r 5 := by dsimp only [r]; simp [pow_succ', Equiv.Perm.mul_apply]
      have hs3 : M.σ (r 3) = r 4 := by dsimp only [r]; simp [pow_succ', Equiv.Perm.mul_apply]
      have h := adj_leaf_y_ne_x1_x3_T0 M hS hφ3 hchordless (r 3) hU2_6 (by rw [hs3]; exact hmid4)
      simpa [hss, y, x₁, x₃, e₂, f₃] using h
    have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
      nonAdj_of_chordless_h73 M hchordless (M.α (r 3)) hU2_6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hG13_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 3, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h1 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact hu_ne_v 3 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
    have hG23_disj : Disjoint ({u 5, u 6, y} : Finset M.Vertex) ({u 3, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h2 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
        rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
          | exact hout_ne_u y hy_out.2 3 h | exact hcoll.1 h | exact hcoll.2 h
    let es : List D := [r 0, r 2, r 4, f₃ 4, f₃ 2, e₂ 2, e₂ 4]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
        · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he2_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he2_vert 4]; simp [Del, L]))
      (fun x w hx hw heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 0, u 2, u 4} {u 5, u 6, y} {u 3, x₁, x₃}
          hG12_base_disj hG13_disj hG23_disj (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he2_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he2_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · exact hG1_ind x w hx hw h1 h2 hadj
        · exact hG2_ind x w hx hw h1 h2 hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl | exact hx13_na hadj | exact hx13_na hadj.symm)
    have hx1_notDel : x₁ ∉ Del := fun h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact hx1_out.1 h
      · exact hout_ne_u x₁ hx1_out.2 1 h
      · exact hout_ne_u x₁ hx1_out.2 3 h
      · exact hout_ne_u x₁ hx1_out.2 5 h
    have hx3_notDel : x₃ ∉ Del := fun h => by
      simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact hx3_out.1 h
      · exact hout_ne_u x₃ hx3_out.2 1 h
      · exact hout_ne_u x₃ hx3_out.2 3 h
      · exact hout_ne_u x₃ hx3_out.2 5 h
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide) (by decide)) (hu_out 2 (by decide) (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (hu_out 2 (by decide) (by decide) (by decide)) (hu_out 4 (by decide) (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
    have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (hu_out 6 (by decide) (by decide) (by decide)) hy_notDel
      (Relation.EqvGen.trans _ (u 5) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
    have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ hx1_notDel hx3_notDel (Relation.EqvGen.trans _ (u 3) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂ 2, by simp [es], (he2_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨e₂ 4, by simp [es], (he2_vert 4).symm, rfl⟩))
    have he2_1 : M.vertOf (M.α (e₂ 1)) = u 2 := by
      have ht := (triangulation_ring_step M hS hφ3 (r 3)).2.1
      have hs : M.σ⁻¹ (r 3) = r 2 := M.σ.injective (by rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
      simpa [e₂, hs] using ht
    have he2_5 : M.vertOf (M.α (e₂ 5)) = u 4 := by
      have hpow : e₂ 5 = M.σ⁻¹ (M.α (r 3)) := sigma_pow_deg_sub_one M (M.α (r 3)) hU2_6 (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r 3)).1]
      exact vertOf_alpha_sigma_pow_h73 M d₀ 3
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 hf6y (hdeg5_leaf_ext f₀ 0 hU1_5 hf02)
      (card_le_three_of_sub_h73 (a := f₀ (u 2)) (b := f₀ x₁) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 3)) hU2_6 w hUw
        fin_cases k
        · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 3]
                                      exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
        · change f₀ x₁ ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
        · change f₀ x₃ ∈ _; rw [← hfx13]; simp
        · change f₀ (M.vertOf (M.α (e₂ 5))) ∈ _; rw [he2_5, ← hf24]; simp)

set_option maxHeartbeats 600000 in
private lemma forbid_row4_u1_six_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (hU1_out : M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₂)
    (hU2_out : M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₂)
    (hU3_out : M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₂)
    (hU3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₀))) = 5)
    (hU1_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 6)
    (hU2_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) = 5) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 7) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 7) : M.Vertex := M.vertOf (M.α (r k))
  let f₃ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 5))
  let y := M.vertOf (M.α (f₃ 2))
  have hr_vert : ∀ k : Fin 7, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf_h73 M d₀ hv7 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg_h73 M d₀ hv7 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 7, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 7, i ≠ j → (i.1 + 1) % 7 ≠ j.1 → (j.1 + 1) % 7 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless_h73 M hchordless d₀ hv7 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have hf3_vert : ∀ k : Fin 5, M.vertOf (f₃ k) = u 5 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 5)) hU3_5 k
  have hf3_1 : M.vertOf (M.α (f₃ 1)) = u 4 := by
    have ht := (triangulation_ring_step M hS hφ3 (r 5)).2.1
    have hs : M.σ⁻¹ (r 5) = r 4 := M.σ.injective (by rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
    simpa [f₃, hs] using ht
  have hf3_4 : M.vertOf (M.α (f₃ 4)) = u 6 := by
    have hpow : f₃ 4 = M.σ⁻¹ (M.α (r 5)) := sigma_pow_deg_sub_one M (M.α (r 5)) hU3_5 (by omega)
    rw [hpow, (triangulation_ring_step M hS hφ3 (r 5)).1]
    exact vertOf_alpha_sigma_pow_h73 M d₀ 5
  have hv5 : 5 ≤ M.vertexDeg v := by dsimp only [v]; omega
  have hy_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 5) (hr_vert 5) hv5 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 5))) = 5 := hU3_5; omega)
  have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 7, z ≠ u k := fun z hna k h =>
    hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
  have hdy_na : ¬ M.toSimpleGraph.Adj (u 6) y := by
    have h := nonAdj_of_chordless_h73 M hchordless (M.α (r 5)) hU3_5 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    change ¬ M.toSimpleGraph.Adj (M.vertOf (M.α (f₃ 4))) y at h; rwa [hf3_4] at h
  let L : Finset M.Vertex := {u 1, u 3, u 5}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with h | h | h <;> exact hu_ne_v _ h.symm
  have ht0_out : t₀ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.1.symm, hU1_out.1.symm, hU2_out.1.symm, hU3_out.1.symm⟩
  have ht1_out : t₁ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.1.symm, hU1_out.2.1.symm, hU2_out.2.1.symm, hU3_out.2.1.symm⟩
  have ht2_out : t₂ ∉ Del := by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_out.2.2.symm, hU1_out.2.2.symm, hU2_out.2.2.symm, hU3_out.2.2.symm⟩
  have hu_out : ∀ k : Fin 7, k ≠ 1 → k ≠ 3 → k ≠ 5 → u k ∉ Del := fun k h1 h3 h5 h => by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hu_ne_v k h
    · exact h1 (hu_inj h)
    · exact h3 (hu_inj h)
    · exact h5 (hu_inj h)
  have hnot_Del_of_out : ∀ z : M.Vertex, z ≠ v → ¬ M.toSimpleGraph.Adj v z → z ∉ Del := fun z hzv hna h => by
    simp only [Del, L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hzv h
    · exact hout_ne_u z hna 1 h
    · exact hout_ne_u z hna 3 h
    · exact hout_ne_u z hna 5 h
  have hy_notDel : y ∉ Del := hnot_Del_of_out y hy_out.1 hy_out.2
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
      | exact fun h => M.toSimpleGraph.ne_of_adj h rfl
      | exact hna_v 1 3 (by decide) (by decide) (by decide)
      | exact hna_v 3 1 (by decide) (by decide) (by decide)
      | exact hna_v 1 5 (by decide) (by decide) (by decide)
      | exact hna_v 5 1 (by decide) (by decide) (by decide)
      | exact hna_v 3 5 (by decide) (by decide) (by decide)
      | exact hna_v 5 3 (by decide) (by decide) (by decide)
  have hG12_base_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 5, u 6, y} : Finset M.Vertex) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
        | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm
        | exact absurd (hu_inj h) (by decide) | exact hout_ne_u y hy_out.2 _ h.symm
  have hdeg5_leaf_ext : ∀ (f₀ : M.Vertex → H73Vertex) (i : Fin 5)
      (hdeg : M.vertexDeg (u ⟨i.1 + 1, by omega⟩) = 5)
      (hpair : f₀ (u ⟨i.1, by omega⟩) = f₀ (u ⟨i.1 + 2, by omega⟩)),
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u ⟨i.1 + 1, by omega⟩) w).image f₀).card ≤ 3 := by
    intro f₀ i hdeg hpair
    let e (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r ⟨i.1 + 1, by omega⟩))
    have he1 : M.vertOf (M.α (e 1)) = u ⟨i.1, by omega⟩ := by
      have ht := (triangulation_ring_step M hS hφ3 (r ⟨i.1 + 1, by omega⟩)).2.1
      have hs : M.σ⁻¹ (r ⟨i.1 + 1, by omega⟩) = r ⟨i.1, by omega⟩ := M.σ.injective (by
        rw [perm_apply_inv_h73]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ'])
      simpa [e, hs] using ht
    have he4 : M.vertOf (M.α (e 4)) = u ⟨i.1 + 2, by omega⟩ := by
      have hpow : e 4 = M.σ⁻¹ (M.α (r ⟨i.1 + 1, by omega⟩)) := sigma_pow_deg_sub_one M (M.α (r ⟨i.1 + 1, by omega⟩)) hdeg (by omega)
      rw [hpow, (triangulation_ring_step M hS hφ3 (r ⟨i.1 + 1, by omega⟩)).1]
      exact vertOf_alpha_sigma_pow_h73 M d₀ (i.1 + 1)
    refine card_le_three_of_sub_h73 (a := f₀ (u ⟨i.1, by omega⟩))
      (b := f₀ (M.vertOf (M.α (e 2)))) (c := f₀ (M.vertOf (M.α (e 3)))) fun s hs => ?_
    rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
    obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r ⟨i.1 + 1, by omega⟩)) hdeg w hUw
    fin_cases k
    · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e 0)) = v := by simp [e, M.α_invol, hr_vert ⟨i.1 + 1, by omega⟩]
                                  exact h0 ▸ Finset.mem_insert_self v L))
    · change f₀ (M.vertOf (M.α (e 1))) ∈ _; rw [he1]; simp
    · change f₀ (M.vertOf (M.α (e 2))) ∈ _; simp
    · change f₀ (M.vertOf (M.α (e 3))) ∈ _; simp
    · change f₀ (M.vertOf (M.α (e 4))) ∈ _; rw [he4, ← hpair]; simp
  have hfinish : ∀ f₀ : M.Vertex → H73Vertex,
      (∀ x w, x ∉ Del → w ∉ Del → M.toSimpleGraph.Adj x w → Disjoint (f₀ x).1 (f₀ w).1) →
      f₀ t₀ = c₀ → f₀ t₁ = c₁ → f₀ t₂ = c₂ →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 2) = f₀ (u 4) → f₀ (u 6) = f₀ y →
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 1) w).image f₀).card ≤ 3 →
      ((Finset.univ.filter fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 3) w).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 hf6y hU1_ext hU2_ext
    obtain ⟨φ, hφ_out⟩ := extend_star_threeFoldSevenBipartite M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀prop
      (card_le_two_of_sub_h73 (a := f₀ (u 0)) (b := f₀ (u 6)) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS d₀ hv7 w hvw
        fin_cases k
        · change f₀ (u 0) ∈ _; simp
        · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
        · change f₀ (u 2) ∈ _; rw [← hf02]; simp
        · exact False.elim (hwDel (by change u 3 ∈ Del; simp [Del, L]))
        · change f₀ (u 4) ∈ _; rw [← hf24, ← hf02]; simp
        · exact False.elim (hwDel (by change u 5 ∈ Del; simp [Del, L]))
        · change f₀ (u 6) ∈ _; simp)
      (fun U hU => by
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl | rfl
        · exact hU1_ext
        · exact hU2_ext
        · refine card_le_three_of_sub_h73 (a := f₀ (u 4)) (b := f₀ (u 6)) (c := f₀ (M.vertOf (M.α (f₃ 3)))) fun s hs => ?_
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 5)) hU3_5 w hUw
          fin_cases k
          · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (f₃ 0)) = v := by simp [f₃, M.α_invol, hr_vert 5]
                                        exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (f₃ 1))) ∈ _; rw [hf3_1]; simp
          · change f₀ y ∈ _; rw [← hf6y]; simp
          · change f₀ (M.vertOf (M.α (f₃ 3))) ∈ _; simp
          · change f₀ (M.vertOf (M.α (f₃ 4))) ∈ _; rw [hf3_4]; simp)
    exact hno ⟨φ, (hφ_out t₀ ht0_out).trans hf0, (hφ_out t₁ ht1_out).trans hf1, (hφ_out t₂ ht2_out).trans hf2⟩
  have hG1_ind : ∀ x w : M.Vertex, x ∉ Del → w ∉ Del →
      x ∈ ({v, u 0, u 2, u 4} : Finset M.Vertex) → w ∈ ({v, u 0, u 2, u 4} : Finset M.Vertex) →
      ¬ M.toSimpleGraph.Adj x w := fun x w hx hw h1 h2 hadj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> first
      | exact hx (Finset.mem_insert_self v L) | exact hw (Finset.mem_insert_self v L)
      | exact M.toSimpleGraph.ne_of_adj hadj rfl
      | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
      | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
      | exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
      | exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
      | exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
      | exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
  have hG2_ind : ∀ x w : M.Vertex, x ∉ Del → w ∉ Del →
      x ∈ ({u 5, u 6, y} : Finset M.Vertex) → w ∈ ({u 5, u 6, y} : Finset M.Vertex) →
      ¬ M.toSimpleGraph.Adj x w := fun x w hx hw h1 h2 hadj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
      | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done)
      | exact M.toSimpleGraph.ne_of_adj hadj rfl | exact hdy_na hadj | exact hdy_na hadj.symm
  let e₁ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 1))
  let x₁ := M.vertOf (M.α (e₁ 2))
  let x₂ := M.vertOf (M.α (e₁ 3))
  let x₃ := M.vertOf (M.α (e₁ 4))
  have he1_vert : ∀ k : Fin 6, M.vertOf (e₁ k) = u 1 := fun k => orbit_pow_mem_vertOf_h73 M (M.α (r 1)) hU1_6 k
  have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
    have ht := (triangulation_ring_step M hS hφ3 (r 1)).2.1
    have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply_h73 M.σ d₀
    simpa [e₁, hs] using ht
  have he1_5 : M.vertOf (M.α (e₁ 5)) = u 2 := by
    have hpow : e₁ 5 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_6 (by omega)
    rw [hpow, (triangulation_ring_step M hS hφ3 (r 1)).1]
    simp [u, r, pow_two, Equiv.Perm.mul_apply]
  have hx1_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_6; omega)
  have hx2_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5 3 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_6; omega)
  have hx3_out := internal_leaf_not_on_ring_T0 M hS hφ3 hchordless (r 1) (hr_vert 1) hv5 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_6; omega)
  have hx1_notDel : x₁ ∉ Del := hnot_Del_of_out x₁ hx1_out.1 hx1_out.2
  have hx2_notDel : x₂ ∉ Del := hnot_Del_of_out x₂ hx2_out.1 hx2_out.2
  have hx3_notDel : x₃ ∉ Del := hnot_Del_of_out x₃ hx3_out.1 hx3_out.2
  have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
    nonAdj_of_chordless_h73 M hchordless (M.α (r 1)) hU1_6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsep4 := row4_four_cycle_sep_T0 M hconn hP hS hφ3 hchordless d₀ hv7 hU1_6 hU3_5
  by_cases hy1 : y = x₁
  · have hdx3 : u 6 ≠ x₃ ∧ ¬ M.toSimpleGraph.Adj (u 6) x₃ := hsep4.1 hy1
    have hG12_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 5, u 1, u 6, y, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h <;> first
          | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm | exact hx3_out.1 h.symm
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u y hy_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
    let es : List D := [r 0, r 2, r 4, f₃ 4, f₃ 2, e₁ 2, e₁ 4]
    obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
      t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
      ht0_out ht1_out ht2_out es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
        · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L]))
      (fun x w hx hw heq hadj => by
        have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 0, u 2, u 4} {u 5, u 1, u 6, y, x₃} ∅
          hG12_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, he1_vert 2]; simp, by rw [h]; change x₁ ∈ _; rw [← hy1]; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, he1_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · exact hG1_ind x w hx hw h1 h2 hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hdy_na hadj | exact hdy_na hadj.symm
            | exact hdx3.2 hadj | exact hdx3.2 hadj.symm
            | exact hx13_na (hy1 ▸ hadj) | exact hx13_na (hy1 ▸ hadj.symm)
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide) (by decide)) (hu_out 2 (by decide) (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (hu_out 2 (by decide) (by decide) (by decide)) (hu_out 4 (by decide) (by decide) (by decide))
      (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
    have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (hu_out 6 (by decide) (by decide) (by decide)) hy_notDel
      (Relation.EqvGen.trans _ (u 5) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
    have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ hx1_notDel hx3_notDel (Relation.EqvGen.trans _ (u 1) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 2, by simp [es], (he1_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, rfl⟩))
    exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 hf6y
      (card_le_three_of_sub_h73 (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ x₂) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 1)) hU1_6 w hUw
        fin_cases k
        · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                                      exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ x₁ ∈ _; simp
        · change f₀ x₂ ∈ _; simp
        · change f₀ x₃ ∈ _; rw [← hfx13]; simp
        · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)
      (hdeg5_leaf_ext f₀ 2 hU2_5 hf24)
  · by_cases hy3 : y = x₃
    · have hx2c : x₂ ≠ u 4 ∧ ¬ M.toSimpleGraph.Adj x₂ (u 4) := hsep4.2 hy3
      have hx2a : ¬ M.toSimpleGraph.Adj x₂ (u 0) := by
        have h := nonAdj_of_chordless_h73 M hchordless (M.α (r 1)) hU1_6 3 1 (by omega) (by omega) (by omega) (by omega) (by omega)
        change ¬ M.toSimpleGraph.Adj x₂ (M.vertOf (M.α (e₁ 1))) at h; rwa [he1_1] at h
      have hx2b : ¬ M.toSimpleGraph.Adj x₂ (u 2) := by
        have h := nonAdj_of_chordless_h73 M hchordless (M.α (r 1)) hU1_6 3 5 (by omega) (by omega) (by omega) (by omega) (by omega)
        change ¬ M.toSimpleGraph.Adj x₂ (M.vertOf (M.α (e₁ 5))) at h; rwa [he1_5] at h
      have hx2_ne_x3 : x₂ ≠ x₃ := fun h => by
        have h1 := hS.2 (e₁ 3) (e₁ 4) ((he1_vert 3).trans (he1_vert 4).symm) h
        exact absurd (orbit_pow_inj_of_deg_h73 M (M.α (r 1)) hU1_6 (a₁ := 3) (a₂ := 4) h1) (by decide)
      have hG12_disj : Disjoint ({v, u 1, u 0, u 2, u 4, x₂} : Finset M.Vertex) ({u 5, u 6, y} : Finset M.Vertex) :=
        Finset.disjoint_left.mpr fun z h1 h2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
            | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm
            | exact absurd (hu_inj h) (by decide) | exact hout_ne_u y hy_out.2 _ h.symm
            | exact hout_ne_u x₂ hx2_out.2 _ h | exact hx2_ne_x3 (h.trans hy3)
      let es : List D := [r 0, r 2, r 4, e₁ 1, e₁ 3, f₃ 4, f₃ 2]
      obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
        t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
        ht0_out ht1_out ht2_out es
        (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h | h
          · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
          · exact Or.inl (by rw [h, he1_vert 1]; simp [Del, L])
          · exact Or.inl (by rw [h, he1_vert 3]; simp [Del, L])
          · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
          · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L]))
        (fun x w hx hw heq hadj => by
          have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 1, u 0, u 2, u 4, x₂} {u 5, u 6, y} ∅
            hG12_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h | h | h | h | h | h
            · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, he1_vert 1]; simp, by rw [h, he1_1]; simp⟩
            · exact Or.inl ⟨by rw [h, he1_vert 3]; simp, by rw [h]; change x₂ ∈ _; simp⟩
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)) heq
          rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact M.toSimpleGraph.ne_of_adj hadj rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> first
              | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done)
              | exact M.toSimpleGraph.ne_of_adj hadj rfl
              | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
              | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
              | exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
              | exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
              | exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
              | exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
              | exact hx2a hadj | exact hx2a hadj.symm
              | exact hx2b hadj | exact hx2b hadj.symm
              | exact hx2c.2 hadj | exact hx2c.2 hadj.symm
          · exact hG2_ind x w hx hw h1 h2 hadj
          · exact Finset.notMem_empty _ h1)
      have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide) (by decide)) (hu_out 2 (by decide) (by decide) (by decide))
        (Relation.EqvGen.trans _ v _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
      have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (hu_out 2 (by decide) (by decide) (by decide)) (hu_out 4 (by decide) (by decide) (by decide))
        (Relation.EqvGen.trans _ v _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
      have hf0x2 : f₀ (u 0) = f₀ x₂ := hf₀eq _ _ (hu_out 0 (by decide) (by decide) (by decide)) hx2_notDel
        (Relation.EqvGen.trans _ (u 1) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 1, by simp [es], (he1_vert 1).symm, he1_1.symm⟩))
          (Relation.EqvGen.rel _ _ ⟨e₁ 3, by simp [es], (he1_vert 3).symm, rfl⟩))
      have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (hu_out 6 (by decide) (by decide) (by decide)) hy_notDel
        (Relation.EqvGen.trans _ (u 5) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
          (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
      exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 hf6y
        (card_le_three_of_sub_h73 (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ x₃) fun s hs => by
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 1)) hU1_6 w hUw
          fin_cases k
          · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                                        exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
          · change f₀ x₁ ∈ _; simp
          · change f₀ x₂ ∈ _; rw [← hf0x2]; simp
          · change f₀ x₃ ∈ _; simp
          · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)
        (hdeg5_leaf_ext f₀ 2 hU2_5 hf24)
    · have hG13_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
        Finset.disjoint_left.mpr fun z h1 h3 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
          rcases h1 with rfl | rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
            | exact hu_ne_v 1 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
            | exact absurd (hu_inj h) (by decide)
            | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
      have hG23_disj : Disjoint ({u 5, u 6, y} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
        Finset.disjoint_left.mpr fun z h2 h3 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
          rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
            | exact absurd (hu_inj h) (by decide)
            | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
            | exact hout_ne_u y hy_out.2 1 h | exact hy1 h | exact hy3 h
      let es : List D := [r 0, r 2, r 4, f₃ 4, f₃ 2, e₁ 2, e₁ 4]
      obtain ⟨f₀, hf₀prop, hf₀eq, hf0, hf1, hf2⟩ := planar_dartList_contraction_precolored_H73 M hP
        t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20 ihV Del ⟨v, Finset.mem_insert_self v L⟩
        ht0_out ht1_out ht2_out es
        (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h | h
          · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
          · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
          · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L])
          · exact Or.inl (by rw [h, he1_vert 2]; simp [Del, L])
          · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L]))
        (fun x w hx hw heq hadj => by
          have hpart := eqvGen_three_disjoint_groups_h73 M es {v, u 0, u 2, u 4} {u 5, u 6, y} {u 1, x₁, x₃}
            hG12_base_disj hG13_disj hG23_disj (fun d hd => by
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h | h | h | h | h | h
            · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)
            · exact Or.inr (Or.inr ⟨by rw [h, he1_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
            · exact Or.inr (Or.inr ⟨by rw [h, he1_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
          rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact M.toSimpleGraph.ne_of_adj hadj rfl
          · exact hG1_ind x w hx hw h1 h2 hadj
          · exact hG2_ind x w hx hw h1 h2 hadj
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
              | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done)
              | exact M.toSimpleGraph.ne_of_adj hadj rfl | exact hx13_na hadj | exact hx13_na hadj.symm)
      have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (hu_out 0 (by decide) (by decide) (by decide)) (hu_out 2 (by decide) (by decide) (by decide))
        (Relation.EqvGen.trans _ v _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
      have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (hu_out 2 (by decide) (by decide) (by decide)) (hu_out 4 (by decide) (by decide) (by decide))
        (Relation.EqvGen.trans _ v _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
      have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (hu_out 6 (by decide) (by decide) (by decide)) hy_notDel
        (Relation.EqvGen.trans _ (u 5) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
          (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
      have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ hx1_notDel hx3_notDel (Relation.EqvGen.trans _ (u 1) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 2, by simp [es], (he1_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, rfl⟩))
      exact hfinish f₀ hf₀prop hf0 hf1 hf2 hf02 hf24 hf6y
        (card_le_three_of_sub_h73 (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ x₂) fun s hs => by
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart_h73 M hS (M.α (r 1)) hU1_6 w hUw
          fin_cases k
          · exact False.elim (hwDel (by have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                                        exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
          · change f₀ x₁ ∈ _; simp
          · change f₀ x₂ ∈ _; simp
          · change f₀ x₃ ∈ _; rw [← hfx13]; simp
          · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)
        (hdeg5_leaf_ext f₀ 2 hU2_5 hf24)

private lemma forbid_row4_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (hU1_out : M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 1) d₀)) ≠ t₂)
    (hU2_out : M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 3) d₀)) ≠ t₂)
    (hU3_out : M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ 5) d₀)) ≠ t₂)
    (hmid4 : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₀))))
    (hU3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₀))) = 5)
    (hU12 : (M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 5 ∧ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) ≤ 6) ∨
            (M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 6 ∧ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) = 5)) : False := by
  rcases hU12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact forbid_row4_u1_five_T0 M hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
      hdeg5_out hchordless hno ihV d₀ hv7 hv_out hU1_out hU2_out hU3_out hmid4 hU3_5 h1 h2
  · exact forbid_row4_u1_six_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
      hchordless hno ihV d₀ hv7 hv_out hU1_out hU2_out hU3_out hU3_5 h1 h2

/-- Mirror-map transport for precolored-triangle minimal counterexamples (`revMap M`). -/
private lemma revMap_min_counterexample_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hdeg4_all : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂) :
    let Mr := revMap M
    ∃ ι : M.Vertex ≃ Mr.Vertex,
      (∀ d : D, ι (M.vertOf d) = Mr.vertOf d) ∧
      Mr.numComps = 1 ∧ Mr.IsPlanarMap ∧ Mr.IsSimpleMap ∧
      (∀ d : D, Mr.φ (Mr.φ (Mr.φ d)) = d) ∧
      Mr.toSimpleGraph.Adj (ι t₀) (ι t₁) ∧
      Mr.toSimpleGraph.Adj (ι t₁) (ι t₂) ∧
      Mr.toSimpleGraph.Adj (ι t₂) (ι t₀) ∧
      (∀ v : Mr.Vertex, v ≠ ι t₀ → v ≠ ι t₁ → v ≠ ι t₂ → 5 ≤ Mr.vertexDeg v) ∧
      (∀ (d₀ : D) (i j : Fin (Mr.vertexDeg (Mr.vertOf d₀))),
        i ≠ j → (i.1 + 1) % Mr.vertexDeg (Mr.vertOf d₀) ≠ j.1 →
        (j.1 + 1) % Mr.vertexDeg (Mr.vertOf d₀) ≠ i.1 →
        ¬ Mr.toSimpleGraph.Adj (Mr.vertOf (Mr.α ((Mr.σ ^ i.1) d₀))) (Mr.vertOf (Mr.α ((Mr.σ ^ j.1) d₀)))) ∧
      (¬ ∃ φ : Mr.toSimpleGraph →g ThreeFoldSevenBipartite, φ (ι t₀) = c₀ ∧ φ (ι t₁) = c₁ ∧ φ (ι t₂) = c₂) ∧
      (∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
        M'.IsPlanarMap → M'.numVertices < Mr.numVertices →
        ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
          M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
          Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
          ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂) := by
  intro Mr
  obtain ⟨hV, _, _, hC, hP_iff, hS_iff, hvert, hdeg, _⟩ := revMap_props M
  let ι : M.Vertex ≃ Mr.Vertex :=
    { toFun := Quotient.lift (fun x => Mr.vertOf x) fun x y h => (hvert x y).mpr (orbitOf_eq_iff.mpr h)
      invFun := Quotient.lift (fun x => M.vertOf x) fun x y h => (hvert x y).mp (orbitOf_eq_iff.mpr h)
      left_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective M.σ v; rfl
      right_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective Mr.σ v; rfl }
  have hadj_iff : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ Mr.toSimpleGraph.Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro ⟨hne, d, rfl, rfl⟩; exact ⟨fun h => hne (ι.injective h), d, rfl, rfl⟩
    · rintro ⟨hne, d, h1, h2⟩; exact ⟨fun h => hne (congrArg ι h), d, ι.injective h1, ι.injective h2⟩
  have hφ2 : ∀ z : D, M.φ (M.φ z) = M.α (M.σ z) := fun z => by
    have h2 : M.σ (M.φ (M.φ (M.φ z))) = M.σ z := congrArg M.σ (hφ3 z)
    rw [CombMap.φ_apply, perm_apply_inv_h73] at h2
    exact M.α.injective (by rw [h2, M.α_invol])
  have hMrφ : ∀ z : D, Mr.φ z = M.α (M.φ (M.φ (M.α z))) := fun z => by
    change M.σ⁻¹⁻¹ (M.α z) = M.α (M.φ (M.φ (M.α z)))
    rw [inv_inv, hφ2 (M.α z), M.α_invol]
  have hφ3' : ∀ d : D, Mr.φ (Mr.φ (Mr.φ d)) = d := fun d => by
    rw [hMrφ, hMrφ, hMrφ, M.α_invol, M.α_invol, hφ3, hφ3, M.α_invol]
  have hdeg5' : ∀ v : Mr.Vertex, v ≠ ι t₀ → v ≠ ι t₁ → v ≠ ι t₂ → 5 ≤ Mr.vertexDeg v := by
    intro v hv0 hv1 hv2
    obtain ⟨d, rfl⟩ := orbitOf_surjective Mr.σ v
    change 5 ≤ Mr.vertexDeg (Mr.vertOf d); rw [hdeg d]
    exact hdeg5_out (M.vertOf d) (fun h => hv0 (congrArg ι h))
      (fun h => hv1 (congrArg ι h)) (fun h => hv2 (congrArg ι h))
  have hchordless' : ∀ (d₀ : D) (i j : Fin (Mr.vertexDeg (Mr.vertOf d₀))),
      i ≠ j → (i.1 + 1) % Mr.vertexDeg (Mr.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % Mr.vertexDeg (Mr.vertOf d₀) ≠ i.1 →
      ¬ Mr.toSimpleGraph.Adj (Mr.vertOf (Mr.α ((Mr.σ ^ i.1) d₀))) (Mr.vertOf (Mr.α ((Mr.σ ^ j.1) d₀))) := by
    intro d₀ i j hij h1 h2 hadj
    let m := M.vertexDeg (M.vertOf d₀)
    have hm : Mr.vertexDeg (Mr.vertOf d₀) = m := hdeg d₀
    have hm4 : 4 ≤ m := hdeg4_all (M.vertOf d₀)
    have hi_lt : i.1 < m := hm ▸ i.2
    have hj_lt : j.1 < m := hm ▸ j.2
    have h1_m : (i.1 + 1) % m ≠ j.1 := by convert h1 using 2; exact hm.symm
    have h2_m : (j.1 + 1) % m ≠ i.1 := by convert h2 using 2; exact hm.symm
    let i' := (m - i.1) % m
    let j' := (m - j.1) % m
    have hpow_i : (Mr.σ ^ i.1) d₀ = (M.σ ^ i') d₀ := by
      rw [revMap_sigma_pow_eq M d₀ i.1 (by omega), sigma_pow_mod_h73 M d₀ rfl]
    have hpow_j : (Mr.σ ^ j.1) d₀ = (M.σ ^ j') d₀ := by
      rw [revMap_sigma_pow_eq M d₀ j.1 (by omega), sigma_pow_mod_h73 M d₀ rfl]
    have hsub_mod : ∀ a < m, (m - a) % m = if a = 0 then 0 else m - a := fun a ha => by
      split_ifs with h0
      · subst h0; simp
      · exact Nat.mod_eq_of_lt (by omega)
    have hadd_mod : ∀ a < m, (a + 1) % m = if a + 1 = m then 0 else a + 1 := fun a ha => by
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hi'_lt : i' < m := Nat.mod_lt _ (by omega)
    have hj'_lt : j' < m := Nat.mod_lt _ (by omega)
    have hi'_eq : i' = if i.1 = 0 then 0 else m - i.1 := hsub_mod i.1 hi_lt
    have hj'_eq : j' = if j.1 = 0 then 0 else m - j.1 := hsub_mod j.1 hj_lt
    have hij_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hi'_ne : i' ≠ j' := by rw [hi'_eq, hj'_eq]; split_ifs <;> omega
    have h1' : (i' + 1) % m ≠ j' := by
      rw [hadd_mod i' hi'_lt, hi'_eq, hj'_eq]; rw [hadd_mod i.1 hi_lt] at h1_m; rw [hadd_mod j.1 hj_lt] at h2_m
      split_ifs at * <;> omega
    have h2' : (j' + 1) % m ≠ i' := by
      rw [hadd_mod j' hj'_lt, hi'_eq, hj'_eq]; rw [hadd_mod i.1 hi_lt] at h1_m; rw [hadd_mod j.1 hj_lt] at h2_m
      split_ifs at * <;> omega
    have hadjM : M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i') d₀))) (M.vertOf (M.α ((M.σ ^ j') d₀))) := by
      rw [← hpow_i, ← hpow_j]; exact (hadj_iff _ _).mpr hadj
    exact nonAdj_of_chordless_h73 M hchordless d₀ rfl i' j' hi'_lt hj'_lt hi'_ne h1' h2' hadjM
  have hno' : ¬ ∃ φ : Mr.toSimpleGraph →g ThreeFoldSevenBipartite, φ (ι t₀) = c₀ ∧ φ (ι t₁) = c₁ ∧ φ (ι t₂) = c₂ := by
    rintro ⟨φ, h0, h1, h2⟩
    exact hno ⟨⟨fun v => φ (ι v), fun {u w} huv => φ.map_rel' ((hadj_iff u w).mp huv)⟩, h0, h1, h2⟩
  exact ⟨ι, fun _ => rfl, hC.trans hconn, hP_iff.mpr hP, hS_iff.mpr hS, hφ3',
    (hadj_iff t₀ t₁).mp ht01, (hadj_iff t₁ t₂).mp ht12, (hadj_iff t₂ t₀).mp ht20,
    hdeg5', hchordless', hno', fun M' hP' hlt => ihV M' hP' (hV ▸ hlt)⟩

/-- **Forbidden Star 1 (`deg v = 5`, Precolored-Triangle `H_{7,3}`):**
For `v ∉ T₀` (`deg v = 5`) and nonconsecutive `u_i, u_j ∉ T₀` with `deg u_i = 5, deg u_j ≤ 6`,
whenever the unique intervening rim vertex `u_s` between `u_i` and `u_j` at gap 2 has `deg u_s ≥ 5`,
derive `False`! -/
private lemma forbid_star_deg5_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg4_all : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv5 : M.vertexDeg (M.vertOf d₀) = 5)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (i j : Fin 5) (hij : i ≠ j) (h1 : (i.1 + 1) % 5 ≠ j.1) (h2 : (j.1 + 1) % 5 ≠ i.1)
    (hi_out : M.vertOf (M.α ((M.σ ^ i.1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ i.1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ i.1) d₀)) ≠ t₂)
    (hj_out : M.vertOf (M.α ((M.σ ^ j.1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ j.1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ j.1) d₀)) ≠ t₂)
    (hmid5 : ∀ s : Fin 5, (((s.1 + 4) % 5 = i.1 ∧ (s.1 + 1) % 5 = j.1) ∨ ((s.1 + 4) % 5 = j.1 ∧ (s.1 + 1) % 5 = i.1)) →
      5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ s.1) d₀))))
    (hi5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) = 5)
    (hj6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₀))) ≤ 6) : False := by
  have hgap : (j.1 + 5 - i.1) % 5 = 2 ∨ (j.1 + 5 - i.1) % 5 = 3 := by
    have := Fin.val_ne_of_ne hij; omega
  rcases hgap with h2g | h3g
  · obtain ⟨ι, hι_mk, _, hP', hS', hφ3', ht01', ht12', ht20', hdeg5', hchord', hno', ihV'⟩ :=
      revMap_min_counterexample_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20
        hdeg4_all hdeg5_out hchordless hno ihV
    have hdeg_eq := (revMap_props M).2.2.2.2.2.2.2.1
    let d₁ := (M.σ ^ ((j.1 + 1) % 5)) d₀
    have hv5' : (revMap M).vertexDeg ((revMap M).vertOf d₁) = 5 := by rw [hdeg_eq d₁, vertOf_sigma_pow_h73, hv5]
    have hp1 : ((revMap M).σ ^ 1) d₁ = (M.σ ^ j.1) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv5 _ 1 (by omega)]; congr 2; omega
    have hp2 : ((revMap M).σ ^ 2) d₁ = (M.σ ^ ((i.1 + 1) % 5)) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv5 _ 2 (by omega)]; congr 2; omega
    have hp3 : ((revMap M).σ ^ 3) d₁ = (M.σ ^ i.1) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv5 _ 3 (by omega)]; congr 2; omega
    have hmid_val : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((i.1 + 1) % 5)) d₀))) :=
      hmid5 ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)
    have hne_ι : ∀ {x : M.Vertex} {t : M.Vertex}, x ≠ t → ι x ≠ ι t := fun h h' => h (ι.injective h')
    exact forbid_row3_T0 (revMap M) hP' hS' hφ3' (ι t₀) (ι t₁) (ι t₂) c₀ c₁ c₂
      ht01' ht12' ht20' hc01 hc12 hc20 hdeg5' hchord' hno' ihV' d₁ hv5'
      ⟨by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.1,
       by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.2.1,
       by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.2.2⟩
      ⟨by rw [hp1, ← hι_mk]; exact hne_ι hj_out.1, by rw [hp1, ← hι_mk]; exact hne_ι hj_out.2.1, by rw [hp1, ← hι_mk]; exact hne_ι hj_out.2.2⟩
      ⟨by rw [hp3, ← hι_mk]; exact hne_ι hi_out.1, by rw [hp3, ← hι_mk]; exact hne_ι hi_out.2.1, by rw [hp3, ← hι_mk]; exact hne_ι hi_out.2.2⟩
      (by rw [hdeg_eq, hp2]; exact hmid_val)
      (by rw [hdeg_eq, hp1]; exact hj6) (by rw [hdeg_eq, hp3]; exact hi5)
  · let d₁ := (M.σ ^ ((j.1 + 4) % 5)) d₀
    have hv5' : M.vertexDeg (M.vertOf d₁) = 5 := by rw [vertOf_sigma_pow_h73, hv5]
    have hp1 : (M.σ ^ 1) d₁ = (M.σ ^ j.1) d₀ := by rw [sigma_pow_shift M d₀ hv5]; congr 2; omega
    have hp2 : (M.σ ^ 2) d₁ = (M.σ ^ ((j.1 + 1) % 5)) d₀ := by rw [sigma_pow_shift M d₀ hv5]; congr 2; omega
    have hp3 : (M.σ ^ 3) d₁ = (M.σ ^ i.1) d₀ := by rw [sigma_pow_shift M d₀ hv5]; congr 2; omega
    have hmid_val : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((j.1 + 1) % 5)) d₀))) :=
      hmid5 ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)
    exact forbid_row3_T0 M hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
      hdeg5_out hchordless hno ihV d₁ hv5'
      (by rwa [vertOf_sigma_pow_h73]) (by rwa [hp1]) (by rwa [hp3])
      (by rw [hp2]; exact hmid_val) (by rw [hp1]; exact hj6) (by rw [hp3]; exact hi5)

/-- **Forbidden Star 2 (`deg v = 6`, Precolored-Triangle `H_{7,3}`):**
For `v ∉ T₀` (`deg v = 6`), NO two nonconsecutive outside neighbors `u_i, u_j ∉ T₀` can have
degrees `(5, ≤ 6)` (unconditionally, even if a `deg = 4` `T₀`-vertex sits between them)! -/
private lemma forbid_star_deg6_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg4_all : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv6 : M.vertexDeg (M.vertOf d₀) = 6)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (i j : Fin 6) (hij : i ≠ j) (h1 : (i.1 + 1) % 6 ≠ j.1) (h2 : (j.1 + 1) % 6 ≠ i.1)
    (hi_out : M.vertOf (M.α ((M.σ ^ i.1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ i.1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ i.1) d₀)) ≠ t₂)
    (hj_out : M.vertOf (M.α ((M.σ ^ j.1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ j.1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ j.1) d₀)) ≠ t₂)
    (hi5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) = 5)
    (hj6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₀))) ≤ 6) : False := by
  have hgap : (j.1 + 6 - i.1) % 6 = 2 ∨ (j.1 + 6 - i.1) % 6 = 3 ∨ (j.1 + 6 - i.1) % 6 = 4 := by
    have := Fin.val_ne_of_ne hij; omega
  rcases hgap with h2g | h3g | h4g
  · obtain ⟨ι, hι_mk, _, hP', hS', hφ3', ht01', ht12', ht20', hdeg5', hchord', hno', ihV'⟩ :=
      revMap_min_counterexample_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20
        hdeg4_all hdeg5_out hchordless hno ihV
    have hdeg_eq := (revMap_props M).2.2.2.2.2.2.2.1
    let d₁ := (M.σ ^ ((j.1 + 1) % 6)) d₀
    have hv6' : (revMap M).vertexDeg ((revMap M).vertOf d₁) = 6 := by rw [hdeg_eq d₁, vertOf_sigma_pow_h73, hv6]
    have hp1 : ((revMap M).σ ^ 1) d₁ = (M.σ ^ j.1) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv6 _ 1 (by omega)]; congr 2; omega
    have hp3 : ((revMap M).σ ^ 3) d₁ = (M.σ ^ i.1) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv6 _ 3 (by omega)]; congr 2; omega
    have hne_ι : ∀ {x : M.Vertex} {t : M.Vertex}, x ≠ t → ι x ≠ ι t := fun h h' => h (ι.injective h')
    exact forbid_row2_T0 (revMap M) hP' hS' hφ3' (ι t₀) (ι t₁) (ι t₂) c₀ c₁ c₂
      ht01' ht12' ht20' hc01 hc12 hc20 hdeg5' hchord' hno' ihV' d₁ hv6'
      ⟨by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.1,
       by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.2.1,
       by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.2.2⟩
      ⟨by rw [hp1, ← hι_mk]; exact hne_ι hj_out.1, by rw [hp1, ← hι_mk]; exact hne_ι hj_out.2.1, by rw [hp1, ← hι_mk]; exact hne_ι hj_out.2.2⟩
      ⟨by rw [hp3, ← hι_mk]; exact hne_ι hi_out.1, by rw [hp3, ← hι_mk]; exact hne_ι hi_out.2.1, by rw [hp3, ← hι_mk]; exact hne_ι hi_out.2.2⟩
      (by rw [hdeg_eq, hp1]; exact hj6) (by rw [hdeg_eq, hp3]; exact hi5)
  · let d₁ := (M.σ ^ ((i.1 + 5) % 6)) d₀
    have hv6' : M.vertexDeg (M.vertOf d₁) = 6 := by rw [vertOf_sigma_pow_h73, hv6]
    have hp1 : (M.σ ^ 1) d₁ = (M.σ ^ i.1) d₀ := by rw [sigma_pow_shift M d₀ hv6]; congr 2; omega
    have hp4 : (M.σ ^ 4) d₁ = (M.σ ^ j.1) d₀ := by rw [sigma_pow_shift M d₀ hv6]; congr 2; omega
    exact forbid_row1_T0 M hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
      hdeg5_out hchordless hno ihV d₁ hv6' (by rwa [vertOf_sigma_pow_h73]) (by rwa [hp1]) (by rwa [hp4])
      (by rw [hp1]; exact hi5) (by rw [hp4]; exact hj6)
  · let d₁ := (M.σ ^ ((j.1 + 5) % 6)) d₀
    have hv6' : M.vertexDeg (M.vertOf d₁) = 6 := by rw [vertOf_sigma_pow_h73, hv6]
    have hp1 : (M.σ ^ 1) d₁ = (M.σ ^ j.1) d₀ := by rw [sigma_pow_shift M d₀ hv6]; congr 2; omega
    have hp3 : (M.σ ^ 3) d₁ = (M.σ ^ i.1) d₀ := by rw [sigma_pow_shift M d₀ hv6]; congr 2; omega
    exact forbid_row2_T0 M hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
      hdeg5_out hchordless hno ihV d₁ hv6' (by rwa [vertOf_sigma_pow_h73]) (by rwa [hp1]) (by rwa [hp3])
      (by rw [hp1]; exact hj6) (by rw [hp3]; exact hi5)

/-- **Forbidden Star 3 (`deg v = 7`, Rotation Form, Precolored-Triangle `H_{7,3}`):**
For `v ∉ T₀` (`deg v = 7`) and `r : Fin 7`, if the three outside neighbors at slots `r`, `(r+2)%7`,
`(r+4)%7` have degrees `{5, 5, ≤ 6}` AND the two intervening slots `(r+1)%7`, `(r+3)%7` have
degree `≥ 5`, derive `False`! -/
private lemma forbid_star_deg7_rot_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg4_all : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂)
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hv_out : M.vertOf d₀ ≠ t₀ ∧ M.vertOf d₀ ≠ t₁ ∧ M.vertOf d₀ ≠ t₂)
    (r : Fin 7)
    (ha_out : M.vertOf (M.α ((M.σ ^ r.1) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ r.1) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ r.1) d₀)) ≠ t₂)
    (hb_out : M.vertOf (M.α ((M.σ ^ ((r.1 + 2) % 7)) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ ((r.1 + 2) % 7)) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ ((r.1 + 2) % 7)) d₀)) ≠ t₂)
    (hc_out : M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₀)) ≠ t₀ ∧ M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₀)) ≠ t₁ ∧ M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₀)) ≠ t₂)
    (hmid1 : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 1) % 7)) d₀))))
    (hmid3 : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 3) % 7)) d₀))))
    (hdeg : (M.vertexDeg (M.vertOf (M.α ((M.σ ^ r.1) d₀))) = 5 ∧
             M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 2) % 7)) d₀))) = 5 ∧
             M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₀))) ≤ 6) ∨
            (M.vertexDeg (M.vertOf (M.α ((M.σ ^ r.1) d₀))) = 5 ∧
             M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₀))) = 5 ∧
             M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 2) % 7)) d₀))) ≤ 6) ∨
            (M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 2) % 7)) d₀))) = 5 ∧
             M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₀))) = 5 ∧
             M.vertexDeg (M.vertOf (M.α ((M.σ ^ r.1) d₀))) ≤ 6)) : False := by
  let d₁ := (M.σ ^ ((r.1 + 6) % 7)) d₀
  have hv7' : M.vertexDeg (M.vertOf d₁) = 7 := by rw [vertOf_sigma_pow_h73, hv7]
  have hp1 : (M.σ ^ 1) d₁ = (M.σ ^ r.1) d₀ := by rw [sigma_pow_shift M d₀ hv7]; congr 2; omega
  have hp3 : (M.σ ^ 3) d₁ = (M.σ ^ ((r.1 + 2) % 7)) d₀ := by rw [sigma_pow_shift M d₀ hv7]; congr 2; omega
  have hp4 : (M.σ ^ 4) d₁ = (M.σ ^ ((r.1 + 3) % 7)) d₀ := by rw [sigma_pow_shift M d₀ hv7]; congr 2; omega
  have hp5 : (M.σ ^ 5) d₁ = (M.σ ^ ((r.1 + 4) % 7)) d₀ := by rw [sigma_pow_shift M d₀ hv7]; congr 2; omega
  rcases hdeg with ⟨ha5, hb5, hc6⟩ | ⟨ha5, hc5, hb6⟩ | ⟨hb5, hc5, ha6⟩
  · -- `(5, 5, ≤ 6)`: reflect in `revMap M` at `s' = (r + 5) % 7`, mapping `(c, b, a)` to `(1, 3, 5)` and `(r+1)%7` to `4`!
    obtain ⟨ι, hι_mk, hconn', hP', hS', hφ3', ht01', ht12', ht20', hdeg5', hchord', hno', ihV'⟩ :=
      revMap_min_counterexample_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20
        hdeg4_all hdeg5_out hchordless hno ihV
    have hdeg_eq := (revMap_props M).2.2.2.2.2.2.2.1
    let d₂ := (M.σ ^ ((r.1 + 5) % 7)) d₀
    have hv7'' : (revMap M).vertexDeg ((revMap M).vertOf d₂) = 7 := by rw [hdeg_eq d₂, vertOf_sigma_pow_h73, hv7]
    have hq1 : ((revMap M).σ ^ 1) d₂ = (M.σ ^ ((r.1 + 4) % 7)) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv7 _ 1 (by omega)]; congr 2; omega
    have hq3 : ((revMap M).σ ^ 3) d₂ = (M.σ ^ ((r.1 + 2) % 7)) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv7 _ 3 (by omega)]; congr 2; omega
    have hq4 : ((revMap M).σ ^ 4) d₂ = (M.σ ^ ((r.1 + 1) % 7)) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv7 _ 4 (by omega)]; congr 2; omega
    have hq5 : ((revMap M).σ ^ 5) d₂ = (M.σ ^ r.1) d₀ := by
      rw [revMap_sigma_pow_shift_h73 M d₀ hv7 _ 5 (by omega)]; congr 2; omega
    have hc_cases : M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₀))) = 5 ∨
        M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₀))) = 6 := by
      have := hdeg5_out _ hc_out.1 hc_out.2.1 hc_out.2.2; omega
    have hne_ι : ∀ {x : M.Vertex} {t : M.Vertex}, x ≠ t → ι x ≠ ι t := fun h h' => h (ι.injective h')
    refine forbid_row4_T0 (revMap M) hconn' hP' hS' hφ3' (ι t₀) (ι t₁) (ι t₂) c₀ c₁ c₂
      ht01' ht12' ht20' hc01 hc12 hc20 hdeg5' hchord' hno' ihV' d₂ hv7''
      ⟨by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.1,
       by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.2.1,
       by rw [← hι_mk, vertOf_sigma_pow_h73]; exact hne_ι hv_out.2.2⟩
      ⟨by rw [hq1, ← hι_mk]; exact hne_ι hc_out.1, by rw [hq1, ← hι_mk]; exact hne_ι hc_out.2.1, by rw [hq1, ← hι_mk]; exact hne_ι hc_out.2.2⟩
      ⟨by rw [hq3, ← hι_mk]; exact hne_ι hb_out.1, by rw [hq3, ← hι_mk]; exact hne_ι hb_out.2.1, by rw [hq3, ← hι_mk]; exact hne_ι hb_out.2.2⟩
      ⟨by rw [hq5, ← hι_mk]; exact hne_ι ha_out.1, by rw [hq5, ← hι_mk]; exact hne_ι ha_out.2.1, by rw [hq5, ← hι_mk]; exact hne_ι ha_out.2.2⟩
      (by rw [hdeg_eq, hq4]; exact hmid1) (by rw [hdeg_eq, hq5]; exact ha5) ?_
    rcases hc_cases with hc5' | hc6'
    · exact Or.inl ⟨by rw [hdeg_eq, hq1]; exact hc5', by rw [hdeg_eq, hq3]; exact le_trans hb5.le (by omega)⟩
    · exact Or.inr ⟨by rw [hdeg_eq, hq1]; exact hc6', by rw [hdeg_eq, hq3]; exact hb5⟩
  · -- `(5, ≤ 6, 5)`: direct shift `d₁`!
    exact forbid_row4_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
      hdeg5_out hchordless hno ihV d₁ hv7' (by rwa [vertOf_sigma_pow_h73]) (by rwa [hp1]) (by rwa [hp3]) (by rwa [hp5])
      (by rw [hp4]; exact hmid3) (by rw [hp5]; exact hc5)
      (Or.inl ⟨by rw [hp1]; exact ha5, by rw [hp3]; exact hb6⟩)
  · -- `(≤ 6, 5, 5)`: direct shift `d₁`!
    have ha_cases : M.vertexDeg (M.vertOf (M.α ((M.σ ^ r.1) d₀))) = 5 ∨
        M.vertexDeg (M.vertOf (M.α ((M.σ ^ r.1) d₀))) = 6 := by
      have := hdeg5_out _ ha_out.1 ha_out.2.1 ha_out.2.2; omega
    refine forbid_row4_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
      hdeg5_out hchordless hno ihV d₁ hv7' (by rwa [vertOf_sigma_pow_h73]) (by rwa [hp1]) (by rwa [hp3]) (by rwa [hp5])
      (by rw [hp4]; exact hmid3) (by rw [hp5]; exact hc5) ?_
    rcases ha_cases with ha5' | ha6'
    · exact Or.inl ⟨by rw [hp1]; exact ha5', by rw [hp3, hb5]; omega⟩
    · exact Or.inr ⟨by rw [hp1]; exact ha6', by rw [hp3]; exact hb5⟩

/-! ### Part 3D: Strict Precolored-Triangle Discharging (`+72` Slack) -/

/-- Type of a precolored vertex `x ∈ T₀`: `0 ↔ deg ≤ 4`, `1 ↔ deg = 5`, `2 ↔ deg = 6`, `3 ↔ deg ≥ 7`. -/
def t0TypeOf (n : ℕ) : Fin 4 :=
  if n ≤ 4 then 0 else if n == 5 then 1 else if n == 6 then 2 else 3

/-- 3-bucket projection of a `T₀`-vertex type (`0 ↔ ≤ 5`, `1 ↔ 6`, `2 ↔ ≥ 7`). -/
def t0Bucket : Fin 4 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

lemma t0Bucket_t0TypeOf (n : ℕ) : t0Bucket (t0TypeOf n) = bucket3 n := by
  unfold t0TypeOf bucket3
  by_cases h4 : n ≤ 4
  · have h5 : n ≤ 5 := by omega
    simp [h4, h5, t0Bucket]
  · by_cases h5 : n = 5
    · subst h5; decide
    · by_cases h6 : n = 6
      · subst h6; decide
      · have h5' : ¬ n ≤ 5 := by omega
        simp [h4, h5, h5', h6, t0Bucket]

/-- Exact 1-neighbor edge-charge cap `cap₁(type(x)) ∈ {-12, -12, -6, 0}` transferred onto each
incident edge `(v, x)` leaving `T₀`. -/
def t0Cap1 : Fin 4 → ℤ
  | ⟨0, _⟩ => -12
  | ⟨1, _⟩ => -12
  | ⟨2, _⟩ => -6
  | ⟨3, _⟩ => 0

lemma t0Cap1_nonpos (t : Fin 4) : t0Cap1 t ≤ 0 := by
  fin_cases t <;> decide

/-- Worst-case outgoing charge from a degree-`7` vertex `x ∈ T₀` whose two `T₀`-neighbors sit at
slots `0` and `1` (receiving `0`). -/
def f0Deg7MaxSent (w : RingWord 3 7) : ℤ :=
  sumFinInt 7 fun k =>
    if k.1 < 2 then 0
    else if w.get k == 0 then
      if w.get ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ == 2 &&
         w.get ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ == 2 then 12 else 6
    else if w.get k == 1 then 3 else 0

/-- **Pure-Kernel Certificate (`deg x = 7, x ∈ T₀`, all `3^7 = 2,187` rings):**
Outgoing charge from `x` is unconditionally at most `36`, so `finalCharge x ≥ 24 - 36 = -12`. -/
theorem cert_f0_deg7_sent_le_36 :
    checkAllRingWords 3 (fun w : RingWord 3 7 => decide (f0Deg7MaxSent w ≤ 36)) = true := by
  decide +kernel

/-- Consecutive outside degree-`5` flank rule when `T₀`-neighbors occupy slots `< m`. -/
def hasConsec5FlanksT0 {d : ℕ} (hd : 0 < d) (m : ℕ) (w : RingWord 3 d) : Bool :=
  allFin d fun k =>
    let kn : Fin d := ⟨(k.1 + 1) % d, Nat.mod_lt _ hd⟩
    let kp : Fin d := ⟨(k.1 + d - 1) % d, Nat.mod_lt _ hd⟩
    let kn2 : Fin d := ⟨(k.1 + 2) % d, Nat.mod_lt _ hd⟩
    !(decide (m ≤ k.1) && decide (m ≤ kn.1) && w.get k == 0 && w.get kn == 0) ||
      ((decide (kp.1 < m) || w.get kp == 2) &&
       (decide (kn2.1 < m) || w.get kn2 == 2))

/-- Star-1 exclusion for `d = 5` with `T₀`-slots `< m` and `d4`-flag `isD4` (conservatively blocking
every star flanking a `deg = 4` `T₀`-slot). -/
def noNonConsecPairDeg5T0 (m : ℕ) (isD4 : Fin 5 → Bool) (w : RingWord 3 5) : Bool :=
  allFin 5 fun i =>
    allFin 5 fun j =>
      let flanksD4 := anyFin 5 fun s =>
        isD4 s &&
          (((s.1 + 4) % 5 == i.1 && (s.1 + 1) % 5 == j.1) ||
           ((s.1 + 4) % 5 == j.1 && (s.1 + 1) % 5 == i.1))
      !(decide (m ≤ i.1) && decide (m ≤ j.1) && isNonConsec 5 i.1 j.1 &&
        w.get i == 0 && w.get j != 2 && !flanksD4)

/-- Star-1 exclusion for `d = 6` with `T₀`-slots `< m` (unconditional on all nonconsecutive outside
pairs, since `forbid_star_deg6_T0` needs no `hmid5` hypothesis). -/
def noNonConsecPairDeg6T0 (m : ℕ) (w : RingWord 3 6) : Bool :=
  allFin 6 fun i =>
    allFin 6 fun j =>
      !(decide (m ≤ i.1) && decide (m ≤ j.1) && isNonConsec 6 i.1 j.1 &&
        w.get i == 0 && w.get j != 2)

/-- Star-2 exclusion for `d = 7` with `T₀`-slots `< m` and `d4`-flag `isD4` (conservatively blocking
every triple with an intervening `deg = 4` `T₀`-slot). -/
def noNonConsecTripleDeg7T0 (m : ℕ) (isD4 : Fin 7 → Bool) (w : RingWord 3 7) : Bool :=
  allFin 7 fun r =>
    let r1 : Fin 7 := ⟨(r.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩
    let r2 : Fin 7 := ⟨(r.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩
    let r3 : Fin 7 := ⟨(r.1 + 3) % 7, Nat.mod_lt _ (by omega)⟩
    let r4 : Fin 7 := ⟨(r.1 + 4) % 7, Nat.mod_lt _ (by omega)⟩
    let a := w.get r
    let b := w.get r2
    let c := w.get r4
    !(decide (m ≤ r.1) && decide (m ≤ r2.1) && decide (m ≤ r4.1) &&
      !isD4 r1 && !isD4 r3 &&
      ((a == 0 && b == 0 && c != 2) ||
       (a == 0 && c == 0 && b != 2) ||
       (b == 0 && c == 0 && a != 2)))

/-- Minimum scaled final charge for an outside degree-`6` vertex whose `T₀`-neighbors occupy slots `< m`. -/
def minFinalScaled3Deg6T0 (m : ℕ) (w : RingWord 3 6) : ℤ :=
  sumFinInt 6 fun k =>
    if w.get k == 2 then 3
    else if decide (m ≤ k.1) && w.get k == 0 then -6
    else 0

/-- Minimum scaled final charge for an outside degree-`7` vertex whose `T₀`-neighbors occupy slots `< m`. -/
def minFinalScaled3Deg7T0 (m : ℕ) (w : RingWord 3 7) : ℤ :=
  24 - sumFinInt 7 fun k =>
    if k.1 < m then 0
    else if w.get k == 0 then
      if w.get ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ == 2 &&
         w.get ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ == 2 then 12 else 6
    else if w.get k == 1 then 3 else 0

/-- Admissibility for an outside vertex with `1` `T₀`-neighbor of type `t₀` at slot `0`. -/
def admissible1T0Deg5 (t₀ : Fin 4) (w : RingWord 3 5) : Bool :=
  hasConsec5FlanksT0 (by omega) 1 w &&
    noNonConsecPairDeg5T0 1 (fun s => decide (s.1 = 0) && (t₀ == 0)) w

def admissible1T0Deg6 (w : RingWord 3 6) : Bool :=
  hasConsec5FlanksT0 (by omega) 1 w && noNonConsecPairDeg6T0 1 w

def admissible1T0Deg7 (t₀ : Fin 4) (w : RingWord 3 7) : Bool :=
  hasConsec5FlanksT0 (by omega) 1 w &&
    noNonConsecTripleDeg7T0 1 (fun s => decide (s.1 = 0) && (t₀ == 0)) w

/-- Admissibility for an outside vertex with `2` `T₀`-neighbors of types `t₀, t₁` at slots `0, 1`. -/
def admissible2T0Deg5 (t₀ t₁ : Fin 4) (w : RingWord 3 5) : Bool :=
  hasConsec5FlanksT0 (by omega) 2 w &&
    noNonConsecPairDeg5T0 2
      (fun s => (decide (s.1 = 0) && (t₀ == 0)) || (decide (s.1 = 1) && (t₁ == 0))) w

def admissible2T0Deg6 (w : RingWord 3 6) : Bool :=
  hasConsec5FlanksT0 (by omega) 2 w && noNonConsecPairDeg6T0 2 w

def admissible2T0Deg7 (t₀ t₁ : Fin 4) (w : RingWord 3 7) : Bool :=
  hasConsec5FlanksT0 (by omega) 2 w &&
    noNonConsecTripleDeg7T0 2
      (fun s => (decide (s.1 = 0) && (t₀ == 0)) || (decide (s.1 = 1) && (t₁ == 0))) w

/-- **Pure-Kernel Certificate (`1` `T₀`-neighbor, `d = 5`, `4 * 3^4 = 324` words):** -/
theorem cert_outside_1T0_deg5 :
    allFin 4 (fun t₀ =>
      checkAllRingWords 3 (fun rest : RingWord 3 4 =>
        let w : RingWord 3 5 := .cons (t0Bucket t₀) rest
        !admissible1T0Deg5 t₀ w || decide (t0Cap1 t₀ ≤ minFinalScaled3Deg5 w))) = true := by
  decide +kernel

/-- **Pure-Kernel Certificate (`1` `T₀`-neighbor, `d = 6`, `4 * 3^5 = 972` words):** -/
theorem cert_outside_1T0_deg6 :
    allFin 4 (fun t₀ =>
      checkAllRingWords 3 (fun rest : RingWord 3 5 =>
        let w : RingWord 3 6 := .cons (t0Bucket t₀) rest
        !admissible1T0Deg6 w || decide (t0Cap1 t₀ ≤ minFinalScaled3Deg6T0 1 w))) = true := by
  decide +kernel

/-- **Pure-Kernel Certificate (`1` `T₀`-neighbor, `d = 7`, `4 * 3^6 = 2,916` words):** -/
theorem cert_outside_1T0_deg7 :
    allFin 4 (fun t₀ =>
      checkAllRingWords 3 (fun rest : RingWord 3 6 =>
        let w : RingWord 3 7 := .cons (t0Bucket t₀) rest
        !admissible1T0Deg7 t₀ w || decide (t0Cap1 t₀ ≤ minFinalScaled3Deg7T0 1 w))) = true := by
  decide +kernel

/-- **Pure-Kernel Certificate (`2` `T₀`-neighbors, `d = 5`, `16 * 3^3 = 432` words):** -/
theorem cert_outside_2T0_deg5 :
    allFin 4 (fun t₀ => allFin 4 (fun t₁ =>
      checkAllRingWords 3 (fun rest : RingWord 3 3 =>
        let w : RingWord 3 5 := .cons (t0Bucket t₀) (.cons (t0Bucket t₁) rest)
        !admissible2T0Deg5 t₀ t₁ w || decide (t0Cap1 t₀ + t0Cap1 t₁ ≤ minFinalScaled3Deg5 w)))) = true := by
  decide +kernel

/-- **Pure-Kernel Certificate (`2` `T₀`-neighbors, `d = 6`, `16 * 3^4 = 1,296` words):** -/
theorem cert_outside_2T0_deg6 :
    allFin 4 (fun t₀ => allFin 4 (fun t₁ =>
      checkAllRingWords 3 (fun rest : RingWord 3 4 =>
        let w : RingWord 3 6 := .cons (t0Bucket t₀) (.cons (t0Bucket t₁) rest)
        !admissible2T0Deg6 w || decide (t0Cap1 t₀ + t0Cap1 t₁ ≤ minFinalScaled3Deg6T0 2 w)))) = true := by
  decide +kernel

/-- **Pure-Kernel Certificate (`2` `T₀`-neighbors, `d = 7`, `16 * 3^5 = 3,888` words):** -/
theorem cert_outside_2T0_deg7 :
    allFin 4 (fun t₀ => allFin 4 (fun t₁ =>
      checkAllRingWords 3 (fun rest : RingWord 3 5 =>
        let w : RingWord 3 7 := .cons (t0Bucket t₀) (.cons (t0Bucket t₁) rest)
        !admissible2T0Deg7 t₀ t₁ w || decide (t0Cap1 t₀ + t0Cap1 t₁ ≤ minFinalScaled3Deg7T0 2 w)))) = true := by
  decide +kernel

/-- Precolored-triangle bonus-pair predicate: `v ∉ T₀` of degree `5` receives an extra `+6` from
`u` (`deg u ≥ 7`) whenever `u` is flanked on `v`'s 5-ring by two `deg ≥ 7` vertices and the other
two neighbors of `v` have degree `≤ 5` (including any `deg = 4` `T₀`-neighbor!). -/
private def IsBonusPairT0 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ : M.Vertex) (u v : M.Vertex) : Prop :=
  (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧
  M.vertexDeg v = 5 ∧ 7 ≤ M.vertexDeg u ∧
  ∃ d : D, M.vertOf d = v ∧ M.vertOf (M.α d) = u ∧
    7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ d))) ∧
    7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d))) ∧
    M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d))) ≤ 5 ∧
    M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d))) ≤ 5

/-- Precolored-triangle directional charge rule (scale `× 24`): identical to Cranston–Rabern
except zero charge is ever sent INTO `{t₀, t₁, t₂}` (while `T₀` vertices of `deg ≥ 6` still send
outward to `V \ T₀`). -/
private noncomputable def sendChargeT0 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ : M.Vertex) (u v : M.Vertex) : ℤ :=
  if (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧ M.toSimpleGraph.Adj u v then
    (if 6 ≤ M.vertexDeg u ∧ M.vertexDeg v = 5 then 6 else 0) +
    (if IsBonusPairT0 M t₀ t₁ t₂ u v then 6 else 0) +
    (if 7 ≤ M.vertexDeg u ∧ M.vertexDeg v = 6 then 3 else 0)
  else 0

private lemma sendChargeT0_eq_zero_of_deg_le_five {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex) (hu : M.vertexDeg u ≤ 5) :
    sendChargeT0 M t₀ t₁ t₂ u v = 0 := by
  unfold sendChargeT0
  have hnb : ¬ IsBonusPairT0 M t₀ t₁ t₂ u v := fun h => by have := h.2.2.1; omega
  by_cases hc : (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧ M.toSimpleGraph.Adj u v
  · rw [ite_eq_left hc, ite_eq_right hnb]; split_ifs <;> omega
  · rw [ite_eq_right hc]

private lemma sendChargeT0_le_six_of_deg_eq_six {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex) (hu : M.vertexDeg u = 6) :
    sendChargeT0 M t₀ t₁ t₂ u v ≤ 6 := by
  unfold sendChargeT0
  have hnb : ¬ IsBonusPairT0 M t₀ t₁ t₂ u v := fun h => by have := h.2.2.1; omega
  by_cases hc : (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧ M.toSimpleGraph.Adj u v
  · rw [ite_eq_left hc, ite_eq_right hnb]; split_ifs <;> omega
  · rw [ite_eq_right hc]; omega

private lemma sendChargeT0_eq_zero_of_deg_eq_six_of_ne_five {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex) (hu : M.vertexDeg u = 6) (hv : M.vertexDeg v ≠ 5) :
    sendChargeT0 M t₀ t₁ t₂ u v = 0 := by
  unfold sendChargeT0
  have hnb : ¬ IsBonusPairT0 M t₀ t₁ t₂ u v := fun h => by have := h.2.2.1; omega
  by_cases hc : (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧ M.toSimpleGraph.Adj u v
  · rw [ite_eq_left hc, ite_eq_right hnb]; split_ifs <;> omega
  · rw [ite_eq_right hc]

private lemma sendChargeT0_ge_six_of_deg_five {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex)
    (hvOut : v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) (hadj : M.toSimpleGraph.Adj u v)
    (hu : 6 ≤ M.vertexDeg u) (hv : M.vertexDeg v = 5) :
    6 ≤ sendChargeT0 M t₀ t₁ t₂ u v := by
  unfold sendChargeT0
  rw [ite_eq_left ⟨hvOut, hadj⟩, ite_eq_left ⟨hu, hv⟩]; split_ifs <;> omega

private lemma sendChargeT0_ge_twelve_of_bonus {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex)
    (hadj : M.toSimpleGraph.Adj u v) (hbp : IsBonusPairT0 M t₀ t₁ t₂ u v) :
    12 ≤ sendChargeT0 M t₀ t₁ t₂ u v := by
  unfold sendChargeT0
  have h6 : 6 ≤ M.vertexDeg u := by have := hbp.2.2.1; omega
  rw [ite_eq_left ⟨hbp.1, hadj⟩, ite_eq_left ⟨h6, hbp.2.1⟩, ite_eq_left hbp]; split_ifs <;> omega

private lemma sendChargeT0_ge_three_of_deg_six {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex)
    (hvOut : v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) (hadj : M.toSimpleGraph.Adj u v)
    (hu : 7 ≤ M.vertexDeg u) (hv : M.vertexDeg v = 6) :
    3 ≤ sendChargeT0 M t₀ t₁ t₂ u v := by
  unfold sendChargeT0
  rw [ite_eq_left ⟨hvOut, hadj⟩]; split_ifs <;> omega

private lemma sendChargeT0_le_twelve {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex) :
    sendChargeT0 M t₀ t₁ t₂ u v ≤ 12 := by
  unfold sendChargeT0
  by_cases hc : (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧ M.toSimpleGraph.Adj u v
  · rw [ite_eq_left hc]; split_ifs <;> omega
  · rw [ite_eq_right hc]; omega

private lemma sendChargeT0_le_six_of_not_bonus {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex) (hnb : ¬ IsBonusPairT0 M t₀ t₁ t₂ u v) :
    sendChargeT0 M t₀ t₁ t₂ u v ≤ 6 := by
  unfold sendChargeT0
  by_cases hc : (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧ M.toSimpleGraph.Adj u v
  · rw [ite_eq_left hc, ite_eq_right hnb]; split_ifs <;> omega
  · rw [ite_eq_right hc]; omega

private lemma sendChargeT0_le_three_of_ne_five {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex) (hv : M.vertexDeg v ≠ 5) :
    sendChargeT0 M t₀ t₁ t₂ u v ≤ 3 := by
  unfold sendChargeT0
  have hnb : ¬ IsBonusPairT0 M t₀ t₁ t₂ u v := fun h => hv h.2.1
  by_cases hc : (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧ M.toSimpleGraph.Adj u v
  · rw [ite_eq_left hc, ite_eq_right hnb]; split_ifs <;> omega
  · rw [ite_eq_right hc]; omega

private lemma sendChargeT0_eq_zero_of_ge_seven {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex) (hv : 7 ≤ M.vertexDeg v) :
    sendChargeT0 M t₀ t₁ t₂ u v = 0 := by
  unfold sendChargeT0
  have hnb : ¬ IsBonusPairT0 M t₀ t₁ t₂ u v := fun h => by have := h.2.1; omega
  by_cases hc : (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) ∧ M.toSimpleGraph.Adj u v
  · rw [ite_eq_left hc, ite_eq_right hnb]; split_ifs <;> omega
  · rw [ite_eq_right hc]

private lemma sendChargeT0_le_bucket {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (t₀ t₁ t₂ u v : M.Vertex) :
    sendChargeT0 M t₀ t₁ t₂ u v ≤
      if bucket3 (M.vertexDeg v) = 0 then
        if decide (IsBonusPairT0 M t₀ t₁ t₂ u v) = true then 12 else 6
      else if bucket3 (M.vertexDeg v) = 1 then 3 else 0 := by
  by_cases h5 : M.vertexDeg v ≤ 5
  · rw [ite_eq_left (by unfold bucket3; simp [h5])]
    by_cases hbp : IsBonusPairT0 M t₀ t₁ t₂ u v
    · rw [ite_eq_left (decide_eq_true_eq.mpr hbp)]; exact sendChargeT0_le_twelve M t₀ t₁ t₂ u v
    · rw [ite_eq_right (by simp [hbp])]; exact sendChargeT0_le_six_of_not_bonus M t₀ t₁ t₂ u v hbp
  · have hne0 : bucket3 (M.vertexDeg v) ≠ 0 := by
      unfold bucket3; simp only [h5, ↓reduceIte]; split_ifs <;> decide
    rw [ite_eq_right hne0]
    by_cases h6 : M.vertexDeg v = 6
    · rw [ite_eq_left (by unfold bucket3; simp [h6])]
      exact sendChargeT0_le_three_of_ne_five M t₀ t₁ t₂ u v (by omega)
    · have hne1 : bucket3 (M.vertexDeg v) ≠ 1 := by
        unfold bucket3; simp [h5, h6]
      rw [ite_eq_right hne1, sendChargeT0_eq_zero_of_ge_seven M t₀ t₁ t₂ u v (by omega)]

private lemma bucket3_eq_zero_iff (n : ℕ) : bucket3 n = 0 ↔ n ≤ 5 := by
  unfold bucket3
  by_cases h5 : n ≤ 5
  · simp [h5]
  · by_cases h6 : n = 6
    · subst h6; decide
    · simp [h5, h6]

private lemma bucket3_eq_one_iff (n : ℕ) : bucket3 n = 1 ↔ n = 6 := by
  unfold bucket3
  by_cases h5 : n ≤ 5
  · simp only [h5, ↓reduceIte]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · by_cases h6 : n = 6
    · subst h6; decide
    · simp [h5, h6]

private lemma bucket3_eq_two_iff (n : ℕ) : bucket3 n = 2 ↔ 7 ≤ n := by
  unfold bucket3
  by_cases h5 : n ≤ 5
  · simp only [h5, ↓reduceIte]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · by_cases h6 : n = 6
    · subst h6; decide
    · simp only [h5, ↓reduceIte, beq_iff_eq, h6, true_iff]; omega

set_option maxHeartbeats 2400000 in
/-- **Strict Precolored-Triangle Discharging Contradiction (`+72` Slack):**
No minimal counterexample to `planar_precoloredTriangle_extension_H73` can exist: total final
charge is `-288` by Euler's formula, whereas charging outside deficits onto the edges leaving `T₀`
yields total charge `≥ 3 * (-72) = -216`. -/
private lemma min_counterexample_discharging_false_T0 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1)
    (hdeg4_all : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v)
    (hdeg5_out : ∀ v : M.Vertex, v ≠ t₀ → v ≠ t₁ → v ≠ t₂ → 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices →
      ∀ (a₀ a₁ a₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
        M'.toSimpleGraph.Adj a₀ a₁ → M'.toSimpleGraph.Adj a₁ a₂ → M'.toSimpleGraph.Adj a₂ a₀ →
        Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
        ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ a₀ = k₀ ∧ φ a₁ = k₁ ∧ φ a₂ = k₂) :
    False := by
  let T0set : Finset M.Vertex := {t₀, t₁, t₂}
  have hmem_T0 : ∀ v : M.Vertex, v ∉ T0set ↔ (v ≠ t₀ ∧ v ≠ t₁ ∧ v ≠ t₂) := fun v => by
    simp only [T0set, Finset.mem_insert, Finset.mem_singleton, not_or]
  have hT0_adj : ∀ x ∈ T0set, ∀ y ∈ T0set, x ≠ y → M.toSimpleGraph.Adj x y := by
    intro x hx y hy hne
    simp only [T0set, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
      | exact False.elim (hne rfl)
      | exact ht01 | exact ht01.symm | exact ht12 | exact ht12.symm | exact ht20 | exact ht20.symm
  have hT0_card : T0set.card = 3 := by
    have h01 : t₀ ≠ t₁ := M.toSimpleGraph.ne_of_adj ht01
    have h12 : t₁ ≠ t₂ := M.toSimpleGraph.ne_of_adj ht12
    have h02 : t₀ ≠ t₂ := (M.toSimpleGraph.ne_of_adj ht20).symm
    simp only [T0set]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  let ch0 (v : M.Vertex) : ℤ := 24 * ((M.vertexDeg v : ℤ) - 6)
  let send := sendChargeT0 M t₀ t₁ t₂
  let finalCharge (v : M.Vertex) : ℤ := finalChargeOfSendInt ch0 send v
  have hcons : ∑ v : M.Vertex, finalCharge v = -288 := by
    change ∑ v : M.Vertex, finalChargeOfSendInt ch0 send v = -288
    rw [sum_finalChargeOfSend_int ch0 send]
    have hsc := triangulation_scaled_charge_sum M hconn hP hface3 24
    simpa [ch0] using hsc
  have hsend_nonneg : ∀ u w : M.Vertex, 0 ≤ send u w := fun u w => by
    dsimp only [send, sendChargeT0]; split_ifs <;> omega
  have hsend_in_T0 : ∀ u x : M.Vertex, x ∈ T0set → send u x = 0 := fun u x hx => by
    have hnot : ¬ (x ≠ t₀ ∧ x ≠ t₁ ∧ x ≠ t₂) := by rw [← hmem_T0]; exact not_not.mpr hx
    simp [send, sendChargeT0, hnot]
  have hsend_nonAdj : ∀ u w : M.Vertex, ¬ M.toSimpleGraph.Adj u w → send u w = 0 := fun u w hna => by
    simp [send, sendChargeT0, hna]
  have hbonus_flanks : ∀ (d : D), IsBonusPairT0 M t₀ t₁ t₂ (M.vertOf d) (M.vertOf (M.α d)) →
      7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ d))) ∧
      7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d))) := by
    intro d ⟨_, _, _, d', hdv, hdu, hσ, hσinv, _, _⟩
    have hd_eq : d' = M.α d := hS.2 d' (M.α d) hdv (by rw [M.α_invol]; exact hdu)
    subst hd_eq
    have htri := triangulation_ring_step M hS hφ3 (M.α d)
    rw [M.α_invol] at htri
    exact ⟨htri.2.1.symm ▸ hσinv, htri.1.symm ▸ hσ⟩
  -- Helper: consecutive outside degree-`5` neighbors around an outside vertex `v ∉ T₀` force any
  -- outside outer flank to have degree `≥ 7`!
  have hconsec5_flanks_out : ∀ (d : D), M.vertOf d ∉ T0set →
      M.vertOf (M.α d) ∉ T0set → M.vertexDeg (M.vertOf (M.α d)) = 5 →
      (M.vertOf (M.α (M.σ d)) ∉ T0set → M.vertexDeg (M.vertOf (M.α (M.σ d))) = 5 →
        M.vertOf (M.α (M.σ⁻¹ d)) ∉ T0set → 7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d)))) ∧
      (M.vertOf (M.α (M.σ⁻¹ d)) ∉ T0set → M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d))) = 5 →
        M.vertOf (M.α (M.σ d)) ∉ T0set → 7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ d)))) := by
    intro d hvOut huOut hU5
    have htri := triangulation_ring_step M hS hφ3 d
    have h4_eq : (M.σ ^ 4) (M.α d) = M.σ⁻¹ (M.α d) := sigma_pow_deg_sub_one M (M.α d) hU5 (by omega)
    have h0_u : M.vertOf (M.α ((M.σ ^ 0) (M.α d))) = M.vertOf d := by simp [M.α_invol]
    have h1_u : M.vertOf (M.α ((M.σ ^ 1) (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) := by simpa using htri.2.1
    have h4_u : M.vertOf (M.α ((M.σ ^ 4) (M.α d))) = M.vertOf (M.α (M.σ d)) := by rw [h4_eq]; exact htri.1
    have hmid_v : ∀ s : Fin 5,
        (((s.1 + 4) % 5 = 4 ∧ (s.1 + 1) % 5 = 1) ∨ ((s.1 + 4) % 5 = 1 ∧ (s.1 + 1) % 5 = 4)) →
        5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ s.1) (M.α d)))) := fun s hs => by
      have hs0 : s.1 = 0 := by omega
      rw [hs0, h0_u]
      exact hdeg5_out _ ((hmem_T0 _).mp hvOut).1 ((hmem_T0 _).mp hvOut).2.1 ((hmem_T0 _).mp hvOut).2.2
    have h1_u' : M.vertOf (M.α ((M.σ ^ (1 : Fin 5).1) (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) := h1_u
    have h4_u' : M.vertOf (M.α ((M.σ ^ (4 : Fin 5).1) (M.α d))) = M.vertOf (M.α (M.σ d)) := h4_u
    constructor
    · intro hnOut hnext5 hpOut
      by_contra hlt; push Not at hlt
      exact forbid_star_deg5_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
        hdeg4_all hdeg5_out hchordless hno ihV (M.α d) hU5 ((hmem_T0 _).mp huOut) 4 1
        (by decide) (by decide) (by decide)
        (by rw [h4_u']; exact (hmem_T0 _).mp hnOut)
        (by rw [h1_u']; exact (hmem_T0 _).mp hpOut)
        hmid_v
        (by rw [h4_u']; exact hnext5)
        (by rw [h1_u']; omega)
    · intro hpOut hprev5 hnOut
      by_contra hlt; push Not at hlt
      exact forbid_star_deg5_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
        hdeg4_all hdeg5_out hchordless hno ihV (M.α d) hU5 ((hmem_T0 _).mp huOut) 1 4
        (by decide) (by decide) (by decide)
        (by rw [h1_u']; exact (hmem_T0 _).mp hpOut)
        (by rw [h4_u']; exact (hmem_T0 _).mp hnOut)
        (fun s hs => hmid_v s hs.symm)
        (by rw [h1_u']; exact hprev5)
        (by rw [h4_u']; omega)
  -- Helper: any vertex of degree `≥ 8` (inside OR outside `T₀`) has `0 ≤ finalCharge v`!
  have hdeg8_nonneg : ∀ v : M.Vertex, 8 ≤ M.vertexDeg v → 0 ≤ finalCharge v := by
    intro v hv8
    obtain ⟨d₀, hdv⟩ := orbitOf_surjective M.σ v
    change M.vertOf d₀ = v at hdv
    let m := M.vertexDeg v
    have hm : M.vertexDeg (M.vertOf d₀) = m := by rw [hdv]
    have hin_nn : 0 ≤ ∑ w : M.Vertex, send w v := Finset.sum_nonneg fun w _ => hsend_nonneg w v
    have hout_eq : ∑ w : M.Vertex, send v w =
        ∑ k : Fin m, send v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) :=
      sum_neighbors_eq_ring_sum M hS d₀ hm (fun w => send v w) (fun w hna => hsend_nonAdj v w (hdv ▸ hna))
    let b : Fin m → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))))
    let isBon : Fin m → Bool := fun k => decide (IsBonusPairT0 M t₀ t₁ t₂ v (M.vertOf (M.α ((M.σ ^ k.1) d₀))))
    let s : Fin m → ℤ := fun k => send v (M.vertOf (M.α ((M.σ ^ k.1) d₀)))
    have hnn := highDeg_donor_finalCharge_nonneg (m := m) hv8 b isBon s
      (fun k hk => by
        have hbp : IsBonusPairT0 M t₀ t₁ t₂ v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) := decide_eq_true_eq.mp hk
        exact (bucket3_eq_zero_iff _).mpr (by have := hbp.2.1; omega))
      (fun k hk => by
        have hbp : IsBonusPairT0 M t₀ t₁ t₂ v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) := decide_eq_true_eq.mp hk
        have hfl := (hbonus_flanks ((M.σ ^ k.1) d₀)
          (by rwa [(vertOf_sigma_pow_h73 M d₀ k.1).trans hdv])).1
        have hstep : M.σ ((M.σ ^ k.1) d₀) = (M.σ ^ ((k.1 + 1) % m)) d₀ := by
          simpa using sigma_pow_shift M d₀ hm k.1 1
        rw [hstep] at hfl
        exact (bucket3_eq_two_iff _).mpr hfl)
      (fun k => sendChargeT0_le_bucket M t₀ t₁ t₂ v (M.vertOf (M.α ((M.σ ^ k.1) d₀))))
    change 0 ≤ 24 * ((m : ℤ) - 6) + (∑ w : M.Vertex, send w v) - (∑ w : M.Vertex, send v w)
    rw [hout_eq]; change 0 ≤ 24 * ((m : ℤ) - 6) + (∑ w : M.Vertex, send w v) - ∑ k : Fin m, s k
    linarith
  -- Helper: ring-word lower bounds for `v ∉ T₀` of degree `d ∈ {5, 6, 7}` with `T₀`-slots `< kT0` (`kT0 ∈ {0, 1, 2}`).
  have hfc_ge_deg5 : ∀ (d₁ : D), M.vertOf d₁ ∉ T0set → M.vertexDeg (M.vertOf d₁) = 5 →
      let w : Fin 5 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
      minFinalScaled3Deg5 (RingWord.ofFn w) ≤ finalCharge (M.vertOf d₁) := by
    intro d₁ hvOut h5 w
    let v := M.vertOf d₁
    have hch : ch0 v = -24 := by dsimp only [ch0, v]; omega
    have hout0 : ∑ u : M.Vertex, send v u = 0 := Finset.sum_eq_zero fun u _ =>
      sendChargeT0_eq_zero_of_deg_le_five M t₀ t₁ t₂ v u (by dsimp only [v]; omega)
    have hin_eq : ∑ u : M.Vertex, send u v =
        ∑ k : Fin 5, send (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v :=
      sum_neighbors_eq_ring_sum M hS d₁ h5 (fun u => send u v)
        (fun u hna => hsend_nonAdj u v (fun ha => hna ha.symm))
    have hbase : ∀ k : Fin 5,
        (if (RingWord.ofFn w).get k != 0 then (6 : ℤ) else 0) ≤
        send (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v := fun k => by
      rw [RingWord.get_ofFn]
      have hadj : M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v :=
        ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k.1) d₁, vertOf_sigma_pow_h73 M d₁ k.1, rfl⟩).symm
      by_cases h0 : w k = 0
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact hsend_nonneg _ _
      · have hge6 : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))) := by
          have hnot5 : ¬ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))) ≤ 5 :=
            fun hle => h0 ((bucket3_eq_zero_iff _).mpr hle)
          omega
        simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
        exact sendChargeT0_ge_six_of_deg_five M t₀ t₁ t₂ _ v ((hmem_T0 v).mp hvOut) hadj hge6 h5
    change -24 + sumFinInt 5 (fun k => if (RingWord.ofFn w).get k != 0 then 6 else 0) +
        (if hasBonusShift5 (RingWord.ofFn w) then 6 else 0) ≤ ch0 v + (∑ u : M.Vertex, send u v) - ∑ u : M.Vertex, send v u
    rw [sumFinInt_eq_sum, hch, hout0, sub_zero, hin_eq]
    by_cases hbon : hasBonusShift5 (RingWord.ofFn w) = true
    · simp only [hbon, ↓reduceIte]
      unfold hasBonusShift5 at hbon
      rw [anyFin_eq_true_iff] at hbon
      obtain ⟨s, hs⟩ := hbon
      simp only [RingWord.get_ofFn, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩
      let k₀ : Fin 5 := ⟨(s.1 + 3) % 5, Nat.mod_lt _ (by omega)⟩
      have hk0_bon : IsBonusPairT0 M t₀ t₁ t₂ (M.vertOf (M.α ((M.σ ^ k₀.1) d₁))) v := by
        refine ⟨(hmem_T0 v).mp hvOut, h5, (bucket3_eq_two_iff _).mp hs3,
          (M.σ ^ k₀.1) d₁, vertOf_sigma_pow_h73 M d₁ k₀.1, rfl, ?_, ?_, ?_, ?_⟩
        · have hstep : M.σ ((M.σ ^ k₀.1) d₁) = (M.σ ^ ((s.1 + 4) % 5)) d₁ := by
            have := sigma_pow_shift M d₁ h5 k₀.1 1
            simpa [k₀, show ((s.1 + 3) % 5 + 1) % 5 = (s.1 + 4) % 5 by omega] using this
          rw [hstep]; exact (bucket3_eq_two_iff _).mp hs4
        · have hstep : M.σ⁻¹ ((M.σ ^ k₀.1) d₁) = (M.σ ^ ((s.1 + 2) % 5)) d₁ := by
            rw [← sigma_pow_deg_sub_one M ((M.σ ^ k₀.1) d₁) (by rw [vertOf_sigma_pow_h73, h5]) (by omega),
              sigma_pow_shift M d₁ h5 k₀.1 4]
            congr 2; dsimp only [k₀]; omega
          rw [hstep]; exact (bucket3_eq_two_iff _).mp hs2
        · have hstep : (M.σ ^ 2) ((M.σ ^ k₀.1) d₁) = (M.σ ^ s.1) d₁ := by
            rw [sigma_pow_shift M d₁ h5 k₀.1 2]; congr 2; dsimp only [k₀]; omega
          rw [hstep]; exact (bucket3_eq_zero_iff _).mp hs0
        · have hstep : (M.σ ^ 3) ((M.σ ^ k₀.1) d₁) = (M.σ ^ ((s.1 + 1) % 5)) d₁ := by
            rw [sigma_pow_shift M d₁ h5 k₀.1 3]; congr 2; dsimp only [k₀]; omega
          rw [hstep]; exact (bucket3_eq_zero_iff _).mp hs1
      have hk0_ge : (if (RingWord.ofFn w).get k₀ != 0 then (6 : ℤ) else 0) + 6 ≤
          send (M.vertOf (M.α ((M.σ ^ k₀.1) d₁))) v := by
        rw [RingWord.get_ofFn]
        have hadj : M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ k₀.1) d₁))) v :=
          ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k₀.1) d₁, vertOf_sigma_pow_h73 M d₁ k₀.1, rfl⟩).symm
        have hge12 := sendChargeT0_ge_twelve_of_bonus M t₀ t₁ t₂ _ v hadj hk0_bon
        dsimp only [send]; split_ifs <;> omega
      have hsum_le : (∑ k : Fin 5, if (RingWord.ofFn w).get k != 0 then (6 : ℤ) else 0) + 6 ≤
          ∑ k : Fin 5, send (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v := by
        have h1 : (∑ k : Fin 5, if (RingWord.ofFn w).get k != 0 then (6 : ℤ) else 0) + 6 =
            ∑ k : Fin 5, ((if (RingWord.ofFn w).get k != 0 then (6 : ℤ) else 0) + if k = k₀ then 6 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
        rw [h1]
        exact Finset.sum_le_sum fun k _ => by
          by_cases hkk : k = k₀
          · subst hkk; simp only [↓reduceIte]; exact hk0_ge
          · simp only [hkk, ↓reduceIte, add_zero]; exact hbase k
      linarith
    · rw [ite_eq_right hbon, add_zero]
      have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hbase k
      linarith
  have hfc_ge_deg6 : ∀ (d₁ : D) (kT0 : ℕ), M.vertOf d₁ ∉ T0set → M.vertexDeg (M.vertOf d₁) = 6 →
      (∀ k : Fin 6, k.1 < kT0 → M.vertOf (M.α ((M.σ ^ k.1) d₁)) ∈ T0set) →
      let w : Fin 6 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
      minFinalScaled3Deg6T0 kT0 (RingWord.ofFn w) ≤ finalCharge (M.vertOf d₁) := by
    intro d₁ kT0 hvOut h6 hlt_T0 w
    let v := M.vertOf d₁
    have hch : ch0 v = 0 := by dsimp only [ch0, v]; omega
    have hin_eq : ∑ u : M.Vertex, send u v = ∑ k : Fin 6, send (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v :=
      sum_neighbors_eq_ring_sum M hS d₁ h6 (fun u => send u v)
        (fun u hna => hsend_nonAdj u v (fun ha => hna ha.symm))
    have hout_eq : ∑ u : M.Vertex, send v u = ∑ k : Fin 6, send v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) :=
      sum_neighbors_eq_ring_sum M hS d₁ h6 (fun u => send v u)
        (fun u hna => hsend_nonAdj v u hna)
    change sumFinInt 6 _ ≤ ch0 v + (∑ u : M.Vertex, send u v) - ∑ u : M.Vertex, send v u
    rw [sumFinInt_eq_sum, hch, zero_add, hin_eq, hout_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [RingWord.get_ofFn]
    have hadj : M.toSimpleGraph.Adj v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) :=
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k.1) d₁, vertOf_sigma_pow_h73 M d₁ k.1, rfl⟩
    have hv' := (hmem_T0 v).mp hvOut
    by_cases hw2 : w k = 2
    · have hge7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))) := (bucket3_eq_two_iff _).mp hw2
      have hin3 : 3 ≤ send (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v :=
        sendChargeT0_ge_three_of_deg_six M t₀ t₁ t₂ _ v hv' hadj.symm hge7 h6
      have hout0 : send v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) = 0 :=
        sendChargeT0_eq_zero_of_deg_eq_six_of_ne_five M t₀ t₁ t₂ v _ h6 (by omega)
      simp only [hw2, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [beq_iff_eq, hw2, ↓reduceIte]
      have hin0 : 0 ≤ send (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v := hsend_nonneg _ _
      by_cases hkm : kT0 ≤ k.1
      · by_cases hw0 : w k = 0
        · simp only [hkm, decide_true, hw0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          have hout6 : send v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) ≤ 6 :=
            sendChargeT0_le_six_of_deg_eq_six M t₀ t₁ t₂ v _ h6
          omega
        · simp only [hkm, decide_true, Bool.true_and, beq_eq_false_iff_ne.mpr hw0, Bool.false_eq_true, ↓reduceIte]
          have hge6 : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))) := by
            have := (bucket3_eq_zero_iff (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))).not.mp hw0; omega
          have hout0 : send v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) = 0 :=
            sendChargeT0_eq_zero_of_deg_eq_six_of_ne_five M t₀ t₁ t₂ v _ h6 (by omega)
          omega
      · have hklt : k.1 < kT0 := by omega
        have hout0 : send v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) = 0 := hsend_in_T0 v _ (hlt_T0 k hklt)
        simp only [hkm, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
  have hfc_ge_deg7 : ∀ (d₁ : D) (kT0 : ℕ), M.vertexDeg (M.vertOf d₁) = 7 →
      (∀ k : Fin 7, k.1 < kT0 → M.vertOf (M.α ((M.σ ^ k.1) d₁)) ∈ T0set) →
      let w : Fin 7 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
      minFinalScaled3Deg7T0 kT0 (RingWord.ofFn w) ≤ finalCharge (M.vertOf d₁) := by
    intro d₁ kT0 h7 hlt_T0 w
    let v := M.vertOf d₁
    have hch : ch0 v = 24 := by dsimp only [ch0, v]; omega
    have hin_nn : 0 ≤ ∑ u : M.Vertex, send u v := Finset.sum_nonneg fun u _ => hsend_nonneg u v
    have hout_eq : ∑ u : M.Vertex, send v u = ∑ k : Fin 7, send v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) :=
      sum_neighbors_eq_ring_sum M hS d₁ h7 (fun u => send v u)
        (fun u hna => hsend_nonAdj v u hna)
    change 24 - sumFinInt 7 _ ≤ ch0 v + (∑ u : M.Vertex, send u v) - ∑ u : M.Vertex, send v u
    rw [sumFinInt_eq_sum, hch, hout_eq]
    suffices hle : ∑ k : Fin 7, send v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) ≤
        ∑ k : Fin 7,
          if k.1 < kT0 then (0 : ℤ)
          else if (RingWord.ofFn w).get k == 0 then
            if (RingWord.ofFn w).get ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ == 2 &&
               (RingWord.ofFn w).get ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ == 2 then 12 else 6
          else if (RingWord.ofFn w).get k == 1 then 3 else 0 by linarith
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [RingWord.get_ofFn]
    by_cases hklt : k.1 < kT0
    · simp only [hklt, ↓reduceIte, hsend_in_T0 v _ (hlt_T0 k hklt), le_refl]
    · simp only [hklt, ↓reduceIte]
      by_cases hw0 : w k = 0
      · simp only [hw0, beq_self_eq_true, ↓reduceIte]
        by_cases hfl : w ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ = 2 ∧
            w ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ = 2
        · simp only [hfl.1, hfl.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          exact sendChargeT0_le_twelve M t₀ t₁ t₂ v _
        · have hnb : ¬ IsBonusPairT0 M t₀ t₁ t₂ v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) := by
            intro hbp
            have hf := hbonus_flanks ((M.σ ^ k.1) d₁) (by rwa [vertOf_sigma_pow_h73])
            have hnext : M.σ ((M.σ ^ k.1) d₁) = (M.σ ^ ((k.1 + 1) % 7)) d₁ := by
              simpa using sigma_pow_shift M d₁ h7 k.1 1
            have hprev : M.σ⁻¹ ((M.σ ^ k.1) d₁) = (M.σ ^ ((k.1 + 6) % 7)) d₁ := by
              rw [← sigma_pow_deg_sub_one M ((M.σ ^ k.1) d₁) (by rw [vertOf_sigma_pow_h73, h7]) (by omega),
                sigma_pow_shift M d₁ h7 k.1 6]
            rw [hnext, hprev] at hf
            exact hfl ⟨(bucket3_eq_two_iff _).mpr hf.2, (bucket3_eq_two_iff _).mpr hf.1⟩
          have hfl_b : (w ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ == 2 &&
              w ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ == 2) = false := by
            rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
            by_contra hnot; push Not at hnot; exact hfl hnot
          simp only [hfl_b, Bool.false_eq_true, ↓reduceIte]
          exact sendChargeT0_le_six_of_not_bonus M t₀ t₁ t₂ v _ hnb
      · have hge6 : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))) := by
          have := (bucket3_eq_zero_iff (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))).not.mp hw0; omega
        simp only [beq_iff_eq, hw0, ↓reduceIte]
        by_cases hw1 : w k = 1
        · simp only [hw1, ↓reduceIte]
          exact sendChargeT0_le_three_of_ne_five M t₀ t₁ t₂ v _ (by omega)
        · have hge7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))) := by
            have hne6 := (bucket3_eq_one_iff (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))).not.mp hw1
            omega
          simp only [hw1, ↓reduceIte]
          dsimp only [send]; rw [sendChargeT0_eq_zero_of_ge_seven M t₀ t₁ t₂ v _ hge7]
  -- Helper: bridge from geometric hypotheses to `hasConsec5FlanksT0`!
  have hflanks_bridge : ∀ {d : ℕ} (hd : 0 < d) (d₁ : D) (kT0 : ℕ),
      M.vertOf d₁ ∉ T0set → M.vertexDeg (M.vertOf d₁) = d →
      (∀ k : Fin d, kT0 ≤ k.1 → M.vertOf (M.α ((M.σ ^ k.1) d₁)) ∉ T0set) →
      hasConsec5FlanksT0 hd kT0 (RingWord.ofFn fun k : Fin d =>
        bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))) = true := by
    intro d hd d₁ kT0 hvOut hdEq hge_out
    unfold hasConsec5FlanksT0
    rw [allFin_eq_true_iff]
    intro k
    let kn : Fin d := ⟨(k.1 + 1) % d, Nat.mod_lt _ hd⟩
    let kp : Fin d := ⟨(k.1 + d - 1) % d, Nat.mod_lt _ hd⟩
    let kn2 : Fin d := ⟨(k.1 + 2) % d, Nat.mod_lt _ hd⟩
    simp only [RingWord.get_ofFn, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.and_eq_true, beq_eq_false_iff_ne, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases hk : kT0 ≤ k.1
    · by_cases hkn : kT0 ≤ kn.1
      · by_cases h0k : bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁)))) = 0
        · by_cases h0kn : bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ kn.1) d₁)))) = 0
          · right
            have hk_out := hge_out k hk
            have hkn_out := hge_out kn hkn
            have hk5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))) = 5 := by
              have hle := (bucket3_eq_zero_iff _).mp h0k
              have hge := hdeg5_out _ ((hmem_T0 _).mp hk_out).1 ((hmem_T0 _).mp hk_out).2.1 ((hmem_T0 _).mp hk_out).2.2
              omega
            have hkn5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ kn.1) d₁))) = 5 := by
              have hle := (bucket3_eq_zero_iff _).mp h0kn
              have hge := hdeg5_out _ ((hmem_T0 _).mp hkn_out).1 ((hmem_T0 _).mp hkn_out).2.1 ((hmem_T0 _).mp hkn_out).2.2
              omega
            have hstep_k_n : M.σ ((M.σ ^ k.1) d₁) = (M.σ ^ kn.1) d₁ := by
              simpa [kn] using sigma_pow_shift M d₁ hdEq k.1 1
            have hstep_k_p : M.σ⁻¹ ((M.σ ^ k.1) d₁) = (M.σ ^ kp.1) d₁ := by
              rw [← sigma_pow_deg_sub_one M ((M.σ ^ k.1) d₁) (by rw [vertOf_sigma_pow_h73, hdEq]) (by omega),
                sigma_pow_shift M d₁ hdEq k.1 (d - 1)]
              congr 2; dsimp only [kp]; congr 1; omega
            have hstep_kn_p : M.σ⁻¹ ((M.σ ^ kn.1) d₁) = (M.σ ^ k.1) d₁ := by
              rw [← hstep_k_n, perm_inv_apply_h73]
            have hstep_kn_n : M.σ ((M.σ ^ kn.1) d₁) = (M.σ ^ kn2.1) d₁ := by
              have := sigma_pow_shift M d₁ hdEq kn.1 1
              simpa [kn, kn2, Nat.mod_add_mod, add_assoc] using this
            constructor
            · by_cases hkp : kp.1 < kT0
              · exact Or.inl hkp
              · right
                have hkp_out := hge_out kp (by omega)
                have hfl := (hconsec5_flanks_out ((M.σ ^ k.1) d₁) (by rwa [vertOf_sigma_pow_h73]) hk_out hk5).1
                  (by rwa [hstep_k_n]) (by rwa [hstep_k_n]) (by rwa [hstep_k_p])
                rw [hstep_k_p] at hfl
                exact (bucket3_eq_two_iff _).mpr hfl
            · by_cases hkn2 : kn2.1 < kT0
              · exact Or.inl hkn2
              · right
                have hkn2_out := hge_out kn2 (by omega)
                have hfl := (hconsec5_flanks_out ((M.σ ^ kn.1) d₁) (by rwa [vertOf_sigma_pow_h73]) hkn_out hkn5).2
                  (by rwa [hstep_kn_p]) (by rwa [hstep_kn_p]) (by rwa [hstep_kn_n])
                rw [hstep_kn_n] at hfl
                exact (bucket3_eq_two_iff _).mpr hfl
          · exact Or.inl (Or.inr h0kn)
        · exact Or.inl (Or.inl (Or.inr h0k))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hkn)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hk)))
  -- Edge-charge ledger `adjCap v x`: each outside vertex `v ∉ T₀` charges `t0Cap1 (type x)` onto
  -- each incident edge to `x ∈ T₀`.
  let adjCap (v x : M.Vertex) : ℤ :=
    if v ∉ T0set ∧ x ∈ T0set ∧ M.toSimpleGraph.Adj v x then t0Cap1 (t0TypeOf (M.vertexDeg x)) else 0
  -- Step 1: For EVERY `v ∉ T0set`, `∑ x ∈ T0set, adjCap v x ≤ finalCharge v`!
  have hout_bound : ∀ v : M.Vertex, v ∉ T0set → ∑ x ∈ T0set, adjCap v x ≤ finalCharge v := by
    intro v hvOut
    have hv5 : 5 ≤ M.vertexDeg v :=
      hdeg5_out v ((hmem_T0 v).mp hvOut).1 ((hmem_T0 v).mp hvOut).2.1 ((hmem_T0 v).mp hvOut).2.2
    by_cases hv8 : 8 ≤ M.vertexDeg v
    · have hnn : 0 ≤ finalCharge v := hdeg8_nonneg v hv8
      have hle0 : ∑ x ∈ T0set, adjCap v x ≤ 0 := Finset.sum_nonpos fun x _ => by
        dsimp only [adjCap]; split_ifs
        · exact t0Cap1_nonpos _
        · exact le_rfl
      linarith
    · -- `M.vertexDeg v ∈ {5, 6, 7}`: align any `T₀`-neighbors at the start of `v`'s cyclic ring!
      obtain ⟨d₀, hdv⟩ := orbitOf_surjective M.σ v
      change M.vertOf d₀ = v at hdv
      let m := M.vertexDeg v
      have hm : M.vertexDeg (M.vertOf d₀) = m := by rw [hdv]
      have hm5 : 5 ≤ m := hv5
      have hmod_add : ∀ a b : ℕ, a < m → b < m →
          (a + b) % m = if a + b < m then a + b else a + b - m := fun a b ha hb => by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · conv_lhs => rw [show a + b = (a + b - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m => M.vertOf (M.α ((M.σ ^ k.1) d₀)) ∈ T0set
      have hring_inj : Function.Injective (fun k : Fin m => M.vertOf (M.α ((M.σ ^ k.1) d₀))) :=
        fun i j h => orbit_pow_inj_of_deg_h73 M d₀ hm
          (hS.2 _ _ ((orbit_pow_mem_vertOf_h73 M d₀ hm i).trans (orbit_pow_mem_vertOf_h73 M d₀ hm j).symm) h)
      have hS_le2 : S.card ≤ 2 := by
        by_contra hgt
        have hS3 : 3 ≤ S.card := by omega
        obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp (by omega : 2 < S.card)
        have hconsec : ∀ a b : Fin m, a ∈ S → b ∈ S → a ≠ b →
            (a.1 + 1) % m = b.1 ∨ (b.1 + 1) % m = a.1 := by
          intro a b ha hb hab
          by_contra hnc; push Not at hnc
          have hadj := hT0_adj _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
            (fun hEq => hab (hring_inj hEq))
          exact nonAdj_of_chordless_h73 M hchordless d₀ hm a.1 b.1 a.2 b.2
            (Fin.val_ne_of_ne hab) hnc.1 hnc.2 hadj
        have c1 := hconsec i j hi hj hij
        have c2 := hconsec i k hi hk hik
        have c3 := hconsec j k hj hk hjk
        rw [hmod_add i.1 1 i.2 (by omega), hmod_add j.1 1 j.2 (by omega)] at c1
        rw [hmod_add i.1 1 i.2 (by omega), hmod_add k.1 1 k.2 (by omega)] at c2
        rw [hmod_add j.1 1 j.2 (by omega), hmod_add k.1 1 k.2 (by omega)] at c3
        have hne_ij : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        have hne_ik : i.1 ≠ k.1 := Fin.val_ne_of_ne hik
        have hne_jk : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
        split_ifs at c1 c2 c3 <;> omega
      -- Rewrite `∑ x ∈ T0set, adjCap v x` as a sum over `k ∈ S`!
      have hadjCap_sum : ∀ (d₁ : D), M.vertOf d₁ = v →
          ∑ x ∈ T0set, adjCap v x =
          ∑ k : Fin m,
            if M.vertOf (M.α ((M.σ ^ k.1) d₁)) ∈ T0set
            then t0Cap1 (t0TypeOf (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))) else 0 := by
        intro d₁ hd1
        have h1 : ∑ x ∈ T0set, adjCap v x = ∑ x : M.Vertex, adjCap v x :=
          Finset.sum_subset (Finset.subset_univ T0set) fun x _ hx => by simp [adjCap, hx]
        rw [h1, sum_neighbors_eq_ring_sum M hS d₁ (by rw [hd1]) (adjCap v) (fun w hna => by
          dsimp only [adjCap]; rw [hd1] at hna; simp [hna])]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hadj : M.toSimpleGraph.Adj v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) :=
          (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k.1) d₁, (vertOf_sigma_pow_h73 M d₁ k.1).trans hd1, rfl⟩
        simp [adjCap, hvOut, hadj]
      -- Find a shifted dart `d₁` at `v` putting all `kT0 := S.card ∈ {0, 1, 2}` `T₀`-neighbors at slots `0 .. kT0 - 1`!
      have halign : ∃ (d₁ : D), M.vertOf d₁ = v ∧
          (∀ k : Fin m, k.1 < S.card → M.vertOf (M.α ((M.σ ^ k.1) d₁)) ∈ T0set) ∧
          (∀ k : Fin m, S.card ≤ k.1 → M.vertOf (M.α ((M.σ ^ k.1) d₁)) ∉ T0set) := by
        have hS_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
        rcases hS_cases with h0 | h1 | h2
        · refine ⟨d₀, hdv, fun k hk => by omega, fun k _ hmem => ?_⟩
          have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          have := Finset.card_pos.mpr ⟨k, this⟩; omega
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
          have hi0_mem : M.vertOf (M.α ((M.σ ^ i₀.1) d₀)) ∈ T0set := by
            have hi0S : i₀ ∈ S := hi₀ ▸ Finset.mem_singleton_self i₀
            dsimp only [S] at hi0S; exact (Finset.mem_filter.mp hi0S).2
          refine ⟨(M.σ ^ i₀.1) d₀, (vertOf_sigma_pow_h73 M d₀ i₀.1).trans hdv, fun k hk => ?_, fun k hk hmem => ?_⟩
          · have hk0 : k.1 = 0 := by omega
            simpa [hk0] using hi0_mem
          · have hsh : (M.σ ^ k.1) ((M.σ ^ i₀.1) d₀) = (M.σ ^ ((i₀.1 + k.1) % m)) d₀ :=
              sigma_pow_shift M d₀ hm i₀.1 k.1
            rw [hsh] at hmem
            let j : Fin m := ⟨(i₀.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hi₀, Finset.mem_singleton] at hjS
            have hjEq : j.1 = i₀.1 := congrArg Fin.val hjS
            dsimp only [j] at hjEq
            rw [hmod_add i₀.1 k.1 i₀.2 k.2] at hjEq
            split_ifs at hjEq <;> omega
        · obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp h2
          have hiS : i ∈ S := hSij ▸ Finset.mem_insert_self i {j}
          have hjS : j ∈ S := hSij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          have hconsec : (i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1 := by
            by_contra hnc; push Not at hnc
            have hadj := hT0_adj _ (Finset.mem_filter.mp hiS).2 _ (Finset.mem_filter.mp hjS).2
              (fun hEq => hij (hring_inj hEq))
            exact nonAdj_of_chordless_h73 M hchordless d₀ hm i.1 j.1 i.2 j.2
              (Fin.val_ne_of_ne hij) hnc.1 hnc.2 hadj
          have hpair : ∃ a b : Fin m, (a.1 + 1) % m = b.1 ∧ S = {a, b} := by
            rcases hconsec with h | h
            · exact ⟨i, j, h, hSij⟩
            · exact ⟨j, i, h, by rw [hSij, Finset.pair_comm]⟩
          obtain ⟨a, b, hab_step, hSab⟩ := hpair
          have ha_mem : M.vertOf (M.α ((M.σ ^ a.1) d₀)) ∈ T0set := by
            have haS : a ∈ S := hSab ▸ Finset.mem_insert_self a {b}
            dsimp only [S] at haS; exact (Finset.mem_filter.mp haS).2
          have hb_mem : M.vertOf (M.α ((M.σ ^ b.1) d₀)) ∈ T0set := by
            have hbS : b ∈ S := hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            dsimp only [S] at hbS; exact (Finset.mem_filter.mp hbS).2
          refine ⟨(M.σ ^ a.1) d₀, (vertOf_sigma_pow_h73 M d₀ a.1).trans hdv, fun k hk => ?_, fun k hk hmem => ?_⟩
          · have hk01 : k.1 = 0 ∨ k.1 = 1 := by omega
            rcases hk01 with hk0 | hk1
            · simpa [hk0] using ha_mem
            · rw [hk1, sigma_pow_shift M d₀ hm a.1 1, hab_step]; exact hb_mem
          · rw [sigma_pow_shift M d₀ hm a.1 k.1] at hmem
            let r : Fin m := ⟨(a.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩
            have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hrS
            rcases hrS with hEq | hEq
            · have hrEq := congrArg Fin.val hEq; dsimp only [r] at hrEq
              rw [hmod_add a.1 k.1 a.2 k.2] at hrEq
              split_ifs at hrEq <;> omega
            · have hrEq := congrArg Fin.val hEq; dsimp only [r] at hrEq
              rw [hmod_add a.1 k.1 a.2 k.2] at hrEq
              rw [hmod_add a.1 1 a.2 (by omega)] at hab_step
              split_ifs at hrEq hab_step <;> omega
      obtain ⟨d₁, hd1v, hlt_T0, hge_out⟩ := halign
      have hm1 : M.vertexDeg (M.vertOf d₁) = m := by rw [hd1v]
      have hS_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      have hm_cases : m = 5 ∨ m = 6 ∨ m = 7 := by omega
      -- Bridge helper for `d = 5` nonconsecutive pair exclusion!
      have hstar5_bridge : ∀ (hm5' : m = 5) (isD4 : Fin 5 → Bool)
          (hisD4 : ∀ s : Fin 5, isD4 s = false → 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ s.1) d₁)))),
          noNonConsecPairDeg5T0 S.card isD4
            (RingWord.ofFn fun k : Fin 5 => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))) = true := by
        intro hm5' isD4 hisD4
        have hd1_5 : M.vertexDeg (M.vertOf d₁) = 5 := hm1.trans hm5'
        unfold noNonConsecPairDeg5T0
        rw [allFin_eq_true_iff]; intro i; rw [allFin_eq_true_iff]; intro j
        simp only [RingWord.get_ofFn, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne, bne_eq_false_iff_eq, Bool.not_eq_false']
        by_cases hi : S.card ≤ i.1
        · by_cases hj : S.card ≤ j.1
          · by_cases hnc : isNonConsec 5 i.1 j.1 = true
            · by_cases hwi : bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₁)))) = 0
              · by_cases hwj : bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₁)))) = 2
                · exact Or.inl (Or.inr hwj)
                · right
                  rw [anyFin_eq_true_iff]
                  by_contra hno_d4; push Not at hno_d4
                  have hmid5 : ∀ s : Fin 5,
                      (((s.1 + 4) % 5 = i.1 ∧ (s.1 + 1) % 5 = j.1) ∨ ((s.1 + 4) % 5 = j.1 ∧ (s.1 + 1) % 5 = i.1)) →
                      5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ s.1) d₁))) := fun s hs => by
                    have hs_nd4 := hno_d4 s
                    have hcond_t : (((s.1 + 4) % 5 == i.1 && (s.1 + 1) % 5 == j.1) ||
                        ((s.1 + 4) % 5 == j.1 && (s.1 + 1) % 5 == i.1)) = true := by
                      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
                    rw [hcond_t, Bool.and_true] at hs_nd4
                    exact hisD4 s (Bool.eq_false_iff.mpr hs_nd4)
                  have hi_out : M.vertOf (M.α ((M.σ ^ i.1) d₁)) ∉ T0set := hge_out ⟨i.1, by omega⟩ hi
                  have hj_out : M.vertOf (M.α ((M.σ ^ j.1) d₁)) ∉ T0set := hge_out ⟨j.1, by omega⟩ hj
                  have hi5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₁))) = 5 := by
                    have hle := (bucket3_eq_zero_iff _).mp hwi
                    have hge := hdeg5_out _ ((hmem_T0 _).mp hi_out).1 ((hmem_T0 _).mp hi_out).2.1 ((hmem_T0 _).mp hi_out).2.2
                    omega
                  have hj6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₁))) ≤ 6 := by
                    have := (bucket3_eq_two_iff (M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₁))))).not.mp hwj; omega
                  unfold isNonConsec at hnc
                  simp only [Bool.and_eq_true, bne_iff_ne] at hnc
                  exact forbid_star_deg5_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
                    hdeg4_all hdeg5_out hchordless hno ihV d₁ hd1_5 ((hmem_T0 _).mp (hd1v.symm ▸ hvOut))
                    i j (fun h => hnc.1.1 (congrArg Fin.val h)) hnc.1.2 hnc.2
                    ((hmem_T0 _).mp hi_out) ((hmem_T0 _).mp hj_out) hmid5 hi5 hj6
              · exact Or.inl (Or.inl (Or.inr hwi))
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr hnc))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hj))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi))))
      -- Bridge helper for `d = 6` nonconsecutive pair exclusion!
      have hstar6_bridge : ∀ (hm6' : m = 6),
          noNonConsecPairDeg6T0 S.card
            (RingWord.ofFn fun k : Fin 6 => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))) = true := by
        intro hm6'
        have hd1_6 : M.vertexDeg (M.vertOf d₁) = 6 := hm1.trans hm6'
        unfold noNonConsecPairDeg6T0
        rw [allFin_eq_true_iff]; intro i; rw [allFin_eq_true_iff]; intro j
        simp only [RingWord.get_ofFn, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
        by_cases hi : S.card ≤ i.1
        · by_cases hj : S.card ≤ j.1
          · by_cases hnc : isNonConsec 6 i.1 j.1 = true
            · by_cases hwi : bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₁)))) = 0
              · right
                by_contra hwj
                have hi_out : M.vertOf (M.α ((M.σ ^ i.1) d₁)) ∉ T0set := hge_out ⟨i.1, by omega⟩ hi
                have hj_out : M.vertOf (M.α ((M.σ ^ j.1) d₁)) ∉ T0set := hge_out ⟨j.1, by omega⟩ hj
                have hi5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₁))) = 5 := by
                  have hle := (bucket3_eq_zero_iff _).mp hwi
                  have hge := hdeg5_out _ ((hmem_T0 _).mp hi_out).1 ((hmem_T0 _).mp hi_out).2.1 ((hmem_T0 _).mp hi_out).2.2
                  omega
                have hj6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₁))) ≤ 6 := by
                  have := (bucket3_eq_two_iff (M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₁))))).not.mp hwj; omega
                unfold isNonConsec at hnc
                simp only [Bool.and_eq_true, bne_iff_ne] at hnc
                exact forbid_star_deg6_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
                  hdeg4_all hdeg5_out hchordless hno ihV d₁ hd1_6 ((hmem_T0 _).mp (hd1v.symm ▸ hvOut))
                  i j (fun h => hnc.1.1 (congrArg Fin.val h)) hnc.1.2 hnc.2
                  ((hmem_T0 _).mp hi_out) ((hmem_T0 _).mp hj_out) hi5 hj6
              · exact Or.inl (Or.inr hwi)
            · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr hnc)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr hj)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl hi)))
      -- Bridge helper for `d = 7` nonconsecutive triple exclusion!
      have hstar7_bridge : ∀ (hm7' : m = 7) (isD4 : Fin 7 → Bool)
          (hisD4 : ∀ s : Fin 7, isD4 s = false → 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ s.1) d₁)))),
          noNonConsecTripleDeg7T0 S.card isD4
            (RingWord.ofFn fun k : Fin 7 => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))) = true := by
        intro hm7' isD4 hisD4
        have hd1_7 : M.vertexDeg (M.vertOf d₁) = 7 := hm1.trans hm7'
        unfold noNonConsecTripleDeg7T0
        rw [allFin_eq_true_iff]; intro r
        let r1 : Fin 7 := ⟨(r.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩
        let r2 : Fin 7 := ⟨(r.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩
        let r3 : Fin 7 := ⟨(r.1 + 3) % 7, Nat.mod_lt _ (by omega)⟩
        let r4 : Fin 7 := ⟨(r.1 + 4) % 7, Nat.mod_lt _ (by omega)⟩
        simp only [RingWord.get_ofFn, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, Bool.not_eq_false']
        by_cases hr : S.card ≤ r.1
        · by_cases hr2 : S.card ≤ r2.1
          · by_cases hr4 : S.card ≤ r4.1
            · by_cases hd1 : isD4 r1 = true
              · exact Or.inl (Or.inl (Or.inr hd1))
              · by_cases hd3 : isD4 r3 = true
                · exact Or.inl (Or.inr hd3)
                · right
                  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff]
                  have ha_out : M.vertOf (M.α ((M.σ ^ r.1) d₁)) ∉ T0set := hge_out ⟨r.1, by omega⟩ hr
                  have hb_out : M.vertOf (M.α ((M.σ ^ ((r.1 + 2) % 7)) d₁)) ∉ T0set := hge_out ⟨r2.1, by omega⟩ hr2
                  have hc_out : M.vertOf (M.α ((M.σ ^ ((r.1 + 4) % 7)) d₁)) ∉ T0set := hge_out ⟨r4.1, by omega⟩ hr4
                  have hmid1 : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 1) % 7)) d₁))) := hisD4 r1 (Bool.eq_false_iff.mpr hd1)
                  have hmid3 : 5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((r.1 + 3) % 7)) d₁))) := hisD4 r3 (Bool.eq_false_iff.mpr hd3)
                  have h5_of_0 : ∀ {q : ℕ}, M.vertOf (M.α ((M.σ ^ q) d₁)) ∉ T0set →
                      bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ q) d₁)))) = 0 →
                      M.vertexDeg (M.vertOf (M.α ((M.σ ^ q) d₁))) = 5 := fun {q} hqo h0 => by
                    have hle := (bucket3_eq_zero_iff _).mp h0
                    have hge := hdeg5_out _ ((hmem_T0 _).mp hqo).1 ((hmem_T0 _).mp hqo).2.1 ((hmem_T0 _).mp hqo).2.2
                    omega
                  have h6_of_ne2 : ∀ {q : ℕ},
                      bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ q) d₁)))) ≠ 2 →
                      M.vertexDeg (M.vertOf (M.α ((M.σ ^ q) d₁))) ≤ 6 := fun {q} hne => by
                    have := (bucket3_eq_two_iff (M.vertexDeg (M.vertOf (M.α ((M.σ ^ q) d₁))))).not.mp hne; omega
                  refine ⟨⟨?_, ?_⟩, ?_⟩
                  · rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
                    by_contra hbad; push Not at hbad
                    exact forbid_star_deg7_rot_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
                      hdeg4_all hdeg5_out hchordless hno ihV d₁ hd1_7 ((hmem_T0 _).mp (hd1v.symm ▸ hvOut)) r
                      ((hmem_T0 _).mp ha_out) ((hmem_T0 _).mp hb_out) ((hmem_T0 _).mp hc_out) hmid1 hmid3
                      (Or.inl ⟨h5_of_0 ha_out hbad.1.1, h5_of_0 hb_out hbad.1.2, h6_of_ne2 hbad.2⟩)
                  · rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
                    by_contra hbad; push Not at hbad
                    exact forbid_star_deg7_rot_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
                      hdeg4_all hdeg5_out hchordless hno ihV d₁ hd1_7 ((hmem_T0 _).mp (hd1v.symm ▸ hvOut)) r
                      ((hmem_T0 _).mp ha_out) ((hmem_T0 _).mp hb_out) ((hmem_T0 _).mp hc_out) hmid1 hmid3
                      (Or.inr (Or.inl ⟨h5_of_0 ha_out hbad.1.1, h5_of_0 hc_out hbad.1.2, h6_of_ne2 hbad.2⟩))
                  · rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
                    by_contra hbad; push Not at hbad
                    exact forbid_star_deg7_rot_T0 M hconn hP hS hφ3 t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
                      hdeg4_all hdeg5_out hchordless hno ihV d₁ hd1_7 ((hmem_T0 _).mp (hd1v.symm ▸ hvOut)) r
                      ((hmem_T0 _).mp ha_out) ((hmem_T0 _).mp hb_out) ((hmem_T0 _).mp hc_out) hmid1 hmid3
                      (Or.inr (Or.inr ⟨h5_of_0 hb_out hbad.1.1, h5_of_0 hc_out hbad.1.2, h6_of_ne2 hbad.2⟩))
            · exact Or.inl (Or.inl (Or.inl (Or.inr hr4)))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr2))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr))))
      -- Now dispatch on `(S.card, m) ∈ {0, 1, 2} × {5, 6, 7}`!
      rcases hS_cases with hS0 | hS1 | hS2
      · -- `S.card = 0`: `0` neighbors in `T₀`, reuse `Discharging.ringWord3_deg5/6/7_nonneg`!
        have hcap0 : ∑ x ∈ T0set, adjCap v x = 0 := by
          rw [hadjCap_sum d₁ hd1v]
          exact Finset.sum_eq_zero fun k _ => ite_eq_right (hge_out k (by omega))
        rw [hcap0]
        rcases hm_cases with hm5' | hm6' | hm7'
        · let w : Fin 5 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible3Deg5 (RingWord.ofFn w) = true := by
            have hf := hflanks_bridge (by omega : 0 < 5) d₁ 0 (hd1v.symm ▸ hvOut) (hm1.trans hm5')
              (fun k _ => hge_out ⟨k.1, by omega⟩ (by omega))
            have hp := hstar5_bridge hm5' (fun _ => false) (fun s _ => by
              have hso := hge_out ⟨s.1, by omega⟩ (by omega)
              exact hdeg5_out _ ((hmem_T0 _).mp hso).1 ((hmem_T0 _).mp hso).2.1 ((hmem_T0 _).mp hso).2.2)
            rw [hS0] at hp
            unfold admissible3Deg5
            rw [Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · unfold hasConsec5FlanksT0 at hf; unfold hasConsec5Flanks
              rw [allFin_eq_true_iff] at hf ⊢
              intro k; simpa using hf k
            · unfold noNonConsecPairDeg5T0 at hp; unfold noNonConsecPair0Le1
              rw [allFin_eq_true_iff] at hp ⊢; intro i
              have hpi := hp i; rw [allFin_eq_true_iff] at hpi ⊢; intro j
              simpa [anyFin] using hpi j
          exact (ringWord3_deg5_nonneg w hadm).trans (hd1v ▸ hfc_ge_deg5 d₁ (hd1v.symm ▸ hvOut) (hm1.trans hm5'))
        · let w : Fin 6 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible3Deg6 (RingWord.ofFn w) = true := by
            have hf := hflanks_bridge (by omega : 0 < 6) d₁ 0 (hd1v.symm ▸ hvOut) (hm1.trans hm6')
              (fun k _ => hge_out ⟨k.1, by omega⟩ (by omega))
            have hp := hstar6_bridge hm6'
            rw [hS0] at hp
            unfold admissible3Deg6
            rw [Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · unfold hasConsec5FlanksT0 at hf; unfold hasConsec5Flanks
              rw [allFin_eq_true_iff] at hf ⊢; intro k; simpa using hf k
            · unfold noNonConsecPairDeg6T0 at hp; unfold noNonConsecPair0Le1
              rw [allFin_eq_true_iff] at hp ⊢; intro i
              have hpi := hp i; rw [allFin_eq_true_iff] at hpi ⊢; intro j
              simpa using hpi j
          have hmin_eq : minFinalScaled3Deg6 (RingWord.ofFn w) = minFinalScaled3Deg6T0 0 (RingWord.ofFn w) := by
            unfold minFinalScaled3Deg6 minFinalScaled3Deg6T0
            rw [sumFinInt_eq_sum, sumFinInt_eq_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hlt3 := ((RingWord.ofFn w).get k).isLt
            cases hval : ((RingWord.ofFn w).get k).1 with
            | zero =>
              have h0 : (RingWord.ofFn w).get k = 0 := Fin.ext hval
              simp [h0]
            | succ n =>
              cases n with
              | zero =>
                have h1 : (RingWord.ofFn w).get k = 1 := Fin.ext hval
                simp [h1]
              | succ n' =>
                have h2 : (RingWord.ofFn w).get k = 2 := Fin.ext (by omega)
                simp [h2]
          exact (ringWord3_deg6_nonneg w hadm).trans (by
            rw [hmin_eq]
            exact hd1v ▸ hfc_ge_deg6 d₁ 0 (hd1v.symm ▸ hvOut) (hm1.trans hm6') (fun k hk => by omega))
        · let w : Fin 7 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible3Deg7 (RingWord.ofFn w) = true := by
            have hf := hflanks_bridge (by omega : 0 < 7) d₁ 0 (hd1v.symm ▸ hvOut) (hm1.trans hm7')
              (fun k _ => hge_out ⟨k.1, by omega⟩ (by omega))
            have hp := hstar7_bridge hm7' (fun _ => false) (fun s _ => by
              have hso := hge_out ⟨s.1, by omega⟩ (by omega)
              exact hdeg5_out _ ((hmem_T0 _).mp hso).1 ((hmem_T0 _).mp hso).2.1 ((hmem_T0 _).mp hso).2.2)
            rw [hS0] at hp
            unfold admissible3Deg7
            rw [Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · unfold hasConsec5FlanksT0 at hf; unfold hasConsec5Flanks
              rw [allFin_eq_true_iff] at hf ⊢; intro k; simpa using hf k
            · unfold noNonConsecTripleDeg7T0 at hp; unfold noNonConsecTriple7
              rw [allFin_eq_true_iff] at hp ⊢; intro r; simpa using hp r
          have hmin_eq : minFinalScaled3Deg7 (RingWord.ofFn w) = minFinalScaled3Deg7T0 0 (RingWord.ofFn w) := by
            unfold minFinalScaled3Deg7 minFinalScaled3Deg7T0
            rw [sumFinInt_eq_sum, sumFinInt_eq_sum]
            exact congrArg (24 - ·) (Finset.sum_congr rfl fun k _ => by simp)
          exact (ringWord3_deg7_nonneg w hadm).trans (by
            rw [hmin_eq]
            exact hd1v ▸ hfc_ge_deg7 d₁ 0 (hm1.trans hm7') (fun k hk => by omega))
      · -- `S.card = 1`: unique `T₀`-neighbor at slot `0`!
        let tp0 : Fin 4 := t0TypeOf (M.vertexDeg (M.vertOf (M.α ((M.σ ^ 0) d₁))))
        have hcap1 : ∑ x ∈ T0set, adjCap v x = t0Cap1 tp0 := by
          rw [hadjCap_sum d₁ hd1v]
          have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · dsimp only [tp0]; exact ite_eq_left (hlt_T0 ⟨0, by omega⟩ (by dsimp only; omega))
          · intro k _ hk0
            have hk1 : S.card ≤ k.1 := by
              have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h); omega
            exact ite_eq_right (hge_out k hk1)
          · intro h; exact False.elim (h h0)
        rw [hcap1]
        have hge5_of_not_d4 : ∀ {d : ℕ} (hd : m = d) (s : Fin d),
            (decide (s.1 = 0) && (tp0 == 0)) = false →
            5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ s.1) d₁))) := fun {d} hd s hnd => by
          by_cases hs0 : s.1 = 0
          · rw [hs0] at hnd ⊢
            simp only [decide_true, Bool.true_and, beq_eq_false_iff_ne] at hnd
            by_contra hlt
            have hle4 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 0) d₁))) ≤ 4 := by omega
            exact hnd (by dsimp only [tp0]; unfold t0TypeOf; exact ite_eq_left hle4)
          · have hso : M.vertOf (M.α ((M.σ ^ s.1) d₁)) ∉ T0set := hge_out ⟨s.1, by omega⟩ (by dsimp only; omega)
            exact hdeg5_out _ ((hmem_T0 _).mp hso).1 ((hmem_T0 _).mp hso).2.1 ((hmem_T0 _).mp hso).2.2
        rcases hm_cases with hm5' | hm6' | hm7'
        · let w : Fin 5 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible1T0Deg5 tp0 (RingWord.ofFn w) = true := by
            unfold admissible1T0Deg5; rw [Bool.and_eq_true]
            refine ⟨hflanks_bridge (by omega) d₁ 1 (hd1v.symm ▸ hvOut) (hm1.trans hm5')
                (fun k hk => hge_out ⟨k.1, by omega⟩ (by dsimp only; omega)), ?_⟩
            have hp := hstar5_bridge hm5' (fun s => decide (s.1 = 0) && (tp0 == 0)) (hge5_of_not_d4 hm5')
            rwa [hS1] at hp
          have hcert := (allFin_eq_true_iff.mp cert_outside_1T0_deg5) tp0
          have hrest := (checkAllRingWords_eq_true_iff.mp hcert)
            (RingWord.ofFn fun k : Fin 4 => w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
          have hweq : RingWord.cons (t0Bucket tp0) (RingWord.ofFn fun k : Fin 4 => w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) =
              RingWord.ofFn w := by
            change RingWord.cons (t0Bucket tp0) _ = RingWord.cons (w 0) _
            congr 1; exact t0Bucket_t0TypeOf _
          rw [hweq] at hrest
          change (!admissible1T0Deg5 tp0 (RingWord.ofFn w) || decide (t0Cap1 tp0 ≤ minFinalScaled3Deg5 (RingWord.ofFn w))) = true at hrest
          rw [hadm] at hrest
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hrest
          exact hrest.trans (hd1v ▸ hfc_ge_deg5 d₁ (hd1v.symm ▸ hvOut) (hm1.trans hm5'))
        · let w : Fin 6 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible1T0Deg6 (RingWord.ofFn w) = true := by
            unfold admissible1T0Deg6; rw [Bool.and_eq_true]
            refine ⟨hflanks_bridge (by omega) d₁ 1 (hd1v.symm ▸ hvOut) (hm1.trans hm6')
                (fun k hk => hge_out ⟨k.1, by omega⟩ (by dsimp only; omega)), ?_⟩
            have hp := hstar6_bridge hm6'; rwa [hS1] at hp
          have hcert := (allFin_eq_true_iff.mp cert_outside_1T0_deg6) tp0
          have hrest := (checkAllRingWords_eq_true_iff.mp hcert)
            (RingWord.ofFn fun k : Fin 5 => w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
          have hweq : RingWord.cons (t0Bucket tp0) (RingWord.ofFn fun k : Fin 5 => w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) =
              RingWord.ofFn w := by
            change RingWord.cons (t0Bucket tp0) _ = RingWord.cons (w 0) _
            congr 1; exact t0Bucket_t0TypeOf _
          rw [hweq] at hrest
          change (!admissible1T0Deg6 (RingWord.ofFn w) || decide (t0Cap1 tp0 ≤ minFinalScaled3Deg6T0 1 (RingWord.ofFn w))) = true at hrest
          rw [hadm] at hrest
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hrest
          exact hrest.trans (hd1v ▸ hfc_ge_deg6 d₁ 1 (hd1v.symm ▸ hvOut) (hm1.trans hm6')
            (fun k hk => hlt_T0 ⟨k.1, by omega⟩ (by dsimp only; omega)))
        · let w : Fin 7 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible1T0Deg7 tp0 (RingWord.ofFn w) = true := by
            unfold admissible1T0Deg7; rw [Bool.and_eq_true]
            refine ⟨hflanks_bridge (by omega) d₁ 1 (hd1v.symm ▸ hvOut) (hm1.trans hm7')
                (fun k hk => hge_out ⟨k.1, by omega⟩ (by dsimp only; omega)), ?_⟩
            have hp := hstar7_bridge hm7' (fun s => decide (s.1 = 0) && (tp0 == 0)) (hge5_of_not_d4 hm7')
            rwa [hS1] at hp
          have hcert := (allFin_eq_true_iff.mp cert_outside_1T0_deg7) tp0
          have hrest := (checkAllRingWords_eq_true_iff.mp hcert)
            (RingWord.ofFn fun k : Fin 6 => w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
          have hweq : RingWord.cons (t0Bucket tp0) (RingWord.ofFn fun k : Fin 6 => w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) =
              RingWord.ofFn w := by
            change RingWord.cons (t0Bucket tp0) _ = RingWord.cons (w 0) _
            congr 1; exact t0Bucket_t0TypeOf _
          rw [hweq] at hrest
          change (!admissible1T0Deg7 tp0 (RingWord.ofFn w) || decide (t0Cap1 tp0 ≤ minFinalScaled3Deg7T0 1 (RingWord.ofFn w))) = true at hrest
          rw [hadm] at hrest
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hrest
          exact hrest.trans (hd1v ▸ hfc_ge_deg7 d₁ 1 (hm1.trans hm7')
            (fun k hk => hlt_T0 ⟨k.1, by omega⟩ (by dsimp only; omega)))
      · -- `S.card = 2`: `T₀`-neighbors at slots `0` and `1`!
        let tp0 : Fin 4 := t0TypeOf (M.vertexDeg (M.vertOf (M.α ((M.σ ^ 0) d₁))))
        let tp1 : Fin 4 := t0TypeOf (M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))))
        have hcap2 : ∑ x ∈ T0set, adjCap v x = t0Cap1 tp0 + t0Cap1 tp1 := by
          rw [hadjCap_sum d₁ hd1v]
          let k0 : Fin m := ⟨0, by omega⟩
          let k1 : Fin m := ⟨1, by omega⟩
          have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega
          have hsub : ({k0, k1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hk01]
            dsimp only [k0, k1, tp0, tp1]
            rw [ite_eq_left (hlt_T0 ⟨0, by omega⟩ (by dsimp only; omega)),
              ite_eq_left (hlt_T0 ⟨1, by omega⟩ (by dsimp only; omega))]
          · intro k _ hk_not
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
            have hk2 : S.card ≤ k.1 := by
              have hne0 : k.1 ≠ 0 := fun h => hk_not.1 (Fin.ext h)
              have hne1 : k.1 ≠ 1 := fun h => hk_not.2 (Fin.ext h)
              omega
            exact ite_eq_right (hge_out k hk2)
        rw [hcap2]
        have hge5_of_not_d4_2 : ∀ {d : ℕ} (hd : m = d) (s : Fin d),
            ((decide (s.1 = 0) && (tp0 == 0)) || (decide (s.1 = 1) && (tp1 == 0))) = false →
            5 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ s.1) d₁))) := fun {d} hd s hnd => by
          by_cases hs0 : s.1 = 0
          · rw [hs0] at hnd ⊢
            simp only [decide_true, Bool.true_and, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnd
            by_contra hlt
            have hle4 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 0) d₁))) ≤ 4 := by omega
            exact hnd.1 (by dsimp only [tp0]; unfold t0TypeOf; exact ite_eq_left hle4)
          · by_cases hs1 : s.1 = 1
            · rw [hs1] at hnd ⊢
              simp only [decide_true, Bool.true_and, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnd
              by_contra hlt
              have hle4 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) ≤ 4 := by omega
              exact hnd.2 (by dsimp only [tp1]; unfold t0TypeOf; exact ite_eq_left hle4)
            · have hso : M.vertOf (M.α ((M.σ ^ s.1) d₁)) ∉ T0set := hge_out ⟨s.1, by omega⟩ (by dsimp only; omega)
              exact hdeg5_out _ ((hmem_T0 _).mp hso).1 ((hmem_T0 _).mp hso).2.1 ((hmem_T0 _).mp hso).2.2
        rcases hm_cases with hm5' | hm6' | hm7'
        · let w : Fin 5 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible2T0Deg5 tp0 tp1 (RingWord.ofFn w) = true := by
            unfold admissible2T0Deg5; rw [Bool.and_eq_true]
            refine ⟨hflanks_bridge (by omega) d₁ 2 (hd1v.symm ▸ hvOut) (hm1.trans hm5')
                (fun k hk => hge_out ⟨k.1, by omega⟩ (by dsimp only; omega)), ?_⟩
            have hp := hstar5_bridge hm5'
              (fun s => (decide (s.1 = 0) && (tp0 == 0)) || (decide (s.1 = 1) && (tp1 == 0)))
              (hge5_of_not_d4_2 hm5')
            rwa [hS2] at hp
          have hcert := (allFin_eq_true_iff.mp ((allFin_eq_true_iff.mp cert_outside_2T0_deg5) tp0)) tp1
          have hrest := (checkAllRingWords_eq_true_iff.mp hcert)
            (RingWord.ofFn fun k : Fin 3 => w ⟨k.1 + 2, by omega⟩)
          have hweq : RingWord.cons (t0Bucket tp0) (RingWord.cons (t0Bucket tp1)
              (RingWord.ofFn fun k : Fin 3 => w ⟨k.1 + 2, by omega⟩)) = RingWord.ofFn w := by
            change RingWord.cons (t0Bucket tp0) (RingWord.cons (t0Bucket tp1) _) =
              RingWord.cons (w 0) (RingWord.cons (w 1) _)
            congr 1; exact t0Bucket_t0TypeOf _; congr 1; exact t0Bucket_t0TypeOf _
          rw [hweq] at hrest
          change (!admissible2T0Deg5 tp0 tp1 (RingWord.ofFn w) || decide (t0Cap1 tp0 + t0Cap1 tp1 ≤ minFinalScaled3Deg5 (RingWord.ofFn w))) = true at hrest
          rw [hadm] at hrest
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hrest
          exact hrest.trans (hd1v ▸ hfc_ge_deg5 d₁ (hd1v.symm ▸ hvOut) (hm1.trans hm5'))
        · let w : Fin 6 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible2T0Deg6 (RingWord.ofFn w) = true := by
            unfold admissible2T0Deg6; rw [Bool.and_eq_true]
            refine ⟨hflanks_bridge (by omega) d₁ 2 (hd1v.symm ▸ hvOut) (hm1.trans hm6')
                (fun k hk => hge_out ⟨k.1, by omega⟩ (by dsimp only; omega)), ?_⟩
            have hp := hstar6_bridge hm6'; rwa [hS2] at hp
          have hcert := (allFin_eq_true_iff.mp ((allFin_eq_true_iff.mp cert_outside_2T0_deg6) tp0)) tp1
          have hrest := (checkAllRingWords_eq_true_iff.mp hcert)
            (RingWord.ofFn fun k : Fin 4 => w ⟨k.1 + 2, by omega⟩)
          have hweq : RingWord.cons (t0Bucket tp0) (RingWord.cons (t0Bucket tp1)
              (RingWord.ofFn fun k : Fin 4 => w ⟨k.1 + 2, by omega⟩)) = RingWord.ofFn w := by
            change RingWord.cons (t0Bucket tp0) (RingWord.cons (t0Bucket tp1) _) =
              RingWord.cons (w 0) (RingWord.cons (w 1) _)
            congr 1; exact t0Bucket_t0TypeOf _; congr 1; exact t0Bucket_t0TypeOf _
          rw [hweq] at hrest
          change (!admissible2T0Deg6 (RingWord.ofFn w) || decide (t0Cap1 tp0 + t0Cap1 tp1 ≤ minFinalScaled3Deg6T0 2 (RingWord.ofFn w))) = true at hrest
          rw [hadm] at hrest
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hrest
          exact hrest.trans (hd1v ▸ hfc_ge_deg6 d₁ 2 (hd1v.symm ▸ hvOut) (hm1.trans hm6')
            (fun k hk => hlt_T0 ⟨k.1, by omega⟩ (by dsimp only; omega)))
        · let w : Fin 7 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
          have hadm : admissible2T0Deg7 tp0 tp1 (RingWord.ofFn w) = true := by
            unfold admissible2T0Deg7; rw [Bool.and_eq_true]
            refine ⟨hflanks_bridge (by omega) d₁ 2 (hd1v.symm ▸ hvOut) (hm1.trans hm7')
                (fun k hk => hge_out ⟨k.1, by omega⟩ (by dsimp only; omega)), ?_⟩
            have hp := hstar7_bridge hm7'
              (fun s => (decide (s.1 = 0) && (tp0 == 0)) || (decide (s.1 = 1) && (tp1 == 0)))
              (hge5_of_not_d4_2 hm7')
            rwa [hS2] at hp
          have hcert := (allFin_eq_true_iff.mp ((allFin_eq_true_iff.mp cert_outside_2T0_deg7) tp0)) tp1
          have hrest := (checkAllRingWords_eq_true_iff.mp hcert)
            (RingWord.ofFn fun k : Fin 5 => w ⟨k.1 + 2, by omega⟩)
          have hweq : RingWord.cons (t0Bucket tp0) (RingWord.cons (t0Bucket tp1)
              (RingWord.ofFn fun k : Fin 5 => w ⟨k.1 + 2, by omega⟩)) = RingWord.ofFn w := by
            change RingWord.cons (t0Bucket tp0) (RingWord.cons (t0Bucket tp1) _) =
              RingWord.cons (w 0) (RingWord.cons (w 1) _)
            congr 1; exact t0Bucket_t0TypeOf _; congr 1; exact t0Bucket_t0TypeOf _
          rw [hweq] at hrest
          change (!admissible2T0Deg7 tp0 tp1 (RingWord.ofFn w) || decide (t0Cap1 tp0 + t0Cap1 tp1 ≤ minFinalScaled3Deg7T0 2 (RingWord.ofFn w))) = true at hrest
          rw [hadm] at hrest
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hrest
          exact hrest.trans (hd1v ▸ hfc_ge_deg7 d₁ 2 (hm1.trans hm7')
            (fun k hk => hlt_T0 ⟨k.1, by omega⟩ (by dsimp only; omega)))
  -- Step 2: For EVERY `x ∈ T0set`, amortized burden `finalCharge x + ∑_{v ∉ T0set} adjCap v x ≥ -72`!
  have hT0_burden : ∀ x ∈ T0set, -72 ≤ finalCharge x + ∑ v ∈ Finset.univ \ T0set, adjCap v x := by
    intro x hx
    have hx4 : 4 ≤ M.vertexDeg x := hdeg4_all x
    -- Exact count of outside neighbors of `x`: `M.vertexDeg x - 2`!
    have hsum_adjCap : ∑ v ∈ Finset.univ \ T0set, adjCap v x =
        ((M.vertexDeg x : ℤ) - 2) * t0Cap1 (t0TypeOf (M.vertexDeg x)) := by
      let Nx : Finset M.Vertex := Finset.univ.filter fun v => M.toSimpleGraph.Adj x v
      let NxOut : Finset M.Vertex := (Finset.univ \ T0set).filter fun v => M.toSimpleGraph.Adj v x
      have hNx_card : Nx.card = M.vertexDeg x := card_neighbors_eq_vertexDeg_h73 M hS x
      have hNx_split : Nx = NxOut ∪ T0set.erase x := by
        ext v
        simp only [Nx, NxOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · intro hadj
          by_cases hvT : v ∈ T0set
          · exact Or.inr ⟨(M.toSimpleGraph.ne_of_adj hadj).symm, hvT⟩
          · exact Or.inl ⟨hvT, hadj.symm⟩
        · rintro (⟨_, hadj⟩ | ⟨hne, hvT⟩)
          · exact hadj.symm
          · exact hT0_adj x hx v hvT hne.symm
      have hdisj_N : Disjoint NxOut (T0set.erase x) := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_erase.mp h2).2
      have hNxOut_card : NxOut.card = M.vertexDeg x - 2 := by
        have h1 : Nx.card = NxOut.card + (T0set.erase x).card := by
          rw [hNx_split, Finset.card_union_of_disjoint hdisj_N]
        have h2 : (T0set.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hT0_card]
        omega
      have hfilt : ∑ v ∈ Finset.univ \ T0set, adjCap v x =
          ∑ _v ∈ NxOut, t0Cap1 (t0TypeOf (M.vertexDeg x)) := by
        rw [← Finset.sum_subset (show NxOut ⊆ Finset.univ \ T0set from Finset.filter_subset _ _)]
        · exact Finset.sum_congr rfl fun v hv => by
            rcases Finset.mem_filter.mp hv with ⟨hvS, hadj⟩
            simp [adjCap, (Finset.mem_sdiff.mp hvS).2, hx, hadj]
        · intro v hv hvNot
          have hna : ¬ M.toSimpleGraph.Adj v x := fun ha => hvNot (Finset.mem_filter.mpr ⟨hv, ha⟩)
          simp [adjCap, hna]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, hNxOut_card]
      have hcast : ((M.vertexDeg x - 2 : ℕ) : ℤ) = (M.vertexDeg x : ℤ) - 2 := by omega
      rw [hcast]
    rw [hsum_adjCap]
    have hin0 : ∑ u : M.Vertex, send u x = 0 := Finset.sum_eq_zero fun u _ => hsend_in_T0 u x hx
    by_cases hx8 : 8 ≤ M.vertexDeg x
    · have hnn := hdeg8_nonneg x hx8
      have hcap0 : t0Cap1 (t0TypeOf (M.vertexDeg x)) = 0 := by
        unfold t0TypeOf
        have h4 : ¬ M.vertexDeg x ≤ 4 := by omega
        have h5 : M.vertexDeg x ≠ 5 := by omega
        have h6 : M.vertexDeg x ≠ 6 := by omega
        simp [h4, h5, h6, t0Cap1]
      rw [hcap0, mul_zero, add_zero]; omega
    · by_cases hx4' : M.vertexDeg x = 4
      · have hout0 : ∑ u : M.Vertex, send x u = 0 := Finset.sum_eq_zero fun u _ =>
          sendChargeT0_eq_zero_of_deg_le_five M t₀ t₁ t₂ x u (by omega)
        have hfc : finalCharge x = -48 := by
          change 24 * ((M.vertexDeg x : ℤ) - 6) + (∑ u, send u x) - (∑ u, send x u) = -48
          rw [hx4', hin0, hout0]; norm_num
        rw [hfc, hx4']; norm_num [t0TypeOf, t0Cap1]
      · by_cases hx5 : M.vertexDeg x = 5
        · have hout0 : ∑ u : M.Vertex, send x u = 0 := Finset.sum_eq_zero fun u _ =>
            sendChargeT0_eq_zero_of_deg_le_five M t₀ t₁ t₂ x u (by omega)
          have hfc : finalCharge x = -24 := by
            change 24 * ((M.vertexDeg x : ℤ) - 6) + (∑ u, send u x) - (∑ u, send x u) = -24
            rw [hx5, hin0, hout0]; norm_num
          rw [hfc, hx5]; norm_num [t0TypeOf, t0Cap1]
        · by_cases hx6 : M.vertexDeg x = 6
          · -- `deg x = 6`: sends `≤ 6` to each of its `4` outside neighbors and `0` to `T₀`!
            let NxOut : Finset M.Vertex := (Finset.univ \ T0set).filter fun u => M.toSimpleGraph.Adj x u
            have hNxOut_le : NxOut.card ≤ 4 := by
              let Nx : Finset M.Vertex := Finset.univ.filter fun u => M.toSimpleGraph.Adj x u
              have hdisj : Disjoint NxOut (T0set.erase x) := Finset.disjoint_left.mpr fun u h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_erase.mp h2).2
              have hsub : NxOut ∪ T0set.erase x ⊆ Nx := Finset.union_subset
                (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩)
                (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u,
                  hT0_adj x hx u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1.symm⟩)
              have hle := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hx, hT0_card,
                card_neighbors_eq_vertexDeg_h73 M hS x, hx6] at hle
              omega
            have hout_le : ∑ u : M.Vertex, send x u ≤ 24 := by
              rw [← Finset.sum_subset (Finset.subset_univ NxOut)]
              · calc ∑ u ∈ NxOut, send x u ≤ ∑ _u ∈ NxOut, (6 : ℤ) := Finset.sum_le_sum fun u _ =>
                      sendChargeT0_le_six_of_deg_eq_six M t₀ t₁ t₂ x u hx6
                  _ = (NxOut.card : ℤ) * 6 := by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ 24 := by omega
              · intro u _ huNot
                by_cases huT : u ∈ T0set
                · exact hsend_in_T0 x u huT
                · exact hsend_nonAdj x u fun ha => huNot (Finset.mem_filter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huT⟩, ha⟩)
            have hfc : -24 ≤ finalCharge x := by
              change -24 ≤ 24 * ((M.vertexDeg x : ℤ) - 6) + (∑ u, send u x) - (∑ u, send x u)
              rw [hx6, hin0]; omega
            rw [hx6]
            have hcap6 : t0Cap1 (t0TypeOf 6) = -6 := by decide
            rw [hcap6]; omega
          · -- `deg x = 7`: align `x`'s two `T₀`-neighbors at slots `0, 1`, apply `cert_f0_deg7_sent_le_36`!
            have hx7 : M.vertexDeg x = 7 := by omega
            obtain ⟨d₀, hdx⟩ := orbitOf_surjective M.σ x
            change M.vertOf d₀ = x at hdx
            have hd0_7 : M.vertexDeg (M.vertOf d₀) = 7 := by rw [hdx, hx7]
            obtain ⟨y, z, hyz, hT_er⟩ : ∃ y z : M.Vertex, y ≠ z ∧ T0set.erase x = {y, z} :=
              Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hx, hT0_card])
            have hy_mem : y ∈ T0set.erase x := hT_er ▸ Finset.mem_insert_self y {z}
            have hz_mem : z ∈ T0set.erase x := hT_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
            have hxy : M.toSimpleGraph.Adj x y :=
              hT0_adj x hx y (Finset.mem_erase.mp hy_mem).2 (Finset.mem_erase.mp hy_mem).1.symm
            have hxz : M.toSimpleGraph.Adj x z :=
              hT0_adj x hx z (Finset.mem_erase.mp hz_mem).2 (Finset.mem_erase.mp hz_mem).1.symm
            have hyz_adj : M.toSimpleGraph.Adj y z :=
              hT0_adj y (Finset.mem_erase.mp hy_mem).2 z (Finset.mem_erase.mp hz_mem).2 hyz
            obtain ⟨i, hi⟩ := adj_iff_exists_ring_dart_h73 M hS d₀ hd0_7 y (hdx.symm ▸ hxy)
            obtain ⟨j, hj⟩ := adj_iff_exists_ring_dart_h73 M hS d₀ hd0_7 z (hdx.symm ▸ hxz)
            have hij : i ≠ j := fun h => hyz (hi.symm.trans ((congrArg (fun k : Fin 7 => M.vertOf (M.α ((M.σ ^ k.1) d₀))) h).trans hj))
            have hconsec : (i.1 + 1) % 7 = j.1 ∨ (j.1 + 1) % 7 = i.1 := by
              by_contra hnc; push Not at hnc
              exact nonAdj_of_chordless_h73 M hchordless d₀ hd0_7 i.1 j.1 i.2 j.2
                (Fin.val_ne_of_ne hij) hnc.1 hnc.2 (hi.symm ▸ hj.symm ▸ hyz_adj)
            have hshift : ∃ d₁ : D, M.vertOf d₁ = x ∧
                M.vertOf (M.α ((M.σ ^ 0) d₁)) ∈ T0set ∧ M.vertOf (M.α ((M.σ ^ 1) d₁)) ∈ T0set := by
              rcases hconsec with h | h
              · refine ⟨(M.σ ^ i.1) d₀, (vertOf_sigma_pow_h73 M d₀ i.1).trans hdx, ?_, ?_⟩
                · simpa [hi] using (Finset.mem_erase.mp hy_mem).2
                · rw [sigma_pow_shift M d₀ hd0_7 i.1 1, h, hj]; exact (Finset.mem_erase.mp hz_mem).2
              · refine ⟨(M.σ ^ j.1) d₀, (vertOf_sigma_pow_h73 M d₀ j.1).trans hdx, ?_, ?_⟩
                · simpa [hj] using (Finset.mem_erase.mp hz_mem).2
                · rw [sigma_pow_shift M d₀ hd0_7 j.1 1, h, hi]; exact (Finset.mem_erase.mp hy_mem).2
            obtain ⟨d₁, hd1x, h0T, h1T⟩ := hshift
            have hd1_7 : M.vertexDeg (M.vertOf d₁) = 7 := by rw [hd1x, hx7]
            let w : Fin 7 → Fin 3 := fun k => bucket3 (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))))
            have hfc7 := hfc_ge_deg7 d₁ 2 hd1_7 (fun k hk => by
              have : k.1 = 0 ∨ k.1 = 1 := by omega
              rcases this with h0 | h1
              · rwa [h0]
              · rwa [h1])
            have hcert := decide_eq_true_eq.mp ((checkAllRingWords_eq_true_iff.mp cert_f0_deg7_sent_le_36) (RingWord.ofFn w))
            have hmin_eq : minFinalScaled3Deg7T0 2 (RingWord.ofFn w) = 24 - f0Deg7MaxSent (RingWord.ofFn w) := rfl
            change minFinalScaled3Deg7T0 2 (RingWord.ofFn w) ≤ finalCharge (M.vertOf d₁) at hfc7
            rw [hmin_eq, hd1x] at hfc7
            have hcap7 : t0Cap1 (t0TypeOf 7) = 0 := by decide
            rw [hx7, hcap7]; omega
  -- Step 3: Global double-counting contradiction (`-288 ≥ -216`, `+72` slack)!
  have hsplit_all : ∑ v : M.Vertex, finalCharge v =
      (∑ x ∈ T0set, finalCharge x) + (∑ v ∈ Finset.univ \ T0set, finalCharge v) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ T0set)]
  have hout_sum : ∑ v ∈ Finset.univ \ T0set, ∑ x ∈ T0set, adjCap v x ≤
      ∑ v ∈ Finset.univ \ T0set, finalCharge v :=
    Finset.sum_le_sum fun v hv => hout_bound v (Finset.mem_sdiff.mp hv).2
  have hswap : ∑ v ∈ Finset.univ \ T0set, ∑ x ∈ T0set, adjCap v x =
      ∑ x ∈ T0set, ∑ v ∈ Finset.univ \ T0set, adjCap v x := Finset.sum_comm
  have htot_ge : -216 ≤ ∑ v : M.Vertex, finalCharge v := by
    calc (-216 : ℤ) = ∑ _x ∈ T0set, (-72 : ℤ) := by rw [Finset.sum_const, hT0_card]; norm_num
      _ ≤ ∑ x ∈ T0set, (finalCharge x + ∑ v ∈ Finset.univ \ T0set, adjCap v x) :=
            Finset.sum_le_sum hT0_burden
      _ = (∑ x ∈ T0set, finalCharge x) + (∑ x ∈ T0set, ∑ v ∈ Finset.univ \ T0set, adjCap v x) :=
            Finset.sum_add_distrib
      _ = (∑ x ∈ T0set, finalCharge x) + (∑ v ∈ Finset.univ \ T0set, ∑ x ∈ T0set, adjCap v x) := by rw [hswap]
      _ ≤ (∑ x ∈ T0set, finalCharge x) + (∑ v ∈ Finset.univ \ T0set, finalCharge v) :=
            add_le_add le_rfl hout_sum
      _ = ∑ v : M.Vertex, finalCharge v := hsplit_all.symm
  omega

/-! ### Part 3E: Precolored-Triangle Extension Theorem & Global Unconditional Planar Theorems (ZERO 4CT!) -/

/-- Core `Type`-universe proof of **Theorem 1.1 (Zero-4CT Precolored-Triangle Extension into `H_{7,3}`)**
for ALL finite planar `CombMap`s containing a triangle. -/
private theorem planar_precoloredTriangle_extension_H73_type0 :
    ∀ (nV : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.numVertices = nV → M.IsPlanarMap →
      ∀ (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex),
        M.toSimpleGraph.Adj t₀ t₁ → M.toSimpleGraph.Adj t₁ t₂ → M.toSimpleGraph.Adj t₂ t₀ →
        Disjoint c₀.1 c₁.1 → Disjoint c₁.1 c₂.1 → Disjoint c₂.1 c₀.1 →
        ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂ := by
  intro nV
  induction nV using Nat.strong_induction_on with
  | h nV ihV =>
    intro D _ _ M hnV hP t₀ t₁ t₂ c₀ c₁ c₂ ht01 ht12 ht20 hc01 hc12 hc20
    have h01 : t₀ ≠ t₁ := M.toSimpleGraph.ne_of_adj ht01
    have h12 : t₁ ≠ t₂ := M.toSimpleGraph.ne_of_adj ht12
    have h02 : t₀ ≠ t₂ := (M.toSimpleGraph.ne_of_adj ht20).symm
    by_cases hle4 : nV ≤ 4
    · -- Base case `|V| ≤ 4`: at most one vertex outside `{t₀, t₁, t₂}`, extended greedily via `exists_h73_of_card_ge_five`!
      let used : Finset (Fin 7 × Bool) := c₀.1 ∪ c₁.1 ∪ c₂.1
      have hused_le : used.card ≤ 9 := by
        have h1 := Finset.card_union_le (c₀.1 ∪ c₁.1) c₂.1
        have h2 := Finset.card_union_le c₀.1 c₁.1
        have hc0 := c₀.2.1; have hc1 := c₁.2.1; have hc2 := c₂.2.1
        dsimp only [used]; omega
      have havail : 5 ≤ (Finset.univ \ used).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega
      obtain ⟨c₃, hc₃_sub⟩ := exists_h73_of_card_ge_five havail
      have hc30 : Disjoint c₃.1 c₀.1 := Finset.disjoint_left.mpr fun p hp hp0 =>
        (Finset.mem_sdiff.mp (hc₃_sub hp)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hp0))
      have hc31 : Disjoint c₃.1 c₁.1 := Finset.disjoint_left.mpr fun p hp hp1 =>
        (Finset.mem_sdiff.mp (hc₃_sub hp)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hp1))
      have hc32 : Disjoint c₃.1 c₂.1 := Finset.disjoint_left.mpr fun p hp hp2 =>
        (Finset.mem_sdiff.mp (hc₃_sub hp)).2 (Finset.mem_union_right _ hp2)
      let Tset : Finset M.Vertex := {t₀, t₁, t₂}
      have hTcard : Tset.card = 3 := by
        simp only [Tset]; rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      have hout_le1 : (Finset.univ \ Tset).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        change M.numVertices - Tset.card ≤ 1; omega
      let φFn : M.Vertex → H73Vertex := fun v =>
        if v = t₀ then c₀ else if v = t₁ then c₁ else if v = t₂ then c₂ else c₃
      refine ⟨⟨φFn, fun {u w} huw => ?_⟩,
        by simp [φFn], by simp [φFn, h01.symm], by simp [φFn, h02.symm, h12.symm]⟩
      have hne : u ≠ w := M.toSimpleGraph.ne_of_adj huw
      dsimp only [φFn]
      by_cases hu0 : u = t₀
      · rw [ite_eq_left hu0]
        by_cases hw0 : w = t₀
        · exact False.elim (hne (hu0.trans hw0.symm))
        · rw [ite_eq_right hw0]; by_cases hw1 : w = t₁
          · rw [ite_eq_left hw1]; exact hc01
          · rw [ite_eq_right hw1]; by_cases hw2 : w = t₂
            · rw [ite_eq_left hw2]; exact hc20.symm
            · rw [ite_eq_right hw2]; exact hc30.symm
      · rw [ite_eq_right hu0]; by_cases hu1 : u = t₁
        · rw [ite_eq_left hu1]
          by_cases hw0 : w = t₀
          · rw [ite_eq_left hw0]; exact hc01.symm
          · rw [ite_eq_right hw0]; by_cases hw1 : w = t₁
            · exact False.elim (hne (hu1.trans hw1.symm))
            · rw [ite_eq_right hw1]; by_cases hw2 : w = t₂
              · rw [ite_eq_left hw2]; exact hc12
              · rw [ite_eq_right hw2]; exact hc31.symm
        · rw [ite_eq_right hu1]; by_cases hu2 : u = t₂
          · rw [ite_eq_left hu2]
            by_cases hw0 : w = t₀
            · rw [ite_eq_left hw0]; exact hc20
            · rw [ite_eq_right hw0]; by_cases hw1 : w = t₁
              · rw [ite_eq_left hw1]; exact hc12.symm
              · rw [ite_eq_right hw1]; by_cases hw2 : w = t₂
                · exact False.elim (hne (hu2.trans hw2.symm))
                · rw [ite_eq_right hw2]; exact hc32.symm
          · rw [ite_eq_right hu2]
            by_cases hw0 : w = t₀
            · rw [ite_eq_left hw0]; exact hc30
            · rw [ite_eq_right hw0]; by_cases hw1 : w = t₁
              · rw [ite_eq_left hw1]; exact hc31
              · rw [ite_eq_right hw1]; by_cases hw2 : w = t₂
                · rw [ite_eq_left hw2]; exact hc32
                · exfalso
                  have huO : u ∈ Finset.univ \ Tset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Tset, hu0, hu1, hu2]⟩
                  have hwO : w ∈ Finset.univ \ Tset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Tset, hw0, hw1, hw2]⟩
                  exact hne (Finset.card_le_one.mp hout_le1 u huO w hwO)
    · -- Inductive step `5 ≤ nV`: simplify loops/parallel edges via `Discharging.simplify_planar_map`!
      obtain ⟨D₁, _, _, M₁, ι, hP₁, hS₁, hV₁, hι_inj, hι_adj, hι_cov⟩ := simplify_planar_map M hP
      obtain ⟨a₀, a₁, ha0, ha1⟩ := hι_cov t₀ t₁ ht01
      obtain ⟨a₁', a₂, ha1', ha2⟩ := hι_cov t₁ t₂ ht12
      have ha1_eq : a₁' = a₁ := hι_inj (ha1'.trans ha1.symm)
      subst a₁'
      have ha01 : M₁.toSimpleGraph.Adj a₀ a₁ := (hι_adj a₀ a₁).mpr (by rw [ha0, ha1]; exact ht01)
      have ha12 : M₁.toSimpleGraph.Adj a₁ a₂ := (hι_adj a₁ a₂).mpr (by rw [ha1, ha2]; exact ht12)
      have ha20 : M₁.toSimpleGraph.Adj a₂ a₀ := (hι_adj a₂ a₀).mpr (by rw [ha2, ha0]; exact ht20)
      have hlift : (∃ φ₁ : M₁.toSimpleGraph →g ThreeFoldSevenBipartite, φ₁ a₀ = c₀ ∧ φ₁ a₁ = c₁ ∧ φ₁ a₂ = c₂) →
          ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂ := by
        rintro ⟨φ₁, hφ0, hφ1, hφ2⟩
        let φFn : M.Vertex → H73Vertex := fun v =>
          if h : ∃ v' : M₁.Vertex, ι v' = v then φ₁ h.choose else baseH73 0
        have hφ_ι : ∀ v' : M₁.Vertex, φFn (ι v') = φ₁ v' := fun v' => by
          have hex : ∃ x : M₁.Vertex, ι x = ι v' := ⟨v', rfl⟩
          dsimp only [φFn]; rw [dite_eq_left hex]
          exact congrArg φ₁ (hι_inj hex.choose_spec)
        refine ⟨⟨φFn, fun {u w} huw => ?_⟩, ?_, ?_, ?_⟩
        · obtain ⟨u', w', rfl, rfl⟩ := hι_cov u w huw
          rw [hφ_ι u', hφ_ι w']
          exact φ₁.map_rel' ((hι_adj u' w').mpr huw)
        · change φFn t₀ = c₀; rw [← ha0, hφ_ι]; exact hφ0
        · change φFn t₁ = c₁; rw [← ha1, hφ_ι]; exact hφ1
        · change φFn t₂ = c₂; rw [← ha2, hφ_ι]; exact hφ2
      apply hlift
      by_cases hlt : M₁.numVertices < nV
      · exact ihV M₁.numVertices hlt M₁ rfl hP₁ a₀ a₁ a₂ c₀ c₁ c₂ ha01 ha12 ha20 hc01 hc12 hc20
      · have hV₁_eq : M₁.numVertices = nV := by omega
        -- Inner strong induction on `gap = 3 * nV - M'.numEdges` over simple planar maps on `nV` vertices!
        suffices hinner : ∀ (gap : ℕ) {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
            M'.IsPlanarMap → M'.IsSimpleMap → M'.numVertices = nV →
            3 * nV - M'.numEdges = gap →
            ∀ (b₀ b₁ b₂ : M'.Vertex) (k₀ k₁ k₂ : H73Vertex),
              M'.toSimpleGraph.Adj b₀ b₁ → M'.toSimpleGraph.Adj b₁ b₂ → M'.toSimpleGraph.Adj b₂ b₀ →
              Disjoint k₀.1 k₁.1 → Disjoint k₁.1 k₂.1 → Disjoint k₂.1 k₀.1 →
              ∃ φ : M'.toSimpleGraph →g ThreeFoldSevenBipartite, φ b₀ = k₀ ∧ φ b₁ = k₁ ∧ φ b₂ = k₂ by
          exact hinner (3 * nV - M₁.numEdges) M₁ hP₁ hS₁ hV₁_eq rfl a₀ a₁ a₂ c₀ c₁ c₂
            ha01 ha12 ha20 hc01 hc12 hc20
        intro gap
        induction gap using Nat.strong_induction_on with
        | h gap ihE =>
          intro D' _ _ M' hP' hS' hV' hgap b₀ b₁ b₂ k₀ k₁ k₂ hb01 hb12 hb20 hk01 hk12 hk20
          by_contra hno
          have hE_le : M'.numEdges ≤ 3 * nV := hV' ▸ M'.simple_planar_numEdges_le_three_mul hP' hS'
          obtain ⟨hconn, hface3, hφ3, hdeg4_all, hdeg5_out, hchordless⟩ :=
            min_counterexample_structure_T0 M' hP' hS' (by omega) b₀ b₁ b₂ k₀ k₁ k₂
              hb01 hb12 hb20 hk01 hk12 hk20 hno
              (fun M'' hP'' hlt' => ihV M''.numVertices (hV' ▸ hlt') M'' rfl hP'')
              (fun M'' hP'' hS'' hV'' hElt => by
                have hE''_le : M''.numEdges ≤ 3 * nV :=
                  (hV''.trans hV') ▸ M''.simple_planar_numEdges_le_three_mul hP'' hS''
                exact ihE (3 * nV - M''.numEdges) (by omega) M'' hP'' hS'' (hV''.trans hV') rfl)
          exact min_counterexample_discharging_false_T0 M' hconn hP' hS' hface3 hφ3 b₀ b₁ b₂ k₀ k₁ k₂
            hb01 hb12 hb20 hk01 hk12 hk20 hdeg4_all hdeg5_out hchordless hno
            (fun M'' hP'' hlt' => ihV M''.numVertices (hV' ▸ hlt') M'' rfl hP'')

/-- **Theorem 1.1 (Zero-4CT Precolored-Triangle Extension into `H_{7,3}`, Arbitrary Universe):**
For EVERY finite planar combinatorial map `M` (in ANY universe, triangulation or arbitrary planar
map, loops & parallel edges allowed) and EVERY precolored triangle `{t₀, t₁, t₂}` with pairwise
disjoint `H_{7,3}`-shade sets `(c₀, c₁, c₂)`, there exists a graph homomorphism
`φ : M.toSimpleGraph →g ThreeFoldSevenBipartite` extending `φ tᵢ = cᵢ`! -/
theorem planar_precoloredTriangle_extension_H73 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap)
    (t₀ t₁ t₂ : M.Vertex) (c₀ c₁ c₂ : H73Vertex)
    (ht01 : M.toSimpleGraph.Adj t₀ t₁) (ht12 : M.toSimpleGraph.Adj t₁ t₂) (ht20 : M.toSimpleGraph.Adj t₂ t₀)
    (hc01 : Disjoint c₀.1 c₁.1) (hc12 : Disjoint c₁.1 c₂.1) (hc20 : Disjoint c₂.1 c₀.1) :
    ∃ φ : M.toSimpleGraph →g ThreeFoldSevenBipartite, φ t₀ = c₀ ∧ φ t₁ = c₁ ∧ φ t₂ = c₂ := by
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let M0 := combMapTransport M eD
  have hprops := combMapTransport_props M eD
  dsimp only at hprops
  have hP0 : M0.IsPlanarMap := hprops.2.2.2.2.1.mpr hP
  obtain ⟨iso⟩ := hprops.2.2.2.2.2.2
  obtain ⟨φ0, h0, h1, h2⟩ := planar_precoloredTriangle_extension_H73_type0 M0.numVertices M0 rfl hP0
    (iso t₀) (iso t₁) (iso t₂) c₀ c₁ c₂
    (iso.map_rel_iff.mpr ht01) (iso.map_rel_iff.mpr ht12) (iso.map_rel_iff.mpr ht20)
    hc01 hc12 hc20
  exact ⟨⟨fun v => φ0 (iso v), fun {u w} huw => φ0.map_rel' (iso.map_rel_iff.mpr huw)⟩, h0, h1, h2⟩

/-- Explicit 3-vertex, 3-edge, 2-face connected simple planar triangle combinatorial map `K₃` on `Fin 6`. -/
def triangleCombMap : CombMap (Fin 6) where
  α :=
    { toFun := ![2, 5, 0, 4, 3, 1]
      invFun := ![2, 5, 0, 4, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  σ :=
    { toFun := ![1, 0, 3, 2, 5, 4]
      invFun := ![1, 0, 3, 2, 5, 4]
      left_inv := by decide
      right_inv := by decide }
  α_invol := by decide
  α_ne := by decide

private lemma triangleCombMap_props :
    triangleCombMap.IsPlanarMap ∧
    triangleCombMap.toSimpleGraph.Adj (triangleCombMap.vertOf 0) (triangleCombMap.vertOf 2) ∧
    triangleCombMap.toSimpleGraph.Adj (triangleCombMap.vertOf 2) (triangleCombMap.vertOf 4) ∧
    triangleCombMap.toSimpleGraph.Adj (triangleCombMap.vertOf 4) (triangleCombMap.vertOf 0) := by
  have hσ_sc : ∀ a b : Fin 6, triangleCombMap.σ.SameCycle a b ↔ a.val / 2 = b.val / 2 := by
    intro a b; rw [sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, rfl⟩
      have hstep : ∀ (k : ℕ) (x : Fin 6), ((triangleCombMap.σ ^ k) x).val / 2 = x.val / 2 := fun k => by
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x; rw [pow_succ', Equiv.Perm.mul_apply]
          have h1 : ∀ y : Fin 6, (triangleCombMap.σ y).val / 2 = y.val / 2 := by decide
          exact (h1 _).trans (ih x)
      exact (hstep n a).symm
    · intro hdiv
      fin_cases a <;> fin_cases b <;> simp at hdiv
      all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩
  have hV : triangleCombMap.numVertices = 3 := by
    have hcard : Fintype.card triangleCombMap.Vertex = Fintype.card (Fin 3) :=
      Fintype.card_congr
        { toFun := Quotient.lift (fun x : Fin 6 => (⟨x.val / 2, by omega⟩ : Fin 3))
            (fun a b h => Fin.ext ((hσ_sc a b).mp h))
          invFun := fun i => triangleCombMap.vertOf ⟨2 * i.val, by omega⟩
          left_inv := fun v => by
            obtain ⟨x, rfl⟩ := orbitOf_surjective triangleCombMap.σ v
            exact orbitOf_eq_iff.mpr ((hσ_sc _ _).mpr (by change (2 * (x.val / 2)) / 2 = x.val / 2; omega))
          right_inv := fun i => Fin.ext (by change (2 * i.val) / 2 = i.val; omega) }
    simpa [CombMap.numVertices, numOrbits] using hcard
  have hE : triangleCombMap.numEdges = 3 := by
    have := triangleCombMap.two_mul_numEdges_eq_card; simp at this; omega
  have hφ_eval : ∀ x : Fin 6, triangleCombMap.φ x = (![3, 4, 1, 5, 2, 0] : Fin 6 → Fin 6) x := by decide
  have hφ_sc : ∀ a b : Fin 6, triangleCombMap.φ.SameCycle a b ↔
      ((a = 0 ∨ a = 3 ∨ a = 5) ↔ (b = 0 ∨ b = 3 ∨ b = 5)) := by
    intro a b; rw [sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, rfl⟩
      have hstep : ∀ (k : ℕ) (x : Fin 6),
          ((triangleCombMap.φ ^ k) x = 0 ∨ (triangleCombMap.φ ^ k) x = 3 ∨ (triangleCombMap.φ ^ k) x = 5) ↔
          (x = 0 ∨ x = 3 ∨ x = 5) := fun k => by
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x; rw [pow_succ', Equiv.Perm.mul_apply]
          have h1 : ∀ y : Fin 6, (triangleCombMap.φ y = 0 ∨ triangleCombMap.φ y = 3 ∨ triangleCombMap.φ y = 5) ↔
              (y = 0 ∨ y = 3 ∨ y = 5) := by decide
          exact (h1 _).trans (ih x)
      exact (hstep n a).symm
    · intro hiff
      fin_cases a <;> fin_cases b <;> simp at hiff
      all_goals first
        | exact ⟨0, rfl⟩
        | exact ⟨1, by decide⟩
        | exact ⟨2, by simp [pow_succ', Equiv.Perm.mul_apply, hφ_eval]⟩
  have hF : triangleCombMap.numFaces = 2 := by
    have hcard : Fintype.card triangleCombMap.Face = Fintype.card Bool :=
      Fintype.card_congr
        { toFun := Quotient.lift (fun x : Fin 6 => decide (x = 0 ∨ x = 3 ∨ x = 5))
            (fun a b h => by simp [(hφ_sc a b).mp h])
          invFun := fun b => if b then triangleCombMap.faceOf 0 else triangleCombMap.faceOf 1
          left_inv := fun f => by
            obtain ⟨x, rfl⟩ := orbitOf_surjective triangleCombMap.φ f
            change (if decide (x = 0 ∨ x = 3 ∨ x = 5) then triangleCombMap.faceOf 0 else triangleCombMap.faceOf 1) = _
            by_cases h : x = 0 ∨ x = 3 ∨ x = 5
            · rw [ite_eq_left (decide_eq_true_eq.mpr h)]
              exact orbitOf_eq_iff.mpr ((hφ_sc 0 x).mpr (by simp [h]))
            · rw [ite_eq_right (by simp [h])]
              exact orbitOf_eq_iff.mpr ((hφ_sc 1 x).mpr (by simp [h]))
          right_inv := fun b => by
            cases b
            · change decide ((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 3 ∨ (1 : Fin 6) = 5) = false; decide
            · change decide ((0 : Fin 6) = 0 ∨ (0 : Fin 6) = 3 ∨ (0 : Fin 6) = 5) = true; decide }
    simpa [CombMap.numFaces, numOrbits] using hcard
  have hC : triangleCombMap.numComps = 1 := by
    have hall : ∀ x : Fin 6, triangleCombMap.compRel 0 x := by
      have h01 : triangleCombMap.compRel 0 1 := triangleCombMap.compRel_σ 0
      have h02 : triangleCombMap.compRel 0 2 := triangleCombMap.compRel_α 0
      have h23 : triangleCombMap.compRel 2 3 := triangleCombMap.compRel_σ 2
      have h34 : triangleCombMap.compRel 3 4 := triangleCombMap.compRel_α 3
      have h45 : triangleCombMap.compRel 4 5 := triangleCombMap.compRel_σ 4
      intro x; fin_cases x
      · exact Relation.EqvGen.refl _
      · exact h01
      · exact h02
      · exact Relation.EqvGen.trans _ 2 _ h02 h23
      · exact Relation.EqvGen.trans _ 3 _ (Relation.EqvGen.trans _ 2 _ h02 h23) h34
      · exact Relation.EqvGen.trans _ 4 _ (Relation.EqvGen.trans _ 3 _ (Relation.EqvGen.trans _ 2 _ h02 h23) h34) h45
    have hsub : Subsingleton triangleCombMap.Comp := ⟨fun c₁ c₂ => by
      obtain ⟨x₁, rfl⟩ := triangleCombMap.compOf_surjective c₁
      obtain ⟨x₂, rfl⟩ := triangleCombMap.compOf_surjective c₂
      exact triangleCombMap.compOf_eq_iff.mpr
        (Relation.EqvGen.trans _ 0 _ (Relation.EqvGen.symm _ _ (hall x₁)) (hall x₂))⟩
    let _ : Unique triangleCombMap.Comp := ⟨⟨triangleCombMap.compOf 0⟩, fun _ => hsub.elim _ _⟩
    exact Fintype.card_unique
  have hP : triangleCombMap.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV, hE, hF, hC]; norm_num
  have hne02 : triangleCombMap.vertOf 0 ≠ triangleCombMap.vertOf 2 := fun h => by
    have := (hσ_sc 0 2).mp (orbitOf_eq_iff.mp h); simp at this
  have hne24 : triangleCombMap.vertOf 2 ≠ triangleCombMap.vertOf 4 := fun h => by
    have := (hσ_sc 2 4).mp (orbitOf_eq_iff.mp h); simp at this
  have hne40 : triangleCombMap.vertOf 4 ≠ triangleCombMap.vertOf 0 := fun h => by
    have := (hσ_sc 4 0).mp (orbitOf_eq_iff.mp h); simp at this
  refine ⟨hP, ⟨hne02, 0, rfl, rfl⟩, ⟨hne24, 3, ?_, rfl⟩, ⟨hne40, 5, ?_, ?_⟩⟩
  · exact orbitOf_eq_iff.mpr ((hσ_sc 3 2).mpr (by decide))
  · exact orbitOf_eq_iff.mpr ((hσ_sc 5 4).mpr (by decide))
  · change triangleCombMap.vertOf 1 = triangleCombMap.vertOf 0
    exact orbitOf_eq_iff.mpr ((hσ_sc 1 0).mpr (by decide))

/-- Disjoint union of two combinatorial maps `M₁ : CombMap D₁` and `M₂ : CombMap D₂`. -/
def disjointUnionCombMap {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (M₁ : CombMap D₁) (M₂ : CombMap D₂) : CombMap (D₁ ⊕ D₂) where
  α := Equiv.sumCongr M₁.α M₂.α
  σ := Equiv.sumCongr M₁.σ M₂.σ
  α_invol x := by cases x <;> simp [M₁.α_invol, M₂.α_invol]
  α_ne x h := by
    cases x with
    | inl d => exact M₁.α_ne d (Sum.inl.inj h)
    | inr d => exact M₂.α_ne d (Sum.inr.inj h)

private lemma numOrbits_sumCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) :
    numOrbits (Equiv.sumCongr π₁ π₂) = numOrbits π₁ + numOrbits π₂ := by
  let π : Equiv.Perm (α ⊕ β) := Equiv.sumCongr π₁ π₂
  have hpow : ∀ (n : ℕ), (∀ a : α, (π ^ n) (Sum.inl a) = Sum.inl ((π₁ ^ n) a)) ∧
      (∀ b : β, (π ^ n) (Sum.inr b) = Sum.inr ((π₂ ^ n) b)) := fun n => by
    induction n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ n ih =>
      refine ⟨fun a => ?_, fun b => ?_⟩
      · rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]; rfl
      · rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.2]; rfl
  have hsc_ll : ∀ a₁ a₂ : α, π.SameCycle (Sum.inl a₁) (Sum.inl a₂) ↔ π₁.SameCycle a₁ a₂ := fun a₁ a₂ => by
    simp only [sameCycle_iff_exists_nat_pow, (hpow _).1, Sum.inl.injEq]
  have hsc_rr : ∀ b₁ b₂ : β, π.SameCycle (Sum.inr b₁) (Sum.inr b₂) ↔ π₂.SameCycle b₁ b₂ := fun b₁ b₂ => by
    simp only [sameCycle_iff_exists_nat_pow, (hpow _).2, Sum.inr.injEq]
  have hsc_lr : ∀ (a : α) (b : β), ¬ π.SameCycle (Sum.inl a) (Sum.inr b) := fun a b h => by
    rcases (sameCycle_iff_exists_nat_pow _ _ _).mp h with ⟨n, hn⟩
    rw [(hpow n).1] at hn; cases hn
  have hsc_rl : ∀ (b : β) (a : α), ¬ π.SameCycle (Sum.inr b) (Sum.inl a) := fun b a h =>
    hsc_lr a b h.symm
  have hcard : Fintype.card (Orbit π) = Fintype.card (Orbit π₁ ⊕ Orbit π₂) :=
    Fintype.card_congr
      { toFun := Quotient.lift (Sum.elim (fun a => Sum.inl (orbitOf π₁ a)) (fun b => Sum.inr (orbitOf π₂ b)))
          (fun x y h => by
            cases x <;> cases y
            · exact congrArg Sum.inl (orbitOf_eq_iff.mpr ((hsc_ll _ _).mp h))
            · exact False.elim (hsc_lr _ _ h)
            · exact False.elim (hsc_rl _ _ h)
            · exact congrArg Sum.inr (orbitOf_eq_iff.mpr ((hsc_rr _ _).mp h)))
        invFun := Sum.elim
          (Quotient.lift (fun a => orbitOf π (Sum.inl a)) fun _ _ h => orbitOf_eq_iff.mpr ((hsc_ll _ _).mpr h))
          (Quotient.lift (fun b => orbitOf π (Sum.inr b)) fun _ _ h => orbitOf_eq_iff.mpr ((hsc_rr _ _).mpr h))
        left_inv := fun q => by
          obtain ⟨x, rfl⟩ := orbitOf_surjective π q
          cases x <;> rfl
        right_inv := fun s => by
          cases s with
          | inl q => obtain ⟨a, rfl⟩ := orbitOf_surjective π₁ q; rfl
          | inr q => obtain ⟨b, rfl⟩ := orbitOf_surjective π₂ q; rfl }
  simpa [numOrbits, Fintype.card_sum] using hcard

private lemma disjointUnionCombMap_props {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (M₁ : CombMap D₁) (M₂ : CombMap D₂)
    (hP₁ : M₁.IsPlanarMap) (hP₂ : M₂.IsPlanarMap) :
    let U := disjointUnionCombMap M₁ M₂
    U.IsPlanarMap ∧
    Nonempty (M₁.toSimpleGraph →g U.toSimpleGraph) ∧
    Nonempty (M₂.toSimpleGraph →g U.toSimpleGraph) := by
  intro U
  have hφ_eq : U.φ = Equiv.sumCongr M₁.φ M₂.φ := by
    ext x
    have hinv : U.σ⁻¹ = Equiv.sumCongr M₁.σ⁻¹ M₂.σ⁻¹ :=
      (eq_inv_of_mul_eq_one_right (by ext z; cases z <;> simp [U, disjointUnionCombMap])).symm
    change U.σ⁻¹ (U.α x) = Equiv.sumCongr M₁.φ M₂.φ x
    rw [hinv]; cases x <;> rfl
  have hV : U.numVertices = M₁.numVertices + M₂.numVertices := numOrbits_sumCongr M₁.σ M₂.σ
  have hE : U.numEdges = M₁.numEdges + M₂.numEdges := numOrbits_sumCongr M₁.α M₂.α
  have hF : U.numFaces = M₁.numFaces + M₂.numFaces := by
    unfold CombMap.numFaces; rw [hφ_eq]; exact numOrbits_sumCongr M₁.φ M₂.φ
  have hcomp_lift₁ : ∀ a₁ a₂ : D₁, M₁.compRel a₁ a₂ → U.compRel (Sum.inl a₁) (Sum.inl a₂) := fun _ _ h => by
    induction h with
    | rel u _ huv => rcases huv with rfl | rfl; exact U.compRel_σ (Sum.inl u); exact U.compRel_α (Sum.inl u)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hcomp_lift₂ : ∀ b₁ b₂ : D₂, M₂.compRel b₁ b₂ → U.compRel (Sum.inr b₁) (Sum.inr b₂) := fun _ _ h => by
    induction h with
    | rel u _ huv => rcases huv with rfl | rfl; exact U.compRel_σ (Sum.inr u); exact U.compRel_α (Sum.inr u)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hcomp_proj : ∀ x y : D₁ ⊕ D₂, U.compRel x y →
      Sum.elim (fun a => Sum.inl (M₁.compOf a)) (fun b => Sum.inr (M₂.compOf b)) x =
      Sum.elim (fun a => Sum.inl (M₁.compOf a)) (fun b => Sum.inr (M₂.compOf b)) y := fun x y h => by
    induction h with
    | rel u _ huv =>
      rcases huv with rfl | rfl
      · cases u with
        | inl a => exact congrArg Sum.inl (M₁.compOf_σ a).symm
        | inr b => exact congrArg Sum.inr (M₂.compOf_σ b).symm
      · cases u with
        | inl a => exact congrArg Sum.inl (M₁.compOf_α a).symm
        | inr b => exact congrArg Sum.inr (M₂.compOf_α b).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hC : U.numComps = M₁.numComps + M₂.numComps := by
    have hcard : Fintype.card U.Comp = Fintype.card (M₁.Comp ⊕ M₂.Comp) :=
      Fintype.card_congr
        { toFun := Quotient.lift (Sum.elim (fun a => Sum.inl (M₁.compOf a)) (fun b => Sum.inr (M₂.compOf b))) hcomp_proj
          invFun := Sum.elim
            (Quotient.lift (fun a => U.compOf (Sum.inl a)) fun _ _ h => U.compOf_eq_iff.mpr (hcomp_lift₁ _ _ h))
            (Quotient.lift (fun b => U.compOf (Sum.inr b)) fun _ _ h => U.compOf_eq_iff.mpr (hcomp_lift₂ _ _ h))
          left_inv := fun c => by obtain ⟨x, rfl⟩ := U.compOf_surjective c; cases x <;> rfl
          right_inv := fun s => by
            cases s with
            | inl c => obtain ⟨a, rfl⟩ := M₁.compOf_surjective c; rfl
            | inr c => obtain ⟨b, rfl⟩ := M₂.compOf_surjective c; rfl }
    simpa [CombMap.numComps, Fintype.card_sum] using hcard
  have hP : U.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar at hP₁ hP₂ ⊢
    rw [hV, hE, hF, hC]; omega
  have hpow : ∀ (n : ℕ), (∀ a : D₁, (U.σ ^ n) (Sum.inl a) = Sum.inl ((M₁.σ ^ n) a)) ∧
      (∀ b : D₂, (U.σ ^ n) (Sum.inr b) = Sum.inr ((M₂.σ ^ n) b)) := fun n => by
    induction n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ n ih =>
      refine ⟨fun a => ?_, fun b => ?_⟩
      · rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]; rfl
      · rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.2]; rfl
  have hsc₁ : ∀ a₁ a₂ : D₁, U.σ.SameCycle (Sum.inl a₁) (Sum.inl a₂) ↔ M₁.σ.SameCycle a₁ a₂ := fun a₁ a₂ => by
    simp only [sameCycle_iff_exists_nat_pow, (hpow _).1, Sum.inl.injEq]
  have hsc₂ : ∀ b₁ b₂ : D₂, U.σ.SameCycle (Sum.inr b₁) (Sum.inr b₂) ↔ M₂.σ.SameCycle b₁ b₂ := fun b₁ b₂ => by
    simp only [sameCycle_iff_exists_nat_pow, (hpow _).2, Sum.inr.injEq]
  let f₁ : M₁.Vertex → U.Vertex :=
    Quotient.lift (fun a => U.vertOf (Sum.inl a)) fun _ _ h => orbitOf_eq_iff.mpr ((hsc₁ _ _).mpr h)
  have hf₁_inj : Function.Injective f₁ := fun u v h => by
    obtain ⟨a₁, rfl⟩ := orbitOf_surjective M₁.σ u; obtain ⟨a₂, rfl⟩ := orbitOf_surjective M₁.σ v
    exact orbitOf_eq_iff.mpr ((hsc₁ a₁ a₂).mp (orbitOf_eq_iff.mp h))
  let f₂ : M₂.Vertex → U.Vertex :=
    Quotient.lift (fun b => U.vertOf (Sum.inr b)) fun _ _ h => orbitOf_eq_iff.mpr ((hsc₂ _ _).mpr h)
  have hf₂_inj : Function.Injective f₂ := fun u v h => by
    obtain ⟨b₁, rfl⟩ := orbitOf_surjective M₂.σ u; obtain ⟨b₂, rfl⟩ := orbitOf_surjective M₂.σ v
    exact orbitOf_eq_iff.mpr ((hsc₂ b₁ b₂).mp (orbitOf_eq_iff.mp h))
  refine ⟨hP,
    ⟨⟨f₁, fun {u v} ⟨hne, d, hu, hv⟩ =>
      ⟨fun h => hne (hf₁_inj h), Sum.inl d, by rw [← hu]; rfl, by rw [← hv]; rfl⟩⟩⟩,
    ⟨⟨f₂, fun {u v} ⟨hne, d, hu, hv⟩ =>
      ⟨fun h => hne (hf₂_inj h), Sum.inr d, by rw [← hu]; rfl, by rw [← hv]; rfl⟩⟩⟩⟩

/-- **HEADLINE COROLLARY 1.1(a) — Global Zero-4CT Planar `H_{7,3}` Homomorphism Theorem:**
EVERY finite planar combinatorial map `M` (empty or nonempty, disconnected or connected, simple
or non-simple, arbitrary universe, **ZERO Four-Color Theorem**) admits a graph homomorphism
`M.toSimpleGraph →g ThreeFoldSevenBipartite`! -/
theorem planar_threeFoldSevenBipartite_hom {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) :
    Nonempty (M.toSimpleGraph →g ThreeFoldSevenBipartite) := by
  obtain ⟨hP_tri, h02, h24, h40⟩ := triangleCombMap_props
  obtain ⟨hP_U, ⟨ι₁⟩, ⟨ι₂⟩⟩ := disjointUnionCombMap_props M triangleCombMap hP hP_tri
  obtain ⟨φ, _, _, _⟩ := planar_precoloredTriangle_extension_H73 (disjointUnionCombMap M triangleCombMap) hP_U
    (ι₂ (triangleCombMap.vertOf 0)) (ι₂ (triangleCombMap.vertOf 2)) (ι₂ (triangleCombMap.vertOf 4))
    (baseH73 0) (baseH73 1) (baseH73 2)
    (ι₂.map_rel' h02) (ι₂.map_rel' h24) (ι₂.map_rel' h40)
    (baseH73_adj (by decide)) (baseH73_adj (by decide)) (baseH73_adj (by decide))
  exact ⟨φ.comp ι₁⟩

/-- **HEADLINE COROLLARY 1.1(b) — Global Zero-4CT Planar Bipartite Cover Fraction `γ_bip ≥ 3 / 7`:**
EVERY finite planar combinatorial map `M` (ZERO 4CT!) satisfies:
1. `HasBipartiteCoverProb M.toSimpleGraph (3 / 7 : ℝ)` (`γ_bip ≥ 3 / 7 > 5 / 12`),
2. `3 * M.numVertices ≤ 7 * maxBipartiteInduced M.toSimpleGraph`,
3. Weighted bipartite bound: `∀ w : M.Vertex → ℝ, ∃ S, IsBipartiteSubset M.toSimpleGraph S ∧ 3 * ∑ v, w v ≤ 7 * ∑ v ∈ S, w v`. -/
theorem planar_bipartite_fraction_ge_three_sevenths {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) :
    HasBipartiteCoverProb M.toSimpleGraph (3 / 7 : ℝ) ∧
    3 * M.numVertices ≤ 7 * maxBipartiteInduced M.toSimpleGraph ∧
    (∀ w : M.Vertex → ℝ, ∃ S : Finset M.Vertex,
      IsBipartiteSubset M.toSimpleGraph S ∧ 3 * ∑ v : M.Vertex, w v ≤ 7 * ∑ v ∈ S, w v) := by
  obtain ⟨φ⟩ := planar_threeFoldSevenBipartite_hom M hP
  exact ⟨threeFoldSevenBipartite_bipartite_cover_three_sevenths φ,
    threeFoldSevenBipartite_maxBipartite_ge φ,
    threeFoldSevenBipartite_weighted_bipartite_ge φ⟩

/-- **HEADLINE COROLLARY 1.1(c) — Global Zero-4CT Planar Arbitrary-Digon `ES-QK` Breakthrough (`v_QK ≤ 4 / 7`, `7 * q₂ ≤ 4 * |V|`):**
For EVERY finite digraph `G : Coverage.Digraph M.Vertex` (**arbitrary digons, unbounded `Δ⁻`,
ZERO core caps, ZERO Four-Color Theorem!**) whose underlying graph embeds into a finite planar
`CombMap M`:
1. `HasBipartiteCoverProb (undirSimpleGraph (covToHR G)) (3 / 7 : ℝ)`,
2. `3 * Fintype.card M.Vertex ≤ 7 * maxBipartiteInduced (undirSimpleGraph (covToHR G))`,
3. `HasKPCoverProb (covToHR G) Finset.univ (3 / 7 : ℝ)`,
4. `G.HasCovGe (3 / 7 : ℝ)` and `(3 / 7 : ℝ) ≤ G.gammaCov`,
5. Whenever `G` is sink-free:
   - `HasQKLoadLe (covToHR G) (4 / 7 : ℝ)`,
   - `7 * G.q2 ≤ 4 * Fintype.card M.Vertex`,
   - Weighted 2-QK bound: `∀ w ≥ 0, ∃ Q, (covToHR G).IsQuasiKernel 2 Q ∧ 7 * ∑ v ∈ Q, w v ≤ 4 * ∑ v, w v`,
   - `DPCG.vQK (covToDPCG G) 2 ≤ 4 / 7` (unconditionally beating `7 / 12` AND all conditional core caps!). -/
theorem planar_sinkFree_qk_le_four_sevenths {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) :
    HasBipartiteCoverProb (undirSimpleGraph (covToHR G)) (3 / 7 : ℝ) ∧
    3 * Fintype.card M.Vertex ≤ 7 * maxBipartiteInduced (undirSimpleGraph (covToHR G)) ∧
    HasKPCoverProb (covToHR G) Finset.univ (3 / 7 : ℝ) ∧
    G.HasCovGe (3 / 7 : ℝ) ∧
    (3 / 7 : ℝ) ≤ G.gammaCov ∧
    (G.SinkFree →
      HasQKLoadLe (covToHR G) (4 / 7 : ℝ) ∧
      7 * G.q2 ≤ 4 * Fintype.card M.Vertex ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
          7 * ∑ v ∈ Q, w v ≤ 4 * ∑ v : M.Vertex, w v) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
        [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
        DPCG.vQK (covToDPCG G) 2 ≤ 4 / 7)) := by
  obtain ⟨φM⟩ := planar_threeFoldSevenBipartite_hom M hP
  let φ : undirSimpleGraph (covToHR G) →g ThreeFoldSevenBipartite :=
    ⟨φM, fun {u v} huv => φM.map_rel' (huv.elim (hsub u v) (fun h => (hsub v u h).symm))⟩
  obtain ⟨hbip, hmax, hkp, hcov, hsf_fn⟩ := threeFoldSevenBipartite_es_qk_four_sevenths (covToHR G) φ
  obtain ⟨hcovGe, hgamma⟩ := hcov
  refine ⟨hbip, hmax, hkp, hcovGe, hgamma, fun hsf => ?_⟩
  have hsf_hr : (covToHR G).IsSinkFree := hsf
  obtain ⟨hload, hq2, hw, hdpcg⟩ := hsf_fn hsf_hr
  refine ⟨hload, hq2, hw, ?_⟩
  intro _ _ _ _
  exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload

end PlanarPrecoloredTriangleH73

/-! ## Section 4: Theorem 1.2 — Sharp Arithmetic Optimality of `(a, b) = (7, 3)` -/

section SharpOptimalitySevenThree

/-- A valid `b`-fold `a`-bipartite shade set (`H_{a,b}` vertex): `b` shades from `Fin a × Bool`
with pairwise distinct color projections (`Prod.fst`). -/
def IsValidHabShadeSet (a b : ℕ) (s : Finset (Fin a × Bool)) : Prop :=
  s.card = b ∧ (s.image Prod.fst).card = b

instance (a b : ℕ) (s : Finset (Fin a × Bool)) : Decidable (IsValidHabShadeSet a b s) := by
  unfold IsValidHabShadeSet; infer_instance

/-- **Theorem 1.2 (Part 1 — Exact Leaf-Survival Wall `a ≥ b + ⌊3b / 2⌋`):**
For ALL integers `1 ≤ b ≤ a`, unconditional leaf survival in `H_{a,b}` against `3` external
neighbor groups holds **if and only if** `b + 3 * b / 2 ≤ a`! -/
theorem hab_leaf_survival_iff_ge {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (∀ g₁ g₂ g₃ : Finset (Fin a × Bool),
      IsValidHabShadeSet a b g₁ → IsValidHabShadeSet a b g₂ → IsValidHabShadeSet a b g₃ →
      ∃ s : Finset (Fin a × Bool), IsValidHabShadeSet a b s ∧ Disjoint s (g₁ ∪ g₂ ∪ g₃)) ↔
    b + 3 * b / 2 ≤ a := by
  constructor
  · intro hsurv
    by_contra hlt
    push Not at hlt
    let k : ℕ := min a (3 * b / 2)
    have hbk : b ≤ k := le_min hba (by omega)
    have hka : k ≤ a := min_le_left _ _
    have hk3b : k ≤ 3 * b / 2 := min_le_right _ _
    let r : ℕ := k - b
    have h2r : 2 * r ≤ b := by omega
    -- Construct 3 valid `b`-shade sets whose union saturates BOTH shades of every color `c < k`!
    let mkShade (f : ℕ → Bool) (S : Finset ℕ) (hS : ∀ n ∈ S, n < a) : Finset (Fin a × Bool) :=
      S.attach.image fun n => (⟨n.1, hS n.1 n.2⟩, f n.1)
    have hmk_valid : ∀ (f : ℕ → Bool) (S : Finset ℕ) (hS : ∀ n ∈ S, n < a),
        S.card = b → IsValidHabShadeSet a b (mkShade f S hS) := by
      intro f S hS hcard
      have hinj1 : Function.Injective (fun n : S => ((⟨n.1, hS n.1 n.2⟩ : Fin a), f n.1)) :=
        fun x y h => Subtype.ext (congrArg Fin.val (Prod.mk.inj h).1)
      have hinj2 : Function.Injective (fun n : S => (⟨n.1, hS n.1 n.2⟩ : Fin a)) :=
        fun x y h => Subtype.ext (congrArg Fin.val h)
      refine ⟨?_, ?_⟩
      · dsimp only [mkShade]
        rw [Finset.card_image_of_injective _ hinj1, Finset.card_attach, hcard]
      · dsimp only [mkShade]
        rw [Finset.image_image]
        change (S.attach.image fun n : S => (⟨n.1, hS n.1 n.2⟩ : Fin a)).card = b
        rw [Finset.card_image_of_injective _ hinj2, Finset.card_attach, hcard]
    let S₁ : Finset ℕ := Finset.range b
    let S₂ : Finset ℕ := Finset.range (b - r) ∪ Finset.Ico b (b + r)
    let S₃ : Finset ℕ := Finset.range (b - 2 * r) ∪ Finset.Ico (b - r) (b + r)
    have hS₁_lt : ∀ n ∈ S₁, n < a := fun n hn => by
      have := Finset.mem_range.mp hn; omega
    have hS₂_lt : ∀ n ∈ S₂, n < a := fun n hn => by
      rcases Finset.mem_union.mp hn with h1 | h2
      · have := Finset.mem_range.mp h1; omega
      · have := Finset.mem_Ico.mp h2; omega
    have hS₃_lt : ∀ n ∈ S₃, n < a := fun n hn => by
      rcases Finset.mem_union.mp hn with h1 | h2
      · have := Finset.mem_range.mp h1; omega
      · have := Finset.mem_Ico.mp h2; omega
    have hS₁_card : S₁.card = b := Finset.card_range b
    have hS₂_card : S₂.card = b := by
      have hd : Disjoint (Finset.range (b - r)) (Finset.Ico b (b + r)) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by
          have := Finset.mem_range.mp h1; have := Finset.mem_Ico.mp h2; omega
      rw [Finset.card_union_of_disjoint hd, Finset.card_range, Nat.card_Ico]; omega
    have hS₃_card : S₃.card = b := by
      have hd : Disjoint (Finset.range (b - 2 * r)) (Finset.Ico (b - r) (b + r)) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by
          have := Finset.mem_range.mp h1; have := Finset.mem_Ico.mp h2; omega
      rw [Finset.card_union_of_disjoint hd, Finset.card_range, Nat.card_Ico]; omega
    let g₁ := mkShade (fun _ => false) S₁ hS₁_lt
    let g₂ := mkShade (fun n => decide (n < b - r)) S₂ hS₂_lt
    let g₃ := mkShade (fun n => decide (b - r ≤ n)) S₃ hS₃_lt
    obtain ⟨s, hs_val, hs_disj⟩ := hsurv g₁ g₂ g₃
      (hmk_valid (fun _ => false) S₁ hS₁_lt hS₁_card)
      (hmk_valid (fun n => decide (n < b - r)) S₂ hS₂_lt hS₂_card)
      (hmk_valid (fun n => decide (b - r ≤ n)) S₃ hS₃_lt hS₃_card)
    have hsat : ∀ (c : Fin a), c.1 < k → (c, false) ∈ g₁ ∪ g₂ ∪ g₃ ∧ (c, true) ∈ g₁ ∪ g₂ ∪ g₃ := by
      intro c hc
      have hmk_mem : ∀ (f : ℕ → Bool) (S : Finset ℕ) (hS : ∀ n ∈ S, n < a) (hmem : c.1 ∈ S),
          (c, f c.1) ∈ mkShade f S hS := fun f S hS hmem =>
        Finset.mem_image.mpr ⟨⟨c.1, hmem⟩, Finset.mem_attach _ _, Prod.ext (Fin.ext rfl) rfl⟩
      by_cases h1 : c.1 < b - r
      · refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (hmk_mem (fun _ => false) S₁ hS₁_lt (Finset.mem_range.mpr (by omega)))),
          Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
        have h := hmk_mem (fun n => decide (n < b - r)) S₂ hS₂_lt
          (Finset.mem_union_left _ (Finset.mem_range.mpr h1))
        rw [decide_eq_true_eq.mpr h1] at h; exact h
      · by_cases h2 : c.1 < b
        · refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (hmk_mem (fun _ => false) S₁ hS₁_lt (Finset.mem_range.mpr h2))),
            Finset.mem_union_right _ ?_⟩
          have h := hmk_mem (fun n => decide (b - r ≤ n)) S₃ hS₃_lt
            (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
          rw [decide_eq_true_eq.mpr (by omega : b - r ≤ c.1)] at h; exact h
        · refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ ?_),
            Finset.mem_union_right _ ?_⟩
          · have h := hmk_mem (fun n => decide (n < b - r)) S₂ hS₂_lt
              (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
            rw [decide_eq_false h1] at h; exact h
          · have h := hmk_mem (fun n => decide (b - r ≤ n)) S₃ hS₃_lt
              (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
            rw [decide_eq_true_eq.mpr (by omega : b - r ≤ c.1)] at h; exact h
    have hsub : s.image Prod.fst ⊆ Finset.univ.filter fun c : Fin a => k ≤ c.1 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨c', sh⟩, hmem, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt_k
      dsimp only at hlt_k
      have hboth := hsat c' (by omega)
      cases sh with
      | false => exact Finset.disjoint_left.mp hs_disj hmem hboth.1
      | true => exact Finset.disjoint_left.mp hs_disj hmem hboth.2
    have hcard_ge : (Finset.univ.filter fun c : Fin a => k ≤ c.1).card = a - k := by
      have hbij : (Finset.univ.filter fun c : Fin a => k ≤ c.1) =
          (Finset.Ico k a).attach.image fun n => (⟨n.1, (Finset.mem_Ico.mp n.2).2⟩ : Fin a) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun hkc => ⟨c.1, ⟨hkc, c.2⟩, Fin.ext rfl⟩, fun ⟨_, ⟨hkc, _⟩, hEq⟩ => hEq ▸ hkc⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
    have hble : b ≤ a - k := by
      rw [← hs_val.2, ← hcard_ge]; exact Finset.card_le_card hsub
    dsimp only [k] at hble
    rcases le_or_gt a (3 * b / 2) with hle | hgt
    · rw [min_eq_left hle] at hble; omega
    · rw [min_eq_right (le_of_lt hgt)] at hble; omega
  · intro hge g₁ g₂ g₃ hg₁ hg₂ hg₃
    let U : Finset (Fin a × Bool) := g₁ ∪ g₂ ∪ g₃
    have hU_le : U.card ≤ 3 * b := by
      have h1 := Finset.card_union_le (g₁ ∪ g₂) g₃
      have h2 := Finset.card_union_le g₁ g₂
      have := hg₁.1; have := hg₂.1; have := hg₃.1
      dsimp only [U]; omega
    let Full : Finset (Fin a) := Finset.univ.filter fun c => (c, false) ∈ U ∧ (c, true) ∈ U
    have hFull2 : 2 * Full.card ≤ U.card := by
      let A0 := Full.image fun c => (c, false)
      let A1 := Full.image fun c => (c, true)
      have hd : Disjoint A0 A1 := Finset.disjoint_left.mpr fun p h0 h1 => by
        rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩
        exact Bool.noConfusion (Prod.mk.inj hEq).2
      have hsub : A0 ∪ A1 ⊆ U := Finset.union_subset
        (fun p hp => by rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩; exact (Finset.mem_filter.mp hc).2.1)
        (fun p hp => by rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩; exact (Finset.mem_filter.mp hc).2.2)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hle
      omega
    have hrem : b ≤ (Finset.univ \ Full).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hrem
    let pick (c : Fin a) : Bool := if (c, false) ∈ U then true else false
    let s : Finset (Fin a × Bool) := C.image fun c => (c, pick c)
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · dsimp only [s]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hC_card]
    · have himg : s.image Prod.fst = C := by
        ext c; simp only [s, Finset.mem_image]
        exact ⟨fun ⟨_, ⟨x, hx, h1⟩, h2⟩ => by subst h1; exact h2 ▸ hx,
          fun hc => ⟨(c, pick c), ⟨c, hc, rfl⟩, rfl⟩⟩
      rw [himg, hC_card]
    · refine Finset.disjoint_left.mpr fun p hps hpU => ?_
      rcases Finset.mem_image.mp hps with ⟨c, hcC, rfl⟩
      have hnotF : c ∉ Full := (Finset.mem_sdiff.mp (hC_sub hcC)).2
      dsimp only [pick] at hpU
      split_ifs at hpU with hf
      · exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hpU⟩)
      · exact hf hpU

/-- **Theorem 1.2 (Part 2 — `(a, b) = (2, 1)` Fails Star 1):**
At `(a, b) = (2, 1)` (Four-Color Theorem), two external neighbor groups on center `v` leave only
two free shades `{(0, true), (1, true)}`, and two Type-A leaves each with `3` external neighbor
groups forbid both remaining shades, leaving ZERO valid center choices! -/
theorem hab_two_one_fails_star1 :
    ∃ (gv₁ gv₂ g₁₁ g₁₂ g₁₃ g₂₁ g₂₂ g₂₃ : Finset (Fin 2 × Bool)),
      IsValidHabShadeSet 2 1 gv₁ ∧ IsValidHabShadeSet 2 1 gv₂ ∧
      IsValidHabShadeSet 2 1 g₁₁ ∧ IsValidHabShadeSet 2 1 g₁₂ ∧ IsValidHabShadeSet 2 1 g₁₃ ∧
      IsValidHabShadeSet 2 1 g₂₁ ∧ IsValidHabShadeSet 2 1 g₂₂ ∧ IsValidHabShadeSet 2 1 g₂₃ ∧
      ∀ sv : Finset (Fin 2 × Bool), IsValidHabShadeSet 2 1 sv → Disjoint sv (gv₁ ∪ gv₂) →
        ¬ ((∃ s₁, IsValidHabShadeSet 2 1 s₁ ∧ Disjoint s₁ (sv ∪ g₁₁ ∪ g₁₂ ∪ g₁₃)) ∧
           (∃ s₂, IsValidHabShadeSet 2 1 s₂ ∧ Disjoint s₂ (sv ∪ g₂₁ ∪ g₂₂ ∪ g₂₃))) := by
  refine ⟨{(0, false)}, {(1, false)},
    {(0, false)}, {(1, false)}, {(1, true)},
    {(0, false)}, {(0, true)}, {(1, false)},
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide +kernel

/-- **Theorem 1.2 (Part 3 — Unique Global Optimality of `(a, b) = (7, 3)` for All `b ≥ 2`):**
Among ALL `b`-fold `a`-bipartite vacated-disk colorings with `b ≥ 2` satisfying the leaf-survival
wall `a ≥ b + ⌊3b / 2⌋`, the bipartite cover ratio satisfies `b / a ≤ 3 / 7` with **UNIQUE**
equality at `(a, b) = (7, 3)`! -/
theorem hab_optimal_ratio_three_sevenths {a b : ℕ} (hb : 2 ≤ b) (hwall : b + 3 * b / 2 ≤ a) :
    7 * b ≤ 3 * a ∧
    (7 * b = 3 * a ↔ a = 7 ∧ b = 3) ∧
    ((b : ℚ) / (a : ℚ) ≤ 3 / 7 ∧ ((b : ℚ) / (a : ℚ) = 3 / 7 ↔ a = 7 ∧ b = 3)) := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have h1 : 7 * b ≤ 3 * a := by omega
  have h2 : 7 * b = 3 * a ↔ a = 7 ∧ b = 3 := by omega
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℚ) < 7)]
    exact_mod_cast (show b * 7 ≤ 3 * a by omega)
  · rw [div_eq_div_iff ha_pos.ne' (by norm_num : (7 : ℚ) ≠ 0)]
    constructor
    · intro hq
      have hn : b * 7 = 3 * a := by exact_mod_cast hq
      exact h2.mp (by omega)
    · rintro ⟨rfl, rfl⟩; norm_num

end SharpOptimalitySevenThree

/-! ## Section 5: Theorem 1.3 — Zero-Kill Local Law `K_{7,3}(π)`, Engine #51 High-Girth Bridges & Certified Refutations -/

section LocalLawAndHighGirthBridges

variable {V : Type*}

/-- Color-projection 3-set `C(v) = fst(φ(v)) ⊆ Fin 7` of an `H_{7,3}` coloring. -/
def h73ColorSet (φ : V → H73Vertex) (v : V) : Finset (Fin 7) :=
  (φ v).1.image Prod.fst

/-- Local in-neighborhood color palette `S_v = C(v) ∪ ⋃_{u ∈ N⁻_{D[T]}(v)} C(u) ⊆ Fin 7`. -/
noncomputable def h73LocalPalette (D : HoleRotation.Digraph V) (T : Finset V)
    (φ : V → H73Vertex) (v : V) : Finset (Fin 7) :=
  h73ColorSet φ v ∪ (D.inNbrsOn T v).biUnion (h73ColorSet φ)

/-- Permutation rank `rank₇(π, c) = (π⁻¹ c).val ∈ {0..6}`. -/
def rank7 (π : Equiv.Perm (Fin 7)) (c : Fin 7) : ℕ :=
  (π.symm c).val

lemma rank7_inj (π : Equiv.Perm (Fin 7)) {a b : Fin 7} (h : rank7 π a = rank7 π b) : a = b :=
  π.symm.injective (Fin.ext h)

/-- **Zero-Kill Local Survival Set `K_{7,3}(π)`:**
`v ∈ T` survives iff the minimum-rank color of its local palette `S_v` belongs to `C(v)`. -/
noncomputable def k73LocalSet (D : HoleRotation.Digraph V) (T : Finset V)
    (φ : V → H73Vertex) (π : Equiv.Perm (Fin 7)) : Finset V :=
  T.filter fun v => ∃ c ∈ h73ColorSet φ v, ∀ c' ∈ h73LocalPalette D T φ v, rank7 π c ≤ rank7 π c'

/-- Minimum rank `t_v = min_{c ∈ S_v} rank₇(π, c)` on the local palette `S_v`. -/
noncomputable def k73MinRank (D : HoleRotation.Digraph V) (T : Finset V)
    (φ : V → H73Vertex) (π : Equiv.Perm (Fin 7)) (v : V) : ℕ :=
  have hne : (h73LocalPalette D T φ v).Nonempty :=
    (Finset.card_pos.mp (by rw [h73ColorSet, (φ v).2.2]; decide)).mono Finset.subset_union_left
  ((h73LocalPalette D T φ v).image (rank7 π)).min' (hne.image _)

lemma k73MinRank_lt_seven (D : HoleRotation.Digraph V) (T : Finset V)
    (φ : V → H73Vertex) (π : Equiv.Perm (Fin 7)) (v : V) :
    k73MinRank D T φ π v < 7 := by
  unfold k73MinRank
  have hne : (h73LocalPalette D T φ v).Nonempty :=
    (Finset.card_pos.mp (by rw [h73ColorSet, (φ v).2.2]; decide)).mono Finset.subset_union_left
  rcases Finset.mem_image.mp (Finset.min'_mem ((h73LocalPalette D T φ v).image (rank7 π)) (hne.image _)) with ⟨c, _, hc⟩
  rw [← hc]; exact (π.symm c).isLt

/-- **Theorem 1.3 (Part 1a — Zero Predecessor Kills & Level Monotonicity):**
For EVERY `u, v ∈ K_{7,3}(π)` with `u → v`, the local threshold satisfies `t_v ≤ t_u`, and every
vertex at level `t_v = t` carries color `π t` (hence lies in the bipartite class `B_{π t}`)! -/
theorem k73LocalSet_zero_kills (D : HoleRotation.Digraph V) (T : Finset V)
    (φ : V → H73Vertex) (π : Equiv.Perm (Fin 7)) :
    (∀ u ∈ k73LocalSet D T φ π, ∀ v ∈ k73LocalSet D T φ π, D.adj u v →
      k73MinRank D T φ π v ≤ k73MinRank D T φ π u) ∧
    (∀ v ∈ k73LocalSet D T φ π,
      v ∈ h73BipartiteClass T φ (π ⟨k73MinRank D T φ π v, k73MinRank_lt_seven D T φ π v⟩)) := by
  have hmin_eq : ∀ v ∈ k73LocalSet D T φ π,
      ∃ c ∈ h73ColorSet φ v, rank7 π c = k73MinRank D T φ π v ∧
        ∀ c' ∈ h73LocalPalette D T φ v, rank7 π c ≤ rank7 π c' := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨c, hcC, hcmin⟩
    refine ⟨c, hcC, ?_, hcmin⟩
    apply le_antisymm
    · refine Finset.le_min' _ _ _ fun r hr => ?_
      rcases Finset.mem_image.mp hr with ⟨c', hc'S, rfl⟩
      exact hcmin c' hc'S
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.subset_union_left hcC))
  constructor
  · intro u hu v hv huv
    obtain ⟨cu, hcuC, hcu_eq, _⟩ := hmin_eq u hu
    obtain ⟨cv, _, hcv_eq, hcv_min⟩ := hmin_eq v hv
    have huT : u ∈ T := (Finset.mem_filter.mp hu).1
    have hcu_Sv : cu ∈ h73LocalPalette D T φ v :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huT, huv⟩, hcuC⟩)
    rw [← hcv_eq, ← hcu_eq]
    exact hcv_min cu hcu_Sv
  · intro v hv
    obtain ⟨c, hcC, hcrk, _⟩ := hmin_eq v hv
    have hc_eq : c = π ⟨k73MinRank D T φ π v, k73MinRank_lt_seven D T φ π v⟩ := by
      have hsym : π.symm c = ⟨k73MinRank D T φ π v, k73MinRank_lt_seven D T φ π v⟩ := Fin.ext hcrk
      rw [← hsym, Equiv.apply_symm_apply]
    exact (mem_h73BipartiteClass_iff T φ _ v).mpr ⟨(Finset.mem_filter.mp hv).1, hc_eq ▸ hcC⟩

/-- **Theorem 1.3 (Part 1b — Unconditional Hereditary Kernel-Perfection of `K_{7,3}(π)`):**
For ANY finite digraph `D` (arbitrary digons!), subset `T`, proper `H_{7,3}` coloring `φ` on `T`,
and permutation `π : Equiv.Perm (Fin 7)`, `k73LocalSet D T φ π` is hereditarily kernel-perfect! -/
theorem isKernelPerfect_k73LocalSet [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (φ : V → H73Vertex)
    (hprop : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (φ u).1 (φ v).1)
    (π : Equiv.Perm (Fin 7)) :
    D.IsKernelPerfect (k73LocalSet D T φ π) := by
  let K := k73LocalSet D T φ π
  have hzk := k73LocalSet_zero_kills D T φ π
  have hshade_ind : ∀ (c : Fin 7) (b : Bool), D.IsIndep (T.filter fun v => (c, b) ∈ (φ v).1) :=
    fun c b u hu v hv hadj => Finset.disjoint_left.mp
      (hprop u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hB_kp : ∀ c : Fin 7, D.IsKernelPerfect (h73BipartiteClass T φ c) := fun c => by
    have hEq : h73BipartiteClass T φ c =
        (T.filter fun v => (c, false) ∈ (φ v).1) ∪ (T.filter fun v => (c, true) ∈ (φ v).1) := by
      ext v; simp only [h73BipartiteClass, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hEq]
    exact TotalBipartite.isKernelPerfect_of_bipartite D (hshade_ind c false) (hshade_ind c true)
  have hind : ∀ m : ℕ, D.IsKernelPerfect (K.filter fun v => k73MinRank D T φ π v < m) := by
    intro m
    induction m with
    | zero =>
      have hemp : K.filter (fun v => k73MinRank D T φ π v < 0) = ∅ := by ext v; simp
      rw [hemp]
      intro U hU; rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    | succ m ih =>
      let A := K.filter fun v => k73MinRank D T φ π v < m
      let B := K.filter fun v => k73MinRank D T φ π v = m
      have hunion : K.filter (fun v => k73MinRank D T φ π v < m + 1) = A ∪ B := by
        ext v; simp only [A, B, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hvK, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inl ⟨hvK, h⟩
          · exact Or.inr ⟨hvK, h⟩
        · rintro (⟨hvK, hlt⟩ | ⟨hvK, rfl⟩)
          · exact ⟨hvK, Nat.lt_succ_of_lt hlt⟩
          · exact ⟨hvK, Nat.lt_succ_self _⟩
      rw [hunion]
      have hB_kp' : D.IsKernelPerfect B := by
        by_cases hm7 : m < 7
        · have hsub : B ⊆ h73BipartiteClass T φ (π ⟨m, hm7⟩) := fun v hv => by
            rcases Finset.mem_filter.mp hv with ⟨hvK, hvm⟩
            have hmem := hzk.2 v hvK
            have hfin : (⟨k73MinRank D T φ π v, k73MinRank_lt_seven D T φ π v⟩ : Fin 7) = ⟨m, hm7⟩ := Fin.ext hvm
            rwa [hfin] at hmem
          exact fun U hU => hB_kp (π ⟨m, hm7⟩) U (hU.trans hsub)
        · have hemp : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
            have := k73MinRank_lt_seven D T φ π v
            have := (Finset.mem_filter.mp hv).2; omega
          rw [hemp]
          intro U hU; rw [Finset.subset_empty.mp hU]
          exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
      exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D ih hB_kp' fun u hu v hv huv => by
        have hle := hzk.1 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
        have hlt := (Finset.mem_filter.mp hu).2
        have heq := (Finset.mem_filter.mp hv).2
        omega
  have hall : K.filter (fun v => k73MinRank D T φ π v < 7) = K :=
    Finset.filter_true_of_mem fun v _ => k73MinRank_lt_seven D T φ π v
  change D.IsKernelPerfect K; rw [← hall]; exact hind 7

private lemma card_perm_fin7 : Fintype.card (Equiv.Perm (Fin 7)) = 5040 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

private lemma card_isFirstIn7 (S : Finset (Fin 7)) {a : Fin 7} (ha : a ∈ S) :
    S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin 7) => ∀ c ∈ S, rank7 π a ≤ rank7 π c).card = 5040 := by
  let Ev (x : Fin 7) : Finset (Equiv.Perm (Fin 7)) :=
    Finset.univ.filter fun π => ∀ c ∈ S, rank7 π x ≤ rank7 π c
  have hpart : S.biUnion Ev = Finset.univ := by
    ext π; simp only [Ev, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne : (S.image (rank7 π)).Nonempty := ⟨rank7 π a, Finset.mem_image_of_mem _ ha⟩
    rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨x, hxS, hxm⟩
    exact ⟨x, hxS, fun c hc => hxm.symm ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)⟩
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin 7)) Ev := fun x hx y hy hne =>
    Finset.disjoint_left.mpr fun π h1 h2 => by
      have h1' := (Finset.mem_filter.mp h1).2 y hy
      have h2' := (Finset.mem_filter.mp h2).2 x hx
      exact hne (rank7_inj π (le_antisymm h1' h2'))
  have hsame : ∀ x ∈ S, (Ev x).card = (Ev a).card := fun x hx => by
    let sw : Equiv.Perm (Fin 7) := Equiv.swap a x
    refine Finset.card_bij (fun π _ => sw * π) (fun π hπ => ?_) (fun π₁ _ π₂ _ h => mul_left_cancel h) (fun π hπ => ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc => ?_⟩
      have hπ' := (Finset.mem_filter.mp hπ).2
      have hmul : ∀ z : Fin 7, rank7 (sw * π) z = rank7 π (sw z) := fun z => by
        unfold rank7
        change ((sw * π)⁻¹ z).val = (π⁻¹ (sw z)).val
        rw [mul_inv_rev, Equiv.Perm.mul_apply]
        simp [sw]
      rw [hmul a, hmul c]
      have hsw_a : sw a = x := Equiv.swap_apply_left a x
      rw [hsw_a]
      by_cases hca : c = a
      · subst hca; rw [Equiv.swap_apply_left]
      · by_cases hcx : c = x
        · subst hcx; rw [Equiv.swap_apply_right]; exact hπ' a ha
        · rw [Equiv.swap_apply_of_ne_of_ne hca hcx]; exact hπ' c hc
    · refine ⟨sw * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc => ?_⟩, by simp [← mul_assoc, sw, Equiv.swap_mul_self]⟩
      have hπ' := (Finset.mem_filter.mp hπ).2
      have hmul : ∀ z : Fin 7, rank7 (sw * π) z = rank7 π (sw z) := fun z => by
        unfold rank7
        change ((sw * π)⁻¹ z).val = (π⁻¹ (sw z)).val
        rw [mul_inv_rev, Equiv.Perm.mul_apply]
        simp [sw]
      rw [hmul x, hmul c, Equiv.swap_apply_right]
      by_cases hca : c = a
      · subst hca; rw [Equiv.swap_apply_left]; exact hπ' x hx
      · by_cases hcx : c = x
        · subst hcx; rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hca hcx]; exact hπ' c hc
  have hsum : ∑ x ∈ S, (Ev x).card = 5040 := by
    rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, card_perm_fin7]
  rw [Finset.sum_congr rfl hsame, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-- **Theorem 1.3 (Part 1c — Exact `S_7` Survival Law `3 / |S_v| ∈ {1, 3/4, 3/5, 1/2, 3/7}`):**
Uniform sampling of `π ∈ Equiv.Perm (Fin 7)` yields a hereditary kernel-perfect cover distribution
`HasKPCoverProbFn D T (fun v => 3 / |S_v|)` with:
- exact integer identity `|S_v| * #{π | v ∈ K_{7,3}(π)} = 3 * 5040`,
- `|S_v| ∈ {3, 4, 5, 6, 7}`,
- exact marginal `1` at `d⁻ = 0`, `≥ 1/2` at `d⁻ = 1`, and `≥ 3/7` at all `d⁻ ≥ 2`! -/
theorem hasKPCoverProbFn_k73LocalSet [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (φ : V → H73Vertex)
    (hprop : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (φ u).1 (φ v).1) :
    (∀ v ∈ T,
      3 ≤ (h73LocalPalette D T φ v).card ∧ (h73LocalPalette D T φ v).card ≤ 7 ∧
      (h73LocalPalette D T φ v).card *
        (Finset.univ.filter fun π : Equiv.Perm (Fin 7) => v ∈ k73LocalSet D T φ π).card = 3 * 5040) ∧
    HasKPCoverProbFn D T (fun v => (3 : ℝ) / ((h73LocalPalette D T φ v).card : ℝ)) ∧
    (∀ v ∈ T, D.inDegOn T v = 0 → (3 : ℝ) / ((h73LocalPalette D T φ v).card : ℝ) = 1) ∧
    (∀ v ∈ T, D.inDegOn T v ≤ 1 → (1 / 2 : ℝ) ≤ (3 : ℝ) / ((h73LocalPalette D T φ v).card : ℝ)) ∧
    (∀ v ∈ T, (3 / 7 : ℝ) ≤ (3 : ℝ) / ((h73LocalPalette D T φ v).card : ℝ)) := by
  have hcard_bounds : ∀ v ∈ T, 3 ≤ (h73LocalPalette D T φ v).card ∧ (h73LocalPalette D T φ v).card ≤ 7 := fun v _ =>
    ⟨by rw [← (φ v).2.2]; exact Finset.card_le_card Finset.subset_union_left,
     (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])⟩
  have hcount : ∀ v ∈ T,
      (h73LocalPalette D T φ v).card *
        (Finset.univ.filter fun π : Equiv.Perm (Fin 7) => v ∈ k73LocalSet D T φ π).card = 3 * 5040 := by
    intro v hvT
    let S := h73LocalPalette D T φ v
    let Ev (c : Fin 7) : Finset (Equiv.Perm (Fin 7)) :=
      Finset.univ.filter fun π => ∀ c' ∈ S, rank7 π c ≤ rank7 π c'
    have heq : Finset.univ.filter (fun π : Equiv.Perm (Fin 7) => v ∈ k73LocalSet D T φ π) =
        (h73ColorSet φ v).biUnion Ev := by
      ext π; simp only [k73LocalSet, Ev, S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and, hvT]
    have hdisj : Set.PairwiseDisjoint (↑(h73ColorSet φ v) : Set (Fin 7)) Ev := fun c₁ hc₁ c₂ hc₂ hne =>
      Finset.disjoint_left.mpr fun π h1 h2 => by
        have h1' := (Finset.mem_filter.mp h1).2 c₂ (Finset.subset_union_left hc₂)
        have h2' := (Finset.mem_filter.mp h2).2 c₁ (Finset.subset_union_left hc₁)
        exact hne (rank7_inj π (le_antisymm h1' h2'))
    rw [heq, Finset.card_biUnion hdisj, Finset.mul_sum]
    have hterm : ∀ c ∈ h73ColorSet φ v, S.card * (Ev c).card = 5040 := fun c hc =>
      card_isFirstIn7 S (Finset.subset_union_left hc)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, h73ColorSet, (φ v).2.2]
  -- Pushforward uniform distribution on `Equiv.Perm (Fin 7)` onto `KP T`!
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  have hK_mem : ∀ π : Equiv.Perm (Fin 7), k73LocalSet D T φ π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ T),
      isKernelPerfect_k73LocalSet D T φ hprop π⟩
  let μ : Finset V → ℝ := fun K =>
    ((Finset.univ.filter fun π : Equiv.Perm (Fin 7) => k73LocalSet D T φ π = K).card : ℝ) / 5040
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; positivity, fun K hK => ?_, ?_⟩
    · have hemp : Finset.univ.filter (fun π : Equiv.Perm (Fin 7) => k73LocalSet D T φ π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hEq; exact hK (hEq ▸ hK_mem π)
      simp [μ, hemp]
    · have hpart : KP.biUnion (fun K => Finset.univ.filter fun π : Equiv.Perm (Fin 7) => k73LocalSet D T φ π = K) =
          Finset.univ := by
        ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨k73LocalSet D T φ π, hK_mem π, rfl⟩
      have hd : Set.PairwiseDisjoint (↑KP : Set (Finset V))
          (fun K => Finset.univ.filter fun π : Equiv.Perm (Fin 7) => k73LocalSet D T φ π = K) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have htot : ∑ K ∈ KP, (Finset.univ.filter fun π : Equiv.Perm (Fin 7) => k73LocalSet D T φ π = K).card = 5040 := by
        rw [← Finset.card_biUnion hd, hpart, Finset.card_univ, card_perm_fin7]
      simp only [μ, ← Finset.sum_div, ← Nat.cast_sum, htot]; norm_num
  have hcov : HasKPCoverProbFn D T (fun v => (3 : ℝ) / ((h73LocalPalette D T φ v).card : ℝ)) := by
    refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
    have hpart_v : (KP.filter fun K => v ∈ K).biUnion
        (fun K => Finset.univ.filter fun π : Equiv.Perm (Fin 7) => k73LocalSet D T φ π = K) =
        Finset.univ.filter fun π : Equiv.Perm (Fin 7) => v ∈ k73LocalSet D T φ π := by
      ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨_, hvK⟩, hEq⟩ => hEq ▸ hvK, fun hv => ⟨k73LocalSet D T φ π, ⟨hK_mem π, hv⟩, rfl⟩⟩
    have hd_v : Set.PairwiseDisjoint (↑(KP.filter fun K => v ∈ K) : Set (Finset V))
        (fun K => Finset.univ.filter fun π : Equiv.Perm (Fin 7) => k73LocalSet D T φ π = K) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) =
        ((Finset.univ.filter fun π : Equiv.Perm (Fin 7) => v ∈ k73LocalSet D T φ π).card : ℝ) / 5040 := by
      rw [← Finset.sum_filter, ← Finset.sum_div]
      congr 1; exact_mod_cast (Finset.card_biUnion hd_v).symm.trans (congrArg Finset.card hpart_v)
    rw [hsum_v]
    have hspos : (0 : ℝ) < ((h73LocalPalette D T φ v).card : ℝ) := by
      exact_mod_cast (by have := (hcard_bounds v hvT).1; omega : 0 < (h73LocalPalette D T φ v).card)
    rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℝ) < 5040)]
    have hcntR : ((h73LocalPalette D T φ v).card : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin 7) => v ∈ k73LocalSet D T φ π).card : ℝ) =
        3 * 5040 := by exact_mod_cast hcount v hvT
    linarith
  refine ⟨fun v hv => ⟨(hcard_bounds v hv).1, (hcard_bounds v hv).2, hcount v hv⟩, hcov, ?_, ?_, ?_⟩
  · intro v hv hd0
    have hemp : D.inNbrsOn T v = ∅ := Finset.card_eq_zero.mp hd0
    have hS3 : (h73LocalPalette D T φ v).card = 3 := by
      simp [h73LocalPalette, hemp, h73ColorSet, (φ v).2.2]
    rw [hS3]; norm_num
  · intro v hv hd1
    have hS6 : (h73LocalPalette D T φ v).card ≤ 6 := by
      calc (h73LocalPalette D T φ v).card
          ≤ (h73ColorSet φ v).card + ((D.inNbrsOn T v).biUnion (h73ColorSet φ)).card := Finset.card_union_le _ _
        _ ≤ 3 + ∑ u ∈ D.inNbrsOn T v, (h73ColorSet φ u).card := by
              rw [h73ColorSet, (φ v).2.2]; exact Nat.add_le_add_left Finset.card_biUnion_le 3
        _ = 3 + 3 * D.inDegOn T v := by
              have h3 : ∀ u ∈ D.inNbrsOn T v, (h73ColorSet φ u).card = 3 := fun u _ => (φ u).2.2
              rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ 6 := by omega
    have hspos : (0 : ℝ) < ((h73LocalPalette D T φ v).card : ℝ) := by
      exact_mod_cast (by have := (hcard_bounds v hv).1; omega : 0 < (h73LocalPalette D T φ v).card)
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hspos]
    have : ((h73LocalPalette D T φ v).card : ℝ) ≤ 6 := by exact_mod_cast hS6
    linarith
  · intro v hv
    have hspos : (0 : ℝ) < ((h73LocalPalette D T φ v).card : ℝ) := by
      exact_mod_cast (by have := (hcard_bounds v hv).1; omega : 0 < (h73LocalPalette D T φ v).card)
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) hspos]
    have : ((h73LocalPalette D T φ v).card : ℝ) ≤ 7 := by exact_mod_cast (hcard_bounds v hv).2
    linarith

/-! ### Engine #51 (`DATG.Core.ListColoring`) High-Girth Planar Bridges & Certified `K₂` / `C₇` Refutations -/

private lemma proper_k_coloring_bipartite_cover {W : Type*} [Fintype W]
    {G : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) (col : W → Fin k)
    (hprop : ∀ u v : W, G.Adj u v → col u ≠ col v) :
    HasBipartiteCoverProb G (2 / (k : ℝ)) ∧
    2 * Fintype.card W ≤ k * maxBipartiteInduced G := by
  let pairs : Finset (Fin k × Fin k) := (Finset.univ : Finset (Fin k)).offDiag
  have hpairs_card : pairs.card = k * (k - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases k with | zero => omega | succ m => simp [Nat.mul_succ]
  have hpairs_pos : (0 : ℝ) < (pairs.card : ℝ) := by
    rw [hpairs_card]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  let pairSet (q : Fin k × Fin k) : Finset W :=
    Finset.univ.filter (fun v => col v = q.1 ∨ col v = q.2)
  have hpair_bip : ∀ q ∈ pairs, IsBipartiteSubset G (pairSet q) := fun q hq => by
    refine ⟨fun v => decide (col v = q.1), fun u hu v hv hadj heq => ?_⟩
    have hne_q : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    by_cases hu1 : col u = q.1
    · have hv1 : col v = q.1 := decide_eq_true_eq.mp (by simpa [hu1] using heq.symm)
      exact hprop u v hadj (hu1.trans hv1.symm)
    · have hv1 : col v ≠ q.1 := fun hv1 => hu1 (decide_eq_true_eq.mp (by simpa [hv1] using heq))
      exact hprop u v hadj ((hu'.resolve_left hu1).trans (hv'.resolve_left hv1).symm)
  let Bip := (Finset.univ : Finset W).powerset.filter (IsBipartiteSubset G)
  have hpair_mem : ∀ q ∈ pairs, pairSet q ∈ Bip := fun q hq =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hpair_bip q hq⟩
  let μ : Finset W → ℝ := fun S =>
    ((pairs.filter fun q => pairSet q = S).card : ℝ) / (pairs.card : ℝ)
  have hbip_cov : HasBipartiteCoverProb G (2 / (k : ℝ)) := by
    refine ⟨μ, fun S _ => by dsimp only [μ]; positivity, fun S hS => ?_, ?_, fun v => ?_⟩
    · have hemp : pairs.filter (fun q => pairSet q = S) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hq hEq; exact hS (hEq ▸ hpair_mem q hq)
      simp [μ, hemp]
    · have hpart : Bip.biUnion (fun S => pairs.filter fun q => pairSet q = S) = pairs := by
        ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨pairSet q, hpair_mem q hq, hq, rfl⟩⟩
      have hd : Set.PairwiseDisjoint (↑Bip : Set (Finset W)) (fun S => pairs.filter fun q => pairSet q = S) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun q h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have htot : ∑ S ∈ Bip, (pairs.filter fun q => pairSet q = S).card = pairs.card := by
        rw [← Finset.card_biUnion hd, hpart]
      change (∑ S ∈ Bip, ((pairs.filter fun q => pairSet q = S).card : ℝ) / (pairs.card : ℝ)) = 1
      rw [← Finset.sum_div, ← Nat.cast_sum, htot]
      exact div_self hpairs_pos.ne'
    · have hpart_v : (Bip.filter fun S => v ∈ S).biUnion (fun S => pairs.filter fun q => pairSet q = S) =
          pairs.filter fun q => v ∈ pairSet q := by
        ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, ⟨_, hvS⟩, hq, hEq⟩ => ⟨hq, hEq ▸ hvS⟩, fun ⟨hq, hvq⟩ => ⟨pairSet q, ⟨hpair_mem q hq, hvq⟩, hq, rfl⟩⟩
      have hd_v : Set.PairwiseDisjoint (↑(Bip.filter fun S => v ∈ S) : Set (Finset W))
          (fun S => pairs.filter fun q => pairSet q = S) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun q h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsum_v : ∑ S ∈ Bip, (if v ∈ S then μ S else 0) =
          ((pairs.filter fun q => v ∈ pairSet q).card : ℝ) / (pairs.card : ℝ) := by
        rw [← Finset.sum_filter, ← Finset.sum_div]
        congr 1; exact_mod_cast (Finset.card_biUnion hd_v).symm.trans (congrArg Finset.card hpart_v)
      rw [hsum_v]
      let c₀ := col v
      let A₁ := (Finset.univ.erase c₀).image fun c => (c₀, c)
      let A₂ := (Finset.univ.erase c₀).image fun c => (c, c₀)
      have hdA : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun q h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨c₂, hc₂, hEq⟩
        exact Finset.ne_of_mem_erase hc₂ (Prod.mk.inj hEq).1
      have hsubA : A₁ ∪ A₂ ⊆ pairs.filter fun q => v ∈ pairSet q := Finset.union_subset
        (fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            (Finset.ne_of_mem_erase hc).symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
        (fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            Finset.ne_of_mem_erase hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩)
      have hA1 : A₁.card = k - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hA2 : A₂.card = k - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hcnt : 2 * (k - 1) ≤ (pairs.filter fun q => v ∈ pairSet q).card := by
        have := Finset.card_le_card hsubA
        rw [Finset.card_union_of_disjoint hdA, hA1, hA2] at this; omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [div_le_div_iff₀ hk_pos hpairs_pos, hpairs_card, Nat.cast_mul]
      have hcntR : (2 * ((k - 1 : ℕ) : ℝ)) ≤ ((pairs.filter fun q => v ∈ pairSet q).card : ℝ) := by
        exact_mod_cast hcnt
      nlinarith
  refine ⟨hbip_cov, ?_⟩
  rcases hbip_cov with ⟨μ', hnn, _, hsum1, hcov⟩
  have havg : (2 / (k : ℝ)) * (Fintype.card W : ℝ) ≤ ∑ S ∈ Bip, μ' S * (S.card : ℝ) := by
    have hswap : ∑ S ∈ Bip, μ' S * (S.card : ℝ) = ∑ v : W, ∑ S ∈ Bip, if v ∈ S then μ' S else 0 := by
      have h1 : ∀ S : Finset W, μ' S * (S.card : ℝ) = ∑ v : W, if v ∈ S then μ' S else 0 := fun S => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
    rw [hswap]
    calc (2 / (k : ℝ)) * (Fintype.card W : ℝ) = ∑ _v : W, (2 / (k : ℝ)) := by simp [mul_comm]
      _ ≤ ∑ v : W, ∑ S ∈ Bip, if v ∈ S then μ' S else 0 := Finset.sum_le_sum fun v _ => hcov v
  have hmax_le : ∑ S ∈ Bip, μ' S * (S.card : ℝ) ≤ (maxBipartiteInduced G : ℝ) := by
    calc ∑ S ∈ Bip, μ' S * (S.card : ℝ)
        ≤ ∑ S ∈ Bip, μ' S * (maxBipartiteInduced G : ℝ) :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
            (by exact_mod_cast Finset.le_sup (f := Finset.card) hS) (hnn S hS)
      _ = (∑ S ∈ Bip, μ' S) * (maxBipartiteInduced G : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (maxBipartiteInduced G : ℝ) := by rw [hsum1, one_mul]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmul : (2 : ℝ) * (Fintype.card W : ℝ) ≤ (k : ℝ) * (maxBipartiteInduced G : ℝ) := by
    have h1 := havg.trans hmax_le
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos] at h1; linarith
  exact_mod_cast hmul

private lemma weighted_qk_of_hasQKLoadLe_h73 {W : Type*} [Fintype W]
    (D : HoleRotation.Digraph W) {c : ℝ} (hload : HasQKLoadLe D c)
    (w : W → ℝ) (hw : ∀ v : W, 0 ≤ w v) :
    ∃ Q : Finset W, D.IsQuasiKernel 2 Q ∧ ∑ v ∈ Q, w v ≤ c * ∑ v : W, w v := by
  rcases hload with ⟨μ, hprob, hmarg⟩
  exact BoundedTreewidth.weighted_qk_of_membership_dist D hprob hmarg w hw

private lemma hasCovGe_of_hasKPCoverProb_h73 {W : Type*} [Fintype W] [DecidableEq W]
    (G : Coverage.Digraph W) {c : ℝ} (hc1 : c ≤ 1)
    (hkp : HasKPCoverProb (covToHR G) Finset.univ c) :
    G.HasCovGe c ∧ c ≤ G.gammaCov := by
  have hcov : G.HasCovGe c := by
    intro w hw
    rcases hkp with ⟨μ, hμ_prob, hμ_cov⟩
    let D := covToHR G
    let KP : Finset (Finset W) := (Finset.univ : Finset W).powerset.filter D.IsKernelPerfect
    have hKP_ne : KP.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun U hU => ?_⟩⟩
      rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    obtain ⟨K, hK_mem, hK_max⟩ := KP.exists_max_image (fun K => ∑ v ∈ K, w v) hKP_ne
    have havg : c * (∑ v : W, w v) ≤ ∑ v ∈ K, w v := by
      have hswap : ∑ K' ∈ KP, μ K' * (∑ v ∈ K', w v) =
          ∑ v : W, w v * (∑ K' ∈ KP, if v ∈ K' then μ K' else 0) := by
        have h1 : ∀ K' ∈ KP, μ K' * (∑ v ∈ K', w v) = ∑ v : W, if v ∈ K' then w v * μ K' else 0 := fun K' _ => by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun v => v ∈ K') = K' := by ext v; simp
          rw [hf]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K' _ => by split_ifs <;> ring
      calc c * (∑ v : W, w v)
          = ∑ v : W, w v * c := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
        _ ≤ ∑ v : W, w v * (∑ K' ∈ KP, if v ∈ K' then μ K' else 0) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((hμ_cov v (Finset.mem_univ v)).trans_eq (Finset.sum_congr rfl fun K' _ => by split_ifs <;> rfl))
              (hw v)
        _ = ∑ K' ∈ KP, μ K' * (∑ v ∈ K', w v) := hswap.symm
        _ ≤ ∑ K' ∈ KP, μ K' * (∑ v ∈ K, w v) :=
            Finset.sum_le_sum fun K' hK' => mul_le_mul_of_nonneg_left (hK_max K' hK') (hμ_prob.1 K' hK')
        _ = (∑ K' ∈ KP, μ K') * (∑ v ∈ K, w v) := (Finset.sum_mul _ _ _).symm
        _ = ∑ v ∈ K, w v := by rw [hμ_prob.2.2, one_mul]
    obtain ⟨Q, hQ_qk, hK_cl, _⟩ := target_lemma_global_kp D K (Finset.mem_filter.mp hK_mem).2
    refine ⟨Q, (hrToCov_isQuasiKernel_iff D Q).mpr hQ_qk, havg.trans ?_⟩
    have hsub : K ⊆ G.closedIn Q := by
      intro v hv
      have := hK_cl hv
      rw [D.mem_closedIn] at this
      rcases this with hvQ | ⟨q, hq, hvq⟩
      · exact G.subset_closedIn Q hvQ
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hq, hvq⟩⟩)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v
  refine ⟨hcov, ?_⟩
  by_cases hE : IsEmpty W
  · rw [Coverage.Digraph.gammaCov_of_isEmpty]; exact hc1
  · have : Nonempty W := not_isEmpty_iff.mp hE
    exact (G.hasCovGe_iff_le_gammaCov c).mp hcov

/-- **Theorem 1.3 (Part 2a — Engine #51 Zero-4CT Planar Girth-`≥ 5` Arbitrary-Digon Bridge):**
Every finite planar combinatorial map `M` of undirected girth `≥ 5` is `4`-colorable
(`ListColoring.planar_girth5_four_choosable`), yielding unconditionally (arbitrary digons, zero 4CT):
`γ_bip ≥ 1/2`, `γ_KP ≥ 1/2`, `γ_cov ≥ 1/2`, and when sink-free:
`HasQKLoadLe (1/2)`, `2 * G.q2 ≤ |V|`, weighted `2 * ∑_Q w ≤ ∑_V w`, and `DPCG.vQK ≤ 1/2`! -/
theorem planar_girth5_digons_es_qk_half {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : CombMap Dart) (hP : M.IsPlanarMap) (hg : HasGirthAtLeast M.toSimpleGraph 5)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) :
    HasBipartiteCoverProb (undirSimpleGraph (covToHR G)) (1 / 2 : ℝ) ∧
    2 * Fintype.card M.Vertex ≤ 4 * maxBipartiteInduced (undirSimpleGraph (covToHR G)) ∧
    HasKPCoverProb (covToHR G) Finset.univ (1 / 2 : ℝ) ∧
    G.HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ G.gammaCov ∧
    (G.SinkFree →
      HasQKLoadLe (covToHR G) (1 / 2 : ℝ) ∧
      2 * G.q2 ≤ Fintype.card M.Vertex ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
          2 * ∑ v ∈ Q, w v ≤ ∑ v : M.Vertex, w v) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
        [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
        DPCG.vQK (covToDPCG G) 2 ≤ 1 / 2)) := by
  obtain ⟨col, hcol⟩ := (planar_girth5_four_choosable M hP hg).colorable
  have hprop_undir : ∀ u v : M.Vertex, (undirSimpleGraph (covToHR G)).Adj u v → col u ≠ col v :=
    fun u v huv => hcol u v (huv.elim (hsub u v) (fun h => (hsub v u h).symm))
  have hprop_hr : ∀ u v : M.Vertex, (covToHR G).adj u v → col u ≠ col v :=
    fun u v huv => hcol u v (hsub u v huv)
  obtain ⟨hbip, hmax⟩ := proper_k_coloring_bipartite_cover (k := 4) (by omega) col hprop_undir
  have hkp : HasKPCoverProb (covToHR G) Finset.univ (1 / 2 : ℝ) := by
    have h := proper_coloring_kp_cover (covToHR G) (k := 4) (by omega) Finset.univ col
      (fun u _ v _ huv => hprop_hr u v huv)
    have h4 : (2 / ((4 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rwa [h4] at h
  obtain ⟨hcov, hgamma⟩ := hasCovGe_of_hasKPCoverProb_h73 G (by norm_num) hkp
  have hbip' : HasBipartiteCoverProb (undirSimpleGraph (covToHR G)) (1 / 2 : ℝ) := by
    have h4 : (2 / ((4 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rwa [h4] at hbip
  refine ⟨hbip', hmax, hkp, hcov, hgamma, fun hsf => ?_⟩
  have hload : HasQKLoadLe (covToHR G) (1 / 2 : ℝ) := by
    have h := proper_coloring_vQK_dist (covToHR G) (k := 4) (by omega) hsf col hprop_hr
    have hmax4 : max (1 / 2 : ℝ) (1 - 2 / ((4 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rwa [hmax4] at h
  have hq2 : 2 * G.q2 ≤ Fintype.card M.Vertex := by
    have h := q2_le_of_hr_probDist G hload
    have hr : ((2 * G.q2 : ℕ) : ℝ) ≤ (Fintype.card M.Vertex : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  have hw : ∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧ 2 * ∑ v ∈ Q, w v ≤ ∑ v : M.Vertex, w v := by
    intro w hwn
    obtain ⟨Q, hQ, hQw⟩ := weighted_qk_of_hasQKLoadLe_h73 (covToHR G) hload w hwn
    exact ⟨Q, hQ, by linarith⟩
  refine ⟨hload, hq2, hw, dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload⟩

/-- **Theorem 1.3 (Part 2b — Engine #51 Zero-4CT Planar Girth-`≥ 6` Arbitrary-Digon Bridge):**
Every finite planar combinatorial map `M` of undirected girth `≥ 6` is `3`-colorable
(`ListColoring.planar_girth6_three_colorable`), yielding unconditionally (arbitrary digons, zero 4CT):
`γ_bip ≥ 2 / 3`, `2 * |V| ≤ 3 * α_bip`, `γ_KP ≥ 2 / 3`, `γ_cov ≥ 2 / 3`, and when sink-free:
`HasQKLoadLe (1 / 2)`, `2 * G.q2 ≤ |V|`, weighted `2 * ∑_Q w ≤ ∑_V w`, and `DPCG.vQK ≤ 1 / 2`!
(Note: `v_QK ≤ 1 / 3` and `3 * q₂ ≤ |V|` are FALSE at girth `≥ 6`, as certified immediately below
on BOTH the digon `K₂` of girth `∞` AND the oriented digon-free `C₇` of girth `7`!) -/
theorem planar_girth6_digons_bipartite_two_thirds_and_es_qk_half {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : CombMap Dart) (hP : M.IsPlanarMap) (hg : HasGirthAtLeast M.toSimpleGraph 6)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) :
    HasBipartiteCoverProb (undirSimpleGraph (covToHR G)) (2 / 3 : ℝ) ∧
    2 * Fintype.card M.Vertex ≤ 3 * maxBipartiteInduced (undirSimpleGraph (covToHR G)) ∧
    HasKPCoverProb (covToHR G) Finset.univ (2 / 3 : ℝ) ∧
    G.HasCovGe (2 / 3 : ℝ) ∧
    (2 / 3 : ℝ) ≤ G.gammaCov ∧
    (G.SinkFree →
      HasQKLoadLe (covToHR G) (1 / 2 : ℝ) ∧
      2 * G.q2 ≤ Fintype.card M.Vertex ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
          2 * ∑ v ∈ Q, w v ≤ ∑ v : M.Vertex, w v) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
        [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
        DPCG.vQK (covToDPCG G) 2 ≤ 1 / 2)) := by
  obtain ⟨col, hcol⟩ := planar_girth6_three_colorable M hP hg
  have hprop_undir : ∀ u v : M.Vertex, (undirSimpleGraph (covToHR G)).Adj u v → col u ≠ col v :=
    fun u v huv => hcol u v (huv.elim (hsub u v) (fun h => (hsub v u h).symm))
  have hprop_hr : ∀ u v : M.Vertex, (covToHR G).adj u v → col u ≠ col v :=
    fun u v huv => hcol u v (hsub u v huv)
  obtain ⟨hbip, hmax⟩ := proper_k_coloring_bipartite_cover (k := 3) (by omega) col hprop_undir
  have hkp : HasKPCoverProb (covToHR G) Finset.univ (2 / 3 : ℝ) := by
    have h := proper_coloring_kp_cover (covToHR G) (k := 3) (by omega) Finset.univ col
      (fun u _ v _ huv => hprop_hr u v huv)
    norm_num at h; exact h
  obtain ⟨hcov, hgamma⟩ := hasCovGe_of_hasKPCoverProb_h73 G (by norm_num) hkp
  have hbip' : HasBipartiteCoverProb (undirSimpleGraph (covToHR G)) (2 / 3 : ℝ) := by
    norm_num at hbip; exact hbip
  refine ⟨hbip', hmax, hkp, hcov, hgamma, fun hsf => ?_⟩
  have hload : HasQKLoadLe (covToHR G) (1 / 2 : ℝ) := by
    have h := proper_coloring_vQK_dist (covToHR G) (k := 3) (by omega) hsf col hprop_hr
    have hmax3 : max (1 / 2 : ℝ) (1 - 2 / ((3 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rwa [hmax3] at h
  have hq2 : 2 * G.q2 ≤ Fintype.card M.Vertex := by
    have h := q2_le_of_hr_probDist G hload
    have hr : ((2 * G.q2 : ℕ) : ℝ) ≤ (Fintype.card M.Vertex : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  have hw : ∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧ 2 * ∑ v ∈ Q, w v ≤ ∑ v : M.Vertex, w v := by
    intro w hwn
    obtain ⟨Q, hQ, hQw⟩ := weighted_qk_of_hasQKLoadLe_h73 (covToHR G) hload w hwn
    exact ⟨Q, hQ, by linarith⟩
  refine ⟨hload, hq2, hw, dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload⟩

private lemma qk_card_ge_imp_vQK_ge {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (D : DPCG.SimpleDigraph W) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    {k : ℕ} (hk : ∀ Q : DPCG.QKSet D 2, k ≤ Q.1.card) :
    (k : ℝ) / (Fintype.card W : ℝ) ≤ DPCG.vQK D 2 := by
  unfold DPCG.vQK
  refine le_trans ?_ (DPCG.vPrimal_le_vDual _)
  refine le_trans ?_ (DPCG.rowMin_le_vPrimal _ DPCG.Simplex.uniform)
  rw [DPCG.le_rowMin_iff]
  intro Q
  unfold DPCG.matVec DPCG.qkMemMatrix
  simp only [DPCG.Simplex.uniform_apply]
  have hsum : ∑ v : W, (if v ∈ Q.1 then (1 : ℝ) else 0) * (Fintype.card W : ℝ)⁻¹ =
      (Q.1.card : ℝ) / (Fintype.card W : ℝ) := by
    rw [← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, div_eq_mul_inv]
  rw [hsum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hk Q) (Nat.cast_nonneg _)

/-- Canonical 2-vertex, 1-edge simple planar map `K₂` on `Fin 2`. -/
def edgeK2CombMap : CombMap (Fin 2) where
  α :=
    { toFun := ![1, 0]
      invFun := ![1, 0]
      left_inv := by decide
      right_inv := by decide }
  σ := 1
  α_invol := by decide
  α_ne := by decide

/-- **Certified Refutation 1 (Digon `K₂`, Girth `∞ ≥ 6`, `v_QK = 1/2 > 1/3`, `3 * q₂ = 3 > 2`):**
Refutes the overclaim `girth ≥ 6 ⇒ v_QK ≤ 1/3, 3 * q₂ ≤ |V|` on a planar sink-free digon `K₂`! -/
theorem digon_K2_girth_inf_q2_exceeds_one_third :
    edgeK2CombMap.IsPlanarMap ∧
    edgeK2CombMap.IsSimpleMap ∧
    HasGirthAtLeast edgeK2CombMap.toSimpleGraph 6 ∧
    ∃ G : Coverage.Digraph edgeK2CombMap.Vertex,
      (∀ u v, G.adj u v → edgeK2CombMap.toSimpleGraph.Adj u v) ∧
      G.SinkFree ∧
      Fintype.card edgeK2CombMap.Vertex = 2 ∧
      G.q2 = 1 ∧
      ¬ (3 * G.q2 ≤ Fintype.card edgeK2CombMap.Vertex) ∧
      ∀ [Nonempty edgeK2CombMap.Vertex] [DecidableRel (covToDPCG G).adj]
        [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
        (1 / 2 : ℝ) ≤ DPCG.vQK (covToDPCG G) 2 ∧ ¬ (DPCG.vQK (covToDPCG G) 2 ≤ 1 / 3) := by
  have hσ_eq : ∀ a b : Fin 2, edgeK2CombMap.vertOf a = edgeK2CombMap.vertOf b ↔ a = b := fun a b => by
    rw [CombMap.vertOf, CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, hn⟩; simpa [edgeK2CombMap] using hn
    · rintro rfl; exact ⟨0, rfl⟩
  have hV : edgeK2CombMap.numVertices = 2 := by
    have hcard : Fintype.card edgeK2CombMap.Vertex = Fintype.card (Fin 2) :=
      Fintype.card_congr
        { toFun := Quotient.lift id fun a b h => (hσ_eq a b).mp (orbitOf_eq_iff.mpr h)
          invFun := edgeK2CombMap.vertOf
          left_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective edgeK2CombMap.σ v; rfl
          right_inv := fun _ => rfl }
    simpa [CombMap.numVertices, numOrbits] using hcard
  have hE : edgeK2CombMap.numEdges = 1 := by
    have := edgeK2CombMap.two_mul_numEdges_eq_card; simp at this; omega
  have hφ_eq : edgeK2CombMap.φ = edgeK2CombMap.α := by
    ext x; simp [CombMap.φ_apply, edgeK2CombMap]
  have hF : edgeK2CombMap.numFaces = 1 := by
    unfold CombMap.numFaces; rw [hφ_eq]; exact hE
  have hC : edgeK2CombMap.numComps = 1 := by
    have hsub : Subsingleton edgeK2CombMap.Comp := ⟨fun c₁ c₂ => by
      obtain ⟨a, rfl⟩ := edgeK2CombMap.compOf_surjective c₁
      obtain ⟨b, rfl⟩ := edgeK2CombMap.compOf_surjective c₂
      fin_cases a <;> fin_cases b
      · rfl
      · exact edgeK2CombMap.compOf_eq_iff.mpr (edgeK2CombMap.compRel_α 0)
      · exact (edgeK2CombMap.compOf_eq_iff.mpr (edgeK2CombMap.compRel_α 0)).symm
      · rfl⟩
    let _ : Unique edgeK2CombMap.Comp := ⟨⟨edgeK2CombMap.compOf 0⟩, fun _ => hsub.elim _ _⟩
    exact Fintype.card_unique
  have hP : edgeK2CombMap.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV, hE, hF, hC]; norm_num
  have hS : edgeK2CombMap.IsSimpleMap := ⟨fun d h => by
    have := (hσ_eq d (edgeK2CombMap.α d)).mp h; exact edgeK2CombMap.α_ne d this.symm,
    fun d₁ d₂ h1 _ => (hσ_eq d₁ d₂).mp h1⟩
  have hg6 : HasGirthAtLeast edgeK2CombMap.toSimpleGraph 6 := by
    intro k hk3 _ c hc_inj _
    have hle := Fintype.card_le_of_injective c hc_inj
    rw [Fintype.card_fin] at hle
    change k ≤ edgeK2CombMap.numVertices at hle; omega
  let G : Coverage.Digraph edgeK2CombMap.Vertex :=
    { adj := fun u v => u ≠ v
      loopless := fun _ h => h rfl }
  have hsub : ∀ u v, G.adj u v → edgeK2CombMap.toSimpleGraph.Adj u v := by
    intro u v hne
    obtain ⟨a, rfl⟩ := orbitOf_surjective edgeK2CombMap.σ u
    obtain ⟨b, rfl⟩ := orbitOf_surjective edgeK2CombMap.σ v
    fin_cases a <;> fin_cases b
    · exact False.elim (hne rfl)
    · exact ⟨hne, 0, rfl, rfl⟩
    · exact ⟨hne, 1, rfl, rfl⟩
    · exact False.elim (hne rfl)
  have hsf : G.SinkFree := fun v => by
    obtain ⟨a, rfl⟩ := orbitOf_surjective edgeK2CombMap.σ v
    fin_cases a
    · exact ⟨edgeK2CombMap.vertOf 1, fun h => by have := (hσ_eq 0 1).mp h; simp at this⟩
    · exact ⟨edgeK2CombMap.vertOf 0, fun h => by have := (hσ_eq 1 0).mp h; simp at this⟩
  have hq2_ge1 : ∀ Q : Finset edgeK2CombMap.Vertex, G.IsQuasiKernel Q → 1 ≤ Q.card := fun Q hQ => by
    by_contra h0
    have hemp : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcl0 : G.closedIn ∅ = ∅ := by ext v; simp [Coverage.Digraph.closedIn, Coverage.Digraph.inN]
    have habs : edgeK2CombMap.vertOf 0 ∈ G.closedIn (G.closedIn Q) := hQ.2 ▸ Finset.mem_univ _
    rw [hemp, hcl0, hcl0] at habs
    exact Finset.notMem_empty _ habs
  have hq2_le1 : G.q2 ≤ 1 := by
    have hqk : G.IsQuasiKernel {edgeK2CombMap.vertOf 0} := by
      refine ⟨fun u hu v hv => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; exact G.loopless _, ?_⟩
      ext v
      simp only [Coverage.Digraph.closedIn, Coverage.Digraph.inN, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      by_cases hv : v = edgeK2CombMap.vertOf 0
      · exact Or.inl (Or.inl hv)
      · exact Or.inl (Or.inr ⟨edgeK2CombMap.vertOf 0, rfl, hv⟩)
    exact (G.q2_le_of_isQuasiKernel hqk).trans (by simp)
  obtain ⟨Qmin, hQmin, hQcard⟩ := G.exists_isQuasiKernel_card_eq_q2
  have hq2_eq1 : G.q2 = 1 := by have := hq2_ge1 Qmin hQmin; omega
  refine ⟨hP, hS, hg6, G, hsub, hsf, hV, hq2_eq1,
    by rw [show Fintype.card edgeK2CombMap.Vertex = 2 from hV, hq2_eq1]; omega, ?_⟩
  intro _ _ _ _
  have hv_ge : (1 / 2 : ℝ) ≤ DPCG.vQK (covToDPCG G) 2 := by
    have h := qk_card_ge_imp_vQK_ge (covToDPCG G) (k := 1) (fun Q => by
      have hcov_qk : G.IsQuasiKernel Q.1 := (hrToCov_isQuasiKernel_iff (covToHR G) Q.1).mpr
        ((dpcgToHR_isQuasiKernel_iff (covToDPCG G) 2 Q.1).mpr Q.2)
      exact hq2_ge1 Q.1 hcov_qk)
    rw [show Fintype.card edgeK2CombMap.Vertex = 2 from hV] at h
    simpa using h
  exact ⟨hv_ge, by linarith⟩

/-- Canonical 7-vertex, 7-edge, 2-face simple planar 7-cycle map `C₇` on `Fin 7 × Bool`.
Darts `(i, false)` and `(i, true)` sit at vertex `i`; `α` connects `(i, false) ↔ (i + 1 mod 7, true)`. -/
def cycle7CombMap : CombMap (Fin 7 × Bool) where
  α :=
    { toFun := fun p =>
        if p.2 = false then (⟨(p.1.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩, true)
        else (⟨(p.1.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩, false)
      invFun := fun p =>
        if p.2 = false then (⟨(p.1.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩, true)
        else (⟨(p.1.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩, false)
      left_inv := by decide
      right_inv := by decide }
  σ :=
    { toFun := fun p => (p.1, !p.2)
      invFun := fun p => (p.1, !p.2)
      left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
      right_inv := fun ⟨_, b⟩ => by cases b <;> rfl }
  α_invol := by decide
  α_ne := by decide

/-- **Certified Refutation 2 (Oriented Digon-Free Directed `C₇`, Girth `7 ≥ 6`, `v_QK ≥ 3/7 > 1/3`, `3 * q₂ = 9 > 7`):**
Even WITHOUT digons (strictly oriented!), the planar 7-cycle `C₇` has girth `7 ≥ 6`, is sink-free,
and has `q₂(C₇) = 3` (`3 * 3 = 9 > 7`) and `v_QK(C₇) ≥ 3/7 > 1/3`, refuting `3 * q₂ ≤ |V|` and
`v_QK ≤ 1/3` at girth `≥ 6`! -/
theorem directed_C7_girth7_q2_exceeds_one_third :
    cycle7CombMap.IsPlanarMap ∧
    cycle7CombMap.IsSimpleMap ∧
    HasGirthAtLeast cycle7CombMap.toSimpleGraph 7 ∧
    HasGirthAtLeast cycle7CombMap.toSimpleGraph 6 ∧
    ∃ G : Coverage.Digraph cycle7CombMap.Vertex,
      (∀ u v, G.adj u v → cycle7CombMap.toSimpleGraph.Adj u v) ∧
      G.IsOriented ∧
      G.SinkFree ∧
      Fintype.card cycle7CombMap.Vertex = 7 ∧
      G.q2 = 3 ∧
      ¬ (3 * G.q2 ≤ Fintype.card cycle7CombMap.Vertex) ∧
      ∀ [Nonempty cycle7CombMap.Vertex] [DecidableRel (covToDPCG G).adj]
        [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
        (3 / 7 : ℝ) ≤ DPCG.vQK (covToDPCG G) 2 ∧ ¬ (DPCG.vQK (covToDPCG G) 2 ≤ 1 / 3) := by
  have hσ_sc : ∀ a b : Fin 7 × Bool, cycle7CombMap.σ.SameCycle a b ↔ a.1 = b.1 := by
    intro a b; rw [sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, rfl⟩
      have h1 : ∀ (k : ℕ) (x : Fin 7 × Bool), ((cycle7CombMap.σ ^ k) x).1 = x.1 := fun k => by
        induction k with
        | zero => intro _; rfl
        | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply]; exact ih x
      exact (h1 n a).symm
    · intro hEq
      cases ha : a.2 <;> cases hb : b.2
      · exact ⟨0, Prod.ext hEq (ha.trans hb.symm)⟩
      · exact ⟨1, Prod.ext hEq (by simp [cycle7CombMap, ha, hb])⟩
      · exact ⟨1, Prod.ext hEq (by simp [cycle7CombMap, ha, hb])⟩
      · exact ⟨0, Prod.ext hEq (ha.trans hb.symm)⟩
  let vEquiv : cycle7CombMap.Vertex ≃ Fin 7 :=
    { toFun := Quotient.lift Prod.fst fun a b h => (hσ_sc a b).mp h
      invFun := fun i => cycle7CombMap.vertOf (i, false)
      left_inv := fun v => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective cycle7CombMap.σ v
        exact orbitOf_eq_iff.mpr ((hσ_sc _ _).mpr rfl)
      right_inv := fun _ => rfl }
  have hV : cycle7CombMap.numVertices = 7 := by
    have hcard := Fintype.card_congr vEquiv
    simpa [CombMap.numVertices, numOrbits] using hcard
  have hE : cycle7CombMap.numEdges = 7 := by
    have := cycle7CombMap.two_mul_numEdges_eq_card; simp at this; omega
  have hφ_eval : ∀ p : Fin 7 × Bool, cycle7CombMap.φ p =
      if p.2 = false then (⟨(p.1.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩, false)
      else (⟨(p.1.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩, true) := by decide
  have hφ_sc : ∀ a b : Fin 7 × Bool, cycle7CombMap.φ.SameCycle a b ↔ a.2 = b.2 := by
    intro a b; rw [sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, rfl⟩
      have h1 : ∀ (k : ℕ) (x : Fin 7 × Bool), ((cycle7CombMap.φ ^ k) x).2 = x.2 := fun k => by
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro x; rw [pow_succ', Equiv.Perm.mul_apply, hφ_eval]
          have := ih x; cases hx : ((cycle7CombMap.φ ^ k) x).2 <;> simp_all
      exact (h1 n a).symm
    · intro hEq
      have hpow_f : ∀ (k : ℕ) (i : Fin 7),
          (cycle7CombMap.φ ^ k) (i, false) = (⟨(i.1 + k) % 7, Nat.mod_lt _ (by decide)⟩, false) := fun k => by
        induction k with
        | zero => intro i; exact Prod.ext (Fin.ext (by simp [Nat.mod_eq_of_lt i.2])) rfl
        | succ k ih =>
          intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ_eval]
          simp only [↓reduceIte, Prod.mk.injEq, and_true]
          apply Fin.ext; dsimp only; omega
      have hpow_t : ∀ (k : ℕ) (i : Fin 7),
          (cycle7CombMap.φ ^ k) (i, true) = (⟨(i.1 + 6 * k) % 7, Nat.mod_lt _ (by decide)⟩, true) := fun k => by
        induction k with
        | zero => intro i; exact Prod.ext (Fin.ext (by simp [Nat.mod_eq_of_lt i.2])) rfl
        | succ k ih =>
          intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ_eval]
          simp only [Bool.true_eq_false, ↓reduceIte, Prod.mk.injEq, and_true]
          apply Fin.ext; dsimp only; omega
      rcases a with ⟨ai, ab⟩; rcases b with ⟨bi, bb⟩; dsimp only at hEq; subst hEq
      cases ab
      · refine ⟨(bi.1 + 7 - ai.1) % 7, ?_⟩
        rw [hpow_f]; exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
      · refine ⟨(ai.1 + 7 - bi.1) % 7, ?_⟩
        rw [hpow_t]; exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  have hF : cycle7CombMap.numFaces = 2 := by
    have hcard : Fintype.card cycle7CombMap.Face = Fintype.card Bool :=
      Fintype.card_congr
        { toFun := Quotient.lift Prod.snd fun a b h => (hφ_sc a b).mp h
          invFun := fun b => cycle7CombMap.faceOf (0, b)
          left_inv := fun f => by
            obtain ⟨x, rfl⟩ := orbitOf_surjective cycle7CombMap.φ f
            exact orbitOf_eq_iff.mpr ((hφ_sc _ _).mpr rfl)
          right_inv := fun _ => rfl }
    simpa [CombMap.numFaces, numOrbits] using hcard
  have hC : cycle7CombMap.numComps = 1 := by
    have hstep : ∀ i : Fin 7, cycle7CombMap.compRel (i, false) (⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩, false) := by
      intro i
      have h1 : cycle7CombMap.compRel (i, false) (⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩, true) :=
        cycle7CombMap.compRel_α (i, false)
      have h2 : cycle7CombMap.compRel (⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩, true)
          (⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩, false) :=
        cycle7CombMap.compRel_σ _
      exact Relation.EqvGen.trans _ _ _ h1 h2
    have hreach : ∀ k : ℕ, cycle7CombMap.compRel (0, false) (⟨k % 7, Nat.mod_lt _ (by decide)⟩, false) := fun k => by
      induction k with
      | zero => exact Relation.EqvGen.refl _
      | succ k ih =>
        have hs := hstep ⟨k % 7, Nat.mod_lt _ (by decide)⟩
        have hmod : (⟨(k % 7 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = ⟨(k + 1) % 7, Nat.mod_lt _ (by decide)⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hmod] at hs
        exact Relation.EqvGen.trans _ _ _ ih hs
    have hall : ∀ p : Fin 7 × Bool, cycle7CombMap.compRel (0, false) p := fun ⟨i, b⟩ => by
      have hf : cycle7CombMap.compRel (0, false) (i, false) := by
        have h := hreach i.1; simpa [Nat.mod_eq_of_lt i.2] using h
      cases b with
      | false => exact hf
      | true => exact Relation.EqvGen.trans _ _ _ hf (cycle7CombMap.compRel_σ (i, false))
    have hsub : Subsingleton cycle7CombMap.Comp := ⟨fun c₁ c₂ => by
      obtain ⟨x₁, rfl⟩ := cycle7CombMap.compOf_surjective c₁
      obtain ⟨x₂, rfl⟩ := cycle7CombMap.compOf_surjective c₂
      exact cycle7CombMap.compOf_eq_iff.mpr
        (Relation.EqvGen.trans _ (0, false) _ (Relation.EqvGen.symm _ _ (hall x₁)) (hall x₂))⟩
    let _ : Unique cycle7CombMap.Comp := ⟨⟨cycle7CombMap.compOf (0, false)⟩, fun _ => hsub.elim _ _⟩
    exact Fintype.card_unique
  have hP : cycle7CombMap.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV, hE, hF, hC]; norm_num
  have hS : cycle7CombMap.IsSimpleMap := by
    refine ⟨fun d h => ?_, fun d₁ d₂ h1 h2 => ?_⟩
    · have hEq := (hσ_sc d (cycle7CombMap.α d)).mp (orbitOf_eq_iff.mp h)
      rcases d with ⟨i, b⟩
      cases b <;> (simp [cycle7CombMap] at hEq; have hv := congrArg Fin.val hEq; dsimp only at hv; omega)
    · have hEq1 := (hσ_sc d₁ d₂).mp (orbitOf_eq_iff.mp h1)
      have hEq2 := (hσ_sc (cycle7CombMap.α d₁) (cycle7CombMap.α d₂)).mp (orbitOf_eq_iff.mp h2)
      rcases d₁ with ⟨i₁, b₁⟩; rcases d₂ with ⟨i₂, b₂⟩; dsimp only at hEq1; subst hEq1
      cases b₁ <;> cases b₂
      · rfl
      · simp [cycle7CombMap] at hEq2; omega
      · simp [cycle7CombMap] at hEq2; omega
      · rfl
  have hadj_iff : ∀ u v : cycle7CombMap.Vertex,
      cycle7CombMap.toSimpleGraph.Adj u v ↔
        ((vEquiv u).1 + 1) % 7 = (vEquiv v).1 ∨ ((vEquiv v).1 + 1) % 7 = (vEquiv u).1 := by
    intro u v
    constructor
    · rintro ⟨_, ⟨i, b⟩, h1, h2⟩
      have hu : vEquiv u = i := by rw [← h1]; rfl
      have hv : vEquiv v = (cycle7CombMap.α (i, b)).1 := by rw [← h2]; rfl
      rw [hu, hv]; cases b with
      | false => left; rfl
      | true => right; simp [cycle7CombMap]; omega
    · intro hor
      have hne : u ≠ v := fun h => by subst h; rcases hor with h | h <;> omega
      rcases hor with h | h
      · refine ⟨hne, (vEquiv u, false), ?_, ?_⟩
        · exact vEquiv.injective rfl
        · exact vEquiv.injective (Fin.ext (by change ((vEquiv u).1 + 1) % 7 = (vEquiv v).1; exact h))
      · refine ⟨hne, (vEquiv u, true), ?_, ?_⟩
        · exact vEquiv.injective rfl
        · exact vEquiv.injective (Fin.ext (by change ((vEquiv u).1 + 6) % 7 = (vEquiv v).1; omega))
  have hg7 : HasGirthAtLeast cycle7CombMap.toSimpleGraph 7 := by
    intro k hk3 hk7 c hc_inj hc_adj
    let f : Fin k → Fin 7 := fun i => vEquiv (c i)
    have hf_inj : Function.Injective f := vEquiv.injective.comp hc_inj
    have hf_step : ∀ i : Fin k,
        ((f i).1 + 1) % 7 = (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∨
        ((f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 + 1) % 7 = (f i).1 :=
      fun i => (hadj_iff _ _).mp (hc_adj i)
    -- Pure-kernel check: `C₇` has no simple cycle of length `k ∈ {3, 4, 5, 6}`!
    have hno_cyc : ∀ (k' : ℕ) (hk3' : 3 ≤ k') (hk7' : k' < 7) (g : Fin k' → Fin 7),
        (∀ i j : Fin k', g i = g j → i = j) →
        (∀ i : Fin k', ((g i).1 + 1) % 7 = (g ⟨(i.1 + 1) % k', Nat.mod_lt _ (by omega)⟩).1 ∨
          ((g ⟨(i.1 + 1) % k', Nat.mod_lt _ (by omega)⟩).1 + 1) % 7 = (g i).1) → False := by
      intro k' hk3' hk7' g hg_inj hg_step
      -- Fix direction at step `0`, then by induction every step moves in the SAME direction (since `g` is injective!).
      have hsame_dir : ∀ (dir : Bool),
          (if dir then ((g ⟨0, by omega⟩).1 + 1) % 7 = (g ⟨1, by omega⟩).1
           else ((g ⟨1, by omega⟩).1 + 1) % 7 = (g ⟨0, by omega⟩).1) →
          ∀ (t : ℕ) (ht : t < k'),
            (g ⟨t, ht⟩).1 =
              if dir then ((g ⟨0, by omega⟩).1 + t) % 7
              else ((g ⟨0, by omega⟩).1 + 6 * t) % 7 := by
        intro dir hdir0 t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro hlt
          match t with
          | 0 => split_ifs <;> simp [Nat.mod_eq_of_lt (g ⟨0, hlt⟩).2]
          | 1 =>
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte] at hdir0 ⊢; omega
            · simp only [↓reduceIte] at hdir0 ⊢; exact hdir0.symm
          | m + 2 =>
            have iht := ih (m + 1) (by omega) (by omega)
            have hprev := ih m (by omega) (by omega)
            have hs := hg_step ⟨m + 1, by omega⟩
            have hmod_next : (⟨(m + 1 + 1) % k', Nat.mod_lt _ (by omega)⟩ : Fin k') = ⟨m + 2, hlt⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hlt)
            rw [hmod_next] at hs
            have hne_prev : (g ⟨m + 2, hlt⟩).1 ≠ (g ⟨m, by omega⟩).1 := fun h => by
              have := hg_inj _ _ (Fin.ext h); have := congrArg Fin.val this; dsimp only at this; omega
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte] at iht hprev ⊢
              rcases hs with hfwd | hbwd
              · exfalso; apply hne_prev; omega
              · omega
            · simp only [↓reduceIte] at iht hprev ⊢
              rcases hs with hfwd | hbwd
              · omega
              · exfalso; apply hne_prev; omega
      have hs0 := hg_step ⟨0, by omega⟩
      have h1mod : (⟨(0 + 1) % k', Nat.mod_lt _ (by omega)⟩ : Fin k') = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h1mod] at hs0
      have hslast := hg_step ⟨k' - 1, by omega⟩
      have hlastmod : (⟨(k' - 1 + 1) % k', Nat.mod_lt _ (by omega)⟩ : Fin k') = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [show k' - 1 + 1 = k' by omega, Nat.mod_self])
      rw [hlastmod] at hslast
      rcases hs0 with hfwd0 | hbwd0
      · have hlast := hsame_dir true hfwd0 (k' - 1) (by omega)
        simp only [↓reduceIte] at hlast
        rcases hslast with h1 | h2 <;> omega
      · have hlast := hsame_dir false hbwd0 (k' - 1) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte] at hlast
        rcases hslast with h1 | h2 <;> omega
    exact hno_cyc k hk3 hk7 f (fun i j h => hf_inj h) hf_step
  have hg6 : HasGirthAtLeast cycle7CombMap.toSimpleGraph 6 := fun k hk3 hk6 => hg7 k hk3 (by omega)
  let G : Coverage.Digraph cycle7CombMap.Vertex :=
    { adj := fun u v => ((vEquiv u).1 + 1) % 7 = (vEquiv v).1
      loopless := fun u h => by omega }
  have hsub : ∀ u v, G.adj u v → cycle7CombMap.toSimpleGraph.Adj u v := fun u v huv =>
    (hadj_iff u v).mpr (Or.inl huv)
  have hori : G.IsOriented := fun u v h1 h2 => by dsimp only [G] at h1 h2; omega
  have hsf : G.SinkFree := fun u =>
    ⟨vEquiv.symm ⟨((vEquiv u).1 + 1) % 7, Nat.mod_lt _ (by decide)⟩, by simp [G]⟩
  have hq2_ge3 : ∀ Q : Finset cycle7CombMap.Vertex, G.IsQuasiKernel Q → 3 ≤ Q.card := fun Q hQ => by
    -- Every `q ∈ Q` absorbs at most 3 vertices (`{q, q-1, q-2}`), so `7 ≤ 3 * Q.card`!
    let covOf (q : cycle7CombMap.Vertex) : Finset cycle7CombMap.Vertex :=
      {q, vEquiv.symm ⟨((vEquiv q).1 + 6) % 7, Nat.mod_lt _ (by decide)⟩,
       vEquiv.symm ⟨((vEquiv q).1 + 5) % 7, Nat.mod_lt _ (by decide)⟩}
    have hcov_card : ∀ q, (covOf q).card ≤ 3 := fun q => by
      dsimp only [covOf]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hall_cov : (Finset.univ : Finset cycle7CombMap.Vertex) ⊆ Q.biUnion covOf := fun v _ => by
      have hv_mem : v ∈ G.closedIn (G.closedIn Q) := hQ.2 ▸ Finset.mem_univ v
      simp only [Coverage.Digraph.closedIn, Coverage.Digraph.inN, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv_mem
      rcases hv_mem with (hvQ | ⟨q, hqQ, hvq⟩) | ⟨w, hwQ | ⟨q, hqQ, hwq⟩, hvw⟩
      · exact Finset.mem_biUnion.mpr ⟨v, hvQ, by simp [covOf]⟩
      · refine Finset.mem_biUnion.mpr ⟨q, hqQ, ?_⟩
        have hv_eq : v = vEquiv.symm ⟨((vEquiv q).1 + 6) % 7, Nat.mod_lt _ (by decide)⟩ :=
          vEquiv.injective (by rw [Equiv.apply_symm_apply]; apply Fin.ext; dsimp only [G] at hvq ⊢; omega)
        rw [hv_eq]; simp [covOf]
      · refine Finset.mem_biUnion.mpr ⟨w, hwQ, ?_⟩
        have hv_eq : v = vEquiv.symm ⟨((vEquiv w).1 + 6) % 7, Nat.mod_lt _ (by decide)⟩ :=
          vEquiv.injective (by rw [Equiv.apply_symm_apply]; apply Fin.ext; dsimp only [G] at hvw ⊢; omega)
        rw [hv_eq]; simp [covOf]
      · refine Finset.mem_biUnion.mpr ⟨q, hqQ, ?_⟩
        have hv_eq : v = vEquiv.symm ⟨((vEquiv q).1 + 5) % 7, Nat.mod_lt _ (by decide)⟩ :=
          vEquiv.injective (by rw [Equiv.apply_symm_apply]; apply Fin.ext; dsimp only [G] at hvw hwq ⊢; omega)
        rw [hv_eq]; simp [covOf]
    have h7 : 7 ≤ 3 * Q.card := by
      calc 7 = (Finset.univ : Finset cycle7CombMap.Vertex).card := hV.symm
        _ ≤ (Q.biUnion covOf).card := Finset.card_le_card hall_cov
        _ ≤ ∑ q ∈ Q, (covOf q).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Q, 3 := Finset.sum_le_sum fun q _ => hcov_card q
        _ = 3 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hq2_le3 : G.q2 ≤ 3 := by
    let Q0 : Finset cycle7CombMap.Vertex := {vEquiv.symm 0, vEquiv.symm 2, vEquiv.symm 5}
    have hQ0_qk : G.IsQuasiKernel Q0 := by
      refine ⟨fun u hu v hv huv => ?_, ?_⟩
      · simp only [Q0, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          (dsimp only [G] at huv; simp at huv)
      · ext v
        simp only [Coverage.Digraph.closedIn, Coverage.Digraph.inN, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        have hval := (vEquiv v).isLt
        have hcases : (vEquiv v).1 = 0 ∨ (vEquiv v).1 = 1 ∨ (vEquiv v).1 = 2 ∨
            (vEquiv v).1 = 3 ∨ (vEquiv v).1 = 4 ∨ (vEquiv v).1 = 5 ∨ (vEquiv v).1 = 6 := by omega
        rcases hcases with h | h | h | h | h | h | h
        · left; left; have : v = vEquiv.symm 0 := vEquiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext h)
          rw [this]; simp [Q0]
        · left; right; exact ⟨vEquiv.symm 2, by simp [Q0], by dsimp only [G]; simp [h]⟩
        · left; left; have : v = vEquiv.symm 2 := vEquiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext h)
          rw [this]; simp [Q0]
        · right; exact ⟨vEquiv.symm 4, Or.inr ⟨vEquiv.symm 5, by simp [Q0], by dsimp only [G]; simp⟩,
            by dsimp only [G]; simp [h]⟩
        · left; right; exact ⟨vEquiv.symm 5, by simp [Q0], by dsimp only [G]; simp [h]⟩
        · left; left; have : v = vEquiv.symm 5 := vEquiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext h)
          rw [this]; simp [Q0]
        · left; right; exact ⟨vEquiv.symm 0, by simp [Q0], by dsimp only [G]; simp [h]⟩
    have hcard : Q0.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    exact (G.q2_le_of_isQuasiKernel hQ0_qk).trans hcard
  obtain ⟨Qmin, hQmin, hQcard⟩ := G.exists_isQuasiKernel_card_eq_q2
  have hq2_eq3 : G.q2 = 3 := by have := hq2_ge3 Qmin hQmin; omega
  refine ⟨hP, hS, hg7, hg6, G, hsub, hori, hsf, hV, hq2_eq3,
    by rw [show Fintype.card cycle7CombMap.Vertex = 7 from hV, hq2_eq3]; omega, ?_⟩
  intro _ _ _ _
  have hv_ge : (3 / 7 : ℝ) ≤ DPCG.vQK (covToDPCG G) 2 := by
    have h := qk_card_ge_imp_vQK_ge (covToDPCG G) (k := 3) (fun Q => by
      have hcov_qk : G.IsQuasiKernel Q.1 := (hrToCov_isQuasiKernel_iff (covToHR G) Q.1).mpr
        ((dpcgToHR_isQuasiKernel_iff (covToDPCG G) 2 Q.1).mpr Q.2)
      exact hq2_ge3 Q.1 hcov_qk)
    rw [show Fintype.card cycle7CombMap.Vertex = 7 from hV] at h
    simpa using h
  exact ⟨hv_ge, by linarith⟩

end LocalLawAndHighGirthBridges

end DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths
