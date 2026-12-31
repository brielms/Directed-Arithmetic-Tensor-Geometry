/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.LasserreHierarchy
import DATG.Core.BlossomMatching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# DATG.Core.LasserreConditioning — Lasserre Hierarchy Neighborhood Conditioning & Line-Graph Contraction

Sovereign core engine extending `DATG.Core.LasserreHierarchy` with recursive neighborhood
conditioning, all-odd-cycle level-2 collapse, odd-order line-graph multi-level contraction, and
level-2 line-graph ratio transfer bounds.

## Scholarly Attribution
- **Jean B. Lasserre (2001)**, *Global optimization with polynomials and the problem of moments*,
  SIAM J. Optim. 11(3):796–817 — PSD moment-matrix hierarchy and SOS duality.
- **Monique Laurent (2003)**, *A comparison of the Sherali–Adams, Lovász–Schrijver, and Lasserre
  relaxations for 0–1 programming*, Math. Oper. Res. 28(3):470–496 — independent-set Lasserre
  hierarchy, exact convergence at `α(G)`, and level-1 equivalences `las(G, 1) = ϑ(G)` and
  `las_+(G, 1) = ϑ'(G)`.
- **László Lovász (1979)** and **Alexander Schrijver (1979)** — theta functions `ϑ`, `ϑ'`, and
  the exact odd-cycle cosine lower bound on `ϑ(C_{2k+1})`.

## Architecture
1. **Section 1 — Lasserre Hierarchy Neighborhood Conditioning Theorem:**
   - Isomorphism invariance (`lasserreIndepOpt_congr`, `lasserreNNIndepOpt_congr`) and empty/nonneg
     foundations.
   - Principal-submatrix moment conditioning `z_v(S) = y(S ∪ {v}) / y({v})`, zero-diagonal
     vanishing (`y {v} = 0 → y {v, u} = 0`), and level-1 Schur-complement Cauchy–Schwarz yield
     `lasserreIndepOpt_le_one_add_max_nonNbr` and `lasserreNNIndepOpt_le_one_add_max_nonNbr` for
     every finite nonempty simple graph `G` and every level `t ≥ 2`, with immediate level-2
     specializations to `ϑ(G \ N[v])` and `ϑ'(G \ N[v])`.
2. **Section 2 — All Odd Cycles Level-2 Collapse (`C_{2k+1}`, all `k ≥ 2`):**
   - Exact collapse `lasserre_oddCycle_level2_eq_indepNum` and `lasserreNN_oddCycle_level2_eq_indepNum`
     via a `(k - 1)`-edge clique cover of `C_{2k+1} \ N[v] ≅ P_{2k-2}`.
   - Explicit rank-3 cosine Gram primal matrix certifying Lovász's cosine bound and strict
     level-2 separation `k = α(C_{2k+1}) = las_+(C_{2k+1}, 2) = las(C_{2k+1}, 2) < ϑ(C_{2k+1})`
     for ALL `k ≥ 2` (`lasserre_oddCycle_strict_level2_separation`).
3. **Section 3 — Line Graphs, Odd-Order Multi-Level Contraction, & Level-2 Ratio Transfer:**
   - Line graph `lineGraph H`, edge-endpoint deletion isomorphism `lineGraph_nonClosedNbr_iso`,
     handle-projection lemma, `lovaszTheta_lineGraph_le_half_card`,
     `lovaszTheta_lineGraph_le_three_halves_matchingNumber`, and the odd-order almost-bipartite
     parity projection inequality `lovaszTheta_lineGraph_le_of_almostBipartite`.
   - Multi-level odd-order contraction hierarchy `lasserre_oddLineGraph_level_t_bound`
     (`las(L(H), t) ≤ k + 1/2 - 1/(2(2k + 3 - 2t))` for all `1 ≤ t ≤ k` on odd-order
     almost-bipartite graphs), universal exact level-`k` collapse
     `lasserre_oddLineGraph_level_k_eq_matchingNumber` for every odd-order graph, and sharpness
     witness `lovaszTheta_lineGraph_K5_eq_five_halves` (`ϑ'(L(K₅)) = ϑ(L(K₅)) = 5/2 > 12/5`).
   - General line-graph level-2 ratio transfer (`lasserre_lineGraph_level2_of_theta_ratio`,
     `lasserreNN_lineGraph_level2_of_schrijver_ratio`), unconditional all-graph bound
     `las(L(H), 2) ≤ (3/2)m - 1/2`, and triangle-free ratio specialization
     `lasserre_triangleFree_lineGraph_level2_bounds`.
-/

namespace DATG.Core.LasserreConditioning

open Matrix Finset
open scoped BigOperators Classical
open DATG.Core.LasserreHierarchy

/-! ## Section 1: Lasserre Hierarchy Neighborhood Conditioning Theorem -/

section Conditioning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The non-closed neighborhood `V \ N[v] = {u : V | u ≠ v ∧ ¬ G.Adj v u}` of a vertex `v`. -/
def nonClosedNbr (G : SimpleGraph V) (v : V) : Set V :=
  {u : V | u ≠ v ∧ ¬ G.Adj v u}

lemma lasserreIndepOpt_empty [IsEmpty V] (G : SimpleGraph V) (t : ℕ) :
    lasserreIndepOpt G t = 0 := by
  have hset : {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreIndepFeasible G t y ∧ s = ∑ v : V, y {v}} =
      {0} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, _, rfl⟩; simp
    · rintro rfl
      obtain ⟨_, y, hy, rfl⟩ := lasserreIndepOpt_nonempty G t
      exact ⟨y, hy, by simp⟩
  rw [lasserreIndepOpt, hset, csSup_singleton]

lemma lasserreNNIndepOpt_empty [IsEmpty V] (G : SimpleGraph V) (t : ℕ) :
    lasserreNNIndepOpt G t = 0 := by
  have hset : {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreNNIndepFeasible G t y ∧ s = ∑ v : V, y {v}} =
      {0} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, _, rfl⟩; simp
    · rintro rfl
      obtain ⟨_, y, hy, rfl⟩ := lasserreNNIndepOpt_nonempty G t
      exact ⟨y, hy, by simp⟩
  rw [lasserreNNIndepOpt, hset, csSup_singleton]

lemma lasserreNNIndepOpt_nonneg (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ lasserreNNIndepOpt G t :=
  le_trans (Nat.cast_nonneg _) (indepNum_le_lasserreNNIndepOpt G ht)

lemma lasserreIndepOpt_nonneg (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ lasserreIndepOpt G t :=
  le_trans (lasserreNNIndepOpt_nonneg G ht) (lasserreNNIndepOpt_le_lasserreIndepOpt G ht)

/-- Pushforward of Lasserre level-`t` feasibility along a graph isomorphism `e : G ≃g H`. -/
private lemma isLasserreIndepFeasible_congr {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {t : ℕ} {y : Finset V → ℝ}
    (hy : IsLasserreIndepFeasible G t y) :
    IsLasserreIndepFeasible H t (fun S => y (S.image e.symm)) := by
  refine ⟨by simpa using hy.1, ?_, ?_⟩
  · intro u v hadj
    dsimp only
    have hpair : ({u, v} : Finset W).image e.symm = {e.symm u, e.symm v} := by
      ext x; simp
    rw [hpair]
    exact hy.2.1 (e.symm u) (e.symm v) (e.symm.map_rel_iff.mpr hadj)
  · let f : TruncSubsets W t → TruncSubsets V t := fun I =>
      ⟨I.1.image e.symm, (Finset.card_image_le).trans I.2⟩
    have hmat : momentMatrix t (fun S => y (S.image e.symm)) =
        (momentMatrix t y).submatrix f f := by
      ext I J
      simp only [momentMatrix, Matrix.submatrix_apply, Matrix.of_apply, f, Finset.image_union]
    rw [hmat]
    exact posSemidef_submatrix hy.2.2 f

/-- Pushforward of nonnegative Lasserre level-`t` feasibility along a graph isomorphism `e : G ≃g H`. -/
private lemma isLasserreNNIndepFeasible_congr {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {t : ℕ} {y : Finset V → ℝ}
    (hy : IsLasserreNNIndepFeasible G t y) :
    IsLasserreNNIndepFeasible H t (fun S => y (S.image e.symm)) :=
  ⟨isLasserreIndepFeasible_congr e hy.1,
    fun S hS => hy.2 (S.image e.symm) ((Finset.card_image_le).trans hS)⟩

/-- Isomorphism invariance of `lasserreIndepOpt`. -/
theorem lasserreIndepOpt_congr {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    lasserreIndepOpt G t = lasserreIndepOpt H t := by
  have hset :
      {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreIndepFeasible G t y ∧ s = ∑ v : V, y {v}} =
      {s : ℝ | ∃ y : Finset W → ℝ, IsLasserreIndepFeasible H t y ∧ s = ∑ w : W, y {w}} := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun S => y (S.image e.symm), isLasserreIndepFeasible_congr e hy, ?_⟩
      have hsum : ∑ w : W, y (({w} : Finset W).image e.symm) = ∑ w : W, y {e.symm.toEquiv w} :=
        Finset.sum_congr rfl fun w _ => by simp
      rw [hsum, Equiv.sum_comp e.symm.toEquiv (fun v : V => y {v})]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun S => y (S.image e), isLasserreIndepFeasible_congr e.symm hy, ?_⟩
      have hsum : ∑ v : V, y (({v} : Finset V).image e) = ∑ v : V, y {e.toEquiv v} :=
        Finset.sum_congr rfl fun v _ => by simp
      rw [hsum, Equiv.sum_comp e.toEquiv (fun w : W => y {w})]
  rw [lasserreIndepOpt, lasserreIndepOpt, hset]

/-- Isomorphism invariance of `lasserreNNIndepOpt`. -/
theorem lasserreNNIndepOpt_congr {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    lasserreNNIndepOpt G t = lasserreNNIndepOpt H t := by
  have hset :
      {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreNNIndepFeasible G t y ∧ s = ∑ v : V, y {v}} =
      {s : ℝ | ∃ y : Finset W → ℝ, IsLasserreNNIndepFeasible H t y ∧ s = ∑ w : W, y {w}} := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun S => y (S.image e.symm), isLasserreNNIndepFeasible_congr e hy, ?_⟩
      have hsum : ∑ w : W, y (({w} : Finset W).image e.symm) = ∑ w : W, y {e.symm.toEquiv w} :=
        Finset.sum_congr rfl fun w _ => by simp
      rw [hsum, Equiv.sum_comp e.symm.toEquiv (fun v : V => y {v})]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun S => y (S.image e), isLasserreNNIndepFeasible_congr e.symm hy, ?_⟩
      have hsum : ∑ v : V, y (({v} : Finset V).image e) = ∑ v : V, y {e.toEquiv v} :=
        Finset.sum_congr rfl fun v _ => by simp
      rw [hsum, Equiv.sum_comp e.toEquiv (fun w : W => y {w})]
  rw [lasserreNNIndepOpt, lasserreNNIndepOpt, hset]

/-- Zero-diagonal pair vanishing: at level `t ≥ 2`, if `y {v} = 0` then `y {v, u} = 0` for all `u`. -/
lemma lasserre_zero_pair_of_zero_singleton {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    {y : Finset V → ℝ} (hy : IsLasserreIndepFeasible G t y)
    {v : V} (hv0 : y {v} = 0) (u : V) :
    y {v, u} = 0 := by
  have hv_card : ({v} : Finset V).card ≤ t := by simp; omega
  have hvu_card : ({v, u} : Finset V).card ≤ t := by
    have := Finset.card_insert_le v ({u} : Finset V)
    simp at this
    omega
  have hdiag : momentMatrix t y ⟨{v}, hv_card⟩ ⟨{v}, hv_card⟩ = 0 := by
    simp [momentMatrix, hv0]
  have h0 := entry_eq_zero_of_diag_eq_zero hy.2.2 hdiag ⟨{v, u}, hvu_card⟩
  have hunion : ({v} : Finset V) ∪ {v, u} = {v, u} := by ext x; simp
  simpa [momentMatrix, hunion] using h0

/-- Level-1 Schur-complement Cauchy–Schwarz inequality on `M_1(y) ⪰ 0`:
`(∑ v, y {v})² ≤ (∑ v, y {v}) + ∑ v, ∑ u : nonClosedNbr G v, y {v, u.1}`. -/
lemma lasserre_level1_sum_sq_le {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    {y : Finset V → ℝ} (hy : IsLasserreIndepFeasible G t y) :
    (∑ v : V, y {v}) ^ 2 ≤
      (∑ v : V, y {v}) + ∑ v : V, ∑ u : nonClosedNbr G v, y {v, u.1} := by
  have hy1 : IsLasserreIndepFeasible G 1 y := isLasserreIndepFeasible_mono ht hy
  set S : ℝ := ∑ v : V, y {v}
  have hschur : S ^ 2 ≤ ∑ v : V, ∑ u : V, y {v, u} := by
    let z : TruncSubsets V 1 → ℝ := fun I => if I.1 = ∅ then -S else 1
    have hq := (LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg _).mp hy1.2.2 |>.2 z
    have hsum_z : ∀ f : TruncSubsets V 1 → ℝ,
        ∑ I : TruncSubsets V 1, f I = f ⟨∅, Nat.zero_le 1⟩ + ∑ v : V, f ⟨{v}, by simp⟩ := by
      intro f
      let e : Option V ≃ TruncSubsets V 1 :=
        { toFun := fun o => match o with | none => ⟨∅, Nat.zero_le 1⟩ | some v => ⟨{v}, by simp⟩
          invFun := fun I => if h : I.1.Nonempty then some (Classical.choose h) else none
          left_inv := fun o => by
            cases o with
            | none => simp
            | some v =>
              have hne' : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
              simp only [hne', ↓reduceDIte]
              congr 1; exact Finset.mem_singleton.mp (Classical.choose_spec hne')
          right_inv := fun I => by
            apply Subtype.ext; dsimp only
            by_cases hne' : I.1.Nonempty
            · rw [dite_eq_left hne']
              have hch := Classical.choose_spec hne'
              have hc1 : I.1.card = 1 := le_antisymm I.2 (Finset.one_le_card.mpr hne')
              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
              have hcheq : Classical.choose hne' = w := Finset.mem_singleton.mp (hw ▸ hch)
              change ({Classical.choose hne'} : Finset V) = I.1
              rw [hcheq, hw]
            · rw [dite_eq_right hne']
              simp [Finset.not_nonempty_iff_eq_empty.mp hne'] }
      rw [← Equiv.sum_comp e, Fintype.sum_option]
      rfl
    have heval : z ⬝ᵥ (momentMatrix 1 y *ᵥ z) = (∑ v : V, ∑ u : V, y {v, u}) - S ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply]
      rw [hsum_z]
      simp_rw [hsum_z]
      simp only [z, ↓reduceIte, Finset.singleton_ne_empty, Finset.empty_union,
        Finset.union_empty, hy1.1, mul_one, mul_neg]
      have h2 : ∑ v : V, (-(y {v} * S) + ∑ u : V, y ({v} ∪ {u})) =
          -S ^ 2 + ∑ v : V, ∑ u : V, y {v, u} := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
          change -(S * S) = -S ^ 2; ring
      have h3 : -S * (-(1 * S) + ∑ u : V, y {u}) = 0 := by
        change -S * (-(1 * S) + S) = 0; ring
      rw [h3, show ∑ v : V, (1 * (-(y {v} * S) + ∑ u : V, y ({v} ∪ {u}))) =
          ∑ v : V, (-(y {v} * S) + ∑ u : V, y ({v} ∪ {u})) from
        Finset.sum_congr rfl fun v _ => one_mul _, h2]
      ring
    linarith
  have hsplit : ∀ v : V, ∑ u : V, y {v, u} = y {v} + ∑ u : nonClosedNbr G v, y {v, u.1} := by
    intro v
    have hdiag : y {v, v} = y {v} := by simp
    rw [← Finset.add_sum_erase Finset.univ (fun u => y {v, u}) (Finset.mem_univ v), hdiag]
    congr 1
    have hsub_sum : ∑ u : nonClosedNbr G v, y {v, u.1} =
        ∑ u ∈ Finset.univ.filter (fun u : V => u ≠ v ∧ ¬ G.Adj v u), y {v, u} :=
      (Finset.sum_subtype (Finset.univ.filter fun u : V => u ≠ v ∧ ¬ G.Adj v u)
        (p := fun u : V => u ∈ nonClosedNbr G v)
        (fun u => by simp [nonClosedNbr]) (fun u => y {v, u})).symm
    rw [hsub_sum]
    symm
    rw [Finset.sum_subset (show Finset.univ.filter (fun u : V => u ≠ v ∧ ¬ G.Adj v u) ⊆
        Finset.univ.erase v from fun u hu =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.1, Finset.mem_univ u⟩)]
    intro u hu hnot
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hadj : G.Adj v u := by
      by_contra hna
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, hna⟩)
    exact hy.2.1 v u hadj
  have htot : ∑ v : V, ∑ u : V, y {v, u} =
      (∑ v : V, y {v}) + ∑ v : V, ∑ u : nonClosedNbr G v, y {v, u.1} := by
    rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib]
  linarith

/-- **Principal-Submatrix Moment Conditioning:**
For `t ≥ 2`, `y` feasible for `G` at level `t`, and `y {v} > 0`, the conditioned moment vector
`z_v(S) = y(S ∪ {v}) / y({v})` on `G \ N[v]` is feasible at level `t - 1` (and preserves
entrywise nonnegativity!). -/
lemma lasserre_conditioned_feasible {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    {y : Finset V → ℝ} (hy : IsLasserreIndepFeasible G t y)
    {v : V} (hv_pos : 0 < y {v}) :
    IsLasserreIndepFeasible (G.induce (nonClosedNbr G v)) (t - 1)
      (fun S => (y {v})⁻¹ * y (insert v (S.image Subtype.val))) := by
  let Hv := G.induce (nonClosedNbr G v)
  let z : Finset (nonClosedNbr G v) → ℝ :=
    fun S => (y {v})⁻¹ * y (insert v (S.image Subtype.val))
  refine ⟨?_, ?_, ?_⟩
  · simp [inv_mul_cancel₀ (ne_of_gt hv_pos)]
  · intro a b hadj
    have hnot_indep : ¬ IsIndepFinset G (insert v (({a, b} : Finset (nonClosedNbr G v)).image Subtype.val)) := by
      intro hind
      exact hind a.1 (by simp) b.1 (by simp) hadj
    have hcard : (insert v (({a, b} : Finset (nonClosedNbr G v)).image Subtype.val)).card ≤ 2 * t := by
      have h1 := Finset.card_insert_le v (({a, b} : Finset (nonClosedNbr G v)).image Subtype.val)
      have h2 : (({a, b} : Finset (nonClosedNbr G v)).image Subtype.val).card ≤ ({a, b} : Finset (nonClosedNbr G v)).card :=
        Finset.card_image_le
      have h3 := Finset.card_insert_le a ({b} : Finset (nonClosedNbr G v))
      simp at h3
      omega
    have hy0 := lasserre_zero_on_nonIndep (by omega : 1 ≤ t) hy hcard hnot_indep
    change (y {v})⁻¹ * y (insert v (({a, b} : Finset (nonClosedNbr G v)).image Subtype.val)) = 0
    rw [hy0, mul_zero]
  · let f : TruncSubsets (nonClosedNbr G v) (t - 1) → TruncSubsets V t := fun I =>
      ⟨insert v (I.1.image Subtype.val), by
        have h1 := Finset.card_insert_le v (I.1.image Subtype.val)
        have h2 : (I.1.image Subtype.val).card ≤ I.1.card := Finset.card_image_le
        have h3 : I.1.card ≤ t - 1 := I.2
        omega⟩
    have hmat : momentMatrix (t - 1) z = (y {v})⁻¹ • (momentMatrix t y).submatrix f f := by
      ext I J
      simp only [momentMatrix, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.of_apply,
        smul_eq_mul, z, f]
      congr 2
      ext x
      simp [Finset.image_union]
    rw [hmat]
    exact LovaszTheta.posSemidef_smul (inv_nonneg.mpr (le_of_lt hv_pos))
      (posSemidef_submatrix hy.2.2 f)

/-- Nonnegative moment conditioning preserves `IsLasserreNNIndepFeasible`. -/
lemma lasserreNN_conditioned_feasible {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    {y : Finset V → ℝ} (hy : IsLasserreNNIndepFeasible G t y)
    {v : V} (hv_pos : 0 < y {v}) :
    IsLasserreNNIndepFeasible (G.induce (nonClosedNbr G v)) (t - 1)
      (fun S => (y {v})⁻¹ * y (insert v (S.image Subtype.val))) := by
  refine ⟨lasserre_conditioned_feasible ht hy.1 hv_pos, fun S hS => ?_⟩
  have hcard : (insert v (S.image Subtype.val)).card ≤ 2 * t := by
    have h1 := Finset.card_insert_le v (S.image Subtype.val)
    have h2 : (S.image Subtype.val).card ≤ S.card := Finset.card_image_le
    omega
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (hy.2 _ hcard)

/-- **Lasserre Hierarchy Neighborhood Conditioning Theorem (Universal Bound Form):**
For every finite simple graph `G`, every level `t ≥ 2`, and every `B ≥ 0` bounding
`las(G \ N[v], t - 1) ≤ B` for all `v`, we have `las(G, t) ≤ 1 + B`. -/
theorem lasserreIndepOpt_le_one_add_of_forall_nonNbr
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ v : V, lasserreIndepOpt (G.induce (nonClosedNbr G v)) (t - 1) ≤ B) :
    lasserreIndepOpt G t ≤ 1 + B := by
  refine csSup_le (lasserreIndepOpt_nonempty G t) ?_
  rintro _ ⟨y, hy, rfl⟩
  set S : ℝ := ∑ v : V, y {v}
  have hy_nn : ∀ v : V, 0 ≤ y {v} := fun v =>
    (lasserre_entry_mem_Icc hy (by simp; omega)).1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ => hy_nn v
  by_cases hS0 : S = 0
  · rw [hS0]; linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hcs := lasserre_level1_sum_sq_le (by omega : 1 ≤ t) hy
    have hcond : ∀ v : V, ∑ u : nonClosedNbr G v, y {v, u.1} ≤ y {v} * B := by
      intro v
      by_cases hv0 : y {v} = 0
      · rw [hv0, zero_mul]
        have hzero : ∑ u : nonClosedNbr G v, y {v, u.1} = 0 :=
          Finset.sum_eq_zero fun u _ => lasserre_zero_pair_of_zero_singleton ht hy hv0 u.1
        rw [hzero]
      · have hv_pos : 0 < y {v} := lt_of_le_of_ne (hy_nn v) (Ne.symm hv0)
        let z : Finset (nonClosedNbr G v) → ℝ :=
          fun U => (y {v})⁻¹ * y (insert v (U.image Subtype.val))
        have hz_feas := lasserre_conditioned_feasible ht hy hv_pos
        have hz_le : ∑ u : nonClosedNbr G v, z {u} ≤
            lasserreIndepOpt (G.induce (nonClosedNbr G v)) (t - 1) :=
          le_csSup (lasserreIndepOpt_bddAbove _ (by omega)) ⟨z, hz_feas, rfl⟩
        have hsum_eq : ∑ u : nonClosedNbr G v, y {v, u.1} =
            y {v} * ∑ u : nonClosedNbr G v, z {u} := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [z]
          have hpair : insert v (({u} : Finset (nonClosedNbr G v)).image Subtype.val) = {v, u.1} := by
            ext x; simp
          rw [hpair, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos), one_mul]
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left (hz_le.trans (hB v)) (le_of_lt hv_pos)
    have hsum_cond : ∑ v : V, ∑ u : nonClosedNbr G v, y {v, u.1} ≤ S * B := by
      calc ∑ v : V, ∑ u : nonClosedNbr G v, y {v, u.1}
          ≤ ∑ v : V, y {v} * B := Finset.sum_le_sum fun v _ => hcond v
        _ = S * B := (Finset.sum_mul _ _ _).symm
    have hquad : S ^ 2 ≤ S * (1 + B) := by linarith
    nlinarith

/-- **Nonnegative Lasserre Neighborhood Conditioning Theorem (Universal Bound Form):**
For every finite simple graph `G`, every level `t ≥ 2`, and every `B ≥ 0` bounding
`las_+(G \ N[v], t - 1) ≤ B` for all `v`, we have `las_+(G, t) ≤ 1 + B`. -/
theorem lasserreNNIndepOpt_le_one_add_of_forall_nonNbr
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ v : V, lasserreNNIndepOpt (G.induce (nonClosedNbr G v)) (t - 1) ≤ B) :
    lasserreNNIndepOpt G t ≤ 1 + B := by
  refine csSup_le (lasserreNNIndepOpt_nonempty G t) ?_
  rintro _ ⟨y, hy, rfl⟩
  set S : ℝ := ∑ v : V, y {v}
  have hy_nn : ∀ v : V, 0 ≤ y {v} := fun v =>
    (lasserre_entry_mem_Icc hy.1 (by simp; omega)).1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ => hy_nn v
  by_cases hS0 : S = 0
  · rw [hS0]; linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hcs := lasserre_level1_sum_sq_le (by omega : 1 ≤ t) hy.1
    have hcond : ∀ v : V, ∑ u : nonClosedNbr G v, y {v, u.1} ≤ y {v} * B := by
      intro v
      by_cases hv0 : y {v} = 0
      · rw [hv0, zero_mul]
        have hzero : ∑ u : nonClosedNbr G v, y {v, u.1} = 0 :=
          Finset.sum_eq_zero fun u _ => lasserre_zero_pair_of_zero_singleton ht hy.1 hv0 u.1
        rw [hzero]
      · have hv_pos : 0 < y {v} := lt_of_le_of_ne (hy_nn v) (Ne.symm hv0)
        let z : Finset (nonClosedNbr G v) → ℝ :=
          fun U => (y {v})⁻¹ * y (insert v (U.image Subtype.val))
        have hz_feas := lasserreNN_conditioned_feasible ht hy hv_pos
        have hz_le : ∑ u : nonClosedNbr G v, z {u} ≤
            lasserreNNIndepOpt (G.induce (nonClosedNbr G v)) (t - 1) :=
          le_csSup (lasserreNNIndepOpt_bddAbove _ (by omega)) ⟨z, hz_feas, rfl⟩
        have hsum_eq : ∑ u : nonClosedNbr G v, y {v, u.1} =
            y {v} * ∑ u : nonClosedNbr G v, z {u} := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [z]
          have hpair : insert v (({u} : Finset (nonClosedNbr G v)).image Subtype.val) = {v, u.1} := by
            ext x; simp
          rw [hpair, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos), one_mul]
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left (hz_le.trans (hB v)) (le_of_lt hv_pos)
    have hsum_cond : ∑ v : V, ∑ u : nonClosedNbr G v, y {v, u.1} ≤ S * B := by
      calc ∑ v : V, ∑ u : nonClosedNbr G v, y {v, u.1}
          ≤ ∑ v : V, y {v} * B := Finset.sum_le_sum fun v _ => hcond v
        _ = S * B := (Finset.sum_mul _ _ _).symm
    have hquad : S ^ 2 ≤ S * (1 + B) := by linarith
    nlinarith

/-- **Lasserre Hierarchy Neighborhood Conditioning Theorem (Max Form):**
For every finite nonempty simple graph `G` and every level `t ≥ 2`:
`las(G, t) ≤ 1 + max_{v ∈ V} las(G \ N[v], t - 1)`. -/
theorem lasserreIndepOpt_le_one_add_max_nonNbr [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) :
    lasserreIndepOpt G t ≤ 1 + Finset.univ.sup' Finset.univ_nonempty
      (fun v : V => lasserreIndepOpt (G.induce (nonClosedNbr G v)) (t - 1)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hB_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun v : V => lasserreIndepOpt (G.induce (nonClosedNbr G v)) (t - 1)) :=
    (lasserreIndepOpt_nonneg _ (by omega)).trans
      (Finset.le_sup' (f := fun v : V => lasserreIndepOpt (G.induce (nonClosedNbr G v)) (t - 1))
        (Finset.mem_univ v₀))
  exact lasserreIndepOpt_le_one_add_of_forall_nonNbr G ht hB_nn fun v =>
    Finset.le_sup' (f := fun v : V => lasserreIndepOpt (G.induce (nonClosedNbr G v)) (t - 1))
      (Finset.mem_univ v)

/-- **Nonnegative Lasserre Hierarchy Neighborhood Conditioning Theorem (Max Form):**
For every finite nonempty simple graph `G` and every level `t ≥ 2`:
`las_+(G, t) ≤ 1 + max_{v ∈ V} las_+(G \ N[v], t - 1)`. -/
theorem lasserreNNIndepOpt_le_one_add_max_nonNbr [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) :
    lasserreNNIndepOpt G t ≤ 1 + Finset.univ.sup' Finset.univ_nonempty
      (fun v : V => lasserreNNIndepOpt (G.induce (nonClosedNbr G v)) (t - 1)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hB_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun v : V => lasserreNNIndepOpt (G.induce (nonClosedNbr G v)) (t - 1)) :=
    (lasserreNNIndepOpt_nonneg _ (by omega)).trans
      (Finset.le_sup' (f := fun v : V => lasserreNNIndepOpt (G.induce (nonClosedNbr G v)) (t - 1))
        (Finset.mem_univ v₀))
  exact lasserreNNIndepOpt_le_one_add_of_forall_nonNbr G ht hB_nn fun v =>
    Finset.le_sup' (f := fun v : V => lasserreNNIndepOpt (G.induce (nonClosedNbr G v)) (t - 1))
      (Finset.mem_univ v)

/-- **Level-2 Lovász-Theta Conditioning Corollary:**
`las(G, 2) ≤ 1 + max_{v ∈ V} ϑ(G \ N[v])`. -/
theorem lasserreIndepOpt_two_le_one_add_max_lovaszTheta_nonNbr [Nonempty V]
    (G : SimpleGraph V) :
    lasserreIndepOpt G 2 ≤ 1 + Finset.univ.sup' Finset.univ_nonempty
      (fun v : V => LovaszTheta.lovaszTheta (G.induce (nonClosedNbr G v))) := by
  have h := lasserreIndepOpt_le_one_add_max_nonNbr G (t := 2) (by decide)
  simpa only [show (2 : ℕ) - 1 = 1 by decide, lasserreIndepOpt_one_eq_lovaszTheta] using h

/-- **Level-2 Schrijver-Theta Conditioning Corollary:**
`las_+(G, 2) ≤ 1 + max_{v ∈ V} ϑ'(G \ N[v])`. -/
theorem lasserreNNIndepOpt_two_le_one_add_max_schrijverTheta_nonNbr [Nonempty V]
    (G : SimpleGraph V) :
    lasserreNNIndepOpt G 2 ≤ 1 + Finset.univ.sup' Finset.univ_nonempty
      (fun v : V => LovaszTheta.schrijverTheta (G.induce (nonClosedNbr G v))) := by
  have h := lasserreNNIndepOpt_le_one_add_max_nonNbr G (t := 2) (by decide)
  simpa only [show (2 : ℕ) - 1 = 1 by decide, lasserreNNIndepOpt_one_eq_schrijverTheta] using h

/-- Level-2 universal bound corollary in terms of `LovaszTheta.lovaszTheta`. -/
theorem lasserreIndepOpt_two_le_one_add_of_forall_lovaszTheta_nonNbr
    (G : SimpleGraph V) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ v : V, LovaszTheta.lovaszTheta (G.induce (nonClosedNbr G v)) ≤ B) :
    lasserreIndepOpt G 2 ≤ 1 + B :=
  lasserreIndepOpt_le_one_add_of_forall_nonNbr G (t := 2) (by decide) hB_nn fun v => by
    simpa only [show (2 : ℕ) - 1 = 1 by decide, lasserreIndepOpt_one_eq_lovaszTheta] using hB v

/-- Level-2 universal bound corollary in terms of `LovaszTheta.schrijverTheta`. -/
theorem lasserreNNIndepOpt_two_le_one_add_of_forall_schrijverTheta_nonNbr
    (G : SimpleGraph V) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ v : V, LovaszTheta.schrijverTheta (G.induce (nonClosedNbr G v)) ≤ B) :
    lasserreNNIndepOpt G 2 ≤ 1 + B :=
  lasserreNNIndepOpt_le_one_add_of_forall_nonNbr G (t := 2) (by decide) hB_nn fun v => by
    simpa only [show (2 : ℕ) - 1 = 1 by decide, lasserreNNIndepOpt_one_eq_schrijverTheta] using hB v

end Conditioning

/-! ## Section 2: All Odd Cycles `C_{2k+1}` Exact Level-2 Collapse & Strict Separation -/

section OddCycles

/-- The odd cycle `C_{2k+1}` on `Fin (2 * k + 1)`. -/
def oddCycleGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 1)) where
  Adj i j := ((i.1 + 1) % (2 * k + 1) = j.1 ∨ (j.1 + 1) % (2 * k + 1) = i.1) ∧ i ≠ j
  symm := ⟨fun _ _ ⟨h, hne⟩ => ⟨h.symm, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne⟩ => hne rfl⟩

/-- Deleting `N[v]` from `C_{2k+1}` (`k ≥ 2`) leaves a path `P_{2k-2}` covered by `k - 1` edges,
so its integer clique cover number is at most `k - 1`. -/
lemma oddCycleGraph_nonClosedNbr_cliqueCover_le (k : ℕ) (hk : 2 ≤ k) (v : Fin (2 * k + 1)) :
    LovaszTheta.cliqueCover ((oddCycleGraph k).induce (nonClosedNbr (oddCycleGraph k) v)) ≤ k - 1 := by
  let dist : Fin (2 * k + 1) → ℕ := fun u =>
    if v.1 ≤ u.1 then u.1 - v.1 else u.1 + (2 * k + 1) - v.1
  have hdist_lt : ∀ u : Fin (2 * k + 1), dist u < 2 * k + 1 := fun u => by
    dsimp only [dist]; have := u.2; have := v.2; split_ifs <;> omega
  have hdist_bounds : ∀ u : nonClosedNbr (oddCycleGraph k) v,
      2 ≤ dist u.1 ∧ dist u.1 ≤ 2 * k - 1 := by
    intro ⟨u, huv, hna⟩
    have hlt := hdist_lt u
    have hne0 : dist u ≠ 0 := by
      intro h0
      dsimp only [dist] at h0
      have := u.2; have := v.2
      have h2 : u.1 = v.1 := by split_ifs at h0 <;> omega
      exact huv (Fin.ext h2)
    have hne1 : dist u ≠ 1 := by
      intro h1
      dsimp only [dist] at h1
      have := u.2; have := v.2
      have hstep : (v.1 + 1) % (2 * k + 1) = u.1 := by
        split_ifs at h1
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hveq : v.1 + 1 = 2 * k + 1 := by omega
          rw [hveq, Nat.mod_self]; omega
      exact hna ⟨Or.inl hstep, huv.symm⟩
    have hne2k : dist u ≠ 2 * k := by
      intro h2k
      dsimp only [dist] at h2k
      have := u.2; have := v.2
      have hstep : (u.1 + 1) % (2 * k + 1) = v.1 := by
        split_ifs at h2k
        · have hueq : u.1 + 1 = 2 * k + 1 := by omega
          rw [hueq, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact hna ⟨Or.inr hstep, huv.symm⟩
    dsimp only
    omega
  let C : Fin (k - 1) → Finset (nonClosedNbr (oddCycleGraph k) v) := fun r =>
    Finset.univ.filter fun u => (dist u.1 - 2) / 2 = r.1
  refine Nat.sInf_le ⟨C, ?_, ?_⟩
  · intro r a ha b hb hab
    have ha_eq : (dist a.1 - 2) / 2 = r.1 := (Finset.mem_filter.mp ha).2
    have hb_eq : (dist b.1 - 2) / 2 = r.1 := (Finset.mem_filter.mp hb).2
    have ha_b := hdist_bounds a
    have hb_b := hdist_bounds b
    have hne_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hne_dist : dist a.1 ≠ dist b.1 := by
      intro hEq
      dsimp only [dist] at hEq
      have := a.1.2; have := b.1.2; have := v.2
      have hval : a.1.1 = b.1.1 := by split_ifs at hEq <;> omega
      exact hne_val (Fin.ext hval)
    have hdiff : dist b.1 = dist a.1 + 1 ∨ dist a.1 = dist b.1 + 1 := by omega
    change (oddCycleGraph k).Adj a.1 b.1
    refine ⟨?_, hne_val⟩
    rcases hdiff with h1 | h2
    · left
      dsimp only [dist] at h1
      have ha_lt := a.1.2; have hb_lt := b.1.2; have hv_lt := v.2
      split_ifs at h1
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · have haeq : a.1.1 + 1 = 2 * k + 1 := by omega
        rw [haeq, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right
      dsimp only [dist] at h2
      have ha_lt := a.1.2; have hb_lt := b.1.2; have hv_lt := v.2
      split_ifs at h2
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · have hbeq : b.1.1 + 1 = 2 * k + 1 := by omega
        rw [hbeq, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro u
    have hu_b := hdist_bounds u
    have hlt : (dist u.1 - 2) / 2 < k - 1 := by omega
    exact ⟨⟨(dist u.1 - 2) / 2, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩

lemma oddCycleGraph_nonClosedNbr_lovaszTheta_le (k : ℕ) (hk : 2 ≤ k) (v : Fin (2 * k + 1)) :
    LovaszTheta.lovaszTheta ((oddCycleGraph k).induce (nonClosedNbr (oddCycleGraph k) v)) ≤
      (k : ℝ) - 1 := by
  have hcc := oddCycleGraph_nonClosedNbr_cliqueCover_le k hk v
  have hle : LovaszTheta.lovaszTheta ((oddCycleGraph k).induce (nonClosedNbr (oddCycleGraph k) v)) ≤
      ((k - 1 : ℕ) : ℝ) :=
    (LovaszTheta.lovaszTheta_le_cliqueCover _).trans (by exact_mod_cast hcc)
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  linarith

/-- Lower bound `k ≤ α(C_{2k+1})` via the `k` even vertices `{0, 2, ..., 2k - 2}`. -/
lemma oddCycleGraph_le_indepNum (k : ℕ) (_hk : 2 ≤ k) :
    k ≤ IndependentSets.indepNum (oddCycleGraph k) := by
  let f : Fin k → Fin (2 * k + 1) := fun j => ⟨2 * j.1, by omega⟩
  have hf_inj : Function.Injective f := fun i j h => by
    have hv : 2 * i.1 = 2 * j.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  let I : Finset (Fin (2 * k + 1)) := Finset.univ.image f
  have hI_card : I.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hI_indep : ∀ a ∈ I, ∀ b ∈ I, ¬ (oddCycleGraph k).Adj a b := by
    intro a ha b hb hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rcases hadj.1 with h1 | h2
    · have hi := i.2; have hj := j.2
      change (2 * i.1 + 1) % (2 * k + 1) = 2 * j.1 at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · have hi := i.2; have hj := j.2
      change (2 * j.1 + 1) % (2 * k + 1) = 2 * i.1 at h2
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
  calc k = I.card := hI_card.symm
    _ ≤ IndependentSets.indepNum (oddCycleGraph k) := IndependentSets.card_le_indepNum hI_indep

/-- **All Odd Cycles Collapse at Level 2:**
For ALL `k ≥ 2`, `lasserreIndepOpt (oddCycleGraph k) 2 = k`. -/
theorem lasserre_oddCycle_level2_eq_indepNum (k : ℕ) (hk : 2 ≤ k) :
    lasserreIndepOpt (oddCycleGraph k) 2 = (k : ℝ) := by
  apply le_antisymm
  · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcond := lasserreIndepOpt_two_le_one_add_of_forall_lovaszTheta_nonNbr
      (oddCycleGraph k) (B := (k : ℝ) - 1) (by linarith)
      (oddCycleGraph_nonClosedNbr_lovaszTheta_le k hk)
    linarith
  · have hα : (k : ℝ) ≤ (IndependentSets.indepNum (oddCycleGraph k) : ℝ) := by
      exact_mod_cast oddCycleGraph_le_indepNum k hk
    exact hα.trans ((indepNum_le_lasserreNNIndepOpt (oddCycleGraph k) (by decide)).trans
      (lasserreNNIndepOpt_le_lasserreIndepOpt (oddCycleGraph k) (by decide)))

/-- Exact independence number `α(C_{2k+1}) = k` for all `k ≥ 2`. -/
theorem indepNum_oddCycleGraph (k : ℕ) (hk : 2 ≤ k) :
    IndependentSets.indepNum (oddCycleGraph k) = k := by
  apply le_antisymm
  · have hR : (IndependentSets.indepNum (oddCycleGraph k) : ℝ) ≤ (k : ℝ) := by
      calc (IndependentSets.indepNum (oddCycleGraph k) : ℝ)
          ≤ lasserreNNIndepOpt (oddCycleGraph k) 2 :=
            indepNum_le_lasserreNNIndepOpt (oddCycleGraph k) (by decide)
        _ ≤ lasserreIndepOpt (oddCycleGraph k) 2 :=
            lasserreNNIndepOpt_le_lasserreIndepOpt (oddCycleGraph k) (by decide)
        _ = (k : ℝ) := lasserre_oddCycle_level2_eq_indepNum k hk
    exact_mod_cast hR
  · exact oddCycleGraph_le_indepNum k hk

/-- Exact level-2 nonnegative Lasserre collapse on all odd cycles: `las_+(C_{2k+1}, 2) = k`. -/
theorem lasserreNN_oddCycle_level2_eq_indepNum (k : ℕ) (hk : 2 ≤ k) :
    lasserreNNIndepOpt (oddCycleGraph k) 2 = (k : ℝ) := by
  apply le_antisymm
  · exact (lasserreNNIndepOpt_le_lasserreIndepOpt (oddCycleGraph k) (by decide)).trans
      (le_of_eq (lasserre_oddCycle_level2_eq_indepNum k hk))
  · have hα : (k : ℝ) ≤ (IndependentSets.indepNum (oddCycleGraph k) : ℝ) := by
      exact_mod_cast oddCycleGraph_le_indepNum k hk
    exact hα.trans (indepNum_le_lasserreNNIndepOpt (oddCycleGraph k) (by decide))

/-- Telescoping trigonometric sums over a full period of `Fin n`:
`∑ j : Fin n, cos (2πk j / n) = 0` and `∑ j : Fin n, sin (2πk j / n) = 0` for `0 < k < n`. -/
private lemma sum_cos_sin_period {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (∑ j : Fin n, Real.cos (2 * Real.pi * (k : ℝ) * (j.1 : ℝ) / (n : ℝ))) = 0 ∧
    (∑ j : Fin n, Real.sin (2 * Real.pi * (k : ℝ) * (j.1 : ℝ) / (n : ℝ))) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hhalf_pos : 0 < θ / 2 := by
    dsimp only [θ]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hhalf_lt : θ / 2 < Real.pi := by
    dsimp only [θ]
    have hknR : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    have h1 : 2 * Real.pi * (k : ℝ) / (n : ℝ) / 2 = Real.pi * ((k : ℝ) / (n : ℝ)) := by ring
    rw [h1]
    have hlt1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hknR
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt)
  have htel_sin : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (Real.sin (((j : ℝ) + 1 / 2) * θ) - Real.sin (((j : ℝ) - 1 / 2) * θ)) =
        Real.sin (((m : ℝ) - 1 / 2) * θ) - Real.sin (-(1 / 2 : ℝ) * θ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      have h1 : ((m : ℝ) + 1 - 1 / 2) * θ = ((m : ℝ) + 1 / 2) * θ := by ring
      rw [h1]; ring
  have htel_cos : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (Real.cos (((j : ℝ) - 1 / 2) * θ) - Real.cos (((j : ℝ) + 1 / 2) * θ)) =
        Real.cos (-(1 / 2 : ℝ) * θ) - Real.cos (((m : ℝ) - 1 / 2) * θ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      have h1 : ((m : ℝ) + 1 - 1 / 2) * θ = ((m : ℝ) + 1 / 2) * θ := by ring
      rw [h1]; ring
  have hnθ : (n : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
    dsimp only [θ]; field_simp [ne_of_gt hn_pos]
  have harg : ((n : ℝ) - 1 / 2) * θ = -(1 / 2 : ℝ) * θ + (k : ℕ) * (2 * Real.pi) := by
    calc ((n : ℝ) - 1 / 2) * θ = -(1 / 2 : ℝ) * θ + (n : ℝ) * θ := by ring
      _ = -(1 / 2 : ℝ) * θ + (k : ℕ) * (2 * Real.pi) := by rw [hnθ]
  constructor
  · have hmul : 2 * Real.sin (θ / 2) *
        ∑ j : Fin n, Real.cos (2 * Real.pi * (k : ℝ) * (j.1 : ℝ) / (n : ℝ)) = 0 := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => 2 * Real.sin (θ / 2) *
        Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)))]
      have hterm : ∀ j : ℕ, 2 * Real.sin (θ / 2) *
          Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) =
          Real.sin (((j : ℝ) + 1 / 2) * θ) - Real.sin (((j : ℝ) - 1 / 2) * θ) := fun j => by
        have ha : ((j : ℝ) + 1 / 2) * θ = (j : ℝ) * θ + θ / 2 := by ring
        have hb : ((j : ℝ) - 1 / 2) * θ = (j : ℝ) * θ - θ / 2 := by ring
        have hc : 2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ) = (j : ℝ) * θ := by
          dsimp only [θ]; ring
        rw [ha, hb, hc, Real.sin_add, Real.sin_sub]; ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, htel_sin n, harg, Real.sin_add_nat_mul_two_pi]
      ring
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (by linarith : Real.sin (θ / 2) = 0) hsin_ne
    · exact h2
  · have hmul : 2 * Real.sin (θ / 2) *
        ∑ j : Fin n, Real.sin (2 * Real.pi * (k : ℝ) * (j.1 : ℝ) / (n : ℝ)) = 0 := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => 2 * Real.sin (θ / 2) *
        Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)))]
      have hterm : ∀ j : ℕ, 2 * Real.sin (θ / 2) *
          Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) =
          Real.cos (((j : ℝ) - 1 / 2) * θ) - Real.cos (((j : ℝ) + 1 / 2) * θ) := fun j => by
        have ha : ((j : ℝ) + 1 / 2) * θ = (j : ℝ) * θ + θ / 2 := by ring
        have hb : ((j : ℝ) - 1 / 2) * θ = (j : ℝ) * θ - θ / 2 := by ring
        have hc : 2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ) = (j : ℝ) * θ := by
          dsimp only [θ]; ring
        rw [ha, hb, hc, Real.cos_add, Real.cos_sub]; ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, htel_cos n, harg, Real.cos_add_nat_mul_two_pi]
      ring
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (by linarith : Real.sin (θ / 2) = 0) hsin_ne
    · exact h2

/-- **Lovász's Exact Odd-Cycle Cosine Lower Bound (1979):**
For all `k ≥ 2`, `((2k + 1) * cos(π / (2k + 1))) / (1 + cos(π / (2k + 1))) ≤ ϑ(C_{2k+1})`. -/
theorem lovaszTheta_oddCycleGraph_ge_cosine (k : ℕ) (hk : 2 ≤ k) :
    ((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
      (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) ≤
      LovaszTheta.lovaszTheta (oddCycleGraph k) := by
  let n : ℕ := 2 * k + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hα_lt : Real.pi / (n : ℝ) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
    linarith
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  let c : ℝ := (Real.cos (Real.pi / (n : ℝ)))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hcos_pos
  have hdenom_pos : 0 < (n : ℝ) * (1 + c) := by positivity
  let θ : Fin n → ℝ := fun i => 2 * Real.pi * (k : ℝ) * (i.1 : ℝ) / (n : ℝ)
  let u : Fin n → ℝ := fun i => Real.cos (θ i)
  let v : Fin n → ℝ := fun i => Real.sin (θ i)
  let M : Matrix (Fin n) (Fin n) ℝ :=
    SpectralGap.allOnesMat (Fin n) + c • Matrix.vecMulVec u u + c • Matrix.vecMulVec v v
  let B : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) * (1 + c))⁻¹ • M
  have hB_feas : LovaszTheta.IsPrimalFeasible (oddCycleGraph k) B := by
    refine ⟨?_, ?_, ?_⟩
    · have hM_psd : M.PosSemidef :=
        LovaszTheta.posSemidef_add
          (LovaszTheta.posSemidef_add LovaszTheta.posSemidef_allOnesMat
            (LovaszTheta.posSemidef_smul (le_of_lt hc_pos) (LovaszTheta.posSemidef_vecMulVec u)))
          (LovaszTheta.posSemidef_smul (le_of_lt hc_pos) (LovaszTheta.posSemidef_vecMulVec v))
      exact LovaszTheta.posSemidef_smul (inv_nonneg.mpr (le_of_lt hdenom_pos)) hM_psd
    · have hdiag : ∀ i : Fin n, B i i = (n : ℝ)⁻¹ := fun i => by
        simp only [B, M, Matrix.smul_apply, Matrix.add_apply, SpectralGap.allOnesMat,
          Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, u, v]
        have hcs : Real.cos (θ i) * Real.cos (θ i) + Real.sin (θ i) * Real.sin (θ i) = 1 := by
          have := Real.cos_sq_add_sin_sq (θ i); linarith [sq (Real.cos (θ i)), sq (Real.sin (θ i))]
        have h1 : 1 + c * (Real.cos (θ i) * Real.cos (θ i)) +
            c * (Real.sin (θ i) * Real.sin (θ i)) = 1 + c := by
          calc _ = 1 + c * (Real.cos (θ i) * Real.cos (θ i) + Real.sin (θ i) * Real.sin (θ i)) := by ring
            _ = 1 + c := by rw [hcs, mul_one]
        rw [h1]
        field_simp [ne_of_gt hn_pos, ne_of_gt (by linarith : (0 : ℝ) < 1 + c)]
      simp only [Matrix.trace, Matrix.diag]
      rw [Finset.sum_congr rfl fun i _ => hdiag i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hn_pos)]
    · intro i j hadj
      simp only [B, M, Matrix.smul_apply, Matrix.add_apply, SpectralGap.allOnesMat,
        Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, u, v]
      have hcos_sub : Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j) =
          Real.cos (θ i - θ j) := (Real.cos_sub (θ i) (θ j)).symm
      have hstep : Real.cos (θ i - θ j) = -Real.cos (Real.pi / (n : ℝ)) := by
        have hcos_val : Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) =
            -Real.cos (Real.pi / (n : ℝ)) := by
          have heq : 2 * Real.pi * (k : ℝ) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) := by
            have hnR : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : n = 2 * k + 1)
            rw [hnR]
            field_simp [ne_of_gt (by linarith [hn_pos] : (0 : ℝ) < 2 * (k : ℝ) + 1)]
            ring
          rw [heq, Real.cos_pi_sub]
        have hrel : (i.1 + 1 = j.1 ∨ (i.1 = n - 1 ∧ j.1 = 0)) ∨
            (j.1 + 1 = i.1 ∨ (j.1 = n - 1 ∧ i.1 = 0)) := by
          dsimp only [n]
          rcases hadj.1 with h1 | h2
          · left; have hi := i.2; have hj := j.2
            by_cases hlt : i.1 + 1 < 2 * k + 1
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · have heq : i.1 + 1 = 2 * k + 1 := by omega
              rw [heq, Nat.mod_self] at h1; omega
          · right; have hi := i.2; have hj := j.2
            by_cases hlt : j.1 + 1 < 2 * k + 1
            · rw [Nat.mod_eq_of_lt hlt] at h2; omega
            · have heq : j.1 + 1 = 2 * k + 1 := by omega
              rw [heq, Nat.mod_self] at h2; omega
        rcases hrel with (h | ⟨hi, hj⟩) | (h | ⟨hj, hi⟩)
        · have hd : θ i - θ j = -(2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
            dsimp only [θ]
            have hjR : (j.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast h.symm
            rw [hjR]; ring
          rw [hd, Real.cos_neg, hcos_val]
        · have hd : θ i - θ j = -(2 * Real.pi * (k : ℝ) / (n : ℝ)) + (k : ℕ) * (2 * Real.pi) := by
            dsimp only [θ]
            have hiR : (i.1 : ℝ) = (n : ℝ) - 1 := by
              rw [hi, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [hiR, hj, Nat.cast_zero]
            field_simp [ne_of_gt hn_pos]; ring
          rw [hd, Real.cos_add_nat_mul_two_pi, Real.cos_neg, hcos_val]
        · have hd : θ i - θ j = 2 * Real.pi * (k : ℝ) / (n : ℝ) := by
            dsimp only [θ]
            have hiR : (i.1 : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast h.symm
            rw [hiR]; ring
          rw [hd, hcos_val]
        · have hd : θ i - θ j = 2 * Real.pi * (k : ℝ) / (n : ℝ) - (k : ℕ) * (2 * Real.pi) := by
            dsimp only [θ]
            have hjR : (j.1 : ℝ) = (n : ℝ) - 1 := by
              rw [hj, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [hjR, hi, Nat.cast_zero]
            field_simp [ne_of_gt hn_pos]; ring
          rw [hd, Real.cos_sub_nat_mul_two_pi, hcos_val]
      have hmid : 1 + c * (Real.cos (θ i) * Real.cos (θ j)) +
          c * (Real.sin (θ i) * Real.sin (θ j)) = 0 := by
        calc _ = 1 + c * (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j)) := by ring
          _ = 1 + c * (-Real.cos (Real.pi / (n : ℝ))) := by rw [hcos_sub, hstep]
          _ = 1 - (Real.cos (Real.pi / (n : ℝ)))⁻¹ * Real.cos (Real.pi / (n : ℝ)) := by
                dsimp only [c]; ring
          _ = 0 := by rw [inv_mul_cancel₀ (ne_of_gt hcos_pos), sub_self]
      rw [hmid, mul_zero]
  have hsum_uv := sum_cos_sin_period (n := n) (k := k) (by omega) (by omega)
  have hsumB : ∑ i : Fin n, ∑ j : Fin n, B i j =
      (n : ℝ) * Real.cos (Real.pi / (n : ℝ)) / (1 + Real.cos (Real.pi / (n : ℝ))) := by
    have hMsum : ∑ i : Fin n, ∑ j : Fin n, M i j = (n : ℝ) * (n : ℝ) := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, M i j =
          (∑ i : Fin n, ∑ j : Fin n, (1 : ℝ)) +
          c * (∑ i : Fin n, u i) * (∑ j : Fin n, u j) +
          c * (∑ i : Fin n, v i) * (∑ j : Fin n, v j) := by
        simp only [M, Matrix.add_apply, Matrix.smul_apply, SpectralGap.allOnesMat, Matrix.of_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_add_distrib]
        congr 1
        · congr 1
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      rw [h1]
      have hu0 : ∑ i : Fin n, u i = 0 := hsum_uv.1
      have hv0 : ∑ i : Fin n, v i = 0 := hsum_uv.2
      rw [hu0, hv0]
      simp
    have hBsum : ∑ i : Fin n, ∑ j : Fin n, B i j =
        ((n : ℝ) * (1 + c))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, M i j := by
      simp only [B, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hBsum, hMsum]
    dsimp only [c]
    field_simp [ne_of_gt hn_pos, ne_of_gt hcos_pos, ne_of_gt (by linarith : 0 < 1 + Real.cos (Real.pi / (n : ℝ)))]
    ring
  rw [← LovaszTheta.lovaszThetaPrimal_eq_lovaszTheta]
  exact le_csSup (LovaszTheta.lovaszThetaPrimal_bddAbove (oddCycleGraph k)) ⟨B, hB_feas, hsumB.symm⟩

/-- Elementary bound `1 - x^2 / 2 ≤ cos x` for `0 ≤ x ≤ 2π`. -/
private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ 2 * Real.pi) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
    have h2 := Real.cos_two_mul (x / 2)
    have hcs := Real.cos_sq_add_sin_sq (x / 2)
    have hmul : 2 * (x / 2) = x := by ring
    rw [hmul] at h2
    linarith
  have hs_nn : 0 ≤ Real.sin (x / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs_le : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith)
  have hsq : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by nlinarith
  linarith

/-- Strict inequality `k < ϑ(C_{2k+1})` for ALL `k ≥ 2`. -/
theorem oddCycleGraph_indepNum_lt_lovaszTheta (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) < LovaszTheta.lovaszTheta (oddCycleGraph k) := by
  refine lt_of_lt_of_le ?_ (lovaszTheta_oddCycleGraph_ge_cosine k hk)
  let n : ℕ := 2 * k + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : n = 2 * k + 1)
  have hα_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hα_lt : Real.pi / (n : ℝ) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
    linarith
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hcos_lb : 1 - (Real.pi / (n : ℝ)) ^ 2 / 2 ≤ Real.cos (Real.pi / (n : ℝ)) :=
    one_sub_sq_div_two_le_cos (le_of_lt hα_pos) (by linarith [Real.pi_pos])
  have hpi_sq : Real.pi ^ 2 < 10 := by
    have h1 : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hcast : ((2 * k + 1 : ℕ) : ℝ) = (n : ℝ) := rfl
  rw [hcast]
  have hdenom_pos : 0 < 1 + Real.cos (Real.pi / (n : ℝ)) := by linarith
  rw [lt_div_iff₀ hdenom_pos]
  have hneed : (k : ℝ) < ((k : ℝ) + 1) * Real.cos (Real.pi / (n : ℝ)) := by
    have hquad : Real.pi ^ 2 * ((k : ℝ) + 1) < 2 * (n : ℝ) ^ 2 := by
      have : (10 : ℝ) * ((k : ℝ) + 1) < 2 * (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
      rw [hnR]
      nlinarith
    have hdiv_lt : (Real.pi / (n : ℝ)) ^ 2 / 2 * ((k : ℝ) + 1) < 1 := by
      rw [div_pow, div_div, div_mul_eq_mul_div, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 * 2)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcos_lb (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)
    nlinarith
  have hgoal_n : (k : ℝ) * (1 + Real.cos (Real.pi / (n : ℝ))) <
      (n : ℝ) * Real.cos (Real.pi / (n : ℝ)) := by
    rw [hnR] at hneed ⊢; linarith
  exact hgoal_n

/-- **Strict Level-2 Lasserre Separation on ALL Odd Cycles `C_{2k+1}` (`k ≥ 2`):**
`k = α(C_{2k+1}) = las_+(C_{2k+1}, 2) = las(C_{2k+1}, 2) < ϑ(C_{2k+1}) = las(C_{2k+1}, 1)`. -/
theorem lasserre_oddCycle_strict_level2_separation (k : ℕ) (hk : 2 ≤ k) :
    (IndependentSets.indepNum (oddCycleGraph k) : ℝ) = (k : ℝ) ∧
    lasserreNNIndepOpt (oddCycleGraph k) 2 = (k : ℝ) ∧
    lasserreIndepOpt (oddCycleGraph k) 2 = (k : ℝ) ∧
    lasserreIndepOpt (oddCycleGraph k) 2 < LovaszTheta.lovaszTheta (oddCycleGraph k) ∧
    LovaszTheta.lovaszTheta (oddCycleGraph k) = lasserreIndepOpt (oddCycleGraph k) 1 := by
  refine ⟨by exact_mod_cast indepNum_oddCycleGraph k hk,
    lasserreNN_oddCycle_level2_eq_indepNum k hk,
    lasserre_oddCycle_level2_eq_indepNum k hk,
    ?_, (lasserreIndepOpt_one_eq_lovaszTheta (oddCycleGraph k)).symm⟩
  rw [lasserre_oddCycle_level2_eq_indepNum k hk]
  exact oddCycleGraph_indepNum_lt_lovaszTheta k hk

end OddCycles

/-! ## Section 3: Line Graphs, Odd-Order Multi-Level Contraction, & Level-2 Ratio Transfer -/

section LineGraphContraction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Line graph `L(H)` of a finite simple graph `H`: vertices are edges of `H`, adjacent iff
distinct and sharing an endpoint. -/
noncomputable def lineGraph (H : SimpleGraph V) : SimpleGraph {e : Sym2 V // e ∈ H.edgeFinset} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1
  symm := ⟨fun _ _ ⟨hne, v, h1, h2⟩ => ⟨hne.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- A graph `H` is **almost-bipartite** if deleting one vertex leaves a bipartite graph. -/
def IsAlmostBipartite (H : SimpleGraph V) : Prop :=
  ∃ v : V, ∃ c : V → Bool, ∀ x y : V, x ≠ v → y ≠ v → H.Adj x y → c x ≠ c y

omit [Fintype V] [DecidableEq V] in
/-- Almost-bipartiteness is hereditary under taking nonempty induced subgraphs. -/
lemma IsAlmostBipartite.induce {H : SimpleGraph V} (hab : IsAlmostBipartite H)
    {S : Set V} (hne : S.Nonempty) :
    IsAlmostBipartite (H.induce S) := by
  obtain ⟨v₀, c, hc⟩ := hab
  by_cases hv : v₀ ∈ S
  · exact ⟨⟨v₀, hv⟩, fun x => c x.1, fun x y hx hy hadj =>
      hc x.1 y.1 (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h)) hadj⟩
  · obtain ⟨s₀, hs₀⟩ := hne
    exact ⟨⟨s₀, hs₀⟩, fun x => c x.1, fun x y _ _ hadj =>
      hc x.1 y.1 (fun h => hv (h ▸ x.2)) (fun h => hv (h ▸ y.2)) hadj⟩

/-- Exact equality `α(L(H)) = m(H)`. -/
lemma indepNum_lineGraph_eq_matchingNumber (H : SimpleGraph V) :
    IndependentSets.indepNum (lineGraph H) = BlossomMatching.matchingNumber H := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := IndependentSets.exists_maxIndep (lineGraph H)
    let M : Finset (Sym2 V) := I.image Subtype.val
    have hM_card : M.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hM : BlossomMatching.IsMatching H M := by
      refine ⟨fun e he => by obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he; exact e'.2, fun v => ?_⟩
      refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
      obtain ⟨h1M, hv1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2M, hv2⟩ := Finset.mem_filter.mp h2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1M
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2M
      by_contra hne
      exact hI a ha b hb ⟨fun heq => hne (congrArg Subtype.val heq), v, hv1, hv2⟩
    rw [← hcard, ← hM_card]
    exact hM.card_le_matchingNumber
  · obtain ⟨M, hM, hcard⟩ := BlossomMatching.exists_isMaxMatching H
    let I : Finset {e : Sym2 V // e ∈ H.edgeFinset} := Finset.univ.filter fun e => e.1 ∈ M
    have hI_card : I.card = M.card :=
      Finset.card_bij (fun e _ => e.1) (fun e he => (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, hM.1 he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
    have hI : ∀ a ∈ I, ∀ b ∈ I, ¬ (lineGraph H).Adj a b := fun a ha b hb ⟨hne, v, hv1, hv2⟩ => by
      have haM : a.1 ∈ M := (Finset.mem_filter.mp ha).2
      have hbM : b.1 ∈ M := (Finset.mem_filter.mp hb).2
      have heq : a.1 = b.1 := Finset.card_le_one.mp (hM.2 v)
        a.1 (Finset.mem_filter.mpr ⟨haM, hv1⟩) b.1 (Finset.mem_filter.mpr ⟨hbM, hv2⟩)
      exact hne (Subtype.ext heq)
    rw [← hcard, ← hI_card]
    exact IndependentSets.card_le_indepNum hI

/-- **Edge-Endpoint Deletion Isomorphism on Line Graphs:**
For any edge `e = s(u, v)` of `H`, deleting the closed neighborhood `N_{L(H)}[e]` from `L(H)`
is canonically isomorphic to `L(H - {u, v})`. -/
noncomputable def lineGraph_nonClosedNbr_iso (H : SimpleGraph V) (u v : V)
    (he : s(u, v) ∈ H.edgeFinset) :
    (lineGraph H).induce (nonClosedNbr (lineGraph H) ⟨s(u, v), he⟩) ≃g
      lineGraph (H.induce {x : V | x ≠ u ∧ x ≠ v}) := by
  let S : Set V := {x : V | x ≠ u ∧ x ≠ v}
  let e : {e : Sym2 V // e ∈ H.edgeFinset} := ⟨s(u, v), he⟩
  let toNbr : {f : Sym2 S // f ∈ (H.induce S).edgeFinset} → nonClosedNbr (lineGraph H) e :=
    fun f =>
      ⟨⟨Sym2.map Subtype.val f.1, by
          rcases f with ⟨f₀, hf⟩
          induction f₀ using Sym2.ind with | h a b =>
          rw [SimpleGraph.mem_edgeFinset] at hf ⊢
          exact hf⟩,
       by
         have hdisj : ∀ w : V, w ∈ Sym2.map Subtype.val f.1 → w ≠ u ∧ w ≠ v := fun w hw => by
           obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hw
           exact a.2
         refine ⟨?_, ?_⟩
         · intro heq
           have hu_mem : u ∈ Sym2.map Subtype.val f.1 := by
             have h1 : Sym2.map Subtype.val f.1 = s(u, v) := congrArg Subtype.val heq
             rw [h1]; simp
           exact (hdisj u hu_mem).1 rfl
         · rintro ⟨_, w, hw1, hw2⟩
           rcases Sym2.mem_iff.mp hw1 with rfl | rfl
           · exact (hdisj w hw2).1 rfl
           · exact (hdisj w hw2).2 rfl⟩
  have hbij : Function.Bijective toNbr := by
    refine ⟨fun f₁ f₂ heq => ?_, fun g => ?_⟩
    · apply Subtype.ext
      have h1 : Sym2.map Subtype.val f₁.1 = Sym2.map Subtype.val f₂.1 :=
        congrArg (fun x => x.1.1) heq
      exact Sym2.map.injective Subtype.val_injective h1
    · rcases g with ⟨⟨g₀, hg_mem⟩, hg_ne, hg_na⟩
      induction g₀ using Sym2.ind with | h a b =>
      have haS : a ∈ S := by
        refine ⟨fun hau => ?_, fun hav => ?_⟩
        · exact hg_na ⟨hg_ne.symm, a, by simp [e, hau], by simp⟩
        · exact hg_na ⟨hg_ne.symm, a, by simp [e, hav], by simp⟩
      have hbS : b ∈ S := by
        refine ⟨fun hbu => ?_, fun hbv => ?_⟩
        · exact hg_na ⟨hg_ne.symm, b, by simp [e, hbu], by simp⟩
        · exact hg_na ⟨hg_ne.symm, b, by simp [e, hbv], by simp⟩
      have hadj : (H.induce S).Adj ⟨a, haS⟩ ⟨b, hbS⟩ := SimpleGraph.mem_edgeFinset.mp hg_mem
      refine ⟨⟨s(⟨a, haS⟩, ⟨b, hbS⟩), SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; rfl
  let isoRev : lineGraph (H.induce S) ≃g (lineGraph H).induce (nonClosedNbr (lineGraph H) e) :=
    { toEquiv := Equiv.ofBijective toNbr hbij
      map_rel_iff' := fun {f₁ f₂} => by
        change (lineGraph H).Adj (toNbr f₁).1 (toNbr f₂).1 ↔ (lineGraph (H.induce S)).Adj f₁ f₂
        simp only [lineGraph, toNbr, ne_eq]
        constructor
        · rintro ⟨hne, w, hw1, hw2⟩
          obtain ⟨a, ha1, rfl⟩ := Sym2.mem_map.mp hw1
          obtain ⟨b, hb2, hab⟩ := Sym2.mem_map.mp hw2
          have hab' : b = a := Subtype.ext hab
          subst hab'
          exact ⟨fun h => hne (by rw [h]), b, ha1, hb2⟩
        · rintro ⟨hne, a, ha1, ha2⟩
          refine ⟨fun h => hne (hbij.1 (Subtype.ext h)), a.1,
            Sym2.mem_map.mpr ⟨a, ha1, rfl⟩, Sym2.mem_map.mpr ⟨a, ha2, rfl⟩⟩ }
  exact isoRev.symm

/-- Deleting two distinct vertices lowers cardinality by `2`. -/
lemma card_delete_two_verts {u v : V} (huv : u ≠ v) :
    Fintype.card {x : V // x ≠ u ∧ x ≠ v} + 2 = Fintype.card V := by
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hcard_pair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hcard_sdiff : (Finset.univ \ ({u, v} : Finset V)).card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard_pair]
  have h2le : 2 ≤ Fintype.card V := by
    rw [← hcard_pair, ← Finset.card_univ]; exact Finset.card_le_card hsub
  have heq : Fintype.card {x : V // x ≠ u ∧ x ≠ v} = (Finset.univ \ ({u, v} : Finset V)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext x; simp
  omega

/-- Deleting the endpoints of an edge `s(u, v)` decreases the matching number by at least `1`. -/
lemma matchingNumber_delete_edge_endpoints_le {H : SimpleGraph V} {u v : V} (hadj : H.Adj u v) :
    BlossomMatching.matchingNumber (H.induce {x : V | x ≠ u ∧ x ≠ v}) + 1 ≤
      BlossomMatching.matchingNumber H := by
  let S : Set V := {x : V | x ≠ u ∧ x ≠ v}
  obtain ⟨M, hM, hcard⟩ := BlossomMatching.exists_isMaxMatching (H.induce S)
  let Mimg : Finset (Sym2 V) := M.image (Sym2.map Subtype.val)
  have hnotmem : s(u, v) ∉ Mimg := by
    intro hm
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hm
    have hu : u ∈ Sym2.map Subtype.val f := by rw [hf]; simp
    obtain ⟨a, _, hau⟩ := Sym2.mem_map.mp hu
    exact a.2.1 hau
  let M' : Finset (Sym2 V) := insert s(u, v) Mimg
  have hM'_card : M'.card = M.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hM' : BlossomMatching.IsMatching H M' := by
    refine ⟨fun e he => ?_, fun w => ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | hmem
      · exact SimpleGraph.mem_edgeFinset.mpr hadj
      · obtain ⟨f, hfM, rfl⟩ := Finset.mem_image.mp hmem
        have hfE := hM.1 hfM
        induction f using Sym2.ind with | h a b =>
        rw [SimpleGraph.mem_edgeFinset] at hfE ⊢
        exact hfE
    · refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
      obtain ⟨h1M, hw1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2M, hw2⟩ := Finset.mem_filter.mp h2
      rcases Finset.mem_insert.mp h1M with rfl | h1img <;>
        rcases Finset.mem_insert.mp h2M with rfl | h2img
      · rfl
      · exfalso
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h2img
        obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hw2
        rcases Sym2.mem_iff.mp hw1 with h | h
        · exact a.2.1 h
        · exact a.2.2 h
      · exfalso
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h1img
        obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hw1
        rcases Sym2.mem_iff.mp hw2 with h | h
        · exact a.2.1 h
        · exact a.2.2 h
      · obtain ⟨f₁, hf₁M, rfl⟩ := Finset.mem_image.mp h1img
        obtain ⟨f₂, hf₂M, rfl⟩ := Finset.mem_image.mp h2img
        obtain ⟨a₁, ha₁, hw_a1⟩ := Sym2.mem_map.mp hw1
        obtain ⟨a₂, ha₂, hw_a2⟩ := Sym2.mem_map.mp hw2
        have haeq : a₁ = a₂ := Subtype.ext (hw_a1.trans hw_a2.symm)
        subst haeq
        have hfeq : f₁ = f₂ := Finset.card_le_one.mp (hM.2 a₁)
          f₁ (Finset.mem_filter.mpr ⟨hf₁M, ha₁⟩) f₂ (Finset.mem_filter.mpr ⟨hf₂M, ha₂⟩)
        rw [hfeq]
  rw [← hcard, ← hM'_card]
  exact hM'.card_le_matchingNumber

/-- Core unweighted handle-projection lemma on `lineGraph H`: extracts a unit handle `h` and
star-orthogonal projections `z_e` (`b_e = ‖z_e‖²`) with `∑_{e ∋ v} b_e ≤ 1` and
`∑_{e₁, e₂} B_{e₁, e₂} ≤ ∑_e b_e`. -/
private lemma lineGraph_handle_projection_one (H : SimpleGraph V)
    {B : Matrix {e : Sym2 V // e ∈ H.edgeFinset} {e : Sym2 V // e ∈ H.edgeFinset} ℝ}
    (hB : LovaszTheta.IsPrimalFeasible (lineGraph H) B) :
    ∃ (d : ℕ) (h : Fin d → ℝ) (z : {e : Sym2 V // e ∈ H.edgeFinset} → Fin d → ℝ)
      (b : {e : Sym2 V // e ∈ H.edgeFinset} → ℝ),
      h ⬝ᵥ h = 1 ∧
      (∀ e, 0 ≤ b e ∧ z e ⬝ᵥ z e = b e ∧ h ⬝ᵥ z e = b e) ∧
      (∀ e₁ e₂, (lineGraph H).Adj e₁ e₂ → z e₁ ⬝ᵥ z e₂ = 0) ∧
      (∀ v : V, ∑ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ H.edgeFinset} => v ∈ e.1), b e ≤ 1) ∧
      (∑ e₁, ∑ e₂, B e₁ e₂ ≤ ∑ e, b e) := by
  let E := {e : Sym2 V // e ∈ H.edgeFinset}
  obtain ⟨u, hu⟩ := LovaszTheta.exists_gram_of_posSemidef hB.1
  let d := Fintype.card E
  let vsum : Fin d → ℝ := ∑ e : E, u e
  have hvsum_norm : vsum ⬝ᵥ vsum = ∑ e₁ : E, ∑ e₂ : E, B e₁ e₂ := by
    dsimp only [vsum]
    have h1 : ∀ (s : Finset E) (f : E → Fin d → ℝ) (w : Fin d → ℝ),
        (∑ e ∈ s, f e) ⬝ᵥ w = ∑ e ∈ s, f e ⬝ᵥ w := fun s f w => by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have h2 : ∀ (s : Finset E) (w : Fin d → ℝ) (f : E → Fin d → ℝ),
        w ⬝ᵥ (∑ e ∈ s, f e) = ∑ e ∈ s, w ⬝ᵥ f e := fun s w f => by
      simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [h2]
    exact Finset.sum_congr rfl fun e₂ _ => (hu e₁ e₂).symm
  by_cases hv0 : vsum ⬝ᵥ vsum = 0
  · refine ⟨d + 1, Fin.cons 1 (fun _ => 0), fun _ _ => 0, fun _ => 0,
      by simp [dotProduct, Fin.sum_univ_succ],
      fun _ => ⟨le_rfl, by simp, by simp⟩, fun _ _ _ => by simp, fun _ => by simp, ?_⟩
    rw [← hvsum_norm, hv0]; simp
  · have hv_pos : 0 < vsum ⬝ᵥ vsum :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg _) (Ne.symm hv0)
    set nrm : ℝ := Real.sqrt (vsum ⬝ᵥ vsum)
    have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hv_pos
    let h : Fin d → ℝ := nrm⁻¹ • vsum
    have hh1 : h ⬝ᵥ h = 1 := by
      simp only [h, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsq : nrm * nrm = vsum ⬝ᵥ vsum := Real.mul_self_sqrt (le_of_lt hv_pos)
      field_simp [ne_of_gt hnrm_pos]; linarith
    let α : E → ℝ := fun e => if u e ⬝ᵥ u e = 0 then 0 else (h ⬝ᵥ u e) / (u e ⬝ᵥ u e)
    let z : E → Fin d → ℝ := fun e => α e • u e
    let b : E → ℝ := fun e => z e ⬝ᵥ z e
    have hu_zero : ∀ e : E, u e ⬝ᵥ u e = 0 → u e = 0 := fun e h0 => by
      funext k
      have hk : u e k * u e k = 0 := by
        have hle : u e k * u e k ≤ u e ⬝ᵥ u e :=
          Finset.single_le_sum (fun r _ => mul_self_nonneg _) (Finset.mem_univ k)
        linarith [mul_self_nonneg (u e k)]
      exact mul_self_eq_zero.mp hk
    have hb_props : ∀ e : E, 0 ≤ b e ∧ z e ⬝ᵥ z e = b e ∧ h ⬝ᵥ z e = b e := fun e => by
      refine ⟨Finset.sum_nonneg fun k _ => mul_self_nonneg _, rfl, ?_⟩
      simp only [b, z, α, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      by_cases h0 : u e ⬝ᵥ u e = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; field_simp [h0]
    have hz_orth : ∀ e₁ e₂ : E, (lineGraph H).Adj e₁ e₂ → z e₁ ⬝ᵥ z e₂ = 0 := fun e₁ e₂ hadj => by
      simp only [z, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hu e₁ e₂, hB.2.2 e₁ e₂ hadj, mul_zero]
    have hstar : ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ e.1), b e ≤ 1 := by
      intro v
      let Sv : Finset E := Finset.univ.filter (fun e : E => v ∈ e.1)
      have horth_Sv : ∀ e₁ ∈ Sv, ∀ e₂ ∈ Sv, e₁ ≠ e₂ → z e₁ ⬝ᵥ z e₂ = 0 := fun e₁ h1 e₂ h2 hne =>
        hz_orth e₁ e₂ ⟨hne, v, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      have hres_nn : 0 ≤ (h - ∑ e ∈ Sv, z e) ⬝ᵥ (h - ∑ e ∈ Sv, z e) :=
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have hexpand : (h - ∑ e ∈ Sv, z e) ⬝ᵥ (h - ∑ e ∈ Sv, z e) = 1 - ∑ e ∈ Sv, b e := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hh1]
        have hhz : h ⬝ᵥ (∑ e ∈ Sv, z e) = ∑ e ∈ Sv, b e := by
          rw [dotProduct_sum]; exact Finset.sum_congr rfl fun e _ => (hb_props e).2.2
        have hzh : (∑ e ∈ Sv, z e) ⬝ᵥ h = ∑ e ∈ Sv, b e := by rw [dotProduct_comm, hhz]
        have hzz : (∑ e ∈ Sv, z e) ⬝ᵥ (∑ e ∈ Sv, z e) = ∑ e ∈ Sv, b e := by
          have h1 : (∑ e ∈ Sv, z e) ⬝ᵥ (∑ e ∈ Sv, z e) = ∑ e₁ ∈ Sv, z e₁ ⬝ᵥ (∑ e₂ ∈ Sv, z e₂) := by
            simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
          rw [h1]
          refine Finset.sum_congr rfl fun e₁ h1 => ?_
          rw [dotProduct_sum]
          calc ∑ e₂ ∈ Sv, z e₁ ⬝ᵥ z e₂ = z e₁ ⬝ᵥ z e₁ :=
                Finset.sum_eq_single e₁ (fun e₂ h2 hne => horth_Sv e₁ h1 e₂ h2 hne.symm)
                  (fun hnot => (hnot h1).elim)
            _ = b e₁ := (hb_props e₁).2.1
        rw [hhz, hzh, hzz]; ring
      linarith
    have hobj : ∑ e₁ : E, ∑ e₂ : E, B e₁ e₂ ≤ ∑ e : E, b e := by
      rw [← hvsum_norm]
      have hhv : h ⬝ᵥ vsum = nrm := by
        simp only [h, smul_dotProduct, smul_eq_mul]
        have hsq : nrm * nrm = vsum ⬝ᵥ vsum := Real.mul_self_sqrt (le_of_lt hv_pos)
        field_simp [ne_of_gt hnrm_pos]; linarith
      have hsum_h : h ⬝ᵥ vsum = ∑ e : E, h ⬝ᵥ u e := by
        dsimp only [vsum]; rw [dotProduct_sum]
      let p : E → ℝ := fun e => Real.sqrt (u e ⬝ᵥ u e)
      let q : E → ℝ := fun e => if u e ⬝ᵥ u e = 0 then 0 else (h ⬝ᵥ u e) / Real.sqrt (u e ⬝ᵥ u e)
      have hpq : ∀ e : E, p e * q e = h ⬝ᵥ u e := fun e => by
        dsimp only [p, q]
        by_cases h0 : u e ⬝ᵥ u e = 0
        · simp [hu_zero e h0]
        · simp only [h0, ↓reduceIte]
          have hsp : Real.sqrt (u e ⬝ᵥ u e) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg _) (Ne.symm h0)))
          field_simp [hsp]
      have hp2 : ∑ e : E, (p e) ^ 2 = 1 := by
        have h1 : ∀ e : E, (p e) ^ 2 = B e e := fun e => by
          dsimp only [p]
          have hnn : 0 ≤ u e ⬝ᵥ u e := Finset.sum_nonneg fun k _ => mul_self_nonneg _
          rw [Real.sq_sqrt hnn]; exact (hu e e).symm
        rw [Finset.sum_congr rfl fun e _ => h1 e]; exact hB.2.1
      have hq2 : ∀ e : E, (q e) ^ 2 = b e := fun e => by
        dsimp only [q, b, z, α]
        by_cases h0 : u e ⬝ᵥ u e = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          have hu_nn : 0 ≤ u e ⬝ᵥ u e := Finset.sum_nonneg fun k _ => mul_self_nonneg _
          rw [div_pow, Real.sq_sqrt hu_nn]
          field_simp [h0]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
      simp_rw [hpq, hq2] at hcs
      rw [hp2, one_mul, ← hsum_h, hhv, Real.sq_sqrt (le_of_lt hv_pos)] at hcs
      exact hcs
    exact ⟨d, h, z, b, hh1, hb_props, hz_orth, hstar, hobj⟩

/-- Half-vertex bound on every line graph: `ϑ(L(H)) ≤ |V| / 2`. -/
theorem lovaszTheta_lineGraph_le_half_card (H : SimpleGraph V) :
    LovaszTheta.lovaszTheta (lineGraph H) ≤ (Fintype.card V : ℝ) / 2 := by
  rw [← LovaszTheta.lovaszThetaPrimal_eq_lovaszTheta]
  by_cases hne : Nonempty {e : Sym2 V // e ∈ H.edgeFinset}
  · refine csSup_le (LovaszTheta.lovaszThetaPrimal_nonempty (lineGraph H)) ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨_, _, _, b, _, _, _, hstar, hobj⟩ := lineGraph_handle_projection_one H hB
    have hhand : 2 * ∑ e : {e : Sym2 V // e ∈ H.edgeFinset}, b e =
        ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ H.edgeFinset} => v ∈ e.1), b e := by
      have h1 : ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ H.edgeFinset} => v ∈ e.1), b e =
          ∑ e : {e : Sym2 V // e ∈ H.edgeFinset}, ((Finset.univ.filter (fun v : V => v ∈ e.1)).card : ℝ) * b e := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases e with ⟨e₀, he⟩
      induction e₀ using Sym2.ind with | h u v =>
      have huv : u ≠ v := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      have hset : Finset.univ.filter (fun x : V => x ∈ s(u, v)) = {u, v} := by
        ext x; simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair huv]; norm_num
    have hsum_le : ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ H.edgeFinset} => v ∈ e.1), b e ≤
        (Fintype.card V : ℝ) := by
      calc _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => hstar v
        _ = (Fintype.card V : ℝ) := by simp
    linarith
  · have : IsEmpty {e : Sym2 V // e ∈ H.edgeFinset} := not_nonempty_iff.mp hne
    rw [LovaszTheta.lovaszThetaPrimal_empty]; positivity

/-- Fractional-matching bound on every line graph: `ϑ(L(H)) ≤ ν*(H)`. -/
theorem lovaszTheta_lineGraph_le_fracMatchingNumber (H : SimpleGraph V) :
    LovaszTheta.lovaszTheta (lineGraph H) ≤ BlossomMatching.fracMatchingNumber H := by
  rw [← LovaszTheta.lovaszThetaPrimal_eq_lovaszTheta]
  by_cases hne : Nonempty {e : Sym2 V // e ∈ H.edgeFinset}
  · refine csSup_le (LovaszTheta.lovaszThetaPrimal_nonempty (lineGraph H)) ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨_, _, _, b, _, hb, _, hstar, hobj⟩ := lineGraph_handle_projection_one H hB
    let x : Sym2 V → ℝ := fun e => if he : e ∈ H.edgeFinset then b ⟨e, he⟩ else 0
    have hx : BlossomMatching.InFracMatchingPolytope H x := by
      refine ⟨fun e => by dsimp only [x]; split_ifs with he; exact (hb ⟨e, he⟩).1; exact le_rfl,
        fun e he => by dsimp only [x]; simp only [he, ↓reduceDIte], fun v => ?_⟩
      have hrew : ∑ e ∈ BlossomMatching.incidentEdges H v, x e =
          ∑ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ H.edgeFinset} => v ∈ e.1), b e := by
        refine Finset.sum_bij (fun e he => ⟨e, (BlossomMatching.mem_incidentEdges.mp he).1⟩)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (BlossomMatching.mem_incidentEdges.mp he).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e he => ⟨e.1, BlossomMatching.mem_incidentEdges.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩, rfl⟩)
          (fun e he => by dsimp only [x]; simp only [(BlossomMatching.mem_incidentEdges.mp he).1, ↓reduceDIte])
      rw [hrew]; exact hstar v
    have hbx : ∑ e : {e : Sym2 V // e ∈ H.edgeFinset}, b e =
        BlossomMatching.fracMatchingWeight H (fun _ => 1) x := by
      dsimp only [BlossomMatching.fracMatchingWeight]
      refine (Finset.sum_bij (fun e he => (⟨e, he⟩ : {e : Sym2 V // e ∈ H.edgeFinset}))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, e.2, rfl⟩)
        (fun e he => by dsimp only [x]; simp only [he, ↓reduceDIte, one_mul])).symm
    have hle := BlossomMatching.fracMatchingWeight_le_fracMatchingNumberW (w := fun _ => 1) hx
    unfold BlossomMatching.fracMatchingNumber
    linarith
  · have : IsEmpty {e : Sym2 V // e ∈ H.edgeFinset} := not_nonempty_iff.mp hne
    rw [LovaszTheta.lovaszThetaPrimal_empty]
    have h0 : BlossomMatching.InFracMatchingPolytope H (fun _ => 0) :=
      ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩
    have hle := BlossomMatching.fracMatchingWeight_le_fracMatchingNumberW (w := fun _ => 1) h0
    simpa [BlossomMatching.fracMatchingWeight, BlossomMatching.fracMatchingNumber] using hle

/-- Universal `3/2` line-graph Lovász-theta bound: `ϑ(L(H)) ≤ (3 / 2) * m(H)`. -/
theorem lovaszTheta_lineGraph_le_three_halves_matchingNumber (H : SimpleGraph V) :
    LovaszTheta.lovaszTheta (lineGraph H) ≤ (3 / 2 : ℝ) * (BlossomMatching.matchingNumber H : ℝ) :=
  (lovaszTheta_lineGraph_le_fracMatchingNumber H).trans
    (BlossomMatching.fracMatchingNumber_le_three_halves_matchingNumber H)

/-- **Line-Graph Parity Projection Inequality:**
If `Q` on `V` has odd order `n = |V|` and is almost-bipartite, then
`ϑ(L(Q)) ≤ (n - 1 / n) / 2`. -/
theorem lovaszTheta_lineGraph_le_of_almostBipartite {Q : SimpleGraph V}
    (hodd : Odd (Fintype.card V)) (hab : IsAlmostBipartite Q) :
    LovaszTheta.lovaszTheta (lineGraph Q) ≤ ((Fintype.card V : ℝ) - 1 / (Fintype.card V : ℝ)) / 2 := by
  have hn_pos : 0 < Fintype.card V := by rcases hodd with ⟨k, hk⟩; omega
  have hn_Rpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
  rw [← LovaszTheta.lovaszThetaPrimal_eq_lovaszTheta]
  by_cases hne : Nonempty {e : Sym2 V // e ∈ Q.edgeFinset}
  · refine csSup_le (LovaszTheta.lovaszThetaPrimal_nonempty (lineGraph Q)) ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨d, h, z, b, hh1, hb, hz_orth, hstar, hobj⟩ := lineGraph_handle_projection_one Q hB
    obtain ⟨v₀, c, hc⟩ := hab
    let s : V → ℤ := fun v => if v = v₀ then 1 else if c v then 1 else -1
    have hs_sq : ∀ v : V, (s v : ℝ) ^ 2 = 1 := fun v => by dsimp only [s]; split_ifs <;> norm_num
    have hs_odd : Odd (∑ v : V, s v) := by
      let kv : V → ℤ := fun v => if s v = 1 then 0 else -1
      have hkv : ∀ v : V, s v = 2 * kv v + 1 := fun v => by
        dsimp only [kv, s]; by_cases h1 : v = v₀
        · simp [h1]
        · by_cases hc' : c v = true <;> simp [h1, hc']
      rcases hodd with ⟨m, hm⟩
      refine ⟨(∑ v : V, kv v) + (m : ℤ), ?_⟩
      calc ∑ v : V, s v = ∑ v : V, (2 * kv v + 1) := Finset.sum_congr rfl fun v _ => hkv v
        _ = 2 * (∑ v : V, kv v) + (Fintype.card V : ℤ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        _ = 2 * ((∑ v : V, kv v) + (m : ℤ)) + 1 := by rw [hm]; push_cast; ring
    let bZ : ℤ := ∑ v : V, s v
    have hbZ_sq : (1 : ℝ) ≤ (bZ : ℝ) ^ 2 := by
      rcases hs_odd with ⟨k, hk⟩
      have h1 : (1 : ℤ) ≤ bZ * bZ := by
        dsimp only [bZ]; rw [hk]
        rcases le_or_gt 0 k with h | h
        · nlinarith
        · have : k ≤ -1 := by omega
          nlinarith
      have h1r : (1 : ℝ) ≤ (bZ : ℝ) * (bZ : ℝ) := by exact_mod_cast h1
      linarith [sq (bZ : ℝ)]
    have hbZ_m2_sq : (1 : ℝ) ≤ ((bZ : ℝ) - 2) ^ 2 := by
      rcases hs_odd with ⟨k, hk⟩
      have h1 : (1 : ℤ) ≤ (bZ - 2) * (bZ - 2) := by
        dsimp only [bZ]; rw [hk]
        rcases le_or_gt 1 k with h | h
        · nlinarith
        · have : k ≤ 0 := by omega
          nlinarith
      have h1r : (1 : ℝ) ≤ ((bZ : ℝ) - 2) * ((bZ : ℝ) - 2) := by exact_mod_cast h1
      linarith [sq ((bZ : ℝ) - 2)]
    let r : V → Fin d → ℝ := fun v =>
      h - ∑ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ Q.edgeFinset} => v ∈ e.1), z e
    let Emono : Finset {e : Sym2 V // e ∈ Q.edgeFinset} :=
      Finset.univ.filter fun e => v₀ ∈ e.1 ∧ ∀ u ∈ e.1, s u = 1
    let zM : Fin d → ℝ := ∑ e ∈ Emono, z e
    have hzM_sub_star : ∀ e ∈ Emono, v₀ ∈ e.1 := fun e he => (Finset.mem_filter.mp he).2.1
    have hzM_orth : ∀ e₁ ∈ Emono, ∀ e₂ ∈ Emono, e₁ ≠ e₂ → z e₁ ⬝ᵥ z e₂ = 0 := fun e₁ h1 e₂ h2 hne =>
      hz_orth e₁ e₂ ⟨hne, v₀, hzM_sub_star e₁ h1, hzM_sub_star e₂ h2⟩
    have hsum_dot : ∀ (S : Finset {e : Sym2 V // e ∈ Q.edgeFinset})
        (f : {e : Sym2 V // e ∈ Q.edgeFinset} → Fin d → ℝ) (w : Fin d → ℝ),
        (∑ a ∈ S, f a) ⬝ᵥ w = ∑ a ∈ S, f a ⬝ᵥ w := fun S f w => by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
    have hzM_norm : zM ⬝ᵥ zM = ∑ e ∈ Emono, b e := by
      dsimp only [zM]; rw [hsum_dot Emono z]
      refine Finset.sum_congr rfl fun e₁ h1 => ?_
      rw [dotProduct_sum, Finset.sum_eq_single e₁]
      · exact (hb e₁).2.1
      · intro e₂ h2 hne; exact hzM_orth e₁ h1 e₂ h2 hne.symm
      · intro hnot; exact (hnot h1).elim
    have hhzM : h ⬝ᵥ zM = zM ⬝ᵥ zM := by
      rw [hzM_norm]; dsimp only [zM]; rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun e _ => (hb e).2.2
    have hzM_le1 : zM ⬝ᵥ zM ≤ 1 := by
      rw [hzM_norm]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzM_sub_star e he⟩)
        (fun e _ _ => (hb e).1)).trans (hstar v₀)
    have hzM_nn : 0 ≤ zM ⬝ᵥ zM := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hsum_r : ∑ v : V, (s v : ℝ) • r v = (bZ : ℝ) • h - (2 : ℝ) • zM := by
      simp_rw [r, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      congr 1
      · simp [bZ]
      · have hswap : ∑ v : V, (s v : ℝ) • ∑ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ Q.edgeFinset} => v ∈ e.1), z e =
            ∑ e : {e : Sym2 V // e ∈ Q.edgeFinset}, (∑ v ∈ Finset.univ.filter (fun v : V => v ∈ e.1), (s v : ℝ)) • z e := by
          simp_rw [Finset.smul_sum, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        rw [hswap, Finset.smul_sum, ← Finset.sum_subset (Finset.subset_univ Emono)]
        · refine Finset.sum_congr rfl fun e he => ?_
          rcases e with ⟨e₀, heQ⟩; induction e₀ using Sym2.ind with | h u w =>
          have huw : u ≠ w := Q.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heQ)
          have hset : Finset.univ.filter (fun v : V => v ∈ s(u, w)) = {u, w} := by ext v; simp [Sym2.mem_iff]
          rw [hset, Finset.sum_pair huw]
          have hsu : s u = 1 := (Finset.mem_filter.mp he).2.2 u (by simp)
          have hsw : s w = 1 := (Finset.mem_filter.mp he).2.2 w (by simp)
          rw [hsu, hsw]; norm_num
        · intro e _ hnot
          rcases e with ⟨e₀, heQ⟩; induction e₀ using Sym2.ind with | h u w =>
          have huw : u ≠ w := Q.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heQ)
          have hadj : Q.Adj u w := SimpleGraph.mem_edgeFinset.mp heQ
          have hset : Finset.univ.filter (fun v : V => v ∈ s(u, w)) = {u, w} := by ext v; simp [Sym2.mem_iff]
          rw [hset, Finset.sum_pair huw]
          have hzero : (s u : ℝ) + (s w : ℝ) = 0 := by
            by_cases hu0 : u = v₀
            · subst hu0
              have hwn : w ≠ u := huw.symm
              have hsw : s w ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun x hx => by
                rcases Sym2.mem_iff.mp hx with rfl | rfl; simp [s]; exact h1⟩)
              dsimp only [s] at hsw ⊢; simp only [↓reduceIte, hwn]; cases hcw : c w <;> simp_all
            · by_cases hw0 : w = v₀
              · subst hw0
                have hsu : s u ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun x hx => by
                  rcases Sym2.mem_iff.mp hx with rfl | rfl; exact h1; simp [s]⟩)
                dsimp only [s] at hsu ⊢; simp only [↓reduceIte, hu0]; cases hcu : c u <;> simp_all
              · have hne_c := hc u w hu0 hw0 hadj
                dsimp only [s]; simp only [hu0, hw0, ↓reduceIte]
                cases hcu : c u <;> cases hcw : c w <;> simp_all
          rw [hzero, zero_smul]
    have hlow : (1 : ℝ) ≤ (∑ v : V, (s v : ℝ) • r v) ⬝ᵥ (∑ v : V, (s v : ℝ) • r v) := by
      rw [hsum_r, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hh1, hhzM, dotProduct_comm zM h, hhzM]
      have hid : (bZ : ℝ) * ((bZ : ℝ) * 1) - (bZ : ℝ) * (2 * (zM ⬝ᵥ zM)) -
          (2 * ((bZ : ℝ) * (zM ⬝ᵥ zM)) - 2 * (2 * (zM ⬝ᵥ zM))) =
          (1 - zM ⬝ᵥ zM) * (bZ : ℝ) ^ 2 + (zM ⬝ᵥ zM) * ((bZ : ℝ) - 2) ^ 2 := by ring
      rw [hid]
      nlinarith
    have hup : (∑ v : V, (s v : ℝ) • r v) ⬝ᵥ (∑ v : V, (s v : ℝ) • r v) ≤
        (Fintype.card V : ℝ) * ∑ v : V, r v ⬝ᵥ r v := by
      have hcoord : ∀ k : Fin d, (∑ v : V, (s v : ℝ) * r v k) ^ 2 ≤
          (Fintype.card V : ℝ) * ∑ v : V, (r v k) ^ 2 := fun k => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v : V => (s v : ℝ)) (fun v : V => r v k)
        have h1 : ∑ v : V, (s v : ℝ) ^ 2 = (Fintype.card V : ℝ) := by
          rw [Finset.sum_congr rfl fun v _ => hs_sq v]; simp
        rw [h1] at hcs; exact hcs
      calc (∑ v : V, (s v : ℝ) • r v) ⬝ᵥ (∑ v : V, (s v : ℝ) • r v)
          = ∑ k : Fin d, (∑ v : V, (s v : ℝ) * r v k) ^ 2 := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq]
        _ ≤ ∑ k : Fin d, (Fintype.card V : ℝ) * ∑ v : V, (r v k) ^ 2 :=
            Finset.sum_le_sum fun k _ => hcoord k
        _ = (Fintype.card V : ℝ) * ∑ v : V, r v ⬝ᵥ r v := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => sq _
    have hr_eval : ∑ v : V, r v ⬝ᵥ r v = (Fintype.card V : ℝ) - 2 * ∑ e : {e : Sym2 V // e ∈ Q.edgeFinset}, b e := by
      have hv_eval : ∀ v : V, r v ⬝ᵥ r v =
          1 - ∑ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ Q.edgeFinset} => v ∈ e.1), b e := fun v => by
        let Sv := Finset.univ.filter (fun e : {e : Sym2 V // e ∈ Q.edgeFinset} => v ∈ e.1)
        dsimp only [r]
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hh1]
        have hhz : h ⬝ᵥ (∑ e ∈ Sv, z e) = ∑ e ∈ Sv, b e := by
          rw [dotProduct_sum]; exact Finset.sum_congr rfl fun e _ => (hb e).2.2
        have hzh : (∑ e ∈ Sv, z e) ⬝ᵥ h = ∑ e ∈ Sv, b e := by rw [dotProduct_comm, hhz]
        have hzz : (∑ e ∈ Sv, z e) ⬝ᵥ (∑ e ∈ Sv, z e) = ∑ e ∈ Sv, b e := by
          rw [hsum_dot Sv z]
          refine Finset.sum_congr rfl fun e₁ h1 => ?_
          rw [dotProduct_sum, Finset.sum_eq_single e₁]
          · exact (hb e₁).2.1
          · intro e₂ h2 hne
            exact hz_orth e₁ e₂ ⟨hne.symm, v, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
          · intro hnot; exact (hnot h1).elim
        rw [hhz, hzh, hzz]; ring
      rw [Finset.sum_congr rfl fun v _ => hv_eval v, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      congr 1
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases e with ⟨e₀, heQ⟩; induction e₀ using Sym2.ind with | h u w =>
      have huw : u ≠ w := Q.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heQ)
      rw [← Finset.sum_filter]
      have hset : Finset.univ.filter (fun v : V => v ∈ s(u, w)) = {u, w} := by ext v; simp [Sym2.mem_iff]
      rw [hset, Finset.sum_pair huw]; ring
    have hcomb : (1 : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 2 * ∑ e, b e) := by
      rw [hr_eval] at hup; linarith
    have hdiv : 1 / (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) - 2 * ∑ e, b e := by
      rw [div_le_iff₀ hn_Rpos]; linarith
    linarith
  · have : IsEmpty {e : Sym2 V // e ∈ Q.edgeFinset} := not_nonempty_iff.mp hne
    rw [LovaszTheta.lovaszThetaPrimal_empty]
    have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
    have hdiv1 : 1 / (Fintype.card V : ℝ) ≤ 1 := by rw [div_le_iff₀ hn_Rpos]; linarith
    linarith

/-- **Odd-Order Line-Graph Multi-Level Contraction Hierarchy:**
For every odd-order almost-bipartite graph `H` on `2 * k + 1` vertices and every level
`1 ≤ t ≤ k`, iterating neighborhood conditioning `(t - 1)` times yields
`las(L(H), t) ≤ k + 1/2 - 1 / (2 * (2k + 3 - 2t))`,
strictly tightening with each level `t`.
*(Note: the `IsAlmostBipartite H` hypothesis is sharp and necessary at `t = 1`, as witnessed by
`K₅` below where `ϑ'(L(K₅)) = ϑ(L(K₅)) = 5/2 > 12/5`.)* -/
theorem lasserre_oddLineGraph_level_t_bound :
    ∀ {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      {k : ℕ} (_hcard : Fintype.card V = 2 * k + 1)
      (_hab : IsAlmostBipartite H) (_ht1 : 1 ≤ t) (_htk : t ≤ k),
      lasserreIndepOpt (lineGraph H) t ≤
        (k : ℝ) + 1 / 2 - 1 / (2 * ((2 * k + 3 - 2 * t : ℕ) : ℝ)) := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _ ht1 _; omega
  | succ m ih =>
    intro V _ _ H k hcard hab _ hmk
    by_cases hm0 : m = 0
    · subst hm0
      rw [lasserreIndepOpt_one_eq_lovaszTheta]
      have hpar := lovaszTheta_lineGraph_le_of_almostBipartite ⟨k, hcard⟩ hab
      have hsub : 2 * k + 3 - 2 * 1 = 2 * k + 1 := by omega
      rw [hsub]
      rw [hcard] at hpar
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; rfl
      have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      rw [hcast] at hpar ⊢
      have heq : (2 * (k : ℝ) + 1 - 1 / (2 * (k : ℝ) + 1)) / 2 =
          (k : ℝ) + 1 / 2 - 1 / (2 * (2 * (k : ℝ) + 1)) := by
        field_simp [ne_of_gt hpos]
      linarith
    · have hm1 : 1 ≤ m := by omega
      have h2le : 2 ≤ m + 1 := by omega
      have hk2 : 2 ≤ k := by omega
      let k' : ℕ := k - 1
      let d : ℕ := 2 * k' + 3 - 2 * m
      have hd_eq : d = 2 * k + 3 - 2 * (m + 1) := by dsimp only [d, k']; omega
      have hd_pos : 1 ≤ d := by dsimp only [d, k']; omega
      let B : ℝ := (k' : ℝ) + 1 / 2 - 1 / (2 * (d : ℝ))
      have hB_nn : 0 ≤ B := by
        dsimp only [B]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hinv : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hk'0 : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
        linarith
      have hcond : lasserreIndepOpt (lineGraph H) (m + 1) ≤ 1 + B := by
        refine lasserreIndepOpt_le_one_add_of_forall_nonNbr (lineGraph H) h2le hB_nn fun e => ?_
        rcases e with ⟨e₀, he⟩
        induction e₀ using Sym2.ind with | h u v =>
        have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have huv : u ≠ v := H.ne_of_adj hadj
        let S : Set V := {x : V | x ≠ u ∧ x ≠ v}
        have hcardS : Fintype.card S = 2 * k' + 1 := by
          have hc2 := card_delete_two_verts huv
          change Fintype.card S + 2 = Fintype.card V at hc2
          dsimp only [k']; omega
        have hSne : S.Nonempty := by
          have hposS : 0 < Fintype.card S := by omega
          have : Nonempty S := Fintype.card_pos_iff.mp hposS
          obtain ⟨⟨x, hx⟩⟩ := this
          exact ⟨x, hx⟩
        have habS : IsAlmostBipartite (H.induce S) := hab.induce hSne
        rw [show (m + 1) - 1 = m by omega]
        rw [lasserreIndepOpt_congr (lineGraph_nonClosedNbr_iso H u v he) m]
        exact ih (H.induce S) hcardS habS hm1 (by dsimp only [k']; omega)
      have h1B : 1 + B = (k : ℝ) + 1 / 2 - 1 / (2 * ((2 * k + 3 - 2 * (m + 1) : ℕ) : ℝ)) := by
        dsimp only [B]
        rw [hd_eq]
        have hkR : (k' : ℝ) = (k : ℝ) - 1 := by
          dsimp only [k']; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hkR]; ring
      linarith

/-- **Universal Exact Level-`k` Collapse for ALL Odd-Order Line Graphs:**
For EVERY finite simple graph `H` on `2 * k + 1` vertices (`k ≥ 1`, without any
almost-bipartiteness assumption), `las(L(H), k) = m(H) ≤ k` (and `las_+(L(H), k) = m(H) ≤ k`). -/
theorem lasserre_oddLineGraph_level_k_eq_matchingNumber
    (H : SimpleGraph V) {k : ℕ} (hcard : Fintype.card V = 2 * k + 1) (hk : 1 ≤ k) :
    lasserreIndepOpt (lineGraph H) k = (BlossomMatching.matchingNumber H : ℝ) ∧
    lasserreNNIndepOpt (lineGraph H) k = (BlossomMatching.matchingNumber H : ℝ) ∧
    lasserreIndepOpt (lineGraph H) k ≤ (k : ℝ) := by
  have hm_le : BlossomMatching.matchingNumber H ≤ k := by
    obtain ⟨M, hM, hMcard⟩ := BlossomMatching.exists_isMaxMatching H
    have h2 := hM.two_mul_card_le
    omega
  have hα_le : IndependentSets.indepNum (lineGraph H) ≤ k := by
    rw [indepNum_lineGraph_eq_matchingNumber]; exact hm_le
  have h1 : lasserreIndepOpt (lineGraph H) k = (BlossomMatching.matchingNumber H : ℝ) := by
    rw [lasserreIndepOpt_exact_at_alpha (lineGraph H) hk hα_le, indepNum_lineGraph_eq_matchingNumber]
  have h2 : lasserreNNIndepOpt (lineGraph H) k = (BlossomMatching.matchingNumber H : ℝ) := by
    rw [lasserreNNIndepOpt_exact_at_alpha (lineGraph H) hk hα_le, indepNum_lineGraph_eq_matchingNumber]
  exact ⟨h1, h2, by rw [h1]; exact_mod_cast hm_le⟩

/-- Helper isomorphism from the 10-element ordered-pair graph on `Fin 5` to `lineGraph H` for
any complete graph `H` on `Fin 5` (avoids `Classical.propDecidable` vs `Top.adjDecidable` mismatch). -/
private noncomputable def complete5_lineGraph_iso (H : SimpleGraph (Fin 5))
    (hH : ∀ u v : Fin 5, H.Adj u v ↔ u ≠ v) :
    let E0 := {p : Fin 5 × Fin 5 // p.1 < p.2}
    ({ Adj := fun (a b : E0) => a ≠ b ∧
        (a.1.1 = b.1.1 ∨ a.1.1 = b.1.2 ∨ a.1.2 = b.1.1 ∨ a.1.2 = b.1.2)
       symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rcases h with h | h | h | h <;> simp [h]⟩⟩
       loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ } : SimpleGraph E0) ≃g lineGraph H := by
  let E0 := {p : Fin 5 × Fin 5 // p.1 < p.2}
  let L5 : SimpleGraph E0 :=
    { Adj := fun a b => a ≠ b ∧
        (a.1.1 = b.1.1 ∨ a.1.1 = b.1.2 ∨ a.1.2 = b.1.1 ∨ a.1.2 = b.1.2)
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rcases h with h | h | h | h <;> simp [h]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let toEdge : E0 → {e : Sym2 (Fin 5) // e ∈ H.edgeFinset} := fun a =>
    ⟨s(a.1.1, a.1.2), SimpleGraph.mem_edgeFinset.mpr ((hH _ _).mpr (ne_of_lt a.2))⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨fun a b heq => ?_, fun ⟨e₀, he⟩ => ?_⟩
    · have hs := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · exfalso; have := a.2; have := b.2; omega
    · induction e₀ using Sym2.ind with | h u v =>
      have huv : u ≠ v := (hH _ _).mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨⟨(u, v), hlt⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(v, u), hgt⟩, Subtype.ext Sym2.eq_swap⟩
  exact
    { toEquiv := Equiv.ofBijective toEdge hbij
      map_rel_iff' := fun {a b} => by
        change (lineGraph H).Adj (toEdge a) (toEdge b) ↔ L5.Adj a b
        simp only [lineGraph, L5, toEdge, ne_eq, Subtype.mk.injEq]
        constructor
        · rintro ⟨hne, v, hv1, hv2⟩
          refine ⟨fun h => hne (by rw [h]), ?_⟩
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h <;> simp [h]
        · rintro ⟨hne, hv⟩
          refine ⟨fun h => hne (hbij.1 (Subtype.ext h)), ?_⟩
          rcases hv with h | h | h | h
          · exact ⟨a.1.1, by simp, by simp [h]⟩
          · exact ⟨a.1.1, by simp, by simp [h]⟩
          · exact ⟨a.1.2, by simp, by simp [h]⟩
          · exact ⟨a.1.2, by simp, by simp [h]⟩ }

/-- **Sharpness Witness on `K₅` (`ϑ'(L(K₅)) = ϑ(L(K₅)) = 5/2 > 12/5`):**
Explicit Petersen-graph primal matrix `B = (1/20)(2 I + A_P)` proving `ϑ'(L(K₅)) = ϑ(L(K₅)) = 5/2`,
strictly exceeding the almost-bipartite parity bound `(5 - 1/5) / 2 = 12 / 5` at `k = 2, t = 1`. -/
theorem lovaszTheta_lineGraph_K5_eq_five_halves :
    LovaszTheta.schrijverTheta (lineGraph (⊤ : SimpleGraph (Fin 5))) = 5 / 2 ∧
    LovaszTheta.lovaszTheta (lineGraph (⊤ : SimpleGraph (Fin 5))) = 5 / 2 ∧
    (2 : ℝ) + 1 / 2 - 1 / (2 * ((2 * 2 + 3 - 2 * 1 : ℕ) : ℝ)) <
      LovaszTheta.lovaszTheta (lineGraph (⊤ : SimpleGraph (Fin 5))) := by
  let E0 := {p : Fin 5 × Fin 5 // p.1 < p.2}
  let L5 : SimpleGraph E0 :=
    { Adj := fun a b => a ≠ b ∧
        (a.1.1 = b.1.1 ∨ a.1.1 = b.1.2 ∨ a.1.2 = b.1.1 ∨ a.1.2 = b.1.2)
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rcases h with h | h | h | h <;> simp [h]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let isoK5 : L5 ≃g lineGraph (⊤ : SimpleGraph (Fin 5)) :=
    complete5_lineGraph_iso (⊤ : SimpleGraph (Fin 5)) (fun _ _ => Iff.rfl)
  -- Petersen adjacency on `E0`: `1` iff the two pairs are vertex-disjoint, `0` otherwise.
  let disj : E0 → E0 → Bool := fun a b =>
    (a.1.1 != b.1.1) && (a.1.1 != b.1.2) && (a.1.2 != b.1.1) && (a.1.2 != b.1.2)
  let AP : Matrix E0 E0 ℝ := Matrix.of fun a b => if disj a b = true then 1 else 0
  let M : Matrix E0 E0 ℝ := (2 : ℝ) • (1 : Matrix E0 E0 ℝ) + AP
  let J : Matrix E0 E0 ℝ := SpectralGap.allOnesMat E0
  let N : Matrix E0 E0 ℝ := M - (1 / 5 : ℝ) • J
  have hcardE : Fintype.card E0 = 10 := by decide
  have hdisj_sym : ∀ a b : E0, disj a b = disj b a := by decide
  have hdisj_self : ∀ a : E0, disj a a = false := by decide
  have hAP_sym : APᵀ = AP := by
    ext a b; simp [AP, hdisj_sym b a]
  have hM_sym : Mᵀ = M := by
    simp only [M, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hAP_sym]
  have hJ_sym : Jᵀ = J := by ext a b; simp [J, SpectralGap.allOnesMat]
  have hN_sym : Nᵀ = N := by
    simp only [N, Matrix.transpose_sub, Matrix.transpose_smul, hM_sym, hJ_sym]
  have hrow_AP : ∀ a : E0, ∑ b : E0, AP a b = 3 := by
    intro a
    have hcnt : (Finset.univ.filter fun b : E0 => disj a b = true).card = 3 := by
      revert a; decide
    have hrew : ∑ b : E0, AP a b =
        ((Finset.univ.filter fun b : E0 => disj a b = true).card : ℝ) := by
      simp only [AP, Matrix.of_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrew, hcnt]; norm_num
  have hAP_sq : AP * AP = (2 : ℝ) • (1 : Matrix E0 E0 ℝ) + J - AP := by
    ext a b
    have hcnt : ∀ x y : E0,
        (Finset.univ.filter fun c : E0 => disj x c = true ∧ disj c y = true).card =
        if x = y then 3 else if disj x y = true then 0 else 1 := by
      decide
    have hmul : (AP * AP) a b =
        ((Finset.univ.filter fun c : E0 => disj a c = true ∧ disj c b = true).card : ℝ) := by
      calc (AP * AP) a b
          = ∑ c : E0, (if disj a c = true then (1 : ℝ) else 0) *
              (if disj c b = true then (1 : ℝ) else 0) := by
              simp [Matrix.mul_apply, AP]
        _ = ∑ c : E0, if disj a c = true ∧ disj c b = true then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun c _ => by cases disj a c <;> cases disj c b <;> simp
        _ = ((Finset.univ.filter fun c : E0 => disj a c = true ∧ disj c b = true).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hmul, hcnt a b]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      J, SpectralGap.allOnesMat, AP, Matrix.of_apply, smul_eq_mul]
    by_cases h1 : a = b
    · subst h1; simp [hdisj_self a]; norm_num
    · cases h2 : disj a b <;> simp [h1]
  have hMJ : M * J = (5 : ℝ) • J := by
    ext a b
    simp only [Matrix.mul_apply, M, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      SpectralGap.allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib,
      hrow_AP a]
    have h1 : ∑ x : E0, (2 : ℝ) * (if a = x then 1 else 0) = 2 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [h1]; norm_num
  have hJM : J * M = (5 : ℝ) • J := by
    have := congrArg Matrix.transpose hMJ
    simpa [Matrix.transpose_mul, hM_sym, hJ_sym] using this
  have hJJ : J * J = (10 : ℝ) • J := by
    ext a b
    simp only [Matrix.mul_apply, J, SpectralGap.allOnesMat, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, hcardE, nsmul_eq_mul]
    norm_num
  have hM_sq : M * M = (3 : ℝ) • M + J := by
    have h1 : M * M = (4 : ℝ) • (1 : Matrix E0 E0 ℝ) + (4 : ℝ) • AP + AP * AP := by
      dsimp only [M]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1, hAP_sq]
    ext i j
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h3M : (3 : ℝ) • M = Nᵀ * N + (3 / 5 : ℝ) • J := by
    rw [hN_sym]
    have hN2 : N * N = M * M - (1 / 5 : ℝ) • (M * J) - (1 / 5 : ℝ) • (J * M) +
        ((1 / 5 : ℝ) * (1 / 5 : ℝ)) • (J * J) := by
      dsimp only [N]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hN2, hM_sq, hMJ, hJM, hJJ]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hM_psd : M.PosSemidef := by
    have hNtN : (Nᵀ * N).PosSemidef := by
      have h := posSemidef_conj (LovaszTheta.posSemidef_one (V := E0)) N
      simpa using h
    have h3M_psd : ((3 : ℝ) • M).PosSemidef := by
      rw [h3M]
      exact LovaszTheta.posSemidef_add hNtN
        (LovaszTheta.posSemidef_smul (by norm_num) LovaszTheta.posSemidef_allOnesMat)
    have hscaled := LovaszTheta.posSemidef_smul (by norm_num : (0 : ℝ) ≤ 1 / 3) h3M_psd
    rwa [smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul] at hscaled
  let B : Matrix E0 E0 ℝ := (1 / 20 : ℝ) • M
  have hB_schr : LovaszTheta.IsSchrijverFeasible L5 B := by
    refine ⟨⟨LovaszTheta.posSemidef_smul (by norm_num) hM_psd, ?_, ?_⟩, ?_⟩
    · simp only [B, M, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Matrix.trace_one, hcardE]
      have htrAP : AP.trace = 0 := by
        simp only [Matrix.trace, Matrix.diag, AP, Matrix.of_apply]
        exact Finset.sum_eq_zero fun a _ => by simp [hdisj_self a]
      rw [htrAP]; norm_num
    · intro a b ⟨hne, hv⟩
      have hnd : disj a b = false := by
        dsimp only [disj]
        rcases hv with h | h | h | h <;> simp [h]
      simp [B, M, AP, hne, hnd]
    · intro a b
      simp only [B, M, AP, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul]
      split_ifs <;> norm_num
  have hB_sum : ∑ a : E0, ∑ b : E0, B a b = 5 / 2 := by
    have hMsum : ∑ a : E0, ∑ b : E0, M a b = 50 := by
      have h1 : ∀ a : E0, ∑ b : E0, M a b = 5 := fun a => by
        simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Finset.sum_add_distrib, hrow_AP a]
        have hdiag : ∑ b : E0, (2 : ℝ) * (if a = b then 1 else 0) = 2 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact (h (Finset.mem_univ a)).elim
        rw [hdiag]; norm_num
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ, hcardE, nsmul_eq_mul]
      norm_num
    simp only [B, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hMsum]
    norm_num
  have hge_schr_L5 : (5 / 2 : ℝ) ≤ LovaszTheta.schrijverTheta L5 :=
    le_csSup (LovaszTheta.schrijverTheta_bddAbove L5) ⟨B, hB_schr, hB_sum.symm⟩
  have hschr_congr : LovaszTheta.schrijverTheta L5 =
      LovaszTheta.schrijverTheta (lineGraph (⊤ : SimpleGraph (Fin 5))) := by
    rw [← lasserreNNIndepOpt_one_eq_schrijverTheta, ← lasserreNNIndepOpt_one_eq_schrijverTheta]
    exact lasserreNNIndepOpt_congr isoK5 1
  have hge_schr : (5 / 2 : ℝ) ≤ LovaszTheta.schrijverTheta (lineGraph (⊤ : SimpleGraph (Fin 5))) :=
    hschr_congr ▸ hge_schr_L5
  have hle_lov : LovaszTheta.lovaszTheta (lineGraph (⊤ : SimpleGraph (Fin 5))) ≤ 5 / 2 := by
    simpa using lovaszTheta_lineGraph_le_half_card (⊤ : SimpleGraph (Fin 5))
  have hschr_le := LovaszTheta.schrijverTheta_le_lovaszTheta (lineGraph (⊤ : SimpleGraph (Fin 5)))
  have hschr_eq : LovaszTheta.schrijverTheta (lineGraph (⊤ : SimpleGraph (Fin 5))) = 5 / 2 := by linarith
  have hlov_eq : LovaszTheta.lovaszTheta (lineGraph (⊤ : SimpleGraph (Fin 5))) = 5 / 2 := by linarith
  exact ⟨hschr_eq, hlov_eq, by rw [hlov_eq]; norm_num⟩

/-- **General Line-Graph Level-2 Ratio Transfer (`ϑ`):**
If `H` has `1 ≤ m(H)` and every edge-endpoint deletion `H - {u, v}` satisfies
`ϑ(L(H - {u, v})) ≤ c * m(H - {u, v})` (`0 ≤ c`), then
`las(L(H), 2) ≤ c * m(H) - (c - 1)`. -/
theorem lasserre_lineGraph_level2_of_theta_ratio (H : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (hm : 1 ≤ BlossomMatching.matchingNumber H)
    (hratio : ∀ (u v : V), H.Adj u v →
      LovaszTheta.lovaszTheta (lineGraph (H.induce {x : V | x ≠ u ∧ x ≠ v})) ≤
        c * (BlossomMatching.matchingNumber (H.induce {x : V | x ≠ u ∧ x ≠ v}) : ℝ)) :
    lasserreIndepOpt (lineGraph H) 2 ≤ c * (BlossomMatching.matchingNumber H : ℝ) - (c - 1) := by
  let B : ℝ := c * ((BlossomMatching.matchingNumber H : ℝ) - 1)
  have hmR : (1 : ℝ) ≤ (BlossomMatching.matchingNumber H : ℝ) := by exact_mod_cast hm
  have hB_nn : 0 ≤ B := mul_nonneg hc (by linarith)
  have hcond : lasserreIndepOpt (lineGraph H) 2 ≤ 1 + B := by
    refine lasserreIndepOpt_two_le_one_add_of_forall_lovaszTheta_nonNbr (lineGraph H) hB_nn fun e => ?_
    rcases e with ⟨e₀, he⟩
    induction e₀ using Sym2.ind with | h u v =>
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    rw [LovaszTheta.lovaszTheta_congr (lineGraph_nonClosedNbr_iso H u v he)]
    have hm_del := matchingNumber_delete_edge_endpoints_le hadj
    have hm_delR : (BlossomMatching.matchingNumber (H.induce {x : V | x ≠ u ∧ x ≠ v}) : ℝ) ≤
        (BlossomMatching.matchingNumber H : ℝ) - 1 := by
      have h1 : (BlossomMatching.matchingNumber (H.induce {x : V | x ≠ u ∧ x ≠ v}) : ℝ) + 1 ≤
          (BlossomMatching.matchingNumber H : ℝ) := by exact_mod_cast hm_del
      linarith
    exact (hratio u v hadj).trans (mul_le_mul_of_nonneg_left hm_delR hc)
  dsimp only [B] at hcond
  linarith

/-- **General Line-Graph Level-2 Ratio Transfer (`ϑ'`):**
If `H` has `1 ≤ m(H)` and every edge-endpoint deletion `H - {u, v}` satisfies
`ϑ'(L(H - {u, v})) ≤ c * m(H - {u, v})` (`0 ≤ c`), then
`las_+(L(H), 2) ≤ c * m(H) - (c - 1)`. -/
theorem lasserreNN_lineGraph_level2_of_schrijver_ratio (H : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (hm : 1 ≤ BlossomMatching.matchingNumber H)
    (hratio : ∀ (u v : V), H.Adj u v →
      LovaszTheta.schrijverTheta (lineGraph (H.induce {x : V | x ≠ u ∧ x ≠ v})) ≤
        c * (BlossomMatching.matchingNumber (H.induce {x : V | x ≠ u ∧ x ≠ v}) : ℝ)) :
    lasserreNNIndepOpt (lineGraph H) 2 ≤ c * (BlossomMatching.matchingNumber H : ℝ) - (c - 1) := by
  let B : ℝ := c * ((BlossomMatching.matchingNumber H : ℝ) - 1)
  have hmR : (1 : ℝ) ≤ (BlossomMatching.matchingNumber H : ℝ) := by exact_mod_cast hm
  have hB_nn : 0 ≤ B := mul_nonneg hc (by linarith)
  have hcond : lasserreNNIndepOpt (lineGraph H) 2 ≤ 1 + B := by
    refine lasserreNNIndepOpt_two_le_one_add_of_forall_schrijverTheta_nonNbr (lineGraph H) hB_nn fun e => ?_
    rcases e with ⟨e₀, he⟩
    induction e₀ using Sym2.ind with | h u v =>
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hcongr : LovaszTheta.schrijverTheta
          ((lineGraph H).induce (nonClosedNbr (lineGraph H) ⟨s(u, v), he⟩)) =
        LovaszTheta.schrijverTheta (lineGraph (H.induce {x : V | x ≠ u ∧ x ≠ v})) := by
      rw [← lasserreNNIndepOpt_one_eq_schrijverTheta, ← lasserreNNIndepOpt_one_eq_schrijverTheta]
      exact lasserreNNIndepOpt_congr (lineGraph_nonClosedNbr_iso H u v he) 1
    rw [hcongr]
    have hm_del := matchingNumber_delete_edge_endpoints_le hadj
    have hm_delR : (BlossomMatching.matchingNumber (H.induce {x : V | x ≠ u ∧ x ≠ v}) : ℝ) ≤
        (BlossomMatching.matchingNumber H : ℝ) - 1 := by
      have h1 : (BlossomMatching.matchingNumber (H.induce {x : V | x ≠ u ∧ x ≠ v}) : ℝ) + 1 ≤
          (BlossomMatching.matchingNumber H : ℝ) := by exact_mod_cast hm_del
      linarith
    exact (hratio u v hadj).trans (mul_le_mul_of_nonneg_left hm_delR hc)
  dsimp only [B] at hcond
  linarith

/-- **Unconditional All-Graphs Level-2 Line-Graph Gap:**
For EVERY finite simple graph `H` with `1 ≤ m(H)`:
`las(L(H), 2) ≤ (3 / 2) * m(H) - 1 / 2`. -/
theorem lasserre_lineGraph_level2_le_three_halves_sub_half (H : SimpleGraph V)
    (hm : 1 ≤ BlossomMatching.matchingNumber H) :
    lasserreIndepOpt (lineGraph H) 2 ≤ (3 / 2 : ℝ) * (BlossomMatching.matchingNumber H : ℝ) - 1 / 2 := by
  have h := lasserre_lineGraph_level2_of_theta_ratio H (c := 3 / 2) (by norm_num) hm
    fun u v _ => lovaszTheta_lineGraph_le_three_halves_matchingNumber _
  linarith

/-- **Triangle-Free Line-Graph Level-2 Ratio Transfer (`9/8` & `√5/2`):**
Given level-1 triangle-free line-graph bounds `ϑ(L(Q)) ≤ (9/8) * m(Q)` and
`ϑ'(L(Q)) ≤ (√5/2) * m(Q)` on every triangle-free induced subgraph `Q` of `H` (`1 ≤ m(H)`),
neighborhood conditioning improves both to strict additive-deficit level-2 bounds:
`las(L(H), 2) ≤ (9/8) * m(H) - 1/8` and `las_+(L(H), 2) ≤ (√5/2) * m(H) - (√5/2 - 1)`. -/
theorem lasserre_triangleFree_lineGraph_level2_bounds (H : SimpleGraph V)
    (htf : H.CliqueFree 3) (hm : 1 ≤ BlossomMatching.matchingNumber H)
    (hϑ : ∀ (S : Set V) [Fintype S] [DecidableEq S], (H.induce S).CliqueFree 3 →
      LovaszTheta.lovaszTheta (lineGraph (H.induce S)) ≤
        (9 / 8 : ℝ) * (BlossomMatching.matchingNumber (H.induce S) : ℝ))
    (hϑ' : ∀ (S : Set V) [Fintype S] [DecidableEq S], (H.induce S).CliqueFree 3 →
      LovaszTheta.schrijverTheta (lineGraph (H.induce S)) ≤
        (Real.sqrt 5 / 2) * (BlossomMatching.matchingNumber (H.induce S) : ℝ)) :
    lasserreIndepOpt (lineGraph H) 2 ≤ (9 / 8 : ℝ) * (BlossomMatching.matchingNumber H : ℝ) - 1 / 8 ∧
    lasserreNNIndepOpt (lineGraph H) 2 ≤
      (Real.sqrt 5 / 2) * (BlossomMatching.matchingNumber H : ℝ) - (Real.sqrt 5 / 2 - 1) := by
  have hind_tf : ∀ S : Set V, (H.induce S).CliqueFree 3 := fun S s ⟨hcl, hsc⟩ =>
    htf (s.image Subtype.val)
      ⟨fun x hx y hy hxy => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hcl ha hb fun h => hxy (congrArg Subtype.val h),
       by rw [Finset.card_image_of_injective _ Subtype.val_injective, hsc]⟩
  refine ⟨?_, ?_⟩
  · have h := lasserre_lineGraph_level2_of_theta_ratio H (c := 9 / 8) (by norm_num) hm
      fun u v _ => hϑ {x : V | x ≠ u ∧ x ≠ v} (hind_tf _)
    linarith
  · exact lasserreNN_lineGraph_level2_of_schrijver_ratio H (c := Real.sqrt 5 / 2)
      (by positivity) hm fun u v _ => hϑ' {x : V | x ≠ u ∧ x ≠ v} (hind_tf _)

end LineGraphContraction

end DATG.Core.LasserreConditioning

