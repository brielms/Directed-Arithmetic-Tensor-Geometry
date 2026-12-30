/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.AcyclicExchange
import DATG.Targets.ES.RescuedSixColorAndGlobalSix
import Mathlib.Tactic

/-!
# DATG.Targets.ES.DeltaSixExactHalf — Full Unconditional Closure: `Δ⁻(D) ≤ 6 ⇒ 2 * q₂(D) ≤ |V|`

Machine-checked Lean 4.35 formalization of Astra #132 Sections 1.2–1.8, closing the Erdős–Székely
half-order quasi-kernel bound unconditionally for every finite loopless sink-free digraph
(allowing arbitrary digons and unbounded out-degrees) with maximum indegree at most six:

> **Main Theorem (`deltaSix_exact_half_quasikernel`):** For every finite loopless sink-free digraph
> `D` (counting incoming arcs of digons) with `Δ⁻(D) ≤ 6`, there exists a 2-step quasi-kernel `Q`
> of `D` satisfying `2 * Q.card ≤ Fintype.card V` (equivalently `2 * D.q2 ≤ Fintype.card V`).

Proof structure following Astra #132 §§1.2–1.8:
1. **§1.2 Minimum QK Reduction & Eqs. (2)–(4):** Reuses `AsymFiveAndWeightedDAG.MinQKDecomp`,
   `partition_eq`, `global_trim`, and `LocalPaletteAndTwoFoldPlanar.target_lemma_global_kp`, plus
   the outside-`Q` indegree bound `inDegOn_outside_Q_bound`, maximal independent enlargement
   preserving direct coverage, and `protected_image_bound_with_witnesses` exporting injective
   positive witnesses for `J`.
2. **§1.3 Iterative Mixed-Heavy Cycle Peeling & Global KP Target:** Peels asymmetric cycles of
   high (`w ≥ 3`) vertices of asymmetric indegree `≤ 1` in the current mixed heavy set; selects the
   three-level lexicographic optimizer `K ⊆ N` maximizing `(|K|, |K ∩ P₁|, |K ∩ P₂|)` via
   `AcyclicExchange.exists_isPrioritizedMaxAcyclic`; builds the fixed asymmetric DAG
   `(R₀ ∩ H) ∪ M₃⁰ ∪ pure4_targets` and sampled universe `B_s` of internal indegree `≤ 3`; applies
   `RescuedSixColorAndGlobalSix.inDegOn_le_three_kp_cover_rescued_3_4` with inclusion floors
   `κ = (1, 2/3, 52/105, 8/21)`.
3. **§1.4 Combined Price Inequality Eq. (5) & Peeled Cycle Payments:** Uses `ε = 2/105`,
   `γ = 212/105`, `a = 317/105`, non-double-spent `J` endpoint reservations, and case analysis on
   every peeled cycle (pure-four, `τ_U = 1` triangle, `τ_U = 2`, `τ_U ≥ 3`).
4. **§1.5 Pointwise Second-Hit Lower Bound Eq. (6):** Combines parent deletion on `U ∩ Q*`,
   broken-cycle insertion on `(C \ breaks) ∪ T'`, and
   `AcyclicExchange.parent_of_selected_cycle_parents_bound` to establish
   `G_N ≥ ℓ(R) + 3(m₃ - c) + 2|X'| + c/2` pointwise for every outcome.
5. **§§1.6–1.7 Two Compressions (`D_s`, `D_w`), Exact Discharging Eq. (8) & Blend Eq. (7):**
   Applies `AcyclicExchange.exists_lifted_acyclic_four_ninths_one_ninth` for `D_s` and
   `AcyclicExchange.exists_lifted_acyclic_quarter` for `D_w`, proves
   `P₀(D_s) ≥ (8/105) m₂ + r/12`, and blends at `θ = 8/317` to deduce `P₀ ≥ ε m₃ + r/1260 ≥ ε m₃`,
   yielding `L ≤ y` and hence `2 * Q.card ≤ Fintype.card V`.
6. **§1.8 Explicit `H₈^{2reg}` Dissolution Certificate:** Certifies that the Neon #112 8-vertex
   2-in-regular witness dissolves cleanly under Eq. (5)–(6) (`≥ 13 > 3 * 317/105`, surplus
   `+414/105 > 0`), even for the locally bad twin-retaining optimizer `K = {0, 1, 2, 4, 7}`.
-/

namespace DATG.Targets.ES.DeltaSixExactHalf

open Finset
open scoped BigOperators Classical
open DATG.Core
open DATG.Core.AcyclicExchange
open DATG.Core.Bridges
open DATG.Targets.ES.BrooksAndPlanar
open DATG.Targets.ES.AsymFiveAndWeightedDAG
open DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
open DATG.Targets.ES.ObligationPruning
open DATG.Targets.ES.RescuedSixColorAndGlobalSix

/-! ## Section 1: Exact Rational Constants, Price Inequalities & Basic Reductions (§§1.2, 1.4) -/

section ConstantsAndBasics

/-- Slack parameter `ε = 2 / 105`. -/
noncomputable def eps : ℝ := 2 / 105

/-- Local-comparison multiplier `γ = 2 + ε = 212 / 105`. -/
noncomputable def gamma : ℝ := 212 / 105

/-- Combined price `a = 1 + γ = 317 / 105`. -/
noncomputable def aPrice : ℝ := 317 / 105

/-- Per-weight-two reserve `b₀ = 8 / 105`. -/
noncomputable def b0 : ℝ := 8 / 105

/-- Blend weight `θ = 8 / 317`. -/
noncomputable def thetaBlend : ℝ := 8 / 317

/-- Exact sampling load price inequality: `f * κ(6 - f) ≥ f - γ` for all `f ≤ 6`,
with equality at `f = 4` (`4 * 52/105 = 208/105 = 4 - 212/105`). -/
private lemma good_load_kappa_bound {f : ℕ} (hf : f ≤ 6) :
    (f : ℝ) - gamma ≤ (if 3 ≤ f then (f : ℝ) * kappaRescued34 (6 - f) else 0) := by
  have : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [gamma, kappaRescued34] <;> norm_num

/-- `κ(d) ≥ 52/105` for all `d ≤ 2`. -/
private lemma kappaRescued34_ge_52_105 {d : ℕ} (hd : d ≤ 2) :
    (52 / 105 : ℝ) ≤ kappaRescued34 d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [kappaRescued34]

/-- `κ(d) ≥ 2/3` for all `d ≤ 1`. -/
private lemma kappaRescued34_ge_two_thirds {d : ℕ} (hd : d ≤ 1) :
    (2 / 3 : ℝ) ≤ kappaRescued34 d := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl <;> norm_num [kappaRescued34]

variable {V : Type*}

private lemma pairwise_disjoint_of_ne {L : List (Finset V)} (hpw : L.Pairwise Disjoint)
    {W U : Finset V} (hW : W ∈ L) (hU : U ∈ L) (hne : W ≠ U) : Disjoint W U := by
  induction L with
  | nil => cases hW
  | cons A rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_r⟩
    rcases List.mem_cons.mp hW with rfl | hWr <;> rcases List.mem_cons.mp hU with rfl | hUr
    · exact False.elim (hne rfl)
    · exact hhead U hUr
    · exact (hhead W hWr).symm
    · exact ih hpw_r hWr hUr

/-- **Eq. (2):** For every heavy vertex `v ∈ d.H`, all incoming arcs from `V \ d.Q`
(including digons and arcs from `A` or `Z`) satisfy `d⁻_{V \ Q}(v) + w(v) + 1 ≤ d⁻_D(v)`. -/
lemma inDegOn_outside_Q_bound {D : HoleRotation.Digraph V} [Fintype V] (d : MinQKDecomp D) :
    ∀ v ∈ d.H, D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ D.inDeg v := by
  intro v hvH
  obtain ⟨p, hpP, hpv⟩ := d.extra_pred v hvH
  let Xv : Finset V := d.X.filter (fun x => d.ex x = v)
  have hsub : D.inNbrsOn (Finset.univ \ d.Q) v ∪ insert p Xv ⊆ D.inNbrs v := fun u hu => by
    rcases Finset.mem_union.mp hu with huN | huQ
    · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huN).2⟩
    · rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
      · have hxX : u ∈ d.X := (Finset.mem_filter.mp huX).1
        exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ d.hex_adj u hxX⟩
  have hdisj : Disjoint (D.inNbrsOn (Finset.univ \ d.Q) v) (insert p Xv) :=
    Finset.disjoint_left.mpr fun u huN huQ => by
      have huNotQ : u ∉ d.Q := (Finset.mem_sdiff.mp (D.mem_inNbrsOn.mp huN).1).2
      rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact huNotQ (d.hPQ hpP)
      · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
  have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
  change (D.inNbrsOn (Finset.univ \ d.Q) v).card + Xv.card + 1 ≤ (D.inNbrs v).card
  omega

/-- Consequence of Eq. (2) under `Δ⁻(D) ≤ 6`: `d⁻_{V \ Q}(v) + w(v) ≤ 5`. -/
lemma inDegOn_outside_Q_le_five_sub {D : HoleRotation.Digraph V} [Fintype V]
    (d : MinQKDecomp D) (hΔ : ∀ v : V, D.inDeg v ≤ 6) {v : V} (hvH : v ∈ d.H) :
    D.inDegOn (Finset.univ \ d.Q) v + d.w v ≤ 5 := by
  have h1 := inDegOn_outside_Q_bound d v hvH
  have h2 := hΔ v
  omega

/-- `D.asym.adj` is strictly oriented. -/
private lemma asym_oriented (D : HoleRotation.Digraph V) (u v : V) :
    D.asym.adj u v → ¬ D.asym.adj v u :=
  fun h1 h2 => h1.2 h2.1

/-- `D.asym.adj` is irreflexive. -/
private lemma asym_irrefl (D : HoleRotation.Digraph V) (v : V) : ¬ D.asym.adj v v :=
  fun h => h.2 h.1

/-- `D.IsIndep S` implies `IsIndepOn D.asym.adj S`. -/
private lemma isIndepOn_asym_of_isIndep {D : HoleRotation.Digraph V} {S : Finset V}
    (hI : D.IsIndep S) : IsIndepOn D.asym.adj S :=
  fun u hu v hv h => hI u hu v hv h.1

/-- Hitting an asymmetric DAG `K_loc ⊆ F` in `F` and enlarging to a **maximal** independent 2-QK
`R₀` of `D[F]` preserving direct coverage `K_loc ⊆ B_F(R₀)`. -/
lemma exists_maximal_indep_qk_covering_asym_acyclic [Fintype V]
    (D : HoleRotation.Digraph V) (F K_loc : Finset V)
    (hKF : K_loc ⊆ F) (hK : IsAcyclicOn D.asym.adj K_loc) :
    ∃ R₀ : Finset V,
      D.IsQuasiKernelOn F 2 R₀ ∧
      K_loc ⊆ D.closedInOn F R₀ ∧
      (∀ v ∈ F, v ∉ R₀ → ∃ r ∈ R₀, D.adj v r ∨ D.adj r v) := by
  obtain ⟨R, hR_sub, hR_ind, hR_abs⟩ := D.exists_quasiKernelOn_two (F \ D.closedInOn F K_loc)
  have hK'_sub : K_loc \ D.inNbrsOnSet F R ⊆ K_loc := Finset.sdiff_subset
  obtain ⟨K₀, hK₀_sub, hK₀_ind, hK₀_abs⟩ :=
    D.exists_kernelOn_of_asym_isAcyclic (K_loc \ D.inNbrsOnSet F R) (hK.mono hK'_sub)
  have hK₀_K : K₀ ⊆ K_loc := hK₀_sub.trans hK'_sub
  have hK₀_F : K₀ ⊆ F := hK₀_K.trans hKF
  have hR_F : R ⊆ F := hR_sub.trans Finset.sdiff_subset
  let R₁ : Finset V := K₀ ∪ R
  have hR₁_F : R₁ ⊆ F := Finset.union_subset hK₀_F hR_F
  have hR₁_ind : D.IsIndep R₁ := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huK | huR <;> rcases Finset.mem_union.mp hv with hvK | hvR
    · exact hK₀_ind u huK v hvK huv
    · exact (Finset.mem_sdiff.mp (hK₀_sub huK)).2
        (Finset.mem_filter.mpr ⟨hK₀_F huK, v, hvR, huv⟩)
    · exact (Finset.mem_sdiff.mp (hR_sub huR)).2
        (D.mem_closedInOn.mpr ⟨hR_F huR, Or.inr ⟨v, hK₀_K hvK, huv⟩⟩)
    · exact hR_ind u huR v hvR huv
  have hK_cov₁ : K_loc ⊆ D.closedInOn F R₁ := by
    intro k hk
    by_cases hkIR : k ∈ D.inNbrsOnSet F R
    · rcases (Finset.mem_filter.mp hkIR).2 with ⟨r, hrR, hkr⟩
      exact D.mem_closedInOn.mpr ⟨hKF hk, Or.inr ⟨r, Finset.mem_union_right K₀ hrR, hkr⟩⟩
    · have hkU : k ∈ K_loc \ D.inNbrsOnSet F R := Finset.mem_sdiff.mpr ⟨hk, hkIR⟩
      exact D.closedInOn_mono Finset.Subset.rfl Finset.subset_union_left
        (D.closedInOn_mono (hK'_sub.trans hKF) Finset.Subset.rfl (hK₀_abs hkU))
  let cands : Finset (Finset V) := F.powerset.filter (fun S => R₁ ⊆ S ∧ D.IsIndep S)
  have hR₁_mem : R₁ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hR₁_F, Finset.Subset.rfl, hR₁_ind⟩
  obtain ⟨R₀, hR₀_mem, hR₀_max⟩ := cands.exists_max_image Finset.card ⟨R₁, hR₁_mem⟩
  rcases Finset.mem_filter.mp hR₀_mem with ⟨hR₀_pow, hR₁_R₀, hR₀_ind⟩
  have hR₀_F : R₀ ⊆ F := Finset.mem_powerset.mp hR₀_pow
  have hK_cov : K_loc ⊆ D.closedInOn F R₀ :=
    hK_cov₁.trans (D.closedInOn_mono Finset.Subset.rfl hR₁_R₀)
  have hR₀_qk : D.IsQuasiKernelOn F 2 R₀ := by
    refine ⟨hR₀_F, hR₀_ind, fun v hvF => ?_⟩
    by_cases hvB : v ∈ D.closedInOn F K_loc
    · rcases (D.mem_closedInOn.mp hvB).2 with hvK | ⟨k, hkK, hvk⟩
      · have hv1 : v ∈ D.iterClosedInOn F 1 R₀ := by
          rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
            Finset.inter_eq_right.mpr hR₀_F]
          exact hK_cov hvK
        exact D.iterClosedInOn_mono_step F (by omega : 1 ≤ 2) R₀ hv1
      · have hk1 : k ∈ D.iterClosedInOn F 1 R₀ := by
          rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
            Finset.inter_eq_right.mpr hR₀_F]
          exact hK_cov hkK
        rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hvF, Or.inr ⟨k, hk1, hvk⟩⟩
    · have hvRem : v ∈ F \ D.closedInOn F K_loc := Finset.mem_sdiff.mpr ⟨hvF, hvB⟩
      exact D.iterClosedInOn_mono Finset.sdiff_subset (Finset.subset_union_right.trans hR₁_R₀) 2
        (hR_abs hvRem)
  have hR₀_max_ind : ∀ v ∈ F, v ∉ R₀ → ∃ r ∈ R₀, D.adj v r ∨ D.adj r v := by
    intro v hvF hvNot
    by_contra hno
    push Not at hno
    have hins_ind : D.IsIndep (insert v R₀) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haR <;> rcases Finset.mem_insert.mp hb with rfl | hbR
      · exact D.loopless _ hab
      · exact (hno b hbR).1 hab
      · exact (hno a haR).2 hab
      · exact hR₀_ind a haR b hbR hab
    have hins_mem : insert v R₀ ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvF hR₀_F),
        hR₁_R₀.trans (Finset.subset_insert v R₀), hins_ind⟩
    have hle := hR₀_max (insert v R₀) hins_mem
    rw [Finset.card_insert_of_notMem hvNot] at hle
    omega
  exact ⟨R₀, hR₀_qk, hK_cov, hR₀_max_ind⟩

/-- **Protected Image Bound with Injective Witnesses (Eq. (3)):**
Same construction as `MinQKDecomp.protected_image_bound`, also exporting an injective witness map
`wit : J → (T ∩ I_F(R₀)) \ (T ∩ I_F(R₀ ∩ T))` with `D.adj (wit e) e` for every `e ∈ J`. -/
private lemma protected_image_bound_with_witnesses [Fintype V] {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) {R₀ : Finset V} (hR₀ : D.IsQuasiKernelOn d.F 2 R₀) :
    ∃ (J W : Finset V) (wit : V → V),
      J ⊆ d.Z ∩ R₀ ∧
      W ⊆ d.Z ∩ R₀ ∧
      Disjoint J W ∧
      W = ((d.Z ∩ R₀) \ J) ∩ D.inNbrsOnSet d.F (d.Good R₀) ∧
      Set.InjOn wit J ∧
      (∀ e ∈ J, wit e ∈ (d.T ∩ D.inNbrsOnSet d.F R₀) \ (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)) ∧
        D.adj (wit e) e) ∧
      d.E R₀ + d.τ R₀ + (d.H_A R₀).card + (d.Z \ R₀).card ≤ d.y ∧
      d.E R₀ + d.τ R₀ ≤ J.card + (d.Z \ R₀).card + (d.Bad R₀).card + W.card := by
  rcases hR₀ with ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  have hEq3_full : d.E R₀ + d.τ R₀ + (d.U R₀).card ≤ (R₀ ∩ d.Z).card := by
    have hEx := (two_layer_rs_exchange D d.hQ d.hPQ d.hPA
      (R := R₀) (S := (∅ : Finset V)) (X_drop := d.X ∩ D.iterClosedIn 2 R₀)
      hR₀_F (Finset.empty_subset _)
      (by simpa using hR₀_ind) Finset.inter_subset_left
      (by simp) (Finset.empty_subset _)
      (fun _ ha => False.elim (Finset.notMem_empty _ ha))
      (fun x hx w hw hxw => by
        rw [Finset.union_empty] at hw
        have hx1 : x ∈ D.iterClosedIn 1 R₀ := by
          rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, hw, hxw⟩
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hx).1, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R₀ hx1⟩))
      (fun v hv => by
        rw [Finset.union_empty]
        exact D.iterClosedInOn_mono (Finset.subset_univ d.F) Finset.Subset.rfl 2
          (hR₀_abs (Finset.mem_filter.mp hv).1))).2 d.hQ_min
    simp only [Finset.union_empty, Finset.card_empty, add_zero] at hEx
    have hX := d.X_drop_ge_sum_w_D₀ (R₀ := R₀) (R := R₀) Finset.inter_subset_right
    have hsum := d.sum_w_D₀ hR₀_F hR₀_ind
    have hsplit := d.R_card_split_T_Z hR₀_F
    change (d.U R₀).card + (d.X ∩ D.iterClosedIn 2 R₀).card ≤ R₀.card at hEx
    omega
  have hZ_split : (R₀ ∩ d.Z).card + (d.Z \ R₀).card = d.Z.card := by
    rw [Finset.inter_comm, add_comm]
    exact Finset.card_sdiff_add_card_inter d.Z R₀
  have hEq3b : d.E R₀ + d.τ R₀ + (d.H_A R₀).card + (d.Z \ R₀).card ≤ d.y := by
    have hHA := d.H_A_card_le R₀
    dsimp only [MinQKDecomp.y]; omega
  let I_R₀ : Finset V := d.T ∩ D.inNbrsOnSet d.F R₀
  let I_R₀T : Finset V := d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)
  let S₁ : Finset V := I_R₀ \ I_R₀T
  have hex_j : ∀ v ∈ S₁, ∃ r ∈ d.Z ∩ R₀, D.adj v r := by
    intro v hvS₁
    rcases Finset.mem_sdiff.mp hvS₁ with ⟨hvI, hvNotIT⟩
    rcases Finset.mem_inter.mp hvI with ⟨hvT, hvIn⟩
    rcases (Finset.mem_filter.mp hvIn).2 with ⟨r, hrR₀, hvr⟩
    have hrNotT : r ∉ d.T := fun hrT => hvNotIT (Finset.mem_inter.mpr
      ⟨hvT, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvIn).1, r,
        Finset.mem_inter.mpr ⟨hrR₀, hrT⟩, hvr⟩⟩)
    exact ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hR₀_F hrR₀, hrNotT⟩, hrR₀⟩, hvr⟩
  let f₁ : V → V := fun v => if hv : v ∈ S₁ then (hex_j v hv).choose else v
  let J : Finset V := S₁.image f₁
  have hJ_sub : J ⊆ d.Z ∩ R₀ := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hvS₁, rfl⟩
    simp only [f₁, hvS₁, ↓reduceDIte]
    exact (hex_j v hvS₁).choose_spec.1
  let wit : V → V := fun e =>
    if he : e ∈ J then (Finset.mem_image.mp he).choose else e
  have hwit_spec : ∀ e ∈ J, wit e ∈ S₁ ∧ D.adj (wit e) e := by
    intro e he
    simp only [wit, he, ↓reduceDIte]
    have hsp := (Finset.mem_image.mp he).choose_spec
    have hvS₁ : (Finset.mem_image.mp he).choose ∈ S₁ := hsp.1
    have hfe : f₁ (Finset.mem_image.mp he).choose = e := hsp.2
    refine ⟨hvS₁, ?_⟩
    have hadj : D.adj (Finset.mem_image.mp he).choose (f₁ (Finset.mem_image.mp he).choose) := by
      simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_j _ hvS₁).choose_spec.2
    rwa [hfe] at hadj
  have hwit_inj : Set.InjOn wit J := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁' : e₁ ∈ J := Finset.mem_coe.mp he₁
    have he₂' : e₂ ∈ J := Finset.mem_coe.mp he₂
    simp only [wit, he₁', he₂', ↓reduceDIte] at heq
    have h1 := (Finset.mem_image.mp he₁').choose_spec.2
    have h2 := (Finset.mem_image.mp he₂').choose_spec.2
    rw [← h1, ← h2, heq]
  have hD₀_cov_TJ : d.D₀ R₀ ⊆ D.closedInOn d.F ((R₀ ∩ d.T) ∪ J) := by
    intro v hvD₀
    rcases Finset.mem_inter.mp hvD₀ with ⟨hvT, hvB⟩
    rcases (D.mem_closedInOn.mp hvB).2 with hvR₀ | ⟨r, hrR₀, hvr⟩
    · exact D.mem_closedInOn.mpr ⟨hR₀_F hvR₀, Or.inl (Finset.mem_union_left J (Finset.mem_inter.mpr ⟨hvR₀, hvT⟩))⟩
    · by_cases hvIT : v ∈ I_R₀T
      · rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvIT).2).2 with ⟨r', hr'RT, hvr'⟩
        exact D.mem_closedInOn.mpr ⟨d.T_subset_F hvT, Or.inr ⟨r', Finset.mem_union_left J hr'RT, hvr'⟩⟩
      · have hvS₁ : v ∈ S₁ := Finset.mem_sdiff.mpr
          ⟨Finset.mem_inter.mpr ⟨hvT, Finset.mem_filter.mpr ⟨d.T_subset_F hvT, r, hrR₀, hvr⟩⟩, hvIT⟩
        have hadj : D.adj v (f₁ v) := by
          simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_j v hvS₁).choose_spec.2
        exact D.mem_closedInOn.mpr ⟨d.T_subset_F hvT,
          Or.inr ⟨f₁ v, Finset.mem_union_right _ (Finset.mem_image_of_mem f₁ hvS₁), hadj⟩⟩
  have hex_z2 : ∀ v ∈ d.Z \ R₀, ∃ r ∈ R₀, v ∈ D.iterClosedInOn d.F 2 {r} := by
    intro v hv
    have hvF : v ∈ d.F := d.Z_subset_F (Finset.mem_sdiff.mp hv).1
    have hv2 := hR₀_abs hvF
    rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hv2
    rcases hv2.2 with hv1 | ⟨u, hu1, hvu⟩
    · rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hv1
      rcases hv1.2 with hv0 | ⟨r, hr0, hvr⟩
      · exact False.elim ((Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hv0).2)
      · have hrR₀ : r ∈ R₀ := (Finset.mem_inter.mp hr0).2
        refine ⟨r, hrR₀, D.iterClosedInOn_mono_step d.F (by omega : 1 ≤ 2) {r} ?_⟩
        rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hvF, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hR₀_F hrR₀, Finset.mem_singleton_self r⟩, hvr⟩⟩
    · rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hu1
      rcases hu1.2 with hu0 | ⟨r, hr0, hur⟩
      · have huR₀ : u ∈ R₀ := (Finset.mem_inter.mp hu0).2
        refine ⟨u, huR₀, D.iterClosedInOn_mono_step d.F (by omega : 1 ≤ 2) {u} ?_⟩
        rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hvF, Or.inr ⟨u, Finset.mem_inter.mpr ⟨hR₀_F huR₀, Finset.mem_singleton_self u⟩, hvu⟩⟩
      · have hrR₀ : r ∈ R₀ := (Finset.mem_inter.mp hr0).2
        refine ⟨r, hrR₀, ?_⟩
        have hu1' : u ∈ D.iterClosedInOn d.F 1 {r} := by
          rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
          exact ⟨hu1.1, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hR₀_F hrR₀, Finset.mem_singleton_self r⟩, hur⟩⟩
        rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hvF, Or.inr ⟨u, hu1', hvu⟩⟩
  let fZ : V → V := fun v =>
    if h1 : ∃ r ∈ R₀, D.adj v r then h1.choose
    else if h2 : v ∈ d.Z \ R₀ then (hex_z2 v h2).choose
    else v
  let Zend : Finset V := (d.Z \ R₀).image fZ
  have hZend_sub : Zend ⊆ R₀ := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
    dsimp only [fZ]
    split_ifs with h1
    · exact h1.choose_spec.1
    · exact (hex_z2 v hv).choose_spec.1
  have hZend_card : Zend.card ≤ (d.Z \ R₀).card := Finset.card_image_le
  have hZ_sdiff_cov : ∀ v ∈ d.Z \ R₀, v ∈ D.iterClosedInOn d.F 2 Zend := by
    intro v hv
    have hvF : v ∈ d.F := d.Z_subset_F (Finset.mem_sdiff.mp hv).1
    have hfZ_mem : fZ v ∈ Zend := Finset.mem_image_of_mem fZ hv
    dsimp only [fZ] at hfZ_mem ⊢
    by_cases h1 : ∃ r ∈ R₀, D.adj v r
    · simp only [h1, ↓reduceDIte] at hfZ_mem
      have h1_spec := h1.choose_spec
      refine D.iterClosedInOn_mono_step d.F (by omega : 1 ≤ 2) Zend ?_
      rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
      exact ⟨hvF, Or.inr ⟨h1.choose, Finset.mem_inter.mpr ⟨hR₀_F h1_spec.1, hfZ_mem⟩, h1_spec.2⟩⟩
    · simp only [h1, hv, ↓reduceDIte] at hfZ_mem
      exact D.iterClosedInOn_mono Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hfZ_mem) 2
        (hex_z2 v hv).choose_spec.2
  let fB : V → V := fun a => if ha : a ∈ d.Bad R₀ then (Finset.mem_filter.mp ha).2.choose else a
  let Bend : Finset V := (d.Bad R₀).image fB
  have hBend_sub : Bend ⊆ R₀ := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    simp only [fB, ha, ↓reduceDIte]
    exact (Finset.mem_filter.mp ha).2.choose_spec.1
  have hBend_card : Bend.card ≤ (d.Bad R₀).card := Finset.card_image_le
  let W : Finset V := ((d.Z ∩ R₀) \ J) ∩ D.inNbrsOnSet d.F (d.Good R₀)
  have hW_sub : W ⊆ d.Z ∩ R₀ := Finset.inter_subset_left.trans Finset.sdiff_subset
  have hdisj_JW : Disjoint J W := Finset.disjoint_left.mpr fun v hvJ hvW =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvW).1).2 hvJ
  let R_prot : Finset V := (R₀ ∩ d.T) ∪ J ∪ Zend ∪ Bend ∪ W
  have hRprot_sub_R₀ : R_prot ⊆ R₀ :=
    Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset
          (Finset.union_subset Finset.inter_subset_left (hJ_sub.trans Finset.inter_subset_right))
          hZend_sub)
        hBend_sub)
      (hW_sub.trans Finset.inter_subset_right)
  have hRprot_F : R_prot ⊆ d.F := hRprot_sub_R₀.trans hR₀_F
  have hRprot_ind : D.IsIndep R_prot := fun a ha b hb =>
    hR₀_ind a (hRprot_sub_R₀ ha) b (hRprot_sub_R₀ hb)
  have hTJ_sub : (R₀ ∩ d.T) ∪ J ⊆ R_prot :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hZend_sub_prot : Zend ⊆ R_prot :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hBend_sub_prot : Bend ⊆ R_prot :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hD₀_cov_prot : d.D₀ R₀ ⊆ D.closedInOn d.F R_prot :=
    hD₀_cov_TJ.trans (D.closedInOn_mono Finset.Subset.rfl hTJ_sub)
  have hT_cov : ∀ v ∈ d.T, v ∈ D.iterClosedIn 2 R_prot := by
    intro v hvT
    have hvF : v ∈ d.F := d.T_subset_F hvT
    by_cases hvB : v ∈ D.closedInOn d.F R₀
    · have hv1 : v ∈ D.iterClosedIn 1 R_prot := by
        rw [D.iterClosedIn_one]
        exact D.closedInOn_mono (Finset.subset_univ d.F) Finset.Subset.rfl
          (hD₀_cov_prot (Finset.mem_inter.mpr ⟨hvT, hvB⟩))
      exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R_prot hv1
    · have hv2 := hR₀_abs hvF
      rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hv2
      rcases hv2.2 with hv1 | ⟨w', hw1, hvw⟩
      · rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
          Finset.inter_eq_right.mpr hR₀_F] at hv1
        exact False.elim (hvB hv1)
      · rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
          Finset.inter_eq_right.mpr hR₀_F] at hw1
        rcases (D.mem_closedInOn.mp hw1).2 with hwR₀ | ⟨r, hrR₀, hwr⟩
        · exact False.elim (hvB (D.mem_closedInOn.mpr ⟨hvF, Or.inr ⟨w', hwR₀, hvw⟩⟩))
        · have hwF : w' ∈ d.F := (D.mem_closedInOn.mp hw1).1
          by_cases hwT : w' ∈ d.T
          · have hw1' : w' ∈ D.iterClosedIn 1 R_prot := by
              rw [D.iterClosedIn_one]
              exact D.closedInOn_mono (Finset.subset_univ d.F) Finset.Subset.rfl
                (hD₀_cov_prot (Finset.mem_inter.mpr ⟨hwT, hw1⟩))
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨w', hw1', hvw⟩
          · have hwNotR₀ : w' ∉ R₀ := fun hwR₀ => hR₀_ind w' hwR₀ r hrR₀ hwr
            have hwZR : w' ∈ d.Z \ R₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwF, hwT⟩, hwNotR₀⟩
            have hex1 : ∃ r' ∈ R₀, D.adj w' r' := ⟨r, hrR₀, hwr⟩
            have hfZ_mem : fZ w' ∈ Zend := Finset.mem_image_of_mem fZ hwZR
            have hfZ_adj : D.adj w' (fZ w') := by
              simp only [fZ, hex1, ↓reduceDIte]; exact hex1.choose_spec.2
            have hw1' : w' ∈ D.iterClosedIn 1 R_prot := by
              rw [D.iterClosedIn_one, D.mem_closedIn]
              exact Or.inr ⟨fZ w', hZend_sub_prot hfZ_mem, hfZ_adj⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨w', hw1', hvw⟩
  have hEx_prot := (two_layer_rs_exchange D d.hQ d.hPQ d.hPA
    (R := R_prot) (S := (∅ : Finset V)) (X_drop := d.X ∩ D.iterClosedIn 2 R_prot)
    hRprot_F (Finset.empty_subset _)
    (by simpa using hRprot_ind) Finset.inter_subset_left
    (by simp) (Finset.empty_subset _)
    (fun _ ha => False.elim (Finset.notMem_empty _ ha))
    (fun x hx w hw hxw => by
      rw [Finset.union_empty] at hw
      have hx1 : x ∈ D.iterClosedIn 1 R_prot := by
        rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, hw, hxw⟩
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R_prot hx1⟩))
    (fun v hv => by
      rw [Finset.union_empty]
      have hvF : v ∈ d.F := (Finset.mem_filter.mp hv).1
      have hnoAct := (Finset.mem_filter.mp hv).2
      by_cases hvT : v ∈ d.T
      · exact hT_cov v hvT
      · have hvZ : v ∈ d.Z := Finset.mem_sdiff.mpr ⟨hvF, hvT⟩
        by_cases hvR₀ : v ∈ R₀
        · by_cases hvJ : v ∈ J
          · exact D.iterClosedIn_mono_step (Nat.zero_le 2) R_prot
              (by rw [D.iterClosedIn_zero]; exact hTJ_sub (Finset.mem_union_right _ hvJ))
          · obtain ⟨a, haA, hva⟩ := d.F_exists_exit_A v hvF
            have haDis_prot : a ∈ d.H_A R_prot := by
              by_contra hnot
              apply hnoAct a _ hva
              refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haA, ?_⟩))
              simpa [MinQKDecomp.H_A, MinQKDecomp.U, MinQKDecomp.A, Finset.union_empty] using hnot
            have haDis : a ∈ d.H_A R₀ := d.H_A_mono hRprot_sub_R₀ haDis_prot
            by_cases haBad : a ∈ d.Bad R₀
            · have hfB_mem : fB a ∈ Bend := Finset.mem_image_of_mem fB haBad
              have hfB_adj : D.adj a (fB a) := by
                simp only [fB, haBad, ↓reduceDIte]; exact (Finset.mem_filter.mp haBad).2.choose_spec.2
              have ha1 : a ∈ D.iterClosedIn 1 R_prot := by
                rw [D.iterClosedIn_one, D.mem_closedIn]
                exact Or.inr ⟨fB a, hBend_sub_prot hfB_mem, hfB_adj⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨a, ha1, hva⟩
            · have haGood : a ∈ d.Good R₀ := Finset.mem_sdiff.mpr ⟨haDis, haBad⟩
              have hvW : v ∈ W := Finset.mem_inter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvZ, hvR₀⟩, hvJ⟩,
                  Finset.mem_filter.mpr ⟨hvF, a, haGood, hva⟩⟩
              exact D.iterClosedIn_mono_step (Nat.zero_le 2) R_prot
                (by rw [D.iterClosedIn_zero]; exact Finset.mem_union_right _ hvW)
        · exact D.iterClosedInOn_mono (Finset.subset_univ d.F) hZend_sub_prot 2
            (hZ_sdiff_cov v (Finset.mem_sdiff.mpr ⟨hvZ, hvR₀⟩)))).2 d.hQ_min
  simp only [Finset.union_empty, Finset.card_empty, add_zero] at hEx_prot
  have hX_prot := d.X_drop_ge_sum_w_D₀ (R₀ := R₀) (R := R_prot) hD₀_cov_prot
  have hsum := d.sum_w_D₀ hR₀_F hR₀_ind
  have hRprot_T_eq : R_prot ∩ d.T = R₀ ∩ d.T := Finset.Subset.antisymm
    (Finset.inter_subset_inter_right hRprot_sub_R₀)
    (Finset.subset_inter (Finset.subset_union_left.trans hTJ_sub) Finset.inter_subset_right)
  have hRprot_split : R_prot.card = (R₀ ∩ d.T).card + (R_prot ∩ d.Z).card := by
    rw [d.R_card_split_T_Z hRprot_F, hRprot_T_eq]
  have hRprotZ_le : (R_prot ∩ d.Z).card ≤ J.card + Zend.card + Bend.card + W.card := by
    have hsub : R_prot ∩ d.Z ⊆ J ∪ Zend ∪ Bend ∪ W := fun v hv => by
      rcases Finset.mem_inter.mp hv with ⟨hvP, hvZ⟩
      rcases Finset.mem_union.mp hvP with h1 | hW
      · rcases Finset.mem_union.mp h1 with h2 | hB
        · rcases Finset.mem_union.mp h2 with h3 | hZe
          · rcases Finset.mem_union.mp h3 with hRT | hJ
            · exact False.elim ((Finset.mem_sdiff.mp hvZ).2 (Finset.mem_inter.mp hRT).2)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hJ))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hZe))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
      · exact Finset.mem_union_right _ hW
    calc (R_prot ∩ d.Z).card
        ≤ (J ∪ Zend ∪ Bend ∪ W).card := Finset.card_le_card hsub
      _ ≤ (J ∪ Zend ∪ Bend).card + W.card := Finset.card_union_le _ _
      _ ≤ (J ∪ Zend).card + Bend.card + W.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ J.card + Zend.card + Bend.card + W.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hEq4 : d.E R₀ + d.τ R₀ ≤ J.card + (d.Z \ R₀).card + (d.Bad R₀).card + W.card := by
    omega
  exact ⟨J, W, wit, hJ_sub, hW_sub, hdisj_JW, rfl, hwit_inj, hwit_spec, hEq3b, hEq4⟩

end ConstantsAndBasics

/-! ## Section 2: Cycle Structure & Iterative Mixed-Heavy Cycle Peeling (§1.3) -/

section MixedHeavyPeeling

variable {V : Type*}

/-- A directed asymmetric cycle `U` of length `≥ 3` with unique predecessor/successor maps. -/
private structure AsymCycleData (D : HoleRotation.Digraph V) (U : Finset V) where
  hcard : 3 ≤ U.card
  prev : V → V
  next : V → V
  hprev_mem : ∀ v ∈ U, prev v ∈ U
  hnext_mem : ∀ v ∈ U, next v ∈ U
  hprev_adj : ∀ v ∈ U, D.asym.adj (prev v) v
  hnext_adj : ∀ v ∈ U, D.asym.adj v (next v)
  hprev_uniq : ∀ u ∈ U, ∀ v ∈ U, D.asym.adj u v → u = prev v
  hnext_prev : ∀ v ∈ U, next (prev v) = v
  hprev_next : ∀ v ∈ U, prev (next v) = v
  hacyc_erase : ∀ b ∈ U, IsAcyclicOn D.asym.adj (U.erase b)
  hinDeg_eq_one : ∀ v ∈ U, inDegOn D.asym.adj U v = 1

/-- Any cycle `U ∈ cyclesOf D.asym.adj S₁` (where `S₁` has internal asymmetric indegree `≤ 1`)
carries a canonical `AsymCycleData D U` structure. -/
private noncomputable def asymCycleDataOfCyclesOf
    (D : HoleRotation.Digraph V) {S₁ U : Finset V}
    (hS₁_in : ∀ v ∈ S₁, inDegOn D.asym.adj S₁ v ≤ 1)
    (hU : U ∈ cyclesOf D.asym.adj S₁) : AsymCycleData D U := by
  have hU_sub : U ⊆ S₁ := by
    rcases Finset.mem_image.mp hU with ⟨x, _, rfl⟩
    exact cycleClass_subset D.asym.adj S₁ x
  have hU_card : 3 ≤ U.card :=
    cyclesOf_card_ge_three_of_oriented (fun a _ b _ => asym_oriented D a b) hS₁_in hU
  have hex_prev : ∀ v : V, ∃ p : V, v ∈ U → p ∈ U ∧ D.asym.adj p v := by
    intro v
    by_cases hv : v ∈ U
    · obtain ⟨p, hp, hadj⟩ := cyclesOf_all_have_pred hS₁_in hU hv
      exact ⟨p, fun _ => ⟨hp, hadj⟩⟩
    · exact ⟨v, fun h => False.elim (hv h)⟩
  let prev : V → V := fun v => (hex_prev v).choose
  have hprev_spec : ∀ v ∈ U, prev v ∈ U ∧ D.asym.adj (prev v) v :=
    fun v hv => (hex_prev v).choose_spec hv
  have hprev_uniq : ∀ u ∈ U, ∀ v ∈ U, D.asym.adj u v → u = prev v := by
    intro u hu v hv huv
    have h1 : u ∈ inNbrsOn D.asym.adj S₁ v := mem_inNbrsOn.mpr ⟨hU_sub hu, huv⟩
    have h2 : prev v ∈ inNbrsOn D.asym.adj S₁ v :=
      mem_inNbrsOn.mpr ⟨hU_sub (hprev_spec v hv).1, (hprev_spec v hv).2⟩
    exact Finset.card_le_one.mp (hS₁_in v (hU_sub hv)) u h1 (prev v) h2
  have hprev_inj : Set.InjOn prev U := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁' : v₁ ∈ U := Finset.mem_coe.mp hv₁
    have hv₂' : v₂ ∈ U := Finset.mem_coe.mp hv₂
    by_contra hne
    set q := prev v₁ with hq_def
    have hqU : q ∈ U := (hprev_spec v₁ hv₁').1
    have hqv₁ : D.asym.adj q v₁ := (hprev_spec v₁ hv₁').2
    have hqv₂ : D.asym.adj q v₂ := heq ▸ (hprev_spec v₂ hv₂').2
    rcases Finset.mem_image.mp hU with ⟨x₀, hx₀, hU_eq⟩
    have hq_x₀ : q ∈ cycleClass D.asym.adj S₁ x₀ := hU_eq ▸ hqU
    have hceq_q : cycleClass D.asym.adj S₁ q = U :=
      (cycleClass_eq_of_mem hS₁_in hx₀ hq_x₀).trans hU_eq
    have hreach_q : ∀ w ∈ U, Relation.ReflTransGen (stepOn D.asym.adj S₁) w q := fun w hw => by
      have hw' : w ∈ cycleClass D.asym.adj S₁ q := hceq_q.symm ▸ hw
      exact (Finset.mem_filter.mp hw').2
    have hex_len : ∀ w ∈ U, ∃ k : ℕ, ∃ f : ℕ → V,
        f 0 = w ∧ f k = q ∧ ∀ i < k, stepOn D.asym.adj S₁ (f i) (f (i + 1)) := by
      intro w hw
      have hr := hreach_q w hw
      clear hw
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, fun _ => q, rfl, rfl, fun i hi => by omega⟩
      | @head a b hab _ ih =>
        obtain ⟨k, f, hf0, hfk, hstep⟩ := ih
        refine ⟨k + 1, fun i => match i with | 0 => a | i + 1 => f i, rfl, hfk, fun i hi => ?_⟩
        cases i with
        | zero => simpa [hf0] using hab
        | succ i => exact hstep i (by omega)
    let GoodLen (k : ℕ) : Prop :=
      ∃ w, (w = v₁ ∨ w = v₂) ∧ ∃ f : ℕ → V,
        f 0 = w ∧ f k = q ∧ ∀ i < k, stepOn D.asym.adj S₁ (f i) (f (i + 1))
    have hexG : ∃ k, GoodLen k := by
      obtain ⟨k, f, hf0, hfk, hstep⟩ := hex_len v₁ hv₁'
      exact ⟨k, v₁, Or.inl rfl, f, hf0, hfk, hstep⟩
    let k₀ := Nat.find hexG
    rcases Nat.find_spec hexG with ⟨w, hw12, f, hf0, hfk, hstep⟩
    have hqw : D.asym.adj q w := hw12.elim (fun h => h ▸ hqv₁) (fun h => h ▸ hqv₂)
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      change f k₀ = q at hfk
      rw [hk0] at hfk
      exact asym_irrefl D q ((hf0.symm.trans hfk) ▸ hqw)
    let Tset : Finset V := (Finset.range (k₀ + 1)).image f
    have hT_sub : Tset ⊆ S₁ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      have hi_le : i ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hlt : i < k₀
      · exact (hstep i hlt).1
      · have hieq : i = k₀ := by omega
        rw [hieq, hfk]
        exact hU_sub hqU
    have hpath_T : ∀ j ≤ k₀, Relation.TransGen (stepOn D.asym.adj Tset) w (f j) ∨ j = 0 := by
      intro j hj
      induction j with
      | zero => exact Or.inr rfl
      | succ j ih =>
        have hlt : j < k₀ := by omega
        have hst : stepOn D.asym.adj Tset (f j) (f (j + 1)) :=
          ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩,
           Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩,
           (hstep j hlt).2.2⟩
        rcases ih (by omega) with htr | h0
        · exact Or.inl (Relation.TransGen.tail htr hst)
        · left; subst h0; rw [← hf0]; exact Relation.TransGen.single hst
    have hw_to_q : Relation.TransGen (stepOn D.asym.adj Tset) w q := by
      rcases hpath_T k₀ le_rfl with htr | h0
      · rwa [hfk] at htr
      · omega
    have hq_T : q ∈ Tset := hfk ▸ Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr (by omega), rfl⟩
    have hw_T : w ∈ Tset := hf0 ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hU_sub_T : U ⊆ Tset := by
      rw [← hceq_q]
      exact cycleClass_subset_of_closedWalk hS₁_in hT_sub (Relation.TransGen.head ⟨hq_T, hw_T, hqw⟩ hw_to_q)
    let w' : V := if w = v₁ then v₂ else v₁
    have hw'_12 : w' = v₁ ∨ w' = v₂ := by dsimp only [w']; split_ifs <;> simp
    have hw'_ne_w : w' ≠ w := by
      dsimp only [w']
      split_ifs with h
      · rw [h]; exact Ne.symm hne
      · rw [hw12.resolve_left h]; exact hne
    have hw'_U : w' ∈ U := hw'_12.elim (fun h => h ▸ hv₁') (fun h => h ▸ hv₂')
    rcases Finset.mem_image.mp (hU_sub_T hw'_U) with ⟨j, hj_rng, hfj_eq⟩
    have hj_le : j ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_rng)
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, hf0] at hfj_eq
      exact hw'_ne_w hfj_eq.symm
    exact Nat.find_min hexG (by omega : k₀ - j < k₀)
      ⟨w', hw'_12, fun i => f (j + i), by simpa using hfj_eq,
       by dsimp only; rw [show j + (k₀ - j) = k₀ by omega, hfk],
       fun i hi => by simpa [Nat.add_assoc] using hstep (j + i) (by omega)⟩
  have hprev_maps : Set.MapsTo prev U U := fun v hv => (hprev_spec v (Finset.mem_coe.mp hv)).1
  have hprev_surj : Set.SurjOn prev U U :=
    Finset.surjOn_of_injOn_of_card_le prev hprev_maps hprev_inj le_rfl
  have hex_next : ∀ u : V, ∃ v : V, u ∈ U → v ∈ U ∧ prev v = u := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨v, hv, hpv⟩ := hprev_surj (Finset.mem_coe.mpr hu)
      exact ⟨v, fun _ => ⟨Finset.mem_coe.mp hv, hpv⟩⟩
    · exact ⟨u, fun h => False.elim (hu h)⟩
  let next : V → V := fun u => (hex_next u).choose
  have hnext_spec : ∀ u ∈ U, next u ∈ U ∧ prev (next u) = u :=
    fun u hu => (hex_next u).choose_spec hu
  refine {
    hcard := hU_card
    prev := prev
    next := next
    hprev_mem := fun v hv => (hprev_spec v hv).1
    hnext_mem := fun v hv => (hnext_spec v hv).1
    hprev_adj := fun v hv => (hprev_spec v hv).2
    hnext_adj := fun v hv => by
      have hn := hnext_spec v hv
      have ha := (hprev_spec (next v) hn.1).2
      rwa [hn.2] at ha
    hprev_uniq := hprev_uniq
    hnext_prev := fun v hv => by
      have hn := hnext_spec (prev v) (hprev_spec v hv).1
      exact hprev_inj hn.1 hv hn.2
    hprev_next := fun v hv => (hnext_spec v hv).2
    hacyc_erase := fun b hb => by
      rw [isAcyclicOn_iff_not_subset_cyclesOf hS₁_in ((Finset.erase_subset b U).trans hU_sub)]
      intro cyc hcyc hsub
      obtain ⟨z, hz⟩ := cyclesOf_nonempty hcyc
      have hzU : z ∈ U := Finset.erase_subset b U (hsub hz)
      have heq : cyc = U := by
        by_contra hne
        exact Finset.disjoint_left.mp (cyclesOf_pairwiseDisjoint hS₁_in hcyc hU hne) hz hzU
      exact (Finset.mem_erase.mp (hsub (heq ▸ hb))).1 rfl
    hinDeg_eq_one := fun v hv => by
      have heq : inNbrsOn D.asym.adj U v = {prev v} := by
        ext u
        simp only [mem_inNbrsOn, Finset.mem_singleton]
        exact ⟨fun ⟨hu, huv⟩ => hprev_uniq u hu v hv huv,
          fun h => h ▸ ⟨(hprev_spec v hv).1, (hprev_spec v hv).2⟩⟩
      rw [inDegOn, heq, Finset.card_singleton]
  }

private lemma asymCycle_distinct {D : HoleRotation.Digraph V} {U : Finset V}
    (cd : AsymCycleData D U) {v : V} (hv : v ∈ U) :
    cd.prev v ≠ v ∧ cd.next v ≠ v ∧ cd.next v ≠ cd.prev v :=
  ⟨fun h => asym_irrefl D v (by have ha := cd.hprev_adj v hv; rwa [h] at ha),
   fun h => asym_irrefl D v (by have ha := cd.hnext_adj v hv; rwa [h] at ha),
   fun h => asym_oriented D v (cd.next v) (cd.hnext_adj v hv) (by have ha := cd.hprev_adj v hv; rwa [← h] at ha)⟩

/-- Union of a list of finsets. -/
private noncomputable def listUnion (L : List (Finset V)) : Finset V :=
  L.foldr (· ∪ ·) ∅

private lemma mem_listUnion {L : List (Finset V)} {v : V} :
    v ∈ listUnion L ↔ ∃ U ∈ L, v ∈ U := by
  induction L with
  | nil => simp [listUnion]
  | cons U rest ih =>
    simp only [listUnion, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

private lemma mem_map_erase_listUnion {L : List (Finset V)} {bOf : Finset V → V} {v : V} :
    v ∈ listUnion (L.map (fun U => U.erase (bOf U))) ↔ ∃ U ∈ L, v ∈ U.erase (bOf U) := by
  induction L with
  | nil => simp [listUnion]
  | cons U rest ih =>
    simp only [List.map_cons, listUnion, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp] at ih ⊢
    exact or_congr_right ih

/-- Output specification for iterative mixed-heavy cycle peeling on `d.H`. -/
private structure MixedHeavyPeeling [Fintype V] {D : HoleRotation.Digraph V} (d : MinQKDecomp D) where
  peeled : List (Finset V)
  N : Finset V
  hN_sub : N ⊆ d.H
  hpeeled_sub : ∀ U ∈ peeled, U ⊆ d.H
  hpeeled_disj_N : ∀ U ∈ peeled, Disjoint U N
  hpeeled_pairwise : peeled.Pairwise Disjoint
  hcover : N ∪ listUnion peeled = d.H
  hcycle : ∀ U ∈ peeled, Nonempty (AsymCycleData D U)
  hw_34 : ∀ U ∈ peeled, ∀ v ∈ U, d.w v = 3 ∨ d.w v = 4
  hno_from_later : peeled.Pairwise (fun U₁ U₂ => ∀ u ∈ U₂, ∀ v ∈ U₁, ¬ D.asym.adj u v)
  hno_from_N : ∀ U ∈ peeled, ∀ u ∈ N, ∀ v ∈ U, ¬ D.asym.adj u v
  hN_term : IsAcyclicOn D.asym.adj (N.filter (fun v => 3 ≤ d.w v ∧ inDegOn D.asym.adj N v ≤ 1))

private lemma exists_mixed_heavy_peeling_aux [Fintype V] {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) (hΔ : ∀ v : V, D.inDeg v ≤ 6) (H_cur : Finset V) (hsub : H_cur ⊆ d.H) :
    ∃ (peeled : List (Finset V)) (N : Finset V),
      N ⊆ H_cur ∧
      (∀ U ∈ peeled, U ⊆ H_cur) ∧
      (∀ U ∈ peeled, Disjoint U N) ∧
      peeled.Pairwise Disjoint ∧
      N ∪ listUnion peeled = H_cur ∧
      (∀ U ∈ peeled, Nonempty (AsymCycleData D U)) ∧
      (∀ U ∈ peeled, ∀ v ∈ U, d.w v = 3 ∨ d.w v = 4) ∧
      peeled.Pairwise (fun U₁ U₂ => ∀ u ∈ U₂, ∀ v ∈ U₁, ¬ D.asym.adj u v) ∧
      (∀ U ∈ peeled, ∀ u ∈ N, ∀ v ∈ U, ¬ D.asym.adj u v) ∧
      IsAcyclicOn D.asym.adj (N.filter (fun v => 3 ≤ d.w v ∧ inDegOn D.asym.adj N v ≤ 1)) := by
  induction hn : H_cur.card using Nat.strong_induction_on generalizing H_cur with
  | h n ih =>
    let S₁ : Finset V := H_cur.filter (fun v => 3 ≤ d.w v ∧ inDegOn D.asym.adj H_cur v ≤ 1)
    by_cases hacyc : IsAcyclicOn D.asym.adj S₁
    · exact ⟨[], H_cur, Finset.Subset.rfl, by simp, by simp, List.Pairwise.nil,
        by simp [listUnion], by simp, by simp, List.Pairwise.nil, by simp, hacyc⟩
    · have hS₁_in : ∀ v ∈ S₁, inDegOn D.asym.adj S₁ v ≤ 1 := fun v hv =>
        (inDegOn_mono (Finset.filter_subset _ H_cur) v).trans (Finset.mem_filter.mp hv).2.2
      have hcycs_ne : (cyclesOf D.asym.adj S₁).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hacyc
        rw [isAcyclicOn_iff_not_subset_cyclesOf hS₁_in Finset.Subset.rfl]
        intro cyc hcyc; rw [hemp] at hcyc; exact False.elim (Finset.notMem_empty _ hcyc)
      obtain ⟨U, hU_mem⟩ := hcycs_ne
      have hU_S₁ : U ⊆ S₁ := by
        rcases Finset.mem_image.mp hU_mem with ⟨x, _, rfl⟩
        exact cycleClass_subset D.asym.adj S₁ x
      have hU_Hcur : U ⊆ H_cur := hU_S₁.trans (Finset.filter_subset _ H_cur)
      have cd : AsymCycleData D U := asymCycleDataOfCyclesOf D hS₁_in hU_mem
      have hU_ne : U.Nonempty := cyclesOf_nonempty hU_mem
      have hU_w34 : ∀ v ∈ U, d.w v = 3 ∨ d.w v = 4 := by
        intro v hvU
        have hw3 : 3 ≤ d.w v := (Finset.mem_filter.mp (hU_S₁ hvU)).2.1
        have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (hsub (hU_Hcur hvU))
        have hprev_in : cd.prev v ∈ D.inNbrsOn (Finset.univ \ d.Q) v :=
          D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hq => Finset.disjoint_left.mp d.disjoint_F_Q
              (d.H_subset_F (hsub (hU_Hcur (cd.hprev_mem v hvU)))) hq⟩,
            (cd.hprev_adj v hvU).1⟩
        have hpos : 1 ≤ D.inDegOn (Finset.univ \ d.Q) v :=
          Finset.card_pos.mpr ⟨cd.prev v, hprev_in⟩
        omega
      have hno_into_U : ∀ u ∈ H_cur, u ∉ U → ∀ v ∈ U, ¬ D.asym.adj u v := by
        intro u huH huNot v hvU huv
        have h1 : u ∈ inNbrsOn D.asym.adj H_cur v := mem_inNbrsOn.mpr ⟨huH, huv⟩
        have h2 : cd.prev v ∈ inNbrsOn D.asym.adj H_cur v :=
          mem_inNbrsOn.mpr ⟨hU_Hcur (cd.hprev_mem v hvU), cd.hprev_adj v hvU⟩
        have heq : u = cd.prev v :=
          Finset.card_le_one.mp (Finset.mem_filter.mp (hU_S₁ hvU)).2.2 u h1 (cd.prev v) h2
        exact huNot (heq ▸ cd.hprev_mem v hvU)
      let H_next : Finset V := H_cur \ U
      have hlt : H_next.card < n := by
        rw [← hn, Finset.card_sdiff_of_subset hU_Hcur]
        have h1 : 0 < U.card := Finset.card_pos.mpr hU_ne
        have h2 : U.card ≤ H_cur.card := Finset.card_le_card hU_Hcur
        omega
      obtain ⟨rest, N, hN_sub', hrest_sub, hrest_disjN, hrest_pw, hrest_cov, hrest_cyc,
        hrest_w34, hrest_later, hrest_fromN, hN_term⟩ :=
        ih H_next.card hlt H_next (Finset.sdiff_subset.trans hsub) rfl
      refine ⟨U :: rest, N, hN_sub'.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hN_term⟩
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWr
        · exact hU_Hcur
        · exact (hrest_sub W hWr).trans Finset.sdiff_subset
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWr
        · exact Finset.disjoint_left.mpr fun v hvU hvN =>
            (Finset.mem_sdiff.mp (hN_sub' hvN)).2 hvU
        · exact hrest_disjN W hWr
      · refine List.pairwise_cons.mpr ⟨fun W hWr => ?_, hrest_pw⟩
        exact Finset.disjoint_left.mpr fun v hvU hvW =>
          (Finset.mem_sdiff.mp (hrest_sub W hWr hvW)).2 hvU
      · change N ∪ (U ∪ listUnion rest) = H_cur
        rw [← Finset.union_assoc, Finset.union_comm N U, Finset.union_assoc, hrest_cov]
        exact Finset.union_sdiff_of_subset hU_Hcur
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWr
        · exact ⟨cd⟩
        · exact hrest_cyc W hWr
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWr
        · exact hU_w34
        · exact hrest_w34 W hWr
      · refine List.pairwise_cons.mpr ⟨fun W hWr u huW v hvU => ?_, hrest_later⟩
        have hu_sdiff := Finset.mem_sdiff.mp (hrest_sub W hWr huW)
        exact hno_into_U u hu_sdiff.1 hu_sdiff.2 v hvU
      · intro W hW u huN v hvW
        rcases List.mem_cons.mp hW with rfl | hWr
        · have hu_sdiff := Finset.mem_sdiff.mp (hN_sub' huN)
          exact hno_into_U u hu_sdiff.1 hu_sdiff.2 v hvW
        · exact hrest_fromN W hWr u huN v hvW

private lemma exists_mixed_heavy_peeling [Fintype V] {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    Nonempty (MixedHeavyPeeling d) := by
  obtain ⟨peeled, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_mixed_heavy_peeling_aux d hΔ d.H Finset.Subset.rfl
  exact ⟨⟨peeled, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

private def IsPureFour [Fintype V] {D : HoleRotation.Digraph V} (d : MinQKDecomp D) (U : Finset V) : Prop :=
  ∀ v ∈ U, d.w v = 4

/-- On a pure weight-four cycle, NO vertex of `(univ \ d.Q) \ U` sends ANY arc (even digon) to `U`. -/
private lemma pureFour_no_arc_from_outside [Fintype V] {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) (hΔ : ∀ v : V, D.inDeg v ≤ 6) {U : Finset V}
    (hUH : U ⊆ d.H) (cd : AsymCycleData D U) (hp4 : IsPureFour d U)
    {u v : V} (huNQ : u ∈ Finset.univ \ d.Q) (huNotU : u ∉ U) (hvU : v ∈ U) :
    ¬ D.adj u v := by
  intro huv
  have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (hUH hvU)
  have hw4 : d.w v = 4 := hp4 v hvU
  have hle1 : (D.inNbrsOn (Finset.univ \ d.Q) v).card ≤ 1 := by
    change D.inDegOn (Finset.univ \ d.Q) v ≤ 1; omega
  have h1 : u ∈ D.inNbrsOn (Finset.univ \ d.Q) v := D.mem_inNbrsOn.mpr ⟨huNQ, huv⟩
  have h2 : cd.prev v ∈ D.inNbrsOn (Finset.univ \ d.Q) v :=
    D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F (hUH (cd.hprev_mem v hvU))) hq⟩,
      (cd.hprev_adj v hvU).1⟩
  have heq : u = cd.prev v := Finset.card_le_one.mp hle1 u h1 (cd.prev v) h2
  exact huNotU (heq ▸ cd.hprev_mem v hvU)

private lemma isAcyclicOn_peeled_targets_union [Fintype V] {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) (peel : MixedHeavyPeeling d)
    (K : Finset V) (hKN : K ⊆ peel.N) (hK_acyc : IsAcyclicOn D.asym.adj K)
    (bOf : Finset V → V) (hb_mem : ∀ U ∈ peel.peeled, bOf U ∈ U) :
    IsAcyclicOn D.asym.adj (K ∪ listUnion (peel.peeled.map (fun U => U.erase (bOf U)))) := by
  have haux : ∀ (L : List (Finset V)),
      L.Pairwise (fun U₁ U₂ => ∀ u ∈ U₂, ∀ v ∈ U₁, ¬ D.asym.adj u v) →
      (∀ U ∈ L, Nonempty (AsymCycleData D U)) →
      (∀ U ∈ L, bOf U ∈ U) →
      (∀ U ∈ L, ∀ u ∈ K, ∀ v ∈ U, ¬ D.asym.adj u v) →
      IsAcyclicOn D.asym.adj (K ∪ listUnion (L.map (fun U => U.erase (bOf U)))) := by
    intro L
    induction L with
    | nil => intro _ _ _ _; simpa [listUnion] using hK_acyc
    | cons U rest ih =>
      intro hpw hcyc hb hnoK
      rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_r⟩
      have hrest_acyc := ih hpw_r (fun W hW => hcyc W (List.mem_cons_of_mem U hW))
        (fun W hW => hb W (List.mem_cons_of_mem U hW))
        (fun W hW => hnoK W (List.mem_cons_of_mem U hW))
      obtain ⟨cd⟩ := hcyc U (List.mem_cons_self ..)
      have hU_acyc : IsAcyclicOn D.asym.adj (U.erase (bOf U)) :=
        cd.hacyc_erase (bOf U) (hb U (List.mem_cons_self ..))
      have heq : K ∪ listUnion ((U :: rest).map (fun W => W.erase (bOf W))) =
          (K ∪ listUnion (rest.map (fun W => W.erase (bOf W)))) ∪ U.erase (bOf U) := by
        ext x; simp [listUnion, or_comm]
      rw [heq]
      refine isAcyclicOn_union_of_no_arcs_into hrest_acyc hU_acyc ?_
      intro a ha v hv
      have hvU : v ∈ U := Finset.erase_subset _ _ hv
      rcases Finset.mem_union.mp ha with haK | haR
      · exact hnoK U (List.mem_cons_self ..) a haK v hvU
      · rcases mem_map_erase_listUnion.mp haR with ⟨W, hWr, haW⟩
        exact hhead W hWr a (Finset.erase_subset _ _ haW) v hvU
  exact haux peel.peeled peel.hno_from_later peel.hcycle hb_mem
    (fun U hU u huK v hvU => peel.hno_from_N U hU u (hKN huK) v hvU)

private lemma peeled_cycle_miss_analysis [Fintype V] {D : HoleRotation.Digraph V} (d : MinQKDecomp D)
    {U R₀ : Finset V} (hUH : U ⊆ d.H) (cd : AsymCycleData D U)
    {b : V} (hb : b ∈ U)
    (hR₀_ind : D.IsIndep R₀)
    (hcov : U.erase b ⊆ D.closedInOn d.F R₀)
    (hmiss : b ∉ D.closedInOn d.F R₀) :
    let τU := (U ∩ D.inNbrsOnSet d.F R₀).card
    let σU := (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card
    U \ D.closedInOn d.F R₀ = {b} ∧
      1 ≤ τU ∧
      (τU = 1 → U.card = 3 ∧ σU = 1 ∧ cd.prev b ∈ R₀ ∧ cd.next b ∈ D.inNbrsOnSet d.F R₀) := by
  dsimp only
  have hUF : U ⊆ d.F := hUH.trans d.H_subset_F
  have hsdiff : U \ D.closedInOn d.F R₀ = {b} := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hvU, hvNot⟩
      by_contra hne
      exact hvNot (hcov (Finset.mem_erase.mpr ⟨hne, hvU⟩))
    · rintro rfl; exact ⟨hb, hmiss⟩
  have hnb_mem : cd.next b ∈ U := cd.hnext_mem b hb
  have hpb_mem : cd.prev b ∈ U := cd.hprev_mem b hb
  obtain ⟨hpb_ne_b, hnb_ne_b, hnb_ne_pb⟩ := asymCycle_distinct cd hb
  have hnb_notR₀ : cd.next b ∉ R₀ := fun hr =>
    hmiss (D.mem_closedInOn.mpr ⟨hUF hb, Or.inr ⟨cd.next b, hr, (cd.hnext_adj b hb).1⟩⟩)
  have hnb_in : cd.next b ∈ U ∩ D.inNbrsOnSet d.F R₀ := by
    have hc := hcov (Finset.mem_erase.mpr ⟨hnb_ne_b, hnb_mem⟩)
    rcases (D.mem_closedInOn.mp hc).2 with hr | ⟨r, hr, hadj⟩
    · exact False.elim (hnb_notR₀ hr)
    · exact Finset.mem_inter.mpr ⟨hnb_mem, Finset.mem_filter.mpr ⟨hUF hnb_mem, r, hr, hadj⟩⟩
  have hτ_ge1 : 1 ≤ (U ∩ D.inNbrsOnSet d.F R₀).card := Finset.card_pos.mpr ⟨cd.next b, hnb_in⟩
  refine ⟨hsdiff, hτ_ge1, fun hτ1 => ?_⟩
  have hI_eq : U ∩ D.inNbrsOnSet d.F R₀ = {cd.next b} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hnb_in)
      (by rw [Finset.card_singleton]; omega)).symm
  have hmem_R₀_of_ne : ∀ v ∈ U, v ≠ b → v ≠ cd.next b → v ∈ R₀ := by
    intro v hvU hvb hvnb
    have hc := hcov (Finset.mem_erase.mpr ⟨hvb, hvU⟩)
    rcases (D.mem_closedInOn.mp hc).2 with hr | ⟨r, hr, hadj⟩
    · exact hr
    · exfalso
      have hv_in : v ∈ U ∩ D.inNbrsOnSet d.F R₀ :=
        Finset.mem_inter.mpr ⟨hvU, Finset.mem_filter.mpr ⟨hUF hvU, r, hr, hadj⟩⟩
      rw [hI_eq, Finset.mem_singleton] at hv_in
      exact hvnb hv_in
  have hpb_R₀ : cd.prev b ∈ R₀ := hmem_R₀_of_ne (cd.prev b) hpb_mem hpb_ne_b hnb_ne_pb.symm
  let v₂ := cd.next (cd.next b)
  have hv₂_mem : v₂ ∈ U := cd.hnext_mem (cd.next b) hnb_mem
  have hv₂_ne_nb : v₂ ≠ cd.next b := (asymCycle_distinct cd hnb_mem).2.1
  have hv₂_ne_b : v₂ ≠ b := by
    intro heq
    have := congrArg cd.prev heq
    rw [cd.hprev_next (cd.next b) hnb_mem] at this
    exact hnb_ne_pb this
  have hv₂_R₀ : v₂ ∈ R₀ := hmem_R₀_of_ne v₂ hv₂_mem hv₂_ne_b hv₂_ne_nb
  have hv₂_eq_pb : v₂ = cd.prev b := by
    by_contra hne
    let v₃ := cd.next v₂
    have hv₃_mem : v₃ ∈ U := cd.hnext_mem v₂ hv₂_mem
    have hv₃_ne_b : v₃ ≠ b := by
      intro heq; have := congrArg cd.prev heq; rw [cd.hprev_next v₂ hv₂_mem] at this; exact hne this
    have hv₃_ne_nb : v₃ ≠ cd.next b := by
      intro heq; have := congrArg cd.prev heq
      rw [cd.hprev_next v₂ hv₂_mem, cd.hprev_next b hb] at this; exact hv₂_ne_b this
    have hv₃_R₀ : v₃ ∈ R₀ := hmem_R₀_of_ne v₃ hv₃_mem hv₃_ne_b hv₃_ne_nb
    exact hR₀_ind v₂ hv₂_R₀ v₃ hv₃_R₀ (cd.hnext_adj v₂ hv₂_mem).1
  have hU_eq3 : U = {b, cd.next b, cd.prev b} := by
    ext x
    constructor
    · intro hxU
      by_contra hxNot
      have hxb : x ≠ b := fun h => hxNot (by simp [h])
      have hxnb : x ≠ cd.next b := fun h => hxNot (by simp [h])
      have hxpb : x ≠ cd.prev b := fun h => hxNot (by simp [h])
      let y := cd.next x
      have hyU : y ∈ U := cd.hnext_mem x hxU
      have hy_ne_b : y ≠ b := by
        intro heq; have := congrArg cd.prev heq; rw [cd.hprev_next x hxU] at this; exact hxpb this
      have hy_ne_nb : y ≠ cd.next b := by
        intro heq; have := congrArg cd.prev heq
        rw [cd.hprev_next x hxU, cd.hprev_next b hb] at this; exact hxb this
      exact hR₀_ind x (hmem_R₀_of_ne x hxU hxb hxnb) y (hmem_R₀_of_ne y hyU hy_ne_b hy_ne_nb)
        (cd.hnext_adj x hxU).1
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hb
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact hnb_mem
        · rw [Finset.mem_singleton.mp hx2]; exact hpb_mem
  have hU_card3 : U.card = 3 := by
    rw [hU_eq3, Finset.card_insert_of_notMem (by simp [hnb_ne_b.symm, hpb_ne_b.symm]),
      Finset.card_pair hnb_ne_pb]
  have hnb_in_T : cd.next b ∈ U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) :=
    Finset.mem_inter.mpr ⟨hnb_mem, Finset.mem_filter.mpr ⟨hUF hnb_mem, cd.prev b,
      Finset.mem_inter.mpr ⟨hpb_R₀, d.H_subset_T (hUH hpb_mem)⟩,
      hv₂_eq_pb ▸ (cd.hnext_adj (cd.next b) hnb_mem).1⟩⟩
  have hσ_sub : U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) ⊆ U ∩ D.inNbrsOnSet d.F R₀ := fun v hv => by
    rcases Finset.mem_inter.mp hv with ⟨hvU, hvIn⟩
    rcases (Finset.mem_filter.mp hvIn).2 with ⟨r, hr, hvr⟩
    exact Finset.mem_inter.mpr ⟨hvU, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hvIn).1, r, (Finset.mem_inter.mp hr).1, hvr⟩⟩
  have hσ_eq1 : (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card = 1 :=
    le_antisymm ((Finset.card_le_card hσ_sub).trans (by omega))
      (Finset.card_pos.mpr ⟨cd.next b, hnb_in_T⟩)
  exact ⟨hU_card3, hσ_eq1, hpb_R₀, (Finset.mem_inter.mp hnb_in).2⟩

private lemma pureFour_missed_sigma_pos [Fintype V] {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) (hΔ : ∀ v : V, D.inDeg v ≤ 6) {U R₀ : Finset V}
    (hUH : U ⊆ d.H) (cd : AsymCycleData D U) (hp4 : IsPureFour d U)
    {b : V} (hb : b ∈ U) (hR₀_F : R₀ ⊆ d.F)
    (hR₀_max : ∀ v ∈ d.F, v ∉ R₀ → ∃ r ∈ R₀, D.adj v r ∨ D.adj r v)
    (hmiss : b ∉ D.closedInOn d.F R₀) :
    1 ≤ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card := by
  have hUF : U ⊆ d.F := hUH.trans d.H_subset_F
  have hb_notR₀ : b ∉ R₀ := fun hr => hmiss (D.mem_closedInOn.mpr ⟨hUF hb, Or.inl hr⟩)
  obtain ⟨r, hrR₀, hbr | hrb⟩ := hR₀_max b (hUF hb) hb_notR₀
  · exact False.elim (hmiss (D.mem_closedInOn.mpr ⟨hUF hb, Or.inr ⟨r, hrR₀, hbr⟩⟩))
  · have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (hUH hb)
    have hw4 : d.w b = 4 := hp4 b hb
    have hle1 : (D.inNbrsOn (Finset.univ \ d.Q) b).card ≤ 1 := by
      change D.inDegOn (Finset.univ \ d.Q) b ≤ 1; omega
    have hr_in : r ∈ D.inNbrsOn (Finset.univ \ d.Q) b := D.mem_inNbrsOn.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hq =>
        Finset.disjoint_left.mp d.disjoint_F_Q (hR₀_F hrR₀) hq⟩, hrb⟩
    have hp_in : cd.prev b ∈ D.inNbrsOn (Finset.univ \ d.Q) b := D.mem_inNbrsOn.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hq =>
        Finset.disjoint_left.mp d.disjoint_F_Q (hUF (cd.hprev_mem b hb)) hq⟩,
        (cd.hprev_adj b hb).1⟩
    have hreq : r = cd.prev b := Finset.card_le_one.mp hle1 r hr_in (cd.prev b) hp_in
    have hpb_R₀ : cd.prev b ∈ R₀ := hreq ▸ hrR₀
    have hpb_mem : cd.prev b ∈ U := cd.hprev_mem b hb
    have hq_mem : cd.prev (cd.prev b) ∈ U := cd.hprev_mem (cd.prev b) hpb_mem
    have hq_in : cd.prev (cd.prev b) ∈ U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) :=
      Finset.mem_inter.mpr ⟨hq_mem, Finset.mem_filter.mpr ⟨hUF hq_mem, cd.prev b,
        Finset.mem_inter.mpr ⟨hpb_R₀, d.H_subset_T (hUH hpb_mem)⟩,
        (cd.hprev_adj (cd.prev b) hpb_mem).1⟩⟩
    exact Finset.card_pos.mpr ⟨cd.prev (cd.prev b), hq_in⟩

end MixedHeavyPeeling

/-! ## Section 3: Exact Accounting Arithmetic for Eqs. (7)–(8) & Peeled Cycles (§§1.4, 1.7) -/

section ArithmeticLemmas

private lemma peeled_pure4_price {m : ℕ} (hm : 3 ≤ m) {τU σU : ℕ} (hτ : 1 ≤ τU) (hσ : 1 ≤ σU) :
    3 * aPrice ≤ gamma * (τU : ℝ) + (σU : ℝ) + (3 * (m - 1) + 1 : ℝ) := by
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hτ_r : (1 : ℝ) ≤ (τU : ℝ) := by exact_mod_cast hτ
  have hσ_r : (1 : ℝ) ≤ (σU : ℝ) := by exact_mod_cast hσ
  unfold aPrice gamma; linarith

private lemma peeled_tau1_price :
    2 * aPrice ≤ gamma * 1 + 1 + (3 + 2 * (52 / 105 : ℝ)) := by
  unfold aPrice gamma; norm_num

private lemma peeled_tau2_price {m σU : ℕ} (hm : 3 ≤ m) (hσ : σU ≤ 2) :
    2 * aPrice ≤ gamma * 2 + (σU : ℝ) + ((m - σU : ℕ) : ℝ) * (2 * (52 / 105 : ℝ)) := by
  have hcast : ((m - σU : ℕ) : ℝ) = (m : ℝ) - (σU : ℝ) := Nat.cast_sub (by omega)
  rw [hcast]
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hσ_r : (σU : ℝ) ≤ 2 := by exact_mod_cast hσ
  unfold aPrice gamma; linarith

private lemma peeled_tau_ge3_price {τU : ℕ} (hτ : 3 ≤ τU) :
    2 * aPrice ≤ gamma * (τU : ℝ) := by
  have hτ_r : (3 : ℝ) ≤ (τU : ℝ) := by exact_mod_cast hτ
  unfold aPrice gamma; linarith

private lemma cycle_pure_high_budget : aPrice + 5 / 2 ≤ 3 * (23 / 12 : ℝ) := by
  unfold aPrice; norm_num

private lemma cycle_pure_two_budget : aPrice ≤ 3 * (4 / 3 - b0) := by
  unfold aPrice b0; norm_num

private lemma cycle_mixed_two_highs_budget : aPrice ≤ 2 * (23 / 12 - b0) := by
  unfold aPrice b0; norm_num

private lemma cycle_mixed_one_high_budget : aPrice ≤ (23 / 12 - b0) + (4 / 3 - b0) := by
  unfold aPrice b0; norm_num

private lemma root_ordinary_budget :
    (5 / 9 : ℝ) * aPrice ≤ (104 / 105 : ℝ) + 11 / 12 - b0 := by
  unfold aPrice b0; norm_num

private lemma root_exc_two_budget :
    (8 / 9 : ℝ) * aPrice ≤ ((104 / 105 : ℝ) + 11 / 12 - b0) + (4 / 3 - b0) := by
  unfold aPrice b0; norm_num

private lemma root_exc_high_budget :
    (8 / 9 : ℝ) * aPrice ≤ (4 / 3 + 11 / 12 - b0) + 7 / 12 := by
  unfold aPrice b0; norm_num

private lemma root_loop_hh_budget :
    aPrice ≤ (4 / 3 + 11 / 12 - b0) + 23 / 12 := by
  unfold aPrice b0; norm_num

private lemma root_loop_th_budget :
    aPrice ≤ ((104 / 105 : ℝ) + 11 / 12 - b0) + (4 / 3 - b0) + 7 / 12 := by
  unfold aPrice b0; norm_num

private lemma root_loop_ht_budget :
    aPrice ≤ (4 / 3 + 11 / 12 - b0) + 7 / 12 + (4 / 3 - b0) := by
  unfold aPrice b0; norm_num

private lemma root_loop_tt_budget :
    aPrice ≤ ((104 / 105 : ℝ) + 11 / 12 - b0) + 2 * (4 / 3 - b0) := by
  unfold aPrice b0; norm_num

private lemma blend_finish_ineq {r m₂ m₃ c i e lam : ℕ} {Ds P0 : ℝ}
    (hEq8 : b0 * (m₂ : ℝ) + (r : ℝ) / 12 ≤ P0)
    (hDs_le_m : Ds ≤ (m₂ : ℝ) + (m₃ : ℝ) - (c : ℝ))
    (hDs_le_ie : Ds ≤ (i : ℝ) + (e : ℝ))
    (hDw_le_ie : (m₃ : ℝ) - (c : ℝ) + ((e : ℝ) - (lam : ℝ)) / 4 ≤ (i : ℝ) + (e : ℝ))
    (hm3c : m₃ ≤ c + i + e)
    (hi3r : i ≤ 3 * r)
    (h3cr : 3 * c ≤ r)
    (hlamr : lam ≤ r) :
    eps * (m₃ : ℝ) ≤ P0 + aPrice * ((i : ℝ) + (e : ℝ) - Ds) := by
  have hblend : (1 - thetaBlend) * Ds + thetaBlend *
      ((m₃ : ℝ) - (c : ℝ) + ((e : ℝ) - (lam : ℝ)) / 4) ≤ (i : ℝ) + (e : ℝ) := by
    have h1 : 0 ≤ 1 - thetaBlend := by unfold thetaBlend; norm_num
    have h2 : 0 ≤ thetaBlend := by unfold thetaBlend; norm_num
    nlinarith
  have hstep1 : aPrice * thetaBlend *
      (((e : ℝ) - (lam : ℝ)) / 4 - (m₂ : ℝ)) ≤ aPrice * ((i : ℝ) + (e : ℝ) - Ds) := by
    have ha0 : 0 ≤ aPrice := by unfold aPrice; norm_num
    have ht0 : 0 ≤ thetaBlend := by unfold thetaBlend; norm_num
    have h0 : thetaBlend * (((e : ℝ) - (lam : ℝ)) / 4 - (m₂ : ℝ)) ≤ (i : ℝ) + (e : ℝ) - Ds := by
      nlinarith
    calc aPrice * thetaBlend * (((e : ℝ) - (lam : ℝ)) / 4 - (m₂ : ℝ))
        = aPrice * (thetaBlend * (((e : ℝ) - (lam : ℝ)) / 4 - (m₂ : ℝ))) := by ring
      _ ≤ aPrice * ((i : ℝ) + (e : ℝ) - Ds) := mul_le_mul_of_nonneg_left h0 ha0
  have hcoeff : aPrice * thetaBlend = b0 := by unfold aPrice thetaBlend b0; norm_num
  have hm3c_r : (m₃ : ℝ) ≤ (c : ℝ) + (i : ℝ) + (e : ℝ) := by exact_mod_cast hm3c
  have hi3r_r : (i : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hi3r
  have h3cr_r : 3 * (c : ℝ) ≤ (r : ℝ) := by exact_mod_cast h3cr
  have hlamr_r : (lam : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlamr
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [hcoeff] at hstep1
  unfold b0 at hEq8 hstep1
  unfold eps
  linarith

end ArithmeticLemmas

/-! ## Section 4: Helper Summation Lemmas & Full Closure Theorem (§§1.3–1.7) -/

section MainProof

variable {V : Type*}

private lemma sum_listUnion_of_pairwise {L : List (Finset V)} (hpw : L.Pairwise Disjoint)
    (f : V → ℝ) :
    ∑ v ∈ listUnion L, f v = (L.map (fun U => ∑ v ∈ U, f v)).sum := by
  induction L with
  | nil => simp [listUnion]
  | cons U rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_r⟩
    have hdisj : Disjoint U (listUnion rest) := Finset.disjoint_left.mpr fun v hvU hvR => by
      rcases mem_listUnion.mp hvR with ⟨W, hWr, hvW⟩
      exact Finset.disjoint_left.mp (hhead W hWr) hvU hvW
    change ∑ v ∈ U ∪ listUnion rest, f v = ∑ v ∈ U, f v + (rest.map (fun U => ∑ v ∈ U, f v)).sum
    rw [Finset.sum_union hdisj, ih hpw_r]

private lemma card_listUnion_filter_of_pairwise {L : List (Finset V)} (hpw : L.Pairwise Disjoint)
    (P : V → Prop) :
    ((listUnion L).filter P).card = (L.map (fun U => (U.filter P).card)).sum := by
  induction L with
  | nil => simp [listUnion]
  | cons U rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_r⟩
    have hdisj : Disjoint (U.filter P) ((listUnion rest).filter P) :=
      Finset.disjoint_left.mpr fun v hvU hvR => by
        rcases mem_listUnion.mp (Finset.mem_filter.mp hvR).1 with ⟨W, hWr, hvW⟩
        exact Finset.disjoint_left.mp (hhead W hWr) (Finset.mem_filter.mp hvU).1 hvW
    change ((U ∪ listUnion rest).filter P).card = (U.filter P).card + (rest.map (fun U => (U.filter P).card)).sum
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih hpw_r]

private lemma list_sum_le_sum {α : Type*} {L : List α} {f g : α → ℝ}
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma list_sum_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun x => f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_const_mul {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_nat_cast {α : Type*} (L : List α) (f : α → ℕ) :
    ((L.map f).sum : ℝ) = (L.map (fun x => (f x : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private lemma expect_list_sum {α β : Type*} {S : Finset α} {μ : α → ℝ} (L : List β)
    (f : α → β → ℝ) :
    ∑ s ∈ S, μ s * (L.map (fun b => f s b)).sum =
      (L.map (fun b => ∑ s ∈ S, μ s * f s b)).sum := by
  induction L with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

private lemma sum_eq_card_indicator {α : Type*} (S : Finset α) (P : α → Prop) :
    ((S.filter P).card : ℝ) = ∑ x ∈ S, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma le_expect_of_forall_le {α : Type*} {F : Finset α} {μ : α → ℝ}
    (hμ : HoleRotation.Digraph.IsProbDist F μ) {c : ℝ} {f : α → ℝ}
    (h : ∀ x ∈ F, c ≤ f x) : c ≤ ∑ x ∈ F, μ x * f x := by
  calc c = (∑ x ∈ F, μ x) * c := by rw [hμ.2.2, one_mul]
    _ = ∑ x ∈ F, μ x * c := Finset.sum_mul F μ c
    _ ≤ ∑ x ∈ F, μ x * f x := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hμ.1 x hx)

set_option maxHeartbeats 1200000 in
/-- **Core Theorem (`HoleRotation.Digraph` form):** Every finite loopless sink-free digraph `D`
(arbitrary digons allowed!) with maximum indegree `Δ⁻(D) ≤ 6` (counting incoming arcs of digons!)
admits a 2-step quasi-kernel `Q` with `2 * Q.card ≤ Fintype.card V`. -/
theorem deltaSix_exact_half_quasikernel_hr [Fintype V] (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
  by_cases hV : Nonempty V
  swap
  · refine ⟨∅, ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h),
      fun v _ => False.elim (hV ⟨v⟩)⟩, by simp⟩
  let v0 : V := Classical.arbitrary V
  -- Step 1 (§1.2): Fix a minimum 2-QK decomposition `d`.
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  refine ⟨d.Q, d.hQ, ?_⟩
  suffices hLy : (d.L : ℝ) ≤ (d.y : ℝ) by
    have hLy_nat : d.L ≤ d.y := by exact_mod_cast hLy
    have hpart := d.partition_eq
    omega
  -- Shorthand excess weight function `ℓ(v) = w(v) - 1`.
  let ell : V → ℝ := fun v => ((d.w v - 1 : ℕ) : ℝ)
  have hell_nn : ∀ v, 0 ≤ ell v := fun v => Nat.cast_nonneg _
  have hL_eq_H : (d.L : ℝ) = ∑ v ∈ d.H, ell v := by
    change ((∑ v ∈ d.T, (d.w v - 1) : ℕ) : ℝ) = _
    rw [Nat.cast_sum]
    symm
    refine Finset.sum_subset d.H_subset_T fun v hvT hvNotH => ?_
    have hw1 : 0 < d.w v := (Finset.mem_filter.mp hvT).2
    have hwlt2 : d.w v < 2 := by
      by_contra hge
      exact hvNotH (Finset.mem_filter.mpr ⟨d.T_subset_F hvT, by omega⟩)
    dsimp only [ell]
    simp [show d.w v - 1 = 0 by omega]
  -- Step 2 (§1.3): Mixed-heavy cycle peeling into `peel.peeled` and remainder `N`.
  obtain ⟨peel⟩ := exists_mixed_heavy_peeling d hΔ
  let N : Finset V := peel.N
  have hNH : N ⊆ d.H := peel.hN_sub
  have hNF : N ⊆ d.F := hNH.trans d.H_subset_F
  have hNT : N ⊆ d.T := hNH.trans d.H_subset_T
  have hH_part_N : Disjoint N (listUnion peel.peeled) :=
    Finset.disjoint_left.mpr fun v hvN hvL => by
      rcases mem_listUnion.mp hvL with ⟨U, hU, hvU⟩
      exact Finset.disjoint_left.mp (peel.hpeeled_disj_N U hU) hvU hvN
  have hL_split : (d.L : ℝ) = (∑ v ∈ N, ell v) + (peel.peeled.map (fun U => ∑ v ∈ U, ell v)).sum := by
    rw [hL_eq_H, ← peel.hcover, Finset.sum_union hH_part_N,
      sum_listUnion_of_pairwise peel.hpeeled_pairwise]
  -- Priority classes and three-level lexicographic optimizer `K ⊆ N`.
  let P₁ : Finset V := N.filter (fun v => 3 ≤ d.w v)
  let P₂ : Finset V := P₁.filter (fun v => inDegOn D.asym.adj N v ≤ 1)
  have hP₂_N : P₂ ⊆ N := (Finset.filter_subset _ P₁).trans (Finset.filter_subset _ N)
  have hP₂_P₁ : P₂ ⊆ P₁ := Finset.filter_subset _ P₁
  have hP₂_eq : P₂ = N.filter (fun v => 3 ≤ d.w v ∧ inDegOn D.asym.adj N v ≤ 1) := by
    ext v; simp [P₁, P₂, and_assoc]
  have hP₂_acyc : IsAcyclicOn D.asym.adj P₂ := hP₂_eq ▸ peel.hN_term
  have hP₂_in : ∀ w ∈ P₂, inDegOn D.asym.adj N w ≤ 1 := fun w hw => (Finset.mem_filter.mp hw).2
  obtain ⟨K, hK⟩ := exists_isPrioritizedMaxAcyclic D.asym.adj N P₁ P₂
  have hP₂_sub_K : P₂ ⊆ K :=
    subset_of_acyclic_inDegOn_le_one_priority hK hP₂_N hP₂_P₁ hP₂_acyc hP₂_in
  -- Omit one vertex `bOf U` per peeled cycle (a `w = 3` vertex if possible).
  let bOf : Finset V → V := fun U =>
    if h3 : ∃ v ∈ U, d.w v = 3 then h3.choose
    else if hne : U.Nonempty then hne.choose
    else v0
  have hb_mem : ∀ U ∈ peel.peeled, bOf U ∈ U := by
    intro U hU
    dsimp only [bOf]
    split_ifs with h3 hne
    · exact h3.choose_spec.1
    · exact hne.choose_spec
    · obtain ⟨cd⟩ := peel.hcycle U hU
      exact False.elim (hne (Finset.card_pos.mp (by have := cd.hcard; omega : 0 < U.card)))
  have hb_w3 : ∀ U ∈ peel.peeled, ¬ IsPureFour d U → d.w (bOf U) = 3 := by
    intro U hU hnot4
    have hex3 : ∃ v ∈ U, d.w v = 3 := by
      by_contra hnone; push Not at hnone
      exact hnot4 fun v hv => (peel.hw_34 U hU v hv).resolve_left (hnone v hv)
    simp only [bOf, hex3, ↓reduceDIte]
    exact hex3.choose_spec.2
  -- Build local target `K_loc = K ∪ T_peel` and hit it with a maximal independent 2-QK `R₀`.
  let T_peel : Finset V := listUnion (peel.peeled.map (fun U => U.erase (bOf U)))
  have hTpeel_F : T_peel ⊆ d.F := fun v hv => by
    rcases mem_map_erase_listUnion.mp hv with ⟨U, hU, hvU⟩
    exact d.H_subset_F (peel.hpeeled_sub U hU (Finset.erase_subset _ _ hvU))
  have hKloc_F : K ∪ T_peel ⊆ d.F := Finset.union_subset (hK.1.1.trans hNF) hTpeel_F
  have hKloc_acyc : IsAcyclicOn D.asym.adj (K ∪ T_peel) :=
    isAcyclicOn_peeled_targets_union d peel K hK.1.1 hK.1.2.1 bOf hb_mem
  obtain ⟨R₀, hR₀_qk, hKloc_cov, hR₀_max⟩ :=
    exists_maximal_indep_qk_covering_asym_acyclic D d.F (K ∪ T_peel) hKloc_F hKloc_acyc
  rcases hR₀_qk with ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  have hR₀_qk' : D.IsQuasiKernelOn d.F 2 R₀ := ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  have hpeel_cov : ∀ U ∈ peel.peeled, U.erase (bOf U) ⊆ D.closedInOn d.F R₀ := fun U hU v hv =>
    hKloc_cov (Finset.mem_union_right K (mem_map_erase_listUnion.mpr ⟨U, hU, hv⟩))
  -- Step 3 (§1.3): Partition `N = R ⊔ I_set ⊔ D_set ⊔ M`.
  let R : Finset V := N ∩ R₀
  let I_set : Finset V := N ∩ D.inNbrsOnSet d.F R
  let D_set : Finset V := (N ∩ D.inNbrsOnSet d.F R₀) \ I_set
  let M : Finset V := N \ D.closedInOn d.F R₀
  have hR_N : R ⊆ N := Finset.inter_subset_left
  have hI_N : I_set ⊆ N := Finset.inter_subset_left
  have hD_N : D_set ⊆ N := Finset.sdiff_subset.trans Finset.inter_subset_left
  have hM_N : M ⊆ N := Finset.sdiff_subset
  have hK_cov : K ⊆ D.closedInOn d.F R₀ := Finset.subset_union_left.trans hKloc_cov
  have hdisj_KM : Disjoint K M := Finset.disjoint_left.mpr fun v hvK hvM =>
    (Finset.mem_sdiff.mp hvM).2 (hK_cov hvK)
  have hdisj_RI : Disjoint R I_set := Finset.disjoint_left.mpr fun v hvR hvI => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvI).2).2 with ⟨r, hr, hvr⟩
    exact hR₀_ind v (Finset.mem_inter.mp hvR).2 r (Finset.mem_inter.mp hr).2 hvr
  have hdisj_RD : Disjoint R D_set := Finset.disjoint_left.mpr fun v hvR hvD => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvD).1).2).2 with ⟨r, hr, hvr⟩
    exact hR₀_ind v (Finset.mem_inter.mp hvR).2 r hr hvr
  have hdisj_ID : Disjoint I_set D_set := Finset.disjoint_sdiff
  have hdisj_RM : Disjoint R M := Finset.disjoint_left.mpr fun v hvR hvM =>
    (Finset.mem_sdiff.mp hvM).2 (D.mem_closedInOn.mpr ⟨hNF (hR_N hvR), Or.inl (Finset.mem_inter.mp hvR).2⟩)
  have hdisj_IM : Disjoint I_set M := Finset.disjoint_left.mpr fun v hvI hvM => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvI).2).2 with ⟨r, hrR, hvr⟩
    exact (Finset.mem_sdiff.mp hvM).2 (D.mem_closedInOn.mpr
      ⟨hNF (hI_N hvI), Or.inr ⟨r, (Finset.mem_inter.mp hrR).2, hvr⟩⟩)
  have hdisj_DM : Disjoint D_set M := Finset.disjoint_left.mpr fun v hvD hvM => by
    have hvIn := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvD).1).2
    exact (Finset.mem_sdiff.mp hvM).2 (D.mem_closedInOn.mpr ⟨hNF (hD_N hvD), Or.inr (Finset.mem_filter.mp hvIn).2⟩)
  have hN_part : R ∪ I_set ∪ D_set ∪ M = N := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h1 | hM
      · rcases Finset.mem_union.mp h1 with h2 | hD
        · rcases Finset.mem_union.mp h2 with hR | hI
          · exact hR_N hR
          · exact hI_N hI
        · exact hD_N hD
      · exact hM_N hM
    · intro hvN
      by_cases hvB : v ∈ D.closedInOn d.F R₀
      · rcases (D.mem_closedInOn.mp hvB).2 with hvR₀ | ⟨r, hrR₀, hvr⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hvN, hvR₀⟩)))
        · by_cases hvI : v ∈ I_set
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hvI))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
                ⟨hvN, Finset.mem_filter.mpr ⟨hNF hvN, r, hrR₀, hvr⟩⟩, hvI⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvN, hvB⟩)
  have hK_sub_RID : K ⊆ R ∪ I_set ∪ D_set := fun v hvK =>
    (Finset.mem_union.mp (hN_part.symm ▸ hK.1.1 hvK)).resolve_right
      (Finset.disjoint_left.mp hdisj_KM hvK)
  have hK_le_rie : K.card ≤ R.card + I_set.card + D_set.card := by
    calc K.card ≤ (R ∪ I_set ∪ D_set).card := Finset.card_le_card hK_sub_RID
      _ = R.card + I_set.card + D_set.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_RD, hdisj_ID⟩),
            Finset.card_union_of_disjoint hdisj_RI]
  -- Properties of `M`.
  have hM_asym_from_R₀ : ∀ v ∈ M, ∃ r ∈ R₀, D.asym.adj r v := by
    intro v hvM
    have hvF : v ∈ d.F := hNF (hM_N hvM)
    have hvNotB : v ∉ D.closedInOn d.F R₀ := (Finset.mem_sdiff.mp hvM).2
    have hvNotR₀ : v ∉ R₀ := fun hr => hvNotB (D.mem_closedInOn.mpr ⟨hvF, Or.inl hr⟩)
    obtain ⟨r, hrR₀, hvr | hrv⟩ := hR₀_max v hvF hvNotR₀
    · exact False.elim (hvNotB (D.mem_closedInOn.mpr ⟨hvF, Or.inr ⟨r, hrR₀, hvr⟩⟩))
    · exact ⟨r, hrR₀, hrv, fun hvr => hvNotB (D.mem_closedInOn.mpr ⟨hvF, Or.inr ⟨r, hrR₀, hvr⟩⟩)⟩
  have hM_w23 : ∀ v ∈ M, d.w v = 2 ∨ d.w v = 3 := by
    intro v hvM
    have hvH : v ∈ d.H := hNH (hM_N hvM)
    have hw2 : 2 ≤ d.w v := (Finset.mem_filter.mp hvH).2
    by_contra hnot
    have hw4 : 4 ≤ d.w v := by omega
    have hdeg := inDegOn_outside_Q_le_five_sub d hΔ hvH
    have hin_sub : inNbrsOn D.asym.adj N v ⊆ D.inNbrsOn (Finset.univ \ d.Q) v := fun u hu => by
      rcases mem_inNbrsOn.mp hu with ⟨huN, huv⟩
      exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hNF huN) hq⟩, huv.1⟩
    have hin_le1 : inDegOn D.asym.adj N v ≤ 1 := by
      have := Finset.card_le_card hin_sub
      change (inNbrsOn D.asym.adj N v).card ≤ _ at this
      change (D.inNbrsOn (Finset.univ \ d.Q) v).card + d.w v ≤ 5 at hdeg
      change (inNbrsOn D.asym.adj N v).card ≤ 1
      omega
    have hvP₂ : v ∈ P₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hM_N hvM, by omega⟩, hin_le1⟩
    exact Finset.disjoint_left.mp hdisj_KM (hP₂_sub_K hvP₂) hvM
  let M₂ : Finset V := M.filter (fun v => d.w v = 2)
  let M₃ : Finset V := M.filter (fun v => d.w v = 3)
  have hM₂_M : M₂ ⊆ M := Finset.filter_subset _ M
  have hM₃_M : M₃ ⊆ M := Finset.filter_subset _ M
  have hdisj_M₂M₃ : Disjoint M₂ M₃ := Finset.disjoint_left.mpr fun v h2 h3 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
  have hM_eq : M₂ ∪ M₃ = M := by
    ext v; simp only [M₂, M₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; exact (hM_w23 v hv).imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, h⟩)
  have hM₃_sat : ∀ v ∈ M₃,
      inNbrsOn D.asym.adj N v = D.inNbrsOn (Finset.univ \ d.Q) v ∧
      inDegOn D.asym.adj N v = 2 ∧
      (∃ r ∈ R, D.asym.adj r v) ∧
      inDegOn D.asym.adj M v ≤ 1 := by
    intro v hvM₃
    have hvM : v ∈ M := hM₃_M hvM₃
    have hw3 : d.w v = 3 := (Finset.mem_filter.mp hvM₃).2
    have hvN : v ∈ N := hM_N hvM
    have hvNotK : v ∉ K := Finset.disjoint_right.mp hdisj_KM hvM
    have hge2 : 2 ≤ inDegOn D.asym.adj N v := by
      by_contra hlt
      exact hvNotK (hP₂_sub_K (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hvN, by omega⟩, by omega⟩))
    have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (hNH hvN)
    have hsub : inNbrsOn D.asym.adj N v ⊆ D.inNbrsOn (Finset.univ \ d.Q) v := fun u hu => by
      rcases mem_inNbrsOn.mp hu with ⟨huN, huv⟩
      exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hNF huN) hq⟩, huv.1⟩
    have heq_in : inNbrsOn D.asym.adj N v = D.inNbrsOn (Finset.univ \ d.Q) v :=
      Finset.eq_of_subset_of_card_le hsub (by
        change (D.inNbrsOn (Finset.univ \ d.Q) v).card + d.w v ≤ 5 at hdeg
        change 2 ≤ (inNbrsOn D.asym.adj N v).card at hge2
        omega)
    have hcard2 : inDegOn D.asym.adj N v = 2 := by
      have := Finset.card_le_card hsub
      change (inNbrsOn D.asym.adj N v).card ≤ _ at this
      change (D.inNbrsOn (Finset.univ \ d.Q) v).card + d.w v ≤ 5 at hdeg
      change 2 ≤ (inNbrsOn D.asym.adj N v).card at hge2
      change (inNbrsOn D.asym.adj N v).card = 2
      omega
    obtain ⟨r, hrR₀, hrv⟩ := hM_asym_from_R₀ v hvM
    have hr_in : r ∈ inNbrsOn D.asym.adj N v := by
      rw [heq_in]
      exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hR₀_F hrR₀) hq⟩, hrv.1⟩
    have hrR : r ∈ R := Finset.mem_inter.mpr ⟨(mem_inNbrsOn.mp hr_in).1, hrR₀⟩
    have hM_sub_er : inNbrsOn D.asym.adj M v ⊆ (inNbrsOn D.asym.adj N v).erase r := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj_RM hrR (h ▸ (mem_inNbrsOn.mp hu).1),
        inNbrsOn_mono hM_N v hu⟩
    have hM_le1 : inDegOn D.asym.adj M v ≤ 1 := by
      have := Finset.card_le_card hM_sub_er
      rw [Finset.card_erase_of_mem hr_in] at this
      change (inNbrsOn D.asym.adj M v).card ≤ 1
      change (inNbrsOn D.asym.adj N v).card = 2 at hcard2
      omega
    exact ⟨heq_in, hcard2, ⟨r, hrR, hrv⟩, hM_le1⟩
  have hM₃_in_le1 : ∀ v ∈ M₃, inDegOn D.asym.adj M₃ v ≤ 1 := fun v hv =>
    (inDegOn_mono hM₃_M v).trans (hM₃_sat v hv).2.2.2
  have hM₃_no_outside : ∀ v ∈ M₃, ∀ u ∈ Finset.univ \ d.Q, u ∉ N → ¬ D.adj u v := by
    intro v hvM₃ u huNQ huNotN huv
    have hu_in : u ∈ inNbrsOn D.asym.adj N v := by
      rw [(hM₃_sat v hvM₃).1]; exact D.mem_inNbrsOn.mpr ⟨huNQ, huv⟩
    exact huNotN (mem_inNbrsOn.mp hu_in).1
  have hM₂_in_le2 : ∀ v ∈ M₂, inDegOn D.asym.adj M v ≤ 2 := by
    intro v hvM₂
    have hvM : v ∈ M := hM₂_M hvM₂
    have hw2 : d.w v = 2 := (Finset.mem_filter.mp hvM₂).2
    have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (hNH (hM_N hvM))
    obtain ⟨r, hrR₀, hrv⟩ := hM_asym_from_R₀ v hvM
    have hsub : insert r (inNbrsOn D.asym.adj M v) ⊆ D.inNbrsOn (Finset.univ \ d.Q) v := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huM
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hR₀_F hrR₀) hq⟩, hrv.1⟩
      · rcases mem_inNbrsOn.mp huM with ⟨huM', huv⟩
        exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hM_N huM')) hq⟩, huv.1⟩
    have hr_notM : r ∉ inNbrsOn D.asym.adj M v := fun h =>
      (Finset.mem_sdiff.mp (mem_inNbrsOn.mp h).1).2
        (D.mem_closedInOn.mpr ⟨hR₀_F hrR₀, Or.inl hrR₀⟩)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hr_notM] at hcard
    change (inNbrsOn D.asym.adj M v).card ≤ 2
    change (D.inNbrsOn (Finset.univ \ d.Q) v).card + d.w v ≤ 5 at hdeg
    omega
  have hM_in_le2 : ∀ v ∈ M, inDegOn D.asym.adj M v ≤ 2 := fun v hv => by
    rcases Finset.mem_union.mp (hM_eq.symm ▸ hv) with h2 | h3
    · exact hM₂_in_le2 v h2
    · exact (hM₃_sat v h3).2.2.2.trans (by omega)
  let Y : Finset V := M₂.filter (fun v => ∃ u ∈ M₃, D.adj v u)
  let X : Finset V := M₂ \ Y
  have hY_M₂ : Y ⊆ M₂ := Finset.filter_subset _ M₂
  have hX_M₂ : X ⊆ M₂ := Finset.sdiff_subset
  have hdisj_YX : Disjoint Y X := Finset.disjoint_sdiff
  have hYX_eq : Y ∪ X = M₂ := Finset.union_sdiff_of_subset hY_M₂
  have hX_no_M₃ : ∀ x ∈ X, ∀ u ∈ M₃, ¬ D.adj x u := fun x hx u hu hxu =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hX_M₂ hx, u, hu, hxu⟩)
  -- Cycles `C` in `M₃` and break set `breaks`.
  let cycM₃ : Finset (Finset V) := cyclesOf D.asym.adj M₃
  let C : Finset V := cyclicCore D.asym.adj M₃
  obtain ⟨breaks, hbrk_sub, hbrk_card, hbrk_one, hM₃0_acyc⟩ :=
    exists_break_set_acyclic hM₃_in_le1
  let M₃0 : Finset V := M₃ \ breaks
  have hM₃0_M₃ : M₃0 ⊆ M₃ := Finset.sdiff_subset
  have hCM₃ : C ⊆ M₃ := cyclicCore_subset D.asym.adj M₃
  have hC_card_ge : 3 * cycM₃.card ≤ C.card := by
    calc 3 * cycM₃.card
        = ∑ _cyc ∈ cycM₃, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ cyc ∈ cycM₃, cyc.card := Finset.sum_le_sum fun cyc hcyc =>
          cyclesOf_card_ge_three_of_oriented (fun a _ b _ => asym_oriented D a b) hM₃_in_le1 hcyc
      _ = (cycM₃.biUnion id).card := (Finset.card_biUnion (cyclesOf_pairwiseDisjoint hM₃_in_le1)).symm
      _ = C.card := by rw [cyclesOf_biUnion hM₃_in_le1]
  have hC_K_in : ∀ v ∈ C, inDegOn D.asym.adj K v ≤ 1 := by
    intro v hvC
    have hvM₃ : v ∈ M₃ := hCM₃ hvC
    have hv_bi : v ∈ cycM₃.biUnion id := by
      change v ∈ cyclicCore D.asym.adj M₃ at hvC
      rwa [← cyclesOf_biUnion hM₃_in_le1] at hvC
    rcases Finset.mem_biUnion.mp hv_bi with ⟨cyc, hcyc, hvcyc⟩
    obtain ⟨q, hqcyc, hqv⟩ := cyclesOf_all_have_pred hM₃_in_le1 hcyc hvcyc
    have hqC : q ∈ C := by
      change q ∈ cyclicCore D.asym.adj M₃
      rw [← cyclesOf_biUnion hM₃_in_le1]
      exact Finset.mem_biUnion.mpr ⟨cyc, hcyc, hqcyc⟩
    have hqM₃ : q ∈ M₃ := hCM₃ hqC
    have hq_in : q ∈ inNbrsOn D.asym.adj N v := mem_inNbrsOn.mpr ⟨hM_N (hM₃_M hqM₃), hqv⟩
    have hsub_er : inNbrsOn D.asym.adj K v ⊆ (inNbrsOn D.asym.adj N v).erase q := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_right.mp hdisj_KM (hM₃_M hqM₃)
        (h ▸ (mem_inNbrsOn.mp hu).1), inNbrsOn_mono hK.1.1 v hu⟩
    have hle := Finset.card_le_card hsub_er
    rw [Finset.card_erase_of_mem hq_in] at hle
    have hcard2 := (hM₃_sat v hvM₃).2.1
    change (inNbrsOn D.asym.adj K v).card ≤ 1
    change (inNbrsOn D.asym.adj N v).card = 2 at hcard2
    omega
  let P_C : Finset V := parentsOn D.asym.adj K C
  obtain ⟨pC, hpC_inj, hpC_img, hpC_sing⟩ :=
    exists_uniqueParent_bij hK.1 (fun a _ b _ => asym_oriented D a b)
      (hCM₃.trans (hM₃_M.trans hM_N)) (hdisj_KM.mono_right (hCM₃.trans hM₃_M)) hC_K_in
  have hP_C_R : P_C ⊆ R := by
    intro k hk
    have hk' : k ∈ C.image pC := by
      change k ∈ parentsOn D.asym.adj K C at hk
      rwa [← hpC_img] at hk
    rcases Finset.mem_image.mp hk' with ⟨v, hvC, rfl⟩
    have hvM₃ : v ∈ M₃ := hCM₃ hvC
    obtain ⟨_, hcard2, ⟨r, hrR, hrv⟩, _⟩ := hM₃_sat v hvM₃
    have hk_in : pC v ∈ inNbrsOn D.asym.adj K v := by rw [hpC_sing v hvC]; exact Finset.mem_singleton_self _
    have hk_N : pC v ∈ inNbrsOn D.asym.adj N v := inNbrsOn_mono hK.1.1 v hk_in
    have hr_in : r ∈ inNbrsOn D.asym.adj N v := mem_inNbrsOn.mpr ⟨hR_N hrR, hrv⟩
    have hv_bi : v ∈ cycM₃.biUnion id := by
      change v ∈ cyclicCore D.asym.adj M₃ at hvC
      rwa [← cyclesOf_biUnion hM₃_in_le1] at hvC
    rcases Finset.mem_biUnion.mp hv_bi with ⟨cyc, hcyc, hvcyc⟩
    obtain ⟨q, hqcyc, hqv⟩ := cyclesOf_all_have_pred hM₃_in_le1 hcyc hvcyc
    have hqC : q ∈ C := by
      change q ∈ cyclicCore D.asym.adj M₃
      rw [← cyclesOf_biUnion hM₃_in_le1]
      exact Finset.mem_biUnion.mpr ⟨cyc, hcyc, hqcyc⟩
    have hqM₃ : q ∈ M₃ := hCM₃ hqC
    have hq_in : q ∈ inNbrsOn D.asym.adj N v := mem_inNbrsOn.mpr ⟨hM_N (hM₃_M hqM₃), hqv⟩
    have hq_ne_r : q ≠ r := fun h => Finset.disjoint_left.mp hdisj_RM hrR (h ▸ hM₃_M hqM₃)
    have hpair : inNbrsOn D.asym.adj N v = {q, r} :=
      (Finset.eq_of_subset_of_card_le (by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hq_in
        · rw [Finset.mem_singleton.mp hz']; exact hr_in)
        (by rw [Finset.card_pair hq_ne_r]; exact hcard2.le)).symm
    rw [hpair] at hk_N
    rcases Finset.mem_insert.mp hk_N with heq | heq
    · exfalso; exact Finset.disjoint_left.mp hdisj_KM (mem_inNbrsOn.mp hk_in).1 (heq ▸ hM₃_M hqM₃)
    · rw [Finset.mem_singleton.mp heq]; exact hrR
  have hP_C_K : P_C ⊆ K := parentsOn_subset D.asym.adj K C
  have hP_C_card : P_C.card = C.card := by
    change (parentsOn D.asym.adj K C).card = C.card
    rw [← hpC_img, Finset.card_image_of_injOn hpC_inj]
  have h3c_le_r : 3 * cycM₃.card ≤ R.card :=
    hC_card_ge.trans (hP_C_card ▸ Finset.card_le_card hP_C_R)
  have hm3_c_le_ie : M₃.card ≤ cycM₃.card + I_set.card + D_set.card := by
    have hRM₃0_N : R ∪ M₃0 ⊆ N := Finset.union_subset hR_N (hM₃0_M₃.trans (hM₃_M.trans hM_N))
    have hRM₃0_acyc : IsAcyclicOn D.asym.adj (R ∪ M₃0) :=
      isAcyclicOn_union_of_no_arcs_into hM₃0_acyc
        (isAcyclicOn_of_isIndepOn (isIndepOn_asym_of_isIndep
          (fun u hu v hv => hR₀_ind u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)))
        (fun m hm r hr hmr => (Finset.mem_sdiff.mp (hM₃_M (hM₃0_M₃ hm))).2
          (D.mem_closedInOn.mpr ⟨hNF (hM_N (hM₃_M (hM₃0_M₃ hm))),
            Or.inr ⟨r, (Finset.mem_inter.mp hr).2, hmr.1⟩⟩)) |> fun h => by
        rwa [Finset.union_comm] at h
    have hcard_le : (R ∪ M₃0).card ≤ K.card := hK.1.2.2 _ hRM₃0_N hRM₃0_acyc
    rw [Finset.card_union_of_disjoint (hdisj_RM.mono_right (hM₃0_M₃.trans hM₃_M))] at hcard_le
    have hM₃0_card : M₃0.card = M₃.card - cycM₃.card := by
      rw [← hbrk_card]; exact Finset.card_sdiff_of_subset (hbrk_sub.trans hCM₃)
    have hbrk_le : cycM₃.card ≤ M₃.card := by
      rw [← hbrk_card]; exact Finset.card_le_card (hbrk_sub.trans hCM₃)
    omega
  have hi_le_3r : I_set.card ≤ 3 * R.card := by
    have hsub : I_set ⊆ R.biUnion (fun r => D.inNbrsOn (Finset.univ \ d.Q) r) := by
      intro v hvI
      rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvI).2).2 with ⟨r, hrR, hvr⟩
      exact Finset.mem_biUnion.mpr ⟨r, hrR, D.mem_inNbrsOn.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hI_N hvI)) hq⟩, hvr⟩⟩
    calc I_set.card
        ≤ (R.biUnion (fun r => D.inNbrsOn (Finset.univ \ d.Q) r)).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ R, D.inDegOn (Finset.univ \ d.Q) r := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, 3 := Finset.sum_le_sum fun r hrR => by
          have hrH := hNH (hR_N hrR)
          have hdeg := inDegOn_outside_Q_le_five_sub d hΔ hrH
          have hw2 : 2 ≤ d.w r := (Finset.mem_filter.mp hrH).2
          omega
      _ = 3 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 4 (§1.3–1.4): Eq. (3) with injective witnesses, assign `W` to `Good R₀`, build `K_fix` & `B_s`.
  obtain ⟨J, W, wit, hJ_sub, hW_sub, hdisj_JW, hW_eq, hwit_inj, hwit_spec, hEq3b, hEq4_local⟩ :=
    protected_image_bound_with_witnesses d hR₀_qk'
  have hGood_sub_A : d.Good R₀ ⊆ d.A := Finset.sdiff_subset.trans (Finset.filter_subset _ d.A)
  have hGood_card : (d.Good R₀).card = (d.H_A R₀).card - (d.Bad R₀).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hBad_le : (d.Bad R₀).card ≤ (d.H_A R₀).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  -- Assign each `w ∈ W` to one `gW w ∈ Good R₀` with `D.adj w (gW w)`.
  have hex_gW : ∀ w ∈ W, ∃ a ∈ d.Good R₀, D.adj w a := by
    intro w hwW
    have hwIn : w ∈ D.inNbrsOnSet d.F (d.Good R₀) := (Finset.mem_inter.mp (hW_eq ▸ hwW)).2
    exact (Finset.mem_filter.mp hwIn).2
  let gW : V → V := fun w => if hw : w ∈ W then (hex_gW w hw).choose else w
  have hgW_spec : ∀ w ∈ W, gW w ∈ d.Good R₀ ∧ D.adj w (gW w) := fun w hw => by
    simp only [gW, hw, ↓reduceDIte]; exact (hex_gW w hw).choose_spec
  let Wfib : V → Finset V := fun a => W.filter (fun w => gW w = a)
  let fLoad : V → ℕ := fun a => (Wfib a).card
  have hW_card_eq_sum : (W.card : ℝ) = ∑ a ∈ d.Good R₀, (fLoad a : ℝ) := by
    have hnat : W.card = ∑ a ∈ d.Good R₀, fLoad a := by
      have hbi : (d.Good R₀).biUnion Wfib = W := by
        ext w; simp only [Wfib, Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hw, _⟩ => hw, fun hw => ⟨gW w, (hgW_spec w hw).1, hw, rfl⟩⟩
      have hd : Set.PairwiseDisjoint (↑(d.Good R₀) : Set V) Wfib := fun a₁ _ a₂ _ hne =>
        Finset.disjoint_left.mpr fun w h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← hbi, Finset.card_biUnion hd]
    rw [hnat, Nat.cast_sum]
  have hfLoad_le_inDeg : ∀ a ∈ d.Good R₀, fLoad a ≤ D.inDeg a := fun a _ =>
    Finset.card_le_card fun w hw =>
      D.mem_inNbrsOn.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2 ▸ (hgW_spec w (Finset.mem_filter.mp hw).1).2⟩
  -- Build pure-four omitted unselected vertices and global fixed target `K_fix`.
  let pure4List : List (Finset V) := peel.peeled.filter (fun U => decide (IsPureFour d U))
  let nonPure4List : List (Finset V) := peel.peeled.filter (fun U => decide (¬ IsPureFour d U))
  have hex_b4 : ∀ U : Finset V, ∃ b : V, U ∈ peel.peeled → b ∈ U ∧ b ∉ R₀ := by
    intro U
    by_cases hU : U ∈ peel.peeled
    · obtain ⟨cd⟩ := peel.hcycle U hU
      have hnot_sub : ¬ U ⊆ R₀ := fun hsub => by
        have hvU : bOf U ∈ U := hb_mem U hU
        exact hR₀_ind (bOf U) (hsub hvU) (cd.next (bOf U)) (hsub (cd.hnext_mem _ hvU))
          (cd.hnext_adj _ hvU).1
      obtain ⟨b, hbU, hbNot⟩ := Finset.not_subset.mp hnot_sub
      exact ⟨b, fun _ => ⟨hbU, hbNot⟩⟩
    · exact ⟨v0, fun h => False.elim (hU h)⟩
  let b4 : Finset V → V := fun U => (hex_b4 U).choose
  have hb4_spec : ∀ U ∈ peel.peeled, b4 U ∈ U ∧ b4 U ∉ R₀ := fun U hU => (hex_b4 U).choose_spec hU
  let K_p4 : Finset V := listUnion (pure4List.map (fun U => U.erase (b4 U)))
  let K_fix : Finset V := (R₀ ∩ d.H) ∪ M₃0 ∪ K_p4
  -- Build sampled universe `B_s = B_good ∪ X ∪ B_peel`.
  let B_good : Finset V := (d.Good R₀).filter (fun a => 3 ≤ fLoad a)
  let B_peel : Finset V := (listUnion nonPure4List).filter (fun u => u ∉ R₀ ∧ ∀ r ∈ R₀ ∩ d.H, ¬ D.adj u r)
  let B_s : Finset V := B_good ∪ X ∪ B_peel
  -- Key disjointness facts for `B_s`, `K_fix`, `W`, `R₀`, `d.Q`.
  have hBs_notQ : ∀ u ∈ B_s, u ∈ Finset.univ \ d.Q := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩
    rcases Finset.mem_union.mp hu with h1 | hpe
    · rcases Finset.mem_union.mp h1 with hg | hx
      · exact Finset.disjoint_right.mp d.disjoint_Q_A (hGood_sub_A (Finset.mem_filter.mp hg).1)
      · exact Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hM_N (hM₂_M (hX_M₂ hx))))
    · rcases mem_listUnion.mp (Finset.mem_filter.mp hpe).1 with ⟨U, hU_np4, huU⟩
      exact Finset.disjoint_left.mp d.disjoint_F_Q
        (d.H_subset_F (peel.hpeeled_sub U (List.mem_of_mem_filter hU_np4) huU))
  have hBs_disj_W : Disjoint B_s W := Finset.disjoint_left.mpr fun u huB huW => by
    have huZ : u ∈ d.Z := (Finset.mem_inter.mp (hW_sub huW)).1
    rcases Finset.mem_union.mp huB with h1 | hpe
    · rcases Finset.mem_union.mp h1 with hg | hx
      · exact Finset.disjoint_left.mp d.disjoint_F_A (d.Z_subset_F huZ)
          (hGood_sub_A (Finset.mem_filter.mp hg).1)
      · exact (Finset.mem_sdiff.mp huZ).2 (d.H_subset_T (hNH (hM_N (hM₂_M (hX_M₂ hx)))))
    · rcases mem_listUnion.mp (Finset.mem_filter.mp hpe).1 with ⟨U, hU_np4, huU⟩
      exact (Finset.mem_sdiff.mp huZ).2 (d.H_subset_T (peel.hpeeled_sub U (List.mem_of_mem_filter hU_np4) huU))
  have hBs_disj_R₀ : Disjoint B_s R₀ := Finset.disjoint_left.mpr fun u huB huR₀ => by
    rcases Finset.mem_union.mp huB with h1 | hpe
    · rcases Finset.mem_union.mp h1 with hg | hx
      · exact Finset.disjoint_left.mp d.disjoint_F_A (hR₀_F huR₀)
          (hGood_sub_A (Finset.mem_filter.mp hg).1)
      · exact (Finset.mem_sdiff.mp (hM₂_M (hX_M₂ hx))).2 (D.mem_closedInOn.mpr ⟨hR₀_F huR₀, Or.inl huR₀⟩)
    · exact (Finset.mem_filter.mp hpe).2.1 huR₀
  have hBs_disj_K : Disjoint B_s K := Finset.disjoint_left.mpr fun u huB huK => by
    rcases Finset.mem_union.mp huB with h1 | hpe
    · rcases Finset.mem_union.mp h1 with hg | hx
      · exact Finset.disjoint_left.mp d.disjoint_F_A (hNF (hK.1.1 huK))
          (hGood_sub_A (Finset.mem_filter.mp hg).1)
      · exact Finset.disjoint_left.mp hdisj_KM huK (hM₂_M (hX_M₂ hx))
    · rcases mem_listUnion.mp (Finset.mem_filter.mp hpe).1 with ⟨U, hU_np4, huU⟩
      exact Finset.disjoint_left.mp (peel.hpeeled_disj_N U (List.mem_of_mem_filter hU_np4)) huU (hK.1.1 huK)
  -- `K_fix` is `D.asym.adj`-acyclic (hence `D.IsKernelPerfect K_fix`).
  have hKp4_acyc : IsAcyclicOn D.asym.adj K_p4 := by
    have haux : ∀ (L : List (Finset V)),
        L.Pairwise Disjoint →
        (∀ U ∈ L, U ∈ peel.peeled ∧ IsPureFour d U) →
        IsAcyclicOn D.asym.adj (listUnion (L.map (fun U => U.erase (b4 U)))) := by
      intro L
      induction L with
      | nil => intro _ _; simpa [listUnion] using isAcyclicOn_empty D.asym.adj
      | cons U rest ih =>
        intro hpw hall
        rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_r⟩
        have hU := hall U (List.mem_cons_self ..)
        obtain ⟨cd⟩ := peel.hcycle U hU.1
        have hrest_acyc := ih hpw_r fun W hW => hall W (List.mem_cons_of_mem U hW)
        change IsAcyclicOn D.asym.adj (U.erase (b4 U) ∪ listUnion (rest.map (fun W => W.erase (b4 W))))
        rw [Finset.union_comm]
        refine isAcyclicOn_union_of_no_arcs_into hrest_acyc (cd.hacyc_erase _ (hb4_spec U hU.1).1) ?_
        intro u hu v hv huv
        rcases mem_map_erase_listUnion.mp hu with ⟨W, hWr, huW⟩
        have hW := hall W (List.mem_cons_of_mem U hWr)
        have huNQ : u ∈ Finset.univ \ d.Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hq => Finset.disjoint_left.mp d.disjoint_F_Q
            (d.H_subset_F (peel.hpeeled_sub W hW.1 (Finset.erase_subset _ _ huW))) hq⟩
        have huNotU : u ∉ U := fun h => Finset.disjoint_left.mp (hhead W hWr) h (Finset.erase_subset _ _ huW)
        exact pureFour_no_arc_from_outside d hΔ (peel.hpeeled_sub U hU.1) cd hU.2
          huNQ huNotU (Finset.erase_subset _ _ hv) huv.1
    exact haux pure4List (peel.hpeeled_pairwise.filter _) fun U hU =>
      ⟨List.mem_of_mem_filter hU, of_decide_eq_true (List.mem_filter.mp hU).2⟩
  have hKfix_eq : K_fix = ((R₀ ∩ (d.H \ listUnion pure4List)) ∪ M₃0) ∪ K_p4 := by
    ext v
    simp only [K_fix, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ((⟨hvR₀, hvH⟩ | hvM₃) | hvP4)
      · by_cases hvL : v ∈ listUnion pure4List
        · rcases mem_listUnion.mp hvL with ⟨U, hU_p4, hvU⟩
          have hU : U ∈ peel.peeled := List.mem_of_mem_filter hU_p4
          have hne_b4 : v ≠ b4 U := fun h => (hb4_spec U hU).2 (h ▸ hvR₀)
          exact Or.inr (mem_map_erase_listUnion.mpr ⟨U, hU_p4, Finset.mem_erase.mpr ⟨hne_b4, hvU⟩⟩)
        · exact Or.inl (Or.inl ⟨hvR₀, hvH, hvL⟩)
      · exact Or.inl (Or.inr hvM₃)
      · exact Or.inr hvP4
    · rintro ((⟨hvR₀, hvH, _⟩ | hvM₃) | hvP4)
      · exact Or.inl (Or.inl ⟨hvR₀, hvH⟩)
      · exact Or.inl (Or.inr hvM₃)
      · exact Or.inr hvP4
  have hKfix_acyc : IsAcyclicOn D.asym.adj K_fix := by
    rw [hKfix_eq]
    have hRM₃_acyc : IsAcyclicOn D.asym.adj ((R₀ ∩ (d.H \ listUnion pure4List)) ∪ M₃0) := by
      rw [Finset.union_comm]
      exact isAcyclicOn_union_of_no_arcs_into hM₃0_acyc
        (isAcyclicOn_of_isIndepOn (isIndepOn_asym_of_isIndep
          (fun u hu v hv => hR₀_ind u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)))
        (fun m hm r hr hmr => (Finset.mem_sdiff.mp (hM₃_M (hM₃0_M₃ hm))).2
          (D.mem_closedInOn.mpr ⟨hNF (hM_N (hM₃_M (hM₃0_M₃ hm))),
            Or.inr ⟨r, (Finset.mem_inter.mp hr).1, hmr.1⟩⟩))
    refine isAcyclicOn_union_of_no_arcs_into hRM₃_acyc hKp4_acyc ?_
    intro u hu v hv huv
    rcases mem_map_erase_listUnion.mp hv with ⟨U, hU_p4, hvU⟩
    have hU : U ∈ peel.peeled := List.mem_of_mem_filter hU_p4
    have hp4 : IsPureFour d U := of_decide_eq_true (List.mem_filter.mp hU_p4).2
    obtain ⟨cd⟩ := peel.hcycle U hU
    have hu_spec : u ∈ Finset.univ \ d.Q ∧ u ∉ U := by
      rcases Finset.mem_union.mp hu with huR | huM₃
      · rcases Finset.mem_inter.mp huR with ⟨_, huHs⟩
        rcases Finset.mem_sdiff.mp huHs with ⟨huH, huNotL⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F huH) hq⟩,
          fun huU => huNotL (mem_listUnion.mpr ⟨U, hU_p4, huU⟩)⟩
      · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hM_N (hM₃_M (hM₃0_M₃ huM₃)))) hq⟩,
          fun huU => Finset.disjoint_left.mp (peel.hpeeled_disj_N U hU) huU (hM_N (hM₃_M (hM₃0_M₃ huM₃)))⟩
    exact pureFour_no_arc_from_outside d hΔ (peel.hpeeled_sub U hU) cd hp4
      hu_spec.1 hu_spec.2 (Finset.erase_subset _ _ hvU) huv.1
  have hKfix_kp : D.IsKernelPerfect K_fix := D.Richardson_asym_dag_kp K_fix hKfix_acyc
  -- No arc of ANY kind (even digon) goes from `B_s` into `K_fix`.
  have hno_Bs_to_Kfix : ∀ u ∈ B_s, ∀ v ∈ K_fix, ¬ D.adj u v := by
    intro u huB v hvK huv
    have huNQ : u ∈ Finset.univ \ d.Q := hBs_notQ u huB
    rcases Finset.mem_union.mp hvK with hvRM | hvP4
    · rcases Finset.mem_union.mp hvRM with hvRH | hvM₃
      · rcases Finset.mem_union.mp huB with h1 | hpe
        · rcases Finset.mem_union.mp h1 with hg | hx
          · have haGood : u ∈ d.Good R₀ := (Finset.mem_filter.mp hg).1
            exact (Finset.mem_sdiff.mp haGood).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haGood).1, v, (Finset.mem_inter.mp hvRH).1, huv⟩)
          · exact (Finset.mem_sdiff.mp (hM₂_M (hX_M₂ hx))).2
              (D.mem_closedInOn.mpr ⟨hNF (hM_N (hM₂_M (hX_M₂ hx))),
                Or.inr ⟨v, (Finset.mem_inter.mp hvRH).1, huv⟩⟩)
        · exact (Finset.mem_filter.mp hpe).2.2 v hvRH huv
      · have huNotN : u ∉ N := by
          rcases Finset.mem_union.mp huB with h1 | hpe
          · rcases Finset.mem_union.mp h1 with hg | hx
            · exact fun hN => Finset.disjoint_left.mp d.disjoint_F_A (hNF hN)
                (hGood_sub_A (Finset.mem_filter.mp hg).1)
            · exact fun _ => hX_no_M₃ u hx v (hM₃0_M₃ hvM₃) huv
          · rcases mem_listUnion.mp (Finset.mem_filter.mp hpe).1 with ⟨U, hU_np4, huU⟩
            exact Finset.disjoint_left.mp (peel.hpeeled_disj_N U (List.mem_of_mem_filter hU_np4)) huU
        rcases Finset.mem_union.mp huB with h1 | hpe
        · rcases Finset.mem_union.mp h1 with hg | hx
          · exact hM₃_no_outside v (hM₃0_M₃ hvM₃) u huNQ huNotN huv
          · exact hX_no_M₃ u hx v (hM₃0_M₃ hvM₃) huv
        · exact hM₃_no_outside v (hM₃0_M₃ hvM₃) u huNQ huNotN huv
    · rcases mem_map_erase_listUnion.mp hvP4 with ⟨U, hU_p4, hvU⟩
      have hU : U ∈ peel.peeled := List.mem_of_mem_filter hU_p4
      have hp4 : IsPureFour d U := of_decide_eq_true (List.mem_filter.mp hU_p4).2
      obtain ⟨cd⟩ := peel.hcycle U hU
      have huNotU : u ∉ U := by
        rcases Finset.mem_union.mp huB with h1 | hpe
        · rcases Finset.mem_union.mp h1 with hg | hx
          · exact fun huU => Finset.disjoint_left.mp d.disjoint_F_A
              (d.H_subset_F (peel.hpeeled_sub U hU huU)) (hGood_sub_A (Finset.mem_filter.mp hg).1)
          · exact fun huU => Finset.disjoint_left.mp (peel.hpeeled_disj_N U hU) huU
              (hM_N (hM₂_M (hX_M₂ hx)))
        · rcases mem_listUnion.mp (Finset.mem_filter.mp hpe).1 with ⟨W, hW_np4, huW⟩
          have hW : W ∈ peel.peeled := List.mem_of_mem_filter hW_np4
          have hnp4 : ¬ IsPureFour d W := of_decide_eq_true (List.mem_filter.mp hW_np4).2
          have hne : W ≠ U := fun h => hnp4 (h ▸ hp4)
          exact fun huU => by
            have hd := pairwise_disjoint_of_ne peel.hpeeled_pairwise hW hU hne
            exact Finset.disjoint_left.mp hd huW huU
      exact pureFour_no_arc_from_outside d hΔ (peel.hpeeled_sub U hU) cd hp4
        huNQ huNotU (Finset.erase_subset _ _ hvU) huv
  -- Internal indegree bounds inside `B_s` (counting ALL incoming arcs, including digons!).
  have hBgood_deg : ∀ a ∈ B_good, D.inDegOn B_s a + fLoad a ≤ 6 := by
    intro a ha
    have hsub : D.inNbrsOn B_s a ∪ Wfib a ⊆ D.inNbrs a := fun u hu => by
      rcases Finset.mem_union.mp hu with huB | huW
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huB).2⟩
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u,
          (Finset.mem_filter.mp huW).2 ▸ (hgW_spec u (Finset.mem_filter.mp huW).1).2⟩
    have hdisj : Disjoint (D.inNbrsOn B_s a) (Wfib a) :=
      hBs_disj_W.mono (Finset.filter_subset _ B_s) (Finset.filter_subset _ W)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have hΔa : (D.inNbrs a).card ≤ 6 := hΔ a
    change (D.inNbrsOn B_s a).card + (Wfib a).card ≤ 6
    omega
  have hX_deg : ∀ x ∈ X, D.inDegOn B_s x ≤ 2 := by
    intro x hx
    have hxM₂ : x ∈ M₂ := hX_M₂ hx
    have hxM : x ∈ M := hM₂_M hxM₂
    have hw2 : d.w x = 2 := (Finset.mem_filter.mp hxM₂).2
    have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (hNH (hM_N hxM))
    obtain ⟨r, hrR₀, hrx⟩ := hM_asym_from_R₀ x hxM
    have hsub : insert r (D.inNbrsOn B_s x) ⊆ D.inNbrsOn (Finset.univ \ d.Q) x := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huB
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hR₀_F hrR₀) hq⟩, hrx.1⟩
      · exact D.mem_inNbrsOn.mpr ⟨hBs_notQ u (D.mem_inNbrsOn.mp huB).1, (D.mem_inNbrsOn.mp huB).2⟩
    have hr_not : r ∉ D.inNbrsOn B_s x := fun h =>
      Finset.disjoint_right.mp hBs_disj_R₀ hrR₀ (D.mem_inNbrsOn.mp h).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hr_not] at hcard
    change (D.inNbrsOn B_s x).card ≤ 2
    change (D.inNbrsOn (Finset.univ \ d.Q) x).card + d.w x ≤ 5 at hdeg
    omega
  have hBpeel_deg : ∀ u ∈ B_peel, D.inDegOn B_s u ≤ 2 := by
    intro u hu
    rcases mem_listUnion.mp (Finset.mem_filter.mp hu).1 with ⟨U, hU_np4, huU⟩
    have hU : U ∈ peel.peeled := List.mem_of_mem_filter hU_np4
    have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (peel.hpeeled_sub U hU huU)
    have hw3 : 3 ≤ d.w u := by rcases peel.hw_34 U hU u huU with h | h <;> omega
    have hsub : D.inNbrsOn B_s u ⊆ D.inNbrsOn (Finset.univ \ d.Q) u := fun z hz =>
      D.mem_inNbrsOn.mpr ⟨hBs_notQ z (D.mem_inNbrsOn.mp hz).1, (D.mem_inNbrsOn.mp hz).2⟩
    have hcard := Finset.card_le_card hsub
    change (D.inNbrsOn B_s u).card ≤ 2
    change (D.inNbrsOn (Finset.univ \ d.Q) u).card + d.w u ≤ 5 at hdeg
    omega
  have hBs_deg : ∀ v ∈ B_s, D.inDegOn B_s v ≤ 3 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | hpe
    · rcases Finset.mem_union.mp h1 with hg | hx
      · have := hBgood_deg v hg; have := (Finset.mem_filter.mp hg).2; omega
      · have := hX_deg v hx; omega
    · have := hBpeel_deg v hpe; omega
  -- Invoke the rescued 3:4 KP cover distribution on `B_s`.
  obtain ⟨μ, hμ, hμ_cov⟩ := inDegOn_le_three_kp_cover_rescued_3_4 D B_s hBs_deg
  let KP_fam : Finset (Finset V) := B_s.powerset.filter D.IsKernelPerfect
  let pMarg : V → ℝ := fun v => ∑ S ∈ KP_fam, if v ∈ S then μ S else 0
  have hp_ge : ∀ v ∈ B_s, kappaRescued34 (D.inDegOn B_s v) ≤ pMarg v := hμ_cov
  -- For every outcome `S ∈ KP_fam`, build global 2-QK `Qstar S` directly covering `K_fix ∪ S`
  -- while avoiding `I(K_fix ∪ S) \ (K_fix ∪ S)`.
  have hex_Qstar : ∀ S : Finset V, ∃ Qs : Finset V, D.IsQuasiKernel 2 Qs ∧
      (S ∈ KP_fam → K_fix ∪ S ⊆ D.closedIn Qs ∧
        Disjoint Qs (D.inNbrsSet (K_fix ∪ S) \ (K_fix ∪ S))) := by
    intro S
    by_cases hS : S ∈ KP_fam
    · have hS_sub : S ⊆ B_s := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hS_kp : D.IsKernelPerfect S := (Finset.mem_filter.mp hS).2
      have hU_kp : D.IsKernelPerfect (K_fix ∪ S) := by
        rw [Finset.union_comm]
        exact HoleRotation.Digraph.isKernelPerfect_union_of_no_arcs_into D hS_kp hKfix_kp
          (fun u hu v hv => hno_Bs_to_Kfix u (hS_sub hu) v hv)
      obtain ⟨Qs, hQs, hcov, hdisj⟩ := target_lemma_global_kp D (K_fix ∪ S) hU_kp
      exact ⟨Qs, hQs, fun _ => ⟨hcov, hdisj⟩⟩
    · obtain ⟨Qs, hQs⟩ := D.exists_quasiKernelOn_two Finset.univ
      exact ⟨Qs, hQs, fun h => False.elim (hS h)⟩
  let Qstar : Finset V → Finset V := fun S => (hex_Qstar S).choose
  have hQstar_qk : ∀ S, D.IsQuasiKernel 2 (Qstar S) := fun S => (hex_Qstar S).choose_spec.1
  have hQstar_cov : ∀ S ∈ KP_fam, K_fix ∪ S ⊆ D.closedIn (Qstar S) :=
    fun S hS => ((hex_Qstar S).choose_spec.2 hS).1
  have hQstar_disj : ∀ S ∈ KP_fam, Disjoint (Qstar S) (D.inNbrsSet (K_fix ∪ S) \ (K_fix ∪ S)) :=
    fun S hS => ((hex_Qstar S).choose_spec.2 hS).2
  -- Expected exclusions of `W`: `𝔼 |W \ Q*| ≥ |W| - γ (h - b)`.
  have hW_excl_expect : (W.card : ℝ) - gamma * ((d.H_A R₀).card - (d.Bad R₀).card : ℝ) ≤
      ∑ S ∈ KP_fam, μ S * ((W \ Qstar S).card : ℝ) := by
    have hpt : ∀ S ∈ KP_fam, (∑ a ∈ B_good, if a ∈ S then (fLoad a : ℝ) else 0) ≤
        ((W \ Qstar S).card : ℝ) := by
      intro S hS
      have hsub : (B_good ∩ S).biUnion Wfib ⊆ W \ Qstar S := by
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨a, ha, hwa⟩
        have haS : a ∈ S := (Finset.mem_inter.mp ha).2
        have hwW : w ∈ W := (Finset.mem_filter.mp hwa).1
        have hwa_adj : D.adj w a := (Finset.mem_filter.mp hwa).2 ▸ (hgW_spec w hwW).2
        have hwNotK : w ∉ K_fix ∪ S := by
          intro hm
          rcases Finset.mem_union.mp hm with hKf | hS'
          · have hwZ : w ∈ d.Z := (Finset.mem_inter.mp (hW_sub hwW)).1
            have hwNotH : w ∉ d.H := fun hh => (Finset.mem_sdiff.mp hwZ).2 (d.H_subset_T hh)
            rcases Finset.mem_union.mp hKf with h1 | hP4
            · rcases Finset.mem_union.mp h1 with hRH | hM₃
              · exact hwNotH (Finset.mem_inter.mp hRH).2
              · exact hwNotH (hNH (hM_N (hM₃_M (hM₃0_M₃ hM₃))))
            · rcases mem_map_erase_listUnion.mp hP4 with ⟨U, hU_p4, hwU⟩
              exact hwNotH (peel.hpeeled_sub U (List.mem_of_mem_filter hU_p4) (Finset.erase_subset _ _ hwU))
          · exact Finset.disjoint_left.mp hBs_disj_W
              (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hS') hwW
        have hwIn : w ∈ D.inNbrsSet (K_fix ∪ S) \ (K_fix ∪ S) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ w, a, Finset.mem_union_right K_fix haS, hwa_adj⟩, hwNotK⟩
        exact Finset.mem_sdiff.mpr ⟨hwW, Finset.disjoint_right.mp (hQstar_disj S hS) hwIn⟩
      have hd : Set.PairwiseDisjoint (↑(B_good ∩ S) : Set V) Wfib := fun a₁ _ a₂ _ hne =>
        Finset.disjoint_left.mpr fun w h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hnat : ∑ a ∈ B_good ∩ S, fLoad a ≤ (W \ Qstar S).card := by
        rw [← Finset.card_biUnion hd]; exact Finset.card_le_card hsub
      have hcast : (∑ a ∈ B_good ∩ S, (fLoad a : ℝ)) ≤ ((W \ Qstar S).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hnat
      have heq : (∑ a ∈ B_good, if a ∈ S then (fLoad a : ℝ) else 0) =
          ∑ a ∈ B_good ∩ S, (fLoad a : ℝ) := by
        rw [← Finset.sum_filter]; congr 1
      linarith
    calc (W.card : ℝ) - gamma * ((d.H_A R₀).card - (d.Bad R₀).card : ℝ)
        = (∑ a ∈ d.Good R₀, (fLoad a : ℝ)) - gamma * ((d.Good R₀).card : ℝ) := by
            rw [hW_card_eq_sum, hGood_card, Nat.cast_sub hBad_le]
      _ = ∑ a ∈ d.Good R₀, ((fLoad a : ℝ) - gamma) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ d.Good R₀, (if 3 ≤ fLoad a then (fLoad a : ℝ) * kappaRescued34 (6 - fLoad a) else 0) :=
            Finset.sum_le_sum fun a ha =>
              good_load_kappa_bound ((hfLoad_le_inDeg a ha).trans (hΔ a))
      _ = ∑ a ∈ B_good, (fLoad a : ℝ) * kappaRescued34 (6 - fLoad a) := by
            rw [← Finset.sum_filter]
      _ ≤ ∑ a ∈ B_good, (fLoad a : ℝ) * pMarg a := by
            refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have haBs : a ∈ B_s := Finset.mem_union_left _ (Finset.mem_union_left _ ha)
            have hle : D.inDegOn B_s a ≤ 6 - fLoad a := by have := hBgood_deg a ha; omega
            exact (kappaRescued34_anti hle).trans (hp_ge a haBs)
      _ = ∑ S ∈ KP_fam, μ S * (∑ a ∈ B_good, if a ∈ S then (fLoad a : ℝ) else 0) := by
            change ∑ a ∈ B_good, (fLoad a : ℝ) * (∑ S ∈ KP_fam, if a ∈ S then μ S else 0) = _
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
      _ ≤ ∑ S ∈ KP_fam, μ S * ((W \ Qstar S).card : ℝ) :=
            Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hpt S hS) (hμ.1 S hS)
  -- Helper score functions.
  let EstarOf : Finset V → Finset V → ℝ := fun S A =>
    ∑ v ∈ A ∩ D.closedIn (Qstar S), ell v
  let τstarOf : Finset V → Finset V → ℝ := fun S A =>
    ((A ∩ D.inNbrsSet (Qstar S)).card : ℝ)
  let EN : ℝ := ∑ v ∈ N ∩ D.closedInOn d.F R₀, ell v
  let τN : ℝ := ((N ∩ D.inNbrsOnSet d.F R₀).card : ℝ)
  let EU : Finset V → ℝ := fun U => ∑ v ∈ U ∩ D.closedInOn d.F R₀, ell v
  let τU : Finset V → ℝ := fun U => ((U ∩ D.inNbrsOnSet d.F R₀).card : ℝ)
  let σU : Finset V → ℝ := fun U => ((U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card : ℝ)
  -- Partition `J` according to the part of `wit e`.
  let J_N : Finset V := J.filter (fun e => wit e ∈ N)
  let J_1 : Finset V := J.filter (fun e => wit e ∉ d.H)
  let J_U : Finset V → Finset V := fun U => J.filter (fun e => wit e ∈ U)
  let GN : Finset V → ℝ := fun S =>
    EstarOf S N + τstarOf S N - ((J_N ∩ Qstar S).card : ℝ)
  have hJN_le_ED : ∀ S, ((J_N ∩ Qstar S).card : ℝ) ≤ EstarOf S D_set := by
    intro S
    have hsub : (J_N ∩ Qstar S).image wit ⊆ D_set ∩ D.closedIn (Qstar S) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      rcases Finset.mem_inter.mp he with ⟨heJN, heQs⟩
      rcases Finset.mem_filter.mp heJN with ⟨heJ, hwN⟩
      obtain ⟨hwS₁, hwe⟩ := hwit_spec e heJ
      rcases Finset.mem_sdiff.mp hwS₁ with ⟨hwIR, hwNotIRT⟩
      have hwNotI : wit e ∉ I_set := fun hI => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hI).2).2 with ⟨r, hrR, hwr⟩
        exact hwNotIRT (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwIR).1,
          Finset.mem_filter.mpr ⟨hNF hwN, r,
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hrR).2, hNT (hR_N hrR)⟩, hwr⟩⟩)
      have hwD : wit e ∈ D_set := Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hwN, (Finset.mem_inter.mp hwIR).2⟩, hwNotI⟩
      exact Finset.mem_inter.mpr ⟨hwD, D.mem_closedIn.mpr (Or.inr ⟨e, heQs, hwe⟩)⟩
    have hcard : (J_N ∩ Qstar S).card ≤ (D_set ∩ D.closedIn (Qstar S)).card := by
      rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
      exact Finset.card_le_card hsub
    refine (Nat.cast_le.mpr hcard).trans ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvH : v ∈ d.H := hNH (hD_N (Finset.mem_inter.mp hv).1)
    have hw2 : 2 ≤ d.w v := (Finset.mem_filter.mp hvH).2
    simpa [ell] using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ d.w v - 1 by omega)
  have hJ1_le_τ1 : ∀ S, ((J_1 ∩ Qstar S).card : ℝ) ≤ τstarOf S (d.T \ d.H) := by
    intro S
    have hsub : (J_1 ∩ Qstar S).image wit ⊆ (d.T \ d.H) ∩ D.inNbrsSet (Qstar S) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      rcases Finset.mem_inter.mp he with ⟨heJ1, heQs⟩
      rcases Finset.mem_filter.mp heJ1 with ⟨heJ, hwNotH⟩
      obtain ⟨hwS₁, hwe⟩ := hwit_spec e heJ
      have hwT : wit e ∈ d.T := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwS₁).1).1
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwT, hwNotH⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heQs, hwe⟩⟩
    have hcard : (J_1 ∩ Qstar S).card ≤ ((d.T \ d.H) ∩ D.inNbrsSet (Qstar S)).card := by
      rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
      exact Finset.card_le_card hsub
    exact Nat.cast_le.mpr hcard
  have hJU_le_diff : ∀ U ∈ peel.peeled, (J_U U).card ≤ (U ∩ D.inNbrsOnSet d.F R₀).card -
      (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card := by
    intro U _
    have hsub : (J_U U).image wit ⊆ (U ∩ D.inNbrsOnSet d.F R₀) \ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heJ, hvU⟩
      obtain ⟨hwS₁, _⟩ := hwit_spec e heJ
      rcases Finset.mem_sdiff.mp hwS₁ with ⟨hwIR, hwNotIRT⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvU, (Finset.mem_inter.mp hwIR).2⟩,
        fun h => hwNotIRT (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwIR).1, (Finset.mem_inter.mp h).2⟩)⟩
    have hsub2 : U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) ⊆ U ∩ D.inNbrsOnSet d.F R₀ := fun v hv => by
      rcases Finset.mem_inter.mp hv with ⟨hvU, hvIn⟩
      rcases (Finset.mem_filter.mp hvIn).2 with ⟨r, hr, hvr⟩
      exact Finset.mem_inter.mpr ⟨hvU, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hvIn).1, r, (Finset.mem_inter.mp hr).1, hvr⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (hwit_inj.mono (Finset.filter_subset _ J)),
      Finset.card_sdiff_of_subset hsub2] at hcard
    exact hcard
  have hJ_split : ∀ S, ((J ∩ Qstar S).card : ℝ) = ((J_N ∩ Qstar S).card : ℝ) +
      ((J_1 ∩ Qstar S).card : ℝ) + (peel.peeled.map (fun U => ((J_U U ∩ Qstar S).card : ℝ))).sum := by
    intro S
    have hdisj_N1 : Disjoint (J_N ∩ Qstar S) (J_1 ∩ Qstar S) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
          (hNH (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2)
    have hdisj_U : ∀ L : List (Finset V), L.Pairwise Disjoint →
        (J.filter (fun e => wit e ∈ listUnion L) ∩ Qstar S).card =
          (L.map (fun U => (J_U U ∩ Qstar S).card)).sum := by
      intro L hpw
      induction L with
      | nil => simp [listUnion]
      | cons U rest ih =>
        rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_r⟩
        have heq : J.filter (fun e => wit e ∈ listUnion (U :: rest)) ∩ Qstar S =
            (J_U U ∩ Qstar S) ∪ (J.filter (fun e => wit e ∈ listUnion rest) ∩ Qstar S) := by
          ext e
          have hlu : listUnion (U :: rest) = U ∪ listUnion rest := rfl
          simp only [hlu, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, J_U]
          tauto
        have hd : Disjoint (J_U U ∩ Qstar S) (J.filter (fun e => wit e ∈ listUnion rest) ∩ Qstar S) :=
          Finset.disjoint_left.mpr fun e h1 h2 => by
            rcases mem_listUnion.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2 with ⟨W, hWr, hwW⟩
            exact Finset.disjoint_left.mp (hhead W hWr) (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2 hwW
        rw [heq, Finset.card_union_of_disjoint hd, ih hpw_r]; simp
    have hJ_eq : J ∩ Qstar S = (J_N ∩ Qstar S) ∪ (J_1 ∩ Qstar S) ∪
        (J.filter (fun e => wit e ∈ listUnion peel.peeled) ∩ Qstar S) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_inter, J_N, J_1, Finset.mem_filter]
      constructor
      · rintro ⟨heJ, heQs⟩
        by_cases hwH : wit e ∈ d.H
        · rw [← peel.hcover, Finset.mem_union] at hwH
          rcases hwH with hwN | hwL
          · exact Or.inl (Or.inl ⟨⟨heJ, hwN⟩, heQs⟩)
          · exact Or.inr ⟨⟨heJ, hwL⟩, heQs⟩
        · exact Or.inl (Or.inr ⟨⟨heJ, hwH⟩, heQs⟩)
      · rintro ((⟨⟨heJ, _⟩, heQs⟩ | ⟨⟨heJ, _⟩, heQs⟩) | ⟨⟨heJ, _⟩, heQs⟩) <;> exact ⟨heJ, heQs⟩
    have hdisj_N1_L : Disjoint ((J_N ∩ Qstar S) ∪ (J_1 ∩ Qstar S))
        (J.filter (fun e => wit e ∈ listUnion peel.peeled) ∩ Qstar S) :=
      Finset.disjoint_union_left.mpr ⟨
        Finset.disjoint_left.mpr fun e h1 h2 => by
          rcases mem_listUnion.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2 with ⟨U, hU, hwU⟩
          exact Finset.disjoint_left.mp (peel.hpeeled_disj_N U hU) hwU
            (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2,
        Finset.disjoint_left.mpr fun e h1 h2 => by
          rcases mem_listUnion.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2 with ⟨U, hU, hwU⟩
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2 (peel.hpeeled_sub U hU hwU)⟩
    have hnat : (J ∩ Qstar S).card = (J_N ∩ Qstar S).card + (J_1 ∩ Qstar S).card +
        (peel.peeled.map (fun U => (J_U U ∩ Qstar S).card)).sum := by
      rw [hJ_eq, Finset.card_union_of_disjoint hdisj_N1_L, Finset.card_union_of_disjoint hdisj_N1,
        hdisj_U peel.peeled peel.hpeeled_pairwise]
    rw [← list_sum_nat_cast]; exact_mod_cast hnat
  -- Split `d.E R₀`, `d.τ R₀`, `EstarOf S d.T`, `τstarOf S d.T` across `T \ H`, `N`, and `peel.peeled`.
  have hT_part_disj1 : Disjoint (d.T \ d.H) N := Finset.sdiff_disjoint.mono_right hNH
  have hT_part_disj2 : Disjoint ((d.T \ d.H) ∪ N) (listUnion peel.peeled) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun v hv1 hvL => by
        rcases mem_listUnion.mp hvL with ⟨U, hU, hvU⟩
        exact (Finset.mem_sdiff.mp hv1).2 (peel.hpeeled_sub U hU hvU), hH_part_N⟩
  have hT_eq_part : d.T = ((d.T \ d.H) ∪ N) ∪ listUnion peel.peeled := by
    rw [Finset.union_assoc, peel.hcover, Finset.sdiff_union_of_subset d.H_subset_T]
  have hsum_inter_list : ∀ (L : List (Finset V)) (A : Finset V), L.Pairwise Disjoint →
      ∑ v ∈ listUnion L ∩ A, ell v = (L.map (fun U => ∑ v ∈ U ∩ A, ell v)).sum := by
    intro L A hpw
    induction L with
    | nil => simp [listUnion]
    | cons U rest ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_r⟩
      have hd : Disjoint (U ∩ A) (listUnion rest ∩ A) :=
        Finset.disjoint_left.mpr fun v h1 h2 => by
          rcases mem_listUnion.mp (Finset.mem_inter.mp h2).1 with ⟨W, hWr, hvW⟩
          exact Finset.disjoint_left.mp (hhead W hWr) (Finset.mem_inter.mp h1).1 hvW
      have hlu : listUnion (U :: rest) = U ∪ listUnion rest := rfl
      simp only [hlu, Finset.union_inter_distrib_right, List.map_cons, List.sum_cons]
      rw [Finset.sum_union hd, ih hpw_r]
  have hcard_inter_list : ∀ (L : List (Finset V)) (A : Finset V), L.Pairwise Disjoint →
      (listUnion L ∩ A).card = (L.map (fun U => (U ∩ A).card)).sum := by
    intro L A hpw
    induction L with
    | nil => simp [listUnion]
    | cons U rest ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_r⟩
      have hd : Disjoint (U ∩ A) (listUnion rest ∩ A) :=
        Finset.disjoint_left.mpr fun v h1 h2 => by
          rcases mem_listUnion.mp (Finset.mem_inter.mp h2).1 with ⟨W, hWr, hvW⟩
          exact Finset.disjoint_left.mp (hhead W hWr) (Finset.mem_inter.mp h1).1 hvW
      have hlu : listUnion (U :: rest) = U ∪ listUnion rest := rfl
      simp only [hlu, Finset.union_inter_distrib_right, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint hd, ih hpw_r]
  have hE_split : (d.E R₀ : ℝ) = (∑ v ∈ (d.T \ d.H) ∩ D.closedInOn d.F R₀, ell v) + EN +
      (peel.peeled.map EU).sum := by
    change ((∑ v ∈ d.T ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) = _
    rw [Nat.cast_sum]
    conv_lhs => rw [hT_eq_part, Finset.union_inter_distrib_right]
    rw [Finset.sum_union (hT_part_disj2.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.union_inter_distrib_right,
      Finset.sum_union (hT_part_disj1.mono Finset.inter_subset_left Finset.inter_subset_left),
      hsum_inter_list peel.peeled _ peel.hpeeled_pairwise]
  have hτ_split : (d.τ R₀ : ℝ) = (((d.T \ d.H) ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + τN +
      (peel.peeled.map τU).sum := by
    have hnat : d.τ R₀ = ((d.T \ d.H) ∩ D.inNbrsOnSet d.F R₀).card +
        (N ∩ D.inNbrsOnSet d.F R₀).card +
        (peel.peeled.map (fun U => (U ∩ D.inNbrsOnSet d.F R₀).card)).sum := by
      unfold MinQKDecomp.τ
      conv_lhs => rw [hT_eq_part, Finset.union_inter_distrib_right]
      rw [Finset.card_union_of_disjoint (hT_part_disj2.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint (hT_part_disj1.mono Finset.inter_subset_left Finset.inter_subset_left),
        hcard_inter_list peel.peeled _ peel.hpeeled_pairwise]
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa only [Nat.cast_add, list_sum_nat_cast, τN, τU] using hcast
  have hEstar_split : ∀ S, EstarOf S d.T = EstarOf S (d.T \ d.H) + EstarOf S N +
      (peel.peeled.map (EstarOf S)).sum := by
    intro S; unfold EstarOf
    conv_lhs => rw [hT_eq_part, Finset.union_inter_distrib_right]
    rw [Finset.sum_union (hT_part_disj2.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.union_inter_distrib_right,
      Finset.sum_union (hT_part_disj1.mono Finset.inter_subset_left Finset.inter_subset_left),
      hsum_inter_list peel.peeled _ peel.hpeeled_pairwise]
  have hτstar_split : ∀ S, τstarOf S d.T = τstarOf S (d.T \ d.H) + τstarOf S N +
      (peel.peeled.map (τstarOf S)).sum := by
    intro S
    have hnat : (d.T ∩ D.inNbrsSet (Qstar S)).card =
        ((d.T \ d.H) ∩ D.inNbrsSet (Qstar S)).card +
        (N ∩ D.inNbrsSet (Qstar S)).card +
        (peel.peeled.map (fun U => (U ∩ D.inNbrsSet (Qstar S)).card)).sum := by
      conv_lhs => rw [hT_eq_part, Finset.union_inter_distrib_right]
      rw [Finset.card_union_of_disjoint (hT_part_disj2.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint (hT_part_disj1.mono Finset.inter_subset_left Finset.inter_subset_left),
        hcard_inter_list peel.peeled _ peel.hpeeled_pairwise]
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa only [Nat.cast_add, list_sum_nat_cast, τstarOf] using hcast
  -- **Eq. (5):** Combine `γ * Eq.(3a) + 𝔼 Eq.(4) + Eq.(3b) + 𝔼 |W \ Q*|`.
  have hEq5 : aPrice * (EN + τN) + (∑ S ∈ KP_fam, μ S * GN S) +
      (peel.peeled.map (fun U => aPrice * EU U + gamma * τU U + σU U +
        ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U))).sum ≤ aPrice * (d.y : ℝ) := by
    have h3a_r : (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) + ((d.H_A R₀).card : ℝ) + ((d.Z \ R₀).card : ℝ) ≤ (d.y : ℝ) := by
      exact_mod_cast hEq3b
    have h3b_r : (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) ≤ (J.card : ℝ) + ((d.Z \ R₀).card : ℝ) +
        ((d.Bad R₀).card : ℝ) + (W.card : ℝ) := by exact_mod_cast hEq4_local
    have h4_pt : ∀ S ∈ KP_fam,
        EstarOf S d.T + τstarOf S d.T + ((W \ Qstar S).card : ℝ) + ((J \ Qstar S).card : ℝ) ≤ (d.y : ℝ) := by
      intro S _
      have hg := d.global_trim (hQstar_qk S)
      have hg_r : EstarOf S d.T + τstarOf S d.T + ((d.Z \ Qstar S).card : ℝ) ≤ (d.y : ℝ) := by
        unfold EstarOf τstarOf ell
        have hcast : (((∑ v ∈ d.T ∩ D.closedIn (Qstar S), (d.w v - 1)) +
            (d.T ∩ D.inNbrsSet (Qstar S)).card + (d.Z \ Qstar S).card : ℕ) : ℝ) ≤ (d.y : ℝ) :=
          Nat.cast_le.mpr hg
        push_cast [Nat.cast_sum] at hcast; exact hcast
      have hJW_sub : (W \ Qstar S).card + (J \ Qstar S).card ≤ (d.Z \ Qstar S).card := by
        rw [← Finset.card_union_of_disjoint (hdisj_JW.symm.mono Finset.sdiff_subset Finset.sdiff_subset)]
        exact Finset.card_le_card (Finset.union_subset
          (Finset.sdiff_subset_sdiff (hW_sub.trans Finset.inter_subset_left) Finset.Subset.rfl)
          (Finset.sdiff_subset_sdiff (hJ_sub.trans Finset.inter_subset_left) Finset.Subset.rfl))
      have hJW_r : ((W \ Qstar S).card : ℝ) + ((J \ Qstar S).card : ℝ) ≤ ((d.Z \ Qstar S).card : ℝ) := by
        exact_mod_cast hJW_sub
      linarith
    have h4_exp : (∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T)) +
        (∑ S ∈ KP_fam, μ S * ((W \ Qstar S).card : ℝ)) +
        (∑ S ∈ KP_fam, μ S * ((J \ Qstar S).card : ℝ)) ≤ (d.y : ℝ) := by
      have hsum : ∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T +
          ((W \ Qstar S).card : ℝ) + ((J \ Qstar S).card : ℝ)) ≤ ∑ S ∈ KP_fam, μ S * (d.y : ℝ) :=
        Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h4_pt S hS) (hμ.1 S hS)
      have h1 : ∑ S ∈ KP_fam, μ S * (d.y : ℝ) = (d.y : ℝ) := by
        rw [← Finset.sum_mul, hμ.2.2, one_mul]
      have h2 : ∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T +
          ((W \ Qstar S).card : ℝ) + ((J \ Qstar S).card : ℝ)) =
          (∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T)) +
          (∑ S ∈ KP_fam, μ S * ((W \ Qstar S).card : ℝ)) +
          (∑ S ∈ KP_fam, μ S * ((J \ Qstar S).card : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    have hJ_minus_eq : ∀ S, (J.card : ℝ) - ((J \ Qstar S).card : ℝ) = ((J ∩ Qstar S).card : ℝ) := fun S => by
      have hcast : ((J \ Qstar S).card : ℝ) + ((J ∩ Qstar S).card : ℝ) = (J.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_inter J (Qstar S)
      linarith
    have hJ_exp : (J.card : ℝ) - (∑ S ∈ KP_fam, μ S * ((J \ Qstar S).card : ℝ)) =
        ∑ S ∈ KP_fam, μ S * ((J ∩ Qstar S).card : ℝ) := by
      calc (J.card : ℝ) - (∑ S ∈ KP_fam, μ S * ((J \ Qstar S).card : ℝ))
          = (∑ S ∈ KP_fam, μ S * (J.card : ℝ)) - (∑ S ∈ KP_fam, μ S * ((J \ Qstar S).card : ℝ)) := by
              rw [← Finset.sum_mul, hμ.2.2, one_mul]
        _ = ∑ S ∈ KP_fam, μ S * ((J.card : ℝ) - ((J \ Qstar S).card : ℝ)) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun S _ => by ring
        _ = ∑ S ∈ KP_fam, μ S * ((J ∩ Qstar S).card : ℝ) := by
              refine Finset.sum_congr rfl fun S _ => by rw [hJ_minus_eq S]
    have hcomb1 : aPrice * ((d.E R₀ : ℝ) + (d.τ R₀ : ℝ)) +
        (∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T - ((J ∩ Qstar S).card : ℝ))) ≤
        aPrice * (d.y : ℝ) := by
      have hγ_pos : 0 ≤ gamma := by unfold gamma; norm_num
      have hγ_ge1 : (1 : ℝ) ≤ gamma := by unfold gamma; norm_num
      have ha_eq : aPrice = 1 + gamma := by unfold aPrice gamma; norm_num
      have hz0 : (0 : ℝ) ≤ ((d.Z \ R₀).card : ℝ) := Nat.cast_nonneg _
      have hb0' : (0 : ℝ) ≤ ((d.Bad R₀).card : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left h3a_r hγ_pos
      have hsub_exp : ∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T - ((J ∩ Qstar S).card : ℝ)) =
          (∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T)) -
          (∑ S ∈ KP_fam, μ S * ((J ∩ Qstar S).card : ℝ)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub_exp, ← hJ_exp, ha_eq]; nlinarith
    have hterm_eq : ∀ S, EstarOf S d.T + τstarOf S d.T - ((J ∩ Qstar S).card : ℝ) =
        (EstarOf S (d.T \ d.H) + (τstarOf S (d.T \ d.H) - ((J_1 ∩ Qstar S).card : ℝ))) +
        GN S +
        (peel.peeled.map (fun U => EstarOf S U + τstarOf S U - ((J_U U ∩ Qstar S).card : ℝ))).sum := by
      intro S; rw [hEstar_split S, hτstar_split S, hJ_split S, list_sum_sub, list_sum_add]; unfold GN; ring
    have hdrop1_nn : ∀ S, 0 ≤ EstarOf S (d.T \ d.H) + (τstarOf S (d.T \ d.H) - ((J_1 ∩ Qstar S).card : ℝ)) :=
      fun S => by linarith [Finset.sum_nonneg (s := (d.T \ d.H) ∩ D.closedIn (Qstar S)) (fun v _ => hell_nn v), hJ1_le_τ1 S]
    have hpeel_drop : ∀ U ∈ peel.peeled,
        gamma * τU U + σU U + ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U) ≤
        aPrice * τU U + ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U - ((J_U U ∩ Qstar S).card : ℝ)) := by
      intro U hU
      have hσ_le : (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card ≤ (U ∩ D.inNbrsOnSet d.F R₀).card :=
        Finset.card_le_card fun v hv => by
          rcases Finset.mem_inter.mp hv with ⟨hvU, hvIn⟩
          rcases (Finset.mem_filter.mp hvIn).2 with ⟨r, hr, hvr⟩
          exact Finset.mem_inter.mpr ⟨hvU, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hvIn).1, r, (Finset.mem_inter.mp hr).1, hvr⟩⟩
      have hcard_le : ((J_U U).card : ℝ) ≤ τU U - σU U := by
        have hcast : ((J_U U).card : ℝ) ≤ (((U ∩ D.inNbrsOnSet d.F R₀).card -
            (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card : ℕ) : ℝ) := Nat.cast_le.mpr (hJU_le_diff U hU)
        rwa [Nat.cast_sub hσ_le] at hcast
      have hJU_exp_le : ∑ S ∈ KP_fam, μ S * ((J_U U ∩ Qstar S).card : ℝ) ≤ ((J_U U).card : ℝ) := by
        calc ∑ S ∈ KP_fam, μ S * ((J_U U ∩ Qstar S).card : ℝ)
            ≤ ∑ S ∈ KP_fam, μ S * ((J_U U).card : ℝ) :=
              Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (hμ.1 S hS)
          _ = ((J_U U).card : ℝ) := by rw [← Finset.sum_mul, hμ.2.2, one_mul]
      have hsub_e : ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U - ((J_U U ∩ Qstar S).card : ℝ)) =
          (∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U)) -
          (∑ S ∈ KP_fam, μ S * ((J_U U ∩ Qstar S).card : ℝ)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      have ha_eq : aPrice = 1 + gamma := by unfold aPrice gamma; norm_num
      rw [hsub_e, ha_eq]; linarith
    have hsplit_exp :
        (∑ S ∈ KP_fam, μ S * GN S) +
        (peel.peeled.map (fun U => ∑ S ∈ KP_fam,
          μ S * (EstarOf S U + τstarOf S U - ((J_U U ∩ Qstar S).card : ℝ)))).sum ≤
        ∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T - ((J ∩ Qstar S).card : ℝ)) := by
      have hsum_eq : ∑ S ∈ KP_fam, μ S * (EstarOf S d.T + τstarOf S d.T - ((J ∩ Qstar S).card : ℝ)) =
          (∑ S ∈ KP_fam, μ S * (EstarOf S (d.T \ d.H) + (τstarOf S (d.T \ d.H) - ((J_1 ∩ Qstar S).card : ℝ)))) +
          (∑ S ∈ KP_fam, μ S * GN S) +
          (peel.peeled.map (fun U => ∑ S ∈ KP_fam,
            μ S * (EstarOf S U + τstarOf S U - ((J_U U ∩ Qstar S).card : ℝ)))).sum := by
        calc _ = ∑ S ∈ KP_fam, μ S * ((EstarOf S (d.T \ d.H) + (τstarOf S (d.T \ d.H) - ((J_1 ∩ Qstar S).card : ℝ))) +
                  GN S +
                  (peel.peeled.map (fun U => EstarOf S U + τstarOf S U - ((J_U U ∩ Qstar S).card : ℝ))).sum) :=
              Finset.sum_congr rfl fun S _ => congrArg (μ S * ·) (hterm_eq S)
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              rw [expect_list_sum]
      have hnn : 0 ≤ ∑ S ∈ KP_fam, μ S * (EstarOf S (d.T \ d.H) +
          (τstarOf S (d.T \ d.H) - ((J_1 ∩ Qstar S).card : ℝ))) :=
        Finset.sum_nonneg fun S hS => mul_nonneg (hμ.1 S hS) (hdrop1_nn S)
      linarith
    have hEτ_split_lhs :
        aPrice * (EN + τN) + (peel.peeled.map (fun U => aPrice * EU U + aPrice * τU U)).sum ≤
        aPrice * ((d.E R₀ : ℝ) + (d.τ R₀ : ℝ)) := by
      have ha0 : 0 ≤ aPrice := by unfold aPrice; norm_num
      have h1nn : 0 ≤ ∑ v ∈ (d.T \ d.H) ∩ D.closedInOn d.F R₀, ell v :=
        Finset.sum_nonneg fun _ _ => hell_nn _
      have h2nn : 0 ≤ (((d.T \ d.H) ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := Nat.cast_nonneg _
      rw [hE_split, hτ_split, list_sum_add, list_sum_const_mul, list_sum_const_mul]
      nlinarith
    have hpeel_sum_le :
        (peel.peeled.map (fun U => aPrice * EU U + gamma * τU U + σU U +
          ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U))).sum ≤
        (peel.peeled.map (fun U => aPrice * EU U + aPrice * τU U)).sum +
        (peel.peeled.map (fun U => ∑ S ∈ KP_fam,
          μ S * (EstarOf S U + τstarOf S U - ((J_U U ∩ Qstar S).card : ℝ)))).sum := by
      rw [← list_sum_add]
      refine list_sum_le_sum fun U hU => by linarith [hpeel_drop U hU]
    linarith
  -- Step 5 (§1.4): Every peeled cycle `U` pays at least `aPrice * ∑ v ∈ U, ell v`.
  have hpeel_pays : ∀ U ∈ peel.peeled,
      aPrice * (∑ v ∈ U, ell v) ≤ aPrice * EU U + gamma * τU U + σU U +
        ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U) := by
    intro U hU
    have hUH : U ⊆ d.H := peel.hpeeled_sub U hU
    have hUF : U ⊆ d.F := hUH.trans d.H_subset_F
    obtain ⟨cd⟩ := peel.hcycle U hU
    by_cases hmiss : bOf U ∈ D.closedInOn d.F R₀
    · have hU_sub_B : U ⊆ D.closedInOn d.F R₀ := fun v hv => by
        by_cases hvb : v = bOf U
        · exact hvb ▸ hmiss
        · exact hpeel_cov U hU (Finset.mem_erase.mpr ⟨hvb, hv⟩)
      have hEU_eq : EU U = ∑ v ∈ U, ell v := by unfold EU; rw [Finset.inter_eq_left.mpr hU_sub_B]
      have h1 : 0 ≤ gamma * τU U := mul_nonneg (by unfold gamma; norm_num) (Nat.cast_nonneg _)
      have h2 : 0 ≤ σU U := Nat.cast_nonneg _
      have h3 : 0 ≤ ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U) :=
        Finset.sum_nonneg fun S hS => mul_nonneg (hμ.1 S hS)
          (add_nonneg (Finset.sum_nonneg fun _ _ => hell_nn _) (Nat.cast_nonneg _))
      rw [hEU_eq]; linarith
    · have ⟨hsdiff, hτ_ge1, hτ1_imp⟩ :=
        peeled_cycle_miss_analysis d hUH cd (hb_mem U hU) hR₀_ind (hpeel_cov U hU) hmiss
      have hEU_split : (∑ v ∈ U, ell v) = EU U + ell (bOf U) := by
        have hpart : U = (U ∩ D.closedInOn d.F R₀) ∪ (U \ D.closedInOn d.F R₀) := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        conv_lhs => rw [hpart]
        rw [Finset.sum_union (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right),
          hsdiff, Finset.sum_singleton]
      rw [hEU_split, mul_add]
      by_cases hp4 : IsPureFour d U
      · have hell3 : ell (bOf U) = 3 := by dsimp only [ell]; rw [hp4 (bOf U) (hb_mem U hU)]; norm_num
        have hσ_ge1 : 1 ≤ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card :=
          pureFour_missed_sigma_pos d hΔ hUH cd hp4 (hb_mem U hU) hR₀_F hR₀_max hmiss
        have hpt : ∀ S ∈ KP_fam, (3 * (U.card - 1) + 1 : ℝ) ≤ EstarOf S U + τstarOf S U := by
          intro S hS
          have hU_p4 : U ∈ pure4List := List.mem_filter.mpr ⟨hU, decide_eq_true hp4⟩
          have her_cov : U.erase (b4 U) ⊆ D.closedIn (Qstar S) := fun v hv =>
            hQstar_cov S hS (Finset.mem_union_left S (Finset.mem_union_right _
              (mem_map_erase_listUnion.mpr ⟨U, hU_p4, hv⟩)))
          have hE_ge : (3 * (U.card - 1) : ℝ) ≤ EstarOf S U := by
            have hsub : U.erase (b4 U) ⊆ U ∩ D.closedIn (Qstar S) :=
              Finset.subset_inter (Finset.erase_subset _ _) her_cov
            have hsum_er : ∑ v ∈ U.erase (b4 U), ell v = (3 * (U.card - 1) : ℝ) := by
              have hcongr : ∑ v ∈ U.erase (b4 U), ell v = ∑ _v ∈ U.erase (b4 U), (3 : ℝ) :=
                Finset.sum_congr rfl fun v hv => by
                  dsimp only [ell]; rw [hp4 v (Finset.erase_subset _ _ hv)]; norm_num
              rw [hcongr, Finset.sum_const, nsmul_eq_mul,
                Finset.card_erase_of_mem (hb4_spec U hU).1, Nat.cast_sub (by have := cd.hcard; omega)]
              push_cast; ring
            rw [← hsum_er]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hell_nn _
          have hτ_ge : (1 : ℝ) ≤ τstarOf S U := by
            have hb4U : b4 U ∈ U := (hb4_spec U hU).1
            let q := cd.next (b4 U)
            let p := cd.next q
            have hqU : q ∈ U := cd.hnext_mem _ hb4U
            have hpU : p ∈ U := cd.hnext_mem _ hqU
            have hq_ne_b4 : q ≠ b4 U := (asymCycle_distinct cd hb4U).2.1
            have hp_ne_b4 : p ≠ b4 U := fun heq => by
              have h := congrArg cd.prev heq
              rw [cd.hprev_next q hqU] at h
              exact (asymCycle_distinct cd hb4U).2.2 h
            have hp_er : p ∈ U.erase (b4 U) := Finset.mem_erase.mpr ⟨hp_ne_b4, hpU⟩
            have hqp : D.adj q p := (cd.hnext_adj q hqU).1
            by_cases hpQ : p ∈ Qstar S
            · have hpos : 1 ≤ (U ∩ D.inNbrsSet (Qstar S)).card :=
                Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr
                  ⟨hqU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpQ, hqp⟩⟩⟩
              unfold τstarOf; exact_mod_cast hpos
            · rcases D.mem_closedIn.mp (her_cov hp_er) with hpQ' | ⟨z, hzQ, hpz⟩
              · exact False.elim (hpQ hpQ')
              · have hpos : 1 ≤ (U ∩ D.inNbrsSet (Qstar S)).card :=
                  Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr
                    ⟨hpU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzQ, hpz⟩⟩⟩
                unfold τstarOf; exact_mod_cast hpos
          linarith
        have hexp := le_expect_of_forall_le hμ hpt
        have hpr := peeled_pure4_price cd.hcard hτ_ge1 hσ_ge1
        rw [hell3]; unfold τU σU; linarith
      · have hw3 : d.w (bOf U) = 3 := hb_w3 U hU hp4
        have hell2 : ell (bOf U) = 2 := by dsimp only [ell]; rw [hw3]; norm_num
        have hU_np4 : U ∈ nonPure4List := List.mem_filter.mpr ⟨hU, decide_eq_true hp4⟩
        have hv_sc_ge2 : ∀ S v, v ∈ U → v ∈ D.closedIn (Qstar S) →
            (2 : ℝ) ≤ (if v ∈ D.closedIn (Qstar S) then ell v else 0) +
              (if v ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0) := fun S v hvU hvB => by
          rw [ite_eq_left hvB]
          have hw_ge3 : 3 ≤ d.w v := by rcases peel.hw_34 U hU v hvU with h | h <;> omega
          have he2 : (2 : ℝ) ≤ ell v := by
            simpa [ell] using (Nat.cast_le (α := ℝ)).mpr (show 2 ≤ d.w v - 1 by omega)
          have h0 : (0 : ℝ) ≤ if v ∈ D.inNbrsSet (Qstar S) then 1 else 0 := by split_ifs <;> norm_num
          linarith
        have hsc_sum : ∀ S, EstarOf S U + τstarOf S U =
            ∑ v ∈ U, ((if v ∈ D.closedIn (Qstar S) then ell v else 0) +
              (if v ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0)) := fun S => by
          have h1 : EstarOf S U = ∑ v ∈ U, if v ∈ D.closedIn (Qstar S) then ell v else 0 := by
            unfold EstarOf; rw [← Finset.sum_filter]; congr 1
          have h2 : τstarOf S U = ∑ v ∈ U, if v ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0 := by
            unfold τstarOf; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
          rw [Finset.sum_add_distrib, ← h1, ← h2]
        have hτ_cases : (U ∩ D.inNbrsOnSet d.F R₀).card = 1 ∨
            (U ∩ D.inNbrsOnSet d.F R₀).card = 2 ∨
            3 ≤ (U ∩ D.inNbrsOnSet d.F R₀).card := by omega
        rcases hτ_cases with hτ1 | hτ2 | hτ3
        · obtain ⟨hU_card3, hσ1, hpb_R₀, _⟩ := hτ1_imp hτ1
          obtain ⟨hpb_ne_b, hnb_ne_b, hnb_ne_pb⟩ := asymCycle_distinct cd (hb_mem U hU)
          have hpb_U : cd.prev (bOf U) ∈ U := cd.hprev_mem _ (hb_mem U hU)
          have hnb_U : cd.next (bOf U) ∈ U := cd.hnext_mem _ (hb_mem U hU)
          have hU_eq3 : U = {bOf U, cd.next (bOf U), cd.prev (bOf U)} :=
            (Finset.eq_of_subset_of_card_le (fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx1
              · exact hb_mem U hU
              · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                · exact hnb_U
                · rw [Finset.mem_singleton.mp hx2]; exact hpb_U)
              (by rw [Finset.card_insert_of_notMem (by simp [hnb_ne_b.symm, hpb_ne_b.symm]),
                Finset.card_pair hnb_ne_pb, hU_card3])).symm
          have hb_Bpeel : bOf U ∈ B_peel := Finset.mem_filter.mpr
            ⟨mem_listUnion.mpr ⟨U, hU_np4, hb_mem U hU⟩,
             fun hr => hmiss (D.mem_closedInOn.mpr ⟨hUF (hb_mem U hU), Or.inl hr⟩),
             fun r hr hbr => hmiss (D.mem_closedInOn.mpr ⟨hUF (hb_mem U hU),
               Or.inr ⟨r, (Finset.mem_inter.mp hr).1, hbr⟩⟩)⟩
          have hb_Bs : bOf U ∈ B_s := Finset.mem_union_right _ hb_Bpeel
          have hpb_Kfix : cd.prev (bOf U) ∈ K_fix :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpb_R₀, hUH hpb_U⟩))
          have hpt_tri : ∀ S ∈ KP_fam,
              3 + (if bOf U ∈ S then (2 : ℝ) else 0) ≤ EstarOf S U + τstarOf S U := by
            intro S hS
            rw [hsc_sum S, hU_eq3,
              Finset.sum_insert (by simp [hnb_ne_b.symm, hpb_ne_b.symm]),
              Finset.sum_insert (by simp [hnb_ne_pb]), Finset.sum_singleton]
            have hpb_B : cd.prev (bOf U) ∈ D.closedIn (Qstar S) :=
              hQstar_cov S hS (Finset.mem_union_left S hpb_Kfix)
            have hnb_pb_adj : D.adj (cd.next (bOf U)) (cd.prev (bOf U)) := by
              have h2eq : cd.next (cd.next (bOf U)) = cd.prev (bOf U) := by
                have hm : cd.next (cd.next (bOf U)) ∈ ({bOf U, cd.next (bOf U), cd.prev (bOf U)} : Finset V) :=
                  Finset.mem_of_subset hU_eq3.subset (cd.hnext_mem _ hnb_U)
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exfalso; have := congrArg cd.prev h1; rw [cd.hprev_next _ hnb_U] at this; exact hnb_ne_pb this
                · rcases Finset.mem_insert.mp h2 with h2' | h3
                  · exact False.elim ((asymCycle_distinct cd hnb_U).2.1 h2')
                  · exact Finset.mem_singleton.mp h3
              rw [← h2eq]; exact (cd.hnext_adj _ hnb_U).1
            have h23 : (3 : ℝ) ≤
                ((if cd.next (bOf U) ∈ D.closedIn (Qstar S) then ell (cd.next (bOf U)) else 0) +
                  (if cd.next (bOf U) ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0)) +
                ((if cd.prev (bOf U) ∈ D.closedIn (Qstar S) then ell (cd.prev (bOf U)) else 0) +
                  (if cd.prev (bOf U) ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0)) := by
              have hw_pb : 3 ≤ d.w (cd.prev (bOf U)) := by
                rcases peel.hw_34 U hU _ hpb_U with h | h <;> omega
              have hpb_e : (2 : ℝ) ≤ ell (cd.prev (bOf U)) := by
                simpa [ell] using (Nat.cast_le (α := ℝ)).mpr (show 2 ≤ d.w (cd.prev (bOf U)) - 1 by omega)
              have hnb_nn : (0 : ℝ) ≤ if cd.next (bOf U) ∈ D.closedIn (Qstar S) then ell (cd.next (bOf U)) else 0 := by
                split_ifs; exact hell_nn _; exact le_rfl
              rw [ite_eq_left hpb_B]
              by_cases hpbQ : cd.prev (bOf U) ∈ Qstar S
              · have hnb_in_Q : cd.next (bOf U) ∈ D.inNbrsSet (Qstar S) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, cd.prev (bOf U), hpbQ, hnb_pb_adj⟩
                have hpb_0 : (0 : ℝ) ≤ if cd.prev (bOf U) ∈ D.inNbrsSet (Qstar S) then 1 else 0 := by
                  split_ifs <;> norm_num
                rw [ite_eq_left hnb_in_Q]; linarith
              · rcases D.mem_closedIn.mp hpb_B with hq | ⟨z, hzQ, hzp⟩
                · exact False.elim (hpbQ hq)
                · have hpb_in_Q : cd.prev (bOf U) ∈ D.inNbrsSet (Qstar S) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzQ, hzp⟩
                  have hnb_0 : (0 : ℝ) ≤ if cd.next (bOf U) ∈ D.inNbrsSet (Qstar S) then 1 else 0 := by
                    split_ifs <;> norm_num
                  rw [ite_eq_left hpb_in_Q]; linarith
            have hb_ge : (if bOf U ∈ S then (2 : ℝ) else 0) ≤
                (if bOf U ∈ D.closedIn (Qstar S) then ell (bOf U) else 0) +
                (if bOf U ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0) := by
              by_cases hbS : bOf U ∈ S
              · rw [ite_eq_left hbS]
                exact hv_sc_ge2 S (bOf U) (hb_mem U hU) (hQstar_cov S hS (Finset.mem_union_right K_fix hbS))
              · rw [ite_eq_right hbS]; positivity
            have hadd := add_le_add hb_ge h23
            exact le_trans (le_of_eq (add_comm _ _)) (by convert hadd; exact hU_eq3.symm)
          have hexp : 3 + 2 * pMarg (bOf U) ≤ ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U) := by
            have hsum1 : ∑ S ∈ KP_fam, μ S = 1 := hμ.2.2
            calc 3 + 2 * pMarg (bOf U)
                = ∑ S ∈ KP_fam, μ S * (3 + if bOf U ∈ S then (2 : ℝ) else 0) := by
                    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
                    congr 1; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
              _ ≤ ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U) :=
                    Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hpt_tri S hS) (hμ.1 S hS)
          have hp_b : (52 / 105 : ℝ) ≤ pMarg (bOf U) :=
            (kappaRescued34_ge_52_105 (hBpeel_deg (bOf U) hb_Bpeel)).trans (hp_ge (bOf U) hb_Bs)
          have hpr := peeled_tau1_price
          rw [hell2]; unfold τU σU; rw [hτ1, hσ1]; norm_num at *; linarith
        · let Avail : Finset V := U \ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T))
          have hAvail_card : Avail.card = U.card - (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card :=
            Finset.card_sdiff_of_subset Finset.inter_subset_left
          have hσ_le2 : (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card ≤ 2 := by
            have hsub : U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) ⊆ U ∩ D.inNbrsOnSet d.F R₀ := fun v hv => by
              rcases Finset.mem_inter.mp hv with ⟨hvU, hvIn⟩
              rcases (Finset.mem_filter.mp hvIn).2 with ⟨r, hr, hvr⟩
              exact Finset.mem_inter.mpr ⟨hvU, Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hvIn).1, r, (Finset.mem_inter.mp hr).1, hvr⟩⟩
            exact (Finset.card_le_card hsub).trans (by omega)
          have hexp_av : ∀ v ∈ Avail, (2 * (52 / 105 : ℝ)) ≤
              ∑ S ∈ KP_fam, μ S * ((if v ∈ D.closedIn (Qstar S) then ell v else 0) +
                (if v ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0)) := by
            intro v hvA
            rcases Finset.mem_sdiff.mp hvA with ⟨hvU, hvNot⟩
            by_cases hvR₀ : v ∈ R₀
            · refine le_expect_of_forall_le hμ fun S hS => ?_
              have hvK : v ∈ K_fix :=
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvR₀, hUH hvU⟩))
              linarith [hv_sc_ge2 S v hvU (hQstar_cov S hS (Finset.mem_union_left S hvK))]
            · have hvBp : v ∈ B_peel := Finset.mem_filter.mpr
                ⟨mem_listUnion.mpr ⟨U, hU_np4, hvU⟩, hvR₀, fun r hr hvr =>
                  hvNot (Finset.mem_inter.mpr ⟨hvU, Finset.mem_filter.mpr
                    ⟨hUF hvU, r, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
                      d.H_subset_T (Finset.mem_inter.mp hr).2⟩, hvr⟩⟩)⟩
              have hp_v : (52 / 105 : ℝ) ≤ pMarg v :=
                (kappaRescued34_ge_52_105 (hBpeel_deg v hvBp)).trans (hp_ge v (Finset.mem_union_right _ hvBp))
              calc 2 * (52 / 105 : ℝ)
                  ≤ 2 * pMarg v := by linarith
                _ = ∑ S ∈ KP_fam, μ S * (if v ∈ S then (2 : ℝ) else 0) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
                _ ≤ ∑ S ∈ KP_fam, μ S * ((if v ∈ D.closedIn (Qstar S) then ell v else 0) +
                      (if v ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0)) :=
                      Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (by
                        by_cases hvS : v ∈ S
                        · rw [ite_eq_left hvS]
                          exact hv_sc_ge2 S v hvU (hQstar_cov S hS (Finset.mem_union_right K_fix hvS))
                        · rw [ite_eq_right hvS]; positivity) (hμ.1 S hS)
          have hexp : ((U.card - (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card : ℕ) : ℝ) * (2 * (52 / 105 : ℝ)) ≤
              ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U) := by
            calc ((U.card - (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card : ℕ) : ℝ) * (2 * (52 / 105 : ℝ))
                = ∑ _v ∈ Avail, (2 * (52 / 105 : ℝ)) := by rw [← hAvail_card, Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ v ∈ Avail, ∑ S ∈ KP_fam, μ S * ((if v ∈ D.closedIn (Qstar S) then ell v else 0) +
                    (if v ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0)) := Finset.sum_le_sum hexp_av
              _ = ∑ S ∈ KP_fam, μ S * ∑ v ∈ Avail, ((if v ∈ D.closedIn (Qstar S) then ell v else 0) +
                    (if v ∈ D.inNbrsSet (Qstar S) then (1 : ℝ) else 0)) := by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
              _ ≤ ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U) :=
                    Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (by
                      rw [hsc_sum S]
                      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by
                        split_ifs <;> positivity) (hμ.1 S hS)
          have hpr := peeled_tau2_price cd.hcard hσ_le2
          rw [hell2]; unfold τU σU; rw [hτ2]; norm_num at *; linarith
        · have hpr := peeled_tau_ge3_price hτ3
          have hσ0 : 0 ≤ σU U := Nat.cast_nonneg _
          have he0 : 0 ≤ ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U) :=
            Finset.sum_nonneg fun S hS => mul_nonneg (hμ.1 S hS)
              (add_nonneg (Finset.sum_nonneg fun _ _ => hell_nn _) (Nat.cast_nonneg _))
          rw [hell2]; unfold τU; linarith
  -- Collapse Eq. (5) using `hpeel_pays`.
  have hEq5_N : aPrice * (EN + τN) + (∑ S ∈ KP_fam, μ S * GN S) ≤
      aPrice * (d.y : ℝ) - aPrice * (peel.peeled.map (fun U => ∑ v ∈ U, ell v)).sum := by
    have hsum_peel : aPrice * (peel.peeled.map (fun U => ∑ v ∈ U, ell v)).sum ≤
        (peel.peeled.map (fun U => aPrice * EU U + gamma * τU U + σU U +
          ∑ S ∈ KP_fam, μ S * (EstarOf S U + τstarOf S U))).sum := by
      rw [← list_sum_const_mul]; exact list_sum_le_sum hpeel_pays
    linarith
  -- Step 6 (§1.5): Pointwise Second-Hit Lower Bound Eq. (6) on `G_N(S)`.
  have hGN_pt : ∀ S ∈ KP_fam,
      (∑ v ∈ R, ell v) + 3 * ((M₃.card - cycM₃.card : ℕ) : ℝ) +
        2 * ((S ∩ X).card : ℝ) + (cycM₃.card : ℝ) / 2 ≤ GN S := by
    intro S hS
    let Uset : Finset V := M₃0 ∪ (S ∩ X)
    let Hhit : Finset V := parentsOn D.asym.adj K (Uset ∩ Qstar S) ∪ (P_C \ Qstar S) ∪ (Uset \ Qstar S)
    let Shit : Finset V := P_C ∩ Qstar S
    have hdisj_M₃0_X : Disjoint M₃0 (S ∩ X) :=
      Finset.disjoint_left.mpr fun v h3 hx =>
        Finset.disjoint_left.mp hdisj_M₂M₃ (hX_M₂ (Finset.mem_inter.mp hx).2) (hM₃0_M₃ h3)
    have hM₃0_card : M₃0.card = M₃.card - cycM₃.card := by
      rw [← hbrk_card]; exact Finset.card_sdiff_of_subset (hbrk_sub.trans hCM₃)
    have hUset_card : Uset.card = (M₃.card - cycM₃.card) + (S ∩ X).card := by
      rw [Finset.card_union_of_disjoint hdisj_M₃0_X, hM₃0_card]
    have hUset_M : Uset ⊆ M := Finset.union_subset (hM₃0_M₃.trans hM₃_M)
      (Finset.inter_subset_right.trans (hX_M₂.trans hM₂_M))
    have hUset_N : Uset ⊆ N := hUset_M.trans hM_N
    have hUset_cov : Uset ⊆ D.closedIn (Qstar S) := fun v hv => by
      rcases Finset.mem_union.mp hv with hv3 | hvx
      · exact hQstar_cov S hS (Finset.mem_union_left S (Finset.mem_union_left _ (Finset.mem_union_right _ hv3)))
      · exact hQstar_cov S hS (Finset.mem_union_right K_fix (Finset.mem_inter.mp hvx).1)
    have hdisj_KU : Disjoint K Uset := hdisj_KM.mono_right hUset_M
    have hQ_indep : IsIndepOn D.asym.adj (Qstar S) := isIndepOn_asym_of_isIndep (hQstar_qk S).2.1
    have hA : Uset.card ≤ Hhit.card := by
      have hUQ_acyc : IsAcyclicOn D.asym.adj (Uset ∩ Qstar S) :=
        isAcyclicOn_of_isIndepOn fun a ha b hb =>
          hQ_indep a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
      have hpar_le := card_le_parents_of_disjoint_acyclic hK.1
        (Finset.inter_subset_left.trans hUset_N)
        (hdisj_KU.mono_right Finset.inter_subset_left) hUQ_acyc
      have hd : Disjoint (parentsOn D.asym.adj K (Uset ∩ Qstar S)) (Uset \ Qstar S) :=
        hdisj_KU.mono (parentsOn_subset _ _ _) Finset.sdiff_subset
      have hsub : parentsOn D.asym.adj K (Uset ∩ Qstar S) ∪ (Uset \ Qstar S) ⊆ Hhit :=
        Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
          Finset.subset_union_right
      have hcard_u : (parentsOn D.asym.adj K (Uset ∩ Qstar S)).card + (Uset \ Qstar S).card ≤ Hhit.card := by
        rw [← Finset.card_union_of_disjoint hd]; exact Finset.card_le_card hsub
      have hsplit : (Uset \ Qstar S).card + (Uset ∩ Qstar S).card = Uset.card :=
        Finset.card_sdiff_add_card_inter Uset (Qstar S)
      omega
    have hB : Uset.card + cycM₃.card ≤ Hhit.card + Shit.card := by
      let T' : Finset V := (Uset \ C) ∩ Qstar S
      let W_ins : Finset V := (Uset ∩ C) ∪ T'
      have hUC_eq : Uset ∩ C = C \ breaks := by
        ext v; simp only [Uset, M₃0, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨_, hnb⟩ | hvx, hvC⟩
          · exact ⟨hvC, hnb⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj_M₂M₃
              (hX_M₂ hvx.2) (hCM₃ hvC))
        · rintro ⟨hvC, hnb⟩; exact ⟨Or.inl ⟨hCM₃ hvC, hnb⟩, hvC⟩
      have hUC_acyc : IsAcyclicOn D.asym.adj (Uset ∩ C) :=
        hM₃0_acyc.mono (hUC_eq ▸ Finset.sdiff_subset_sdiff hCM₃ Finset.Subset.rfl)
      have hT'_acyc : IsAcyclicOn D.asym.adj T' :=
        isAcyclicOn_of_isIndepOn fun a ha b hb =>
          hQ_indep a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
      have hno_T'_UC : ∀ a ∈ T', ∀ b ∈ Uset ∩ C, ¬ D.asym.adj a b := by
        intro a ha b hb hab
        have haU : a ∈ Uset := (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).1
        have haNotC : a ∉ C := (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).2
        have hbC : b ∈ C := (Finset.mem_inter.mp hb).2
        rcases Finset.mem_union.mp haU with haM₃ | hax
        · have hb_bi : b ∈ cycM₃.biUnion id := by
            change b ∈ cyclicCore D.asym.adj M₃ at hbC
            rwa [← cyclesOf_biUnion hM₃_in_le1] at hbC
          rcases Finset.mem_biUnion.mp hb_bi with ⟨cyc, hcyc, hbcyc⟩
          have haNotCyc : a ∉ cyc := fun h =>
            haNotC (by
              change a ∈ cyclicCore D.asym.adj M₃
              rw [← cyclesOf_biUnion hM₃_in_le1]
              exact Finset.mem_biUnion.mpr ⟨cyc, hcyc, h⟩)
          exact cyclesOf_no_in_from_outside hM₃_in_le1 hcyc (hM₃0_M₃ haM₃) haNotCyc hbcyc hab
        · exact hX_no_M₃ a (Finset.mem_inter.mp hax).2 b (hCM₃ hbC) hab.1
      have hWins_acyc : IsAcyclicOn D.asym.adj W_ins := by
        change IsAcyclicOn D.asym.adj ((Uset ∩ C) ∪ T')
        rw [Finset.union_comm]; exact isAcyclicOn_union_of_no_arcs_into hT'_acyc hUC_acyc hno_T'_UC
      have hWins_U : W_ins ⊆ Uset :=
        Finset.union_subset Finset.inter_subset_left (Finset.inter_subset_left.trans Finset.sdiff_subset)
      have hWins_par : W_ins.card ≤ (parentsOn D.asym.adj K W_ins).card :=
        card_le_parents_of_disjoint_acyclic hK.1 (hWins_U.trans hUset_N)
          (hdisj_KU.mono_right hWins_U) hWins_acyc
      have hdisj_W : Disjoint (Uset ∩ C) T' := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).2
      have hpar_sub : parentsOn D.asym.adj K W_ins ⊆ P_C ∪ (parentsOn D.asym.adj K T' \ P_C) := by
        rw [parentsOn_union]
        refine Finset.union_subset
          ((parentsOn_mono Finset.Subset.rfl Finset.inter_subset_right).trans Finset.subset_union_left)
          fun x hx => by
            by_cases hxp : x ∈ P_C
            · exact Finset.mem_union_left _ hxp
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxp⟩)
      have hC0_card : (Uset ∩ C).card + cycM₃.card = P_C.card := by
        rw [hUC_eq, hP_C_card, ← hbrk_card]; exact Finset.card_sdiff_add_card_eq_card hbrk_sub
      have hT'_le : T'.card ≤ cycM₃.card + (parentsOn D.asym.adj K T' \ P_C).card := by
        have h1 := (hWins_par.trans (Finset.card_le_card hpar_sub)).trans (Finset.card_union_le _ _)
        rw [Finset.card_union_of_disjoint hdisj_W] at h1; omega
      have hC0_unhit : cycM₃.card ≤ ((Uset ∩ C) \ Qstar S).card := by
        have hdisj_cyc := cyclesOf_pairwiseDisjoint (R := D.asym.adj) hM₃_in_le1
        have hsub_bi : cycM₃.biUnion (fun cyc => (cyc \ breaks) \ Qstar S) ⊆ (Uset ∩ C) \ Qstar S := by
          intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨cyc, hcyc, hvm⟩
          rcases Finset.mem_sdiff.mp hvm with ⟨hvb, hvnotQ⟩
          rcases Finset.mem_sdiff.mp hvb with ⟨hvcyc, hvnotb⟩
          have hvC : v ∈ C := by
            change v ∈ cyclicCore D.asym.adj M₃
            rw [← cyclesOf_biUnion hM₃_in_le1]
            exact Finset.mem_biUnion.mpr ⟨cyc, hcyc, hvcyc⟩
          exact Finset.mem_sdiff.mpr ⟨hUC_eq ▸ Finset.mem_sdiff.mpr ⟨hvC, hvnotb⟩, hvnotQ⟩
        have hdisj_bi : Set.PairwiseDisjoint (↑cycM₃ : Set (Finset V))
            (fun cyc => (cyc \ breaks) \ Qstar S) := fun c₁ hc₁ c₂ hc₂ hne =>
          (hdisj_cyc hc₁ hc₂ hne).mono (Finset.sdiff_subset.trans Finset.sdiff_subset)
            (Finset.sdiff_subset.trans Finset.sdiff_subset)
        calc cycM₃.card = ∑ _cyc ∈ cycM₃, 1 := by simp
          _ ≤ ∑ cyc ∈ cycM₃, ((cyc \ breaks) \ Qstar S).card := Finset.sum_le_sum fun cyc hcyc => by
              obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hbrk_one cyc hcyc]; omega : 0 < (cyc ∩ breaks).card)
              have hcyc_er : cyc.erase b ⊆ cyc \ breaks := fun z hz => by
                rcases Finset.mem_erase.mp hz with ⟨hzb, hzcyc⟩
                exact Finset.mem_sdiff.mpr ⟨hzcyc, fun hzb' => by
                  have heq : cyc ∩ breaks = {b} :=
                    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hb)
                      (by rw [Finset.card_singleton, hbrk_one cyc hcyc])).symm
                  have : z ∈ cyc ∩ breaks := Finset.mem_inter.mpr ⟨hzcyc, hzb'⟩
                  rw [heq, Finset.mem_singleton] at this; exact hzb this⟩
              have hne : ((cyc.erase b) \ Qstar S).Nonempty :=
                exists_nonmem_in_cycle_erase_of_isIndepOn hM₃_in_le1 hQ_indep hcyc
                  (cyclesOf_card_ge_three_of_oriented (fun a _ b _ => asym_oriented D a b) hM₃_in_le1 hcyc)
                  (Finset.mem_inter.mp hb).1
              exact (Nat.succ_le_of_lt (Finset.card_pos.mpr hne)).trans
                (Finset.card_le_card (Finset.sdiff_subset_sdiff hcyc_er (Finset.Subset.refl (Qstar S))))
          _ = (cycM₃.biUnion (fun cyc => (cyc \ breaks) \ Qstar S)).card := (Finset.card_biUnion hdisj_bi).symm
          _ ≤ ((Uset ∩ C) \ Qstar S).card := Finset.card_le_card hsub_bi
      let A₁ : Finset V := parentsOn D.asym.adj K T' \ P_C
      let A₂ : Finset V := P_C \ Qstar S
      let A₃ : Finset V := Uset \ Qstar S
      have hA123_sub : A₁ ∪ A₂ ∪ A₃ ⊆ Hhit :=
        Finset.union_subset_union_left (Finset.union_subset_union_left
          (Finset.sdiff_subset.trans (parentsOn_mono Finset.Subset.rfl
            (Finset.inter_subset_inter_right Finset.sdiff_subset))))
      have hd12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_union_left.mpr
        ⟨hdisj_KU.mono (Finset.sdiff_subset.trans (parentsOn_subset _ _ _)) Finset.sdiff_subset,
         hdisj_KU.mono (Finset.sdiff_subset.trans hP_C_K) Finset.sdiff_subset⟩
      have hA_card := Finset.card_le_card hA123_sub
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12] at hA_card
      have hP_sp : A₂.card + Shit.card = P_C.card := Finset.card_sdiff_add_card_inter P_C (Qstar S)
      have hA3_sp : A₃.card = ((Uset ∩ C) \ Qstar S).card + ((Uset \ C) \ Qstar S).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2)]
        congr 1; ext x; simp only [A₃, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
      have hT'_sp : ((Uset \ C) \ Qstar S).card + T'.card = (Uset \ C).card :=
        Finset.card_sdiff_add_card_inter (Uset \ C) (Qstar S)
      have hU_sp : (Uset \ C).card + (Uset ∩ C).card = Uset.card :=
        Finset.card_sdiff_add_card_inter Uset C
      change T'.card ≤ cycM₃.card + A₁.card at hT'_le
      omega
    have hC : Shit.card ≤ 2 * (parentsOn D.asym.adj K Shit).card :=
      (parent_of_selected_cycle_parents_bound hK.1
        (hCM₃.trans (hM₃_M.trans hM_N)) (hdisj_KM.mono_right (hCM₃.trans hM₃_M))
        Finset.inter_subset_left hP_C_K
        (fun u hu v hv => hQ_indep u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
        (fun v hv x hx hvx => (Finset.mem_sdiff.mp (hM₃_M (hCM₃ hv))).2
          (D.mem_closedInOn.mpr ⟨hNF (hM_N (hM₃_M (hCM₃ hv))),
            Or.inr ⟨x, (Finset.mem_inter.mp (hP_C_R (Finset.mem_inter.mp hx).1)).2, hvx.1⟩⟩))
        hpC_inj hpC_img
        (fun v hv k hk hkv => by
          have : k ∈ inNbrsOn D.asym.adj K v := mem_inNbrsOn.mpr ⟨hk, hkv⟩
          rw [hpC_sing v hv, Finset.mem_singleton] at this; exact this)
        (cyclesOf_pairwiseDisjoint hM₃_in_le1)
        (fun cyc hcyc => cyclesOf_card_ge_three_of_oriented (fun a _ b _ => asym_oriented D a b) hM₃_in_le1 hcyc)
        (fun W hWC hno => (isAcyclicOn_iff_not_subset_cyclesOf hM₃_in_le1 (hWC.trans hCM₃)).mpr hno)).2.2
    have hHhit_le_τ : (Hhit.card : ℝ) ≤ τstarOf S N := by
      have hsub : Hhit ⊆ N ∩ D.inNbrsSet (Qstar S) := fun v hv => by
        rcases Finset.mem_union.mp hv with h1 | hvU
        · rcases Finset.mem_union.mp h1 with hpar | hP
          · rcases mem_parentsOn.mp hpar with ⟨hvK, u, hu, hvu⟩
            exact Finset.mem_inter.mpr ⟨hK.1.1 hvK,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, (Finset.mem_inter.mp hu).2, hvu.1⟩⟩
          · rcases Finset.mem_sdiff.mp hP with ⟨hvP, hvNotQ⟩
            have hvR : v ∈ R := hP_C_R hvP
            have hvB : v ∈ D.closedIn (Qstar S) :=
              hQstar_cov S hS (Finset.mem_union_left S (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvR).2, hNH (hR_N hvR)⟩))))
            rcases D.mem_closedIn.mp hvB with hq | ⟨z, hzQ, hvz⟩
            · exact False.elim (hvNotQ hq)
            · exact Finset.mem_inter.mpr ⟨hR_N hvR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzQ, hvz⟩⟩
        · rcases Finset.mem_sdiff.mp hvU with ⟨hvU', hvNotQ⟩
          rcases D.mem_closedIn.mp (hUset_cov hvU') with hq | ⟨z, hzQ, hvz⟩
          · exact False.elim (hvNotQ hq)
          · exact Finset.mem_inter.mpr ⟨hUset_N hvU', Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzQ, hvz⟩⟩
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hPKS_le_EI : ((parentsOn D.asym.adj K Shit).card : ℝ) ≤ EstarOf S I_set := by
      have hsub : parentsOn D.asym.adj K Shit ⊆ I_set ∩ D.closedIn (Qstar S) := fun v hv => by
        rcases mem_parentsOn.mp hv with ⟨hvK, s, hs, hvs⟩
        have hsR : s ∈ R := hP_C_R (Finset.mem_inter.mp hs).1
        have hvN : v ∈ N := hK.1.1 hvK
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hvN, Finset.mem_filter.mpr ⟨hNF hvN, s, hsR, hvs.1⟩⟩,
           D.mem_closedIn.mpr (Or.inr ⟨s, (Finset.mem_inter.mp hs).2, hvs.1⟩)⟩
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvH : v ∈ d.H := hNH (hI_N (Finset.mem_inter.mp hv).1)
      have hw2 : 2 ≤ d.w v := (Finset.mem_filter.mp hvH).2
      simpa [ell] using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ d.w v - 1 by omega)
    have hER_eq : EstarOf S R = ∑ v ∈ R, ell v := by
      unfold EstarOf
      rw [Finset.inter_eq_left.mpr fun v hvR =>
        hQstar_cov S hS (Finset.mem_union_left S (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvR).2, hNH (hR_N hvR)⟩))))]
    have hEU_eq : EstarOf S Uset = 2 * ((M₃.card - cycM₃.card : ℕ) : ℝ) + ((S ∩ X).card : ℝ) := by
      unfold EstarOf
      rw [Finset.inter_eq_left.mpr hUset_cov, Finset.sum_union hdisj_M₃0_X]
      have h1 : ∑ v ∈ M₃0, ell v = 2 * ((M₃.card - cycM₃.card : ℕ) : ℝ) := by
        trans ∑ _v ∈ M₃0, (2 : ℝ)
        · exact Finset.sum_congr rfl fun v hv => by
            dsimp only [ell]; rw [(Finset.mem_filter.mp (hM₃0_M₃ hv)).2]; norm_num
        · rw [Finset.sum_const, nsmul_eq_mul, hM₃0_card]; ring
      have h2 : ∑ v ∈ S ∩ X, ell v = ((S ∩ X).card : ℝ) := by
        trans ∑ _v ∈ S ∩ X, (1 : ℝ)
        · exact Finset.sum_congr rfl fun v hv => by
            dsimp only [ell]; rw [(Finset.mem_filter.mp (hX_M₂ (Finset.mem_inter.mp hv).2)).2]; norm_num
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, h2]
    have hEN_ge : EstarOf S R + EstarOf S I_set + EstarOf S D_set + EstarOf S Uset ≤ EstarOf S N := by
      have hd2 : Disjoint (R ∪ I_set) D_set := Finset.disjoint_union_left.mpr ⟨hdisj_RD, hdisj_ID⟩
      have hd3 : Disjoint (R ∪ I_set ∪ D_set) Uset := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_RM.mono_right hUset_M, hdisj_IM.mono_right hUset_M⟩,
         hdisj_DM.mono_right hUset_M⟩
      have hsub : (R ∪ I_set ∪ D_set ∪ Uset) ∩ D.closedIn (Qstar S) ⊆ N ∩ D.closedIn (Qstar S) :=
        Finset.inter_subset_inter_right (Finset.union_subset
          (Finset.union_subset (Finset.union_subset hR_N hI_N) hD_N) hUset_N)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := ell) hsub fun v _ _ => hell_nn v
      rw [Finset.union_inter_distrib_right,
        Finset.sum_union (hd3.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.union_inter_distrib_right,
        Finset.sum_union (hd2.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.union_inter_distrib_right,
        Finset.sum_union (hdisj_RI.mono Finset.inter_subset_left Finset.inter_subset_left)] at hle
      exact hle
    have h2UC_r : 2 * (Uset.card : ℝ) + (cycM₃.card : ℝ) ≤
        2 * (Hhit.card : ℝ) + 2 * ((parentsOn D.asym.adj K Shit).card : ℝ) := by
      exact_mod_cast (show 2 * Uset.card + cycM₃.card ≤ 2 * Hhit.card + 2 * (parentsOn D.asym.adj K Shit).card by omega)
    have hUcard_r : (Uset.card : ℝ) = ((M₃.card - cycM₃.card : ℕ) : ℝ) + ((S ∩ X).card : ℝ) := by
      exact_mod_cast hUset_card
    have hJN := hJN_le_ED S
    unfold GN; linarith
  have hGN_exp : (∑ v ∈ R, ell v) + 3 * ((M₃.card : ℝ) - (cycM₃.card : ℝ)) +
      2 * (∑ x ∈ X, pMarg x) + (cycM₃.card : ℝ) / 2 ≤ ∑ S ∈ KP_fam, μ S * GN S := by
    have hcm : cycM₃.card ≤ M₃.card := by
      rw [← hbrk_card]; exact Finset.card_le_card (hbrk_sub.trans hCM₃)
    calc (∑ v ∈ R, ell v) + 3 * ((M₃.card : ℝ) - (cycM₃.card : ℝ)) +
          2 * (∑ x ∈ X, pMarg x) + (cycM₃.card : ℝ) / 2
        = ∑ S ∈ KP_fam, μ S * ((∑ v ∈ R, ell v) + 3 * ((M₃.card - cycM₃.card : ℕ) : ℝ) +
            2 * ((S ∩ X).card : ℝ) + (cycM₃.card : ℝ) / 2) := by
            have hsum1 : ∑ S ∈ KP_fam, μ S = 1 := hμ.2.2
            rw [Nat.cast_sub hcm]
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
            congr 1; congr 1
            have hX_eq : ∑ x ∈ X, pMarg x = ∑ S ∈ KP_fam, μ S * ((S ∩ X).card : ℝ) := by
              change ∑ x ∈ X, (∑ S ∈ KP_fam, if x ∈ S then μ S else 0) = _
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              have hc : (∑ x ∈ X, if x ∈ S then (1 : ℝ) else 0) = ((S ∩ X).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2; ext x; simp [and_comm]
              rw [← hc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> ring
            rw [hX_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      _ ≤ ∑ S ∈ KP_fam, μ S * GN S :=
            Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hGN_pt S hS) (hμ.1 S hS)
  -- Express `EN`, `τN`, `∑_N ell` in terms of `r, i, e, m₂, m₃, c`, reducing to **Eq. (7)**!
  let r : ℕ := R.card
  let i : ℕ := I_set.card
  let e : ℕ := D_set.card
  let m₂ : ℕ := M₂.card
  let m₃ : ℕ := M₃.card
  let c : ℕ := cycM₃.card
  have hEN_plus_M : EN + (m₂ : ℝ) + 2 * (m₃ : ℝ) = ∑ v ∈ N, ell v := by
    have hNB_eq : N ∩ D.closedInOn d.F R₀ = N \ M := by
      ext v; simp only [M, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hM_ell : ∑ v ∈ M, ell v = (m₂ : ℝ) + 2 * (m₃ : ℝ) := by
      rw [← hM_eq, Finset.sum_union hdisj_M₂M₃]
      have h1 : ∑ v ∈ M₂, ell v = (m₂ : ℝ) := by
        trans ∑ _v ∈ M₂, (1 : ℝ)
        · exact Finset.sum_congr rfl fun v hv => by
            dsimp only [ell]; rw [(Finset.mem_filter.mp hv).2]; norm_num
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ v ∈ M₃, ell v = 2 * (m₃ : ℝ) := by
        trans ∑ _v ∈ M₃, (2 : ℝ)
        · exact Finset.sum_congr rfl fun v hv => by
            dsimp only [ell]; rw [(Finset.mem_filter.mp hv).2]; norm_num
        · rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2]
    unfold EN; rw [hNB_eq, add_assoc, ← hM_ell, ← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hM_N]
  have hτN_eq : τN = (i : ℝ) + (e : ℝ) := by
    have hnat : (N ∩ D.inNbrsOnSet d.F R₀).card = i + e := by
      have hI_sub : I_set ⊆ N ∩ D.inNbrsOnSet d.F R₀ := fun v hv => by
        rcases Finset.mem_inter.mp hv with ⟨hvN, hvIn⟩
        rcases (Finset.mem_filter.mp hvIn).2 with ⟨x, hxR, hvx⟩
        exact Finset.mem_inter.mpr ⟨hvN, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hvIn).1, x, (Finset.mem_inter.mp hxR).2, hvx⟩⟩
      have hs := Finset.card_sdiff_add_card_eq_card hI_sub
      change e + i = _ at hs; omega
    unfold τN; exact_mod_cast hnat
  let P0_of : ℝ → ℝ := fun z =>
    (∑ v ∈ R, ell v) + 2 * (∑ x ∈ X, pMarg x) + (c : ℝ) / 2 - 3 * (c : ℝ) +
      aPrice * (z - (m₂ : ℝ) - (m₃ : ℝ))
  suffices hEq7 : eps * (m₃ : ℝ) ≤ P0_of ((i : ℝ) + (e : ℝ)) by
    have ha_pos : (0 : ℝ) < aPrice := by unfold aPrice; norm_num
    have hN_ok : aPrice * (∑ v ∈ N, ell v) ≤ aPrice * (EN + τN) + ∑ S ∈ KP_fam, μ S * GN S := by
      have ha3 : aPrice - 3 = eps := by unfold aPrice eps; norm_num
      have hma : aPrice * (m₃ : ℝ) - 3 * (m₃ : ℝ) = eps * (m₃ : ℝ) := by rw [← sub_mul, ha3]
      have hGN' : (∑ v ∈ R, ell v) + 3 * ((m₃ : ℝ) - (c : ℝ)) + 2 * (∑ x ∈ X, pMarg x) +
          (c : ℝ) / 2 ≤ ∑ S ∈ KP_fam, μ S * GN S := hGN_exp
      have hlin : aPrice * (EN + ((i : ℝ) + (e : ℝ))) - aPrice * (EN + (m₂ : ℝ) + 2 * (m₃ : ℝ)) =
          aPrice * ((i : ℝ) + (e : ℝ) - (m₂ : ℝ) - (m₃ : ℝ)) - aPrice * (m₃ : ℝ) := by ring
      unfold P0_of at hEq7; rw [hτN_eq, ← hEN_plus_M]; linarith [hEq7, hGN', hma, hlin]
    have hL_mul : aPrice * (d.L : ℝ) ≤ aPrice * (d.y : ℝ) := by
      rw [hL_split, mul_add]; linarith
    exact le_of_mul_le_mul_left hL_mul ha_pos
  -- Step 7 (§1.6): Strong compression `D_s` on `(B, low \ brkLow)`.
  let B : Finset V := M.filter (fun v => inDegOn D.asym.adj M v = 2)
  let low : Finset V := M \ B
  have hB_M₂ : B ⊆ M₂ := fun v hv => by
    have hvM : v ∈ M := (Finset.mem_filter.mp hv).1
    have hdeg2 : inDegOn D.asym.adj M v = 2 := (Finset.mem_filter.mp hv).2
    rcases Finset.mem_union.mp (hM_eq.symm ▸ hvM) with h2 | h3
    · exact h2
    · have := (hM₃_sat v h3).2.2.2; omega
  have hlow_in : ∀ v ∈ low, inDegOn D.asym.adj M v ≤ 1 := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvM, hvNotB⟩
    have hle2 := hM_in_le2 v hvM
    have hne2 : inDegOn D.asym.adj M v ≠ 2 := fun h => hvNotB (Finset.mem_filter.mpr ⟨hvM, h⟩)
    omega
  have hlow_in_low : ∀ v ∈ low, inDegOn D.asym.adj low v ≤ 1 := fun v hv =>
    (inDegOn_mono Finset.sdiff_subset v).trans (hlow_in v hv)
  let lowCycs : Finset (Finset V) := cyclesOf D.asym.adj low
  let lowCore : Finset V := cyclicCore D.asym.adj low
  obtain ⟨brkLow, hbrkL_sub, hbrkL_card, _, hDkeep_acyc⟩ := exists_break_set_acyclic hlow_in_low
  let Dkeep : Finset V := low \ brkLow
  have hdisj_BDkeep : Disjoint B Dkeep := Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
  have hBDkeep_M : B ∪ Dkeep ⊆ M := Finset.union_subset (Finset.filter_subset _ M)
    (Finset.sdiff_subset.trans Finset.sdiff_subset)
  obtain ⟨As, hAs_sub, hAs_acyc, hAs_card⟩ :=
    exists_lifted_acyclic_four_ninths_one_ninth hdisj_BDkeep hDkeep_acyc
      (fun d' hd' => (inDegOn_mono hBDkeep_M d').trans (hlow_in d' (Finset.sdiff_subset hd')))
      (fun a _ b _ => asym_oriented D a b)
      (fun b hb => (inDegOn_mono hBDkeep_M b).trans (hM_in_le2 b (Finset.filter_subset _ M hb)))
  let Os : Finset V := ordinaryRoots D.asym.adj B Dkeep
  let Es : Finset V := exceptionalNonloopRoots D.asym.adj B Dkeep
  let Ls : Finset V := loopRoots D.asym.adj B Dkeep
  let Ds : ℝ := (Dkeep.card : ℝ) + (4 / 9 : ℝ) * (Os.card : ℝ) + (1 / 9 : ℝ) * (Es.card : ℝ)
  have hDs_le_ie : Ds ≤ (i : ℝ) + (e : ℝ) := by
    have hRAs_acyc : IsAcyclicOn D.asym.adj (R ∪ As) := by
      rw [Finset.union_comm]
      exact isAcyclicOn_union_of_no_arcs_into hAs_acyc
        (isAcyclicOn_of_isIndepOn (isIndepOn_asym_of_isIndep
          (fun u hu v hv => hR₀_ind u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)))
        (fun m hm r hr hmr => (Finset.mem_sdiff.mp (hBDkeep_M (hAs_sub hm))).2
          (D.mem_closedInOn.mpr ⟨hNF (hM_N (hBDkeep_M (hAs_sub hm))),
            Or.inr ⟨r, (Finset.mem_inter.mp hr).2, hmr.1⟩⟩))
    have hle : (R ∪ As).card ≤ K.card :=
      hK.1.2.2 _ (Finset.union_subset hR_N (hAs_sub.trans (hBDkeep_M.trans hM_N))) hRAs_acyc
    rw [Finset.card_union_of_disjoint (hdisj_RM.mono_right (hAs_sub.trans hBDkeep_M))] at hle
    have hAs_le : As.card ≤ i + e := by omega
    have h1 : (9 * Dkeep.card + 4 * Os.card + Es.card : ℝ) ≤ (9 * As.card : ℝ) := by exact_mod_cast hAs_card
    have h2 : (As.card : ℝ) ≤ (i : ℝ) + (e : ℝ) := by exact_mod_cast hAs_le
    unfold Ds; linarith
  have hM₃_sub_low : M₃ ⊆ low := fun v hv => Finset.mem_sdiff.mpr ⟨hM₃_M hv,
    fun hvB => Finset.disjoint_left.mp hdisj_M₂M₃ (hB_M₂ hvB) hv⟩
  have hcycM₃_eq : cycM₃ = lowCycs.filter (fun cyc => cyc ⊆ M₃) := by
    ext cyc; simp only [Finset.mem_filter]
    have hmono_tr : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → ∀ {a b : V},
        Relation.TransGen (stepOn D.asym.adj S₁) a b → Relation.TransGen (stepOn D.asym.adj S₂) a b := by
      intro S₁ S₂ hs a b h
      induction h with
      | single hab => exact Relation.TransGen.single ⟨hs hab.1, hs hab.2.1, hab.2.2⟩
      | tail _ hbc ih => exact Relation.TransGen.tail ih ⟨hs hbc.1, hs hbc.2.1, hbc.2.2⟩
    have hmono_rt : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → ∀ {a b : V},
        Relation.ReflTransGen (stepOn D.asym.adj S₁) a b → Relation.ReflTransGen (stepOn D.asym.adj S₂) a b := by
      intro S₁ S₂ hs a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hs hbc.1, hs hbc.2.1, hbc.2.2⟩
    constructor
    · intro hcyc
      rcases Finset.mem_image.mp hcyc with ⟨v, hv, rfl⟩
      have hsub_M₃ : cycleClass D.asym.adj M₃ v ⊆ M₃ := cycleClass_subset _ _ _
      have hv_core_low : v ∈ cyclicCore D.asym.adj low :=
        Finset.mem_filter.mpr ⟨hM₃_sub_low (Finset.mem_filter.mp hv).1,
          hmono_tr hM₃_sub_low (Finset.mem_filter.mp hv).2⟩
      have hcls_sub_low : cycleClass D.asym.adj M₃ v ⊆ cycleClass D.asym.adj low v := fun w hw =>
        Finset.mem_filter.mpr ⟨hM₃_sub_low (Finset.mem_filter.mp hw).1,
          hmono_rt hM₃_sub_low (Finset.mem_filter.mp hw).2⟩
      have hlow_sub_cls : cycleClass D.asym.adj low v ⊆ cycleClass D.asym.adj M₃ v := by
        intro w hw
        have hreach : Relation.ReflTransGen (stepOn D.asym.adj low) w v := (Finset.mem_filter.mp hw).2
        clear hw
        induction hreach using Relation.ReflTransGen.head_induction_on with
        | refl => exact mem_cycleClass_self (Finset.mem_filter.mp hv).1
        | @head a b hab _ ih =>
          have hb_cls : b ∈ cycleClass D.asym.adj M₃ v := ih
          obtain ⟨p, hp_cls, hpa⟩ := cyclesOf_all_have_pred hM₃_in_le1 hcyc hb_cls
          have ha_in : a ∈ inNbrsOn D.asym.adj M b :=
            mem_inNbrsOn.mpr ⟨Finset.sdiff_subset hab.1, hab.2.2⟩
          have hp_in : p ∈ inNbrsOn D.asym.adj M b :=
            mem_inNbrsOn.mpr ⟨hM₃_M (hsub_M₃ hp_cls), hpa⟩
          have hap : a = p := Finset.card_le_one.mp (hlow_in b hab.2.1) a ha_in p hp_in
          exact hap ▸ hp_cls
      exact ⟨Finset.mem_image.mpr ⟨v, hv_core_low, Finset.Subset.antisymm hlow_sub_cls hcls_sub_low⟩, hsub_M₃⟩
    · rintro ⟨hcyc, hsub⟩
      rcases Finset.mem_image.mp hcyc with ⟨v, hv, rfl⟩
      have hv_in : v ∈ cycleClass D.asym.adj low v := mem_cycleClass_self (cyclicCore_subset _ _ hv)
      have hstep_to_M₃ : ∀ {a b}, Relation.TransGen (stepOn D.asym.adj low) a b →
          b ∈ cycleClass D.asym.adj low v → Relation.TransGen (stepOn D.asym.adj M₃) a b := by
        intro a b htr
        induction htr with
        | @single z haz =>
          intro hz
          have ha : a ∈ cycleClass D.asym.adj low v :=
            Finset.mem_filter.mpr ⟨haz.1, Relation.ReflTransGen.head haz (Finset.mem_filter.mp hz).2⟩
          exact Relation.TransGen.single ⟨hsub ha, hsub hz, haz.2.2⟩
        | @tail y z _ hyz ih =>
          intro hz
          have hy : y ∈ cycleClass D.asym.adj low v :=
            Finset.mem_filter.mpr ⟨hyz.1, Relation.ReflTransGen.head hyz (Finset.mem_filter.mp hz).2⟩
          exact Relation.TransGen.tail (ih hy) ⟨hsub hy, hsub hz, hyz.2.2⟩
      have hv_core : v ∈ cyclicCore D.asym.adj M₃ :=
        Finset.mem_filter.mpr ⟨hsub hv_in, hstep_to_M₃ (Finset.mem_filter.mp hv).2 hv_in⟩
      have hcls_eq : cycleClass D.asym.adj M₃ v = cycleClass D.asym.adj low v := by
        refine Finset.Subset.antisymm
          (fun w hw => Finset.mem_filter.mpr ⟨hM₃_sub_low (Finset.mem_filter.mp hw).1,
            hmono_rt hM₃_sub_low (Finset.mem_filter.mp hw).2⟩) ?_
        have hstep_cls : ∀ {a b}, Relation.ReflTransGen (stepOn D.asym.adj low) a b →
            b ∈ cycleClass D.asym.adj M₃ v → a ∈ cycleClass D.asym.adj M₃ v := by
          intro a b hr
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact id
          | @head x y hxy _ ih =>
            intro hv'
            have hy : y ∈ cycleClass D.asym.adj M₃ v := ih hv'
            have hx_low : x ∈ cycleClass D.asym.adj low v :=
              Finset.mem_filter.mpr ⟨hxy.1, Relation.ReflTransGen.head hxy
                (by
                  have hrt : Relation.ReflTransGen (stepOn D.asym.adj M₃) y v := (Finset.mem_filter.mp hy).2
                  exact hmono_rt hM₃_sub_low hrt)⟩
            exact Finset.mem_filter.mpr ⟨hsub hx_low, Relation.ReflTransGen.head ⟨hsub hx_low, hsub
              (Finset.mem_filter.mpr ⟨hM₃_sub_low (Finset.mem_filter.mp hy).1,
                hmono_rt hM₃_sub_low (Finset.mem_filter.mp hy).2⟩), hxy.2.2⟩ (Finset.mem_filter.mp hy).2⟩
        intro w hw
        exact hstep_cls (Finset.mem_filter.mp hw).2 (mem_cycleClass_self (Finset.mem_filter.mp hv_core).1)
      exact Finset.mem_image.mpr ⟨v, hv_core, hcls_eq⟩
  have hB_part_card : B.card = Os.card + Es.card + Ls.card := by
    have hB_loop : ∀ u ∈ B, ¬ D.asym.adj u u := fun u _ => asym_irrefl D u
    have h1 : (nonloopRoots D.asym.adj B Dkeep).card + Ls.card = B.card := by
      rw [nonloopRoots_eq_sdiff]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B)
    have h2 : (nonloopRoots D.asym.adj B Dkeep).card = Os.card + Es.card := by
      rw [nonloopRoots_eq_union_ordinary_exceptional hB_loop,
        Finset.card_union_of_disjoint (disjoint_ordinaryRoots_exceptionalNonloopRoots _ _ _)]
    omega
  have hM_card_eq : m₂ + m₃ = B.card + low.card := by
    have h1 : m₂ + m₃ = M.card := by rw [← Finset.card_union_of_disjoint hdisj_M₂M₃, hM_eq]
    have h2 : low.card + B.card = M.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ M)
    omega
  have hDkeep_card : Dkeep.card = low.card - lowCycs.card := by
    rw [← hbrkL_card]; exact Finset.card_sdiff_of_subset (hbrkL_sub.trans (cyclicCore_subset _ _))
  have hlowC_le_low : lowCycs.card ≤ low.card := by
    rw [← hbrkL_card]; exact Finset.card_le_card (hbrkL_sub.trans (cyclicCore_subset _ _))
  have hc_le_lowC : c ≤ lowCycs.card := by
    change cycM₃.card ≤ lowCycs.card; rw [hcycM₃_eq]; exact Finset.card_filter_le _ _
  have hDs_le_m : Ds ≤ (m₂ : ℝ) + (m₃ : ℝ) - (c : ℝ) := by
    have h1 : (m₂ : ℝ) + (m₃ : ℝ) = (B.card : ℝ) + (low.card : ℝ) := by exact_mod_cast hM_card_eq
    have h2 : (B.card : ℝ) = (Os.card : ℝ) + (Es.card : ℝ) + (Ls.card : ℝ) := by exact_mod_cast hB_part_card
    have h3 : (Dkeep.card : ℝ) = (low.card : ℝ) - (lowCycs.card : ℝ) := by
      rw [hDkeep_card, Nat.cast_sub hlowC_le_low]
    have h4 : (c : ℝ) ≤ (lowCycs.card : ℝ) := Nat.cast_le.mpr hc_le_lowC
    have hO0 : (0 : ℝ) ≤ (Os.card : ℝ) := Nat.cast_nonneg _
    have hE0 : (0 : ℝ) ≤ (Es.card : ℝ) := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ (Ls.card : ℝ) := Nat.cast_nonneg _
    unfold Ds; linarith
  -- Weak compression `D_w` on `(D_set, M₃0)` with `λ ≤ r`.
  have hdisj_DM₃0 : Disjoint D_set M₃0 := hdisj_DM.mono_right (hM₃0_M₃.trans hM₃_M)
  have hDM₃0_N : D_set ∪ M₃0 ⊆ N := Finset.union_subset hD_N (hM₃0_M₃.trans (hM₃_M.trans hM_N))
  obtain ⟨Aw, hAw_sub, hAw_acyc, hAw_card⟩ :=
    exists_lifted_acyclic_quarter hdisj_DM₃0 hM₃0_acyc
      (fun x hx => by
        have hxM₃ : x ∈ M₃ := hM₃0_M₃ hx
        obtain ⟨_, hcard2, ⟨rx, hrxR, hrx⟩, _⟩ := hM₃_sat x hxM₃
        have hrx_in : rx ∈ inNbrsOn D.asym.adj N x := mem_inNbrsOn.mpr ⟨hR_N hrxR, hrx⟩
        have hsub : inNbrsOn D.asym.adj (D_set ∪ M₃0) x ⊆ (inNbrsOn D.asym.adj N x).erase rx :=
          fun u hu => Finset.mem_erase.mpr ⟨fun h => by
            rcases Finset.mem_union.mp (mem_inNbrsOn.mp hu).1 with huD | hu3
            · exact Finset.disjoint_left.mp hdisj_RD hrxR (h ▸ huD)
            · exact Finset.disjoint_left.mp hdisj_RM hrxR (h ▸ hM₃_M (hM₃0_M₃ hu3)),
            inNbrsOn_mono hDM₃0_N x hu⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hrx_in] at hle
        change (inNbrsOn D.asym.adj (D_set ∪ M₃0) x).card ≤ 1
        change (inNbrsOn D.asym.adj N x).card = 2 at hcard2; omega)
      (fun u hu => by
        have huH := hNH (hD_N hu)
        have hdeg := inDegOn_outside_Q_le_five_sub d hΔ huH
        have hw2 : 2 ≤ d.w u := (Finset.mem_filter.mp huH).2
        have hsub : inNbrsOn D.asym.adj (D_set ∪ M₃0) u ⊆ D.inNbrsOn (Finset.univ \ d.Q) u :=
          fun z hz => D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hDM₃0_N (mem_inNbrsOn.mp hz).1)) hq⟩,
            (mem_inNbrsOn.mp hz).2.1⟩
        have := Finset.card_le_card hsub
        change (inNbrsOn D.asym.adj (D_set ∪ M₃0) u).card ≤ 3
        change (D.inNbrsOn (Finset.univ \ d.Q) u).card + d.w u ≤ 5 at hdeg; omega)
  let lam : ℕ := (loopRoots D.asym.adj D_set M₃0).card
  have hDw_le_ie : (m₃ : ℝ) - (c : ℝ) + ((e : ℝ) - (lam : ℝ)) / 4 ≤ (i : ℝ) + (e : ℝ) := by
    have hRAw_acyc : IsAcyclicOn D.asym.adj (R ∪ Aw) := by
      rw [Finset.union_comm]
      exact isAcyclicOn_union_of_no_arcs_into hAw_acyc
        (isAcyclicOn_of_isIndepOn (isIndepOn_asym_of_isIndep
          (fun u hu v hv => hR₀_ind u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)))
        (fun u hu x hx hux => by
          rcases Finset.mem_union.mp (hAw_sub hu) with huD | hu3
          · exact (Finset.mem_sdiff.mp huD).2
              (Finset.mem_inter.mpr ⟨hD_N huD, Finset.mem_filter.mpr ⟨hNF (hD_N huD), x, hx, hux.1⟩⟩)
          · exact (Finset.mem_sdiff.mp (hM₃_M (hM₃0_M₃ hu3))).2
              (D.mem_closedInOn.mpr ⟨hNF (hM_N (hM₃_M (hM₃0_M₃ hu3))),
                Or.inr ⟨x, (Finset.mem_inter.mp hx).2, hux.1⟩⟩))
    have hle : (R ∪ Aw).card ≤ K.card :=
      hK.1.2.2 _ (Finset.union_subset hR_N (hAw_sub.trans hDM₃0_N)) hRAw_acyc
    have hdisj_RAw : Disjoint R Aw :=
      (Finset.disjoint_union_right.mpr ⟨hdisj_RD, hdisj_RM.mono_right (hM₃0_M₃.trans hM₃_M)⟩).mono_right hAw_sub
    rw [Finset.card_union_of_disjoint hdisj_RAw] at hle
    have hAw_le : Aw.card ≤ i + e := by omega
    have hnl_eq : (nonloopRoots D.asym.adj D_set M₃0).card + lam = e := by
      rw [nonloopRoots_eq_sdiff]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ D_set)
    have hM₃0_c : M₃0.card = m₃ - c := by
      change M₃0.card = M₃.card - cycM₃.card
      rw [← hbrk_card]; exact Finset.card_sdiff_of_subset (hbrk_sub.trans hCM₃)
    have hcm : c ≤ m₃ := by
      change cycM₃.card ≤ M₃.card
      rw [← hbrk_card]; exact Finset.card_le_card (hbrk_sub.trans hCM₃)
    have h1 : (4 * M₃0.card + (nonloopRoots D.asym.adj D_set M₃0).card : ℝ) ≤ (4 * Aw.card : ℝ) := by
      exact_mod_cast hAw_card
    have h2 : (Aw.card : ℝ) ≤ (i : ℝ) + (e : ℝ) := by exact_mod_cast hAw_le
    have h3 : ((nonloopRoots D.asym.adj D_set M₃0).card : ℝ) + (lam : ℝ) = (e : ℝ) := by exact_mod_cast hnl_eq
    have h4 : (M₃0.card : ℝ) = (m₃ : ℝ) - (c : ℝ) := by rw [hM₃0_c, Nat.cast_sub hcm]
    linarith
  have hlam_le_r : lam ≤ r := by
    have hDM₃0_in : ∀ x ∈ M₃0, inDegOn D.asym.adj (D_set ∪ M₃0) x ≤ 1 := fun x hx => by
      obtain ⟨_, hcard2, ⟨rx, hrxR, hrx⟩, _⟩ := hM₃_sat x (hM₃0_M₃ hx)
      have hrx_in : rx ∈ inNbrsOn D.asym.adj N x := mem_inNbrsOn.mpr ⟨hR_N hrxR, hrx⟩
      have hsub : inNbrsOn D.asym.adj (D_set ∪ M₃0) x ⊆ (inNbrsOn D.asym.adj N x).erase rx :=
        fun u hu => Finset.mem_erase.mpr ⟨fun h => by
          rcases Finset.mem_union.mp (mem_inNbrsOn.mp hu).1 with huD | hu3
          · exact Finset.disjoint_left.mp hdisj_RD hrxR (h ▸ huD)
          · exact Finset.disjoint_left.mp hdisj_RM hrxR (h ▸ hM₃_M (hM₃0_M₃ hu3)),
          inNbrsOn_mono hDM₃0_N x hu⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hrx_in] at hle
      change (inNbrsOn D.asym.adj (D_set ∪ M₃0) x).card ≤ 1
      change (inNbrsOn D.asym.adj N x).card = 2 at hcard2; omega
    have hex_pair : ∀ u ∈ loopRoots D.asym.adj D_set M₃0,
        ∃ x₂ ∈ internalBasin D.asym.adj M₃0 u, ∃ ru ∈ R, inNbrsOn D.asym.adj K x₂ = {ru} := by
      intro u hu
      obtain ⟨x₁, hx₁, x₂, hx₂, _, _, hx₁₂⟩ :=
        loopRoot_exists_two_internal (fun a _ b _ => asym_oriented D a b) hu
      have hx₁M₃ : x₁ ∈ M₃ := hM₃0_M₃ (internalBasin_subset _ _ _ hx₁)
      have hx₂M₃ : x₂ ∈ M₃ := hM₃0_M₃ (internalBasin_subset _ _ _ hx₂)
      obtain ⟨_, hcard2, ⟨ru, hruR, hru⟩, _⟩ := hM₃_sat x₂ hx₂M₃
      have h1 : x₁ ∈ inNbrsOn D.asym.adj N x₂ := mem_inNbrsOn.mpr ⟨hM_N (hM₃_M hx₁M₃), hx₁₂⟩
      have h2 : ru ∈ inNbrsOn D.asym.adj N x₂ := mem_inNbrsOn.mpr ⟨hR_N hruR, hru⟩
      have hne : x₁ ≠ ru := fun h => Finset.disjoint_left.mp hdisj_RM hruR (h ▸ hM₃_M hx₁M₃)
      have hpair : inNbrsOn D.asym.adj N x₂ = {x₁, ru} :=
        (Finset.eq_of_subset_of_card_le (by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact h1
          · rw [Finset.mem_singleton.mp hz']; exact h2)
          (by rw [Finset.card_pair hne]; exact hcard2.le)).symm
      obtain ⟨k, hkK, hkx₂⟩ := exists_parent_of_mem_sdiff hK.1 (hM_N (hM₃_M hx₂M₃))
        (Finset.disjoint_right.mp hdisj_KM (hM₃_M hx₂M₃)) (asym_irrefl D x₂)
      have hk_in : k ∈ inNbrsOn D.asym.adj N x₂ := mem_inNbrsOn.mpr ⟨hK.1.1 hkK, hkx₂⟩
      rw [hpair] at hk_in
      have hk_eq : k = ru := (Finset.mem_insert.mp hk_in).resolve_left
        (fun h => Finset.disjoint_left.mp hdisj_KM hkK (h ▸ hM₃_M hx₁M₃)) |> Finset.mem_singleton.mp
      have hsing : inNbrsOn D.asym.adj K x₂ = {ru} := by
        ext z; simp only [mem_inNbrsOn, Finset.mem_singleton]
        constructor
        · rintro ⟨hzK, hzx⟩
          have hz_in : z ∈ inNbrsOn D.asym.adj N x₂ := mem_inNbrsOn.mpr ⟨hK.1.1 hzK, hzx⟩
          rw [hpair] at hz_in
          exact (Finset.mem_insert.mp hz_in).resolve_left
            (fun h => Finset.disjoint_left.mp hdisj_KM hzK (h ▸ hM₃_M hx₁M₃)) |> Finset.mem_singleton.mp
        · rintro rfl; exact ⟨hk_eq ▸ hkK, hk_eq ▸ hkx₂⟩
      exact ⟨x₂, hx₂, ru, hruR, hsing⟩
    let x2Of : V → V := fun u => if hu : u ∈ loopRoots D.asym.adj D_set M₃0 then (hex_pair u hu).choose else u
    let rOf : V → V := fun u => if hu : u ∈ loopRoots D.asym.adj D_set M₃0 then (hex_pair u hu).choose_spec.2.choose else u
    have hr_mem : ∀ u ∈ loopRoots D.asym.adj D_set M₃0, rOf u ∈ R := fun u hu => by
      simp only [rOf, hu, ↓reduceDIte]; exact (hex_pair u hu).choose_spec.2.choose_spec.1
    have hr_inj : Set.InjOn rOf (loopRoots D.asym.adj D_set M₃0) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ ∈ loopRoots D.asym.adj D_set M₃0 := Finset.mem_coe.mp hu₁
      have h2 : u₂ ∈ loopRoots D.asym.adj D_set M₃0 := Finset.mem_coe.mp hu₂
      have hx1_b : x2Of u₁ ∈ internalBasin D.asym.adj M₃0 u₁ := by
        simp only [x2Of, h1, ↓reduceDIte]; exact (hex_pair u₁ h1).choose_spec.1
      have hx2_b : x2Of u₂ ∈ internalBasin D.asym.adj M₃0 u₂ := by
        simp only [x2Of, h2, ↓reduceDIte]; exact (hex_pair u₂ h2).choose_spec.1
      have hs1 : inNbrsOn D.asym.adj K (x2Of u₁) = {rOf u₁} := by
        simp only [x2Of, rOf, h1, ↓reduceDIte]; exact (hex_pair u₁ h1).choose_spec.2.choose_spec.2
      have hs2 : inNbrsOn D.asym.adj K (x2Of u₂) = {rOf u₂} := by
        simp only [x2Of, rOf, h2, ↓reduceDIte]; exact (hex_pair u₂ h2).choose_spec.2.choose_spec.2
      have hx1M : x2Of u₁ ∈ M := hM₃_M (hM₃0_M₃ (internalBasin_subset _ _ _ hx1_b))
      have hx2M : x2Of u₂ ∈ M := hM₃_M (hM₃0_M₃ (internalBasin_subset _ _ _ hx2_b))
      have hx_eq : x2Of u₁ = x2Of u₂ := uniqueParent_injective hK.1 (fun a _ b _ => asym_oriented D a b)
        (hM_N hx1M) (Finset.disjoint_right.mp hdisj_KM hx1M)
        (hM_N hx2M) (Finset.disjoint_right.mp hdisj_KM hx2M) hs1 (heq ▸ hs2)
      by_contra hne
      exact Finset.disjoint_left.mp
        (internalBasin_disjoint hdisj_DM₃0 hDM₃0_in (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
        hx1_b (hx_eq ▸ hx2_b)
    calc lam = ((loopRoots D.asym.adj D_set M₃0).image rOf).card := (Finset.card_image_of_injOn hr_inj).symm
      _ ≤ R.card := Finset.card_le_card fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩; exact hr_mem u hu
  -- Step 8 (§1.7): Exact discharging proof of **Eq. (8)**: `b0 * m₂ + r / 12 ≤ P0_of Ds`!
  have hEq8 : b0 * (m₂ : ℝ) + (r : ℝ) / 12 ≤ P0_of Ds := by
    let M₃_j1 : Finset V := M₃.filter (fun v => inDegOn D.asym.adj M v = 1)
    let X_j1_d2 : Finset V := X.filter (fun v => inDegOn D.asym.adj M v = 1 ∧ D.inDegOn B_s v = 2)
    let U_par : Finset V := B ∪ M₃_j1 ∪ X_j1_d2
    have hdisj_BM₃ : Disjoint B M₃_j1 := hdisj_M₂M₃.mono hB_M₂ (Finset.filter_subset _ M₃)
    have hdisj_BX : Disjoint B X_j1_d2 := Finset.disjoint_left.mpr fun v hvB hvX => by
      have h2 := (Finset.mem_filter.mp hvB).2
      have h1 := (Finset.mem_filter.mp hvX).2.1
      omega
    have hdisj_M₃X : Disjoint M₃_j1 X_j1_d2 :=
      hdisj_M₂M₃.symm.mono (Finset.filter_subset _ M₃) ((Finset.filter_subset _ X).trans hX_M₂)
    have hUpar_M : U_par ⊆ M := Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ M) ((Finset.filter_subset _ M₃).trans hM₃_M))
      ((Finset.filter_subset _ X).trans (hX_M₂.trans hM₂_M))
    -- Every `v ∈ U_par` has a unique `K`-parent lying in `R` (and in `P₁` when `v ∈ M₃_j1`).
    have hUpar_sing : ∀ v ∈ U_par, ∃ rv ∈ R, inNbrsOn D.asym.adj K v = {rv} ∧
        (v ∈ M₃_j1 → 3 ≤ d.w rv) := by
      intro v hv
      have hvM : v ∈ M := hUpar_M hv
      have hvNotK : v ∉ K := Finset.disjoint_right.mp hdisj_KM hvM
      obtain ⟨k, hkK, hkv⟩ := exists_parent_of_mem_sdiff hK.1 (hM_N hvM) hvNotK (asym_irrefl D v)
      have hsing_of_R : ∀ r₀ ∈ R₀, D.adj r₀ v →
          (∀ u ∈ inNbrsOn D.asym.adj K v, u = r₀) →
          ∃ rv ∈ R, inNbrsOn D.asym.adj K v = {rv} ∧ (v ∈ M₃_j1 → 3 ≤ d.w rv) := by
        intro r₀ hr₀ _ hall
        have hkr : k = r₀ := hall k (mem_inNbrsOn.mpr ⟨hkK, hkv⟩)
        have hrR : r₀ ∈ R := Finset.mem_inter.mpr ⟨hK.1.1 (hkr ▸ hkK), hr₀⟩
        have hsing : inNbrsOn D.asym.adj K v = {r₀} := by
          ext z; simp only [Finset.mem_singleton]
          exact ⟨hall z, fun h => h ▸ mem_inNbrsOn.mpr ⟨hkr ▸ hkK, hkr ▸ hkv⟩⟩
        refine ⟨r₀, hrR, hsing, fun hv3 => ?_⟩
        have hvP₁ : v ∈ P₁ := Finset.mem_filter.mpr ⟨hM_N hvM, by
          have := (Finset.mem_filter.mp (Finset.filter_subset _ M₃ hv3)).2; omega⟩
        exact (Finset.mem_filter.mp (uniqueParent_mem_first_class hK (hM_N hvM) hvNotK
          (asym_irrefl D v) hvP₁ (hkr ▸ hkK) hsing)).2
      rcases Finset.mem_union.mp hv with h1 | hX2
      · rcases Finset.mem_union.mp h1 with hvB | hv3
        · obtain ⟨r₀, hr₀, hrv⟩ := hM_asym_from_R₀ v hvM
          refine hsing_of_R r₀ hr₀ hrv.1 fun u hu => ?_
          have hw2 : d.w v = 2 := (Finset.mem_filter.mp (hB_M₂ hvB)).2
          have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (hNH (hM_N hvM))
          have hsub : insert r₀ (inNbrsOn D.asym.adj M v) ⊆ D.inNbrsOn (Finset.univ \ d.Q) v := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hzM
            · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hR₀_F hr₀) hq⟩, hrv.1⟩
            · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hM_N (mem_inNbrsOn.mp hzM).1)) hq⟩,
                (mem_inNbrsOn.mp hzM).2.1⟩
          have hr_not : r₀ ∉ inNbrsOn D.asym.adj M v := fun h =>
            (Finset.mem_sdiff.mp (mem_inNbrsOn.mp h).1).2 (D.mem_closedInOn.mpr ⟨hR₀_F hr₀, Or.inl hr₀⟩)
          have heq : insert r₀ (inNbrsOn D.asym.adj M v) = D.inNbrsOn (Finset.univ \ d.Q) v :=
            Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_insert_of_notMem hr_not]
              have h2 := (Finset.mem_filter.mp hvB).2
              change (inNbrsOn D.asym.adj M v).card = 2 at h2
              change D.inDegOn (Finset.univ \ d.Q) v + d.w v ≤ 5 at hdeg
              change D.inDegOn (Finset.univ \ d.Q) v ≤ _; omega)
          have hu_in : u ∈ D.inNbrsOn (Finset.univ \ d.Q) v := D.mem_inNbrsOn.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hq =>
              Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hK.1.1 (mem_inNbrsOn.mp hu).1)) hq⟩,
              (mem_inNbrsOn.mp hu).2.1⟩
          rw [← heq] at hu_in
          exact (Finset.mem_insert.mp hu_in).resolve_right
            (fun h => Finset.disjoint_left.mp hdisj_KM (mem_inNbrsOn.mp hu).1 (mem_inNbrsOn.mp h).1)
        · have hvM₃ : v ∈ M₃ := Finset.filter_subset _ M₃ hv3
          obtain ⟨_, hcard2, ⟨r₀, hr₀R, hrv⟩, _⟩ := hM₃_sat v hvM₃
          obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hv3).2; unfold inDegOn at this; omega : 0 < (inNbrsOn D.asym.adj M v).card)
          refine hsing_of_R r₀ (Finset.mem_inter.mp hr₀R).2 hrv.1 fun u hu => ?_
          have hne : m₀ ≠ r₀ := fun h => Finset.disjoint_left.mp hdisj_RM hr₀R (h ▸ (mem_inNbrsOn.mp hm₀).1)
          have hpair : inNbrsOn D.asym.adj N v = {m₀, r₀} :=
            (Finset.eq_of_subset_of_card_le (fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact inNbrsOn_mono hM_N v hm₀
              · rw [Finset.mem_singleton.mp hz']; exact mem_inNbrsOn.mpr ⟨hR_N hr₀R, hrv⟩)
              (by rw [Finset.card_pair hne]; exact hcard2.le)).symm
          have huN : u ∈ inNbrsOn D.asym.adj N v := inNbrsOn_mono hK.1.1 v hu
          rw [hpair] at huN
          exact (Finset.mem_insert.mp huN).resolve_left
            (fun h => Finset.disjoint_left.mp hdisj_KM (mem_inNbrsOn.mp hu).1 (h ▸ (mem_inNbrsOn.mp hm₀).1))
            |> Finset.mem_singleton.mp
      · obtain ⟨r₀, hr₀, hrv⟩ := hM_asym_from_R₀ v hvM
        refine hsing_of_R r₀ hr₀ hrv.1 fun u hu => ?_
        have hw2 : d.w v = 2 := (Finset.mem_filter.mp (hX_M₂ (Finset.filter_subset _ X hX2))).2
        have hdeg := inDegOn_outside_Q_le_five_sub d hΔ (hNH (hM_N hvM))
        have hsub : insert r₀ (D.inNbrsOn B_s v) ⊆ D.inNbrsOn (Finset.univ \ d.Q) v := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hzB
          · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hR₀_F hr₀) hq⟩, hrv.1⟩
          · exact D.mem_inNbrsOn.mpr ⟨hBs_notQ z (D.mem_inNbrsOn.mp hzB).1, (D.mem_inNbrsOn.mp hzB).2⟩
        have hr_not : r₀ ∉ D.inNbrsOn B_s v := fun h =>
          Finset.disjoint_right.mp hBs_disj_R₀ hr₀ (D.mem_inNbrsOn.mp h).1
        have heq : insert r₀ (D.inNbrsOn B_s v) = D.inNbrsOn (Finset.univ \ d.Q) v :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_insert_of_notMem hr_not]
            have h2 := (Finset.mem_filter.mp hX2).2.2
            change D.inDegOn (Finset.univ \ d.Q) v + d.w v ≤ 5 at hdeg
            change (D.inNbrsOn B_s v).card = 2 at h2
            change D.inDegOn (Finset.univ \ d.Q) v ≤ _; omega)
        have hu_in : u ∈ D.inNbrsOn (Finset.univ \ d.Q) v := D.mem_inNbrsOn.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hq =>
            Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hK.1.1 (mem_inNbrsOn.mp hu).1)) hq⟩,
            (mem_inNbrsOn.mp hu).2.1⟩
        rw [← heq] at hu_in
        exact (Finset.mem_insert.mp hu_in).resolve_right
          (fun h => Finset.disjoint_right.mp hBs_disj_K (mem_inNbrsOn.mp hu).1 (D.mem_inNbrsOn.mp h).1)
    let pU : V → V := fun v => if hv : v ∈ U_par then (hUpar_sing v hv).choose else v
    have hpU_R : ∀ v ∈ U_par, pU v ∈ R := fun v hv => by
      simp only [pU, hv, ↓reduceDIte]; exact (hUpar_sing v hv).choose_spec.1
    have hpU_inj : Set.InjOn pU U_par := fun v₁ hv₁ v₂ hv₂ heq => by
      have h1 : v₁ ∈ U_par := Finset.mem_coe.mp hv₁
      have h2 : v₂ ∈ U_par := Finset.mem_coe.mp hv₂
      have hs1 : inNbrsOn D.asym.adj K v₁ = {pU v₁} := by
        simp only [pU, h1, ↓reduceDIte]; exact (hUpar_sing v₁ h1).choose_spec.2.1
      have hs2 : inNbrsOn D.asym.adj K v₂ = {pU v₂} := by
        simp only [pU, h2, ↓reduceDIte]; exact (hUpar_sing v₂ h2).choose_spec.2.1
      exact uniqueParent_injective hK.1 (fun a _ b _ => asym_oriented D a b)
        (hM_N (hUpar_M h1)) (Finset.disjoint_right.mp hdisj_KM (hUpar_M h1))
        (hM_N (hUpar_M h2)) (Finset.disjoint_right.mp hdisj_KM (hUpar_M h2)) hs1 (heq ▸ hs2)
    let pay : V → ℝ := fun v => if v ∈ M₃_j1 then 23 / 12 else 11 / 12
    have hR_pays : (r : ℝ) / 12 + ∑ v ∈ U_par, pay v ≤ ∑ rv ∈ R, ell rv := by
      have hsub : U_par.image pU ⊆ R := fun rv hrv => by
        rcases Finset.mem_image.mp hrv with ⟨v, hv, rfl⟩; exact hpU_R v hv
      have hsum_le : ∑ v ∈ U_par, pay v ≤ ∑ rv ∈ U_par.image pU, (ell rv - 1 / 12) := by
        rw [Finset.sum_image hpU_inj]
        refine Finset.sum_le_sum fun v hv => ?_
        have hrvH : pU v ∈ d.H := hNH (hR_N (hpU_R v hv))
        have hw2 : 2 ≤ d.w (pU v) := (Finset.mem_filter.mp hrvH).2
        unfold pay
        split_ifs with hv3
        · have hw3 : 3 ≤ d.w (pU v) := by
            simp only [pU, hv, ↓reduceDIte]; exact (hUpar_sing v hv).choose_spec.2.2 hv3
          have he2 : (2 : ℝ) ≤ ell (pU v) := by
            simpa [ell] using (Nat.cast_le (α := ℝ)).mpr (show 2 ≤ d.w (pU v) - 1 by omega)
          linarith
        · have he1 : (1 : ℝ) ≤ ell (pU v) := by
            simpa [ell] using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ d.w (pU v) - 1 by omega)
          linarith
      have hrest_nn : ∑ rv ∈ U_par.image pU, (ell rv - 1 / 12) ≤ ∑ rv ∈ R, (ell rv - 1 / 12) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun rv hrv _ => by
          have hw2 : 2 ≤ d.w rv := (Finset.mem_filter.mp (hNH (hR_N hrv))).2
          have he1 : (1 : ℝ) ≤ ell rv := by
            simpa [ell] using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ d.w rv - 1 by omega)
          linarith
      have hR_sp : ∑ rv ∈ R, (ell rv - 1 / 12) = (∑ rv ∈ R, ell rv) - (r : ℝ) / 12 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    -- Assign each `y ∈ Y` injectively to a child `ch y ∈ M₃_j1` (preferring its on-cycle successor!).
    have hy_has_M₃j1 : ∀ y ∈ Y, ∃ v ∈ M₃_j1, D.asym.adj y v := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨v, hvM₃, hyv⟩
      have hyM : y ∈ M := hM₂_M (hY_M₂ hy)
      have hy_in : y ∈ inNbrsOn D.asym.adj N v := by
        rw [(hM₃_sat v hvM₃).1]
        exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hq => Finset.disjoint_left.mp d.disjoint_F_Q (hNF (hM_N hyM)) hq⟩, hyv⟩
      have hle1 := (hM₃_sat v hvM₃).2.2.2
      have hge1 : 1 ≤ inDegOn D.asym.adj M v :=
        Finset.card_pos.mpr ⟨y, mem_inNbrsOn.mpr ⟨hyM, (mem_inNbrsOn.mp hy_in).2⟩⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hvM₃, by omega⟩, (mem_inNbrsOn.mp hy_in).2⟩
    have hex_ch : ∀ y ∈ Y, ∃ v ∈ M₃_j1, D.asym.adj y v ∧
        (∀ cyc ∈ lowCycs, y ∈ cyc → ∀ w ∈ cyc, D.asym.adj y w → w ∈ M₃ → v = w) := by
      intro y hy
      by_cases hcyc_ex : ∃ cyc ∈ lowCycs, y ∈ cyc ∧ ∃ w ∈ cyc, D.asym.adj y w ∧ w ∈ M₃
      · rcases hcyc_ex with ⟨cyc, hcyc, hycyc, w, hwcyc, hyw, hwM₃⟩
        have hyM : y ∈ M := hM₂_M (hY_M₂ hy)
        have hle1 := (hM₃_sat w hwM₃).2.2.2
        have hge1 : 1 ≤ inDegOn D.asym.adj M w :=
          Finset.card_pos.mpr ⟨y, mem_inNbrsOn.mpr ⟨hyM, hyw⟩⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨hwM₃, by omega⟩, hyw, fun cyc' hcyc' hycyc' w' hw' hyw' _ => ?_⟩
        have hceq : cyc' = cyc := by
          by_contra hne
          exact Finset.disjoint_left.mp (cyclesOf_pairwiseDisjoint hlow_in_low hcyc' hcyc hne) hycyc' hycyc
        subst hceq
        have cd' := asymCycleDataOfCyclesOf D hlow_in_low hcyc'
        have h1 : cd'.prev w = y := (cd'.hprev_uniq y hycyc' w hwcyc hyw).symm
        have h2 : cd'.prev w' = y := (cd'.hprev_uniq y hycyc' w' hw' hyw').symm
        have := congrArg cd'.next (h1.trans h2.symm)
        rwa [cd'.hnext_prev w hwcyc, cd'.hnext_prev w' hw'] at this
      · obtain ⟨v, hv, hyv⟩ := hy_has_M₃j1 y hy
        exact ⟨v, hv, hyv, fun cyc hcyc hycyc w hwcyc hyw hwM₃ =>
          False.elim (hcyc_ex ⟨cyc, hcyc, hycyc, w, hwcyc, hyw, hwM₃⟩)⟩
    let ch : V → V := fun y => if hy : y ∈ Y then (hex_ch y hy).choose else y
    have hch_spec : ∀ y ∈ Y, ch y ∈ M₃_j1 ∧ D.asym.adj y (ch y) ∧
        (∀ cyc ∈ lowCycs, y ∈ cyc → ∀ w ∈ cyc, D.asym.adj y w → w ∈ M₃ → ch y = w) := fun y hy => by
      simp only [ch, hy, ↓reduceDIte]; exact (hex_ch y hy).choose_spec
    have hch_inj : Set.InjOn ch Y := fun y₁ hy₁ y₂ hy₂ heq => by
      have h1 : y₁ ∈ Y := Finset.mem_coe.mp hy₁
      have h2 : y₂ ∈ Y := Finset.mem_coe.mp hy₂
      have hv := (hch_spec y₁ h1).1
      have hdeg1 : (inNbrsOn D.asym.adj M (ch y₁)).card ≤ 1 := by
        have := (Finset.mem_filter.mp hv).2; unfold inDegOn at this; omega
      exact Finset.card_le_one.mp hdeg1 y₁
        (mem_inNbrsOn.mpr ⟨hM₂_M (hY_M₂ h1), (hch_spec y₁ h1).2.1⟩)
        y₂ (mem_inNbrsOn.mpr ⟨hM₂_M (hY_M₂ h2), heq ▸ (hch_spec y₂ h2).2.1⟩)
    -- Define `net : V → ℝ` after reserving `b0` on `M₂` and transferring `4/3` from `ch y` to `y`.
    let rem : V → ℝ := fun v => if ∃ y ∈ Y, ch y = v then 7 / 12 else 23 / 12
    let net : V → ℝ := fun v =>
      if v ∈ M₃_j1 then rem v
      else if v ∈ M₂ then
        (if v ∈ X then 2 * pMarg v else 4 / 3) + (if v ∈ U_par then 11 / 12 else 0) - b0
      else 0
    have hnet_nn : ∀ v ∈ M, 0 ≤ net v := fun v _ => by
      unfold net rem
      by_cases h3 : v ∈ M₃_j1
      · rw [ite_eq_left h3]; split_ifs <;> norm_num
      · rw [ite_eq_right h3]
        by_cases h2 : v ∈ M₂
        · rw [ite_eq_left h2]
          by_cases hx : v ∈ X
          · rw [ite_eq_left hx]
            have hp : (52 / 105 : ℝ) ≤ pMarg v :=
              (kappaRescued34_ge_52_105 (hX_deg v hx)).trans
                (hp_ge v (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
            have hu0 : (0 : ℝ) ≤ if v ∈ U_par then 11 / 12 else 0 := by split_ifs <;> norm_num
            unfold b0; linarith
          · rw [ite_eq_right hx]
            have hu0 : (0 : ℝ) ≤ if v ∈ U_par then 11 / 12 else 0 := by split_ifs <;> norm_num
            unfold b0; linarith
        · rw [ite_eq_right h2]
    -- Credit identity: `b0 * m₂ + r / 12 + ∑ v ∈ M, net v ≤ ∑ R ell + 2 * ∑ X pMarg`.
    have hcredit : b0 * (m₂ : ℝ) + (r : ℝ) / 12 + ∑ v ∈ M, net v ≤
        (∑ rv ∈ R, ell rv) + 2 * (∑ x ∈ X, pMarg x) := by
      have hM_net_split : ∑ v ∈ M, net v = (∑ v ∈ M₃_j1, rem v) +
          (∑ v ∈ M₂, ((if v ∈ X then 2 * pMarg v else 4 / 3) +
            (if v ∈ U_par then 11 / 12 else 0) - b0)) := by
        rw [← hM_eq, Finset.sum_union hdisj_M₂M₃, add_comm]
        congr 1
        · rw [← Finset.sum_subset (Finset.filter_subset _ M₃) fun v hv3 hvnot => by
            have hvnotM₂ : v ∉ M₂ := Finset.disjoint_right.mp hdisj_M₂M₃ hv3
            unfold net; rw [ite_eq_right hvnot, ite_eq_right hvnotM₂]]
          exact Finset.sum_congr rfl fun v hv => by unfold net; rw [ite_eq_left hv]
        · exact Finset.sum_congr rfl fun v hv => by
            have hvnot3 : v ∉ M₃_j1 := fun h =>
              Finset.disjoint_left.mp hdisj_M₂M₃ hv (Finset.filter_subset _ M₃ h)
            unfold net; rw [ite_eq_right hvnot3, ite_eq_left hv]
      have hrem_sum : ∑ v ∈ M₃_j1, rem v + (4 / 3 : ℝ) * (Y.card : ℝ) = ∑ v ∈ M₃_j1, pay v := by
        have himg_sub : Y.image ch ⊆ M₃_j1 := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩; exact (hch_spec y hy).1
        have hY_eq : (4 / 3 : ℝ) * (Y.card : ℝ) = ∑ v ∈ M₃_j1, if ∃ y ∈ Y, ch y = v then (4 / 3 : ℝ) else 0 := by
          rw [← Finset.sum_filter,
            show M₃_j1.filter (fun v => ∃ y ∈ Y, ch y = v) = Y.image ch by
              ext v; simp only [Finset.mem_filter, Finset.mem_image]
              exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨himg_sub (Finset.mem_image.mpr h), h⟩⟩,
            Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injOn hch_inj]; ring
        rw [hY_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v hv => by unfold rem pay; rw [ite_eq_left hv]; split_ifs <;> norm_num
      have hM₂_sum : ∑ v ∈ M₂, ((if v ∈ X then 2 * pMarg v else 4 / 3) +
          (if v ∈ U_par then 11 / 12 else 0) - b0) =
          2 * (∑ x ∈ X, pMarg x) + (4 / 3 : ℝ) * (Y.card : ℝ) +
          (∑ v ∈ U_par \ M₃_j1, pay v) - b0 * (m₂ : ℝ) := by
        have hpart1 : ∑ v ∈ M₂, (if v ∈ X then 2 * pMarg v else 4 / 3) =
            2 * (∑ x ∈ X, pMarg x) + (4 / 3 : ℝ) * (Y.card : ℝ) := by
          rw [← hYX_eq, Finset.sum_union hdisj_YX, add_comm]
          congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]
          · rw [Finset.sum_congr rfl fun y hy => by rw [ite_eq_right (Finset.disjoint_left.mp hdisj_YX hy)],
              Finset.sum_const, nsmul_eq_mul]; ring
        have hpart2 : ∑ v ∈ M₂, (if v ∈ U_par then (11 / 12 : ℝ) else 0) =
            ∑ v ∈ U_par \ M₃_j1, pay v := by
          have hUp_eq : U_par \ M₃_j1 = B ∪ X_j1_d2 := by
            ext v; simp only [U_par, Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨(hB | h3) | hX2, hn3⟩
              · exact Or.inl hB
              · exact False.elim (hn3 h3)
              · exact Or.inr hX2
            · rintro (hB | hX2)
              · exact ⟨Or.inl (Or.inl hB), Finset.disjoint_left.mp hdisj_BM₃ hB⟩
              · exact ⟨Or.inr hX2, Finset.disjoint_right.mp hdisj_M₃X hX2⟩
          have hsub_M₂ : U_par \ M₃_j1 ⊆ M₂ := by
            rw [hUp_eq]; exact Finset.union_subset hB_M₂ ((Finset.filter_subset _ X).trans hX_M₂)
          rw [← Finset.sum_filter,
            show M₂.filter (fun v => v ∈ U_par) = U_par \ M₃_j1 by
              ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨fun ⟨hv2, hvU⟩ => ⟨hvU, fun hv3 =>
                Finset.disjoint_left.mp hdisj_M₂M₃ hv2 (Finset.filter_subset _ M₃ hv3)⟩,
                fun h => ⟨hsub_M₂ (Finset.mem_sdiff.mpr h), h.1⟩⟩]
          exact Finset.sum_congr rfl fun v hv => by unfold pay; rw [ite_eq_right (Finset.mem_sdiff.mp hv).2]
        have hpart3 : ∑ _v ∈ M₂, b0 = b0 * (m₂ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpart1, hpart2, hpart3]
      have hUp_split : ∑ v ∈ U_par, pay v = (∑ v ∈ M₃_j1, pay v) + (∑ v ∈ U_par \ M₃_j1, pay v) := by
        have hsub : M₃_j1 ⊆ U_par := Finset.subset_union_right.trans Finset.subset_union_left
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      linarith
    -- Helper lower bounds on `net v`.
    have hnet_high_pred : ∀ v ∈ M₃_j1, (∃ u ∈ M₃, D.asym.adj u v) → net v = 23 / 12 := by
      intro v hv ⟨u, huM₃, huv⟩
      have hnoY : ¬ ∃ y ∈ Y, ch y = v := by
        rintro ⟨y, hy, hyeq⟩
        have hdeg1 : (inNbrsOn D.asym.adj M v).card ≤ 1 := by
          have := (Finset.mem_filter.mp hv).2; unfold inDegOn at this; omega
        have heq : y = u := Finset.card_le_one.mp hdeg1 y
          (mem_inNbrsOn.mpr ⟨hM₂_M (hY_M₂ hy), hyeq ▸ (hch_spec y hy).2.1⟩)
          u (mem_inNbrsOn.mpr ⟨hM₃_M huM₃, huv⟩)
        exact Finset.disjoint_left.mp hdisj_M₂M₃ (hY_M₂ hy) (heq ▸ huM₃)
      simp [net, rem, hv, hnoY]
    have hnet_high_ge : ∀ v ∈ M₃_j1, (7 / 12 : ℝ) ≤ net v := fun v hv => by
      simp only [net, rem, hv, ↓reduceIte]; split_ifs <;> norm_num
    have hnet_low2_j1 : ∀ v ∈ M₂, inDegOn D.asym.adj M v = 1 → 4 / 3 - b0 ≤ net v := by
      intro v hv hj1
      have hnot3 : v ∉ M₃_j1 := fun h =>
        Finset.disjoint_left.mp hdisj_M₂M₃ hv (Finset.filter_subset _ M₃ h)
      simp only [net, hnot3, hv, ↓reduceIte]
      by_cases hx : v ∈ X
      · rw [ite_eq_left hx]
        by_cases hd2 : D.inDegOn B_s v = 2
        · have hvU : v ∈ U_par := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hj1, hd2⟩)
          rw [ite_eq_left hvU]
          have hp : (52 / 105 : ℝ) ≤ pMarg v :=
            (kappaRescued34_ge_52_105 (hX_deg v hx)).trans
              (hp_ge v (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
          linarith
        · have hd1 : D.inDegOn B_s v ≤ 1 := by have := hX_deg v hx; omega
          have hp : (2 / 3 : ℝ) ≤ pMarg v :=
            (kappaRescued34_ge_two_thirds hd1).trans
              (hp_ge v (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
          have h0 : (0 : ℝ) ≤ if v ∈ U_par then 11 / 12 else 0 := by split_ifs <;> norm_num
          linarith
      · rw [ite_eq_right hx]
        have h0 : (0 : ℝ) ≤ if v ∈ U_par then 11 / 12 else 0 := by split_ifs <;> norm_num
        linarith
    have hnet_root_base : ∀ u ∈ B, (104 / 105 : ℝ) + 11 / 12 - b0 ≤ net u := fun u hu => by
      have huM₂ : u ∈ M₂ := hB_M₂ hu
      have hnot3 : u ∉ M₃_j1 := Finset.disjoint_left.mp hdisj_BM₃ hu
      have huU : u ∈ U_par := Finset.mem_union_left _ (Finset.mem_union_left _ hu)
      simp only [net, hnot3, huM₂, huU, ↓reduceIte]
      split_ifs with hx
      · have hp : (52 / 105 : ℝ) ≤ pMarg u :=
          (kappaRescued34_ge_52_105 (hX_deg u hx)).trans
            (hp_ge u (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
        linarith
      · norm_num
    have hnet_root_Y : ∀ u ∈ B, u ∈ Y → (4 / 3 : ℝ) + 11 / 12 - b0 ≤ net u := fun u hu huY => by
      have huM₂ : u ∈ M₂ := hB_M₂ hu
      have hnot3 : u ∉ M₃_j1 := Finset.disjoint_left.mp hdisj_BM₃ hu
      have huU : u ∈ U_par := Finset.mem_union_left _ (Finset.mem_union_left _ hu)
      have hnotX : u ∉ X := Finset.disjoint_left.mp hdisj_YX huY
      unfold net; rw [ite_eq_right hnot3, ite_eq_left huM₂, ite_eq_right hnotX, ite_eq_left huU]
    -- Helper: every `v ∈ M₃` with an incoming `D.asym.adj` arc from `M` lies in `M₃_j1`.
    have hM₃_j1_of_pred : ∀ {u v}, u ∈ M → v ∈ M₃ → D.asym.adj u v → v ∈ M₃_j1 :=
      fun {u v} hu hv huv => Finset.mem_filter.mpr ⟨hv, le_antisymm (hM₃_sat v hv).2.2.2
        (Finset.card_pos.mpr ⟨u, mem_inNbrsOn.mpr ⟨hu, huv⟩⟩)⟩
    -- Budget check 1: Every low cycle `cyc ∈ lowCycs` pays `aPrice + (if cyc ⊆ M₃ then 5/2 else 0)`.
    have hcyc_pay : ∀ cyc ∈ lowCycs,
        aPrice + (if cyc ⊆ M₃ then (5 / 2 : ℝ) else 0) ≤ ∑ v ∈ cyc, net v := by
      intro cyc hcyc
      have cd := asymCycleDataOfCyclesOf D hlow_in_low hcyc
      have hcyc_low : cyc ⊆ low := by
        rcases Finset.mem_image.mp hcyc with ⟨x, _, rfl⟩; exact cycleClass_subset _ _ _
      have hcyc_j1 : ∀ v ∈ cyc, inDegOn D.asym.adj M v = 1 := fun v hv =>
        le_antisymm (hlow_in v (hcyc_low hv))
          (Finset.card_pos.mpr ⟨cd.prev v, mem_inNbrsOn.mpr
            ⟨Finset.sdiff_subset (hcyc_low (cd.hprev_mem v hv)), cd.hprev_adj v hv⟩⟩)
      by_cases hpure3 : cyc ⊆ M₃
      · rw [ite_eq_left hpure3]
        have hsum_ge : ∑ _v ∈ cyc, (23 / 12 : ℝ) ≤ ∑ v ∈ cyc, net v :=
          Finset.sum_le_sum fun v hv => by
            have hv3 := hM₃_j1_of_pred (Finset.sdiff_subset (hcyc_low (cd.hprev_mem v hv)))
              (hpure3 hv) (cd.hprev_adj v hv)
            rw [hnet_high_pred v hv3 ⟨cd.prev v, hpure3 (cd.hprev_mem v hv), cd.hprev_adj v hv⟩]
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
        have hc3 : (3 : ℝ) ≤ (cyc.card : ℝ) := by exact_mod_cast cd.hcard
        linarith [cycle_pure_high_budget]
      · rw [ite_eq_right hpure3, add_zero]
        have hcyc_M₂ : (cyc ∩ M₂).Nonempty := by
          obtain ⟨v, hv, hvnot⟩ := Finset.not_subset.mp hpure3
          exact ⟨v, Finset.mem_inter.mpr ⟨hv, (Finset.mem_union.mp
            (hM_eq.symm ▸ Finset.sdiff_subset (hcyc_low hv))).resolve_right hvnot⟩⟩
        by_cases hpure2 : cyc ⊆ M₂
        · have hsum_ge : ∑ _v ∈ cyc, (4 / 3 - b0) ≤ ∑ v ∈ cyc, net v :=
            Finset.sum_le_sum fun v hv => hnet_low2_j1 v (hpure2 hv) (hcyc_j1 v hv)
          rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
          have hc3 : (3 : ℝ) ≤ (cyc.card : ℝ) := by exact_mod_cast cd.hcard
          have hb_pos : (0 : ℝ) ≤ 4 / 3 - b0 := by unfold b0; norm_num
          nlinarith [cycle_pure_two_budget]
        · -- Mixed cycle: `cyc ∩ M₃` is nonempty!
          have hH_part := Finset.card_sdiff_add_card_inter cyc M₃
          have hM₃_ne : (cyc ∩ M₃).Nonempty := by
            obtain ⟨v, hv, hvnot⟩ := Finset.not_subset.mp hpure2
            exact ⟨v, Finset.mem_inter.mpr ⟨hv, (Finset.mem_union.mp
              (hM_eq.symm ▸ Finset.sdiff_subset (hcyc_low hv))).resolve_left hvnot⟩⟩
          -- For every `h ∈ cyc ∩ M₃`, define `grp h := if prev h ∈ M₃ then {h} else {prev h, h}`.
          -- These groups are pairwise disjoint subsets of `cyc`, each contributing `≥ 23/12 - b0`!
          let grp : V → Finset V := fun h => if cd.prev h ∈ M₃ then {h} else {cd.prev h, h}
          have hgrp_sub : ∀ h ∈ cyc ∩ M₃, grp h ⊆ cyc := fun h hh => by
            have hhC := (Finset.mem_inter.mp hh).1
            unfold grp; split_ifs
            · exact Finset.singleton_subset_iff.mpr hhC
            · exact Finset.insert_subset (cd.hprev_mem h hhC) (Finset.singleton_subset_iff.mpr hhC)
          have hgrp_disj : Set.PairwiseDisjoint (↑(cyc ∩ M₃) : Set V) grp := by
            intro h₁ hh₁ h₂ hh₂ hne
            have h1 := Finset.mem_inter.mp hh₁
            have h2 := Finset.mem_inter.mp hh₂
            refine Finset.disjoint_left.mpr fun z hz1 hz2 => hne ?_
            have hp_not_M₃ : ∀ {a b}, a ∈ cyc ∧ a ∈ M₃ → b ∈ cyc ∧ b ∈ M₃ →
                cd.prev a ∉ M₃ → cd.prev a ≠ b := fun _ hb hnot heq => hnot (heq ▸ hb.2)
            unfold grp at hz1 hz2
            by_cases hp1 : cd.prev h₁ ∈ M₃ <;> by_cases hp2 : cd.prev h₂ ∈ M₃
            · simp only [hp1, hp2, ↓reduceIte, Finset.mem_singleton] at hz1 hz2; exact hz1.symm.trans hz2
            · simp only [hp1, hp2, ↓reduceIte, Finset.mem_singleton, Finset.mem_insert] at hz1 hz2
              rcases hz2 with hz2' | hz2'
              · exact False.elim (hp_not_M₃ h2 h1 hp2 (hz2'.symm.trans hz1))
              · exact hz1.symm.trans hz2'
            · simp only [hp1, hp2, ↓reduceIte, Finset.mem_singleton, Finset.mem_insert] at hz1 hz2
              rcases hz1 with hz1' | hz1'
              · exact False.elim (hp_not_M₃ h1 h2 hp1 (hz1'.symm.trans hz2))
              · exact hz1'.symm.trans hz2
            · simp only [hp1, hp2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
              rcases hz1 with hz1' | hz1' <;> rcases hz2 with hz2' | hz2'
              · have := congrArg cd.next (hz1'.symm.trans hz2')
                rwa [cd.hnext_prev h₁ h1.1, cd.hnext_prev h₂ h2.1] at this
              · exact False.elim (hp_not_M₃ h1 h2 hp1 (hz1'.symm.trans hz2'))
              · exact False.elim (hp_not_M₃ h2 h1 hp2 (hz2'.symm.trans hz1'))
              · exact hz1'.symm.trans hz2'
          have hgrp_val : ∀ h ∈ cyc ∩ M₃, (23 / 12 - b0) ≤ ∑ v ∈ grp h, net v := by
            intro h hh
            have hhC := (Finset.mem_inter.mp hh).1
            have hhM₃ := (Finset.mem_inter.mp hh).2
            have hpC := cd.hprev_mem h hhC
            have hh3 := hM₃_j1_of_pred (Finset.sdiff_subset (hcyc_low hpC)) hhM₃ (cd.hprev_adj h hhC)
            unfold grp
            split_ifs with hp3
            · rw [Finset.sum_singleton, hnet_high_pred h hh3 ⟨cd.prev h, hp3, cd.hprev_adj h hhC⟩]
              unfold b0; norm_num
            · rw [Finset.sum_pair (asymCycle_distinct cd hhC).1]
              have hpM₂ : cd.prev h ∈ M₂ := (Finset.mem_union.mp
                (hM_eq.symm ▸ Finset.sdiff_subset (hcyc_low hpC))).resolve_right hp3
              linarith [hnet_low2_j1 (cd.prev h) hpM₂ (hcyc_j1 (cd.prev h) hpC), hnet_high_ge h hh3]
          by_cases hge2 : 2 ≤ (cyc ∩ M₃).card
          · have h1 : ∑ _h ∈ cyc ∩ M₃, (23 / 12 - b0) ≤ ∑ v ∈ (cyc ∩ M₃).biUnion grp, net v := by
              rw [Finset.sum_biUnion hgrp_disj]; exact Finset.sum_le_sum hgrp_val
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hgrp_sub)
              fun v hv _ => hnet_nn v (Finset.sdiff_subset (hcyc_low hv))
            rw [Finset.sum_const, nsmul_eq_mul] at h1
            have h2r : (2 : ℝ) ≤ ((cyc ∩ M₃).card : ℝ) := by exact_mod_cast hge2
            have hpos : (0 : ℝ) ≤ 23 / 12 - b0 := by unfold b0; norm_num
            nlinarith [cycle_mixed_two_highs_budget]
          · have hcard1 : (cyc ∩ M₃).card = 1 := le_antisymm (by omega) (Finset.card_pos.mpr hM₃_ne)
            obtain ⟨h, hh⟩ := Finset.card_pos.mp (Finset.card_pos.mpr hM₃_ne)
            have hhC := (Finset.mem_inter.mp hh).1
            have hhM₃ := (Finset.mem_inter.mp hh).2
            have hpC := cd.hprev_mem h hhC
            have hp_not_M₃ : cd.prev h ∉ M₃ := fun hp3 => by
              have : cd.prev h ∈ cyc ∩ M₃ := Finset.mem_inter.mpr ⟨hpC, hp3⟩
              have heq := Finset.card_le_one.mp hcard1.le (cd.prev h) this h hh
              exact (asymCycle_distinct cd hhC).1 heq
            have hgrp_h : grp h = {cd.prev h, h} := by simp [grp, hp_not_M₃]
            have hpair_card : ({cd.prev h, h} : Finset V).card = 2 :=
              Finset.card_pair (asymCycle_distinct cd hhC).1
            have hrem_ne : (cyc \ {cd.prev h, h}).Nonempty := by
              rw [← Finset.card_pos, Finset.card_sdiff_of_subset (hgrp_h ▸ hgrp_sub h hh), hpair_card]
              have := cd.hcard; omega
            obtain ⟨w, hw⟩ := hrem_ne
            have hwC : w ∈ cyc := (Finset.mem_sdiff.mp hw).1
            have hw_not_pair : w ∉ ({cd.prev h, h} : Finset V) := (Finset.mem_sdiff.mp hw).2
            have hw_ne_h : w ≠ h := fun heq => hw_not_pair (by simp [heq])
            have hw_not_M₃ : w ∉ M₃ := fun hw3 => hw_ne_h
              (Finset.card_le_one.mp hcard1.le w (Finset.mem_inter.mpr ⟨hwC, hw3⟩) h hh)
            have hwM₂ : w ∈ M₂ := (Finset.mem_union.mp
              (hM_eq.symm ▸ Finset.sdiff_subset (hcyc_low hwC))).resolve_right hw_not_M₃
            have hsub3 : insert w {cd.prev h, h} ⊆ cyc :=
              Finset.insert_subset hwC (hgrp_h ▸ hgrp_sub h hh)
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub3
              fun v hv _ => hnet_nn v (Finset.sdiff_subset (hcyc_low hv))
            rw [Finset.sum_insert hw_not_pair, ← hgrp_h] at hle
            linarith [hgrp_val h hh, hnet_low2_j1 w hwM₂ (hcyc_j1 w hwC), cycle_mixed_one_high_budget]
    -- Budget check 2: Every root `u ∈ B` pays its compression deficit via `u` and `internalBasin u`.
    let rootCost : V → ℝ := fun u =>
      if u ∈ Os then (5 / 9 : ℝ) * aPrice else if u ∈ Es then (8 / 9 : ℝ) * aPrice else aPrice
    have hB_pay : ∀ u ∈ B, rootCost u ≤ net u + ∑ v ∈ internalBasin D.asym.adj Dkeep u, net v := by
      intro u huB
      have hbas_nn : ∀ v ∈ internalBasin D.asym.adj Dkeep u, 0 ≤ net v :=
        fun v hv => hnet_nn v (Finset.sdiff_subset (Finset.sdiff_subset (internalBasin_subset _ _ _ hv)))
      have hbas_j1 : ∀ v ∈ internalBasin D.asym.adj Dkeep u, ∀ w ∈ M, D.asym.adj w v →
          inDegOn D.asym.adj M v = 1 := fun v hv w hw hwv =>
        le_antisymm (hlow_in v (Finset.sdiff_subset (internalBasin_subset _ _ _ hv)))
          (Finset.card_pos.mpr ⟨w, mem_inNbrsOn.mpr ⟨hw, hwv⟩⟩)
      have hsum_nn : 0 ≤ ∑ v ∈ internalBasin D.asym.adj Dkeep u, net v := Finset.sum_nonneg hbas_nn
      unfold rootCost
      by_cases huO : u ∈ Os
      · rw [ite_eq_left huO]; linarith [hnet_root_base u huB, root_ordinary_budget]
      · rw [ite_eq_right huO]
        by_cases huE : u ∈ Es
        · rw [ite_eq_left huE]
          obtain ⟨x₁, hx₁, hux₁⟩ := exceptionalNonloop_exists_internal huE
          have hx₁M : x₁ ∈ M := Finset.sdiff_subset (Finset.sdiff_subset (internalBasin_subset _ _ _ hx₁))
          have hs1 : net x₁ ≤ ∑ v ∈ internalBasin D.asym.adj Dkeep u, net v :=
            Finset.single_le_sum hbas_nn hx₁
          rcases Finset.mem_union.mp (hM_eq.symm ▸ hx₁M) with h2 | h3
          · linarith [hnet_root_base u huB,
              hnet_low2_j1 x₁ h2 (hbas_j1 x₁ hx₁ u (Finset.filter_subset _ M huB) hux₁),
              root_exc_two_budget]
          · have huY : u ∈ Y := Finset.mem_filter.mpr ⟨hB_M₂ huB, x₁, h3, hux₁.1⟩
            have hx₁3 := hM₃_j1_of_pred (Finset.filter_subset _ M huB) h3 hux₁
            linarith [hnet_root_Y u huB huY, hnet_high_ge x₁ hx₁3, root_exc_high_budget]
        · rw [ite_eq_right huE]
          have huL : u ∈ Ls := by
            have hnl := nonloopRoots_eq_union_ordinary_exceptional (D := Dkeep) (B := B)
              (fun b _ => asym_irrefl D b)
            by_contra hnotL
            have hunl : u ∈ nonloopRoots D.asym.adj B Dkeep := by
              rw [nonloopRoots_eq_sdiff]; exact Finset.mem_sdiff.mpr ⟨huB, hnotL⟩
            rw [hnl] at hunl
            exact (Finset.mem_union.mp hunl).elim huO huE
          obtain ⟨x₁, hx₁, x₂, hx₂, hne12, hux₁, hx₁₂⟩ :=
            loopRoot_exists_two_internal (fun a _ b _ => asym_oriented D a b) huL
          have hx₁M : x₁ ∈ M := Finset.sdiff_subset (Finset.sdiff_subset (internalBasin_subset _ _ _ hx₁))
          have hx₂M : x₂ ∈ M := Finset.sdiff_subset (Finset.sdiff_subset (internalBasin_subset _ _ _ hx₂))
          have hpair_sub : ({x₁, x₂} : Finset V) ⊆ internalBasin D.asym.adj Dkeep u :=
            Finset.insert_subset hx₁ (Finset.singleton_subset_iff.mpr hx₂)
          have hsum2 : net x₁ + net x₂ ≤ ∑ v ∈ internalBasin D.asym.adj Dkeep u, net v := by
            have := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun v hv _ => hbas_nn v hv
            rwa [Finset.sum_pair hne12] at this
          rcases Finset.mem_union.mp (hM_eq.symm ▸ hx₁M) with h1_2 | h1_3 <;>
            rcases Finset.mem_union.mp (hM_eq.symm ▸ hx₂M) with h2_2 | h2_3
          · linarith [hnet_root_base u huB,
              hnet_low2_j1 x₁ h1_2 (hbas_j1 x₁ hx₁ u (Finset.filter_subset _ M huB) hux₁),
              hnet_low2_j1 x₂ h2_2 (hbas_j1 x₂ hx₂ x₁ hx₁M hx₁₂), root_loop_tt_budget]
          · linarith [hnet_root_base u huB,
              hnet_low2_j1 x₁ h1_2 (hbas_j1 x₁ hx₁ u (Finset.filter_subset _ M huB) hux₁),
              hnet_high_ge x₂ (hM₃_j1_of_pred hx₁M h2_3 hx₁₂), root_loop_th_budget]
          · have huY : u ∈ Y := Finset.mem_filter.mpr ⟨hB_M₂ huB, x₁, h1_3, hux₁.1⟩
            linarith [hnet_root_Y u huB huY,
              hnet_high_ge x₁ (hM₃_j1_of_pred (Finset.filter_subset _ M huB) h1_3 hux₁),
              hnet_low2_j1 x₂ h2_2 (hbas_j1 x₂ hx₂ x₁ hx₁M hx₁₂), root_loop_ht_budget]
          · have huY : u ∈ Y := Finset.mem_filter.mpr ⟨hB_M₂ huB, x₁, h1_3, hux₁.1⟩
            have hx₂3 := hM₃_j1_of_pred hx₁M h2_3 hx₁₂
            linarith [hnet_root_Y u huB huY,
              hnet_high_pred x₂ hx₂3 ⟨x₁, h1_3, hx₁₂⟩, hbas_nn x₁ hx₁, root_loop_hh_budget]
    -- Disjointness of `lowCore`, `B`, and `internalBasin D.asym.adj Dkeep u` (`u ∈ B`) inside `M`!
    have hlowCore_disj_bas : ∀ u ∈ B, Disjoint lowCore (internalBasin D.asym.adj Dkeep u) := by
      intro u huB
      refine Finset.disjoint_left.mpr fun y hyC hyB => ?_
      rcases mem_internalBasin.mp hyB with ⟨x, hxD, hux, hpath⟩
      clear hyB
      induction hpath with
      | refl =>
        have hy_bi : x ∈ lowCycs.biUnion id := by
          change x ∈ cyclicCore D.asym.adj low at hyC
          rwa [← cyclesOf_biUnion hlow_in_low] at hyC
        rcases Finset.mem_biUnion.mp hy_bi with ⟨cyc, hcyc, hxcyc⟩
        obtain ⟨p, hpcyc, hpx⟩ := cyclesOf_all_have_pred hlow_in_low hcyc hxcyc
        have hp_low : p ∈ low := by rcases Finset.mem_image.mp hcyc with ⟨q', _, hq'⟩; exact cycleClass_subset _ _ q' (hq' ▸ hpcyc)
        have heq : u = p := Finset.card_le_one.mp (hlow_in x (Finset.sdiff_subset hxD)) u
          (mem_inNbrsOn.mpr ⟨Finset.filter_subset _ M huB, hux⟩)
          p (mem_inNbrsOn.mpr ⟨Finset.sdiff_subset hp_low, hpx⟩)
        exact (Finset.mem_sdiff.mp hp_low).2 (heq ▸ huB)
      | @tail z w _ hzw ih =>
        have hy_bi : w ∈ lowCycs.biUnion id := by
          change w ∈ cyclicCore D.asym.adj low at hyC
          rwa [← cyclesOf_biUnion hlow_in_low] at hyC
        rcases Finset.mem_biUnion.mp hy_bi with ⟨cyc, hcyc, hwcyc⟩
        obtain ⟨p, hpcyc, hpw⟩ := cyclesOf_all_have_pred hlow_in_low hcyc hwcyc
        have hp_low : p ∈ low := by rcases Finset.mem_image.mp hcyc with ⟨q', _, hq'⟩; exact cycleClass_subset _ _ q' (hq' ▸ hpcyc)
        have heq : z = p := Finset.card_le_one.mp (hlow_in w (Finset.sdiff_subset hzw.2.1)) z
          (mem_inNbrsOn.mpr ⟨Finset.sdiff_subset (Finset.sdiff_subset hzw.1), hzw.2.2⟩)
          p (mem_inNbrsOn.mpr ⟨Finset.sdiff_subset hp_low, hpw⟩)
        have hzC : z ∈ lowCore := by
          rw [heq]; change p ∈ cyclicCore D.asym.adj low
          rw [← cyclesOf_biUnion hlow_in_low]
          exact Finset.mem_biUnion.mpr ⟨cyc, hcyc, hpcyc⟩
        exact ih hzC
    have hDkeep_in : ∀ d' ∈ Dkeep, inDegOn D.asym.adj (B ∪ Dkeep) d' ≤ 1 := fun d' hd' =>
      (inDegOn_mono hBDkeep_M d').trans (hlow_in d' (Finset.sdiff_subset hd'))
    let basins : Finset V := B.biUnion (internalBasin D.asym.adj Dkeep)
    have hbas_disj : Set.PairwiseDisjoint (↑B : Set V) (internalBasin D.asym.adj Dkeep) :=
      fun u₁ hu₁ u₂ hu₂ hne => internalBasin_disjoint hdisj_BDkeep hDkeep_in hu₁ hu₂ hne
    have htot_net : (∑ cyc ∈ lowCycs, ∑ v ∈ cyc, net v) +
        (∑ u ∈ B, (net u + ∑ v ∈ internalBasin D.asym.adj Dkeep u, net v)) ≤ ∑ v ∈ M, net v := by
      have hd_lc_B : Disjoint lowCore B := Finset.disjoint_left.mpr fun v hvC hvB =>
        (Finset.mem_sdiff.mp (cyclicCore_subset _ _ hvC)).2 hvB
      have hd_lc_bas : Disjoint lowCore basins := Finset.disjoint_left.mpr fun v hvC hvB => by
        rcases Finset.mem_biUnion.mp hvB with ⟨u, hu, hvu⟩
        exact Finset.disjoint_left.mp (hlowCore_disj_bas u hu) hvC hvu
      have hd_B_bas : Disjoint B basins := Finset.disjoint_left.mpr fun v hv1 hvB => by
        rcases Finset.mem_biUnion.mp hvB with ⟨u, _, hvu⟩
        exact Finset.disjoint_left.mp hdisj_BDkeep hv1 (internalBasin_subset _ _ _ hvu)
      have hsub : lowCore ∪ B ∪ basins ⊆ M := Finset.union_subset
        (Finset.union_subset ((cyclicCore_subset _ _).trans Finset.sdiff_subset) (Finset.filter_subset _ M))
        (Finset.biUnion_subset.mpr fun _ _ => (internalBasin_subset _ _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ => hnet_nn v hv
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_lc_bas, hd_B_bas⟩),
        Finset.sum_union hd_lc_B,
        show lowCore = lowCycs.biUnion id from (cyclesOf_biUnion hlow_in_low).symm,
        Finset.sum_biUnion (cyclesOf_pairwiseDisjoint hlow_in_low),
        Finset.sum_biUnion hbas_disj, add_assoc, ← Finset.sum_add_distrib] at hle
      exact hle
    have hcost_cyc_eq : ∑ cyc ∈ lowCycs, (aPrice + if cyc ⊆ M₃ then (5 / 2 : ℝ) else 0) =
        aPrice * (lowCycs.card : ℝ) + (5 / 2 : ℝ) * (c : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        ← hcycM₃_eq, Finset.sum_const, nsmul_eq_mul]; ring
    have hcost_B_eq : ∑ u ∈ B, rootCost u =
        (5 / 9 : ℝ) * aPrice * (Os.card : ℝ) + (8 / 9 : ℝ) * aPrice * (Es.card : ℝ) + aPrice * (Ls.card : ℝ) := by
      have hO_B : Os ⊆ B := Finset.sdiff_subset
      have hE_B : Es ⊆ B := Finset.sdiff_subset.trans (Finset.filter_subset _ B)
      have hL_B : Ls ⊆ B := Finset.filter_subset _ B
      have hOE : Disjoint Os Es := disjoint_ordinaryRoots_exceptionalNonloopRoots _ _ _
      have hOL : Disjoint Os Ls := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (loopRoots_subset_extendedRoots (fun b _ => asym_irrefl D b) h2)
      have hEL : Disjoint Es Ls := Finset.disjoint_sdiff.symm
      have hOEL : Os ∪ Es ∪ Ls = B := by
        rw [← nonloopRoots_eq_union_ordinary_exceptional (fun b _ => asym_irrefl D b),
          nonloopRoots_eq_sdiff, Finset.sdiff_union_of_subset hL_B]
      conv_lhs => rw [← hOEL]
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hOL, hEL⟩), Finset.sum_union hOE]
      have h1 : ∑ u ∈ Os, rootCost u = (5 / 9 : ℝ) * aPrice * (Os.card : ℝ) := by
        rw [Finset.sum_congr rfl fun u hu => by unfold rootCost; rw [ite_eq_left hu],
          Finset.sum_const, nsmul_eq_mul]; ring
      have h2 : ∑ u ∈ Es, rootCost u = (8 / 9 : ℝ) * aPrice * (Es.card : ℝ) := by
        rw [Finset.sum_congr rfl fun u hu => by
          unfold rootCost; rw [ite_eq_right (Finset.disjoint_right.mp hOE hu), ite_eq_left hu],
          Finset.sum_const, nsmul_eq_mul]; ring
      have h3 : ∑ u ∈ Ls, rootCost u = aPrice * (Ls.card : ℝ) := by
        rw [Finset.sum_congr rfl fun u hu => by
          unfold rootCost; rw [ite_eq_right (Finset.disjoint_right.mp hOL hu), ite_eq_right (Finset.disjoint_right.mp hEL hu)],
          Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2, h3]
    have hDs_def : Ds - (m₂ : ℝ) - (m₃ : ℝ) =
        -((5 / 9 : ℝ) * (Os.card : ℝ) + (8 / 9 : ℝ) * (Es.card : ℝ) + (Ls.card : ℝ) + (lowCycs.card : ℝ)) := by
      have h1 : (m₂ : ℝ) + (m₃ : ℝ) = (B.card : ℝ) + (low.card : ℝ) := by exact_mod_cast hM_card_eq
      have h2 : (B.card : ℝ) = (Os.card : ℝ) + (Es.card : ℝ) + (Ls.card : ℝ) := by exact_mod_cast hB_part_card
      have h3 : (Dkeep.card : ℝ) = (low.card : ℝ) - (lowCycs.card : ℝ) := by
        rw [hDkeep_card, Nat.cast_sub hlowC_le_low]
      unfold Ds; linarith
    have hsum_cyc := Finset.sum_le_sum hcyc_pay
    have hsum_B := Finset.sum_le_sum hB_pay
    have hDs_mul : aPrice * (Ds - (m₂ : ℝ) - (m₃ : ℝ)) =
        -((5 / 9 : ℝ) * aPrice * (Os.card : ℝ) + (8 / 9 : ℝ) * aPrice * (Es.card : ℝ) +
          aPrice * (Ls.card : ℝ) + aPrice * (lowCycs.card : ℝ)) := by
      rw [hDs_def]; ring
    unfold P0_of; linarith
  -- Step 9 (§1.7): Blend `(1 - θ) D_s + θ D_w` at `θ = 8 / 317` to conclude Eq. (7)!
  have hblend := blend_finish_ineq hEq8 hDs_le_m hDs_le_ie hDw_le_ie
    hm3_c_le_ie hi_le_3r h3c_le_r hlam_le_r
  unfold P0_of at hblend ⊢; linarith

end MainProof

/-! ## Section 5: Public `Coverage.Digraph` Main Theorems -/

section PublicCorollaries

variable {V : Type*}

/-- **MAIN THEOREM (`deltaSix_exact_half_quasikernel`):**
For every finite loopless sink-free digraph `D` (arbitrary digons allowed!) with maximum indegree
`Δ⁻(D) ≤ 6` (counting incoming arcs of digons!), `2 * D.q2 ≤ Fintype.card V`. -/
theorem deltaSix_exact_half_quasikernel [DecidableEq V] [Fintype V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6) :
    2 * D.q2 ≤ Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaSix_exact_half_quasikernel_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card :=
    D.q2_le_of_isQuasiKernel ((AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

/-- Existential witness form of `deltaSix_exact_half_quasikernel`: returns a concrete quasi-kernel
`Q` with `2 * Q.card ≤ Fintype.card V`. -/
theorem deltaSix_exact_half_quasikernel_exists [DecidableEq V] [Fintype V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaSix_exact_half_quasikernel_hr (covToHR D) hsf hΔ_hr
  exact ⟨Q, (AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ, hcard⟩

end PublicCorollaries

/-! ## Section 6: Explicit `H₈^{2reg}` Dissolution Certificate (§1.8) -/

section H8Dissolution

/-- Incoming-neighbor bitmasks `(6, 72, 34, 80, 6, 65, 144, 12)` of the Neon #112 8-vertex
2-in-regular witness `H₈^{2reg}`. -/
def h8InMask : Fin 8 → Nat
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 72
  | ⟨2, _⟩ => 34
  | ⟨3, _⟩ => 80
  | ⟨4, _⟩ => 6
  | ⟨5, _⟩ => 65
  | ⟨6, _⟩ => 144
  | ⟨7, _⟩ => 12

/-- Boolean adjacency test for `H₈^{2reg}`: `u → v` iff bit `u` is set in `h8InMask v`. -/
def h8AdjBool (u v : Fin 8) : Bool :=
  (h8InMask v >>> u.val) &&& 1 == 1

/-- The 8-vertex 2-in-regular oriented digraph `H₈^{2reg}`. -/
def H8_2reg : HoleRotation.Digraph (Fin 8) where
  adj u v := h8AdjBool u v = true
  loopless := by decide

/-- Locally bad twin-retaining 5-DAG `K₁ = {0, 1, 2, 4, 7}`. -/
def h8BadK : Finset (Fin 8) := {0, 1, 2, 4, 7}

/-- Twin-splitting 5-DAG `K₂ = {2, 3, 4, 5, 7}`. -/
def h8SplitK : Finset (Fin 8) := {2, 3, 4, 5, 7}

/-- Independent selection `R = {0, 4}` for `K₁`. -/
def h8R : Finset (Fin 8) := {0, 4}

/-- Missed weight-3 set `M₃ = {3, 5, 6}` for `(K₁, R)`. -/
def h8M3 : Finset (Fin 8) := {3, 5, 6}

/-- Every `H8_2reg`-acyclic subset of `Fin 8` has cardinality at most `5`, certified by four
explicit minimal directed cycles (`1→4→3→1`, `0→5→2→0`, `3→7→6→3`, `1→4→6→1`). -/
private lemma h8_acyclic_card_le_five {S : Finset (Fin 8)}
    (hA : IsAcyclicOn H8_2reg.asym.adj S) : S.card ≤ 5 := by
  let T : Finset (Fin 8) := Finset.univ \ S
  have hhit : ∀ (a b c : Fin 8),
      H8_2reg.asym.adj a b → H8_2reg.asym.adj b c → H8_2reg.asym.adj c a →
      a ∈ T ∨ b ∈ T ∨ c ∈ T := by
    intro a b c hab hbc hca
    by_contra hnone; push Not at hnone
    have ha : a ∈ S := by by_contra h; exact hnone.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    have hb : b ∈ S := by by_contra h; exact hnone.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    have hc : c ∈ S := by by_contra h; exact hnone.2.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    exact hA a (Relation.TransGen.tail
      (Relation.TransGen.tail (Relation.TransGen.single ⟨ha, hb, hab⟩) ⟨hb, hc, hbc⟩) ⟨hc, ha, hca⟩)
  have hba : ∀ u v : Fin 8, h8AdjBool u v = true → h8AdjBool v u = false → H8_2reg.asym.adj u v :=
    fun u v h1 h2 => ⟨h1, fun h => by change h8AdjBool v u = true at h; rw [h2] at h; cases h⟩
  have hc1 : (1 : Fin 8) ∈ T ∨ 4 ∈ T ∨ 3 ∈ T :=
    hhit 1 4 3 (hba 1 4 (by decide) (by decide)) (hba 4 3 (by decide) (by decide)) (hba 3 1 (by decide) (by decide))
  have hc2 : (0 : Fin 8) ∈ T ∨ 5 ∈ T ∨ 2 ∈ T :=
    hhit 0 5 2 (hba 0 5 (by decide) (by decide)) (hba 5 2 (by decide) (by decide)) (hba 2 0 (by decide) (by decide))
  have hc3 : (3 : Fin 8) ∈ T ∨ 7 ∈ T ∨ 6 ∈ T :=
    hhit 3 7 6 (hba 3 7 (by decide) (by decide)) (hba 7 6 (by decide) (by decide)) (hba 6 3 (by decide) (by decide))
  have hc4 : (1 : Fin 8) ∈ T ∨ 4 ∈ T ∨ 6 ∈ T :=
    hhit 1 4 6 (hba 1 4 (by decide) (by decide)) (hba 4 6 (by decide) (by decide)) (hba 6 1 (by decide) (by decide))
  have hT_ge3 : 3 ≤ T.card := by
    obtain ⟨y, hy⟩ : ∃ y ∈ T, y = 0 ∨ y = 5 ∨ y = 2 := by
      rcases hc2 with h | h | h
      · exact ⟨0, h, Or.inl rfl⟩
      · exact ⟨5, h, Or.inr (Or.inl rfl)⟩
      · exact ⟨2, h, Or.inr (Or.inr rfl)⟩
    by_cases h3 : (3 : Fin 8) ∈ T
    · obtain ⟨x, hx⟩ : ∃ x ∈ T, x = 1 ∨ x = 4 ∨ x = 6 := by
        rcases hc4 with h | h | h
        · exact ⟨1, h, Or.inl rfl⟩
        · exact ⟨4, h, Or.inr (Or.inl rfl)⟩
        · exact ⟨6, h, Or.inr (Or.inr rfl)⟩
      have hsub : ({3, x, y} : Finset (Fin 8)) ⊆ T := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact h3
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact hx.1
          · rw [Finset.mem_singleton.mp hz'']; exact hy.1
      have hcard3 : ({3, x, y} : Finset (Fin 8)).card = 3 := by
        have h3x : (3 : Fin 8) ≠ x := by rcases hx.2 with rfl | rfl | rfl <;> decide
        have h3y : (3 : Fin 8) ≠ y := by rcases hy.2 with rfl | rfl | rfl <;> decide
        have hxy : x ≠ y := by rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl <;> decide
        rw [Finset.card_insert_of_notMem (by simp [h3x, h3y]), Finset.card_pair hxy]
      exact hcard3 ▸ Finset.card_le_card hsub
    · obtain ⟨x, hx⟩ : ∃ x ∈ T, x = 1 ∨ x = 4 := by
        rcases hc1 with h | h | h
        · exact ⟨1, h, Or.inl rfl⟩
        · exact ⟨4, h, Or.inr rfl⟩
        · exact False.elim (h3 h)
      obtain ⟨z, hz⟩ : ∃ z ∈ T, z = 7 ∨ z = 6 := by
        rcases hc3 with h | h | h
        · exact False.elim (h3 h)
        · exact ⟨7, h, Or.inl rfl⟩
        · exact ⟨6, h, Or.inr rfl⟩
      have hsub : ({x, y, z} : Finset (Fin 8)) ⊆ T := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hx.1
        · rcases Finset.mem_insert.mp hw' with rfl | hw''
          · exact hy.1
          · rw [Finset.mem_singleton.mp hw'']; exact hz.1
      have hcard3 : ({x, y, z} : Finset (Fin 8)).card = 3 := by
        have hxy : x ≠ y := by rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl <;> decide
        have hxz : x ≠ z := by rcases hx.2 with rfl | rfl <;> rcases hz.2 with rfl | rfl <;> decide
        have hyz : y ≠ z := by rcases hy.2 with rfl | rfl | rfl <;> rcases hz.2 with rfl | rfl <;> decide
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      exact hcard3 ▸ Finset.card_le_card hsub
  have hsp : T.card + S.card = 8 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa [T] using this
  omega

private def h8InMaskNat : Nat → Nat
  | 0 => 6
  | 1 => 72
  | 2 => 34
  | 3 => 80
  | 4 => 6
  | 5 => 65
  | 6 => 144
  | 7 => 12
  | _ => 0

/-- Fast kernel-decidable helper for verifying the old local score on `Fin 8` bitmasks. -/
private def h8MaskIn (r : Nat) : Nat :=
  (List.range 8).foldl (fun acc v => if (r >>> v) &&& 1 == 1 then acc ||| h8InMaskNat v else acc) 0

private def h8OutMask (u : Nat) : Nat :=
  (List.range 8).foldl (fun acc v => if (h8InMaskNat v >>> u) &&& 1 == 1 then acc ||| (1 <<< v) else acc) 0

private def h8MaskIndep (r : Nat) : Bool :=
  (List.range 8).all fun u =>
    if (r >>> u) &&& 1 == 1 then (h8OutMask u &&& r) == 0 else true

private def h8MaskOutUnion (r : Nat) : Nat :=
  (List.range 8).foldl (fun acc u => if (r >>> u) &&& 1 == 1 then acc ||| h8OutMask u else acc) 0

private def h8Pop8 (m : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + ((m >>> i) &&& 1)) 0

private def h8OldMarginAt (k r : Nat) : Int :=
  let inn := h8MaskIn r
  let ext := (k ||| (255 ^^^ h8MaskOutUnion r)) &&& (255 ^^^ (inn ||| r))
  (12 : Int) * (h8Pop8 (inn ||| r ||| ext) : Int) + 5 * (h8Pop8 (inn ||| ext) : Int) +
    (h8Pop8 inn : Int) - 80

private def h8OldMarginGe (k : Nat) (bound : Int) : Bool :=
  (List.range 256).all fun r => if h8MaskIndep r then decide (bound ≤ h8OldMarginAt k r) else true

private lemma h8OldMarginGe_of_chunks (k : Nat) (bound : Int)
    (h : ∀ q ∈ List.range 16,
      (List.range 16).all (fun rem =>
        let r := 16 * q + rem
        if h8MaskIndep r then decide (bound ≤ h8OldMarginAt k r) else true) = true) :
    h8OldMarginGe k bound = true := by
  unfold h8OldMarginGe
  rw [List.all_eq_true]
  intro r hr
  have hlt : r < 256 := List.mem_range.mp hr
  have hq := h (r / 16) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hq
  have hr_eq : 16 * (r / 16) + r % 16 = r := Nat.div_add_mod r 16
  simpa [hr_eq] using hq (r % 16) (List.mem_range.mpr (by omega))

/-- **Section 1.8 (`H₈^{2reg}` Dissolution Certificate):**
Certifies on the Neon #112 8-vertex 2-in-regular oriented digraph:
1. `H₈^{2reg}` is oriented and 2-in-regular;
2. Both `K₁ = {0, 1, 2, 4, 7}` (bad twin-retainer) and `K₂ = {2, 3, 4, 5, 7}` (twin-splitter)
   are maximum-cardinality acyclic subsets of size `5`;
3. `K₁` attains old local margin `-3` (old coupled margin `-39/70 < 0`), while `K₂` attains `+27`;
4. Under the new Eq. (6) pointwise bound (with `R = {0, 4}`, `M₃ = {3, 5, 6}`, `c = 0`, reserving
   all of `D = {7}`), **every** independent set `Q*` covering `R ∪ M₃` achieves score `≥ 13`,
   giving strict surplus `13 - 3 * aPrice = 414 / 105 > 0`. -/
theorem h8_2reg_dissolution_certificate :
    H8_2reg.IsOriented ∧
    (∀ v : Fin 8, H8_2reg.inDeg v = 2) ∧
    IsMaxCardAcyclic H8_2reg.asym.adj Finset.univ h8BadK ∧
    IsMaxCardAcyclic H8_2reg.asym.adj Finset.univ h8SplitK ∧
    h8OldMarginAt 151 17 = -3 ∧
    h8OldMarginGe 151 (-3) = true ∧
    h8OldMarginGe 188 27 = true ∧
    ((19 / 2 : ℝ) + aPrice * 10 + (aPrice - 1) * 3 + 2 - 16 * aPrice = -39 / 70) ∧
    (∀ Qs : Finset (Fin 8), H8_2reg.IsIndep Qs → h8R ∪ h8M3 ⊆ H8_2reg.closedIn Qs →
      13 ≤ 2 * (((Qs ∪ H8_2reg.inNbrsSet Qs) \ ({7} : Finset (Fin 8))).card) +
        (H8_2reg.inNbrsSet Qs).card) ∧
    13 - 3 * aPrice = 414 / 105 ∧
    0 < 13 - 3 * aPrice := by
  have hori : H8_2reg.IsOriented := by
    intro u v h1 h2
    have : ∀ a b : Fin 8, ¬ (h8AdjBool a b = true ∧ h8AdjBool b a = true) := by decide
    exact this u v ⟨h1, h2⟩
  have hin2 : ∀ v : Fin 8, H8_2reg.inDeg v = 2 := by
    intro v
    have hcard : H8_2reg.inDeg v = (Finset.univ.filter fun u : Fin 8 => h8AdjBool u v = true).card := by
      unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn
      congr 1; ext u
      rw [H8_2reg.mem_inNbrsOn, Finset.mem_filter]
      simp [H8_2reg]
    rw [hcard]; fin_cases v <;> decide
  have hno_adj : ∀ u v : Fin 8, h8AdjBool u v = false → ¬ H8_2reg.asym.adj u v :=
    fun u v hf h => by have := h.1; change h8AdjBool u v = true at this; rw [hf] at this; cases this
  have hK1_acyc : IsAcyclicOn H8_2reg.asym.adj h8BadK := by
    have heq : h8BadK = ({0, 4, 7} : Finset (Fin 8)) ∪ (({2} : Finset (Fin 8)) ∪ {1}) := by decide
    rw [heq]
    have h047 : IsAcyclicOn H8_2reg.asym.adj ({0, 4, 7} : Finset (Fin 8)) :=
      isAcyclicOn_of_isIndepOn fun a ha b hb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> exact hno_adj _ _ (by decide)
    have h21 : IsAcyclicOn H8_2reg.asym.adj (({2} : Finset (Fin 8)) ∪ {1}) :=
      isAcyclicOn_union_of_no_arcs_into
        (isAcyclicOn_singleton (asym_irrefl H8_2reg 2))
        (isAcyclicOn_singleton (asym_irrefl H8_2reg 1)) fun a ha b hb => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hno_adj _ _ (by decide)
    exact isAcyclicOn_union_of_no_arcs_into h047 h21 fun a ha b hb => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> exact hno_adj _ _ (by decide)
  have hK2_acyc : IsAcyclicOn H8_2reg.asym.adj h8SplitK := by
    have heq : h8SplitK = ({7} : Finset (Fin 8)) ∪ (({3} : Finset (Fin 8)) ∪
        (({4} : Finset (Fin 8)) ∪ (({2} : Finset (Fin 8)) ∪ {5}))) := by decide
    rw [heq]
    have h25 := isAcyclicOn_union_of_no_arcs_into
      (isAcyclicOn_singleton (asym_irrefl H8_2reg 2))
      (isAcyclicOn_singleton (asym_irrefl H8_2reg 5)) fun a ha b hb => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hno_adj _ _ (by decide)
    have h4 := isAcyclicOn_union_of_no_arcs_into
      (isAcyclicOn_singleton (asym_irrefl H8_2reg 4)) h25 fun a ha b hb => by
        simp only [Finset.mem_union, Finset.mem_singleton] at ha hb
        rcases ha with rfl; rcases hb with rfl | rfl <;> exact hno_adj _ _ (by decide)
    have h3 := isAcyclicOn_union_of_no_arcs_into
      (isAcyclicOn_singleton (asym_irrefl H8_2reg 3)) h4 fun a ha b hb => by
        simp only [Finset.mem_union, Finset.mem_singleton] at ha hb
        rcases ha with rfl; rcases hb with rfl | rfl | rfl <;> exact hno_adj _ _ (by decide)
    exact isAcyclicOn_union_of_no_arcs_into
      (isAcyclicOn_singleton (asym_irrefl H8_2reg 7)) h3 fun a ha b hb => by
        simp only [Finset.mem_union, Finset.mem_singleton] at ha hb
        rcases ha with rfl; rcases hb with rfl | rfl | rfl | rfl <;> exact hno_adj _ _ (by decide)
  have hK1_max : IsMaxCardAcyclic H8_2reg.asym.adj Finset.univ h8BadK :=
    ⟨Finset.subset_univ _, hK1_acyc, fun S _ hS => (h8_acyclic_card_le_five hS).trans (by decide)⟩
  have hK2_max : IsMaxCardAcyclic H8_2reg.asym.adj Finset.univ h8SplitK :=
    ⟨Finset.subset_univ _, hK2_acyc, fun S _ hS => (h8_acyclic_card_le_five hS).trans (by decide)⟩
  have hmem_inN : ∀ (Qs : Finset (Fin 8)) (v w : Fin 8), w ∈ Qs → H8_2reg.adj v w →
      v ∈ H8_2reg.inNbrsSet Qs := fun Qs v w hw hvw => by
    simp only [HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, hvw⟩
  have hpt : ∀ Qs : Finset (Fin 8), H8_2reg.IsIndep Qs → h8R ∪ h8M3 ⊆ H8_2reg.closedIn Qs →
      13 ≤ 2 * (((Qs ∪ H8_2reg.inNbrsSet Qs) \ ({7} : Finset (Fin 8))).card) +
        (H8_2reg.inNbrsSet Qs).card := by
    intro Qs hQind hcov
    have h5_sub : h8R ∪ h8M3 ⊆ (Qs ∪ H8_2reg.inNbrsSet Qs) \ ({7} : Finset (Fin 8)) := by
      intro v hv
      have hne7 : v ≠ 7 := by
        have : (7 : Fin 8) ∉ h8R ∪ h8M3 := by decide
        exact fun h => this (h ▸ hv)
      have hcl : v ∈ Qs ∪ H8_2reg.inNbrsSet Qs := by
        rcases H8_2reg.mem_closedIn.mp (hcov hv) with hq | ⟨w, hw, hvw⟩
        · exact Finset.mem_union_left _ hq
        · exact Finset.mem_union_right _ (hmem_inN Qs v w hw hvw)
      exact Finset.mem_sdiff.mpr ⟨hcl, Finset.notMem_singleton.mpr hne7⟩
    have h5_card : 5 ≤ ((Qs ∪ H8_2reg.inNbrsSet Qs) \ ({7} : Finset (Fin 8))).card :=
      (by decide : 5 ≤ (h8R ∪ h8M3).card).trans (Finset.card_le_card h5_sub)
    have hU_acyc : IsAcyclicOn H8_2reg.asym.adj (h8M3 ∩ Qs) :=
      isAcyclicOn_of_isIndepOn fun a ha b hb hab =>
        hQind a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab.1
    have hpar_le : (h8M3 ∩ Qs).card ≤ (parentsOn H8_2reg.asym.adj h8BadK (h8M3 ∩ Qs)).card :=
      card_le_parents_of_disjoint_acyclic hK1_max (Finset.subset_univ _)
        (Finset.disjoint_left.mpr fun v h1 h2 => by
          have : Disjoint h8BadK h8M3 := by decide
          exact Finset.disjoint_left.mp this h1 (Finset.mem_inter.mp h2).1) hU_acyc
    have hpar_sub : parentsOn H8_2reg.asym.adj h8BadK (h8M3 ∩ Qs) ⊆ H8_2reg.inNbrsSet Qs := fun v hv => by
      rcases mem_parentsOn.mp hv with ⟨_, u, hu, hvu⟩
      exact hmem_inN Qs v u (Finset.mem_inter.mp hu).2 hvu.1
    have hsdiff_sub : h8M3 \ Qs ⊆ H8_2reg.inNbrsSet Qs := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hv3, hvNotQ⟩
      rcases H8_2reg.mem_closedIn.mp (hcov (Finset.mem_union_right _ hv3)) with hq | ⟨w, hw, hvw⟩
      · exact False.elim (hvNotQ hq)
      · exact hmem_inN Qs v w hw hvw
    have hd : Disjoint (parentsOn H8_2reg.asym.adj h8BadK (h8M3 ∩ Qs)) (h8M3 \ Qs) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        have : Disjoint h8BadK h8M3 := by decide
        exact Finset.disjoint_left.mp this (parentsOn_subset _ _ _ h1) (Finset.mem_sdiff.mp h2).1
    have h3_le : 3 ≤ (H8_2reg.inNbrsSet Qs).card := by
      have hcard_u := Finset.card_le_card (Finset.union_subset hpar_sub hsdiff_sub)
      rw [Finset.card_union_of_disjoint hd] at hcard_u
      have hsp : (h8M3 \ Qs).card + (h8M3 ∩ Qs).card = 3 := by
        rw [Finset.card_sdiff_add_card_inter]; decide
      omega
    omega
  refine ⟨hori, hin2, hK1_max, hK2_max, by rfl,
    h8OldMarginGe_of_chunks 151 (-3) (fun q hq => by
      have hlt : q < 16 := List.mem_range.mp hq
      interval_cases q <;> rfl),
    h8OldMarginGe_of_chunks 188 27 (fun q hq => by
      have hlt : q < 16 := List.mem_range.mp hq
      interval_cases q <;> rfl),
    by unfold aPrice; norm_num, hpt, by unfold aPrice; norm_num, by unfold aPrice; norm_num⟩

end H8Dissolution

end DATG.Targets.ES.DeltaSixExactHalf

