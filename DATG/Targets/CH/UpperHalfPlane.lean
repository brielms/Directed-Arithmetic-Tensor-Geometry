/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.CH
import DATG.Core.DegeneratePeeling
import DATG.Core.RepairSampling
import DATG.Core.BackwardSeparator
import DATG.Core.LightCycleCharge

/-!
# DATG.Targets.CH.UpperHalfPlane — All-`q` Unweighted & Continuous Real-Weighted `CH(q)` Upper Half-Plane & First Subdiagonal Engine

Public Caccetta–Häggkvist (`CH(q)`) target exports of `DATG.Core.DegeneratePeeling` (Engine #29),
`DATG.Core.RepairSampling` (Engine #30), `DATG.Core.BackwardSeparator` (Engine #31), and
`DATG.Core.LightCycleCharge` (Engine #32), delivering 100%-table-free, zero-exception all-`q`
upper half-plane (`0 < δ ≤ q`) and first subdiagonal (`0 < δ ≤ q + 1`) theorems, out-prime
subdiagonal growth & exact sharpness, continuous real-weighted (unbounded `w_max`) bounds,
exact Farkas weighted peeling, and sharp all-`s` layered-power pullback theorems:

1. **Continuous Real-Weighted Shen Half-Radius & Second-Moment Order (`w v ≥ 1`, Unbounded `w_max`):**
   - `ch_realWeighted_shen_halfRadius` (`q ≥ 1`, `0 < δ ≤ ⌊q/2⌋ + 1`)
   - `ch_realWeighted_shen_order_secondMoment` & `ch_realWeighted_shen_order_add_one`
   - `ch_realWeighted_radius_two_ball_growth` (`q ≥ 2`, `0 < δ ≤ q`)
   - `ch_realWeighted_trap_free_diagonal` (`q ≥ 1`, `δ ≤ q`, `0 < v`)
2. **Exact Farkas Weighted Prefix-Repair Peeling (`x_y`-Cancellation Law):**
   - `ch_exact_farkas_weighted_peeling` & `ch_exact_farkas_weighted_peeling_of_boundary`
3. **100%-Table-Free Unweighted `CH(q)` Upper Half-Plane & Subdiagonal Unit-Record Handoff:**
   - `ch_threeFourths_linear_window` (`q ≥ 70`, `1 ≤ d`, `4 * d ≤ 3 * q`)
   - `ch_fiveSixths_linear_window` (`q ≥ 74`, `1 ≤ d`, `6 * d ≤ 5 * q`)
   - `ch_fiveSixths_plus_one_window` (`q ≥ 74`, `1 ≤ d`, `6 * d ≤ 5 * q + 6`)
   - `ch_diagonal_window` (`q ≥ 83`, `1 ≤ d ≤ q`)
   - `ch_unit_record_ball_window` (`q ≥ 89`, `1 ≤ d ≤ q + 3`: strongly-connected unit-record trap
     `T ⊆ L_{j-1}(o)` with `|T| ∈ [q + 1, d]`, `∂T = L_j(o)`, `|∂T| = d - 1`)
4. **100%-Table-Free Continuous Real-Weighted `CH(q)` Full Diagonal (`w v ≥ 1`, Unbounded `w_max`):**
   - `ch_realWeighted_threeFourths_bound` (`q ≥ 151`, `0 < δ`, `4 * δ ≤ 3 * q`)
   - `ch_realWeighted_fiveSixths_bound` (`q ≥ 162`, `0 < δ`, `6 * δ ≤ 5 * q`)
   - `ch_realWeighted_diagonal_bound` & `ch_realWeighted_diagonal_order_add_one`
     (`q ≥ 185`, `0 < δ ≤ q`)
5. **Sharp Layered-Power Ball Pullback (`|H_t(v)| ≤ (|V| - 1) / s`):**
   - `ch_layered_power_sharp_ball_bound_diagonal` (`s = q / t ≥ 83`, `|V| ≤ s * s`)
   - `ch_layered_power_sharp_ball_bound_fiveSixths` (`s = q / t ≥ 74`, `6 * (|V| - 1) ≤ 5 * s * s`)
-/

namespace DATG.Targets.CH.UpperHalfPlane

open Finset
open scoped BigOperators Classical
open DATG.Core.Coverage
open DATG.Core.GaloisResidual (ReachInOn outBoundary)
open DATG.Core.LayeredGirth (outDeg wOutDeg wSet totalWeight outLayer)
open DATG.Core.DegeneratePeeling
open DATG.Core.RepairSampling
open DATG.Core.BackwardSeparator
open DATG.Core.LightCycleCharge

/-! ## Section 1: Continuous Real-Weighted Shen Half-Radius, Radius-2, & Trap-Free Diagonal -/

/-- **Continuous Real-Weighted Shen Half-Radius Ball Growth for `CH(q)` (`w v ≥ 1`, Unbounded `w_max`):**
For every nonempty finite `QFree G q` digraph (`q ≥ 1`), real weights `w v ≥ 1`, and real
`0 < δ ≤ ⌊q/2⌋ + 1` with `wOutDeg G w v ≥ δ`, every vertex satisfies `j * δ ≤ w(H_j(o))`
for all `1 ≤ j ≤ ⌈q/2⌉`. -/
theorem ch_realWeighted_shen_halfRadius {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 1 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q / 2 : ℕ) : ℝ) + 1)
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j) :=
  realWeighted_halfRadius_ball_growth G hq hQ hw hδ_pos hδ_le hdeg

/-- **Continuous Real-Weighted Shen Second-Moment Order Theorem for `CH(q)` (`0 < δ ≤ ⌊q/2⌋ + 1`):**
`q * δ + (∑ v, (w v)^2) / W ≤ W`. -/
theorem ch_realWeighted_shen_order_secondMoment {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) {q : ℕ} (hq : 1 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q / 2 : ℕ) : ℝ) + 1)
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w :=
  realWeighted_girth_order_secondMoment G hq hQ hw hδ_pos hδ_le hdeg

/-- **Continuous Real-Weighted Shen Order Corollary for `CH(q)` (`0 < δ ≤ ⌊q/2⌋ + 1`):**
`q * δ + 1 ≤ W`. -/
theorem ch_realWeighted_shen_order_add_one {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 1 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q / 2 : ℕ) : ℝ) + 1)
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + 1 ≤ totalWeight w :=
  realWeighted_girth_order_add_one G hq hQ hw hδ_pos hδ_le hdeg

/-- **Continuous Real-Weighted Radius-2 Ball Growth for `CH(q)` (`q ≥ 2`, `0 < δ ≤ q`):**
Every vertex satisfies `2 * δ ≤ w(H_2(o))` with NO upper bound on `w_max`. -/
theorem ch_realWeighted_radius_two_ball_growth {V : Type*} [Fintype V] (G : Digraph V) {q : ℕ}
    (hq : 2 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    ∀ o : V, 2 * δ ≤ wSet w (puncturedOutBall G o 2) :=
  realWeighted_radius_two_ball_growth G hq hQ hw hδ_pos hδ_le hdeg

/-- **Continuous Real-Weighted Trap-Free Diagonal Lemma for `CH(q)` (`q ≥ 1`, `δ ≤ q`, `0 < v`):**
No nonempty trapped subset `U ⊆ A` with internal out-weight `≥ v` can exist inside a layer `A`
of weight `w(A) < δ + v`. -/
theorem ch_realWeighted_trap_free_diagonal {V : Type*} [Fintype V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ x, (1 : ℝ) ≤ w x)
    {δ v : ℝ} (hδ_le : δ ≤ (q : ℝ)) (hv_pos : 0 < v)
    {A : Finset V} (hA : wSet w A < δ + v)
    (hord : 1 ≤ v → ∀ U : Finset V, U ⊆ A → U.Nonempty →
      (∀ u ∈ U, v ≤ wSet w (G.outN {u} ∩ U)) → (q : ℝ) * v + 1 ≤ wSet w U) :
    ∀ U : Finset V, U ⊆ A → U.Nonempty → ¬ ∀ u ∈ U, v ≤ wSet w (G.outN {u} ∩ U) :=
  realWeighted_trap_free_diagonal G hq hQ hw hδ_le hv_pos hA hord

/-! ## Section 2: Exact Farkas Weighted Prefix-Repair Peeling (`x_y`-Cancellation Law) -/

/-- **Exact Farkas Weighted Prefix-Repair Peeling for `CH(q)` (`x_y`-Cancellation Law):**
Produces a peeling order `e` on `Y` where every `y = e i` satisfies
`1 - b_w - x(Y) / q ≤ x(E_≺(y))` with exact diagonal `x_y` cancellation. -/
theorem ch_exact_farkas_weighted_peeling {V : Type*} [Fintype V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (x : V → ℝ) (Y : Finset V) (hx : ∀ v ∈ Y, 0 ≤ x v) (b_w : ℝ)
    (hscore : ∀ y ∈ Y, (q : ℝ) * (1 - b_w) ≤ x y + (q : ℝ) * wSet x (G.outN {y} ∩ Y))
    (horacle : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      ∃ y ∈ S, x y + (q : ℝ) * wSet x (G.outN {y} ∩ S) ≤ wSet x S) :
    ∃ e : Fin Y.card ≃ {y : V // y ∈ Y},
      ∀ i : Fin Y.card,
        1 - b_w - wSet x Y / (q : ℝ) ≤ wSet x (G.outN {(e i).1} ∩ earlierSet Y e i) :=
  exact_farkas_weighted_peeling G hq x Y hx b_w hscore horacle

/-- **Boundary-Form Exact Farkas Weighted Prefix-Repair Peeling for `CH(q)`:**
Every `y = e i` avoiding `P` satisfies `1 - b_w - x(Y) / q ≤ x(E_≺(y))`. -/
theorem ch_exact_farkas_weighted_peeling_of_boundary {V : Type*} [Fintype V] (G : Digraph V)
    {q : ℕ} (hq : 1 ≤ q) (x : V → ℝ) (hx : ∀ v : V, 0 ≤ x v) (P Y L : Finset V) (b_w : ℝ)
    (hout : ∀ y ∈ Y, G.outN {y} ⊆ P ∪ Y ∪ L) (hb : wSet x L ≤ b_w)
    (hscore : ∀ y ∈ Y, (q : ℝ) ≤ x y + (q : ℝ) * wSet x (G.outN {y}))
    (horacle : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      ∃ y ∈ S, x y + (q : ℝ) * wSet x (G.outN {y} ∩ S) ≤ wSet x S) :
    ∃ e : Fin Y.card ≃ {y : V // y ∈ Y},
      ∀ i : Fin Y.card, Disjoint (G.outN {(e i).1}) P →
        1 - b_w - wSet x Y / (q : ℝ) ≤ wSet x (G.outN {(e i).1} ∩ earlierSet Y e i) :=
  exact_farkas_weighted_peeling_of_boundary G hq x hx P Y L b_w hout hb hscore horacle

/-! ## Section 3: 100%-Table-Free Unweighted `CH(q)` Upper Half-Plane & Unit-Record Trap Handoff -/

/-- **100%-Table-Free Unweighted `CH(q)` `3/4`-Linear Window (`q ≥ 70`, `1 ≤ d`, `4 * d ≤ 3 * q`):**
Pointwise half-radius ball growth `j * d ≤ |H_j(o)|` (`1 ≤ j ≤ ⌈q/2⌉`) and exact `CH(q)` order
`q * d + 1 ≤ |V|`. -/
theorem ch_threeFourths_linear_window {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 70 ≤ q) (hd1 : 1 ≤ d) (h34 : 4 * d ≤ 3 * q) (hQ : DATG.Core.GaloisResidual.QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V :=
  girth_threeFourths_linear_window G hq hd1 h34 hQ hdeg

/-- **100%-Table-Free Unweighted `CH(q)` `5/6`-Linear Window (`q ≥ 74`, `1 ≤ d`, `6 * d ≤ 5 * q`):**
Pointwise half-radius ball growth `j * d ≤ |H_j(o)|` (`1 ≤ j ≤ ⌈q/2⌉`) and exact `CH(q)` order
`q * d + 1 ≤ |V|`. -/
theorem ch_fiveSixths_linear_window {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 74 ≤ q) (hd1 : 1 ≤ d) (h56 : 6 * d ≤ 5 * q) (hQ : DATG.Core.GaloisResidual.QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V :=
  girth_fiveSixths_linear_window G hq hd1 h56 hQ hdeg

/-- **100%-Table-Free Unweighted `CH(q)` `5/6 + 1` Window (`q ≥ 74`, `1 ≤ d`, `6 * d ≤ 5 * q + 6`):**
Pointwise half-radius ball growth and exact `CH(q)` order `q * d + 1 ≤ |V|`. -/
theorem ch_fiveSixths_plus_one_window {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 74 ≤ q) (hd1 : 1 ≤ d) (h56 : 6 * d ≤ 5 * q + 6) (hQ : DATG.Core.GaloisResidual.QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V :=
  girth_fiveSixths_plus_one_window G hq hd1 h56 hQ hdeg

/-- **100%-Table-Free Unweighted `CH(q)` Full Diagonal Window (`q ≥ 83`, `1 ≤ d ≤ q`):**
Pointwise half-radius ball growth `j * d ≤ |H_j(o)|` (`1 ≤ j ≤ ⌈q/2⌉`) and exact `CH(q)` order
`q * d + 1 ≤ |V|`. -/
theorem ch_diagonal_window {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 83 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V :=
  girth_diagonal_window G hq hd1 hdq hQ hdeg

/-- **100%-Table-Free Unweighted `CH(q)` Full Diagonal (`DATG.Targets.CH.QFree` Bridge):**
Convenience instantiation accepting `DATG.Targets.CH.QFree` directly. -/
theorem ch_diagonal_window_of_chQFree {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 83 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q) (hQ : DATG.Targets.CH.QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → j * d ≤ (puncturedOutBall G o j).card) ∧
    q * d + 1 ≤ Fintype.card V :=
  girth_diagonal_window G hq hd1 hdq (DATG.Targets.CH.qFree_iff_core.1 hQ) hdeg

/-- **100%-Table-Free Subdiagonal Unit-Record Ball Window (`q ≥ 89`, `1 ≤ d ≤ q + 3`):**
At any first ball-growth failure `|H_j(o)| < j * d` (`1 ≤ j ≤ ⌈q/2⌉ + 1`) under the inductive
`d - 1` order hypothesis, extracts a strongly-connected unit-record trap `T ⊆ L_{j-1}(o)` with
`∀ u ∈ T, |O_T(u)| ≥ 1`, `|T| ∈ [q + 1, d]`, `∂T = L_j(o)`, and `|∂T| = d - 1`. -/
theorem ch_unit_record_ball_window {V : Type u} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d j : ℕ} (hq : 89 ≤ q) (hd1 : 1 ≤ d) (hd_hi : d ≤ q + 3) (hQ : DATG.Core.GaloisResidual.QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v)
    (hord_D : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : Digraph W),
      DATG.Core.GaloisResidual.QFree H q → (∀ x : W, d - 1 ≤ outDeg H x) → q * (d - 1) + 1 ≤ Fintype.card W)
    (o : V) (hj1 : 1 ≤ j) (hjl : j ≤ (q + 1) / 2 + 1)
    (hj_fail : (puncturedOutBall G o j).card < j * d)
    (hj_prev : ∀ k : ℕ, k < j → k * d ≤ (puncturedOutBall G o k).card) :
    ∃ T : Finset V, T ⊆ outLayer G o (j - 1) ∧ T.Nonempty ∧
      (∀ u ∈ T, 1 ≤ (G.outN {u} ∩ T).card) ∧
      q + 1 ≤ T.card ∧ T.card ≤ d ∧
      outBoundary G T = outLayer G o j ∧ (outBoundary G T).card = d - 1 ∧
      (∀ x ∈ T, ∀ y ∈ T, ∃ k : ℕ, ReachInOn G T k x y) :=
  girth_unit_record_ball_window G hq hd1 hd_hi hQ hdeg hord_D o hj1 hjl hj_fail hj_prev

/-! ## Section 4: 100%-Table-Free Continuous Real-Weighted `CH(q)` Full Diagonal (`w v ≥ 1`, Unbounded `w_max`) -/

/-- **100%-Table-Free Continuous Real-Weighted `CH(q)` `3/4`-Window (`q ≥ 151`, `4 * δ ≤ 3 * q`):**
Unbounded `w_max`, arbitrary real vertex weights `w v ≥ 1` and real `0 < δ`. -/
theorem ch_realWeighted_threeFourths_bound {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 151 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (h34 : 4 * δ ≤ 3 * (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w :=
  realWeighted_threeFourths_girth_bound G hq hQ hw hδ_pos h34 hdeg

/-- **100%-Table-Free Continuous Real-Weighted `CH(q)` `5/6`-Window (`q ≥ 162`, `6 * δ ≤ 5 * q`):**
Unbounded `w_max`, arbitrary real vertex weights `w v ≥ 1` and real `0 < δ`. -/
theorem ch_realWeighted_fiveSixths_bound {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 162 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (h56 : 6 * δ ≤ 5 * (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w :=
  realWeighted_fiveSixths_girth_bound G hq hQ hw hδ_pos h56 hdeg

/-- **100%-Table-Free Continuous Real-Weighted `CH(q)` Full Diagonal (`q ≥ 185`, `0 < δ ≤ q`):**
For EVERY nonempty finite `QFree G q` digraph (`q ≥ 185`), arbitrary real weights `w v ≥ 1`
(NO upper bound on `w_max`!), and arbitrary real `0 < δ ≤ q` with `wOutDeg G w v ≥ δ`:
1. `∀ o, ∀ 1 ≤ j ≤ ⌈q/2⌉, j * δ ≤ w(H_j(o))`, and
2. `q * δ + (∑ v, (w v)^2) / W ≤ W`. -/
theorem ch_realWeighted_diagonal_bound {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 185 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδq : δ ≤ (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 → (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w :=
  realWeighted_diagonal_girth_bound G hq hQ hw hδ_pos hδq hdeg

/-- **Continuous Real-Weighted `CH(q)` Full Diagonal Order Corollary (`q ≥ 185`, `0 < δ ≤ q`):**
`q * δ + 1 ≤ W`. -/
theorem ch_realWeighted_diagonal_order_add_one {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 185 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδq : δ ≤ (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + 1 ≤ totalWeight w :=
  realWeighted_order_add_one_of_secondMoment hw
    (realWeighted_diagonal_girth_bound G hq hQ hw hδ_pos hδq hdeg).2

/-! ## Section 5: Sharp Layered-Power Ball Pullback -/

/-- **Sharp Layered-Power Diagonal Pullback for `CH(q)` (`s = q / t ≥ 83`, `|V| ≤ s * s`):**
Every nonempty finite `QFree G q` digraph with `s = q / t ≥ 83` and `|V| ≤ s * s` has a vertex `v`
whose punctured `t`-step out-ball obeys `|H_t(v)| ≤ (|V| - 1) / s`. -/
theorem ch_layered_power_sharp_ball_bound_diagonal {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) {q t : ℕ} (hQ : DATG.Core.GaloisResidual.QFree G q) (hs : 83 ≤ q / t)
    (hn : Fintype.card V ≤ (q / t) * (q / t)) :
    ∃ v : V, (puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t) :=
  layered_power_sharp_ball_bound_diagonal G hQ hs hn

/-- **Sharp Layered-Power `5/6`-Window Pullback for `CH(q)` (`s = q / t ≥ 74`, `6 (|V| - 1) ≤ 5 s^2`):**
Every nonempty finite `QFree G q` digraph with `s = q / t ≥ 74` and `6 * (|V| - 1) ≤ 5 * s * s`
has a vertex `v` whose punctured `t`-step out-ball obeys `|H_t(v)| ≤ (|V| - 1) / s`. -/
theorem ch_layered_power_sharp_ball_bound_fiveSixths {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) {q t : ℕ} (hQ : DATG.Core.GaloisResidual.QFree G q) (hs : 74 ≤ q / t)
    (hn : 6 * (Fintype.card V - 1) ≤ 5 * (q / t) * (q / t)) :
    ∃ v : V, (puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t) :=
  layered_power_sharp_ball_bound_fiveSixths G hQ hs hn

/-! ## Section 6: Zero-Exception All-`q` Upper Half-Plane, First Subdiagonal, Out-Prime Sharpness, & All-`s` Pullback -/

/-- **Zero-Exception All-`q` Unweighted `CH(q)` Upper Half-Plane (`q ≥ 1`, `1 ≤ d ≤ q`):**
For EVERY `q ≥ 1` and `1 ≤ d ≤ q` (zero finite cases, zero sampling, zero tables), every
nonempty finite `QFree G q` digraph with `∀ v, d ≤ outDeg G v` satisfies
`q * d + 1 ≤ Fintype.card V`. -/
theorem ch_upper_half_plane_all {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q)
    (hQ : DATG.Core.GaloisResidual.QFree G q) (hdeg : ∀ v : V, d ≤ outDeg G v) :
    q * d + 1 ≤ Fintype.card V :=
  girth_diagonal_order_allQ G hq hd hdq hQ hdeg

/-- **Zero-Exception All-`q` Unweighted `CH(q)` First Subdiagonal (`q ≥ 1`, `1 ≤ d ≤ q + 1`):**
Unconditional (zero structural hypothesis, zero finite cases): for EVERY `q ≥ 1` and
`1 ≤ d ≤ q + 1`, every nonempty finite `QFree G q` digraph with `∀ v, d ≤ outDeg G v`
satisfies `q * d + 1 ≤ Fintype.card V`. -/
theorem ch_subdiagonal_all {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q + 1)
    (hQ : DATG.Core.GaloisResidual.QFree G q) (hdeg : ∀ v : V, d ≤ outDeg G v) :
    q * d + 1 ≤ Fintype.card V :=
  girth_subdiagonal_order_allQ G hq hd hdq hQ hdeg

/-- **Zero-Exception All-`q` `CH(q)` Upper Half-Plane (`DATG.Targets.CH.QFree` Bridge):**
Convenience instantiation accepting `DATG.Targets.CH.QFree` directly for all `q ≥ 1`, `1 ≤ d ≤ q`. -/
theorem ch_upper_half_plane_of_chQFree {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) (hdeg : ∀ v : V, d ≤ outDeg G v) :
    q * d + 1 ≤ Fintype.card V :=
  girth_diagonal_order_allQ G hq hd hdq (DATG.Targets.CH.qFree_iff_core.1 hQ) hdeg

/-- **Zero-Exception All-`q` `CH(q)` First Subdiagonal (`DATG.Targets.CH.QFree` Bridge):**
Convenience instantiation accepting `DATG.Targets.CH.QFree` directly for all `q ≥ 1`, `1 ≤ d ≤ q + 1`. -/
theorem ch_subdiagonal_of_chQFree {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q + 1)
    (hQ : DATG.Targets.CH.QFree G q) (hdeg : ∀ v : V, d ≤ outDeg G v) :
    q * d + 1 ≤ Fintype.card V :=
  girth_subdiagonal_order_allQ G hq hd hdq (DATG.Targets.CH.qFree_iff_core.1 hQ) hdeg

/-- **Zero-Exception All-`q` Continuous Real-Weighted `CH(q)` Full Diagonal (`q ≥ 1`, `0 < δ ≤ q`, `w v ≥ 1`):**
For EVERY `q ≥ 1`, real weights `w v ≥ 1` (unbounded `w_max`), and real `0 < δ ≤ q`:
1. `∀ o, ∀ 1 ≤ j ≤ q, δ ≤ 2 * (q - j + 1) → j * δ ≤ w(H_j(o))`, and
2. `q * δ + (∑ v, (w v)^2) / W ≤ W`. -/
theorem ch_realWeighted_diagonal_allQ {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 1 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q)
    {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (hδ_pos : 0 < δ) (hδq : δ ≤ (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w :=
  ⟨realWeighted_diagonal_ball_growth_allQ G hq hQ hw hδ_pos hδq hdeg,
   realWeighted_diagonal_order_secondMoment_allQ G hq hQ hw hδ_pos hδq hdeg⟩

/-- **Zero-Exception All-`q` Out-Prime Continuous Real-Weighted `CH(q)` First Subdiagonal (`q ≥ 1`, `0 < δ ≤ q + 1`):**
Every out-prime `QFree G q` digraph (`q ≥ 1`) with `w v ≥ 1` and `wOutDeg G w v ≥ δ`
(`0 < δ ≤ q + 1`) satisfies BOTH pointwise ball growth and the exact second-moment order bound. -/
theorem ch_realWeighted_subdiagonal_outPrime_allQ {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) {q : ℕ} (hq : 1 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q)
    (hP : IsOutPrime G) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w :=
  realWeighted_subdiagonal_outPrime_allQ G hq hQ hP hw hδ_pos hδ_le hdeg

/-- **Unconditional All-`q` Continuous Real-Weighted `CH(q)` First Subdiagonal Order (`q ≥ 1`, `0 < δ ≤ q + 1`):**
Zero structural hypothesis, unbounded `w_max`: `(q : ℝ) * δ + 1 ≤ totalWeight w`. -/
theorem ch_realWeighted_subdiagonal_order_allQ {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) {q : ℕ} (hq : 1 ≤ q) (hQ : DATG.Core.GaloisResidual.QFree G q)
    {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + 1 ≤ totalWeight w :=
  realWeighted_subdiagonal_order_allQ G hq hQ hw hδ_pos hδ_le hdeg

/-- **Zero-Exception All-`s` Sharp Layered-Power Subdiagonal Pullback (`1 ≤ q / t`, `|V| ≤ s * (s + 1)`):**
For EVERY nonempty finite `QFree G q` digraph with `s = q / t ≥ 1` and `|V| ≤ s * (s + 1)`,
there exists a vertex `v` with `|H_t(v)| ≤ (|V| - 1) / s`. -/
theorem ch_layered_power_sharp_ball_bound_allS {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) {q t : ℕ} (hQ : DATG.Core.GaloisResidual.QFree G q) (hs : 1 ≤ q / t)
    (hn : Fintype.card V ≤ (q / t) * ((q / t) + 1)) :
    ∃ v : V, (puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t) :=
  layered_power_sharp_ball_bound_subdiagonal_allS G hQ hs hn

/-- **Exact Out-Prime Radius-`2` Sharpness Witness (`q ≥ 2`, `q + 1 < δ ≤ q + 2`):**
Witnesses that out-prime radius-`2` ball growth fails immediately past the `δ ≤ q + 1` boundary. -/
theorem ch_outPrime_sharp_radius_two_witness {q : ℕ} (hq : 2 ≤ q) {δ : ℝ}
    (hδ_gt : ((q + 1 : ℕ) : ℝ) < δ) (hδ_le : δ ≤ ((q + 2 : ℕ) : ℝ)) :
    let G := sharpDigraph q hq
    let w := sharpWeight q δ
    DATG.Core.GaloisResidual.QFree G q ∧ IsOutPrime G ∧ (∀ v : SharpVert q, (1 : ℝ) ≤ w v) ∧
      (∀ v : SharpVert q, δ ≤ wOutDeg G w v) ∧
      wSet w (puncturedOutBall G .root 2) < 2 * δ :=
  exists_outPrime_sharp_radius_two_witness hq hδ_gt hδ_le

end DATG.Targets.CH.UpperHalfPlane
