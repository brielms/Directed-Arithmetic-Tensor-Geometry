/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.CH
import DATG.Core.CyclePacking
import DATG.Core.GaloisResidual
import DATG.Core.AdditiveStructure
import DATG.Core.SpectralPerron
import DATG.Core.MatroidIntersection
import DATG.Core.EntropicLLL
import Mathlib.Tactic

/-!
# DATG.Targets.CH.V2Strike — Cross-Engine All-`q` Caccetta–Häggkvist (`CH(q)`) Breakthroughs (DATG v2.0 Core)

Synthesizes the 14-engine `DATG.Core` arsenal (`CyclePacking` × `GaloisResidual` ×
`AdditiveStructure` × `SpectralPerron` × `MatroidIntersection` × `EntropicLLL` × `TracialSOS`)
into unconditional all-`q` `CH(q)` theorems and cross-engine structural obstructions:

1. **20× Sharpened Unrestricted Ai–Yi Price-Variance & All-`q` `CH(q)` (`CyclePacking` × `GaloisResidual`):**
   - `ch_allQ_ai_yi_sharp_bound`: `r ≤ (2 / (q + 1) - (q - 1) / (50 * (q + 1)^2)) * |V|` for all `q ≥ 2`, `r ≥ 1`.
   - `ch_allQ_karp_tropical_price_bound`: Karp tropical potential certificate at rate `2 / (q + 1)`
     combined with the `1/100` non-uniform price-variance theorem.
2. **Self-Bootstrapped 1-Vertex Kernel All-`q` `CH(q)` (`480×` Ai–Yi & Universal `25 q r ≤ 38 |V|`):**
   - `ch_allQ_selfBootstrap_kappa_bound`: explicit `κ(q) = (6q - 19) / (25q) → 6 / 25 = 0.24`
     for all `q ≥ 4`.
   - `ch_allQ_universal_38_25_bound` & `ch_allQ_universal_38_25_real`: unconditional
     `25 * q * r ≤ 38 * |V|` (`r ≤ (38 / (25 * q)) * |V|`) for ALL `q ≥ 2`!
   - `ch_q3_two_fifths` (`5 * r + 3 ≤ 2 * |V|`) & `ch_q3_golden_ratio` (`r ≤ ((3 - √5)/2) * |V|`).
3. **Weighted Hamidoune `κ_{1, w}`-Connectivity & Minimal `SNC(q)` Fragment / Shearer Obstructions
   (`GaloisResidual` × `AdditiveStructure` × `MatroidIntersection` × `EntropicLLL`):**
   - `ch_weighted_kappa_shell_expansion` & `ch_weighted_kappa_connected_allQ`:
     weighted all-`q` shell expansion `w v + w(N^+(v)) + w(N^-(v)) + (q - 2) * κ_{1,w}(G) ≤ w(V)`.
   - `ch_minimal_sncQ_weighted_fragment_obstruction`: every weighted `1`-fragment on a minimal
     weighted `SNC(q)` counterexample obeys `w(reachBall G q F) < w(F) + q * κ_{1,w}(G)`.
   - `ch_polymatroid_shearer_sncQ_obstruction`: combining `reachBallPolymatroid` and
     `EntropicLLL.shearer_intPolymatroid_ineq`, every fractional `k`-cover `(ℱ, α)` of `V` by
     nonempty proper sets on a minimal weighted `SNC(q)` counterexample satisfies
     `k * w(V) + (q - 1) * ∑ α_S w(S) < q * ∑ α_S w(S^+)`.
4. **Spectral Symmetrization & Normal Complex-Disk `CH(q)` Closures (`SpectralPerron` × `TracialSOS`):**
   - `ch_allQ_spectral_symPart_closure`: strongly connected digraphs with
     `λ_max((A + Aᵀ)/2) ≤ (|V| - 1) / q` satisfy exact `q * d + 1 ≤ |V|`.
   - `ch_normal_q2_exact` (`2 * d + 1 ≤ n`), `ch_normal_q3_spectral_bound` (`67 * d ≤ 30 * n`),
     and `ch_normal_q4_spectral_bound` (`57 * d ≤ 20 * n`) via exact full-disk polynomial SOS.
-/

namespace DATG.Targets.CH.V2Strike

open Finset
open scoped BigOperators Classical

/-! ## Section 1: Private Bridge Helpers (`CH.QFree` ↔ `CyclePacking.IsDirectedCycle`) -/

private lemma walk_of_isWalk_append_arc {V : Type*} {D : DATG.Core.Coverage.Digraph V} :
    ∀ {p : List V} (hp : p ≠ []) {x : V},
      DATG.Core.CyclePacking.IsWalk D p → D.adj (p.getLast hp) x →
      DATG.Targets.CH.Walk D p.length (p.head hp) x
  | [], hp, _, _, _ => (hp rfl).elim
  | [_], _, x, _, hadj => DATG.Targets.CH.Walk.cons hadj (DATG.Targets.CH.Walk.nil x)
  | _ :: b :: t, _, x, hw, hadj =>
      DATG.Targets.CH.Walk.cons hw.1 (walk_of_isWalk_append_arc (List.cons_ne_nil b t) hw.2
        (by simpa [List.getLast_cons (List.cons_ne_nil b t)] using hadj))

private lemma girth_ge_succ_of_qFree {V : Type*} {D : DATG.Core.Coverage.Digraph V} {q : ℕ}
    (hQ : DATG.Targets.CH.QFree D q) :
    ∀ c : List V, DATG.Core.CyclePacking.IsDirectedCycle D c → q + 1 ≤ c.length := by
  intro c ⟨hne, _, hw, hclose⟩
  have hclosed := walk_of_isWalk_append_arc hne hw hclose
  have hpos : 1 ≤ c.length := List.length_pos_iff.mpr hne
  by_contra hlt
  exact hQ (c.head hne) c.length hpos (by omega) hclosed

private lemma outDeg_ch_eq_cp {V : Type*} [Fintype V] [DecidableEq V]
    (D : DATG.Core.Coverage.Digraph V) (v : V) :
    DATG.Targets.CH.outDeg D v = DATG.Core.CyclePacking.outDeg D v := by
  unfold DATG.Targets.CH.outDeg DATG.Targets.CH.outN DATG.Core.CyclePacking.outDeg
  congr 1
  ext w
  simp [DATG.Core.Coverage.Digraph.mem_outN]

/-! ## Section 2: `20×` Sharp Ai–Yi (`κ = 1/100`), Karp Tropical Prices, & `480×` Self-Bootstrapped All-`q` `CH(q)` -/

/-- **20× Sharpened Unrestricted Ai–Yi All-`q` `CH(q)` Bound (`κ = 1/100`):**
Every nonempty finite loopless `QFree(q)` digraph (`q ≥ 2`, `δ^+(D) ≥ r ≥ 1`) satisfies
`r ≤ (2 / (q + 1) - (q - 1) / (50 * (q + 1)^2)) * |V|`. -/
theorem ch_allQ_ai_yi_sharp_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {q r : ℕ}
    (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    (r : ℝ) ≤ (2 / ((q : ℝ) + 1) - ((q : ℝ) - 1) / (50 * ((q : ℝ) + 1) ^ 2)) *
      (Fintype.card V : ℝ) :=
  DATG.Core.CyclePacking.girth_outDeg_ai_yi_sharp_bound D r q hr hq
    (fun v => outDeg_ch_eq_cp D v ▸ hdeg v) (girth_ge_succ_of_qFree hQ)

/-- **Karp Tropical-Potential Non-Uniform Price Amplification (`CyclePacking` Karp × `κ = 1/100`):**
If a `QFree(q)` digraph `D` with `δ^+(D) ≥ r ≥ 1` carries a vertex price `z : V → [0, 1]`
certified by a Karp tropical potential `π : V → ℝ` at rate `2 / (q + 1)`
(`π v + 2 / (q + 1) ≤ π u + z u` on every arc `u → v`), then `z` is a feasible cycle price and
automatically satisfies the `20×` sharpened quantitative variance bound
`(1 / 100) * ∑ i, z i * (1 - z i) ≤ (∑ i, z i) - r`. -/
theorem ch_allQ_karp_tropical_price_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {q r : ℕ}
    (hr : 1 ≤ r) (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v)
    {z π : V → ℝ} (hz0 : ∀ v : V, 0 ≤ z v) (hz1 : ∀ v : V, z v ≤ 1)
    (hπ : ∀ u v : V, D.adj u v → π v + 2 / ((q : ℝ) + 1) ≤ π u + z u) :
    (1 / 100 : ℝ) * (∑ i : V, z i * (1 - z i)) ≤ (∑ i : V, z i) - (r : ℝ) := by
  have hcyc_wt : ∀ c : List V, DATG.Core.CyclePacking.cycleWeight (fun u _ => z u) c = (c.map z).sum := by
    intro c
    cases c with
    | nil => simp [DATG.Core.CyclePacking.cycleWeight]
    | cons a t =>
      have hwalk_tail : ∀ (x : V) (l : List V),
          DATG.Core.CyclePacking.walkWeight (fun u _ => z u) (x :: l ++ [a]) = ((x :: l).map z).sum := by
        intro x l
        induction l generalizing x with
        | nil => simp [DATG.Core.CyclePacking.walkWeight]
        | cons b rest ih =>
          simp only [List.cons_append, DATG.Core.CyclePacking.walkWeight, List.map_cons, List.sum_cons]
          have h := ih b
          simp only [List.cons_append, List.map_cons, List.sum_cons] at h
          linarith
      exact hwalk_tail a t
  have hdual := (DATG.Core.CyclePacking.weak_potential_cycle_duality
    (D := D) (w := fun u _ => z u) (π := π) (μ := 2 / ((q : ℝ) + 1)) hπ).1
  have hz_feas : DATG.Core.CyclePacking.IsFeasibleCyclePrice D z := by
    refine ⟨hz0, fun c hc => ?_⟩
    rcases hc with ⟨hne, _, hw, hclose⟩
    have hge := hdual c hne hw hclose
    rw [hcyc_wt c] at hge
    have hlen : ((q : ℝ) + 1) ≤ (c.length : ℝ) := by
      exact_mod_cast girth_ge_succ_of_qFree hQ c ⟨hne, ‹_›, hw, hclose⟩
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have h2_le : (2 : ℝ) ≤ (2 / ((q : ℝ) + 1)) * (c.length : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq1_pos]; linarith
    exact h2_le.trans hge
  exact DATG.Core.CyclePacking.ai_yi_quantitative_price_inequality_sharp D r hr
    (fun v => outDeg_ch_eq_cp D v ▸ hdeg v) hz_feas hz1

/-- **Self-Bootstrapped Explicit `κ(q) = (6q - 19) / (25q)` All-`q` `CH(q)` Bound (`q ≥ 4`, `480×` Ai–Yi):**
Every nonempty finite loopless `QFree(q)` digraph (`q ≥ 4`, `δ^+(D) ≥ r ≥ 1`) satisfies
`r ≤ (2 / (q + 1) - 2 * ((6q - 19) / (25q)) * (q - 1) / (q + 1)^2) * |V|`. -/
theorem ch_allQ_selfBootstrap_kappa_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {q r : ℕ}
    (hq : 4 ≤ q) (hr : 1 ≤ r)
    (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    (r : ℝ) ≤ (2 / ((q : ℝ) + 1) -
      2 * ((6 * (q : ℝ) - 19) / (25 * (q : ℝ))) * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) *
      (Fintype.card V : ℝ) :=
  DATG.Core.CyclePacking.girth_outDeg_selfBootstrap_kappa_bound D r q hr hq
    (fun v => outDeg_ch_eq_cp D v ▸ hdeg v) (girth_ge_succ_of_qFree hQ)

/-- **Universal All-`q` `38 / (25 q)` `CH(q)` Bound (Exact Integer Form, ALL `q ≥ 2`):**
Every nonempty finite loopless `QFree(q)` digraph (`q ≥ 2`) with `δ^+(D) ≥ r` satisfies
`25 * q * r ≤ 38 * |V|`. -/
theorem ch_allQ_universal_38_25_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {q r : ℕ}
    (hq : 2 ≤ q) (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    25 * q * r ≤ 38 * Fintype.card V :=
  DATG.Core.CyclePacking.girth_outDeg_38_25_bound D r q hq
    (fun v => outDeg_ch_eq_cp D v ▸ hdeg v) (girth_ge_succ_of_qFree hQ)

/-- **Universal All-`q` `38 / (25 q)` `CH(q)` Bound (Real Form, ALL `q ≥ 2`):**
`r ≤ (38 / (25 * q)) * |V|` (`1.52 / q` vs. Shen's `2 / (q + 1)` and Ai–Yi's `1.999 / q`). -/
theorem ch_allQ_universal_38_25_real {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {q r : ℕ}
    (hq : 2 ≤ q) (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    (r : ℝ) ≤ (38 / (25 * (q : ℝ))) * (Fintype.card V : ℝ) := by
  have hnat := ch_allQ_universal_38_25_bound hq hQ hdeg
  have hcast : (25 : ℝ) * (q : ℝ) * (r : ℝ) ≤ (38 : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hnat
  have h25q : (0 : ℝ) < 25 * (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h25q]
  linarith only [hcast]

/-- **Elementary `CH(3)` `2/5` Bound (`5 * r + 3 ≤ 2 * |V|`):** -/
theorem ch_q3_two_fifths {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {r : ℕ} (hr : 1 ≤ r)
    (hQ : DATG.Targets.CH.QFree D 3)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    5 * r + 3 ≤ 2 * Fintype.card V :=
  DATG.Core.CyclePacking.c3Free_outDeg_two_fifths D r hr
    (fun v => outDeg_ch_eq_cp D v ▸ hdeg v) (girth_ge_succ_of_qFree hQ)

/-- **Golden-Ratio `CH(3)` Bound (`r ≤ ((3 - √5) / 2) * |V| ≈ 0.38197 |V|`):** -/
theorem ch_q3_golden_ratio {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {r : ℕ}
    (hQ : DATG.Targets.CH.QFree D 3)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    (r : ℝ) ≤ ((3 - Real.sqrt 5) / 2) * (Fintype.card V : ℝ) :=
  DATG.Core.CyclePacking.c3Free_outDeg_golden_ratio D r
    (fun v => outDeg_ch_eq_cp D v ▸ hdeg v) (girth_ge_succ_of_qFree hQ)

/-! ## Section 3: Weighted Hamidoune `κ_{1,w}`, Minimal `SNC(q)` Fragments, & Polymatroid–Shearer Obstructions -/

/-- **Weighted Hamidoune `κ_{1, w}` Shell Expansion Bound (`GaloisResidual` × `AdditiveStructure`):**
For every `QFree G q` (`q ≥ 2`), vertex weight `w : V → ℕ`, and vertex `v` with `d^-(v) ≥ 1`:
`w v + ∑_{y ∈ N^+(v)} w y + ∑_{y ∈ N^-(v)} w y + (q - 2) * κ_{1,w}(G) ≤ ∑_{u ∈ V} w u`. -/
theorem ch_weighted_kappa_shell_expansion {V : Type*} [Fintype V] [DecidableEq V]
    {G : DATG.Core.Coverage.Digraph V} {q : ℕ} (hq : 2 ≤ q)
    (hQ : DATG.Core.GaloisResidual.QFree G q) (w : V → ℕ)
    (v : V) (hin : 1 ≤ (G.inN {v}).card) :
    w v + (∑ y ∈ G.outN {v}, w y) + (∑ y ∈ G.inN {v}, w y) +
        (q - 2) * DATG.Core.AdditiveStructure.weightedKappa G w 1 ≤
      ∑ u : V, w u := by
  have hball_lb : ∀ t : ℕ, t ≤ q - 2 →
      w v + (∑ y ∈ G.outN {v}, w y) + t * DATG.Core.AdditiveStructure.weightedKappa G w 1 ≤
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G (1 + t) {v}, w y := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [add_zero, zero_mul, add_zero, DATG.Core.GaloisResidual.reachBall_one_eq_closedOut,
        DATG.Core.GaloisResidual.closedOut]
      have hv_not : v ∉ G.outN {v} := by
        simp [DATG.Core.Coverage.Digraph.mem_outN, G.loopless v]
      rw [Finset.singleton_union, Finset.sum_insert hv_not]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep_eq : DATG.Core.GaloisResidual.reachBall G (1 + (t + 1)) {v} =
          DATG.Core.GaloisResidual.closedOut G (DATG.Core.GaloisResidual.reachBall G (1 + t) {v}) := by
        rw [show 1 + (t + 1) = (1 + t) + 1 by omega,
          DATG.Core.AdditiveStructure.reachBall_succ_eq_closedOut]
      have hsum_step : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G (1 + (t + 1)) {v}, w y =
          (∑ y ∈ DATG.Core.GaloisResidual.reachBall G (1 + t) {v}, w y) +
            DATG.Core.GaloisResidual.weightedExpansion G w
              (DATG.Core.GaloisResidual.reachBall G (1 + t) {v}) := by
        rw [hstep_eq]
        exact DATG.Core.GaloisResidual.sum_closedOut_eq_add_weightedExpansion G w _
      have hsep : DATG.Core.AdditiveStructure.IsKSeparable G 1
          (DATG.Core.GaloisResidual.reachBall G (1 + t) {v}) := by
        refine ⟨Finset.card_pos.2 ⟨v, DATG.Core.GaloisResidual.mem_reachBall.2
          ⟨v, Finset.mem_singleton_self v, DATG.Core.GaloisResidual.reachLe_refl G _ v⟩⟩, ?_⟩
        have hdisj := DATG.Core.AdditiveStructure.reachBall_disjoint_inN_of_qFree hQ
          (k := 1 + (t + 1)) (by omega) v
        have hsub : G.inN {v} ⊆ DATG.Core.AdditiveStructure.exterior G
            (DATG.Core.GaloisResidual.reachBall G (1 + t) {v}) := by
          intro y hy
          rw [DATG.Core.AdditiveStructure.mem_exterior, ← hstep_eq]
          exact Finset.disjoint_right.1 hdisj hy
        exact hin.trans (Finset.card_le_card hsub)
      have hkap_le := DATG.Core.AdditiveStructure.weightedKappa_le (w := w) hsep
      rw [hsum_step, Nat.succ_mul]
      omega
  have hlast := hball_lb (q - 2) le_rfl
  rw [show 1 + (q - 2) = q - 1 by omega] at hlast
  have hdisj := DATG.Core.AdditiveStructure.reachBall_disjoint_inN_of_qFree hQ
    (k := q - 1) (by omega) v
  have hle : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G (q - 1) {v} ∪ G.inN {v}, w y ≤
      ∑ u : V, w u :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_union hdisj] at hle
  omega

/-- **Weighted `κ_{1, w}`-Connected All-`q` `CH(q)` Closure:**
If `G` is `QFree(q)` (`q ≥ 2`), `w : V → ℕ`, and `v` has `d^-(v) ≥ 1`, `w(N^+(v)) ≥ d`,
`w(N^-(v)) ≥ d`, `κ_{1,w}(G) ≥ d`, then `w v + q * d ≤ ∑ u, w u`. -/
theorem ch_weighted_kappa_connected_allQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : DATG.Core.Coverage.Digraph V} {q d : ℕ} (hq : 2 ≤ q)
    (hQ : DATG.Core.GaloisResidual.QFree G q) (w : V → ℕ) (v : V)
    (hin_ne : 1 ≤ (G.inN {v}).card)
    (hout : d ≤ ∑ y ∈ G.outN {v}, w y) (hin : d ≤ ∑ y ∈ G.inN {v}, w y)
    (hkap : d ≤ DATG.Core.AdditiveStructure.weightedKappa G w 1) :
    w v + q * d ≤ ∑ u : V, w u := by
  have hshell := ch_weighted_kappa_shell_expansion hq hQ w v hin_ne
  have hmul : (q - 2) * d ≤ (q - 2) * DATG.Core.AdditiveStructure.weightedKappa G w 1 :=
    Nat.mul_le_mul_left (q - 2) hkap
  have hqd : q * d = 2 * d + (q - 2) * d := by
    have : q = 2 + (q - 2) := by omega
    conv_lhs => rw [this, add_mul]
  omega

/-- **Minimal Weighted `SNC(q)` Fragment `q`-Step Obstruction (`GaloisResidual` × `AdditiveStructure`):**
On any `(G, w)` satisfying the all-`q` Seacrest weighted shell-contraction property
(`∀ X ≠ ∅, univ, w(reachBall G q X \ closedOut G X) < (q - 1) * w(∂^+ X)`), every weighted
`1`-fragment `F` satisfies `w(reachBall G q F) < w(F) + q * κ_{1,w}(G)`. -/
theorem ch_minimal_sncQ_weighted_fragment_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    {G : DATG.Core.Coverage.Digraph V} {q : ℕ} (hq : 2 ≤ q) (w : V → ℕ)
    (hcontract : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q X \ DATG.Core.GaloisResidual.closedOut G X, w y <
        (q - 1) * DATG.Core.GaloisResidual.weightedExpansion G w X)
    {F : Finset V} (hF : DATG.Core.AdditiveStructure.IsWeightedKFragment G w 1 F) :
    ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q F, w y <
      (∑ y ∈ F, w y) + q * DATG.Core.AdditiveStructure.weightedKappa G w 1 := by
  have hFne : F.Nonempty := Finset.card_pos.mp hF.1.1
  have hFprop : F ≠ Finset.univ := by
    intro huniv
    have hext := hF.1.2
    have hcl_univ : DATG.Core.GaloisResidual.closedOut G Finset.univ = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun v =>
        DATG.Core.GaloisResidual.subset_closedOut G Finset.univ (Finset.mem_univ v)
    have hemp : DATG.Core.AdditiveStructure.exterior G F = ∅ := by
      rw [huniv, DATG.Core.AdditiveStructure.exterior, hcl_univ, Finset.sdiff_self]
    rw [hemp, Finset.card_empty] at hext
    omega
  have hlt := hcontract F hFne hFprop
  have hcl_sub : DATG.Core.GaloisResidual.closedOut G F ⊆
      DATG.Core.GaloisResidual.reachBall G q F := by
    rw [← DATG.Core.GaloisResidual.reachBall_one_eq_closedOut]
    intro y hy
    rcases DATG.Core.GaloisResidual.mem_reachBall.1 hy with ⟨x, hx, m, hm, hwalk⟩
    exact DATG.Core.GaloisResidual.mem_reachBall.2 ⟨x, hx, m, by omega, hwalk⟩
  have hsplit : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q F, w y =
      (∑ y ∈ DATG.Core.GaloisResidual.closedOut G F, w y) +
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q F \ DATG.Core.GaloisResidual.closedOut G F, w y := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hcl_sub]
  have hcl_eq := DATG.Core.GaloisResidual.sum_closedOut_eq_add_weightedExpansion G w F
  have hq_mul : q * DATG.Core.GaloisResidual.weightedExpansion G w F =
      DATG.Core.GaloisResidual.weightedExpansion G w F +
        (q - 1) * DATG.Core.GaloisResidual.weightedExpansion G w F := by
    have : q = 1 + (q - 1) := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  rw [← hF.2]
  omega

/-- **Polymatroid–Shearer Minimal `SNC(q)` Fractional-Cover Obstruction
(`GaloisResidual` × `MatroidIntersection` × `EntropicLLL`):**
On any `(G, w)` obeying Seacrest's all-`q` weighted shell-contraction inequality (`q ≥ 2`),
EVERY fractional `k`-cover `(ℱ, α)` of `V` by nonempty proper vertex subsets (`α ≥ 0`, with
some `S₀ ∈ ℱ` having `0 < α S₀`) MUST satisfy the strict weighted expansion surplus:
`k * w(V) + (q - 1) * ∑_{S ∈ ℱ} α S * w(S) < q * ∑_{S ∈ ℱ} α S * w(S^+)`. -/
theorem ch_polymatroid_shearer_sncQ_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    {G : DATG.Core.Coverage.Digraph V} {q : ℕ} (hq : 2 ≤ q) (w : V → ℕ)
    (hcontract : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q X \ DATG.Core.GaloisResidual.closedOut G X, w y <
        (q - 1) * DATG.Core.GaloisResidual.weightedExpansion G w X)
    (ℱ : Finset (Finset V)) (α : Finset V → ℝ) (k : ℝ)
    (hproper : ∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ)
    (hα_nn : ∀ S ∈ ℱ, 0 ≤ α S)
    (hα_pos : ∃ S₀ ∈ ℱ, 0 < α S₀)
    (hcov : ∀ v : V, k ≤ ∑ S ∈ ℱ, if v ∈ S then α S else 0) :
    k * (∑ v : V, w v : ℝ) + ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y : ℝ)) <
      (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y : ℝ)) := by
  let f := DATG.Core.MatroidIntersection.reachBallPolymatroid G q w
  have hshearer := DATG.Core.EntropicLLL.shearer_intPolymatroid_ineq f ℱ α k hα_nn hcov
  have huniv_ball : DATG.Core.GaloisResidual.reachBall G q Finset.univ = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun v =>
      DATG.Core.GaloisResidual.mem_reachBall.2
        ⟨v, Finset.mem_univ v, DATG.Core.GaloisResidual.reachLe_refl G q v⟩
  have hrank_univ : (f.rank Finset.univ : ℝ) = (∑ v : V, w v : ℝ) := by
    simp [f, DATG.Core.MatroidIntersection.reachBallPolymatroid, huniv_ball]
  rw [hrank_univ] at hshearer
  have hpt_lt : ∀ S ∈ ℱ,
      (f.rank S : ℝ) <
        (q : ℝ) * (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y : ℝ) -
          ((q : ℝ) - 1) * (∑ y ∈ S, w y : ℝ) := by
    intro S hS
    rcases hproper S hS with ⟨hSne, hSprop⟩
    have hlt := hcontract S hSne hSprop
    have hcl_sub : DATG.Core.GaloisResidual.closedOut G S ⊆
        DATG.Core.GaloisResidual.reachBall G q S := by
      rw [← DATG.Core.GaloisResidual.reachBall_one_eq_closedOut]
      intro y hy
      rcases DATG.Core.GaloisResidual.mem_reachBall.1 hy with ⟨x, hx, m, hm, hwalk⟩
      exact DATG.Core.GaloisResidual.mem_reachBall.2 ⟨x, hx, m, by omega, hwalk⟩
    have hsplit : f.rank S =
        (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y) +
          ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \ DATG.Core.GaloisResidual.closedOut G S, w y := by
      change ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S, w y = _
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hcl_sub]
    have hcl_eq := DATG.Core.GaloisResidual.sum_closedOut_eq_add_weightedExpansion G w S
    have hnat : f.rank S + (q - 1) * (∑ y ∈ S, w y) <
        q * (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y) := by
      have hq1 : q * ((∑ y ∈ S, w y) + DATG.Core.GaloisResidual.weightedExpansion G w S) =
          (∑ y ∈ S, w y) + DATG.Core.GaloisResidual.weightedExpansion G w S +
            (q - 1) * (∑ y ∈ S, w y) + (q - 1) * DATG.Core.GaloisResidual.weightedExpansion G w S := by
        have hq_eq : q = 1 + (q - 1) := by omega
        conv_lhs => rw [hq_eq]
        ring
      rw [hsplit, hcl_eq]
      omega
    have hcast : ((f.rank S : ℝ) + ((q - 1 : ℕ) : ℝ) * (∑ y ∈ S, w y : ℝ)) <
        (q : ℝ) * (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y : ℝ) := by
      exact_mod_cast hnat
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hq_sub] at hcast
    linarith only [hcast]
  obtain ⟨S₀, hS₀ℱ, hαS₀⟩ := hα_pos
  have hsum_lt : ∑ S ∈ ℱ, α S * (f.rank S : ℝ) <
      ∑ S ∈ ℱ, α S * ((q : ℝ) * (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y : ℝ) -
        ((q : ℝ) - 1) * (∑ y ∈ S, w y : ℝ)) := by
    refine Finset.sum_lt_sum (fun S hS => mul_le_mul_of_nonneg_left (le_of_lt (hpt_lt S hS)) (hα_nn S hS))
      ⟨S₀, hS₀ℱ, mul_lt_mul_of_pos_left (hpt_lt S₀ hS₀ℱ) hαS₀⟩
  have hrhs_eq : ∑ S ∈ ℱ, α S * ((q : ℝ) * (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y : ℝ) -
      ((q : ℝ) - 1) * (∑ y ∈ S, w y : ℝ)) =
      (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y : ℝ)) -
        ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y : ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun S _ => by ring
  linarith only [hshearer, hsum_lt, hrhs_eq]

/-! ## Section 4: Spectral Symmetrization & Normal Complex-Disk `CH(q)` Closures (`SpectralPerron` × `TracialSOS`) -/

/-- **Spectral Symmetrization All-`q` `CH(q)` Closure (`SpectralPerron` × `TracialSOS`):**
Every strongly connected finite loopless digraph `D` of order `≥ 2` with `δ^+(D) ≥ d` whose
Hermitian symmetrization `symPart(adjMatrix D) = (A + Aᵀ)/2` has top eigenvalue
`λ_max ≤ (|V| - 1) / q` (`q ≥ 1`) satisfies exact `q * d + 1 ≤ |V|`. -/
theorem ch_allQ_spectral_symPart_closure {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {q d : ℕ}
    (hq : 1 ≤ q) (hcard : 2 ≤ Fintype.card V)
    (hsc : D.IsStronglyConnected)
    (hdeg : ∀ v : V, d ≤ DATG.Targets.CH.outDeg D v)
    (hspec : Finset.univ.sup' Finset.univ_nonempty
      (DATG.Core.SpectralPerron.symPart_isHermitian
        (DATG.Core.SpectralPerron.adjMatrix D)).eigenvalues ≤
      ((Fintype.card V : ℝ) - 1) / (q : ℝ)) :
    q * d + 1 ≤ Fintype.card V := by
  have hdeg' : ∀ v : V, d ≤ (D.outN {v}).card := hdeg
  have h1 := DATG.Core.SpectralPerron.min_outDeg_le_perronRoot_adjMatrix D hdeg'
  have hIrr := (DATG.Core.SpectralPerron.isStronglyConnected_iff_isIrreducible_adjMatrix D hcard).1 hsc
  have h2 := DATG.Core.SpectralPerron.perronRoot_le_max_eigenvalue_symPart hIrr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hle : (d : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / (q : ℝ) := h1.trans (h2.trans hspec)
  rw [le_div_iff₀ hq_pos] at hle
  have hcast : (q : ℝ) * (d : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by linarith only [hle]
  exact_mod_cast hcast

/-- **Normal `QFree(2)` Exact Spectral `CH(2)` (`2 * d + 1 ≤ |V|`):**
For any complex spectrum `lam : V → ℂ` with Perron eigenvalue `lam i₀ = d > 0`, trace-free
oriented moments `∑ λ_i = 0`, `∑ λ_i^2 = 0`, and Frobenius identity `∑ ‖λ_i‖^2 = |V| * d`,
exact Cauchy–Schwarz on `V \ {i₀}` forces `2 * d + 1 ≤ |V|`. -/
theorem ch_normal_q2_exact {V : Type*} [Fintype V] [DecidableEq V]
    {lam : V → ℂ} {d : ℝ} (hd : 0 < d) (i₀ : V)
    (hi₀ : lam i₀ = (d : ℂ))
    (hfrob : ∑ i : V, ‖lam i‖ ^ 2 = (Fintype.card V : ℝ) * d)
    (htr1 : ∑ i : V, lam i = 0)
    (htr2 : ∑ i : V, (lam i) ^ 2 = 0) :
    2 * d + 1 ≤ (Fintype.card V : ℝ) := by
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have h1 : Fintype.card V = 1 := by omega
    have htr1' : lam i₀ = 0 := by
      have : ∑ i : V, lam i = lam i₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hemp : (Finset.univ.erase i₀) = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ]; omega
        rw [hemp, Finset.sum_empty, add_zero]
      exact this.symm.trans htr1
    rw [hi₀] at htr1'
    have hd0 : d = 0 := by exact_mod_cast htr1'
    linarith
  have hre1 : ∑ i ∈ Finset.univ.erase i₀, (lam i).re = -d := by
    have hsum : (∑ i : V, lam i).re = 0 := by rw [htr1]; simp
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, Complex.ofReal_re] at hsum
    linarith
  have hre2 : ∑ i ∈ Finset.univ.erase i₀, ((lam i) ^ 2).re = -(d ^ 2) := by
    have hsum : (∑ i : V, (lam i) ^ 2).re = 0 := by rw [htr2]; simp
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at hsum
    have hd2 : ((d : ℂ) ^ 2).re = d ^ 2 := by simp [sq]
    rw [hd2] at hsum; linarith
  have hfrob' : ∑ i ∈ Finset.univ.erase i₀, ‖lam i‖ ^ 2 = (Fintype.card V : ℝ) * d - d ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hd)] at hfrob
    linarith
  have hre2_id : ∀ z : ℂ, (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re]
    ring
  have hsum_re_sq : 2 * (∑ i ∈ Finset.univ.erase i₀, (lam i).re ^ 2) =
      (Fintype.card V : ℝ) * d - 2 * d ^ 2 := by
    have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ.erase i₀) => hre2_id (lam i)
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hfrob'] at hre2
    linarith only [hre2]
  have hcs : (∑ i ∈ Finset.univ.erase i₀, (lam i).re) ^ 2 ≤
      ((Finset.univ.erase i₀).card : ℝ) * ∑ i ∈ Finset.univ.erase i₀, (lam i).re ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i₀) (fun _ => (1 : ℝ)) (fun i => (lam i).re)
    simpa [one_mul, sq] using h
  have hcard_er : ((Finset.univ.erase i₀).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Nat.cast_sub hcard_pos,
      Nat.cast_one]
  rw [hre1, hcard_er] at hcs
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge2
    linarith
  have h2cs : 2 * (-d) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) * (2 * ∑ i ∈ Finset.univ.erase i₀, (lam i).re ^ 2) := by
    linarith only [hcs]
  rw [hsum_re_sq] at h2cs
  have hfac : (Fintype.card V : ℝ) * d * ((Fintype.card V : ℝ) - 1 - 2 * d) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) * d - 2 * d ^ 2) - 2 * (-d) ^ 2 := by ring
  have hprod_nn : 0 ≤ (Fintype.card V : ℝ) * d * ((Fintype.card V : ℝ) - 1 - 2 * d) := by
    linarith only [h2cs, hfac]
  have hnd_pos : 0 < (Fintype.card V : ℝ) * d := mul_pos hn_pos hd
  nlinarith only [hprod_nn, hnd_pos]

/-- **Normal `QFree(3)` Full-Disk Spectral Bound (`67 * d ≤ 30 * |V|`):**
Uses the exact full-disk polynomial SOS
`60 t^3 + 44 t^2 - 45 t + 8 = 60 (t + 1) (t - 3/10)^2 + 20 (t - 9/25)^2 + 1/125 > 0`
on `{z ∈ ℂ : ‖z‖ ≤ d}` to bound every normal `QFree(3)` spectrum with `∑ λ^2 = ∑ λ^3 = 0`
and `∑ ‖λ‖^2 = |V| * d`. -/
theorem ch_normal_q3_spectral_bound {V : Type*} [Fintype V] [DecidableEq V]
    {lam : V → ℂ} {d : ℝ} (hd : 0 < d) (i₀ : V)
    (hi₀ : lam i₀ = (d : ℂ))
    (hdom : ∀ i : V, ‖lam i‖ ≤ d)
    (hfrob : ∑ i : V, ‖lam i‖ ^ 2 = (Fintype.card V : ℝ) * d)
    (htr2 : ∑ i : V, (lam i) ^ 2 = 0)
    (htr3 : ∑ i : V, (lam i) ^ 3 = 0) :
    67 * d ≤ 30 * (Fintype.card V : ℝ) := by
  have hdisk : ∀ z : ℂ, ‖z‖ ≤ d →
      0 ≤ ‖z‖ ^ 2 + (11 / 15 : ℝ) * (z ^ 2).re + (1 / 2 : ℝ) * (z ^ 3).re / d := by
    intro z hz
    let x : ℝ := z.re / d
    let y : ℝ := z.im / d
    have hnorm_sq : ‖z‖ ^ 2 = d ^ 2 * (x ^ 2 + y ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [x, y]; field_simp [ne_of_gt hd]
    have hxy_le : x ^ 2 + y ^ 2 ≤ 1 := by
      have h1 : ‖z‖ ^ 2 ≤ d ^ 2 := by nlinarith only [hz, norm_nonneg z, hd]
      rw [hnorm_sq] at h1
      nlinarith only [h1, sq_pos_of_pos hd]
    have hx_ge : -1 ≤ x := by nlinarith only [hxy_le, sq_nonneg y]
    have hre2 : (z ^ 2).re = d ^ 2 * (x ^ 2 - y ^ 2) := by
      rw [sq, Complex.mul_re]
      dsimp only [x, y]; field_simp [ne_of_gt hd]
    have hre3 : (z ^ 3).re = d ^ 3 * (x ^ 3 - 3 * x * y ^ 2) := by
      have h3 : z ^ 3 = z * (z * z) := by ring
      rw [h3, Complex.mul_re, Complex.mul_re, Complex.mul_im]
      dsimp only [x, y]; field_simp [ne_of_gt hd]; ring
    have hfac : ‖z‖ ^ 2 + (11 / 15 : ℝ) * (z ^ 2).re + (1 / 2 : ℝ) * (z ^ 3).re / d =
        d ^ 2 * ((26 / 15 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x ^ 3 + ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * y ^ 2) := by
      rw [hnorm_sq, hre2, hre3]
      field_simp [ne_of_gt hd]; ring
    rw [hfac]
    refine mul_nonneg (sq_nonneg d) ?_
    by_cases hcoef : 0 ≤ (4 / 15 : ℝ) - (3 / 2 : ℝ) * x
    · have h1 : 0 ≤ ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * y ^ 2 := mul_nonneg hcoef (sq_nonneg y)
      have h2 : 0 ≤ x ^ 2 * ((26 / 15 : ℝ) + (1 / 2 : ℝ) * x) :=
        mul_nonneg (sq_nonneg x) (by linarith only [hx_ge])
      linarith only [h1, h2]
    · push Not at hcoef
      have hy_le : y ^ 2 ≤ 1 - x ^ 2 := by linarith only [hxy_le]
      have hstep : ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * (1 - x ^ 2) ≤
          ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * y ^ 2 := by nlinarith only [hcoef, hy_le]
      have hsos : (26 / 15 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x ^ 3 +
          ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * (1 - x ^ 2) =
          (1 / 30 : ℝ) * (60 * (x + 1) * (x - 3 / 10) ^ 2 + 20 * (x - 9 / 25) ^ 2 + 1 / 125) := by ring
      have hpos : 0 ≤ (1 / 30 : ℝ) * (60 * (x + 1) * (x - 3 / 10) ^ 2 + 20 * (x - 9 / 25) ^ 2 + 1 / 125) := by
        nlinarith only [hx_ge, sq_nonneg (x - 3 / 10), sq_nonneg (x - 9 / 25)]
      linarith only [hstep, hsos, hpos]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
      (‖lam i‖ ^ 2 + (11 / 15 : ℝ) * ((lam i) ^ 2).re + (1 / 2 : ℝ) * ((lam i) ^ 3).re / d) :=
    Finset.sum_nonneg fun i _ => hdisk (lam i) (hdom i)
  have hfrob' : ∑ i ∈ Finset.univ.erase i₀, ‖lam i‖ ^ 2 = (Fintype.card V : ℝ) * d - d ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hd)] at hfrob
    linarith
  have hre2' : ∑ i ∈ Finset.univ.erase i₀, ((lam i) ^ 2).re = -(d ^ 2) := by
    have hsum : (∑ i : V, (lam i) ^ 2).re = 0 := by rw [htr2]; simp
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at hsum
    have hd2 : ((d : ℂ) ^ 2).re = d ^ 2 := by simp [sq]
    rw [hd2] at hsum; linarith
  have hre3' : ∑ i ∈ Finset.univ.erase i₀, ((lam i) ^ 3).re = -(d ^ 3) := by
    have hsum : (∑ i : V, (lam i) ^ 3).re = 0 := by rw [htr3]; simp
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at hsum
    have hd3 : ((d : ℂ) ^ 3).re = d ^ 3 := by
      have : (d : ℂ) ^ 3 = ((d ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hd3] at hsum; linarith
  have hsum_eval : ∑ i ∈ Finset.univ.erase i₀,
      (‖lam i‖ ^ 2 + (11 / 15 : ℝ) * ((lam i) ^ 2).re + (1 / 2 : ℝ) * ((lam i) ^ 3).re / d) =
      (Fintype.card V : ℝ) * d - (67 / 30 : ℝ) * d ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hfrob', hre2', hre3']
    field_simp [ne_of_gt hd]; ring
  rw [hsum_eval] at hsum_nn
  nlinarith only [hsum_nn, hd]

/-- **Normal `QFree(4)` Full-Disk Spectral Bound (`57 * d ≤ 20 * |V|`):**
Uses the exact 1-line full-disk quartic polynomial SOS
`20 R + 20 D + 17 (2 D^2 - R^2) = (1 - R) * 40 x^2 + 34 (D + 5/17 R)^2 + (1/17) R^2 ≥ 0`
on `{z ∈ ℂ : ‖z‖ ≤ d}` to bound every normal `QFree(4)` spectrum with `∑ λ^2 = ∑ λ^4 = 0`
and `∑ ‖λ‖^2 = |V| * d`. -/
theorem ch_normal_q4_spectral_bound {V : Type*} [Fintype V] [DecidableEq V]
    {lam : V → ℂ} {d : ℝ} (hd : 0 < d) (i₀ : V)
    (hi₀ : lam i₀ = (d : ℂ))
    (hdom : ∀ i : V, ‖lam i‖ ≤ d)
    (hfrob : ∑ i : V, ‖lam i‖ ^ 2 = (Fintype.card V : ℝ) * d)
    (htr2 : ∑ i : V, (lam i) ^ 2 = 0)
    (htr4 : ∑ i : V, (lam i) ^ 4 = 0) :
    57 * d ≤ 20 * (Fintype.card V : ℝ) := by
  have hdisk : ∀ z : ℂ, ‖z‖ ≤ d →
      0 ≤ ‖z‖ ^ 2 + (z ^ 2).re + (17 / 20 : ℝ) * (z ^ 4).re / d ^ 2 := by
    intro z hz
    let x : ℝ := z.re / d
    let y : ℝ := z.im / d
    let R : ℝ := x ^ 2 + y ^ 2
    let D : ℝ := x ^ 2 - y ^ 2
    have hnorm_sq : ‖z‖ ^ 2 = d ^ 2 * R := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [R, x, y]; field_simp [ne_of_gt hd]
    have hR_le : R ≤ 1 := by
      have h1 : ‖z‖ ^ 2 ≤ d ^ 2 := by nlinarith only [hz, norm_nonneg z, hd]
      rw [hnorm_sq] at h1
      nlinarith only [h1, sq_pos_of_pos hd]
    have hre2 : (z ^ 2).re = d ^ 2 * D := by
      rw [sq, Complex.mul_re]
      dsimp only [D, x, y]; field_simp [ne_of_gt hd]
    have hre4 : (z ^ 4).re = d ^ 4 * (2 * D ^ 2 - R ^ 2) := by
      have h4 : z ^ 4 = (z * z) * (z * z) := by ring
      rw [h4, Complex.mul_re, Complex.mul_re, Complex.mul_im]
      dsimp only [R, D, x, y]; field_simp [ne_of_gt hd]; ring
    have hfac : ‖z‖ ^ 2 + (z ^ 2).re + (17 / 20 : ℝ) * (z ^ 4).re / d ^ 2 =
        (d ^ 2 / 20) * ((1 - R) * (40 * x ^ 2) + 34 * (D + (5 / 17 : ℝ) * R) ^ 2 +
          (1 / 17 : ℝ) * R ^ 2) := by
      rw [hnorm_sq, hre2, hre4]
      have hRD : R + D = 2 * x ^ 2 := by dsimp only [R, D]; ring
      field_simp [ne_of_gt hd]
      linear_combination 20 * d ^ 2 * (1 - R) * hRD
    rw [hfac]
    have hinner : 0 ≤ (1 - R) * (40 * x ^ 2) + 34 * (D + (5 / 17 : ℝ) * R) ^ 2 + (1 / 17 : ℝ) * R ^ 2 := by
      nlinarith only [hR_le, sq_nonneg x, sq_nonneg (D + (5 / 17 : ℝ) * R), sq_nonneg R]
    exact mul_nonneg (by positivity) hinner
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
      (‖lam i‖ ^ 2 + ((lam i) ^ 2).re + (17 / 20 : ℝ) * ((lam i) ^ 4).re / d ^ 2) :=
    Finset.sum_nonneg fun i _ => hdisk (lam i) (hdom i)
  have hfrob' : ∑ i ∈ Finset.univ.erase i₀, ‖lam i‖ ^ 2 = (Fintype.card V : ℝ) * d - d ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hd)] at hfrob
    linarith
  have hre2' : ∑ i ∈ Finset.univ.erase i₀, ((lam i) ^ 2).re = -(d ^ 2) := by
    have hsum : (∑ i : V, (lam i) ^ 2).re = 0 := by rw [htr2]; simp
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at hsum
    have hd2 : ((d : ℂ) ^ 2).re = d ^ 2 := by simp [sq]
    rw [hd2] at hsum; linarith
  have hre4' : ∑ i ∈ Finset.univ.erase i₀, ((lam i) ^ 4).re = -(d ^ 4) := by
    have hsum : (∑ i : V, (lam i) ^ 4).re = 0 := by rw [htr4]; simp
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at hsum
    have hd4 : ((d : ℂ) ^ 4).re = d ^ 4 := by
      have : (d : ℂ) ^ 4 = ((d ^ 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hd4] at hsum; linarith
  have hsum_eval : ∑ i ∈ Finset.univ.erase i₀,
      (‖lam i‖ ^ 2 + ((lam i) ^ 2).re + (17 / 20 : ℝ) * ((lam i) ^ 4).re / d ^ 2) =
      (Fintype.card V : ℝ) * d - (57 / 20 : ℝ) * d ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hfrob', hre2', hre4']
    field_simp [ne_of_gt hd]; ring
  rw [hsum_eval] at hsum_nn
  nlinarith only [hsum_nn, hd]

end DATG.Targets.CH.V2Strike
