/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.Bridges
import DATG.Targets.ES.IndegreeFive
import DATG.Targets.ES.AsymmetricIndegreeEight
import DATG.Targets.ES.BrooksAndPlanar

/-!
# DATG.Targets.ES.ObligationPruning — Dynamic Obligation-Priced Minimum-QK Pruning & Unconditional `Δ⁻ ≤ 6` Closures

Formalizes Carbon #3 Attack 1 for the Erdős–Székely quasi-kernel conjecture (`ES-QK`), allowing
arbitrary digons and unbounded out-degrees throughout:

1. **Lemma 1.0B (`two_layer_rs_exchange`):**
   Universal two-layer `(R, S)` exchange lemma permitting simultaneous reselections `R ⊆ F` and
   `S ⊆ A`, yielding a valid 2-quasi-kernel `Qnew` and `|U| + |X_drop| ≤ |R| + |S|` whenever
   `|Q| = q₂(D)`.
2. **Theorem 1.1 (`dynamic_obligation_min_qk_pruning`):**
   Dynamic obligation-priced minimum-QK pruning for EVERY `d ≥ 2`:
   `d * E + (d - 1) * τ + σ + u' + (d - 2) * (s' + b'_1) + (d - 1) * a'_X ≤ (d - 1) * y`
   (and `|R' ∩ Z| ≤ (τ - σ) + b'_1 + (d - 1) * (|Dis(R')| - a'_X - s' - b'_1)`), proved via
   antitonicity of `A_act`, `(B₁, B₂, B₃)` partition, inductive `B₃`-peeling, and dual-candidate
   comparison cancelling `(d - 2) * u'`.
3. **Theorem 1.2 (`deltaIn_le_six_asym_le_five_q2_le_half_uncond`,
   `deltaIn_le_eight_asym_le_five_noAsymC3_q2_le_half`,
   `deltaIn_le_nine_asym_le_five_q2_le_half`):**
   - **UNCONDITIONAL** `Δ⁻(D) ≤ 6 ∧ Δ⁻_asym(D) ≤ 5 ⇒ 2 * q₂(D) ≤ |V|` (zero forbidden cycles!),
   - `d = 8, Δ⁻_asym ≤ 5`: relaxes `NoAsymC3C4` to `NoAsymC3Five`,
   - `d = 9, Δ⁻_asym ≤ 5`: proves `2 * q₂(D) ≤ |V|` under `NoAsymC3Five ∧ NoAsymC4Five`.
4. **Theorem 1.3 (`deltaIn_le_six_q2_le_205_346`):**
   **UNCONDITIONAL** `Δ⁻(D) ≤ 6 ⇒ 346 * q₂(D) ≤ 205 * |V|` (`< 3 / 5 * |V|`, zero forbidden
   subgraphs, arbitrary digons), combining Theorem 1.1 (`6 * E ≤ 5 * y`) with the degree-sensitive
   Brooks even-color pairing KP cover on `V₂ ⊔ V₃ ⊔ V₄ ⊔ V₅` and the asymmetric 2-dicoloring KP
   partition on `V₃ ⊔ V₄ ⊔ V₅`.
-/

namespace DATG.Targets.ES.ObligationPruning

open DATG.Core
open DATG.Core.Bridges
open DATG.Targets.ES.IndegreeFive
open DATG.Targets.ES.AsymmetricIndegreeEight
open DATG.Targets.ES.BrooksAndPlanar
open scoped BigOperators Classical

/-! ## Section 1: Lemma 1.0B — Universal Two-Layer `(R, S)` Exchange Lemma -/

section TwoLayerExchange

variable {V : Type*} [Fintype V]

/-- **Lemma 1.0B (Universal Two-Layer `(R, S)` Exchange Lemma):**
Given a 2-quasi-kernel `Q = P ⊔ X` with `I_D(P) = A = I_D(Q)` and `F = V \ B_D(Q)`, any subsets
`R ⊆ F`, `S ⊆ A` with `R ∪ S` independent and any `X_drop ⊆ X ∩ B_D²(R ∪ S)` meeting conditions
(i)–(iii) produce a valid 2-quasi-kernel `Qnew = (P \ U) ∪ X_keep ∪ R ∪ S`; whenever `Q` has
minimum cardinality, `|U| + |X_drop| ≤ |R| + |S|`. -/
theorem two_layer_rs_exchange (D : HoleRotation.Digraph V)
    {Q P : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hPQ : P ⊆ Q) (hPA : D.inNbrsSet P = D.inNbrsSet Q)
    {R S X_drop : Finset V}
    (hRF : R ⊆ Finset.univ \ D.closedIn Q)
    (_hSA : S ⊆ D.inNbrsSet Q)
    (hRS_ind : D.IsIndep (R ∪ S))
    (hX_drop_sub : X_drop ⊆ Q \ P)
    (hX_drop_b2 : X_drop ⊆ D.iterClosedIn 2 (R ∪ S))
    (hS_Dis :
      let A := D.inNbrsSet Q
      let U := P.filter (fun p => ∃ w ∈ R ∪ S, D.adj p w)
      let Dis := A.filter (fun a => ∀ p ∈ P \ U, ¬ D.adj a p)
      S ⊆ Dis)
    (hS_no_X : ∀ a ∈ S, ∀ x ∈ (Q \ P) \ X_drop, ¬ D.adj a x)
    (hX_no_RS : ∀ x ∈ (Q \ P) \ X_drop, ∀ w ∈ R ∪ S, ¬ D.adj x w)
    (hJ_b2 :
      let A := D.inNbrsSet Q
      let F := Finset.univ \ D.closedIn Q
      let X_keep := (Q \ P) \ X_drop
      let U := P.filter (fun p => ∃ w ∈ R ∪ S, D.adj p w)
      let Dis := A.filter (fun a => ∀ p ∈ P \ U, ¬ D.adj a p)
      let A_act := (A \ Dis) ∪ Dis.filter (fun a => ∃ x ∈ X_keep, D.adj a x) ∪ S
      let J := F.filter (fun v => ∀ a ∈ A_act, ¬ D.adj v a)
      J ⊆ D.iterClosedIn 2 (R ∪ S)) :
    let X := Q \ P
    let X_keep := X \ X_drop
    let U := P.filter (fun p => ∃ w ∈ R ∪ S, D.adj p w)
    let Qnew := (P \ U) ∪ X_keep ∪ R ∪ S
    D.IsQuasiKernel 2 Qnew ∧
    ((∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card) →
      U.card + X_drop.card ≤ R.card + S.card) := by
  let A : Finset V := D.inNbrsSet Q
  let F : Finset V := Finset.univ \ D.closedIn Q
  let X : Finset V := Q \ P
  let X_keep : Finset V := X \ X_drop
  let U : Finset V := P.filter (fun p => ∃ w ∈ R ∪ S, D.adj p w)
  let Dis : Finset V := A.filter (fun a => ∀ p ∈ P \ U, ¬ D.adj a p)
  let A_act : Finset V := (A \ Dis) ∪ Dis.filter (fun a => ∃ x ∈ X_keep, D.adj a x) ∪ S
  let J : Finset V := F.filter (fun v => ∀ a ∈ A_act, ¬ D.adj v a)
  let Qnew : Finset V := (P \ U) ∪ X_keep ∪ R ∪ S
  change D.inNbrsSet P = A at hPA
  have hF_no_Q : ∀ v ∈ F, ∀ q ∈ Q, ¬ D.adj v q := fun v hvF q hqQ hvq =>
    (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hpartQ : ∀ z, z ∈ (P \ U) ∪ X_keep → z ∈ Q := fun z hz => by
    rcases Finset.mem_union.mp hz with hP | hX
    · exact hPQ (Finset.mem_sdiff.mp hP).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hX).1).1
  have hQnew_eq : Qnew = ((P \ U) ∪ X_keep) ∪ (R ∪ S) := by
    dsimp only [Qnew]; rw [Finset.union_assoc]
  have hQnew_ind : D.IsIndep Qnew := by
    intro a ha b hb hadj
    rw [hQnew_eq] at ha hb
    rcases Finset.mem_union.mp ha with haQ | haRS <;> rcases Finset.mem_union.mp hb with hbQ | hbRS
    · exact hQ.2.1 a (hpartQ a haQ) b (hpartQ b hbQ) hadj
    · rcases Finset.mem_union.mp haQ with haP | haX
      · exact (Finset.mem_sdiff.mp haP).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haP).1, b, hbRS, hadj⟩)
      · exact hX_no_RS a haX b hbRS hadj
    · rcases Finset.mem_union.mp haRS with haR | haS
      · exact hF_no_Q a (hRF haR) b (hpartQ b hbQ) hadj
      · rcases Finset.mem_union.mp hbQ with hbP | hbX
        · exact (Finset.mem_filter.mp (hS_Dis haS)).2 b hbP hadj
        · exact hS_no_X a haS b hbX hadj
    · exact hRS_ind a haRS b hbRS hadj
  have hQnew_qk : D.IsQuasiKernel 2 Qnew := by
    refine ⟨Finset.subset_univ _, hQnew_ind, fun v _ => ?_⟩
    change v ∈ D.iterClosedIn 2 Qnew
    have hP_sub : P \ U ⊆ Qnew := by rw [hQnew_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hX_sub : X_keep ⊆ Qnew := by rw [hQnew_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hRS_sub : R ∪ S ⊆ Qnew := by rw [hQnew_eq]; exact Finset.subset_union_right
    have hS_sub : S ⊆ Qnew := Finset.subset_union_right.trans hRS_sub
    by_cases hvP : v ∈ P
    · by_cases hvU : v ∈ U
      · rcases (Finset.mem_filter.mp hvU).2 with ⟨w, hwRS, hvw⟩
        have hv1 : v ∈ D.iterClosedIn 1 Qnew := by
          rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, hRS_sub hwRS, hvw⟩
        exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qnew hv1
      · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Qnew
          (by rw [D.iterClosedIn_zero]; exact hP_sub (Finset.mem_sdiff.mpr ⟨hvP, hvU⟩))
    · by_cases hvX : v ∈ X
      · by_cases hvD : v ∈ X_drop
        · exact D.iterClosedIn_mono hRS_sub 2 (hX_drop_b2 hvD)
        · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Qnew
            (by rw [D.iterClosedIn_zero]; exact hX_sub (Finset.mem_sdiff.mpr ⟨hvX, hvD⟩))
      · by_cases hvA : v ∈ A
        · rw [← hPA] at hvA
          rcases (Finset.mem_filter.mp hvA).2 with ⟨p, hpP, hvp⟩
          by_cases hpU : p ∈ U
          · rcases (Finset.mem_filter.mp hpU).2 with ⟨w, hwRS, hpw⟩
            have hp1 : p ∈ D.iterClosedIn 1 Qnew := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, hRS_sub hwRS, hpw⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨p, hp1, hvp⟩
          · have hv1 : v ∈ D.iterClosedIn 1 Qnew := by
              rw [D.iterClosedIn_one, D.mem_closedIn]
              exact Or.inr ⟨p, hP_sub (Finset.mem_sdiff.mpr ⟨hpP, hpU⟩), hvp⟩
            exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qnew hv1
        · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
            rcases D.mem_closedIn.mp hvB with hvQ | ⟨q, hqQ, hvq⟩
            · exact hvX (Finset.mem_sdiff.mpr ⟨hvQ, hvP⟩)
            · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hqQ, hvq⟩⟩)⟩
          by_cases hvJ : v ∈ J
          · exact D.iterClosedIn_mono hRS_sub 2 (hJ_b2 hvJ)
          · have hex_a : ∃ a ∈ A_act, D.adj v a := by
              by_contra hnone; push Not at hnone
              exact hvJ (Finset.mem_filter.mpr ⟨hvF, hnone⟩)
            rcases hex_a with ⟨a, haAct, hva⟩
            rcases Finset.mem_union.mp haAct with ha1 | haS
            · rcases Finset.mem_union.mp ha1 with haNotDis | haAX
              · rcases Finset.mem_sdiff.mp haNotDis with ⟨haA, haND⟩
                have hex_p : ∃ p ∈ P \ U, D.adj a p := by
                  by_contra hnone; push Not at hnone
                  exact haND (Finset.mem_filter.mpr ⟨haA, hnone⟩)
                rcases hex_p with ⟨p, hp, hap⟩
                have ha1' : a ∈ D.iterClosedIn 1 Qnew := by
                  rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p, hP_sub hp, hap⟩
                rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
                exact Or.inr ⟨a, ha1', hva⟩
              · rcases (Finset.mem_filter.mp haAX).2 with ⟨x, hxKeep, hax⟩
                have ha1' : a ∈ D.iterClosedIn 1 Qnew := by
                  rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨x, hX_sub hxKeep, hax⟩
                rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
                exact Or.inr ⟨a, ha1', hva⟩
            · have hv1 : v ∈ D.iterClosedIn 1 Qnew := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨a, hS_sub haS, hva⟩
              exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qnew hv1
  refine ⟨hQnew_qk, fun hQ_min => ?_⟩
  have hmin := hQ_min Qnew hQnew_qk
  have hQnew_card : Qnew.card ≤ (P \ U).card + X_keep.card + R.card + S.card :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  have hQ_split : Q.card = P.card + X.card := by
    have h1 := Finset.card_sdiff_of_subset hPQ
    have h2 := Finset.card_le_card hPQ
    dsimp only [X]; omega
  have hP_sub : (P \ U).card = P.card - U.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ P)
  have hU_le : U.card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ P)
  have hX_sub : X_keep.card = X.card - X_drop.card := Finset.card_sdiff_of_subset hX_drop_sub
  have hXd_le : X_drop.card ≤ X.card := Finset.card_le_card hX_drop_sub
  dsimp only [U] at hP_sub hU_le hQnew_card ⊢
  omega

end TwoLayerExchange

/-! ## Section 2: Theorem 1.1 — Dynamic Obligation-Priced Minimum-QK Pruning Engine (All `d ≥ 2`) -/

section DynamicObligationPruning

variable {V : Type*} [Fintype V]

/-- Every vertex in `D.iterClosedIn 2 S` is witnessed within 2 steps by a single element `r ∈ S`. -/
private lemma exists_singleton_of_mem_iterClosedIn_two (D : HoleRotation.Digraph V)
    (S : Finset V) {j : V} (hj : j ∈ D.iterClosedIn 2 S) :
    ∃ r ∈ S, j ∈ D.iterClosedIn 2 {r} := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hj
  rcases hj with hj1 | ⟨w, hw1, hjw⟩
  · rcases D.mem_closedIn.mp hj1 with hjS | ⟨r, hrS, hjr⟩
    · refine ⟨j, hjS, D.iterClosedIn_mono_step (Nat.zero_le 2) {j} ?_⟩
      rw [D.iterClosedIn_zero]; exact Finset.mem_singleton_self j
    · refine ⟨r, hrS, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) {r} ?_⟩
      rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨r, Finset.mem_singleton_self r, hjr⟩
  · rcases D.mem_closedIn.mp hw1 with hwS | ⟨r, hrS, hwr⟩
    · refine ⟨w, hwS, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) {w} ?_⟩
      rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, Finset.mem_singleton_self w, hjw⟩
    · refine ⟨r, hrS, ?_⟩
      have hw1' : w ∈ D.iterClosedIn 1 {r} := by
        rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨r, Finset.mem_singleton_self r, hwr⟩
      rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
      exact Or.inr ⟨w, hw1', hjw⟩

/-- Core dynamic obligation-priced pruning lemma from a minimum-QK decomposition `(Q, P, priv, ex)`. -/
theorem dynamic_obligation_pruning_from_decomp (D : HoleRotation.Digraph V) {d : ℕ} (hd : 2 ≤ d)
    (hΔ : ∀ v : V, D.inDeg v ≤ d)
    {Q P : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card)
    (hPQ : P ⊆ Q) (hPA : D.inNbrsSet P = D.inNbrsSet Q)
    {priv : V → V} (hpriv_inj : Set.InjOn priv P)
    (hpriv_spec : ∀ p ∈ P, priv p ∈ D.inNbrsSet Q ∧ D.adj (priv p) p)
    {ex : V → V}
    (hex : ∀ x ∈ Q \ P, D.adj x (ex x) ∧ ex x ∈ Finset.univ \ D.closedIn Q)
    {R₀ : Finset V} (hR₀ : D.IsQuasiKernelOn (Finset.univ \ D.closedIn Q) 2 R₀) :
    let A := D.inNbrsSet Q
    let F := Finset.univ \ D.closedIn Q
    let X := Q \ P
    let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
    let T := F.filter (fun v => 0 < w v)
    let Z := F \ T
    let δ := A.card - P.card
    let y := Z.card + δ
    let D₀ := T ∩ D.closedInOn F R₀
    let E := ∑ v ∈ D₀, (w v - 1)
    let τ := (T ∩ D.inNbrsOnSet F R₀).card
    let σ := (T ∩ D.inNbrsOnSet F (R₀ ∩ T)).card
    ∃ R' : Finset V,
      let Xsurv := X \ D.iterClosedIn 2 R'
      let U := P.filter (fun p => ∃ r ∈ R', D.adj p r)
      let Dis := A.filter (fun a => ∀ p ∈ P \ U, ¬ D.adj a p)
      let AX := Dis.filter (fun a => ∃ x ∈ Xsurv, D.adj a x)
      let S := Dis.filter (fun a =>
        (∀ z : V, D.adj z a → z ∈ F) ∧
        (∀ r ∈ R', ¬ D.adj r a) ∧
        (∀ r ∈ R', ¬ D.adj a r) ∧
        (∀ x ∈ Xsurv, ¬ D.adj a x))
      let Aact := (A \ Dis) ∪ AX ∪ S
      let JS := F.filter (fun v => ∀ a ∈ Aact, ¬ D.adj v a)
      let B₁ := (Dis \ (AX ∪ S)).filter (fun a => ∃ r ∈ R', D.adj a r)
      let u' := U.card
      let a'_X := AX.card
      let s' := S.card
      let b'_1 := B₁.card
      R' ⊆ R₀ ∧
      R₀ ∩ T ⊆ R' ∧
      D₀ ⊆ D.closedInOn F R' ∧
      JS ⊆ D.iterClosedIn 2 R' ∧
      (R' ∩ Z).card ≤ (τ - σ) + b'_1 + (d - 1) * (Dis.card - a'_X - s' - b'_1) ∧
      d * E + (d - 1) * τ + σ + u' + (d - 2) * (s' + b'_1) + (d - 1) * a'_X ≤ (d - 1) * y := by
  intro A F X w T Z δ y D₀ E τ σ
  rcases hR₀ with ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  change D.inNbrsSet P = A at hPA
  have hdisj_FQ : Disjoint F Q := Finset.disjoint_left.mpr fun v hvF hvQ =>
    (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inl hvQ))
  have hdisj_FA : Disjoint F A := Finset.disjoint_left.mpr fun v hvF hvA => by
    rcases (Finset.mem_filter.mp hvA).2 with ⟨q, hqQ, hvq⟩
    exact (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hF_no_Q : ∀ v ∈ F, ∀ q ∈ Q, ¬ D.adj v q := fun v hvF q hqQ hvq =>
    (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hF_exit_A : ∀ v ∈ F, ∃ a ∈ A, D.adj v a := by
    intro v hvF
    have hvNotB : v ∉ D.closedIn Q := (Finset.mem_sdiff.mp hvF).2
    have hv2 : v ∈ D.iterClosedIn 2 Q := hQ.2.2 (Finset.mem_univ v)
    rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hv2
    rcases hv2 with hv1 | ⟨u, hu1, hvu⟩
    · exact False.elim (hvNotB hv1)
    · rcases D.mem_closedIn.mp hu1 with huQ | ⟨q, hqQ, huq⟩
      · exact False.elim (hF_no_Q v hvF u huQ hvu)
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩, hvu⟩
  have hP_le_A : P.card ≤ A.card := by
    have hsub : P.image priv ⊆ A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hpP, rfl⟩; exact (hpriv_spec p hpP).1
    rw [← Finset.card_image_of_injOn hpriv_inj]
    exact Finset.card_le_card hsub
  let I_R₀ : Finset V := T ∩ D.inNbrsOnSet F R₀
  let I_R₀T : Finset V := T ∩ D.inNbrsOnSet F (R₀ ∩ T)
  have hD₀_split : D₀ = (R₀ ∩ T) ∪ I_R₀ := by
    ext v
    simp only [D₀, I_R₀, Finset.mem_inter, Finset.mem_union, D.mem_closedInOn,
      HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
    constructor
    · rintro ⟨hvT, hvF, hvR | hexR⟩
      · exact Or.inl ⟨hvR, hvT⟩
      · exact Or.inr ⟨hvT, hvF, hexR⟩
    · rintro (⟨hvR, hvT⟩ | ⟨hvT, hvF, hexR⟩)
      · exact ⟨hvT, hR₀_F hvR, Or.inl hvR⟩
      · exact ⟨hvT, hvF, Or.inr hexR⟩
  have hdisj_R₀T_I : Disjoint (R₀ ∩ T) I_R₀ := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).2).2 with ⟨r, hrR₀, hvr⟩
    exact hR₀_ind v (Finset.mem_inter.mp hv1).1 r hrR₀ hvr
  have hsum_w_D₀ : ∑ v ∈ D₀, w v = E + τ + (R₀ ∩ T).card := by
    have h1 : ∑ v ∈ D₀, (w v - 1) + D₀.card = ∑ v ∈ D₀, w v := by
      have hsum1 : ∑ v ∈ D₀, (w v - 1) + ∑ _v ∈ D₀, 1 = ∑ v ∈ D₀, w v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hw1 : 1 ≤ w v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
        omega
      simpa using hsum1
    have hD₀_card : D₀.card = (R₀ ∩ T).card + τ := by
      rw [hD₀_split, Finset.card_union_of_disjoint hdisj_R₀T_I]
    dsimp only [E, τ] at h1 hD₀_card ⊢; omega
  have hI_sub : I_R₀T ⊆ I_R₀ := fun u hu => by
    rcases Finset.mem_inter.mp hu with ⟨huT, huIn⟩
    rcases (Finset.mem_filter.mp huIn).2 with ⟨r, hr, hur⟩
    exact Finset.mem_inter.mpr ⟨huT, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp huIn).1, r, (Finset.mem_inter.mp hr).1, hur⟩⟩
  have hσ_le_τ : σ ≤ τ := Finset.card_le_card hI_sub
  -- Dynamic set operators parameterized by `R`
  let Xsurv (R : Finset V) : Finset V := X \ D.iterClosedIn 2 R
  let U (R : Finset V) : Finset V := P.filter (fun p => ∃ r ∈ R, D.adj p r)
  let Dis (R : Finset V) : Finset V := A.filter (fun a => ∀ p ∈ P \ U R, ¬ D.adj a p)
  let AX (R : Finset V) : Finset V := (Dis R).filter (fun a => ∃ x ∈ Xsurv R, D.adj a x)
  let S (R : Finset V) : Finset V := (Dis R).filter (fun a =>
    (∀ z : V, D.adj z a → z ∈ F) ∧
    (∀ r ∈ R, ¬ D.adj r a) ∧
    (∀ r ∈ R, ¬ D.adj a r) ∧
    (∀ x ∈ Xsurv R, ¬ D.adj a x))
  let Aact (R : Finset V) : Finset V := (A \ Dis R) ∪ AX R ∪ S R
  let JS (R : Finset V) : Finset V := F.filter (fun v => ∀ a ∈ Aact R, ¬ D.adj v a)
  -- Step 1: Exact Antitonicity of `Aact` and Monotonicity of `JS`
  have hU_mono : ∀ {R₁ R₂ : Finset V}, R₁ ⊆ R₂ → U R₁ ⊆ U R₂ := fun h12 p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpP, r, hr1, hpr⟩
    exact Finset.mem_filter.mpr ⟨hpP, r, h12 hr1, hpr⟩
  have hDis_mono : ∀ {R₁ R₂ : Finset V}, R₁ ⊆ R₂ → Dis R₁ ⊆ Dis R₂ := fun h12 a ha => by
    rcases Finset.mem_filter.mp ha with ⟨haA, hno⟩
    refine Finset.mem_filter.mpr ⟨haA, fun p hp => hno p ?_⟩
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, fun hpU1 => (Finset.mem_sdiff.mp hp).2 (hU_mono h12 hpU1)⟩
  have hXsurv_anti : ∀ {R₁ R₂ : Finset V}, R₁ ⊆ R₂ → Xsurv R₂ ⊆ Xsurv R₁ := fun h12 x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun h1 => (Finset.mem_sdiff.mp hx).2 (D.iterClosedIn_mono h12 2 h1)⟩
  have hAact_sub_A : ∀ R : Finset V, Aact R ⊆ A := fun R =>
    Finset.union_subset
      (Finset.union_subset Finset.sdiff_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ A)))
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ A))
  have hAact_anti : ∀ {R₁ R₂ : Finset V}, R₁ ⊆ R₂ → Aact R₂ ⊆ Aact R₁ := by
    intro R₁ R₂ h12 a ha2
    have haA : a ∈ A := hAact_sub_A R₂ ha2
    by_cases haDis1 : a ∈ Dis R₁
    · have haDis2 : a ∈ Dis R₂ := hDis_mono h12 haDis1
      rcases Finset.mem_union.mp ha2 with h1 | haS2
      · rcases Finset.mem_union.mp h1 with hND2 | haAX2
        · exact False.elim ((Finset.mem_sdiff.mp hND2).2 haDis2)
        · rcases (Finset.mem_filter.mp haAX2).2 with ⟨x, hx2, hax⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨haDis1, x, hXsurv_anti h12 hx2, hax⟩))
      · rcases (Finset.mem_filter.mp haS2).2 with ⟨hinF, hnoR2in, hnoR2out, _⟩
        by_cases hexX1 : ∃ x ∈ Xsurv R₁, D.adj a x
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨haDis1, hexX1⟩))
        · push Not at hexX1
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨haDis1, hinF, fun r hr1 => hnoR2in r (h12 hr1), fun r hr1 => hnoR2out r (h12 hr1), hexX1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haA, haDis1⟩))
  have hJS_mono : ∀ {R₁ R₂ : Finset V}, R₁ ⊆ R₂ → JS R₁ ⊆ JS R₂ := fun h12 v hv =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, fun a ha => (Finset.mem_filter.mp hv).2 a (hAact_anti h12 ha)⟩
  -- Step 2: Minimum-cardinality candidate `R'` and `(B₁, B₂, B₃)` partition
  let Qual (R : Finset V) : Prop :=
    R₀ ∩ T ⊆ R ∧ D₀ ⊆ D.closedInOn F R ∧ JS R ⊆ D.iterClosedIn 2 R
  let cands : Finset (Finset V) := R₀.powerset.filter Qual
  have hR₀_qual : R₀ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.inter_subset_left, Finset.inter_subset_right,
      fun v hv => D.iterClosedInOn_mono (Finset.subset_univ F) Finset.Subset.rfl 2
        (hR₀_abs (Finset.mem_filter.mp hv).1)⟩
  obtain ⟨R', hR'_mem, hR'_min⟩ := Finset.exists_min_image cands Finset.card ⟨R₀, hR₀_qual⟩
  have hR'R₀ : R' ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hR'_mem).1
  rcases (Finset.mem_filter.mp hR'_mem).2 with ⟨hR₀T_sub, hD₀_R', hJS_R'⟩
  have hR'F : R' ⊆ F := hR'R₀.trans hR₀_F
  let Rem : Finset V := Dis R' \ (AX R' ∪ S R')
  let B₁ : Finset V := Rem.filter (fun a => ∃ r ∈ R', D.adj a r)
  let B₂ : Finset V := Rem.filter (fun a => (∀ r ∈ R', ¬ D.adj a r) ∧ ¬ (∀ z : V, D.adj z a → z ∈ F))
  let B₃ : Finset V := Rem.filter (fun a => (∀ r ∈ R', ¬ D.adj a r) ∧ (∀ z : V, D.adj z a → z ∈ F))
  have hAX_S_disj : Disjoint (AX R') (S R') := Finset.disjoint_left.mpr fun a h1 h2 => by
    rcases (Finset.mem_filter.mp h1).2 with ⟨x, hx, hax⟩
    exact (Finset.mem_filter.mp h2).2.2.2.2 x hx hax
  have hAXS_sub_Dis : AX R' ∪ S R' ⊆ Dis R' :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hB123_union : B₁ ∪ B₂ ∪ B₃ = Rem := by
    ext a; simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro ha
      by_cases h1 : ∃ r ∈ R', D.adj a r
      · exact Or.inl (Or.inl ⟨ha, h1⟩)
      · push Not at h1
        by_cases h2 : ∀ z : V, D.adj z a → z ∈ F
        · exact Or.inr ⟨ha, h1, h2⟩
        · exact Or.inl (Or.inr ⟨ha, h1, h2⟩)
  have hdisj_B12 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun a h1 h2 => by
    rcases (Finset.mem_filter.mp h1).2 with ⟨r, hr, har⟩
    exact (Finset.mem_filter.mp h2).2.1 r hr har
  have hdisj_B12_3 : Disjoint (B₁ ∪ B₂) B₃ := Finset.disjoint_left.mpr fun a h1 h3 => by
    rcases Finset.mem_union.mp h1 with hB1 | hB2
    · rcases (Finset.mem_filter.mp hB1).2 with ⟨r, hr, har⟩
      exact (Finset.mem_filter.mp h3).2.1 r hr har
    · exact (Finset.mem_filter.mp hB2).2.2 (Finset.mem_filter.mp h3).2.2
  have hRem_card : Rem.card = (Dis R').card - (AX R').card - (S R').card := by
    rw [Finset.card_sdiff_of_subset hAXS_sub_Dis, Finset.card_union_of_disjoint hAX_S_disj]; omega
  have hB_card_sum : B₁.card + B₂.card + B₃.card = Rem.card := by
    rw [← hB123_union, Finset.card_union_of_disjoint hdisj_B12_3, Finset.card_union_of_disjoint hdisj_B12]
  have hB₂_deg : ∀ a ∈ B₂, D.inDegOn F a ≤ d - 1 := by
    intro a ha
    have hnotF : ¬ (∀ z : V, D.adj z a → z ∈ F) := (Finset.mem_filter.mp ha).2.2
    push Not at hnotF
    rcases hnotF with ⟨z, hza, hzNotF⟩
    have hsub : insert z (D.inNbrsOn F a) ⊆ D.inNbrs a := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huF
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, hza⟩
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huF).2⟩
    have hz_not : z ∉ D.inNbrsOn F a := fun h => hzNotF (D.mem_inNbrsOn.mp h).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hz_not] at hle
    have hΔa := hΔ a
    unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn at hΔa
    unfold HoleRotation.Digraph.inDegOn
    unfold HoleRotation.Digraph.inNbrs at hle; omega
  have hB₃_hit : ∀ a ∈ B₃, ∃ r ∈ R', D.adj r a := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haRem, hnoOut, hinF⟩
    rcases Finset.mem_sdiff.mp haRem with ⟨haDis, haNotAXS⟩
    have haNotAX : a ∉ AX R' := fun h => haNotAXS (Finset.mem_union_left _ h)
    have haNotS : a ∉ S R' := fun h => haNotAXS (Finset.mem_union_right _ h)
    have hnoX : ∀ x ∈ Xsurv R', ¬ D.adj a x := fun x hx hax =>
      haNotAX (Finset.mem_filter.mpr ⟨haDis, x, hx, hax⟩)
    by_contra hnoIn; push Not at hnoIn
    exact haNotS (Finset.mem_filter.mpr ⟨haDis, hinF, hnoIn, hnoOut, hnoX⟩)
  have hJS_sub_Rem : JS R' ⊆ Rem.biUnion (fun a => D.inNbrsOn F a) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvF, hnoAct⟩
    obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
    have haDis : a ∈ Dis R' := by
      by_contra hnot
      exact hnoAct a (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haA, hnot⟩))) hva
    have haNotAX : a ∉ AX R' := fun h =>
      hnoAct a (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hva
    have haNotS : a ∉ S R' := fun h => hnoAct a (Finset.mem_union_right _ h) hva
    have haRem : a ∈ Rem := Finset.mem_sdiff.mpr ⟨haDis, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact haNotAX h1
      · exact haNotS h2⟩
    exact Finset.mem_biUnion.mpr ⟨a, haRem, D.mem_inNbrsOn.mpr ⟨hvF, hva⟩⟩
  -- Step 3: Witnesses `Z₁`, `W₁`, `f₂`, `W₂`, `P₀` and Inductive `B₃`-Peeling
  let S₁ : Finset V := I_R₀ \ I_R₀T
  have hS₁_card : S₁.card = τ - σ := Finset.card_sdiff_of_subset hI_sub
  have hex_z1 : ∀ v ∈ S₁, ∃ r ∈ R' ∩ Z, D.adj v r := by
    intro v hvS₁
    rcases Finset.mem_sdiff.mp hvS₁ with ⟨hvI, hvNotIT⟩
    have hvD₀ : v ∈ D₀ := by rw [hD₀_split]; exact Finset.mem_union_right _ hvI
    rcases (D.mem_closedInOn.mp (hD₀_R' hvD₀)).2 with hvR' | ⟨r, hrR', hvr⟩
    · exact False.elim (Finset.disjoint_left.mp hdisj_R₀T_I
        (Finset.mem_inter.mpr ⟨hR'R₀ hvR', (Finset.mem_inter.mp hvI).1⟩) hvI)
    · have hrNotT : r ∉ T := fun hrT => hvNotIT
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvI).1,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).2).1,
            ⟨r, Finset.mem_inter.mpr ⟨hR'R₀ hrR', hrT⟩, hvr⟩⟩⟩)
      exact ⟨r, Finset.mem_inter.mpr ⟨hrR', Finset.mem_sdiff.mpr ⟨hR'F hrR', hrNotT⟩⟩, hvr⟩
  let f₁ : V → V := fun v => if hv : v ∈ S₁ then (hex_z1 v hv).choose else v
  let Z₁ : Finset V := S₁.image f₁
  have hZ₁_sub : Z₁ ⊆ R' ∩ Z := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hvS₁, rfl⟩
    simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_z1 v hvS₁).choose_spec.1
  have hD₀_cov_base : D₀ ⊆ D.closedInOn F ((R₀ ∩ T) ∪ Z₁) := by
    intro v hvD₀
    rw [hD₀_split] at hvD₀
    rcases Finset.mem_union.mp hvD₀ with hvRT | hvI
    · exact D.mem_closedInOn.mpr ⟨hR₀_F (Finset.mem_inter.mp hvRT).1, Or.inl (Finset.mem_union_left Z₁ hvRT)⟩
    · by_cases hvIT : v ∈ I_R₀T
      · rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvIT).2).2 with ⟨r, hrRT, hvr⟩
        exact D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).1).1,
          Or.inr ⟨r, Finset.mem_union_left Z₁ hrRT, hvr⟩⟩
      · have hvS₁ : v ∈ S₁ := Finset.mem_sdiff.mpr ⟨hvI, hvIT⟩
        have hadj : D.adj v (f₁ v) := by
          simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_z1 v hvS₁).choose_spec.2
        exact D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).1).1,
          Or.inr ⟨f₁ v, Finset.mem_union_right _ (Finset.mem_image_of_mem f₁ hvS₁), hadj⟩⟩
  let rB₁ : V → V := fun a => if ha : a ∈ B₁ then (Finset.mem_filter.mp ha).2.choose else a
  let W₁ : Finset V := B₁.image rB₁
  have hW₁_sub : W₁ ⊆ R' := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    simp only [rB₁, ha, ↓reduceDIte]; exact (Finset.mem_filter.mp ha).2.choose_spec.1
  have hB₁_cov : B₁.biUnion (fun a => D.inNbrsOn F a) ⊆ D.iterClosedIn 2 W₁ := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨a, haB1, hva⟩
    have hrW1 : rB₁ a ∈ W₁ := Finset.mem_image_of_mem rB₁ haB1
    have har : D.adj a (rB₁ a) := by
      simp only [rB₁, haB1, ↓reduceDIte]; exact (Finset.mem_filter.mp haB1).2.choose_spec.2
    have ha1 : a ∈ D.iterClosedIn 1 W₁ := by
      rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨rB₁ a, hrW1, har⟩
    rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
    exact Or.inr ⟨a, ha1, (D.mem_inNbrsOn.mp hva).2⟩
  let Base : Finset V := (R₀ ∩ T) ∪ Z₁ ∪ W₁
  have hBase_sub : Base ⊆ R' :=
    Finset.union_subset (Finset.union_subset hR₀T_sub (hZ₁_sub.trans Finset.inter_subset_left)) hW₁_sub
  let Jrem : Finset V := JS R' \ B₁.biUnion (fun a => D.inNbrsOn F a)
  let f₂ : V → V := fun j =>
    if h1 : j ∈ D.iterClosedIn 2 Base then (exists_singleton_of_mem_iterClosedIn_two D Base h1).choose
    else if _ : j ∈ R' then j
    else if h3 : j ∈ JS R' then (exists_singleton_of_mem_iterClosedIn_two D R' (hJS_R' h3)).choose
    else j
  have hf₂_spec : ∀ j ∈ JS R', f₂ j ∈ R' ∧ j ∈ D.iterClosedIn 2 {f₂ j} := by
    intro j hj
    dsimp only [f₂]
    split_ifs with h1 h2
    · have hs := (exists_singleton_of_mem_iterClosedIn_two D Base h1).choose_spec
      exact ⟨hBase_sub hs.1, hs.2⟩
    · refine ⟨h2, D.iterClosedIn_mono_step (Nat.zero_le 2) {j} ?_⟩
      rw [D.iterClosedIn_zero]; exact Finset.mem_singleton_self j
    · exact (exists_singleton_of_mem_iterClosedIn_two D R' (hJS_R' hj)).choose_spec
  have hf₂_on_R' : ∀ z ∈ R', f₂ z ∈ insert z Base := by
    intro z hz
    dsimp only [f₂]
    split_ifs with h1
    · exact Finset.mem_insert_of_mem (exists_singleton_of_mem_iterClosedIn_two D Base h1).choose_spec.1
    · exact Finset.mem_insert_self z Base
  let J₂ : Finset V := Jrem ∩ B₂.biUnion (fun a => D.inNbrsOn F a)
  let W₂ : Finset V := J₂.image f₂
  have hW₂_sub : W₂ ⊆ R' := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact (hf₂_spec j (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).1).1).1
  have hW₂_card : W₂.card ≤ (d - 1) * B₂.card := by
    calc W₂.card ≤ J₂.card := Finset.card_image_le
      _ ≤ (B₂.biUnion (fun a => D.inNbrsOn F a)).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ ∑ a ∈ B₂, D.inDegOn F a := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ B₂, (d - 1) := Finset.sum_le_sum hB₂_deg
      _ = (d - 1) * B₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let P₀ : Finset V := Base ∪ W₂
  have hP₀_sub : P₀ ⊆ R' := Finset.union_subset hBase_sub hW₂_sub
  have hP₀Z_card : (P₀ ∩ Z).card ≤ (τ - σ) + B₁.card + (d - 1) * B₂.card := by
    have hsub : P₀ ∩ Z ⊆ Z₁ ∪ W₁ ∪ W₂ := fun r hr => by
      rcases Finset.mem_inter.mp hr with ⟨hrP, hrZ⟩
      rcases Finset.mem_union.mp hrP with hB | hW2
      · rcases Finset.mem_union.mp hB with h1 | hW1
        · rcases Finset.mem_union.mp h1 with hRT | hZ1
          · exact False.elim ((Finset.mem_sdiff.mp hrZ).2 (Finset.mem_inter.mp hRT).2)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hZ1)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hW1)
      · exact Finset.mem_union_right _ hW2
    calc (P₀ ∩ Z).card
        ≤ (Z₁ ∪ W₁ ∪ W₂).card := Finset.card_le_card hsub
      _ ≤ (Z₁ ∪ W₁).card + W₂.card := Finset.card_union_le _ _
      _ ≤ Z₁.card + W₁.card + W₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ S₁.card + B₁.card + (d - 1) * B₂.card :=
          Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) hW₂_card
      _ = (τ - σ) + B₁.card + (d - 1) * B₂.card := by rw [hS₁_card]
  -- Key Peeling Claim (1.6)
  have hPeelClaim : ∀ B' : Finset V, B' ⊆ B₃ → B'.Nonempty →
      let IFB := B'.biUnion (fun a => D.inNbrsOn F a)
      ((R' ∩ IFB) ∩ (P₀ ∪ (Jrem \ IFB).image f₂)).Nonempty := by
    intro B' hB'B3 hB'ne IFB
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisjK : Disjoint (R' ∩ IFB) (P₀ ∪ (Jrem \ IFB).image f₂) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hemp
    let K : Finset V := R' ∩ IFB
    have hKne : K.Nonempty := by
      obtain ⟨a, haB'⟩ := hB'ne
      obtain ⟨r, hrR', hra⟩ := hB₃_hit a (hB'B3 haB')
      exact ⟨r, Finset.mem_inter.mpr ⟨hrR', Finset.mem_biUnion.mpr ⟨a, haB', D.mem_inNbrsOn.mpr ⟨hR'F hrR', hra⟩⟩⟩⟩
    let Rtilde : Finset V := R' \ K
    have hRt_sub : Rtilde ⊆ R' := Finset.sdiff_subset
    have hRt_lt : Rtilde.card < R'.card := by
      have hK_sub : K ⊆ R' := Finset.inter_subset_left
      rw [Finset.card_sdiff_of_subset hK_sub]
      have hpos : 0 < K.card := Finset.card_pos.mpr hKne
      have hle : K.card ≤ R'.card := Finset.card_le_card hK_sub
      omega
    have hP₀_Rt : P₀ ⊆ Rtilde := fun r hr =>
      Finset.mem_sdiff.mpr ⟨hP₀_sub hr, fun hrK => Finset.disjoint_left.mp hdisjK hrK (Finset.mem_union_left _ hr)⟩
    have himg_Rt : (Jrem \ IFB).image f₂ ⊆ Rtilde := fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      have hjJS : j ∈ JS R' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1
      exact Finset.mem_sdiff.mpr ⟨(hf₂_spec j hjJS).1, fun hrK =>
        Finset.disjoint_left.mp hdisjK hrK (Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ hj))⟩
    have hB'_act : B' ⊆ Aact Rtilde := by
      intro a haB'
      have haB3 : a ∈ B₃ := hB'B3 haB'
      rcases Finset.mem_filter.mp haB3 with ⟨haRem, hnoOut, hinF⟩
      have haA : a ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haRem).1).1
      by_cases haDis : a ∈ Dis Rtilde
      · by_cases hexX : ∃ x ∈ Xsurv Rtilde, D.adj a x
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haDis, hexX⟩))
        · push Not at hexX
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haDis, hinF, ?_, ?_, hexX⟩)
          · intro r hrRt hra
            exact (Finset.mem_sdiff.mp hrRt).2 (Finset.mem_inter.mpr
              ⟨hRt_sub hrRt, Finset.mem_biUnion.mpr ⟨a, haB', D.mem_inNbrsOn.mpr ⟨hR'F (hRt_sub hrRt), hra⟩⟩⟩)
          · intro r hrRt; exact hnoOut r (hRt_sub hrRt)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haA, haDis⟩))
    have hRt_qual : Rtilde ∈ cands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hRt_sub.trans hR'R₀), ?_, ?_, ?_⟩
      · exact (Finset.subset_union_left.trans Finset.subset_union_left).trans
          (Finset.subset_union_left.trans hP₀_Rt)
      · exact hD₀_cov_base.trans (D.closedInOn_mono Finset.Subset.rfl
          (Finset.subset_union_left.trans (Finset.subset_union_left.trans hP₀_Rt)))
      · intro j hj
        have hjR' : j ∈ JS R' := hJS_mono hRt_sub hj
        have hjNotIFB : j ∉ IFB := by
          intro hjIFB
          rcases Finset.mem_biUnion.mp hjIFB with ⟨a, haB', hja⟩
          exact (Finset.mem_filter.mp hj).2 a (hB'_act haB') (D.mem_inNbrsOn.mp hja).2
        by_cases hjB1 : j ∈ B₁.biUnion (fun a => D.inNbrsOn F a)
        · exact D.iterClosedIn_mono (Finset.subset_union_right.trans (Finset.subset_union_left.trans hP₀_Rt))
            2 (hB₁_cov hjB1)
        · have hjRem : j ∈ Jrem \ IFB := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hjR', hjB1⟩, hjNotIFB⟩
          exact D.iterClosedIn_mono
            (Finset.singleton_subset_iff.mpr (himg_Rt (Finset.mem_image_of_mem f₂ hjRem)))
            2 (hf₂_spec j hjR').2
    have hle := hR'_min Rtilde hRt_qual
    omega
  -- Inductive `B₃`-peeling on `B'.card`
  have hPeelInd : ∀ k : ℕ, ∀ B' : Finset V, B' ⊆ B₃ → B'.card = k →
      ∀ Pcur : Finset V, P₀ ⊆ Pcur → Pcur ⊆ R' →
        (Jrem \ B'.biUnion (fun a => D.inNbrsOn F a)).image f₂ ⊆ Pcur →
        ∃ Pfin : Finset V, Pcur ⊆ Pfin ∧ Pfin ⊆ R' ∧ Jrem.image f₂ ⊆ Pfin ∧
          Pfin.card ≤ Pcur.card + (d - 1) * k := by
    intro k
    induction k with
    | zero =>
      intro B' _ hB0 Pcur _ hPsub himg
      have hBemp : B' = ∅ := Finset.card_eq_zero.mp hB0
      subst hBemp
      simp only [Finset.biUnion_empty, Finset.sdiff_empty] at himg
      exact ⟨Pcur, Finset.Subset.rfl, hPsub, himg, by simp⟩
    | succ k ih =>
      intro B' hB'B3 hBcard Pcur hP0cur hPsub himg
      have hB'ne : B'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hPeelClaim B' hB'B3 hB'ne
      rcases Finset.mem_inter.mp hz with ⟨hzK, hzU⟩
      rcases Finset.mem_inter.mp hzK with ⟨hzR', hzIFB⟩
      have hzP : z ∈ Pcur := by
        rcases Finset.mem_union.mp hzU with hzP0 | hzImg
        · exact hP0cur hzP0
        · exact himg hzImg
      rcases Finset.mem_biUnion.mp hzIFB with ⟨a, haB', hza⟩
      let B'' : Finset V := B'.erase a
      have hB''_sub : B'' ⊆ B₃ := (Finset.erase_subset a B').trans hB'B3
      have hB''_card : B''.card = k := by rw [Finset.card_erase_of_mem haB', hBcard]; omega
      let Pnext : Finset V := Pcur ∪ (Jrem ∩ D.inNbrsOn F a).image f₂
      have hPnext_sub : Pnext ⊆ R' := Finset.union_subset hPsub fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
        exact (hf₂_spec j (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).1).1).1
      have hPnext_img : (Jrem \ B''.biUnion (fun b => D.inNbrsOn F b)).image f₂ ⊆ Pnext := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
        rcases Finset.mem_sdiff.mp hj with ⟨hjRem, hjNotB''⟩
        by_cases hja : j ∈ D.inNbrsOn F a
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ (Finset.mem_inter.mpr ⟨hjRem, hja⟩))
        · apply Finset.mem_union_left
          refine himg (Finset.mem_image_of_mem f₂ (Finset.mem_sdiff.mpr ⟨hjRem, fun hjB' => ?_⟩))
          rcases Finset.mem_biUnion.mp hjB' with ⟨b, hbB', hjb⟩
          by_cases hba : b = a
          · exact hja (hba ▸ hjb)
          · exact hjNotB'' (Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hbB'⟩, hjb⟩)
      have hPnext_card : Pnext.card ≤ Pcur.card + (d - 1) := by
        have hsub : Pnext ⊆ Pcur ∪ ((D.inNbrsOn F a).erase z).image f₂ := by
          refine Finset.union_subset Finset.subset_union_left fun r hr => ?_
          rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
          have hja : j ∈ D.inNbrsOn F a := (Finset.mem_inter.mp hj).2
          by_cases hjz : j = z
          · subst hjz
            apply Finset.mem_union_left
            rcases Finset.mem_insert.mp (hf₂_on_R' j hzR') with h1 | h2
            · exact h1.symm ▸ hzP
            · exact hP0cur (Finset.mem_union_left _ h2)
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ (Finset.mem_erase.mpr ⟨hjz, hja⟩))
        have her_le : ((D.inNbrsOn F a).erase z).card ≤ d - 1 := by
          rw [Finset.card_erase_of_mem hza]
          have h1 : (D.inNbrsOn F a).card ≤ D.inDeg a := D.inDegOn_mono (Finset.subset_univ F) a
          have h2 : D.inDeg a ≤ d := hΔ a
          omega
        calc Pnext.card
            ≤ (Pcur ∪ ((D.inNbrsOn F a).erase z).image f₂).card := Finset.card_le_card hsub
          _ ≤ Pcur.card + (((D.inNbrsOn F a).erase z).image f₂).card := Finset.card_union_le _ _
          _ ≤ Pcur.card + ((D.inNbrsOn F a).erase z).card := Nat.add_le_add_left Finset.card_image_le _
          _ ≤ Pcur.card + (d - 1) := Nat.add_le_add_left her_le _
      obtain ⟨Pfin, hPnext_fin, hPfin_R', hJrem_fin, hPfin_card⟩ :=
        ih B'' hB''_sub hB''_card Pnext (hP0cur.trans Finset.subset_union_left) hPnext_sub hPnext_img
      refine ⟨Pfin, Finset.subset_union_left.trans hPnext_fin, hPfin_R', hJrem_fin, ?_⟩
      have hmul : (d - 1) * (k + 1) = (d - 1) + (d - 1) * k := by ring
      omega
  have hJrem_init : (Jrem \ B₃.biUnion (fun a => D.inNbrsOn F a)).image f₂ ⊆ P₀ := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjRem, hjNotB3⟩
    rcases Finset.mem_sdiff.mp hjRem with ⟨hjJS, hjNotB1⟩
    have hjB2 : j ∈ B₂.biUnion (fun a => D.inNbrsOn F a) := by
      rcases Finset.mem_biUnion.mp (hJS_sub_Rem hjJS) with ⟨a, haRem, hja⟩
      rw [← hB123_union] at haRem
      rcases Finset.mem_union.mp haRem with h12 | haB3
      · rcases Finset.mem_union.mp h12 with haB1 | haB2
        · exact False.elim (hjNotB1 (Finset.mem_biUnion.mpr ⟨a, haB1, hja⟩))
        · exact Finset.mem_biUnion.mpr ⟨a, haB2, hja⟩
      · exact False.elim (hjNotB3 (Finset.mem_biUnion.mpr ⟨a, haB3, hja⟩))
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem f₂
      (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjJS, hjNotB1⟩, hjB2⟩))
  obtain ⟨Pfin, hP0_fin, hPfin_R', hJrem_fin, hPfin_card⟩ :=
    hPeelInd B₃.card B₃ Finset.Subset.rfl rfl P₀ Finset.Subset.rfl hP₀_sub hJrem_init
  have hPfin_qual : Pfin ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hPfin_R'.trans hR'R₀), ?_, ?_, ?_⟩
    · exact (Finset.subset_union_left.trans Finset.subset_union_left).trans
        (Finset.subset_union_left.trans hP0_fin)
    · exact hD₀_cov_base.trans (D.closedInOn_mono Finset.Subset.rfl
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans hP0_fin)))
    · intro j hj
      have hjR' : j ∈ JS R' := hJS_mono hPfin_R' hj
      by_cases hjB1 : j ∈ B₁.biUnion (fun a => D.inNbrsOn F a)
      · exact D.iterClosedIn_mono (Finset.subset_union_right.trans (Finset.subset_union_left.trans hP0_fin))
          2 (hB₁_cov hjB1)
      · exact D.iterClosedIn_mono
          (Finset.singleton_subset_iff.mpr (hJrem_fin (Finset.mem_image_of_mem f₂
            (Finset.mem_sdiff.mpr ⟨hjR', hjB1⟩))))
          2 (hf₂_spec j hjR').2
  have hPfin_eq : Pfin = R' := Finset.eq_of_subset_of_card_le hPfin_R' (hR'_min Pfin hPfin_qual)
  -- Equation (1.3): exact `|R' ∩ Z|` cap
  have hEq13 : (R' ∩ Z).card ≤ (τ - σ) + B₁.card +
      (d - 1) * ((Dis R').card - (AX R').card - (S R').card - B₁.card) := by
    have hsub : R' ∩ Z ⊆ (P₀ ∩ Z) ∪ (R' \ P₀) := fun r hr => by
      by_cases hrP : r ∈ P₀
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hrP, (Finset.mem_inter.mp hr).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hr).1, hrP⟩)
    have hdiff_le : (R' \ P₀).card ≤ (d - 1) * B₃.card := by
      rw [Finset.card_sdiff_of_subset hP₀_sub, ← hPfin_eq]
      have hle := Finset.card_le_card hP0_fin; omega
    have hB23 : B₂.card + B₃.card = (Dis R').card - (AX R').card - (S R').card - B₁.card := by omega
    calc (R' ∩ Z).card
        ≤ ((P₀ ∩ Z) ∪ (R' \ P₀)).card := Finset.card_le_card hsub
      _ ≤ (P₀ ∩ Z).card + (R' \ P₀).card := Finset.card_union_le _ _
      _ ≤ ((τ - σ) + B₁.card + (d - 1) * B₂.card) + (d - 1) * B₃.card := Nat.add_le_add hP₀Z_card hdiff_le
      _ = (τ - σ) + B₁.card + (d - 1) * (B₂.card + B₃.card) := by ring
      _ = (τ - σ) + B₁.card + (d - 1) * ((Dis R').card - (AX R').card - (S R').card - B₁.card) := by rw [hB23]
  -- Step 4: Dual-Candidate Comparison via Lemma 1.0B
  have hXrem_ge : ∀ R : Finset V, D₀ ⊆ D.closedInOn F R →
      E + τ + (R₀ ∩ T).card ≤ (X ∩ D.iterClosedIn 2 R).card := by
    intro R hD₀_R
    rw [← hsum_w_D₀]
    have hdisj_fib : Set.PairwiseDisjoint (↑D₀ : Set V) (fun v => X.filter (fun x => ex x = v)) :=
      fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsub_fib : D₀.biUnion (fun v => X.filter (fun x => ex x = v)) ⊆ X ∩ D.iterClosedIn 2 R := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨v, hvD₀, hxv⟩
      rcases Finset.mem_filter.mp hxv with ⟨hxX, rfl⟩
      refine Finset.mem_inter.mpr ⟨hxX, ?_⟩
      have hv1 : ex x ∈ D.iterClosedIn 1 R := by
        rw [D.iterClosedIn_one]
        exact D.closedInOn_mono (Finset.subset_univ F) Finset.Subset.rfl (hD₀_R hvD₀)
      rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
      exact Or.inr ⟨ex x, hv1, (hex x hxX).1⟩
    dsimp only [w]
    rw [← Finset.card_biUnion hdisj_fib]
    exact Finset.card_le_card hsub_fib
  -- Candidate 1: `(R₀, ∅)`
  have hEq17 : E + τ + (U R').card ≤ Z.card := by
    have hEx1 := (two_layer_rs_exchange D hQ hPQ hPA hR₀_F (Finset.empty_subset _)
      (by simpa using hR₀_ind) (Finset.inter_subset_left : X ∩ D.iterClosedIn 2 R₀ ⊆ X)
      (by rw [Finset.union_empty]; exact Finset.inter_subset_right) (Finset.empty_subset _)
      (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun x hx w hw hxw => by
        rw [Finset.union_empty] at hw
        have hx1 : x ∈ D.iterClosedIn 1 R₀ := by
          rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, hw, hxw⟩
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hx).1, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R₀ hx1⟩))
      (fun v hv => by
        rw [Finset.union_empty]
        exact D.iterClosedInOn_mono (Finset.subset_univ F) Finset.Subset.rfl 2
          (hR₀_abs (Finset.mem_filter.mp hv).1))).2 hQ_min
    simp only [Finset.union_empty, Finset.card_empty, add_zero] at hEx1
    have hu_le : (U R').card ≤ (U R₀).card := Finset.card_le_card (hU_mono hR'R₀)
    have hX1 := hXrem_ge R₀ Finset.inter_subset_right
    have hR₀_split : R₀.card = (R₀ ∩ T).card + (R₀ ∩ Z).card := by
      have hunion : R₀ = (R₀ ∩ T) ∪ (R₀ ∩ Z) := by
        ext v; simp only [Z, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun hv => by
            by_cases hvT : v ∈ T
            · exact Or.inl ⟨hv, hvT⟩
            · exact Or.inr ⟨hv, hR₀_F hv, hvT⟩,
          fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have hdisj : Disjoint (R₀ ∩ T) (R₀ ∩ Z) := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      conv_lhs => rw [hunion]; rw [Finset.card_union_of_disjoint hdisj]
    have hR₀Z_le : (R₀ ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [U] at hu_le ⊢
    omega
  -- Candidate 2: `(R', S R')`
  have hEq18 : E + τ + (U R').card ≤ (R' ∩ Z).card + (S R').card := by
    have hSR'_A : S R' ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ A)
    have hR'S_ind : D.IsIndep (R' ∪ S R') := by
      intro a ha b hb hadj
      rcases Finset.mem_union.mp ha with haR | haS <;> rcases Finset.mem_union.mp hb with hbR | hbS
      · exact hR₀_ind a (hR'R₀ haR) b (hR'R₀ hbR) hadj
      · exact (Finset.mem_filter.mp hbS).2.2.1 a haR hadj
      · exact (Finset.mem_filter.mp haS).2.2.2.1 b hbR hadj
      · exact Finset.disjoint_left.mp hdisj_FA ((Finset.mem_filter.mp hbS).2.1 a hadj) (hSR'_A haS)
    have hU_eq : P.filter (fun p => ∃ w ∈ R' ∪ S R', D.adj p w) = U R' := by
      ext p; simp only [U, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hpP, w, hw, hpw⟩ => ⟨hpP, ?_⟩, fun ⟨hpP, r, hr, hpr⟩ => ⟨hpP, r, Or.inl hr, hpr⟩⟩
      rcases hw with hr | hs
      · exact ⟨w, hr, hpw⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj_FQ ((Finset.mem_filter.mp hs).2.1 p hpw) (hPQ hpP))
    have hXkeep_eq : X \ (X ∩ D.iterClosedIn 2 R') = Xsurv R' := by
      ext x; simp only [Xsurv, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hEx2 := (two_layer_rs_exchange D hQ hPQ hPA hR'F hSR'_A hR'S_ind
      Finset.inter_subset_left
      (Finset.inter_subset_right.trans (D.iterClosedIn_mono Finset.subset_union_left 2))
      (by dsimp only; rw [hU_eq]; exact Finset.filter_subset _ _)
      (fun a haS x hx => by
        rw [hXkeep_eq] at hx; exact (Finset.mem_filter.mp haS).2.2.2.2 x hx)
      (fun x hx w hw hxw => by
        rw [hXkeep_eq] at hx
        rcases Finset.mem_union.mp hw with hr | hs
        · have hx1 : x ∈ D.iterClosedIn 1 R' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, hr, hxw⟩
          exact (Finset.mem_sdiff.mp hx).2 (D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R' hx1)
        · exact Finset.disjoint_left.mp hdisj_FQ ((Finset.mem_filter.mp hs).2.1 x hxw)
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)
      (by
        dsimp only; rw [hU_eq, hXkeep_eq]
        exact hJS_R'.trans (D.iterClosedIn_mono Finset.subset_union_left 2))).2 hQ_min
    rw [hU_eq] at hEx2
    have hX2 := hXrem_ge R' hD₀_R'
    have hR'_split : R'.card = (R₀ ∩ T).card + (R' ∩ Z).card := by
      have hRT_eq : R' ∩ T = R₀ ∩ T := Finset.Subset.antisymm
        (Finset.inter_subset_inter_right hR'R₀) (Finset.subset_inter hR₀T_sub Finset.inter_subset_right)
      have hunion : R' = (R' ∩ T) ∪ (R' ∩ Z) := by
        ext v; simp only [Z, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun hv => by
            by_cases hvT : v ∈ T
            · exact Or.inl ⟨hv, hvT⟩
            · exact Or.inr ⟨hv, hR'F hv, hvT⟩,
          fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have hdisj : Disjoint (R' ∩ T) (R' ∩ Z) := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      conv_lhs => rw [hunion]; rw [Finset.card_union_of_disjoint hdisj, hRT_eq]
    dsimp only [X] at hX2
    omega
  -- Private in-neighbor cap: `|Dis R'| ≤ δ + u'`
  have hDis_le_deltau : (Dis R').card ≤ δ + (U R').card := by
    have hsub : (P \ U R').image priv ⊆ A \ Dis R' := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
      exact Finset.mem_sdiff.mpr ⟨(hpriv_spec p hpP).1, fun hdis =>
        (Finset.mem_filter.mp hdis).2 p hp (hpriv_spec p hpP).2⟩
    have h1 : (P \ U R').card ≤ (A \ Dis R').card := by
      rw [← Finset.card_image_of_injOn (hpriv_inj.mono Finset.sdiff_subset)]
      exact Finset.card_le_card hsub
    have h2 : (P \ U R').card = P.card - (U R').card := Finset.card_sdiff_of_subset (Finset.filter_subset _ P)
    have h3 : (A \ Dis R').card = A.card - (Dis R').card := Finset.card_sdiff_of_subset (Finset.filter_subset _ A)
    have h4 : (U R').card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ P)
    have h5 : (Dis R').card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ A)
    dsimp only [δ]; omega
  -- Combine (1.3), (1.7), (1.8) into (1.4)
  have hEq14 : d * E + (d - 1) * τ + σ + (U R').card + (d - 2) * ((S R').card + B₁.card) +
      (d - 1) * (AX R').card ≤ (d - 1) * y := by
    have hsum_parts : (AX R').card + (S R').card + B₁.card ≤ (Dis R').card := by
      have h1 : (AX R').card + (S R').card ≤ (Dis R').card := by
        rw [← Finset.card_union_of_disjoint hAX_S_disj]; exact Finset.card_le_card hAXS_sub_Dis
      have h2 : B₁.card ≤ Rem.card := Finset.card_le_card (Finset.filter_subset _ Rem)
      omega
    have hmul_sub : (d - 1) * ((Dis R').card - (AX R').card - (S R').card - B₁.card) +
        (d - 1) * ((AX R').card + (S R').card + B₁.card) = (d - 1) * (Dis R').card := by
      rw [← mul_add]; congr 1; omega
    have hstep1 : E + σ + (U R').card + (d - 2) * ((S R').card + B₁.card) + (d - 1) * (AX R').card ≤
        (d - 1) * (Dis R').card := by
      have hsplit : (d - 1) * ((AX R').card + (S R').card + B₁.card) =
          (d - 1) * (AX R').card + (d - 2) * ((S R').card + B₁.card) + ((S R').card + B₁.card) := by
        have hd1 : d - 1 = (d - 2) + 1 := by omega
        rw [hd1]; ring
      omega
    have hstep2 : (d - 1) * (Dis R').card ≤ (d - 1) * δ + (d - 1) * (U R').card := by
      rw [← mul_add]; exact Nat.mul_le_mul_left (d - 1) hDis_le_deltau
    have hmul17 : (d - 1) * E + (d - 1) * τ + (d - 1) * (U R').card ≤ (d - 1) * Z.card := by
      have h := Nat.mul_le_mul_left (d - 1) hEq17
      rw [mul_add, mul_add] at h; exact h
    have hdE : (d - 1) * E + E = d * E := by
      have : d = (d - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    have hdy : (d - 1) * Z.card + (d - 1) * δ = (d - 1) * y := (mul_add (d - 1) Z.card δ).symm
    omega
  exact ⟨R', hR'R₀, hR₀T_sub, hD₀_R', hJS_R', hEq13, hEq14⟩

/-- **Theorem 1.1 (Dynamic Obligation-Priced Minimum-QK Pruning Theorem, All `d ≥ 2`):**
Produces the minimum-QK decomposition `(P, ex)` with BOTH full and asymmetric extra-predecessor
bounds AND the dynamic obligation-priced inequality
`d * E + (d - 1) * τ + σ + u' + (d - 2) * (s' + b'_1) + (d - 1) * a'_X ≤ (d - 1) * y`
for every 2-QK `R₀` of `D[F]`. -/
theorem dynamic_obligation_min_qk_pruning (D : HoleRotation.Digraph V) {d : ℕ} (hd : 2 ≤ d)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d)
    {Q : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card) :
    let A := D.inNbrsSet Q
    let F := Finset.univ \ D.closedIn Q
    ∃ (P : Finset V) (ex : V → V),
      P ⊆ Q ∧
      P.card ≤ A.card ∧
      (∀ x ∈ Q \ P, D.adj x (ex x) ∧ ex x ∈ F) ∧
      (let X := Q \ P
       let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
       let T := F.filter (fun v => 0 < w v)
       let Z := F \ T
       let δ := A.card - P.card
       let y := Z.card + δ
       let L := ∑ v ∈ T, (w v - 1)
       Fintype.card V + L = 2 * Q.card + y ∧
       (∀ v ∈ F, 2 ≤ w v → D.inDegOn F v + w v + 1 ≤ d) ∧
       (∀ v ∈ F, 2 ≤ w v → D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v) ∧
       (∀ R₀ : Finset V, D.IsQuasiKernelOn F 2 R₀ →
         let D₀ := T ∩ D.closedInOn F R₀
         let E := ∑ v ∈ D₀, (w v - 1)
         let τ := (T ∩ D.inNbrsOnSet F R₀).card
         let σ := (T ∩ D.inNbrsOnSet F (R₀ ∩ T)).card
         ∃ R' : Finset V,
           let Xsurv := X \ D.iterClosedIn 2 R'
           let U := P.filter (fun p => ∃ r ∈ R', D.adj p r)
           let Dis := A.filter (fun a => ∀ p ∈ P \ U, ¬ D.adj a p)
           let AX := Dis.filter (fun a => ∃ x ∈ Xsurv, D.adj a x)
           let S := Dis.filter (fun a =>
             (∀ z : V, D.adj z a → z ∈ F) ∧
             (∀ r ∈ R', ¬ D.adj r a) ∧
             (∀ r ∈ R', ¬ D.adj a r) ∧
             (∀ x ∈ Xsurv, ¬ D.adj a x))
           let Aact := (A \ Dis) ∪ AX ∪ S
           let JS := F.filter (fun v => ∀ a ∈ Aact, ¬ D.adj v a)
           let B₁ := (Dis \ (AX ∪ S)).filter (fun a => ∃ r ∈ R', D.adj a r)
           let u' := U.card
           let a'_X := AX.card
           let s' := S.card
           let b'_1 := B₁.card
           R' ⊆ R₀ ∧
           R₀ ∩ T ⊆ R' ∧
           D₀ ⊆ D.closedInOn F R' ∧
           JS ⊆ D.iterClosedIn 2 R' ∧
           (R' ∩ Z).card ≤ (τ - σ) + b'_1 + (d - 1) * (Dis.card - a'_X - s' - b'_1) ∧
           d * E + (d - 1) * τ + σ + u' + (d - 2) * (s' + b'_1) + (d - 1) * a'_X ≤ (d - 1) * y)) := by
  intro A F
  obtain ⟨P, hPQ, hPA, priv, hpriv_inj, hpriv_spec⟩ := exists_minimal_inCover D Q
  change D.inNbrsSet P = A at hPA
  let X : Finset V := Q \ P
  have hP_le_A : P.card ≤ A.card := by
    have hsub : P.image priv ⊆ A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hpP, rfl⟩; exact (hpriv_spec p hpP).1
    rw [← Finset.card_image_of_injOn hpriv_inj]
    exact Finset.card_le_card hsub
  have hdisj_QA : Disjoint Q A := Finset.disjoint_left.mpr fun q hqQ hqA => by
    rcases (Finset.mem_filter.mp hqA).2 with ⟨q', hq'Q, hqq'⟩
    exact hQ.2.1 q hqQ q' hq'Q hqq'
  have hF_no_Q : ∀ v ∈ F, ∀ q ∈ Q, ¬ D.adj v q := fun v hvF q hqQ hvq =>
    (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hF_exit_A : ∀ v ∈ F, ∃ a ∈ A, D.adj v a := by
    intro v hvF
    have hvNotB : v ∉ D.closedIn Q := (Finset.mem_sdiff.mp hvF).2
    have hv2 : v ∈ D.iterClosedIn 2 Q := hQ.2.2 (Finset.mem_univ v)
    rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hv2
    rcases hv2 with hv1 | ⟨u, hu1, hvu⟩
    · exact False.elim (hvNotB hv1)
    · rcases D.mem_closedIn.mp hu1 with huQ | ⟨q, hqQ, huq⟩
      · exact False.elim (hF_no_Q v hvF u huQ hvu)
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩, hvu⟩
  have hX_exit_F : ∀ x ∈ X, ∀ u : V, D.adj x u → u ∈ F := by
    intro x hxX u hxu
    have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxX).1
    have hxNotP : x ∉ P := (Finset.mem_sdiff.mp hxX).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => ?_⟩
    rcases D.mem_closedIn.mp huB with huQ | ⟨q, hqQ, huq⟩
    · exact hQ.2.1 x hxQ u huQ hxu
    · have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩
      rw [← hPA] at huA
      rcases (Finset.mem_filter.mp huA).2 with ⟨p, hpP, hup⟩
      let Q' : Finset V := Q.erase x
      have hPQ' : P ⊆ Q' := fun z hzP =>
        Finset.mem_erase.mpr ⟨fun h => hxNotP (h ▸ hzP), hPQ hzP⟩
      have hQ'_qk : D.IsQuasiKernel 2 Q' := by
        refine ⟨Finset.subset_univ _, fun a ha b hb =>
          hQ.2.1 a (Finset.erase_subset x Q ha) b (Finset.erase_subset x Q hb), fun v _ => ?_⟩
        change v ∈ D.iterClosedIn 2 Q'
        by_cases hvQ' : v ∈ Q'
        · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q' (by rwa [D.iterClosedIn_zero])
        · by_cases hvx : v = x
          · subst hvx
            have hu1 : u ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p, hPQ' hpP, hup⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨u, hu1, hxu⟩
          · by_cases hvA : v ∈ A
            · rw [← hPA] at hvA
              rcases (Finset.mem_filter.mp hvA).2 with ⟨p', hp'P, hvp'⟩
              have hv1 : v ∈ D.iterClosedIn 1 Q' := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p', hPQ' hp'P, hvp'⟩
              exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
                rcases D.mem_closedIn.mp hvB with hvQ | ⟨q', hq'Q, hvq'⟩
                · exact hvQ' (Finset.mem_erase.mpr ⟨hvx, hvQ⟩)
                · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q', hq'Q, hvq'⟩⟩)⟩
              obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
              rw [← hPA] at haA
              rcases (Finset.mem_filter.mp haA).2 with ⟨p', hp'P, hap'⟩
              have ha1 : a ∈ D.iterClosedIn 1 Q' := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p', hPQ' hp'P, hap'⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨a, ha1, hva⟩
      have hle := hQ_min Q' hQ'_qk
      have hlt : Q'.card < Q.card := Finset.card_erase_lt_of_mem hxQ
      omega
  choose ex hex using hsf
  have hex_F : ∀ x ∈ X, ex x ∈ F := fun x hxX => hX_exit_F x hxX (ex x) (hex x)
  let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let δ : ℕ := A.card - P.card
  let y : ℕ := Z.card + δ
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  have hsum_w_T : ∑ v ∈ T, w v = X.card := by
    have hpart : T.biUnion (fun v => X.filter (fun x => ex x = v)) = X := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, T]
      exact ⟨fun ⟨_, _, hxX, _⟩ => hxX, fun hxX =>
        ⟨ex x, ⟨hex_F x hxX, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, rfl⟩⟩⟩, hxX, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑T : Set V) (fun v => X.filter (fun x => ex x = v)) :=
      fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [w]; rw [← Finset.card_biUnion hdisj, hpart]
  have hEq1 : Fintype.card V + L = 2 * Q.card + y := by
    have hX_split : L + T.card = X.card := by
      have h1 : ∑ v ∈ T, (w v - 1) + ∑ _v ∈ T, 1 = ∑ v ∈ T, w v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hvT => ?_
        have hw1 : 1 ≤ w v := (Finset.mem_filter.mp hvT).2; omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, hsum_w_T] at h1; exact h1
    have hQ_split : Q.card = P.card + X.card := by
      have h1 := Finset.card_sdiff_of_subset hPQ
      have h2 := Finset.card_le_card hPQ; dsimp only [X]; omega
    have hF_split : F.card = T.card + Z.card := by
      have hTF : T ⊆ F := Finset.filter_subset _ F
      have h1 := Finset.card_sdiff_of_subset hTF
      have h2 := Finset.card_le_card hTF; dsimp only [Z]; omega
    have hB_card : (D.closedIn Q).card = Q.card + A.card := by
      have hcl : D.closedIn Q = Q ∪ A := by
        ext u; simp [HoleRotation.Digraph.closedIn, HoleRotation.Digraph.closedInOn,
          HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet, A]
      rw [hcl, Finset.card_union_of_disjoint hdisj_QA]
    have hV_split : Fintype.card V = Q.card + A.card + F.card := by
      have h1 : F.card = Fintype.card V - (D.closedIn Q).card := by
        dsimp only [F]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have h2 : (D.closedIn Q).card ≤ Fintype.card V := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      omega
    dsimp only [y, δ]; omega
  have hExtraPred : ∀ v ∈ F, 2 ≤ w v → ∃ p ∈ P, D.adj p v := by
    intro v hvF hw2
    by_contra hnoP; push Not at hnoP
    let Q' : Finset V := insert v (Q.filter (fun q => ¬ D.adj q v))
    have hPQ' : P ⊆ Q' := fun p hpP =>
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hPQ hpP, hnoP p hpP⟩)
    have hQ'_ind : D.IsIndep Q' := by
      intro a ha b hb hadj
      rcases Finset.mem_insert.mp ha with rfl | haF <;> rcases Finset.mem_insert.mp hb with rfl | hbF
      · exact D.loopless _ hadj
      · exact hF_no_Q a hvF b (Finset.mem_filter.mp hbF).1 hadj
      · exact (Finset.mem_filter.mp haF).2 hadj
      · exact hQ.2.1 a (Finset.mem_filter.mp haF).1 b (Finset.mem_filter.mp hbF).1 hadj
    have hQ'_qk : D.IsQuasiKernel 2 Q' := by
      refine ⟨Finset.subset_univ _, hQ'_ind, fun u _ => ?_⟩
      change u ∈ D.iterClosedIn 2 Q'
      by_cases huQ : u ∈ Q
      · by_cases huv : D.adj u v
        · have hu1 : u ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨v, Finset.mem_insert_self v _, huv⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hu1
        · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q'
            (by rw [D.iterClosedIn_zero]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huQ, huv⟩))
      · by_cases huA : u ∈ A
        · rw [← hPA] at huA
          rcases (Finset.mem_filter.mp huA).2 with ⟨p, hpP, hup⟩
          have hu1 : u ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p, hPQ' hpP, hup⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hu1
        · have huF : u ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => by
            rcases D.mem_closedIn.mp huB with h1 | ⟨q, hqQ, huq⟩
            · exact huQ h1
            · exact huA (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩)⟩
          obtain ⟨a, haA, hua⟩ := hF_exit_A u huF
          rw [← hPA] at haA
          rcases (Finset.mem_filter.mp haA).2 with ⟨p, hpP, hap⟩
          have ha1 : a ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p, hPQ' hpP, hap⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
          exact Or.inr ⟨a, ha1, hua⟩
    have hrem_ge : 2 ≤ (Q.filter (fun q => D.adj q v)).card := by
      have hsub : X.filter (fun x => ex x = v) ⊆ Q.filter (fun q => D.adj q v) := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxX, hxv⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxX).1, hxv ▸ hex x⟩
      exact hw2.trans (Finset.card_le_card hsub)
    have hQ_part : (Q.filter (fun q => ¬ D.adj q v)).card + (Q.filter (fun q => D.adj q v)).card =
        Q.card := by
      have hd' : Disjoint (Q.filter (fun q => ¬ D.adj q v)) (Q.filter (fun q => D.adj q v)) :=
        Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hd']
      congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hQ'_card : Q'.card ≤ (Q.filter (fun q => ¬ D.adj q v)).card + 1 := Finset.card_insert_le _ _
    have hle := hQ_min Q' hQ'_qk; omega
  have hDegBound : ∀ v ∈ F, 2 ≤ w v → D.inDegOn F v + w v + 1 ≤ d := by
    intro v hvF hw2
    obtain ⟨p, hpP, hpv⟩ := hExtraPred v hvF hw2
    let Xv : Finset V := X.filter (fun x => ex x = v)
    have hsub : D.inNbrsOn F v ∪ insert p Xv ⊆ D.inNbrs v := fun u hu => by
      rcases Finset.mem_union.mp hu with huF | huQ
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huF).2⟩
      · rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ hex u⟩
    have hdisj : Disjoint (D.inNbrsOn F v) (insert p Xv) := Finset.disjoint_left.mpr fun u huF huQ => by
      have huNotQ : u ∉ Q := fun hq =>
        (Finset.mem_sdiff.mp (D.mem_inNbrsOn.mp huF).1).2 (D.mem_closedIn.mpr (Or.inl hq))
      rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact huNotQ (hPQ hpP)
      · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
    have hΔv : (D.inNbrs v).card ≤ d := hΔ v
    unfold HoleRotation.Digraph.inDegOn; dsimp only [w, Xv] at hcard ⊢; omega
  have hAsymDegBound : ∀ v ∈ F, 2 ≤ w v → D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v := by
    intro v hvF hw2
    obtain ⟨p, hpP, hpv⟩ := hExtraPred v hvF hw2
    let Xv : Finset V := X.filter (fun x => ex x = v)
    have hsub : D.asym.inNbrsOn F v ∪ insert p Xv ⊆ D.asym.inNbrs v := fun u hu => by
      rcases Finset.mem_union.mp hu with huF | huQ
      · exact D.asym.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.asym.mem_inNbrsOn.mp huF).2⟩
      · rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact D.asym.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, hpv, hF_no_Q v hvF u (hPQ hpP)⟩
        · have hxX : u ∈ X := (Finset.mem_filter.mp huX).1
          exact D.asym.mem_inNbrsOn.mpr
            ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ hex u,
              hF_no_Q v hvF u (Finset.mem_sdiff.mp hxX).1⟩
    have hdisj : Disjoint (D.asym.inNbrsOn F v) (insert p Xv) :=
      Finset.disjoint_left.mpr fun u huF huQ => by
        have huNotQ : u ∉ Q := fun hq =>
          (Finset.mem_sdiff.mp (D.asym.mem_inNbrsOn.mp huF).1).2 (D.mem_closedIn.mpr (Or.inl hq))
        rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact huNotQ (hPQ hpP)
        · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
    change (D.asym.inNbrsOn F v).card + w v + 1 ≤ (D.asym.inNbrs v).card
    dsimp only [w, Xv] at hcard ⊢; omega
  refine ⟨P, ex, hPQ, hP_le_A, fun x hx => ⟨hex x, hex_F x hx⟩, hEq1, hDegBound, hAsymDegBound, ?_⟩
  intro R₀ hR₀
  exact dynamic_obligation_pruning_from_decomp D hd hΔ hQ hQ_min hPQ hPA hpriv_inj
    (fun p hp => ⟨(hpriv_spec p hp).1, (hpriv_spec p hp).2.1⟩)
    (fun x hx => ⟨hex x, hex_F x hx⟩) hR₀

end DynamicObligationPruning

/-! ## Section 3: Theorem 1.2 — Unconditional `Δ⁻ ≤ 6, Δ⁻_asym ≤ 5` & `d ≤ 9` Extension -/

section Theorem12

variable {V : Type*} [Fintype V]

private lemma perm_exists_period {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    ∃ p > 0, (σ^[p]) a = a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ^[n]) a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply σ.injective.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply σ.injective.iterate j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq

private lemma perm_iter_symm {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) (k : ℕ) :
    ∃ m : ℕ, (σ^[m]) ((σ^[k]) a) = a ∧ (σ.symm^[m]) a = (σ^[k]) a := by
  obtain ⟨p, hp, hpa⟩ := perm_exists_period σ a
  have hmul_p : ∀ q : ℕ, (σ^[q * p]) a = a := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
  have hkq : k ≤ (k + 1) * p :=
    (Nat.le_succ k).trans (by simpa using Nat.mul_le_mul_left (k + 1) hp)
  let m := (k + 1) * p - k
  have hfwd : (σ^[m]) ((σ^[k]) a) = a := by
    rw [← Function.iterate_add_apply, show m + k = (k + 1) * p by omega, hmul_p (k + 1)]
  have hcomp : ∀ (n : ℕ) (x : β), (σ^[n]) ((σ.symm^[n]) x) = x := fun n x => by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  have hbwd : (σ.symm^[m]) a = (σ^[k]) a := by
    apply σ.injective.iterate m; rw [hcomp m a, hfwd]
  exact ⟨m, hfwd, hbwd⟩

private lemma transGen_of_trans_reflTrans {β : Type*} {r : β → β → Prop} {a b c : β}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

omit [Fintype V] in
private lemma isAcyclic_union_of_no_back_arcs (H : HoleRotation.Digraph V) {A B : Finset V}
    (hA : H.IsAcyclic A) (hB : H.IsAcyclic B)
    (hno : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) : H.IsAcyclic (A ∪ B) := by
  intro v hv
  obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
  by_cases hhasB : ∃ i < k, f i ∈ B
  · rcases hhasB with ⟨i₀, hi₀, hfi₀B⟩
    have hstay : ∀ t : ℕ, f ((i₀ + t) % k) ∈ B := fun t => by
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt hi₀] using hfi₀B
      | succ t ih =>
        have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
        have hs := hstep ((i₀ + t) % k) hlt
        have hnext_mem : f ((i₀ + (t + 1)) % k) ∈ A ∪ B ∧
            H.adj (f ((i₀ + t) % k)) (f ((i₀ + (t + 1)) % k)) := by
          by_cases hlast : (i₀ + t) % k + 1 < k
          · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
              rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
              conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
              rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
            rw [hmod]; exact ⟨hs.2.1, hs.2.2⟩
          · have hlast' : (i₀ + t) % k + 1 = k := by omega
            have hmod : (i₀ + (t + 1)) % k = 0 := by
              have hdm := Nat.div_add_mod (i₀ + t) k
              have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
              rw [hmul, Nat.mul_mod_right]
            rw [hlast', hfk, ← hf0] at hs
            rw [hmod]; exact ⟨hs.2.1, hs.2.2⟩
        rcases Finset.mem_union.mp hnext_mem.1 with hA' | hB'
        · exact False.elim (hno _ ih _ hA' hnext_mem.2)
        · exact hB'
    have hallB : ∀ i < k, f i ∈ B := fun i hi => by
      let t := (i + k - i₀) % k
      have hmod : (i₀ + t) % k = i := by
        have h1 : (i₀ + (i + k - i₀) % k) % k = (i₀ + (i + k - i₀)) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show i₀ + (i + k - i₀) = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [← hmod]; exact hstay t
    apply hB v
    rw [HoleRotation.Digraph.transGen_iff_exists_walk]
    refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallB i hi, ?_, (hstep i hi).2.2⟩⟩
    by_cases hlt : i + 1 < k
    · exact hallB (i + 1) hlt
    · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallB 0 hk
  · push Not at hhasB
    have hallA : ∀ i < k, f i ∈ A := fun i hi =>
      (Finset.mem_union.mp (hstep i hi).1).resolve_right (hhasB i hi)
    apply hA v
    rw [HoleRotation.Digraph.transGen_iff_exists_walk]
    refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallA i hi, ?_, (hstep i hi).2.2⟩⟩
    by_cases hlt : i + 1 < k
    · exact hallA (i + 1) hlt
    · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallA 0 hk

omit [Fintype V] in
private lemma heavy_two_color_target (H : HoleRotation.Digraph V) (hH_ori : H.IsOriented)
    (Hv V₂ W V₄ : Finset V)
    (hV₂_sub : V₂ ⊆ Hv) (hW_sub : W ⊆ Hv) (hV₄_sub : V₄ ⊆ Hv)
    (hdisj_V₂W : Disjoint V₂ W) (hdisj_V₂V₄ : Disjoint V₂ V₄) (hdisj_WV₄ : Disjoint W V₄)
    (hV₂_in : ∀ v ∈ V₂, H.inDegOn Hv v ≤ 2)
    (hW_in : ∀ v ∈ W, H.inDegOn Hv v ≤ 1)
    (hV₄_in : ∀ v ∈ V₄, H.inDegOn Hv v = 0)
    (hW_acyc : H.IsAcyclic W) :
    ∃ R B : Finset V,
      R ⊆ V₂ ∧ B ⊆ V₂ ∧
      H.IsAcyclic B ∧
      H.IsAcyclic (R ∪ W ∪ V₄) ∧
      (∀ S : Finset V, S ⊆ V₂ ∪ W ∪ V₄ → H.IsAcyclic S → S.card ≤ (R ∪ W ∪ V₄).card) ∧
      4 * (V₂ \ (R ∪ B)).card ≤ W.card := by
  let H' : Finset V := V₂ ∪ W ∪ V₄
  have hH'_sub_Hv : H' ⊆ Hv := Finset.union_subset (Finset.union_subset hV₂_sub hW_sub) hV₄_sub
  have hW_unique_in : ∀ w' ∈ W, ∀ u₁ ∈ H', ∀ u₂ ∈ H', H.adj u₁ w' → H.adj u₂ w' → u₁ = u₂ := by
    intro w' hw u₁ hu₁ u₂ hu₂ h1 h2
    by_contra hne
    have hcard : 2 ≤ H.inDegOn Hv w' := by
      have hsub : ({u₁, u₂} : Finset V) ⊆ H.inNbrsOn Hv w' := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₁, h1⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₂, h2⟩
      calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn Hv w' := Finset.card_le_card hsub
    have := hW_in w' hw; omega
  let WReachFrom (u x : V) : Prop :=
    u ∈ V₂ ∧ x ∈ W ∧ ∃ x₀ ∈ W, H.adj u x₀ ∧ Relation.ReflTransGen (H.stepIn W) x₀ x
  have hWReach_uniq : ∀ {x u₁ u₂ : V}, WReachFrom u₁ x → WReachFrom u₂ x → u₁ = u₂ := by
    have haux : ∀ {x₁ x₂ u₁ u₂ : V}, u₁ ∈ V₂ → u₂ ∈ V₂ → x₁ ∈ W → x₂ ∈ W →
        H.adj u₁ x₁ → H.adj u₂ x₂ →
        ∀ {x : V}, Relation.ReflTransGen (H.stepIn W) x₁ x →
        Relation.ReflTransGen (H.stepIn W) x₂ x → u₁ = u₂ := by
      intro x₁ x₂ u₁ u₂ hu₁ hu₂ hx₁ hx₂ h1 h2 x hr1
      induction hr1 with
      | refl =>
        intro hr2
        cases hr2 with
        | refl =>
          exact hW_unique_in x₁ hx₁ u₁ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₁))
            u₂ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₂)) h1 h2
        | @tail c _ _ hcb =>
          have hEq := hW_unique_in x₁ hx₁ u₁ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₁))
            c (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hcb.1)) h1 hcb.2.2
          exact False.elim (Finset.disjoint_left.mp hdisj_V₂W hu₁ (hEq ▸ hcb.1))
      | @tail a b _ hab ih =>
        intro hr2
        cases hr2 with
        | refl =>
          have hEq := hW_unique_in x₂ hab.2.1 u₂ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₂))
            a (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hab.1)) h2 hab.2.2
          exact False.elim (Finset.disjoint_left.mp hdisj_V₂W hu₂ (hEq ▸ hab.1))
        | @tail c _ hrc hcb =>
          have hac : a = c := hW_unique_in b hab.2.1
            a (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hab.1))
            c (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hcb.1))
            hab.2.2 hcb.2.2
          exact ih (hac ▸ hrc)
    rintro x u₁ u₂ ⟨hu₁, _, x₁, hx₁, h1, hr1⟩ ⟨hu₂, _, x₂, hx₂, h2, hr2⟩
    exact haux hu₁ hu₂ hx₁ hx₂ h1 h2 hr1 hr2
  let α := {v : V // v ∈ V₂}
  let G : LoopDigraph α :=
    { adj := fun u v => H.adj u.1 v.1 ∨ ∃ x ∈ W, H.adj x v.1 ∧ WReachFrom u.1 x }
  let Gb : HoleRotation.Digraph α :=
    { adj := fun u v => H.adj u.1 v.1
      loopless := fun u => H.loopless u.1 }
  have hGb_ori : Gb.IsOriented := fun u v huv hvu => hH_ori u.1 v.1 huv hvu
  have hG_inDeg : ∀ v : α, G.inDeg v ≤ 2 := by
    intro v
    let psi (x : V) : Option α :=
      if hx2 : x ∈ V₂ then some ⟨x, hx2⟩
      else if hex : ∃ u : α, WReachFrom u.1 x then some hex.choose
      else none
    have hsub : (G.inNbrsOn Finset.univ v).image (some : α → Option α) ⊆
        (H.inNbrsOn H' v.1).image psi := by
      intro o ho
      rcases Finset.mem_image.mp ho with ⟨u, hu, rfl⟩
      rcases (G.mem_inNbrsOn.mp hu).2 with hdir | ⟨x, hxW, hxv, hreach⟩
      · refine Finset.mem_image.mpr ⟨u.1, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_left W u.2), hdir⟩, ?_⟩
        simp [psi, u.2]
      · refine Finset.mem_image.mpr ⟨x, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hxW), hxv⟩, ?_⟩
        have hxNot2 : x ∉ V₂ := Finset.disjoint_right.mp hdisj_V₂W hxW
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [psi, hxNot2, ↓reduceDIte, hex]
        congr 1; exact Subtype.ext (hWReach_uniq hex.choose_spec hreach)
    calc G.inDeg v
        = ((G.inNbrsOn Finset.univ v).image (some : α → Option α)).card :=
          (Finset.card_image_of_injective _ (Option.some_injective α)).symm
      _ ≤ ((H.inNbrsOn H' v.1).image psi).card := Finset.card_le_card hsub
      _ ≤ (H.inNbrsOn H' v.1).card := Finset.card_image_le
      _ ≤ H.inDegOn Hv v.1 := Finset.card_le_card (Finset.filter_subset_filter _ hH'_sub_Hv)
      _ ≤ 2 := hV₂_in v.1 v.2
  have hG_loops_le : 2 * G.loops.card ≤ W.card := by
    let fib (v : α) : Finset V := W.filter (fun x => WReachFrom v.1 x)
    have hdisj : Set.PairwiseDisjoint (↑G.loops : Set α) fib := fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun x h1 h2 =>
        hne (Subtype.ext (hWReach_uniq (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2))
    have hge2 : ∀ v ∈ G.loops, 2 ≤ (fib v).card := by
      intro v hv
      rcases (G.mem_loops.mp hv) with hdir | ⟨x, hxW, hxv, _, _, x₀, hx₀W, hvx₀, hwalk⟩
      · exact False.elim (H.loopless v.1 hdir)
      · have hx_ne : x₀ ≠ x := fun h => hH_ori v.1 x₀ hvx₀ (h ▸ hxv)
        have hsub : ({x₀, x} : Finset V) ⊆ fib v := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact Finset.mem_filter.mpr ⟨hx₀W, v.2, hx₀W, z, hx₀W, hvx₀, Relation.ReflTransGen.refl⟩
          · rw [Finset.mem_singleton.mp hz1]
            exact Finset.mem_filter.mpr ⟨hxW, v.2, hxW, x₀, hx₀W, hvx₀, hwalk⟩
        exact (Finset.card_pair hx_ne).symm ▸ Finset.card_le_card hsub
    calc 2 * G.loops.card
        = ∑ _v ∈ G.loops, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ G.loops, (fib v).card := Finset.sum_le_sum hge2
      _ = (G.loops.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ W)
  obtain ⟨Rα, Bα, _, hRα_acyc, hBα_acyc, hRα_max, h2h_le⟩ :=
    two_color_hole_rotation_loops G Gb hGb_ori (fun _ _ h => Or.inl h) hG_inDeg
  let R : Finset V := Rα.image Subtype.val
  let B : Finset V := Bα.image Subtype.val
  have hR_sub_V₂ : R ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_sub_V₂ : B ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_acyc : H.IsAcyclic B := by
    intro v hv
    have hvB : v ∈ B := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hv2 : v ∈ V₂ := hB_sub_V₂ hvB
    have hmem : ∀ {a : V} (ha : a ∈ V₂), a ∈ B → (⟨a, ha⟩ : α) ∈ Bα := fun {a} ha hB => by
      rcases Finset.mem_image.mp hB with ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨a, ha⟩) ▸ hu
    have hwalk : ∀ {a b : V}, Relation.TransGen (H.stepIn B) a b →
        ∀ (ha : a ∈ V₂) (hb : b ∈ V₂), Relation.TransGen (Gb.stepIn Bα) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | single hxy => intro ha hb; exact Relation.TransGen.single ⟨hmem ha hxy.1, hmem hb hxy.2.1, hxy.2.2⟩
      | @tail y z _ hyz ih =>
        intro ha hb; exact Relation.TransGen.tail (ih ha (hB_sub_V₂ hyz.1)) ⟨hmem (hB_sub_V₂ hyz.1) hyz.1, hmem hb hyz.2.1, hyz.2.2⟩
    exact hBα_acyc ⟨v, hv2⟩ (hwalk hv hv2 hv2)
  have hK'_acyc : H.IsAcyclic (R ∪ W ∪ V₄) := by
    have hRW_acyc : H.IsAcyclic (R ∪ W) := by
      intro v hv
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
      by_cases hhasR : ∃ i < k, f i ∈ R
      · rcases hhasR with ⟨i₀, hi₀, hfi₀R⟩
        let g : ℕ → V := fun t => f ((i₀ + t) % k)
        have hg_step : ∀ t : ℕ, g t ∈ R ∪ W ∧ g (t + 1) ∈ R ∪ W ∧ H.adj (g t) (g (t + 1)) := fun t => by
          have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
          have hs := hstep ((i₀ + t) % k) hlt
          by_cases hlast : (i₀ + t) % k + 1 < k
          · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
              rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
              conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
              rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
            simpa only [g, hmod, HoleRotation.Digraph.stepIn] using hs
          · have hlast' : (i₀ + t) % k + 1 = k := by omega
            have hmod : (i₀ + (t + 1)) % k = 0 := by
              have hdm := Nat.div_add_mod (i₀ + t) k
              have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
              rw [hmul, Nat.mul_mod_right]
            rw [hlast', hfk, ← hf0] at hs
            simpa only [g, hmod, HoleRotation.Digraph.stepIn] using hs
        have hg0 : g 0 ∈ R := by simpa only [g, add_zero, Nat.mod_eq_of_lt hi₀] using hfi₀R
        have hgk : g k = g 0 := by dsimp only [g]; rw [Nat.add_mod_right, add_zero]
        have hmemR : ∀ {a : V} (ha : a ∈ V₂), a ∈ R → (⟨a, ha⟩ : α) ∈ Rα := fun {a} ha hR => by
          rcases Finset.mem_image.mp hR with ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨a, ha⟩) ▸ hu
        have hbridge : ∀ n : ℕ, ∀ t : ℕ, (hgt : g t ∈ R) → (hgt' : g (t + n) ∈ R) →
            0 < n → Relation.TransGen (G.stepIn Rα) ⟨g t, hR_sub_V₂ hgt⟩
              ⟨g (t + n), hR_sub_V₂ hgt'⟩ := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ihn =>
            intro t hgt hgt' hn
            by_cases hmid : ∃ s : ℕ, 0 < s ∧ s < n ∧ g (t + s) ∈ R
            · rcases hmid with ⟨s, hs0, hsn, hgs⟩
              have h1 := ihn s hsn t hgt hgs hs0
              have hgt2 : g (t + s + (n - s)) ∈ R := by rw [add_assoc, Nat.add_sub_cancel' hsn.le]; exact hgt'
              have h2 := ihn (n - s) (by omega) (t + s) hgs hgt2 (by omega)
              have h2' : Relation.TransGen (G.stepIn Rα) ⟨g (t + s), hR_sub_V₂ hgs⟩ ⟨g (t + n), hR_sub_V₂ hgt'⟩ := by
                have heq : (⟨g (t + s + (n - s)), hR_sub_V₂ hgt2⟩ : α) = ⟨g (t + n), hR_sub_V₂ hgt'⟩ :=
                  Subtype.ext (congrArg g (by omega))
                exact heq ▸ h2
              exact h1.trans h2'
            · push Not at hmid
              apply Relation.TransGen.single
              refine ⟨hmemR (hR_sub_V₂ hgt) hgt, hmemR (hR_sub_V₂ hgt') hgt', ?_⟩
              by_cases hn1 : n = 1
              · subst hn1; exact Or.inl (hg_step t).2.2
              · right
                have hallW : ∀ s : ℕ, 0 < s → s < n → g (t + s) ∈ W := fun s hs0 hsn =>
                  (Finset.mem_union.mp (hg_step (t + s)).1).resolve_left (hmid s hs0 hsn)
                have hwalkW : ∀ m : ℕ, 1 ≤ m → m < n →
                    Relation.ReflTransGen (H.stepIn W) (g (t + 1)) (g (t + m)) := fun m hm1 hmn => by
                  induction m with
                  | zero => omega
                  | succ m ihm =>
                    by_cases hm0 : m = 0
                    · subst hm0; exact Relation.ReflTransGen.refl
                    · exact Relation.ReflTransGen.tail (ihm (by omega) (by omega))
                        ⟨hallW m (by omega) (by omega), hallW (m + 1) (by omega) hmn,
                          by rw [show t + (m + 1) = (t + m) + 1 by omega]; exact (hg_step (t + m)).2.2⟩
                refine ⟨g (t + (n - 1)), hallW (n - 1) (by omega) (by omega),
                  by dsimp only; rw [show t + n = (t + (n - 1)) + 1 by omega]; exact (hg_step (t + (n - 1))).2.2,
                  hR_sub_V₂ hgt, hallW (n - 1) (by omega) (by omega),
                  g (t + 1), hallW 1 (by omega) (by omega), (hg_step t).2.2,
                  hwalkW (n - 1) (by omega) (by omega)⟩
        have hgk0 : g (0 + k) ∈ R := by rw [zero_add, hgk]; exact hg0
        have hcyc := hbridge k 0 hg0 hgk0 hk
        have hcyc' : Relation.TransGen (G.stepIn Rα) ⟨g 0, hR_sub_V₂ hg0⟩ ⟨g 0, hR_sub_V₂ hg0⟩ := by
          have heq : (⟨g (0 + k), hR_sub_V₂ hgk0⟩ : α) = ⟨g 0, hR_sub_V₂ hg0⟩ :=
            Subtype.ext (by dsimp only; rw [zero_add, hgk])
          exact heq ▸ hcyc
        exact hRα_acyc ⟨g 0, hR_sub_V₂ hg0⟩ hcyc'
      · push Not at hhasR
        have hallW : ∀ i < k, f i ∈ W := fun i hi =>
          (Finset.mem_union.mp (hstep i hi).1).resolve_left (hhasR i hi)
        apply hW_acyc v
        rw [HoleRotation.Digraph.transGen_iff_exists_walk]
        refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallW i hi, ?_, (hstep i hi).2.2⟩⟩
        by_cases hlt : i + 1 < k
        · exact hallW (i + 1) hlt
        · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallW 0 hk
    have hV₄_acyc : H.IsAcyclic V₄ := fun v hv => by
      have hex : ∃ u ∈ V₄, H.adj u v := by cases hv with | single h => exact ⟨v, h.1, h.2.2⟩ | tail _ h => exact ⟨_, h.1, h.2.2⟩
      rcases hex with ⟨u, hu, huv⟩
      have hv4 : v ∈ V₄ := by cases hv with | single h => exact h.2.1 | tail _ h => exact h.2.1
      have hpos : 0 < H.inDegOn Hv v := Finset.card_pos.mpr ⟨u, H.mem_inNbrsOn.mpr ⟨hV₄_sub hu, huv⟩⟩
      have := hV₄_in v hv4; omega
    rw [Finset.union_comm (R ∪ W) V₄]
    refine isAcyclic_union_of_no_back_arcs H hV₄_acyc hRW_acyc fun b hb a ha hadj => ?_
    have hbHv : b ∈ Hv := by
      rcases Finset.mem_union.mp hb with hR | hW
      · exact hV₂_sub (hR_sub_V₂ hR)
      · exact hW_sub hW
    have hpos : 0 < H.inDegOn Hv a := Finset.card_pos.mpr ⟨b, H.mem_inNbrsOn.mpr ⟨hbHv, hadj⟩⟩
    have := hV₄_in a ha; omega
  have hK'_max : ∀ S : Finset V, S ⊆ H' → H.IsAcyclic S → S.card ≤ (R ∪ W ∪ V₄).card := by
    intro S hSH' hS_acyc
    have hK'_card : (R ∪ W ∪ V₄).card = R.card + W.card + V₄.card := by
      have hd1 : Disjoint R W := hdisj_V₂W.mono_left hR_sub_V₂
      have hd2 : Disjoint (R ∪ W) V₄ := Finset.disjoint_union_left.mpr ⟨hdisj_V₂V₄.mono_left hR_sub_V₂, hdisj_WV₄⟩
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    let Wmiss : Finset V := W \ S
    let Del : Finset α := Finset.univ.filter (fun u : α => ∃ x ∈ Wmiss, WReachFrom u.1 x)
    let RS : Finset α := Finset.univ.filter (fun u : α => u.1 ∈ S ∧ u ∉ Del)
    have hDel_le : Del.card ≤ Wmiss.card := by
      let f : α → V := fun u => if h : u ∈ Del then (Finset.mem_filter.mp h).2.choose else u.1
      have hsub : Del.image f ⊆ Wmiss := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        simp only [f, hu, ↓reduceDIte]; exact (Finset.mem_filter.mp hu).2.choose_spec.1
      have hinj : Set.InjOn f ↑Del := fun u₁ hu₁ u₂ hu₂ hEq => by
        simp only [f, Finset.mem_coe.mp hu₁, Finset.mem_coe.mp hu₂, ↓reduceDIte] at hEq
        exact Subtype.ext (hWReach_uniq (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2.choose_spec.2
          (hEq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2.choose_spec.2))
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
    have hRS_acyc : G.IsAcyclic RS := by
      intro u hu
      have hstep_lift : ∀ a b : α, G.stepIn RS a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b ⟨haRS, hbRS, hadj⟩
        have haS : a.1 ∈ S := (Finset.mem_filter.mp haRS).2.1
        have hbS : b.1 ∈ S := (Finset.mem_filter.mp hbRS).2.1
        have haNotDel : a ∉ Del := (Finset.mem_filter.mp haRS).2.2
        rcases hadj with hdir | ⟨x, hxW, hxb, _, _, x₀, hx₀W, hax₀, hwalk⟩
        · exact Relation.TransGen.single ⟨haS, hbS, hdir⟩
        · have hall_in_S : ∀ {y : V}, Relation.ReflTransGen (H.stepIn W) x₀ y → y ∈ S := by
            intro y hry; by_contra hyNotS
            exact haNotDel (Finset.mem_filter.mpr ⟨Finset.mem_univ a, y,
              Finset.mem_sdiff.mpr ⟨by cases hry with | refl => exact hx₀W | tail _ h => exact h.2.1, hyNotS⟩,
              a.2, by cases hry with | refl => exact hx₀W | tail _ h => exact h.2.1, x₀, hx₀W, hax₀, hry⟩)
          have hliftW : ∀ {y : V}, Relation.ReflTransGen (H.stepIn W) x₀ y →
              Relation.ReflTransGen (H.stepIn S) x₀ y := by
            intro y hry; induction hry with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q hrp hpq ih =>
              exact Relation.ReflTransGen.tail ih ⟨hall_in_S hrp, hall_in_S (Relation.ReflTransGen.tail hrp hpq), hpq.2.2⟩
          exact Relation.TransGen.tail (transGen_of_trans_reflTrans
            (Relation.TransGen.single ⟨haS, hall_in_S Relation.ReflTransGen.refl, hax₀⟩) (hliftW hwalk))
            ⟨hall_in_S hwalk, hbS, hxb⟩
      have hlift : ∀ {a b : α}, Relation.TransGen (G.stepIn RS) a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab; induction hab with
        | single h => exact hstep_lift _ _ h
        | tail _ h ih => exact ih.trans (hstep_lift _ _ h)
      exact hS_acyc u.1 (hlift hu)
    have hRS_le_R : RS.card ≤ R.card := by
      have h1 := hRα_max RS hRS_acyc
      have h2 : R.card = Rα.card := Finset.card_image_of_injective Rα Subtype.val_injective
      omega
    have hSV₂_le : (S ∩ V₂).card ≤ RS.card + Del.card := by
      have hsub : S ∩ V₂ ⊆ (RS ∪ Del).image Subtype.val := fun z hz => by
        rcases Finset.mem_inter.mp hz with ⟨hzS, hz2⟩
        by_cases hD : (⟨z, hz2⟩ : α) ∈ Del
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_right RS hD, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_left Del
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hD⟩), rfl⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (Finset.card_union_le RS Del)
    have hS_split : S.card = (S ∩ V₂).card + (S ∩ W).card + (S ∩ V₄).card := by
      have hEq : S = (S ∩ V₂) ∪ (S ∩ W) ∪ (S ∩ V₄) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hzS
          rcases Finset.mem_union.mp (hSH' hzS) with h1 | h4
          · rcases Finset.mem_union.mp h1 with h2 | hW
            · exact Or.inl (Or.inl ⟨hzS, h2⟩)
            · exact Or.inl (Or.inr ⟨hzS, hW⟩)
          · exact Or.inr ⟨hzS, h4⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint (S ∩ V₂) (S ∩ W) :=
        hdisj_V₂W.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd2 : Disjoint ((S ∩ V₂) ∪ (S ∩ W)) (S ∩ V₄) := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono Finset.inter_subset_right Finset.inter_subset_right,
          hdisj_WV₄.mono Finset.inter_subset_right Finset.inter_subset_right⟩
      conv_lhs => rw [hEq]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hW_split : (S ∩ W).card + Wmiss.card = W.card := by
      have h := Finset.card_sdiff_add_card_inter W S
      rw [Finset.inter_comm] at h; dsimp only [Wmiss]; omega
    have hSV₄_le : (S ∩ V₄).card ≤ V₄.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hholes_card : (V₂ \ (R ∪ B)).card ≤ (Finset.univ \ (Rα ∪ Bα)).card := by
    have hsub : V₂ \ (R ∪ B) ⊆ (Finset.univ \ (Rα ∪ Bα)).image Subtype.val := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hv2, hvNotRB⟩
      refine Finset.mem_image.mpr ⟨⟨v, hv2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvα => ?_⟩, rfl⟩
      rcases Finset.mem_union.mp hvα with hR | hB
      · exact hvNotRB (Finset.mem_union_left B (Finset.mem_image.mpr ⟨⟨v, hv2⟩, hR, rfl⟩))
      · exact hvNotRB (Finset.mem_union_right R (Finset.mem_image.mpr ⟨⟨v, hv2⟩, hB, rfl⟩))
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2h_le' : 2 * (Finset.univ \ (Rα ∪ Bα)).card ≤ G.loops.card := by convert h2h_le
  have h4h : 4 * (V₂ \ (R ∪ B)).card ≤ W.card := calc
    4 * (V₂ \ (R ∪ B)).card ≤ 4 * (Finset.univ \ (Rα ∪ Bα)).card := Nat.mul_le_mul_left 4 hholes_card
    _ = 2 * (2 * (Finset.univ \ (Rα ∪ Bα)).card) := by ring
    _ ≤ 2 * G.loops.card := Nat.mul_le_mul_left 2 h2h_le'
    _ ≤ W.card := hG_loops_le
  exact ⟨R, B, hR_sub_V₂, hB_sub_V₂, hB_acyc, hK'_acyc, hK'_max, h4h⟩

/-- **Theorem 1.2 (Master `2 ≤ d ≤ 9`, `Δ⁻_asym ≤ 5` Theorem, `HoleRotation.Digraph` Form):**
Under `Δ⁻(D) ≤ d` (`2 ≤ d ≤ 9`), `Δ⁻_asym(D) ≤ 5`, and no directed cycle of length `ℓ` with
`2 * ℓ < d` in `D.asym` on `d⁻_asym = 5` vertices, every minimum-size 2-QK satisfies
`2 * Q.card ≤ Fintype.card V`. -/
theorem deltaIn_le_nine_asym_le_five_hr (D : HoleRotation.Digraph V) {d : ℕ}
    (hd2 : 2 ≤ d) (hd9 : d ≤ 9)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d) (hΔa : ∀ v : V, D.asym.inDeg v ≤ 5)
    (hcyc_len : ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ < d →
      ∀ f : Fin ℓ → V, Function.Injective f →
        (∀ i : Fin ℓ, D.asym.inDeg (f i) = 5) →
        ¬ (∀ i : Fin ℓ, D.asym.adj (f i)
          (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩))) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
  obtain ⟨Q, hQ, hQ_min⟩ := exists_min_qk D
  obtain ⟨P, ex, _, _, _, hEq1, _, hAsymDegBound, hPrune⟩ :=
    dynamic_obligation_min_qk_pruning D hd2 hsf hΔ hQ hQ_min
  let A : Finset V := D.inNbrsSet Q
  let F : Finset V := Finset.univ \ D.closedIn Q
  let X : Finset V := Q \ P
  let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let δ : ℕ := A.card - P.card
  let y : ℕ := Z.card + δ
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  let c : ℕ := d - 1
  have hc1 : 1 ≤ c := by omega
  have hc8 : c ≤ 8 := by omega
  have hc_succ : c + 1 = d := by omega
  let H : HoleRotation.Digraph V := D.asym
  have hH_ori : H.IsOriented := D.asym_isOriented
  let Hv : Finset V := F.filter (fun v => 2 ≤ w v)
  let V₂ : Finset V := F.filter (fun v => w v = 2)
  let V₃ : Finset V := F.filter (fun v => w v = 3)
  let V₄ : Finset V := F.filter (fun v => w v = 4)
  have hAsymDegBound' : ∀ v ∈ F, 2 ≤ w v → D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v := hAsymDegBound
  have hHv_part : Hv = V₂ ∪ V₃ ∪ V₄ := by
    ext v; simp only [Hv, V₂, V₃, V₄, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvF, hw2⟩
      have hdeg := hAsymDegBound' v hvF hw2
      have h5 := hΔa v
      have hcases : w v = 2 ∨ w v = 3 ∨ w v = 4 := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hvF, h⟩)
      · exact Or.inl (Or.inr ⟨hvF, h⟩)
      · exact Or.inr ⟨hvF, h⟩
    · rintro ((⟨hvF, h⟩ | ⟨hvF, h⟩) | ⟨hvF, h⟩) <;> exact ⟨hvF, by omega⟩
  have hHin_le : ∀ v ∈ Hv, H.inDegOn Hv v + w v ≤ 4 := fun v hv => by
    have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
    have hw2 : 2 ≤ w v := (Finset.mem_filter.mp hv).2
    have h1 : D.asym.inDegOn Hv v ≤ D.asym.inDegOn F v := D.asym.inDegOn_mono (Finset.filter_subset _ F) v
    have h2 := hAsymDegBound' v hvF hw2
    have h5 := hΔa v
    change D.asym.inDegOn Hv v + w v ≤ 4; omega
  have hV₂_in : ∀ v ∈ V₂, H.inDegOn Hv v ≤ 2 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ hv))
    have := (Finset.mem_filter.mp hv).2; omega
  have hV₃_in : ∀ v ∈ V₃, H.inDegOn Hv v ≤ 1 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hv))
    have := (Finset.mem_filter.mp hv).2; omega
  have hV₄_in : ∀ v ∈ V₄, H.inDegOn Hv v = 0 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_right _ hv)
    have := (Finset.mem_filter.mp hv).2; omega
  let Cyc : Finset V := V₃.filter (fun v => Relation.TransGen (H.stepIn V₃) v v)
  let W : Finset V := V₃ \ Cyc
  let H' : Finset V := V₂ ∪ W ∪ V₄
  have hCyc_sub_V₃ : Cyc ⊆ V₃ := Finset.filter_subset _ V₃
  have hCyc_sub_Hv : Cyc ⊆ Hv := fun v hv => by
    rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (hCyc_sub_V₃ hv))
  have hH'_sub_Hv : H' ⊆ Hv := fun v hv => by
    rw [hHv_part]
    rcases Finset.mem_union.mp hv with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ h2)
      · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (Finset.mem_sdiff.mp hW).1)
    · exact Finset.mem_union_right _ h4
  have hCyc_unique_in : ∀ v ∈ Cyc, ∃! u : V, u ∈ Hv ∧ H.adj u v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvV₃, hcyc⟩
    have hex_u : ∃ u ∈ V₃, H.adj u v := by
      cases hcyc with | single h => exact ⟨v, hvV₃, h.2.2⟩ | tail _ h => exact ⟨_, h.1, h.2.2⟩
    rcases hex_u with ⟨u, huV₃, huv⟩
    have huHv : u ∈ Hv := by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ huV₃)
    refine ⟨u, ⟨huHv, huv⟩, fun u' ⟨hu'Hv, hu'v⟩ => ?_⟩
    by_contra hne
    have h2 : 2 ≤ H.inDegOn Hv v := by
      have hsub : ({u', u} : Finset V) ⊆ H.inNbrsOn Hv v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hu'Hv, hu'v⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨huHv, huv⟩
      calc 2 = ({u', u} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn Hv v := Finset.card_le_card hsub
    have := hV₃_in v hvV₃; omega
  have hCyc_deg5 : ∀ v ∈ Cyc, H.inDeg v = 5 := fun v hv => by
    have hvV₃ : v ∈ V₃ := hCyc_sub_V₃ hv
    have hvF : v ∈ F := (Finset.mem_filter.mp hvV₃).1
    have hwv : w v = 3 := (Finset.mem_filter.mp hvV₃).2
    obtain ⟨u, ⟨huHv, huv⟩, _⟩ := hCyc_unique_in v hv
    have h1 : 1 ≤ D.asym.inDegOn F v := Finset.card_pos.mpr
      ⟨u, D.asym.mem_inNbrsOn.mpr ⟨(Finset.mem_filter.mp huHv).1, huv⟩⟩
    have h2 := hAsymDegBound' v hvF (by omega)
    have h5 := hΔa v; change D.asym.inDeg v = 5; omega
  have hCyc_pred_in_Cyc : ∀ v ∈ Cyc, ∀ u ∈ Hv, H.adj u v → u ∈ Cyc := fun v hv u huHv huv => by
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have huniq := (hCyc_unique_in v hv).choose_spec
    have hex_in_cyc : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv => exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex_in_cyc with ⟨w', hwCyc, hwv⟩
    exact ((huniq.2 u ⟨huHv, huv⟩).trans (huniq.2 w' ⟨hCyc_sub_Hv hwCyc, hwv⟩).symm) ▸ hwCyc
  let predCyc : {v // v ∈ Cyc} → {v // v ∈ Cyc} := fun v =>
    ⟨(hCyc_unique_in v.1 v.2).choose,
      hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_unique_in v.1 v.2).choose_spec.1.1
        (hCyc_unique_in v.1 v.2).choose_spec.1.2⟩
  have hpred_adj : ∀ v : {v // v ∈ Cyc}, H.adj (predCyc v).1 v.1 := fun v =>
    (hCyc_unique_in v.1 v.2).choose_spec.1.2
  have hpred_surj : Function.Surjective predCyc := fun u => by
    have hcyc := (Finset.mem_filter.mp u.2).2
    have hex_out : ∃ v ∈ Cyc, H.adj u.1 v := by
      obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hcyc
      have h1 : H.stepIn V₃ u.1 (f 1) := by rw [← hf0]; exact hfstep 0 hk
      have hf1_cyc : Relation.TransGen (H.stepIn V₃) (f 1) (f 1) := by
        by_cases hk1 : k = 1
        · subst hk1; rw [hfk] at h1; exact False.elim (H.loopless _ h1.2.2)
        · have hback : Relation.TransGen (H.stepIn V₃) (f 1) u.1 := by
            rw [HoleRotation.Digraph.transGen_iff_exists_walk]
            refine ⟨k - 1, fun i => f (i + 1), by omega, rfl, ?_, fun i hi => hfstep (i + 1) (by omega)⟩
            dsimp only; rw [show k - 1 + 1 = k by omega, hfk]
          exact Relation.TransGen.tail hback h1
      exact ⟨f 1, Finset.mem_filter.mpr ⟨h1.2.1, hf1_cyc⟩, h1.2.2⟩
    rcases hex_out with ⟨v, hvCyc, huv⟩
    exact ⟨⟨v, hvCyc⟩, Subtype.ext (((hCyc_unique_in v hvCyc).choose_spec.2 u.1 ⟨hCyc_sub_Hv u.2, huv⟩).symm)⟩
  let predEquiv : Equiv.Perm {v // v ∈ Cyc} :=
    Equiv.ofBijective predCyc ⟨Finite.injective_iff_surjective.mpr hpred_surj, hpred_surj⟩
  let succCyc : Equiv.Perm {v // v ∈ Cyc} := predEquiv.symm
  have hsucc_adj : ∀ u : {v // v ∈ Cyc}, H.adj u.1 (succCyc u).1 := fun u => by
    have h := hpred_adj (succCyc u)
    have hinv : predCyc (succCyc u) = u := predEquiv.apply_symm_apply u
    rwa [hinv] at h
  let orb (v : {v // v ∈ Cyc}) : Finset V :=
    Cyc.filter (fun w' => ∃ hw : w' ∈ Cyc, ∃ k : ℕ, (succCyc^[k]) v = ⟨w', hw⟩)
  have horb_self : ∀ v : {v // v ∈ Cyc}, v.1 ∈ orb v := fun v => Finset.mem_filter.mpr ⟨v.2, v.2, 0, rfl⟩
  have horb_sub_Cyc : ∀ v, orb v ⊆ Cyc := fun v => Finset.filter_subset _ Cyc
  have horb_closed_succ : ∀ (v u : {v // v ∈ Cyc}), u.1 ∈ orb v → (succCyc u).1 ∈ orb v := fun v u hu => by
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, k, hk⟩
    exact Finset.mem_filter.mpr ⟨(succCyc u).2, (succCyc u).2, k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have horb_eq_or_disj : ∀ (v₁ v₂ : {v // v ∈ Cyc}), orb v₁ = orb v₂ ∨ Disjoint (orb v₁) (orb v₂) := fun v₁ v₂ => by
    by_cases hdisj : Disjoint (orb v₁) (orb v₂)
    · exact Or.inr hdisj
    · left; rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz1, hz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨_, k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨_, k₂, hk₂⟩
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm succCyc v₁ k₁
      obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm succCyc v₂ k₂
      rw [hk₁] at hm₁; rw [hk₂] at hm₂
      ext w'; simp only [orb, Finset.mem_filter]
      exact ⟨fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₁ + k₂, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₂, hm₁, hk]⟩,
        fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₂ + k₁, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hm₂, hk]⟩⟩
  let orbits : Finset (Finset V) := (Finset.univ : Finset {v // v ∈ Cyc}).image orb
  have horbits_disj : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id := fun O₁ hO₁ O₂ hO₂ hne => by
    rcases Finset.mem_image.mp hO₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨v₂, _, rfl⟩
    exact (horb_eq_or_disj v₁ v₂).resolve_left hne
  have horbits_biUnion : orbits.biUnion id = Cyc := by
    ext v; simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, hv⟩ => horb_sub_Cyc u hv, fun hv => ⟨orb ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, horb_self ⟨v, hv⟩⟩⟩
  have horbits_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact ⟨v.1, horb_self v⟩
  have horbits_card3 : ∀ O ∈ orbits, 3 ≤ O.card := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    let v₁ := succCyc v; let v₂ := succCyc v₁
    have h01 : v.1 ≠ v₁.1 := fun h => H.loopless v.1 (by have := hsucc_adj v; rwa [← h] at this)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (by have := hsucc_adj v₁; rwa [← h] at this)
    have h02 : v.1 ≠ v₂.1 := fun h => hH_ori v.1 v₁.1 (hsucc_adj v) (by have := hsucc_adj v₁; rwa [← h] at this)
    have hsub : ({v.1, v₁.1, v₂.1} : Finset V) ⊆ orb v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact horb_self v
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact horb_closed_succ v v (horb_self v)
        · rw [Finset.mem_singleton.mp hz2]; exact horb_closed_succ v v₁ (horb_closed_succ v v (horb_self v))
    have hc3 : ({v.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    exact hc3 ▸ Finset.card_le_card hsub
  have horbits_len_ge : ∀ O ∈ orbits, d ≤ 2 * O.card := by
    intro O hO; by_contra hlt; push Not at hlt
    rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
    have hex_per : ∃ p : ℕ, 0 < p ∧ (succCyc^[p]) v₀ = v₀ := perm_exists_period succCyc v₀
    let p : ℕ := Nat.find hex_per
    have hp_pos : 0 < p := (Nat.find_spec hex_per).1
    have hp_eq : (succCyc^[p]) v₀ = v₀ := (Nat.find_spec hex_per).2
    have hmin_per : ∀ q : ℕ, 0 < q → q < p → (succCyc^[q]) v₀ ≠ v₀ := fun q hq0 hqp hqeq =>
      Nat.find_min hex_per hqp ⟨hq0, hqeq⟩
    let f : Fin p → V := fun i => ((succCyc^[i.val]) v₀).1
    have hf_inj : Function.Injective f := fun i j hij => by
      have hsub_eq : (succCyc^[i.val]) v₀ = (succCyc^[j.val]) v₀ := Subtype.ext hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt' | hgt'
      · exact hmin_per (j.val - i.val) (by omega) (by omega) (by
          apply succCyc.injective.iterate i.val
          rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]; exact hsub_eq.symm)
      · exact hmin_per (i.val - j.val) (by omega) (by omega) (by
          apply succCyc.injective.iterate j.val
          rw [← Function.iterate_add_apply, show j.val + (i.val - j.val) = i.val by omega]; exact hsub_eq)
    have hp_eq_card : p = (orb v₀).card := by
      have himg : (Finset.univ : Finset (Fin p)).image f = orb v₀ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, orb, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨((succCyc^[i.val]) v₀).2, ((succCyc^[i.val]) v₀).2, i.val, rfl⟩
        · rintro ⟨_, _, k, hk⟩
          have hmod_eq : ∀ n : ℕ, (succCyc^[n]) v₀ = (succCyc^[n % p]) v₀ := fun n => by
            have hmul : ∀ q : ℕ, (succCyc^[q * p]) v₀ = v₀ := fun q => by
              induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp_eq, ih]
            conv_lhs => rw [← Nat.div_add_mod n p]
            rw [add_comm, Function.iterate_add_apply, mul_comm, hmul (n / p)]
          exact ⟨⟨k % p, Nat.mod_lt k hp_pos⟩, by dsimp only [f]; rw [← hmod_eq k, hk]⟩
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hf_deg : ∀ i : Fin p, D.asym.inDeg (f i) = 5 := fun i => hCyc_deg5 _ ((succCyc^[i.val]) v₀).2
    have hf_cyc : ∀ i : Fin p, D.asym.adj (f i)
        (f ⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩) := by
      intro i; dsimp only [f]
      by_cases hlast : i.val + 1 < p
      · rw [Nat.mod_eq_of_lt hlast, Function.iterate_succ_apply']; exact hsucc_adj _
      · have hlast' : i.val + 1 = p := by omega
        rw [hlast', Nat.mod_self, Function.iterate_zero_apply]
        have hstep : succCyc ((succCyc^[i.val]) v₀) = v₀ := by
          calc succCyc ((succCyc^[i.val]) v₀)
              = (succCyc^[i.val + 1]) v₀ := (Function.iterate_succ_apply' succCyc i.val v₀).symm
            _ = (succCyc^[p]) v₀ := by rw [hlast']
            _ = v₀ := hp_eq
        conv_rhs => rw [← hstep]
        exact hsucc_adj ((succCyc^[i.val]) v₀)
    exact hcyc_len p hp_pos (by omega) f hf_inj hf_deg hf_cyc
  let rep (O : Finset V) (hO : O ∈ orbits) : V := (horbits_ne O hO).choose
  have hrep_mem : ∀ O (hO : O ∈ orbits), rep O hO ∈ O := fun O hO => (horbits_ne O hO).choose_spec
  let Reps : Finset V := orbits.attach.image (fun O => rep O.1 O.2)
  have hReps_inter : ∀ O (hO : O ∈ orbits), O ∩ Reps = {rep O hO} := fun O hO => by
    ext z; simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hzO, ⟨O', hO'⟩, h⟩ => by
        subst h; by_cases hEq : O' = O
        · subst hEq; rfl
        · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO),
      fun h => by subst h; exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩⟩
  have hW_acyc : H.IsAcyclic W := fun v hv => by
    have hvW : v ∈ W := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hlift : ∀ {a b}, Relation.TransGen (H.stepIn W) a b → Relation.TransGen (H.stepIn V₃) a b := by
      intro a b h; induction h with
      | single hxy => exact Relation.TransGen.single ⟨(Finset.mem_sdiff.mp hxy.1).1, (Finset.mem_sdiff.mp hxy.2.1).1, hxy.2.2⟩
      | tail _ hbc ih => exact Relation.TransGen.tail ih ⟨(Finset.mem_sdiff.mp hbc.1).1, (Finset.mem_sdiff.mp hbc.2.1).1, hbc.2.2⟩
    exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvW).1, hlift hv⟩)
  have hdisj_V₂W : Disjoint V₂ W := Finset.disjoint_left.mpr fun z h2 hW => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; omega
  have hdisj_V₂V₄ : Disjoint V₂ V₄ := Finset.disjoint_left.mpr fun z h2 h4 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
  have hdisj_WV₄ : Disjoint W V₄ := Finset.disjoint_left.mpr fun z hW h4 => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; have := (Finset.mem_filter.mp h4).2; omega
  obtain ⟨R, B, hR_sub_V₂, _, hB_acyc, hK'_acyc, hK'_max, h4h_le_W⟩ :=
    heavy_two_color_target H hH_ori Hv V₂ W V₄
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ hv))
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (Finset.mem_sdiff.mp hv).1))
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_right _ hv)
      hdisj_V₂W hdisj_V₂V₄ hdisj_WV₄ hV₂_in (fun v hv => hV₃_in v (Finset.mem_sdiff.mp hv).1) hV₄_in hW_acyc
  let h : ℕ := (V₂ \ (R ∪ B)).card
  let K' : Finset V := R ∪ W ∪ V₄
  let K : Finset V := K' ∪ (Cyc \ Reps)
  have hK_sub_F : K ⊆ F := fun v hv => by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact (Finset.mem_filter.mp (hH'_sub_Hv (by
        rcases Finset.mem_union.mp hv1 with h1 | h4
        · rcases Finset.mem_union.mp h1 with hR | hW
          · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
          · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
        · exact Finset.mem_union_right _ h4))).1
    · exact (Finset.mem_filter.mp (hCyc_sub_Hv (Finset.mem_sdiff.mp hv2).1)).1
  have hK_acyc : H.IsAcyclic K := by
    have hCyc_no_reps_acyc : H.IsAcyclic (Cyc \ Reps) := fun v hv => by
      have hvC : v ∈ Cyc :=
        (Finset.mem_sdiff.mp (by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1)).1
      have hpred_closed : ∀ (x : {z // z ∈ Cyc}),
          Relation.TransGen (H.stepIn (Cyc \ Reps)) x.1 x.1 →
          Relation.TransGen (H.stepIn (Cyc \ Reps)) (predEquiv x).1 (predEquiv x).1 := fun x hx => by
        cases hx with
        | single h => exact False.elim (H.loopless _ h.2.2)
        | @tail y _ hxy hyx =>
          have hy_eq : y = (predEquiv x).1 :=
            (hCyc_unique_in x.1 x.2).choose_spec.2 y ⟨hCyc_sub_Hv (Finset.mem_sdiff.mp hyx.1).1, hyx.2.2⟩
          exact hy_eq ▸ Relation.TransGen.head hyx hxy
      have hback : ∀ n : ℕ, ((predEquiv^[n]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := by
        have hcyc_n : ∀ n : ℕ, Relation.TransGen (H.stepIn (Cyc \ Reps))
            ((predEquiv^[n]) ⟨v, hvC⟩).1 ((predEquiv^[n]) ⟨v, hvC⟩).1 := fun n => by
          induction n with | zero => exact hv | succ n ih => rw [Function.iterate_succ_apply']; exact hpred_closed _ ih
        intro n; cases hcyc_n n with | single h => exact h.1 | tail _ h => exact h.2.1
      have horb_mem : orb ⟨v, hvC⟩ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
      rcases (Finset.mem_filter.mp (hrep_mem (orb ⟨v, hvC⟩) horb_mem)).2 with ⟨_, k, hk⟩
      obtain ⟨m, _, hbwd⟩ := perm_iter_symm succCyc ⟨v, hvC⟩ k
      have hnotRep : ((predEquiv^[m]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := hback m
      rw [Equiv.symm_symm predEquiv, hk] at hbwd; rw [hbwd] at hnotRep
      exact (Finset.mem_sdiff.mp hnotRep).2
        (Finset.mem_image.mpr ⟨⟨orb ⟨v, hvC⟩, horb_mem⟩, Finset.mem_attach _ _, rfl⟩)
    dsimp only [K]; rw [Finset.union_comm]
    refine isAcyclic_union_of_no_back_arcs H hCyc_no_reps_acyc hK'_acyc fun b hb a ha hadj => ?_
    have hbH' : b ∈ H' := by
      rcases Finset.mem_union.mp hb with h1 | h4
      · rcases Finset.mem_union.mp h1 with hR | hW
        · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
        · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
      · exact Finset.mem_union_right _ h4
    have hbCyc : b ∈ Cyc := hCyc_pred_in_Cyc a (Finset.mem_sdiff.mp ha).1 b (hH'_sub_Hv hbH') hadj
    rcases Finset.mem_union.mp hbH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (hCyc_sub_V₃ hbCyc)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hbCyc
    · have := (Finset.mem_filter.mp h4).2
      have := (Finset.mem_filter.mp (hCyc_sub_V₃ hbCyc)).2; omega
  obtain ⟨R₀, hR₀, hK_cov⟩ := target_lemma_on_asym_acyclic D F K hK_sub_F hK_acyc
  let D₀ : Finset V := T ∩ D.closedInOn F R₀
  let E : ℕ := ∑ v ∈ D₀, (w v - 1)
  let I_R₀ : Finset V := T ∩ D.inNbrsOnSet F R₀
  let I_R₀T : Finset V := T ∩ D.inNbrsOnSet F (R₀ ∩ T)
  let τ : ℕ := I_R₀.card
  let σ : ℕ := I_R₀T.card
  let M : Finset V := H' \ D.closedInOn F R₀
  have hK'_cov : K' ⊆ D.closedInOn F R₀ := Finset.subset_union_left.trans hK_cov
  have hM_sub_V₂ : M ⊆ V₂ := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvH', hvNotB⟩
    rcases Finset.mem_union.mp hvH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · exact h2
      · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R hW))))
    · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_right _ h4)))
  have hEq9 : M.card ≤ (K' ∩ I_R₀).card + h := by
    let U_test : Finset V := (K' ∩ R₀) ∪ (M ∩ B)
    have hU_sub_H' : U_test ⊆ H' := Finset.union_subset
      (Finset.inter_subset_left.trans fun v hv => by
        rcases Finset.mem_union.mp hv with h1 | h4
        · rcases Finset.mem_union.mp h1 with hR | hW
          · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
          · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
        · exact Finset.mem_union_right _ h4)
      (Finset.inter_subset_left.trans Finset.sdiff_subset)
    have hU_acyc : H.IsAcyclic U_test :=
      isAcyclic_union_of_no_back_arcs H
        (H.isAcyclic_of_isIndep fun a ha b hb hadj =>
          hR₀.2.1 a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hadj.1)
        (hB_acyc.mono Finset.inter_subset_right)
        (fun b hb a ha hadj => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
          (D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (hM_sub_V₂ (Finset.mem_inter.mp hb).1)).1,
            Or.inr ⟨a, (Finset.mem_inter.mp ha).2, hadj.1⟩⟩))
    have hU_disj : Disjoint (K' ∩ R₀) (M ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
        (D.mem_closedInOn.mpr ⟨hR₀.1 (Finset.mem_inter.mp h1).2, Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hU_le : (K' ∩ R₀).card + (M ∩ B).card ≤ K'.card := by
      rw [← Finset.card_union_of_disjoint hU_disj]; exact hK'_max U_test hU_sub_H' hU_acyc
    have hK'_T : K' ⊆ T := fun v hv => by
      have hvHv : v ∈ Hv := hH'_sub_Hv (by
        rcases Finset.mem_union.mp hv with h1 | h4
        · rcases Finset.mem_union.mp h1 with hR | hW
          · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
          · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
        · exact Finset.mem_union_right _ h4)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvHv).1, by have := (Finset.mem_filter.mp hvHv).2; omega⟩
    have hK'_split : K'.card = (K' ∩ R₀).card + (K' ∩ I_R₀).card := by
      have hunion : K' = (K' ∩ R₀) ∪ (K' ∩ I_R₀) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, I_R₀, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
        exact ⟨fun hvK' => by
            rcases (D.mem_closedInOn.mp (hK'_cov hvK')).2 with hvR₀ | ⟨r, hrR₀, hvr⟩
            · exact Or.inl ⟨hvK', hvR₀⟩
            · exact Or.inr ⟨hvK', hK'_T hvK', (Finset.mem_filter.mp (hK'_T hvK')).1, r, hrR₀, hvr⟩,
          fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have hdisj : Disjoint (K' ∩ R₀) (K' ∩ I_R₀) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2).2 with ⟨r, hr, hvr⟩
        exact hR₀.2.1 v (Finset.mem_inter.mp h1).2 r hr hvr
      conv_lhs => rw [hunion]; exact Finset.card_union_of_disjoint hdisj
    have hM_sdiff_le : (M \ B).card ≤ h := Finset.card_le_card fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvM, hvNotB⟩
      refine Finset.mem_sdiff.mpr ⟨hM_sub_V₂ hvM, fun hvRB => ?_⟩
      rcases Finset.mem_union.mp hvRB with hvR | hvB
      · exact (Finset.mem_sdiff.mp hvM).2 (hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_left W hvR)))
      · exact hvNotB hvB
    have hM_split := Finset.card_sdiff_add_card_inter M B
    omega
  have hH'_disj_Cyc : Disjoint H' Cyc := Finset.disjoint_left.mpr fun v hvH' hvC => by
    rcases Finset.mem_union.mp hvH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (hCyc_sub_V₃ hvC)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hvC
    · have := (Finset.mem_filter.mp h4).2
      have := (Finset.mem_filter.mp (hCyc_sub_V₃ hvC)).2; omega
  have horbit_credit : ∀ O ∈ orbits,
      c * (2 * O.card) ≤
        (c + 1) * (∑ v ∈ O ∩ D₀, (w v - 1)) + c * (O ∩ I_R₀).card + (O ∩ I_R₀T).card := by
    intro O hO
    have hO_Cyc : O ⊆ Cyc := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v
    have hO_V₃ : O ⊆ V₃ := hO_Cyc.trans hCyc_sub_V₃
    have hO_T : O ⊆ T := fun v hv => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (hO_V₃ hv)).1, by have := (Finset.mem_filter.mp (hO_V₃ hv)).2; omega⟩
    have hEO : ∑ v ∈ O ∩ D₀, (w v - 1) = 2 * (O ∩ D₀).card := by
      have hterm : ∀ v ∈ O ∩ D₀, w v - 1 = 2 := fun v hv => by
        have hwv : w v = 3 := (Finset.mem_filter.mp (hO_V₃ (Finset.mem_inter.mp hv).1)).2
        change (X.filter (fun x => ex x = v)).card = 3 at hwv
        change (X.filter (fun x => ex x = v)).card - 1 = 2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hO_card3 : 3 ≤ O.card := horbits_card3 O hO
    have hO_len : c + 1 ≤ 2 * O.card := hc_succ.symm ▸ horbits_len_ge O hO
    by_cases hfull : O ⊆ D₀
    · rw [Finset.inter_eq_left.mpr hfull] at hEO ⊢; rw [hEO]; nlinarith
    · let x₀ := rep O hO
      have hx₀_O : x₀ ∈ O := hrep_mem O hO
      have hrest_D₀ : O.erase x₀ ⊆ D₀ := fun v hv => by
        have hvO : v ∈ O := (Finset.mem_erase.mp hv).2
        have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
          (Finset.mem_singleton.mp (by rw [← hReps_inter O hO]; exact Finset.mem_inter.mpr ⟨hvO, hr⟩))
        exact Finset.mem_inter.mpr
          ⟨hO_T hvO, hK_cov (Finset.mem_union_right K' (Finset.mem_sdiff.mpr ⟨hO_Cyc hvO, hvNotRep⟩))⟩
      have hx₀_notD₀ : x₀ ∉ D₀ := fun hx₀D₀ => hfull fun v hv => by
        by_cases hvx : v = x₀; · exact hvx ▸ hx₀D₀
        · exact hrest_D₀ (Finset.mem_erase.mpr ⟨hvx, hv⟩)
      have hOD₀_card : (O ∩ D₀).card = O.card - 1 := by
        have hEq : O ∩ D₀ = O.erase x₀ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hvO, hvD₀⟩ => ⟨fun h => hx₀_notD₀ (h ▸ hvD₀), hvO⟩,
            fun ⟨hvx, hvO⟩ => ⟨hvO, hrest_D₀ (Finset.mem_erase.mpr ⟨hvx, hvO⟩)⟩⟩
        rw [hEq, Finset.card_erase_of_mem hx₀_O]
      let x₀' : {z // z ∈ Cyc} := ⟨x₀, hO_Cyc hx₀_O⟩
      let x₁' := succCyc x₀'; let x₂' := succCyc x₁'
      have hx₁_O : x₁'.1 ∈ O := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_closed_succ v x₀' hx₀_O
      have hx₂_O : x₂'.1 ∈ O := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_closed_succ v x₁' hx₁_O
      have h01 : x₀ ≠ x₁'.1 := fun h => H.loopless x₀ (by have := hsucc_adj x₀'; rwa [← h] at this)
      have h12 : x₁'.1 ≠ x₂'.1 := fun h => H.loopless x₁'.1 (by have := hsucc_adj x₁'; rwa [← h] at this)
      have h02 : x₀ ≠ x₂'.1 := fun h => hH_ori x₀ x₁'.1 (hsucc_adj x₀') (by have := hsucc_adj x₁'; rwa [← h] at this)
      have hx₁_D₀ : x₁'.1 ∈ D₀ := hrest_D₀ (Finset.mem_erase.mpr ⟨h01.symm, hx₁_O⟩)
      have hx₂_D₀ : x₂'.1 ∈ D₀ := hrest_D₀ (Finset.mem_erase.mpr ⟨h02.symm, hx₂_O⟩)
      have hx₁_notR₀ : x₁'.1 ∉ R₀ := fun hx₁R₀ =>
        hx₀_notD₀ (Finset.mem_inter.mpr ⟨hO_T hx₀_O,
          D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₀_O)).1, Or.inr ⟨x₁'.1, hx₁R₀, (hsucc_adj x₀').1⟩⟩⟩)
      have hx₁_IR₀ : x₁'.1 ∈ O ∩ I_R₀ := by
        rcases (D.mem_closedInOn.mp (Finset.mem_inter.mp hx₁_D₀).2).2 with h | ⟨r, hr, hxr⟩
        · exact False.elim (hx₁_notR₀ h)
        · exact Finset.mem_inter.mpr ⟨hx₁_O, Finset.mem_inter.mpr ⟨hO_T hx₁_O,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₁_O)).1, r, hr, hxr⟩⟩⟩
      have hmul : 2 * (O.card - 1) + 2 = 2 * O.card := by omega
      by_cases hx₂R₀ : x₂'.1 ∈ R₀
      · have hx₁_IR₀T : x₁'.1 ∈ O ∩ I_R₀T := Finset.mem_inter.mpr ⟨hx₁_O, Finset.mem_inter.mpr
          ⟨hO_T hx₁_O, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₁_O)).1,
            x₂'.1, Finset.mem_inter.mpr ⟨hx₂R₀, hO_T hx₂_O⟩, (hsucc_adj x₁').1⟩⟩⟩
        have hτ1 : 1 ≤ (O ∩ I_R₀).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IR₀⟩
        have hσ1 : 1 ≤ (O ∩ I_R₀T).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IR₀T⟩
        rw [hEO, hOD₀_card]; nlinarith
      · have hx₂_IR₀ : x₂'.1 ∈ O ∩ I_R₀ := by
          rcases (D.mem_closedInOn.mp (Finset.mem_inter.mp hx₂_D₀).2).2 with h | ⟨r, hr, hxr⟩
          · exact False.elim (hx₂R₀ h)
          · exact Finset.mem_inter.mpr ⟨hx₂_O, Finset.mem_inter.mpr ⟨hO_T hx₂_O,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₂_O)).1, r, hr, hxr⟩⟩⟩
        have hτ2 : 2 ≤ (O ∩ I_R₀).card := by
          have hsub : ({x₁'.1, x₂'.1} : Finset V) ⊆ O ∩ I_R₀ := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact hx₁_IR₀
            · rw [Finset.mem_singleton.mp hz1]; exact hx₂_IR₀
          exact (Finset.card_pair h12).symm ▸ Finset.card_le_card hsub
        rw [hEO, hOD₀_card]; nlinarith
  have hH'_credit : c * (∑ v ∈ H', (w v - 1)) ≤
      (c + 1) * (∑ v ∈ H' ∩ D₀, (w v - 1)) + c * (H' ∩ I_R₀).card := by
    have hw2_sub : ∀ v ∈ V₂, w v - 1 = 1 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hwW_sub : ∀ v ∈ W, w v - 1 = 2 := fun v hv => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; omega
    have hw4_sub : ∀ v ∈ V₄, w v - 1 = 3 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hL_H' : ∑ v ∈ H', (w v - 1) = V₂.card + 2 * W.card + 3 * V₄.card := by
      have hd2' : Disjoint (V₂ ∪ W) V₄ := Finset.disjoint_union_left.mpr ⟨hdisj_V₂V₄, hdisj_WV₄⟩
      rw [Finset.sum_union hd2', Finset.sum_union hdisj_V₂W,
        Finset.sum_congr rfl hw2_sub, Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
      simp [mul_comm]
    have hE_H' : ∑ v ∈ H' ∩ D₀, (w v - 1) = (V₂.card - M.card) + 2 * W.card + 3 * V₄.card := by
      have hH'_T : H' ⊆ T := fun v hv => by
        have hvHv := hH'_sub_Hv hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvHv).1, by have := (Finset.mem_filter.mp hvHv).2; omega⟩
      have hEq : H' ∩ D₀ = (V₂ \ M) ∪ W ∪ V₄ := by
        ext v; simp only [D₀, M, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvH', _, hvB⟩
          rcases Finset.mem_union.mp hvH' with h1 | h4
          · rcases Finset.mem_union.mp h1 with h2 | hW
            · exact Or.inl (Or.inl ⟨h2, fun h => h.2 hvB⟩)
            · exact Or.inl (Or.inr hW)
          · exact Or.inr h4
        · rintro ((⟨h2, hNotM⟩ | hW) | h4)
          · have hvH' : v ∈ H' := Finset.mem_union_left V₄ (Finset.mem_union_left W h2)
            exact ⟨hvH', hH'_T hvH', by by_contra hnb; exact hNotM ⟨hvH', hnb⟩⟩
          · have hvH' : v ∈ H' := Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
            exact ⟨hvH', hH'_T hvH', hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R hW))⟩
          · have hvH' : v ∈ H' := Finset.mem_union_right _ h4
            exact ⟨hvH', hH'_T hvH', hK'_cov (Finset.mem_union_right _ h4)⟩
      have hd1 : Disjoint (V₂ \ M) W := hdisj_V₂W.mono_left Finset.sdiff_subset
      have hd2' : Disjoint ((V₂ \ M) ∪ W) V₄ := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono_left Finset.sdiff_subset, hdisj_WV₄⟩
      rw [hEq, Finset.sum_union hd2', Finset.sum_union hd1,
        Finset.sum_congr rfl (fun v hv => hw2_sub v (Finset.mem_sdiff.mp hv).1),
        Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
      simp [Finset.card_sdiff_of_subset hM_sub_V₂, mul_comm]
    have hτ_H' : (K' ∩ I_R₀).card ≤ (H' ∩ I_R₀).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right fun v hv => by
        rcases Finset.mem_union.mp hv with h1 | h4
        · rcases Finset.mem_union.mp h1 with hR | hW
          · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
          · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
        · exact Finset.mem_union_right _ h4)
    have hM_le_V₂ : M.card ≤ V₂.card := Finset.card_le_card hM_sub_V₂
    have hM_split : (V₂.card - M.card) + M.card = V₂.card := Nat.sub_add_cancel hM_le_V₂
    have hch : c * h ≤ 2 * W.card := by nlinarith
    rw [hL_H', hE_H']; nlinarith
  have hHv_eq : Hv = H' ∪ Cyc := by
    ext v; simp only [hHv_part, H', W, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h2 | h3) | h4)
      · exact Or.inl (Or.inl (Or.inl h2))
      · by_cases hc : v ∈ Cyc
        · exact Or.inr hc
        · exact Or.inl (Or.inl (Or.inr ⟨h3, hc⟩))
      · exact Or.inl (Or.inr h4)
    · rintro (((h2 | ⟨h3, _⟩) | h4) | hc)
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4
      · exact Or.inl (Or.inr (hCyc_sub_V₃ hc))
  have hL_eq : L = (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, 2 * O.card := by
    have hL_Hv : L = ∑ v ∈ Hv, (w v - 1) := by
      symm
      refine Finset.sum_subset (fun v hv => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (fun v hvT hvNotHv => ?_)
      have hlt2 : ¬ 2 ≤ w v := fun h2 => hvNotHv (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvT).1, h2⟩)
      have hw1 : 0 < w v := (Finset.mem_filter.mp hvT).2; omega
    rw [hL_Hv, hHv_eq, Finset.sum_union hH'_disj_Cyc]
    congr 1; rw [← horbits_biUnion, Finset.sum_biUnion horbits_disj]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hO_V₃ : O ⊆ V₃ := (by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v : O ⊆ Cyc).trans hCyc_sub_V₃
    have hterm : ∀ v ∈ O, w v - 1 = 2 := fun v hv => by
      have hwv : w v = 3 := (Finset.mem_filter.mp (hO_V₃ hv)).2
      change (X.filter (fun x => ex x = v)).card = 3 at hwv
      change (X.filter (fun x => ex x = v)).card - 1 = 2; omega
    simp only [id_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_ge : (∑ v ∈ H' ∩ D₀, (w v - 1)) + ∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1) ≤ E := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ D₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_HC : Disjoint (H' ∩ D₀) (orbits.biUnion (fun O => O ∩ D₀)) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
        exact Finset.disjoint_left.mp hH'_disj_Cyc (Finset.mem_inter.mp h1).1
          (by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩)
    rw [← Finset.sum_biUnion hdisj_O, ← Finset.sum_union hdisj_HC]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hτ_ge : (H' ∩ I_R₀).card + ∑ O ∈ orbits, (O ∩ I_R₀).card ≤ τ := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ I_R₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_HC : Disjoint (H' ∩ I_R₀) (orbits.biUnion (fun O => O ∩ I_R₀)) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
        exact Finset.disjoint_left.mp hH'_disj_Cyc (Finset.mem_inter.mp h1).1
          (by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩)
    rw [← Finset.card_biUnion hdisj_O, ← Finset.card_union_of_disjoint hdisj_HC]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hσ_ge : ∑ O ∈ orbits, (O ∩ I_R₀T).card ≤ σ := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ I_R₀T) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisj_O]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  let EO := ∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1)
  let τO := ∑ O ∈ orbits, (O ∩ I_R₀).card
  let σO := ∑ O ∈ orbits, (O ∩ I_R₀T).card
  have horbits_sum : ∑ O ∈ orbits, c * (2 * O.card) ≤ (c + 1) * EO + c * τO + σO := by
    calc ∑ O ∈ orbits, c * (2 * O.card)
        ≤ ∑ O ∈ orbits, ((c + 1) * (∑ v ∈ O ∩ D₀, (w v - 1)) + c * (O ∩ I_R₀).card + (O ∩ I_R₀T).card) :=
          Finset.sum_le_sum horbit_credit
      _ = (c + 1) * EO + c * τO + σO := by
            simp only [EO, τO, σO, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcL_le : c * L ≤ (c + 1) * E + c * τ + σ := by
    have hcL_eq : c * L = c * (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, c * (2 * O.card) := by
      rw [hL_eq, mul_add]; congr 1; exact Finset.mul_sum _ _ _
    have h1 : (c + 1) * ((∑ v ∈ H' ∩ D₀, (w v - 1)) + EO) ≤ (c + 1) * E := Nat.mul_le_mul_left (c + 1) hE_ge
    have h2 : c * ((H' ∩ I_R₀).card + τO) ≤ c * τ := Nat.mul_le_mul_left c hτ_ge
    rw [mul_add] at h1 h2
    calc c * L
        = c * (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, c * (2 * O.card) := hcL_eq
      _ ≤ ((c + 1) * (∑ v ∈ H' ∩ D₀, (w v - 1)) + c * (H' ∩ I_R₀).card) +
          ((c + 1) * EO + c * τO + σO) := Nat.add_le_add hH'_credit horbits_sum
      _ = ((c + 1) * (∑ v ∈ H' ∩ D₀, (w v - 1)) + (c + 1) * EO) +
          (c * (H' ∩ I_R₀).card + c * τO) + σO := by ring
      _ ≤ (c + 1) * E + c * τ + σ := Nat.add_le_add (Nat.add_le_add h1 h2) hσ_ge
  obtain ⟨_, _, _, _, _, _, hPrune14⟩ := hPrune R₀ hR₀
  have hLy : c * L ≤ c * y := by
    rw [hc_succ] at hcL_le
    have h1 : d * E + c * τ + σ ≤ c * y := by
      change d * E + c * τ + σ + _ + _ + _ ≤ c * y at hPrune14
      omega
    exact hcL_le.trans h1
  have hL_le_y : L ≤ y := Nat.le_of_mul_le_mul_left hLy (by omega : 0 < c)
  have hEq1' : Fintype.card V + L = 2 * Q.card + y := hEq1
  exact ⟨Q, hQ, by omega⟩

/-- **Theorem 1.2 (Master `2 ≤ d ≤ 9`, `Δ⁻_asym ≤ 5` Theorem, `Coverage.Digraph` Form):** -/
theorem deltaIn_le_nine_asym_le_five_master [DecidableEq V] (D : Coverage.Digraph V) {d : ℕ}
    (hd2 : 2 ≤ d) (hd9 : d ≤ 9) (hsf : D.SinkFree)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ d)
    (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5)
    (hcyc : NoShortAsymCycleFive D (d - 1)) :
    2 * D.q2 ≤ Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ d := fun v => by rw [covToHR_inDeg_eq]; exact hΔ v
  have hΔa_hr : ∀ v : V, (covToHR D).asym.inDeg v ≤ 5 := fun v => by
    rw [← covToHR_asym_eq, covToHR_inDeg_eq]; exact hΔa v
  have hcyc_hr : ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ < d →
      ∀ f : Fin ℓ → V, Function.Injective f →
        (∀ i : Fin ℓ, (covToHR D).asym.inDeg (f i) = 5) →
        ¬ (∀ i : Fin ℓ, (covToHR D).asym.adj (f i)
          (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩)) := by
    intro ℓ hℓ1 hℓ2 f hinj hdeg hstep
    exact hcyc ℓ hℓ1 (by omega) f hinj (fun i => by rw [← covToHR_inDeg_eq, covToHR_asym_eq]; exact hdeg i) hstep
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_nine_asym_le_five_hr (covToHR D) hd2 hd9 hsf hΔ_hr hΔa_hr hcyc_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

/-- **Theorem 1.2(a) (UNCONDITIONAL `Δ⁻(D) ≤ 6 ∧ Δ⁻_asym(D) ≤ 5 ⇒ 2 * q₂(D) ≤ |V|`):**
Completely eliminates `NoAsymC3Five` from `AsymmetricIndegreeEight`! -/
theorem deltaIn_le_six_asym_le_five_q2_le_half_uncond [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6)
    (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5) :
    2 * D.q2 ≤ Fintype.card V := by
  refine deltaIn_le_nine_asym_le_five_master D (d := 6) (by omega) (by omega) hsf hΔ hΔa ?_
  intro ℓ hℓ1 hℓ2 f _ _ hcyc
  have hcases : ℓ = 1 ∨ ℓ = 2 := by omega
  rcases hcases with rfl | rfl
  · exact (asymCov D).loopless (f ⟨0, by omega⟩) (by simpa using hcyc ⟨0, by omega⟩)
  · have h01 : (asymCov D).adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by simpa using hcyc ⟨0, by omega⟩
    have h10 : (asymCov D).adj (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := by simpa using hcyc ⟨1, by omega⟩
    exact h01.2 h10.1

/-- **Theorem 1.2(b) (`d = 8, Δ⁻_asym ≤ 5`: Relaxes `NoAsymC3C4` to `NoAsymC3Five`!):** -/
theorem deltaIn_le_eight_asym_le_five_noAsymC3_q2_le_half [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ 8)
    (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5)
    (hC3 : NoAsymC3Five D) :
    2 * D.q2 ≤ Fintype.card V := by
  refine deltaIn_le_nine_asym_le_five_master D (d := 8) (by omega) (by omega) hsf hΔ hΔa ?_
  intro ℓ hℓ1 hℓ2 f hinj hdeg hcyc
  have hcases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact (asymCov D).loopless (f ⟨0, by omega⟩) (by simpa using hcyc ⟨0, by omega⟩)
  · have h01 : (asymCov D).adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by simpa using hcyc ⟨0, by omega⟩
    have h10 : (asymCov D).adj (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := by simpa using hcyc ⟨1, by omega⟩
    exact h01.2 h10.1
  · let a := f ⟨0, by omega⟩; let b := f ⟨1, by omega⟩; let c := f ⟨2, by omega⟩
    have hab : a ≠ b := fun h => by have := hinj h; simp at this
    have hbc : b ≠ c := fun h => by have := hinj h; simp at this
    have hac : a ≠ c := fun h => by have := hinj h; simp at this
    exact hC3 a b c hab hbc hac (hdeg ⟨0, by omega⟩) (hdeg ⟨1, by omega⟩) (hdeg ⟨2, by omega⟩)
      ⟨by simpa [a, b] using hcyc ⟨0, by omega⟩, by simpa [b, c] using hcyc ⟨1, by omega⟩,
        by simpa [c, a] using hcyc ⟨2, by omega⟩⟩

/-- **Theorem 1.2(c) (`d = 9, Δ⁻_asym ≤ 5`: Exact `2 * q₂(D) ≤ |V|` under `NoAsymC3Five ∧ NoAsymC4Five`!):** -/
theorem deltaIn_le_nine_asym_le_five_q2_le_half [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ 9)
    (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5)
    (hC3 : NoAsymC3Five D) (hC4 : NoAsymC4Five D) :
    2 * D.q2 ≤ Fintype.card V := by
  refine deltaIn_le_nine_asym_le_five_master D (d := 9) (by omega) (by omega) hsf hΔ hΔa ?_
  intro ℓ hℓ1 hℓ2 f hinj hdeg hcyc
  have hcases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (asymCov D).loopless (f ⟨0, by omega⟩) (by simpa using hcyc ⟨0, by omega⟩)
  · have h01 : (asymCov D).adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by simpa using hcyc ⟨0, by omega⟩
    have h10 : (asymCov D).adj (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := by simpa using hcyc ⟨1, by omega⟩
    exact h01.2 h10.1
  · let a := f ⟨0, by omega⟩; let b := f ⟨1, by omega⟩; let c := f ⟨2, by omega⟩
    have hab : a ≠ b := fun h => by have := hinj h; simp at this
    have hbc : b ≠ c := fun h => by have := hinj h; simp at this
    have hac : a ≠ c := fun h => by have := hinj h; simp at this
    exact hC3 a b c hab hbc hac (hdeg ⟨0, by omega⟩) (hdeg ⟨1, by omega⟩) (hdeg ⟨2, by omega⟩)
      ⟨by simpa [a, b] using hcyc ⟨0, by omega⟩, by simpa [b, c] using hcyc ⟨1, by omega⟩,
        by simpa [c, a] using hcyc ⟨2, by omega⟩⟩
  · let a := f ⟨0, by omega⟩; let b := f ⟨1, by omega⟩; let c := f ⟨2, by omega⟩; let e := f ⟨3, by omega⟩
    have hne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij h => hij (hinj h)
    exact hC4 a b c e
      (hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide))
      (hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide))
      (hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide))
      (hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide))
      (hne ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide))
      (hne ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide))
      (hdeg ⟨0, by omega⟩) (hdeg ⟨1, by omega⟩) (hdeg ⟨2, by omega⟩) (hdeg ⟨3, by omega⟩)
      ⟨by simpa [a, b] using hcyc ⟨0, by omega⟩, by simpa [b, c] using hcyc ⟨1, by omega⟩,
        by simpa [c, e] using hcyc ⟨2, by omega⟩, by simpa [e, a] using hcyc ⟨3, by omega⟩⟩

end Theorem12

/-! ## Section 4: Theorem 1.3 — Unconditional `Δ⁻(D) ≤ 6 ⇒ 346 * q₂(D) ≤ 205 * |V|` -/

section Theorem13

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Induced Target Lemma for any hereditarily kernel-perfect subset `K ⊆ F`. -/
theorem target_lemma_on_kp (D : HoleRotation.Digraph V) (F K : Finset V)
    (hKF : K ⊆ F) (hKP : D.IsKernelPerfect K) :
    ∃ R₀ : Finset V, D.IsQuasiKernelOn F 2 R₀ ∧ K ⊆ D.closedInOn F R₀ := by
  obtain ⟨R, hR_sub, hR_ind, hR_abs⟩ := D.exists_quasiKernelOn_two (F \ D.closedInOn F K)
  have hK'_sub : K \ D.inNbrsOnSet F R ⊆ K := Finset.sdiff_subset
  obtain ⟨K₀, hK₀_sub, hK₀_ind, hK₀_abs⟩ := hKP (K \ D.inNbrsOnSet F R) hK'_sub
  have hK₀_K : K₀ ⊆ K := hK₀_sub.trans hK'_sub
  have hK₀_F : K₀ ⊆ F := hK₀_K.trans hKF
  have hR_F : R ⊆ F := hR_sub.trans Finset.sdiff_subset
  let R₀ : Finset V := K₀ ∪ R
  have hR₀_F : R₀ ⊆ F := Finset.union_subset hK₀_F hR_F
  have hR₀_ind : D.IsIndep R₀ := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huK | huR <;> rcases Finset.mem_union.mp hv with hvK | hvR
    · exact hK₀_ind u huK v hvK hadj
    · exact (Finset.mem_sdiff.mp (hK₀_sub huK)).2
        (Finset.mem_filter.mpr ⟨hK₀_F huK, ⟨v, hvR, hadj⟩⟩)
    · exact (Finset.mem_sdiff.mp (hR_sub huR)).2
        (D.mem_closedInOn.mpr ⟨hR_F huR, Or.inr ⟨v, hK₀_K hvK, hadj⟩⟩)
    · exact hR_ind u huR v hvR hadj
  have hK_cov : K ⊆ D.closedInOn F R₀ := by
    intro k hkK
    by_cases hkIR : k ∈ D.inNbrsOnSet F R
    · rcases (Finset.mem_filter.mp hkIR).2 with ⟨r, hrR, hkr⟩
      exact D.mem_closedInOn.mpr ⟨hKF hkK, Or.inr ⟨r, Finset.mem_union_right K₀ hrR, hkr⟩⟩
    · have hkU : k ∈ K \ D.inNbrsOnSet F R := Finset.mem_sdiff.mpr ⟨hkK, hkIR⟩
      exact D.closedInOn_mono (hK'_sub.trans hKF) Finset.subset_union_left (hK₀_abs hkU)
  have hF_abs : F ⊆ D.iterClosedInOn F 2 R₀ := by
    intro v hvF
    by_cases hvB : v ∈ D.closedInOn F K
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
        rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn]
        exact D.mem_closedInOn.mpr ⟨hvF, Or.inr ⟨k, hk1, hvk⟩⟩
    · have hvW : v ∈ F \ D.closedInOn F K := Finset.mem_sdiff.mpr ⟨hvF, hvB⟩
      exact D.iterClosedInOn_mono Finset.sdiff_subset Finset.subset_union_right 2 (hR_abs hvW)
  exact ⟨R₀, ⟨hR₀_F, hR₀_ind, hF_abs⟩, hK_cov⟩

/-- **Theorem 1.3 (Unconditional `Δ⁻(D) ≤ 6 ⇒ 346 * q₂(D) ≤ 205 * |V|`, `HoleRotation.Digraph` Form):**
Zero forbidden subgraphs, arbitrary digons, unbounded out-degree! -/
theorem deltaIn_le_six_q2_le_205_346_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 346 * Q.card ≤ 205 * Fintype.card V := by
  obtain ⟨Q, hQ, hQ_min⟩ := exists_min_qk D
  obtain ⟨P, ex, hPQ, _, hex, hEq1, hDegBound, _, hPrune⟩ :=
    dynamic_obligation_min_qk_pruning D (d := 6) (by omega) hsf hΔ hQ hQ_min
  let A : Finset V := D.inNbrsSet Q
  let F : Finset V := Finset.univ \ D.closedIn Q
  let X : Finset V := Q \ P
  let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let δ : ℕ := A.card - P.card
  let y : ℕ := Z.card + δ
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  have hEq1' : Fintype.card V + L = 2 * Q.card + y := hEq1
  have hDegBound' : ∀ v ∈ F, 2 ≤ w v → D.inDegOn F v + w v + 1 ≤ 6 := hDegBound
  have hsum_w_T : ∑ v ∈ T, w v = X.card := by
    have hpart : T.biUnion (fun v => X.filter (fun x => ex x = v)) = X := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, T]
      exact ⟨fun ⟨_, _, hxX, _⟩ => hxX, fun hxX =>
        ⟨ex x, ⟨(hex x hxX).2, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, rfl⟩⟩⟩, hxX, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑T : Set V) (fun v => X.filter (fun x => ex x = v)) :=
      fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [w]; rw [← Finset.card_biUnion hdisj, hpart]
  have hX_split : L + T.card = X.card := by
    have h1 : ∑ v ∈ T, (w v - 1) + ∑ _v ∈ T, 1 = ∑ v ∈ T, w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hvT => ?_
      have hw1 : 1 ≤ w v := (Finset.mem_filter.mp hvT).2; omega
    rw [Finset.sum_const, smul_eq_mul, mul_one, hsum_w_T] at h1; exact h1
  have hQ_split : Q.card = P.card + T.card + L := by
    have h1 := Finset.card_sdiff_of_subset hPQ
    have h2 := Finset.card_le_card hPQ; dsimp only [X] at hX_split ⊢; omega
  let Hv : Finset V := F.filter (fun v => 2 ≤ w v)
  let V₂ : Finset V := F.filter (fun v => w v = 2)
  let V₃ : Finset V := F.filter (fun v => w v = 3)
  let V₄ : Finset V := F.filter (fun v => w v = 4)
  let V₅ : Finset V := F.filter (fun v => w v = 5)
  have hHv_part : Hv = V₂ ∪ V₃ ∪ V₄ ∪ V₅ := by
    ext v; simp only [Hv, V₂, V₃, V₄, V₅, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvF, hw2⟩
      have hdeg := hDegBound' v hvF hw2
      have hcases : w v = 2 ∨ w v = 3 ∨ w v = 4 ∨ w v = 5 := by omega
      rcases hcases with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨hvF, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hvF, h⟩))
      · exact Or.inl (Or.inr ⟨hvF, h⟩)
      · exact Or.inr ⟨hvF, h⟩
    · rintro (((⟨hvF, h⟩ | ⟨hvF, h⟩) | ⟨hvF, h⟩) | ⟨hvF, h⟩) <;> exact ⟨hvF, by omega⟩
  have hdisj23 : Disjoint V₂ V₃ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj24 : Disjoint V₂ V₄ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj34 : Disjoint V₃ V₄ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj25 : Disjoint V₂ V₅ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj35 : Disjoint V₃ V₅ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj45 : Disjoint V₄ V₅ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj23_4 : Disjoint (V₂ ∪ V₃) V₄ := Finset.disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩
  have hdisj234_5 : Disjoint (V₂ ∪ V₃ ∪ V₄) V₅ :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj25, hdisj35⟩, hdisj45⟩
  have hHv_sub_T : Hv ⊆ T := fun v hv => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩
  have hHv_sub_F : Hv ⊆ F := Finset.filter_subset _ F
  have hHv_card : Hv.card = V₂.card + V₃.card + V₄.card + V₅.card := by
    rw [hHv_part, Finset.card_union_of_disjoint hdisj234_5, Finset.card_union_of_disjoint hdisj23_4,
      Finset.card_union_of_disjoint hdisj23]
  have hHv_le_s : Hv.card ≤ P.card + T.card := (Finset.card_le_card hHv_sub_T).trans (Nat.le_add_left _ _)
  have hL_eq : L = V₂.card + 2 * V₃.card + 3 * V₄.card + 4 * V₅.card := by
    have hL_Hv : L = ∑ v ∈ Hv, (w v - 1) := by
      symm
      refine Finset.sum_subset hHv_sub_T fun v hvT hvNotHv => ?_
      have hlt2 : ¬ 2 ≤ w v := fun h2 => hvNotHv (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvT).1, h2⟩)
      have hw1 : 0 < w v := (Finset.mem_filter.mp hvT).2; omega
    rw [hL_Hv, hHv_part, Finset.sum_union hdisj234_5, Finset.sum_union hdisj23_4, Finset.sum_union hdisj23]
    have h2 : ∑ v ∈ V₂, (w v - 1) = V₂.card := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 1 by have := (Finset.mem_filter.mp hv).2; omega]; simp
    have h3 : ∑ v ∈ V₃, (w v - 1) = 2 * V₃.card := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := (Finset.mem_filter.mp hv).2; omega]
      simp [mul_comm]
    have h4 : ∑ v ∈ V₄, (w v - 1) = 3 * V₄.card := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 3 by have := (Finset.mem_filter.mp hv).2; omega]
      simp [mul_comm]
    have h5 : ∑ v ∈ V₅, (w v - 1) = 4 * V₅.card := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 4 by have := (Finset.mem_filter.mp hv).2; omega]
      simp [mul_comm]
    rw [h2, h3, h4, h5]
  -- Full-digon in-degree bound on `Hv`: `D.inDegOn Hv v + w v ≤ 5` (hence `≤ 3`)!
  have hHv_deg : ∀ v ∈ Hv, D.inDegOn Hv v + w v ≤ 5 := fun v hv => by
    have h1 : D.inDegOn Hv v ≤ D.inDegOn F v := D.inDegOn_mono hHv_sub_F v
    have h2 := hDegBound' v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
    omega
  have hHv_in3 : ∀ v ∈ Hv, D.inDegOn Hv v ≤ 3 := fun v hv => by
    have := hHv_deg v hv; have := (Finset.mem_filter.mp hv).2; omega
  -- Helper: any KP subset `K ⊆ Hv` gives `6 * ∑_{v ∈ K} (w v - 1) ≤ 5 * y` via Theorem 1.1!
  have hKP_y : ∀ K : Finset V, K ⊆ Hv → D.IsKernelPerfect K → 6 * (∑ v ∈ K, (w v - 1)) ≤ 5 * y := by
    intro K hKHv hKP
    obtain ⟨R₀, hR₀, hK_cov⟩ := target_lemma_on_kp D F K (hKHv.trans hHv_sub_F) hKP
    obtain ⟨_, _, _, _, _, _, hPrune14⟩ := hPrune R₀ hR₀
    have hK_D₀ : K ⊆ T ∩ D.closedInOn F R₀ := fun v hv =>
      Finset.mem_inter.mpr ⟨hHv_sub_T (hKHv hv), hK_cov hv⟩
    have hsum_le : ∑ v ∈ K, (w v - 1) ≤ ∑ v ∈ T ∩ D.closedInOn F R₀, (w v - 1) :=
      Finset.sum_le_sum_of_subset hK_D₀
    change 6 * (∑ v ∈ T ∩ D.closedInOn F R₀, (w v - 1)) + _ + _ + _ + _ + _ ≤ 5 * y at hPrune14
    omega
  -- Inequality 1 (from `𝒟₁`: degree-sensitive Brooks 6-color pairing + regular 7-tournament cover on `Hv`)
  have hIneq1 : 11 * V₂.card + 26 * V₃.card + 54 * V₄.card + 120 * V₅.card ≤ 25 * y := by
    obtain ⟨μ₁, hμ₁_prob, hμ₁_cov⟩ := brooks_even_color_pairing_kp_bound D (r := 3) (by omega) Hv hHv_in3
    let KP : Finset (Finset V) := Hv.powerset.filter D.IsKernelPerfect
    have hKP_ne : KP.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun U hU => ?_⟩⟩
      rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    let wt : V → ℝ := fun v => ((w v - 1 : ℕ) : ℝ)
    obtain ⟨K₁, hK₁_mem, hK₁_max⟩ := KP.exists_max_image (fun K => ∑ v ∈ K, wt v) hKP_ne
    have hK₁_sub : K₁ ⊆ Hv := Finset.mem_powerset.mp (Finset.mem_filter.mp hK₁_mem).1
    have hK₁_kp : D.IsKernelPerfect K₁ := (Finset.mem_filter.mp hK₁_mem).2
    have havg_le : ∑ K ∈ KP, μ₁ K * (∑ v ∈ K, wt v) ≤ ∑ v ∈ K₁, wt v := by
      calc ∑ K ∈ KP, μ₁ K * (∑ v ∈ K, wt v)
          ≤ ∑ K ∈ KP, μ₁ K * (∑ v ∈ K₁, wt v) :=
            Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (hK₁_max K hK) (hμ₁_prob.1 K hK)
        _ = (∑ K ∈ KP, μ₁ K) * (∑ v ∈ K₁, wt v) := (Finset.sum_mul _ _ _).symm
        _ = ∑ v ∈ K₁, wt v := by rw [hμ₁_prob.2.2, one_mul]
    have hswap : ∑ K ∈ KP, μ₁ K * (∑ v ∈ K, wt v) =
        ∑ v ∈ Hv, wt v * (∑ K ∈ KP, if v ∈ K then μ₁ K else 0) := by
      have h1 : ∀ K ∈ KP, μ₁ K * (∑ v ∈ K, wt v) = ∑ v ∈ Hv, if v ∈ K then wt v * μ₁ K else 0 := by
        intro K hK
        have hKHv : K ⊆ Hv := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
        rw [Finset.mul_sum]
        have h2 : ∑ v ∈ K, μ₁ K * wt v = ∑ v ∈ K, if v ∈ K then wt v * μ₁ K else 0 :=
          Finset.sum_congr rfl fun v hv => by simp [hv, mul_comm]
        rw [h2]
        exact Finset.sum_subset hKHv fun v _ hvNot => by simp [hvNot]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
    have hlow : (((11 * V₂.card + 26 * V₃.card + 54 * V₄.card + 120 * V₅.card : ℕ) : ℝ) / 30) ≤
        ∑ v ∈ Hv, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := by
      have hsplit_sum : ∑ v ∈ Hv, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) =
          (∑ v ∈ V₂, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v)) +
          (∑ v ∈ V₃, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v)) +
          (∑ v ∈ V₄, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v)) +
          (∑ v ∈ V₅, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v)) := by
        rw [show ∑ v ∈ Hv, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) =
            ∑ v ∈ V₂ ∪ V₃ ∪ V₄ ∪ V₅, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) by rw [hHv_part],
          Finset.sum_union hdisj234_5, Finset.sum_union hdisj23_4, Finset.sum_union hdisj23]
      rw [hsplit_sum]
      have h2 : (11 / 30 : ℝ) * (V₂.card : ℝ) ≤ ∑ v ∈ V₂, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := by
        calc (11 / 30 : ℝ) * (V₂.card : ℝ)
            = ∑ _v ∈ V₂, (1 : ℝ) * (11 / 30 : ℝ) := by simp [mul_comm]
          _ ≤ ∑ v ∈ V₂, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := Finset.sum_le_sum fun v hv => by
              have hwv : w v = 2 := (Finset.mem_filter.mp hv).2
              have hwt : wt v = 1 := by dsimp only [wt]; rw [hwv]; norm_num
              have hdeg : D.inDegOn Hv v ≤ 3 := by
                have := hHv_deg v (by rw [hHv_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
                omega
              rw [hwt, ← kappaBrooksDeg_three_three]
              exact mul_le_mul_of_nonneg_left (kappaBrooksDeg_anti 3 hdeg) zero_le_one
      have h3 : (26 / 30 : ℝ) * (V₃.card : ℝ) ≤ ∑ v ∈ V₃, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := by
        calc (26 / 30 : ℝ) * (V₃.card : ℝ)
            = ∑ _v ∈ V₃, (2 : ℝ) * (13 / 30 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ v ∈ V₃, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := Finset.sum_le_sum fun v hv => by
              have hwv : w v = 3 := (Finset.mem_filter.mp hv).2
              have hwt : wt v = 2 := by dsimp only [wt]; rw [hwv]; norm_num
              have hdeg : D.inDegOn Hv v ≤ 2 := by
                have := hHv_deg v (by rw [hHv_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
                omega
              rw [hwt, ← kappaBrooksDeg_three_two]
              exact mul_le_mul_of_nonneg_left (kappaBrooksDeg_anti 3 hdeg) (by norm_num)
      have h4 : (54 / 30 : ℝ) * (V₄.card : ℝ) ≤ ∑ v ∈ V₄, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := by
        calc (54 / 30 : ℝ) * (V₄.card : ℝ)
            = ∑ _v ∈ V₄, (3 : ℝ) * (3 / 5 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ v ∈ V₄, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := Finset.sum_le_sum fun v hv => by
              have hwv : w v = 4 := (Finset.mem_filter.mp hv).2
              have hwt : wt v = 3 := by dsimp only [wt]; rw [hwv]; norm_num
              have hdeg : D.inDegOn Hv v ≤ 1 := by
                have := hHv_deg v (by rw [hHv_part]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hv))
                omega
              rw [hwt, ← kappaBrooksDeg_three_one]
              exact mul_le_mul_of_nonneg_left (kappaBrooksDeg_anti 3 hdeg) (by norm_num)
      have h5 : (120 / 30 : ℝ) * (V₅.card : ℝ) ≤ ∑ v ∈ V₅, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := by
        calc (120 / 30 : ℝ) * (V₅.card : ℝ)
            = ∑ _v ∈ V₅, (4 : ℝ) * (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ v ∈ V₅, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) := Finset.sum_le_sum fun v hv => by
              have hwv : w v = 5 := (Finset.mem_filter.mp hv).2
              have hwt : wt v = 4 := by dsimp only [wt]; rw [hwv]; norm_num
              have hdeg : D.inDegOn Hv v ≤ 0 := by
                have := hHv_deg v (by rw [hHv_part]; exact Finset.mem_union_right _ hv)
                omega
              rw [hwt, ← kappaBrooksDeg_three_zero]
              exact mul_le_mul_of_nonneg_left (kappaBrooksDeg_anti 3 hdeg) (by norm_num)
      push_cast; linarith
    have hmid : ∑ v ∈ Hv, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v) ≤ ∑ v ∈ K₁, wt v := by
      calc ∑ v ∈ Hv, wt v * kappaBrooksDeg 3 (D.inDegOn Hv v)
          ≤ ∑ v ∈ Hv, wt v * (∑ K ∈ KP, if v ∈ K then μ₁ K else 0) :=
            Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hμ₁_cov v hv) (Nat.cast_nonneg _)
        _ = ∑ K ∈ KP, μ₁ K * (∑ v ∈ K, wt v) := hswap.symm
        _ ≤ ∑ v ∈ K₁, wt v := havg_le
    have hK₁_r : ((11 * V₂.card + 26 * V₃.card + 54 * V₄.card + 120 * V₅.card : ℕ) : ℝ) ≤
        ((30 * ∑ v ∈ K₁, (w v - 1) : ℕ) : ℝ) := by
      have h1 := hlow.trans hmid
      have hcast : ∑ v ∈ K₁, wt v = ((∑ v ∈ K₁, (w v - 1) : ℕ) : ℝ) := by
        dsimp only [wt]; rw [Nat.cast_sum]
      rw [hcast] at h1
      push_cast at h1 ⊢; linarith
    have hK₁_nat : 11 * V₂.card + 26 * V₃.card + 54 * V₄.card + 120 * V₅.card ≤
        30 * ∑ v ∈ K₁, (w v - 1) := by exact_mod_cast hK₁_r
    have hK₁_y := hKP_y K₁ hK₁_sub hK₁_kp
    omega
  -- Inequality 2 (from `𝒟₂`: asymmetric 2-dicoloring KP partition on `V₃ ∪ V₄ ∪ V₅`)
  have hIneq2 : 6 * V₃.card + 9 * V₄.card + 12 * V₅.card ≤ 5 * y := by
    let V345 : Finset V := V₃ ∪ V₄ ∪ V₅
    have hV345_sub : V345 ⊆ Hv := by
      rw [hHv_part]
      exact Finset.union_subset
        (Finset.union_subset
          (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (Finset.subset_union_right.trans Finset.subset_union_left))
        Finset.subset_union_right
    have hV345_in2 : ∀ v ∈ V345, D.inDegOn V345 v ≤ 2 := fun v hv => by
      have h1 : D.inDegOn V345 v ≤ D.inDegOn Hv v := D.inDegOn_mono hV345_sub v
      have h2 := hHv_deg v (hV345_sub hv)
      have hw3 : 3 ≤ w v := by
        rcases Finset.mem_union.mp hv with h34 | h5
        · rcases Finset.mem_union.mp h34 with h3 | h4
          · have := (Finset.mem_filter.mp h3).2; omega
          · have := (Finset.mem_filter.mp h4).2; omega
        · have := (Finset.mem_filter.mp h5).2; omega
      omega
    obtain ⟨KA, KB, hKA_sub, hKB_sub, hAB_disj, hAB_eq, hKA_acyc, hKB_acyc, _⟩ :=
      subset_inDeg_le_two_asym_two_color D V345 hV345_in2
    have hsum_V345 : ∑ v ∈ V345, (w v - 1) = 2 * V₃.card + 3 * V₄.card + 4 * V₅.card := by
      have hd34_5 : Disjoint (V₃ ∪ V₄) V₅ := Finset.disjoint_union_left.mpr ⟨hdisj35, hdisj45⟩
      rw [Finset.sum_union hd34_5, Finset.sum_union hdisj34]
      have h3 : ∑ v ∈ V₃, (w v - 1) = 2 * V₃.card := by
        rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := (Finset.mem_filter.mp hv).2; omega]; simp [mul_comm]
      have h4 : ∑ v ∈ V₄, (w v - 1) = 3 * V₄.card := by
        rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 3 by have := (Finset.mem_filter.mp hv).2; omega]; simp [mul_comm]
      have h5 : ∑ v ∈ V₅, (w v - 1) = 4 * V₅.card := by
        rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 4 by have := (Finset.mem_filter.mp hv).2; omega]; simp [mul_comm]
      rw [h3, h4, h5]
    have hsplit : (∑ v ∈ KA, (w v - 1)) + ∑ v ∈ KB, (w v - 1) =
        2 * V₃.card + 3 * V₄.card + 4 * V₅.card := by
      rw [← Finset.sum_union hAB_disj, hAB_eq, hsum_V345]
    have hKA_kp : D.IsKernelPerfect KA := fun U hU => D.exists_kernelOn_of_asym_isAcyclic U (hKA_acyc.mono hU)
    have hKB_kp : D.IsKernelPerfect KB := fun U hU => D.exists_kernelOn_of_asym_isAcyclic U (hKB_acyc.mono hU)
    have hAy := hKP_y KA (hKA_sub.trans hV345_sub) hKA_kp
    have hBy := hKP_y KB (hKB_sub.trans hV345_sub) hKB_kp
    omega
  -- Combine `7 * hIneq1 + 6 * hIneq2` with `hEq1'`, `hQ_split`, `hHv_le_s`, `hHv_card`, `hL_eq`!
  exact ⟨Q, hQ, by omega⟩

/-- **Theorem 1.3 (Unconditional `Δ⁻(D) ≤ 6 ⇒ 346 * q₂(D) ≤ 205 * |V|`, `Coverage.Digraph` Form):**
Every finite loopless sink-free digraph with `Δ⁻(D) ≤ 6` (zero forbidden subgraphs, arbitrary
digons, unbounded `Δ⁺`) satisfies `346 * q₂(D) ≤ 205 * |V|` (`< 3 / 5 * |V|`). -/
theorem deltaIn_le_six_q2_le_205_346 [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6) :
    346 * D.q2 ≤ 205 * Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by rw [covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_six_q2_le_205_346_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

end Theorem13

end DATG.Targets.ES.ObligationPruning
