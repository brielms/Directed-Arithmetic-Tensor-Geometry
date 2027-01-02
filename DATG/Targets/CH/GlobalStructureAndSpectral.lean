/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import DATG.Core.SignedSupport
import DATG.Core.MeasuredStability
import DATG.Core.StationaryQuadratic
import DATG.Core.FeedbackArcDeficit
import DATG.Core.LayeredGirth
import DATG.Targets.CH.SignedInverseAndStability
import DATG.Targets.CH.ConnectivityAndStationary
import DATG.Targets.CH.DenseBridgeRigidity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# DATG.Targets.CH.GlobalStructureAndSpectral — All-`k` Clique-Sum Closure, Zero-Threshold 3-Block Bridges, `(q-1)`-Shell Sink `CH(q)`, Real Filtration `5d+3 ≤ 2n` / `v_∞ < 2/5`, Continuous `CH(φ²)`, & Shortcut-Free Weighted CSS

Unconditional, all-`N` Lean 4.35 formalization of the headline `CH(q)` / `CH(3)` structural,
filtration, continuous-threshold, and weighted-CSS theorems from `Neon 166`, `Neon 167`, `Neon 168`,
`Neon 170`, `Neon 171`, `Neon 172`, and `Neon 175`:

1. **Section 1 — All-`k`, All-`q` (`q ≥ 3`) Dominated-Separator Exclusion & Clique-Sum Weighted
   `CH(q)` Closure (`Neon 167` Theorem 3.1 & Corollary 3.1):**
   - `minimal_support_no_dominated_separator`: no minimal-support weighted `CH(q)` failure (`q ≥ 3`)
     admits a vertex separator `S` containing a dominating sink or dominating source.
   - `cliqueSum_hereditary_weighted_ch`: gluing two `HereditaryWeightedCH · q` digraphs along ANY
     clique separator `S` of arbitrary size `k ≥ 1` preserves `HereditaryWeightedCH · q` (`q ≥ 3`).
2. **Section 2 — Zero-Threshold 3-Block Biregular Directed-Bridge `WeightedCH D 3` (`Neon 166`
   Theorem 2.2) & 4-Line Zero-Induction `(q - 1)`-Shell Sink Weighted `CH(q)` (`Neon 172`
   Theorem 1.2(1)):**
   - `threeBlock_bridge_quotient_no_strict_violation`: threshold-free 3-block algebraic quotient law.
   - `ThreeBlockDirectedBridgeData` (strictly generalizing `DenseBridgeRigidity.DenseBridgeData` with
     zero density thresholds) & `zeroThreshold_threeBlock_directedBridge_weighted_ch3`.
   - `qFree_shell_sink_weighted_ch`: 4-line zero-induction weighted `CH(q)` for all `q ≥ 2` whenever
     punctured forward BFS balls `B_k^+(v)` (`1 ≤ k ≤ q - 1`) admit sinks.
3. **Section 3 — 4-Line Real Non-Normal Filtration Pair-Law, `5d + 3 ≤ 2n`, & `v_∞(D) < 2/5`
   (`Neon 175` Theorem 1.1(3) / `Neon 168` Theorem 5):**
   - `qFree3_weighted_pairLaw_twoFifths`: exact weighted 3-step filtration pair-law with identical
     transitive-triangle cancellation.
   - `qFree3_regular_five_mul_deg_add_three_le_two_mul_card`: 4-line real proof of `5 * d + 3 ≤ 2 * n`.
   - `qFree3_weighted_exists_outMass_lt_two_fifths`: strict `∃ u, outMass D w u < 2 / 5` on every
     nonempty `QFree(3)` digraph and probability weight `w`.
4. **Section 4 — Unconditional Continuous Weighted `CH(φ²)` (`Neon 171` Theorem 3.2(3)) &
   Unconditional Weighted CSS (`2 * β_w ≤ γ_w`) on Shortcut-Free `QFree(3)` + Lexicographic
   Blowup Closure (`Neon 170` Theorem 2.1):**
   - `WeightedCHReal` & `qFree3_weighted_ch_real_le_phiSq`: for EVERY finite nonempty `D ∈ QFree(3)`
     and EVERY real `t ∈ [0, (3 + √5) / 2]`, `WeightedCHReal D t` holds unconditionally.
   - `shortcutFree_qFree3_two_mul_fasWeight_le_nonEdgeWeight`: weighted Chudnovsky–Seymour–Sullivan
     (`2 * β_w ≤ γ_w`) on ALL finite shortcut-free `QFree(3)` digraphs of arbitrary chromatic number.
   - `lex_two_mul_fasWeight_le_nonEdgeWeight`: iterated lexicographic blowup closure of weighted CSS.
-/

namespace DATG.Targets.CH.GlobalStructureAndSpectral

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.SignedSupport
open DATG.Core.MeasuredStability
open DATG.Core.StationaryQuadratic
open DATG.Core.FeedbackArcDeficit
open DATG.Core.LayeredGirth
open DATG.Targets.CH.SignedInverseAndStability
open DATG.Targets.CH.ConnectivityAndStationary
open DATG.Targets.CH.DenseBridgeRigidity

/-! ## Section 1: All-`k`, All-`q` Dominated-Separator Exclusion & Clique-Sum Closure (`Neon 167` Thm 3.1) -/

section CliqueSumClosure

/-- Helper: on a minimal positive-support matrix `chSignedMat D q`, every proper nonempty induced
subdigraph `D.induce A` satisfies `WeightedCH (D.induce A) q`. -/
private lemma weightedCH_proper_of_isMinimalPosSupport {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hmin : IsMinimalPosSupport (chSignedMat D q))
    {A : Finset V} (hAne : A.Nonempty) (hAuniv : A ≠ Finset.univ) :
    WeightedCH (D.induce A) q := by
  intro w hw
  by_contra hfail
  push Not at hfail
  apply hmin.2 A hAne hAuniv
  refine ⟨w, hw, fun i => ?_⟩
  rw [chSignedMat_principalSub, chSignedMat_mulVec]
  linarith [hfail i]

/-- Helper: mass of the empty finset is zero. -/
private lemma mass_empty {V : Type*} (w : V → ℝ) : mass w ∅ = 0 := Finset.sum_empty

/-- Helper: out-neighborhood membership in an induced subdigraph. -/
private lemma mem_outNbhd_induce {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} {u v : {x : V // x ∈ S}} :
    v ∈ outNbhd (D.induce S) u ↔ v.1 ∈ outNbhd D u.1 := by
  rw [mem_outNbhd, mem_outNbhd]; rfl

/-- Helper: in-neighborhood membership in an induced subdigraph. -/
private lemma mem_inNbhd_induce {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} {u v : {x : V // x ∈ S}} :
    v ∈ inNbhd (D.induce S) u ↔ v.1 ∈ inNbhd D u.1 := by
  rw [mem_inNbhd, mem_inNbhd]; rfl

/-- Helper: converting a strict positive witness on `D.induce A` into a contradiction with
`WeightedCH (D.induce A) q`. -/
private lemma not_forall_gt_of_weightedCH {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} {A : Finset V} (hW : WeightedCH (D.induce A) q)
    {w : V → ℝ} (hw : ∀ v ∈ A, 0 ≤ w v)
    (hstrict : ∀ v ∈ A, mass w A < w v + (q : ℝ) * mass w (outNbhd D v ∩ A)) :
    False := by
  obtain ⟨x, hx⟩ := hW (fun v : {u : V // u ∈ A} => w v.1) (fun v => hw v.1 v.2)
  have hmass_univ : mass (fun v : {u : V // u ∈ A} => w v.1) Finset.univ = mass w A := by
    unfold mass; exact Finset.sum_coe_sort A w
  have hmass_out : mass (fun v : {u : V // u ∈ A} => w v.1) (outNbhd (D.induce A) x) =
      mass w (outNbhd D x.1 ∩ A) := by
    unfold mass
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_inter.mpr ⟨mem_outNbhd_induce.mp hy, y.2⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzO, hzA⟩
      exact ⟨⟨z, hzA⟩, mem_outNbhd_induce.mpr hzO, rfl⟩
    · intro _ _; rfl
  rw [hmass_univ, hmass_out] at hx
  linarith [hstrict x.1 x.2]

/-- **Universal Dominated-Separator Exclusion (`Neon 167` Theorem 3.1, All `q ≥ 3`):**
A minimal-support weighted `CH(q)` failure `D ∈ QFree(q)` (`q ≥ 3`) admits NO vertex separator
`V = S ⊔ X ⊔ Y` (`X, Y` nonempty, no arcs in either direction between `X` and `Y`) such that `S`
contains a dominating sink (`∀ a ∈ S, a ≠ c → D.adj a c`) or a dominating source
(`∀ a ∈ S, a ≠ c → D.adj c a`). -/
theorem minimal_support_no_dominated_separator {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 3 ≤ q) (hQ : GaloisResidual.QFree D q)
    (hmin : IsMinimalPosSupport (chSignedMat D q))
    {S X Y : Finset V} (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hdSX : Disjoint S X) (hdSY : Disjoint S Y) (hdXY : Disjoint X Y)
    (hcov : S ∪ X ∪ Y = Finset.univ)
    (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ D.adj x y) (hnoYX : ∀ y ∈ Y, ∀ x ∈ X, ¬ D.adj y x)
    {c : V} (hcS : c ∈ S)
    (hdom : (∀ a ∈ S, a ≠ c → D.adj a c) ∨ (∀ a ∈ S, a ≠ c → D.adj c a)) :
    False := by
  suffices hsink : ∀ {D : Digraph V}, GaloisResidual.QFree D q →
      IsMinimalPosSupport (chSignedMat D q) →
      (∀ x ∈ X, ∀ y ∈ Y, ¬ D.adj x y) → (∀ y ∈ Y, ∀ x ∈ X, ¬ D.adj y x) →
      (∀ a ∈ S, a ≠ c → D.adj a c) → False by
    rcases hdom with hs | hsrc
    · exact hsink hQ hmin hnoXY hnoYX hs
    · have hminOp : IsMinimalPosSupport (chSignedMat D.op q) := by
        rw [← chSignedMat_transpose_eq_op]
        exact (isMinimalPosSupport_transpose_iff _).mpr hmin
      exact hsink (qFree_op hQ) hminOp (fun x hx y hy h => hnoYX y hy x hx h)
        (fun y hy x hx h => hnoXY x hx y hy h) hsrc
  clear hdom hQ hmin hnoXY hnoYX
  intro D hQ hmin hnoXY hnoYX hsink
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hno3 : ∀ a b d : V, D.adj a b → D.adj b d → ¬ D.adj d a := fun a b d hab hbd hda =>
    hQ 3 (by omega) hq ⟨a, b, hab, d, hbd, a, hda, rfl⟩
  obtain ⟨hu_pos, _, _, hMu, _⟩ := minimal_support_sub_allOnes_primal_dual_eq (M := chLoadMat D q) hmin
  set u : V → ℝ := (chSignedMat D q)⁻¹ *ᵥ fun _ => 1
  set T : ℝ := ∑ j : V, u j
  have hu_pos' : ∀ v : V, 0 < u v := hu_pos
  have hu_nn : ∀ v : V, 0 ≤ u v := fun v => (hu_pos' v).le
  have hrow : ∀ v : V, u v + (q : ℝ) * mass u (outNbhd D v) = T + 1 := fun v => by
    have h := hMu v; rw [chLoadMat_mulVec] at h; exact h
  have hT_pos : 0 < T := by
    obtain ⟨x₀, _⟩ := hXne
    have h1 : u x₀ ≤ T := Finset.single_le_sum (fun j _ => hu_nn j) (Finset.mem_univ x₀)
    linarith [hu_pos' x₀]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_split : T = mass u S + mass u X + mass u Y := by
    unfold T mass
    rw [← hcov, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdSY, hdXY⟩),
      Finset.sum_union hdSX]
  -- Symmetric side lemma: given `(A, B)` with `V = S ⊔ A ⊔ B`, no arcs between `A` and `B`,
  -- produce `a* ∈ S \ {c}` satisfying `T + 1 < mass u (O_c ∩ A) + (q - 1) * mass u (O_{a*} ∩ A)`!
  have hside : ∀ (A B : Finset V), A.Nonempty → B.Nonempty →
      Disjoint S A → Disjoint S B → Disjoint A B →
      S ∪ A ∪ B = Finset.univ →
      (∀ a ∈ A, ∀ b ∈ B, ¬ D.adj a b) → (∀ b ∈ B, ∀ a ∈ A, ¬ D.adj b a) →
      ∃ aStar ∈ S.erase c,
        T + 1 < mass u (outNbhd D c ∩ A) + ((q : ℝ) - 1) * mass u (outNbhd D aStar ∩ A) := by
    intro A B hAne hBne hdSA hdSB hdAB hcovAB hnoAB hnoBA
    have hT_AB : T = mass u S + mass u A + mass u B := by
      unfold T mass
      rw [← hcovAB, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdSB, hdAB⟩),
        Finset.sum_union hdSA]
    have hBS_ne : (B ∪ S).Nonempty := hBne.mono Finset.subset_union_left
    have hBS_prop : B ∪ S ≠ Finset.univ := by
      intro heq; obtain ⟨a, haA⟩ := hAne
      have ha : a ∈ B ∪ S := heq ▸ Finset.mem_univ a
      rcases Finset.mem_union.mp ha with haB | haS
      · exact Finset.disjoint_left.mp hdAB haA haB
      · exact Finset.disjoint_left.mp hdSA haS haA
    have hW_BS : WeightedCH (D.induce (B ∪ S)) q :=
      weightedCH_proper_of_isMinimalPosSupport hmin hBS_ne hBS_prop
    have hAS_ne : (A ∪ S).Nonempty := hAne.mono Finset.subset_union_left
    have hAS_prop : A ∪ S ≠ Finset.univ := by
      intro heq; obtain ⟨b, hbB⟩ := hBne
      have hb : b ∈ A ∪ S := heq ▸ Finset.mem_univ b
      rcases Finset.mem_union.mp hb with hbA | hbS
      · exact Finset.disjoint_left.mp hdAB hbA hbB
      · exact Finset.disjoint_left.mp hdSB hbS hbB
    have hW_AS : WeightedCH (D.induce (A ∪ S)) q :=
      weightedCH_proper_of_isMinimalPosSupport hmin hAS_ne hAS_prop
    have hsp_BS : ∀ v : V,
        mass u (outNbhd D v) = mass u (outNbhd D v ∩ (B ∪ S)) + mass u (outNbhd D v ∩ A) := by
      intro v
      have hu_eq : (outNbhd D v ∩ (B ∪ S)) ∪ (outNbhd D v ∩ A) = outNbhd D v := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz
          have hmem : z ∈ S ∪ A ∪ B := hcovAB ▸ Finset.mem_univ z
          rcases Finset.mem_union.mp hmem with hSA | hB
          · rcases Finset.mem_union.mp hSA with hS | hA
            · exact Or.inl ⟨hz, Or.inr hS⟩
            · exact Or.inr ⟨hz, hA⟩
          · exact Or.inl ⟨hz, Or.inl hB⟩
      have hd : Disjoint (outNbhd D v ∩ (B ∪ S)) (outNbhd D v ∩ A) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        have h1' := (Finset.mem_inter.mp h1).2; have h2' := (Finset.mem_inter.mp h2).2
        rcases Finset.mem_union.mp h1' with hB | hS
        · exact Finset.disjoint_left.mp hdAB h2' hB
        · exact Finset.disjoint_left.mp hdSA hS h2'
      unfold mass; rw [← Finset.sum_union hd, hu_eq]
    have hsp_AS : ∀ v : V,
        mass u (outNbhd D v) = mass u (outNbhd D v ∩ (A ∪ S)) + mass u (outNbhd D v ∩ B) := by
      intro v
      have hu_eq : (outNbhd D v ∩ (A ∪ S)) ∪ (outNbhd D v ∩ B) = outNbhd D v := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz
          have hmem : z ∈ S ∪ A ∪ B := hcovAB ▸ Finset.mem_univ z
          rcases Finset.mem_union.mp hmem with hSA | hB
          · rcases Finset.mem_union.mp hSA with hS | hA
            · exact Or.inl ⟨hz, Or.inr hS⟩
            · exact Or.inl ⟨hz, Or.inl hA⟩
          · exact Or.inr ⟨hz, hB⟩
      have hd : Disjoint (outNbhd D v ∩ (A ∪ S)) (outNbhd D v ∩ B) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        have h1' := (Finset.mem_inter.mp h1).2; have h2' := (Finset.mem_inter.mp h2).2
        rcases Finset.mem_union.mp h1' with hA | hS
        · exact Finset.disjoint_left.mp hdAB hA h2'
        · exact Finset.disjoint_left.mp hdSB hS h2'
      unfold mass; rw [← Finset.sum_union hd, hu_eq]
    -- Step 1: `O_c ∩ A` and `O_c ∩ B` are both nonempty!
    have hc_hits : ∀ (P Q : Finset V), Disjoint S P → Disjoint S Q → Disjoint P Q →
        (∀ x ∈ Q, ∀ y ∈ P, ¬ D.adj x y) →
        (∀ v : V, mass u (outNbhd D v) = mass u (outNbhd D v ∩ (Q ∪ S)) + mass u (outNbhd D v ∩ P)) →
        T = mass u S + mass u P + mass u Q →
        WeightedCH (D.induce (Q ∪ S)) q → (outNbhd D c ∩ P).Nonempty := by
      intro P Q _ hdSQ _ hnoQP hspQ hTPQ hWQS
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      let w' : V → ℝ := fun v => u v + if v = c then mass u P else 0
      have hP_nn : 0 ≤ mass u P := Finset.sum_nonneg fun z _ => hu_nn z
      have hw'_nn : ∀ v ∈ Q ∪ S, 0 ≤ w' v := fun v _ => by
        dsimp only [w']; split_ifs; linarith [hu_nn v]; linarith [hu_nn v]
      have hcQS : c ∈ Q ∪ S := Finset.mem_union_right _ hcS
      have hmass_w' : mass w' (Q ∪ S) = T := by
        unfold mass; simp only [w', Finset.sum_add_distrib, Finset.sum_ite_eq', hcQS, ↓reduceIte]
        rw [Finset.sum_union hdSQ.symm]; unfold mass at hTPQ ⊢; linarith
      refine not_forall_gt_of_weightedCH hWQS hw'_nn fun v hv => ?_
      rw [hmass_w']
      have hout_w' : mass w' (outNbhd D v ∩ (Q ∪ S)) =
          mass u (outNbhd D v ∩ (Q ∪ S)) + if c ∈ outNbhd D v then mass u P else 0 := by
        unfold mass; simp only [w', Finset.sum_add_distrib, Finset.sum_ite_eq']
        by_cases hcO : c ∈ outNbhd D v
        · simp [hcO, hcQS, mass]
        · simp [hcO]
      rw [hout_w']
      have hrv := hrow v; rw [hspQ v] at hrv
      have hsubP : mass u (outNbhd D v ∩ P) ≤ mass u P := mass_mono hu_nn Finset.inter_subset_right
      rcases Finset.mem_union.mp hv with hvQ | hvS
      · have hnoP : outNbhd D v ∩ P = ∅ := by
          ext p; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
          intro hvp hpP; exact hnoQP v hvQ p hpP hvp
        have hvc : v ≠ c := fun h => Finset.disjoint_left.mp hdSQ (h ▸ hcS) hvQ
        dsimp only [w']
        rw [hnoP, mass_empty, add_zero] at hrv
        simp only [hvc, ↓reduceIte, add_zero]
        have : (0 : ℝ) ≤ if c ∈ outNbhd D v then mass u P else 0 := by split_ifs <;> linarith
        nlinarith
      · by_cases hvc : v = c
        · rw [hvc] at hrv ⊢
          dsimp only [w']
          rw [hemp, mass_empty, add_zero] at hrv
          simp only [↓reduceIte]
          have : (0 : ℝ) ≤ if c ∈ outNbhd D c then mass u P else 0 := by split_ifs <;> linarith
          nlinarith
        · have hcv : c ∈ outNbhd D v := mem_outNbhd.mpr (hsink v hvS hvc)
          dsimp only [w']
          simp only [hvc, hcv, ↓reduceIte, add_zero]
          nlinarith
    have hOcB : (outNbhd D c ∩ B).Nonempty :=
      hc_hits B A hdSB hdSA hdAB.symm hnoAB hsp_AS (by linarith) hW_AS
    obtain ⟨b₀, hb₀⟩ := hOcB
    have hb₀_out : b₀ ∈ outNbhd D c := (Finset.mem_inter.mp hb₀).1
    have hb₀_B : b₀ ∈ B := (Finset.mem_inter.mp hb₀).2
    have hb₀_ne_c : b₀ ≠ c := fun h => Finset.disjoint_left.mp hdSB (h ▸ hcS) hb₀_B
    -- Step 2: 2-vertex transfer across the cut into `B ∪ S`!
    let mA : ℝ := if h : (S.erase c).Nonempty then
      (S.erase c).sup' h (fun a => mass u (outNbhd D a ∩ A)) else 0
    have hmA_nn : 0 ≤ mA := by
      dsimp only [mA]; split_ifs with h
      · obtain ⟨a, ha⟩ := h
        exact (Finset.sum_nonneg fun z _ => hu_nn z).trans (Finset.le_sup' (fun a => mass u (outNbhd D a ∩ A)) ha)
      · exact le_rfl
    have hmA_le : mA ≤ mass u A := by
      dsimp only [mA]; split_ifs with h
      · exact Finset.sup'_le h _ fun a _ => mass_mono hu_nn Finset.inter_subset_right
      · exact Finset.sum_nonneg fun z _ => hu_nn z
    have ha_le_mA : ∀ a ∈ S.erase c, mass u (outNbhd D a ∩ A) ≤ mA := fun a ha => by
      have hne : (S.erase c).Nonempty := ⟨a, ha⟩
      simp only [mA, hne, ↓reduceDIte]
      exact Finset.le_sup' (fun a => mass u (outNbhd D a ∩ A)) ha
    let zb : ℝ := max 0 (mass u (outNbhd D c ∩ A) - mA / (q : ℝ))
    have hzb_nn : 0 ≤ zb := le_max_left _ _
    let w2 : V → ℝ := fun v => u v + (if v = c then mA else 0) + (if v = b₀ then zb else 0)
    have hw2_nn : ∀ v ∈ B ∪ S, 0 ≤ w2 v := fun v _ => by
      dsimp only [w2]
      have h1 : (0 : ℝ) ≤ if v = c then mA else 0 := by split_ifs <;> linarith
      have h2 : (0 : ℝ) ≤ if v = b₀ then zb else 0 := by split_ifs <;> linarith
      linarith [hu_nn v]
    have hcBS : c ∈ B ∪ S := Finset.mem_union_right _ hcS
    have hb₀BS : b₀ ∈ B ∪ S := Finset.mem_union_left _ hb₀_B
    have hmass_w2 : mass w2 (B ∪ S) = mass u (B ∪ S) + mA + zb := by
      unfold mass
      simp only [w2, Finset.sum_add_distrib, Finset.sum_ite_eq', hcBS, hb₀BS, ↓reduceIte]
    have hBS_sum : mass u (B ∪ S) = T - mass u A := by
      unfold mass; rw [Finset.sum_union hdSB.symm]; unfold mass at hT_AB; linarith
    -- Every vertex `v ∈ B ∪ S` achieves `w2 v + q * w2(O_v ∩ (B ∪ S)) ≥ T + 1`!
    have hge_T1 : ∀ v ∈ B ∪ S, T + 1 ≤ w2 v + (q : ℝ) * mass w2 (outNbhd D v ∩ (B ∪ S)) := by
      intro v hv
      have hout_w2 : mass w2 (outNbhd D v ∩ (B ∪ S)) =
          mass u (outNbhd D v ∩ (B ∪ S)) +
          (if c ∈ outNbhd D v then mA else 0) +
          (if b₀ ∈ outNbhd D v then zb else 0) := by
        unfold mass
        simp only [w2, Finset.sum_add_distrib, Finset.sum_ite_eq']
        congr 1
        · congr 1
          by_cases hcO : c ∈ outNbhd D v <;> simp [hcO, hcBS]
        · by_cases hbO : b₀ ∈ outNbhd D v <;> simp [hbO, hb₀BS]
      rw [hout_w2]
      have hrv := hrow v; rw [hsp_BS v] at hrv
      have hc_nn : (0 : ℝ) ≤ if c ∈ outNbhd D v then mA else 0 := by split_ifs <;> linarith
      have hb_nn : (0 : ℝ) ≤ if b₀ ∈ outNbhd D v then zb else 0 := by split_ifs <;> linarith
      have hvc_nn : (0 : ℝ) ≤ if v = c then mA else 0 := by split_ifs <;> linarith
      have hvb_nn : (0 : ℝ) ≤ if v = b₀ then zb else 0 := by split_ifs <;> linarith
      rcases Finset.mem_union.mp hv with hvB | hvS
      · have hnoA : outNbhd D v ∩ A = ∅ := by
          ext a; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
          intro hva haA; exact hnoBA v hvB a haA hva
        rw [hnoA, mass_empty, add_zero] at hrv
        dsimp only [w2]; nlinarith
      · by_cases hvc : v = c
        · rw [hvc] at hrv ⊢
          dsimp only [w2]
          simp only [↓reduceIte, hb₀_out]
          have hzb_ge : mass u (outNbhd D c ∩ A) - mA / (q : ℝ) ≤ zb := le_max_right _ _
          have hqzb : (q : ℝ) * mass u (outNbhd D c ∩ A) - mA ≤ (q : ℝ) * zb := by
            have := mul_le_mul_of_nonneg_left hzb_ge hq_pos.le
            have hdiv : (q : ℝ) * (mA / (q : ℝ)) = mA := mul_div_cancel₀ mA (ne_of_gt hq_pos)
            linarith
          have h1 : (0 : ℝ) ≤ if c = b₀ then zb else 0 := by split_ifs <;> linarith
          have h2 : (0 : ℝ) ≤ if c ∈ outNbhd D c then mA else 0 := by split_ifs <;> linarith
          have hq2 : (0 : ℝ) ≤ (q : ℝ) * (if c ∈ outNbhd D c then mA else 0) :=
            mul_nonneg hq_pos.le h2
          linarith
        · have hcv : c ∈ outNbhd D v := mem_outNbhd.mpr (hsink v hvS hvc)
          have ha_le : mass u (outNbhd D v ∩ A) ≤ mA := ha_le_mA v (Finset.mem_erase.mpr ⟨hvc, hvS⟩)
          dsimp only [w2]
          simp only [hcv, ↓reduceIte]
          nlinarith
    -- By `WeightedCH (D.induce (B ∪ S)) q`, `T + 1 ≤ mass w2 (B ∪ S)`, hence `mass u A < mA + zb`!
    have hgt_A : mass u A < mA + zb := by
      by_contra hle
      push Not at hle
      refine not_forall_gt_of_weightedCH hW_BS hw2_nn fun v hv => ?_
      rw [hmass_w2, hBS_sum]
      linarith [hge_T1 v hv]
    have hzb_pos : 0 < mass u (outNbhd D c ∩ A) - mA / (q : ℝ) := by
      by_contra hle
      have hzb0 : zb = 0 := max_eq_left (not_lt.mp hle)
      linarith [hmA_le]
    have hzb_eq : zb = mass u (outNbhd D c ∩ A) - mA / (q : ℝ) := max_eq_right hzb_pos.le
    have hineq2 : (q : ℝ) * mass u A < (q : ℝ) * mass u (outNbhd D c ∩ A) + ((q : ℝ) - 1) * mA := by
      rw [hzb_eq] at hgt_A
      have hmul := mul_lt_mul_of_pos_left hgt_A hq_pos
      have hdiv : (q : ℝ) * (mA / (q : ℝ)) = mA := mul_div_cancel₀ mA (ne_of_gt hq_pos)
      linarith
    -- `mA > 0` (else `mass u A < mass u (O_c ∩ A)`, impossible!), so `S \ {c}` is nonempty and attains `mA`!
    have hSc_ne : (S.erase c).Nonempty := by
      by_contra hemp
      have hmA0 : mA = 0 := by simp [mA, hemp]
      rw [hmA0, mul_zero, add_zero] at hineq2
      have hle : mass u (outNbhd D c ∩ A) ≤ mass u A := mass_mono hu_nn Finset.inter_subset_right
      nlinarith
    obtain ⟨aStar, haStar_mem, haStar_eq⟩ := Finset.exists_mem_eq_sup' hSc_ne (fun a => mass u (outNbhd D a ∩ A))
    have hmA_eq : mA = mass u (outNbhd D aStar ∩ A) := by
      simp only [mA, hSc_ne, ↓reduceDIte]; exact haStar_eq
    -- Step 3: `QFree(q)` traps `W_A := O_c ∩ A`: every `a ∈ W_A` has `O_a ⊆ A`!
    let WA : Finset V := outNbhd D c ∩ A
    have hWA_ne : WA.Nonempty := hc_hits A B hdSA hdSB hdAB hnoBA hsp_BS hT_AB hW_BS
    have hWA_prop : WA ≠ Finset.univ := by
      intro heq; obtain ⟨b, hbB⟩ := hBne
      have hbA : b ∈ A := (Finset.mem_inter.mp (heq ▸ Finset.mem_univ b)).2
      exact Finset.disjoint_left.mp hdAB hbA hbB
    have hW_WA : WeightedCH (D.induce WA) q := weightedCH_proper_of_isMinimalPosSupport hmin hWA_ne hWA_prop
    have hWA_trap : ∀ a ∈ WA, outNbhd D a ⊆ A := by
      intro a ha z hz
      have hca : D.adj c a := mem_outNbhd.mp (Finset.mem_inter.mp ha).1
      have haA : a ∈ A := (Finset.mem_inter.mp ha).2
      have haz : D.adj a z := mem_outNbhd.mp hz
      have hmem : z ∈ S ∪ A ∪ B := hcovAB ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hmem with hSA | hB
      · rcases Finset.mem_union.mp hSA with hS | hA
        · by_cases hzc : z = c
          · exact False.elim (hOr c a hca (hzc ▸ haz))
          · exact False.elim (hno3 z c a (hsink z hS hzc) hca haz)
        · exact hA
      · exact False.elim (hnoAB a haA z hB haz)
    -- Apply `WeightedCH (D.induce WA) q` to `u`: some `a ∈ WA` has `u a + q * u(O_a ∩ WA) ≤ u(WA)`.
    have hstep3 : T + 1 ≤ (q : ℝ) * mass u A - ((q : ℝ) - 1) * mass u WA := by
      by_contra hlt
      push Not at hlt
      refine not_forall_gt_of_weightedCH hW_WA (fun v _ => hu_nn v) fun a ha => ?_
      have hsub : outNbhd D a \ (outNbhd D a ∩ WA) ⊆ A \ WA := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzO, hznot⟩
        exact Finset.mem_sdiff.mpr ⟨hWA_trap a ha hzO, fun h => hznot (Finset.mem_inter.mpr ⟨hzO, h⟩)⟩
      have hdiff_le : mass u (outNbhd D a) - mass u (outNbhd D a ∩ WA) ≤ mass u A - mass u WA := by
        have h1 : mass u (outNbhd D a \ (outNbhd D a ∩ WA)) + mass u (outNbhd D a ∩ WA) =
            mass u (outNbhd D a) := by
          unfold mass; exact Finset.sum_sdiff Finset.inter_subset_left
        have h2 : mass u (A \ WA) + mass u WA = mass u A := by
          unfold mass; exact Finset.sum_sdiff Finset.inter_subset_right
        have h3 := mass_mono hu_nn hsub
        linarith
      have hra := hrow a
      nlinarith
    refine ⟨aStar, haStar_mem, ?_⟩
    rw [hmA_eq] at hineq2
    linarith
  -- Step 4: Apply `hside` to BOTH `(X, Y)` and `(Y, X)`, multiply by `q`, add, and reach `2q(T+1) < (2q-1)(T+1)`!
  obtain ⟨bStar, _, hX_bound⟩ := hside X Y hXne hYne hdSX hdSY hdXY hcov hnoXY hnoYX
  obtain ⟨aStar, _, hY_bound⟩ := hside Y X hYne hXne hdSY hdSX hdXY.symm
    (by rw [Finset.union_right_comm, hcov]) hnoYX hnoXY
  have hOc_sum : mass u (outNbhd D c ∩ X) + mass u (outNbhd D c ∩ Y) ≤ mass u (outNbhd D c) := by
    have hd : Disjoint (outNbhd D c ∩ X) (outNbhd D c ∩ Y) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdXY
    have hsub : (outNbhd D c ∩ X) ∪ (outNbhd D c ∩ Y) ⊆ outNbhd D c :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have h1 := mass_mono hu_nn hsub
    unfold mass at h1 ⊢; rwa [Finset.sum_union hd] at h1
  have hrc : (q : ℝ) * mass u (outNbhd D c) < T + 1 := by linarith [hrow c, hu_pos' c]
  have hrb : (q : ℝ) * mass u (outNbhd D bStar ∩ X) < T + 1 := by
    have := mass_mono hu_nn (Finset.inter_subset_left (s₁ := outNbhd D bStar) (s₂ := X))
    nlinarith [hrow bStar, hu_pos' bStar]
  have hra : (q : ℝ) * mass u (outNbhd D aStar ∩ Y) < T + 1 := by
    have := mass_mono hu_nn (Finset.inter_subset_left (s₁ := outNbhd D aStar) (s₂ := Y))
    nlinarith [hrow aStar, hu_pos' aStar]
  have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hmulX := mul_lt_mul_of_pos_left hX_bound hq_pos
  have hmulY := mul_lt_mul_of_pos_left hY_bound hq_pos
  nlinarith

/-- Helper: every nonempty finite `QFree(q)` (`q ≥ 3`) tournament contains a dominating sink! -/
private lemma tournament_qFree3_exists_dominating_sink {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 3 ≤ q) (hQ : GaloisResidual.QFree D q)
    {S : Finset V} (hSne : S.Nonempty)
    (htourn : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D.adj a b ∨ D.adj b a) :
    ∃ c ∈ S, ∀ a ∈ S, a ≠ c → D.adj a c := by
  -- A vertex `c ∈ S` minimizing `|O_D(c) ∩ S|` has `|O_D(c) ∩ S| = 0`, hence is a dominating sink!
  obtain ⟨c, hcS, hc_min⟩ := S.exists_min_image (fun v => (S.filter fun w => D.adj v w).card) hSne
  refine ⟨c, hcS, fun a haS hac => ?_⟩
  rcases htourn a haS c hcS hac with hac_adj | hca_adj
  · exact hac_adj
  · exfalso
    -- Since `c → a` and `QFree(q)` (`q ≥ 3`), every `w ∈ O_D(a) ∩ S` must lie in `O_D(c) ∩ S`
    -- (cannot equal `c` by orientation; cannot have `w → c` by no 3-cycle; must be adjacent to `c` by tournament)!
    have hsub : (S.filter fun w => D.adj a w) ⊂ (S.filter fun w => D.adj c w) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, Finset.mem_filter.mpr ⟨haS, hca_adj⟩, fun h => D.loopless a (Finset.mem_filter.mp h).2⟩
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, haw⟩
        have hwc : w ≠ c := fun h =>
          hQ 2 (by omega) (by omega) ⟨c, a, hca_adj, c, h ▸ haw, rfl⟩
        rcases htourn c hcS w hwS hwc.symm with hcw | hwc_adj
        · exact Finset.mem_filter.mpr ⟨hwS, hcw⟩
        · exact False.elim (hQ 3 (by omega) hq ⟨c, a, hca_adj, w, haw, c, hwc_adj, rfl⟩)
    have hlt := Finset.card_lt_card hsub
    have hle := hc_min a haS
    omega

/-- **All-`k`, All-`q` (`q ≥ 3`) Clique-Sum Closure of Hereditary Weighted `CH(q)` (`Neon 167` Cor 3.1):**
If `D ∈ QFree(q)` (`q ≥ 3`) is separated by ANY clique `S` (`V = S ⊔ X ⊔ Y`, no arcs between `X`
and `Y`, every distinct pair in `S` joined by an arc) and both sides `D.induce (X ∪ S)` and
`D.induce (Y ∪ S)` satisfy `HereditaryWeightedCH · q`, then `D` satisfies `HereditaryWeightedCH D q`! -/
theorem cliqueSum_hereditary_weighted_ch {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 3 ≤ q) (hQ : GaloisResidual.QFree D q)
    {S X Y : Finset V} (hdSX : Disjoint S X) (hdSY : Disjoint S Y) (hdXY : Disjoint X Y)
    (hcov : S ∪ X ∪ Y = Finset.univ)
    (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ D.adj x y) (hnoYX : ∀ y ∈ Y, ∀ x ∈ X, ¬ D.adj y x)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D.adj a b ∨ D.adj b a)
    (hXS : HereditaryWeightedCH (D.induce (X ∪ S)) q)
    (hYS : HereditaryWeightedCH (D.induce (Y ∪ S)) q) :
    HereditaryWeightedCH D q := by
  by_contra hfail
  obtain ⟨W, hWne, hWmin⟩ := exists_minimal_support_of_not_hereditary hfail
  -- Inherited `QFree` on `D.induce W`.
  have hQW : GaloisResidual.QFree (D.induce W) q := by
    intro m hm1 hmq ⟨v, hcyc⟩
    have hlift : ∀ {k : ℕ} {a b : {x : V // x ∈ W}}, ReachIn (D.induce W) k a b → ReachIn D k a.1 b.1 := by
      intro k; induction k with
      | zero => intro a b h; exact congrArg Subtype.val h
      | succ k ih => rintro a b ⟨w, haw, hwb⟩; exact ⟨w.1, haw, ih hwb⟩
    exact hQ m hm1 hmq ⟨v.1, hlift hcyc⟩
  -- `W` cannot be contained in `X ∪ S` or `Y ∪ S`!
  have hnot_sub : ∀ (U : Finset V), HereditaryWeightedCH (D.induce U) q → ¬ W ⊆ U := by
    intro U hHU hWU
    let T : Finset {x : V // x ∈ U} := Finset.univ.filter fun x => x.1 ∈ W
    have hTne : T.Nonempty := by
      obtain ⟨w, hw⟩ := hWne; exact ⟨⟨w, hWU hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    have hWT : WeightedCH ((D.induce U).induce T) q := hHU T hTne
    let e : {x : {y : V // y ∈ U} // x ∈ T} ≃ {y : V // y ∈ W} :=
      { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y => ⟨⟨y.1, hWU y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    have hcomap : (D.induce U).induce T = (D.induce W).comap e := rfl
    rw [hcomap, weightedCH_comap_iff] at hWT
    obtain ⟨w, hw, hstrict⟩ := hWmin.1
    obtain ⟨x, hx⟩ := hWT w hw
    have h1 := hstrict x
    rw [chSignedMat_mulVec] at h1
    linarith
  have hWX_ne : (W ∩ X).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hnot_sub (Y ∪ S) hYS fun v hvW => ?_
    have hmem : v ∈ S ∪ X ∪ Y := hcov ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hmem with hSX | hY
    · rcases Finset.mem_union.mp hSX with hS | hX
      · exact Finset.mem_union_right _ hS
      · exact False.elim (Finset.notMem_empty v (hemp ▸ Finset.mem_inter.mpr ⟨hvW, hX⟩))
    · exact Finset.mem_union_left _ hY
  have hWY_ne : (W ∩ Y).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hnot_sub (X ∪ S) hXS fun v hvW => ?_
    have hmem : v ∈ S ∪ X ∪ Y := hcov ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hmem with hSX | hY
    · rcases Finset.mem_union.mp hSX with hS | hX
      · exact Finset.mem_union_right _ hS
      · exact Finset.mem_union_left _ hX
    · exact False.elim (Finset.notMem_empty v (hemp ▸ Finset.mem_inter.mpr ⟨hvW, hY⟩))
  -- Lift the partition `S, X, Y` into `{v : V // v ∈ W}`!
  let SW : Finset {v : V // v ∈ W} := Finset.univ.filter fun v => v.1 ∈ S
  let XW : Finset {v : V // v ∈ W} := Finset.univ.filter fun v => v.1 ∈ X
  let YW : Finset {v : V // v ∈ W} := Finset.univ.filter fun v => v.1 ∈ Y
  have hXW_ne : XW.Nonempty := by
    obtain ⟨x, hx⟩ := hWX_ne; rcases Finset.mem_inter.mp hx with ⟨hxW, hxX⟩
    exact ⟨⟨x, hxW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX⟩⟩
  have hYW_ne : YW.Nonempty := by
    obtain ⟨y, hy⟩ := hWY_ne; rcases Finset.mem_inter.mp hy with ⟨hyW, hyY⟩
    exact ⟨⟨y, hyW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyY⟩⟩
  have hd_SX : Disjoint SW XW := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact Finset.disjoint_left.mp hdSX (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd_SY : Disjoint SW YW := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact Finset.disjoint_left.mp hdSY (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd_XY : Disjoint XW YW := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact Finset.disjoint_left.mp hdXY (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcovW : SW ∪ XW ∪ YW = Finset.univ := by
    ext v; simp only [SW, XW, YW, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hmem : v.1 ∈ S ∪ X ∪ Y := hcov ▸ Finset.mem_univ v.1
    rcases Finset.mem_union.mp hmem with hSX | hY
    · rcases Finset.mem_union.mp hSX with hS | hX
      · exact Or.inl (Or.inl hS)
      · exact Or.inl (Or.inr hX)
    · exact Or.inr hY
  -- If `SW = ∅`, `D.induce W` is disconnected (`XW ⊔ YW`), contradicting minimality of `W`!
  by_cases hSW_ne : SW.Nonempty
  · obtain ⟨c, hcSW, hdom⟩ := tournament_qFree3_exists_dominating_sink hq hQW hSW_ne
      (fun a ha b hb hab => hclique a.1 (Finset.mem_filter.mp ha).2 b.1 (Finset.mem_filter.mp hb).2
        (fun h => hab (Subtype.ext h)))
    exact minimal_support_no_dominated_separator hq hQW hWmin hXW_ne hYW_ne
      hd_SX hd_SY hd_XY hcovW
      (fun x hx y hy => hnoXY x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2)
      (fun y hy x hx => hnoYX y.1 (Finset.mem_filter.mp hy).2 x.1 (Finset.mem_filter.mp hx).2)
      hcSW (Or.inl hdom)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSW_ne
    obtain ⟨w, hw, hstrict⟩ := hWmin.1
    have hXW_prop : XW ≠ Finset.univ := by
      intro heq; obtain ⟨y, hy⟩ := hYW_ne
      exact Finset.disjoint_left.mp hd_XY (heq ▸ Finset.mem_univ y) hy
    have hW_XW := weightedCH_proper_of_isMinimalPosSupport hWmin hXW_ne hXW_prop
    refine not_forall_gt_of_weightedCH hW_XW (fun v _ => hw v) fun v hv => ?_
    have h1 := hstrict v
    rw [chSignedMat_mulVec] at h1
    have hout_eq : outNbhd (D.induce W) v ∩ XW = outNbhd (D.induce W) v := by
      refine Finset.inter_eq_left.mpr fun z hz => ?_
      have hmem : z ∈ SW ∪ XW ∪ YW := hcovW ▸ Finset.mem_univ z
      rw [hSW_ne, Finset.empty_union] at hmem
      rcases Finset.mem_union.mp hmem with hzX | hzY
      · exact hzX
      · exact False.elim (hnoXY v.1 (Finset.mem_filter.mp hv).2 z.1 (Finset.mem_filter.mp hzY).2
          (mem_outNbhd.mp (mem_outNbhd_induce.mp hz)))
    have hle : mass w XW ≤ mass w Finset.univ := mass_mono hw (Finset.subset_univ XW)
    rw [hout_eq]; linarith

end CliqueSumClosure

/-! ## Section 2: Zero-Threshold 3-Block Bridges (`Neon 166` Thm 2.2) & `(q-1)`-Shell Sinks (`Neon 172` Thm 1.2(1)) -/

section ThreeBlockAndShellSinks

/-- Helper for Subcase 2b (`P < ua² * z`) of `threeBlock_bridge_quotient_no_strict_violation`:
convex quadratic endpoint exclusion on `[P', 1/4]`. -/
private lemma threeBlock_subcase2b_convex_contradiction {r z : ℝ}
    (hz_le : z ≤ 1 / 4) (hrz_pos : 0 < r + z)
    (hP'_lt_z : (2 + r) * (1 + 2 * r) / 9 < z)
    (hq_pos : 4 * ((2 + r) * (1 + 2 * r) / 9) * z < (r + z) ^ 2) :
    False := by
  set P' := (2 + r) * (1 + 2 * r) / 9
  have hr_ge : -(1 / 4 : ℝ) < r := by linarith
  have hr_lt : r < 1 / 10 := by
    by_contra hge
    have hge' : 1 / 10 ≤ r := not_lt.mp hge
    have h1 : (21 / 10 : ℝ) ≤ 2 + r := by linarith
    have h2 : (12 / 10 : ℝ) ≤ 1 + 2 * r := by linarith
    have h3 : (21 / 10 : ℝ) * (12 / 10) ≤ (2 + r) * (1 + 2 * r) :=
      mul_le_mul h1 h2 (by norm_num) (by linarith)
    have hP'big : 1 / 4 < P' := by dsimp only [P']; linarith
    linarith
  have hq_at_P' : (r + P') ^ 2 - 4 * P' * P' < 0 := by
    have hfac : (r + P') ^ 2 - 4 * P' * P' = -(P' - r) * (r + 3 * P') := by ring
    have h1 : P' - r = 2 * (1 - r) ^ 2 / 9 := by dsimp only [P']; ring
    have h2 : r + 3 * P' = (2 * (r + 2) ^ 2 - 6) / 3 := by dsimp only [P']; ring
    have h1pos : 0 < P' - r := by
      rw [h1]; exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (by norm_num)
    have h2pos : 0 < r + 3 * P' := by
      have hsq : (7 / 4 : ℝ) ^ 2 ≤ (r + 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      rw [h2]; linarith
    rw [hfac]; linarith [mul_pos h1pos h2pos]
  have hq_at_quarter : (r + 1 / 4) ^ 2 - 4 * P' * (1 / 4) < 0 := by
    have h144 : 144 * ((r + 1 / 4) ^ 2 - 4 * P' * (1 / 4)) = 112 * r ^ 2 - 8 * r - 23 := by
      dsimp only [P']; ring
    have hsq : 0 ≤ (r + 1 / 4) * (1 / 10 - r) := mul_nonneg (by linarith) (by linarith)
    have hneg : 112 * r ^ 2 - 8 * r - 23 < 0 := by
      linarith [show 112 * r ^ 2 - 8 * r - 23 =
        -112 * ((r + 1 / 4) * (1 / 10 - r)) - 124 / 5 * r - 101 / 5 by ring]
    linarith
  have hlen_pos : 0 < 1 / 4 - P' := by linarith
  have hconv : (1 / 4 - P') * ((r + z) ^ 2 - 4 * P' * z) ≤
      (1 / 4 - z) * ((r + P') ^ 2 - 4 * P' * P') +
      (z - P') * ((r + 1 / 4) ^ 2 - 4 * P' * (1 / 4)) := by
    have hident :
        (1 / 4 - z) * ((r + P') ^ 2 - 4 * P' * P') +
        (z - P') * ((r + 1 / 4) ^ 2 - 4 * P' * (1 / 4)) -
        (1 / 4 - P') * ((r + z) ^ 2 - 4 * P' * z) =
        (1 / 4 - P') * (z - P') * (1 / 4 - z) := by ring
    have hnn : 0 ≤ (1 / 4 - P') * (z - P') * (1 / 4 - z) :=
      mul_nonneg (mul_nonneg hlen_pos.le (by linarith)) (by linarith)
    linarith
  have hRHS_neg : (1 / 4 - z) * ((r + P') ^ 2 - 4 * P' * P') +
      (z - P') * ((r + 1 / 4) ^ 2 - 4 * P' * (1 / 4)) < 0 := by
    have hA : (1 / 4 - z) * ((r + P') ^ 2 - 4 * P' * P') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hq_at_P'.le
    have hB : (z - P') * ((r + 1 / 4) ^ 2 - 4 * P' * (1 / 4)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hq_at_quarter
    linarith
  have hLHS_pos : 0 < (1 / 4 - P') * ((r + z) ^ 2 - 4 * P' * z) :=
    mul_pos hlen_pos (by linarith)
  linarith

/-- Helper for Subcase 2b (`ub > 0`, `ua + 2 * uf > 0`) of `threeBlock_bridge_quotient_no_strict_violation`. -/
private lemma threeBlock_subcase2b_contradiction
    {ua ub uc uf s₀ s₁ s₂ W₀ W₁ W₂ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₂ : 0 ≤ s₂) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hW₂ : 0 ≤ W₂)
    (hua : 0 < ua) (hub : 0 < ub) (hub_uc_prod : ub * uc ≤ 1 / 4)
    (hsub : 0 < ua + 2 * uf)
    (e1 : s₀ * W₀ + W₂ < ua * W₁)
    (e2 : s₁ * W₁ < uf * W₀ + ub * W₂)
    (e3 : W₁ + s₂ * W₂ < uc * W₀)
    (hsnc_u : max 0 ((2 * ua + uf) / 3) * max 0 ((ua + 2 * uf) / 3) ≤ s₀ * s₁) :
    False := by
  set P := (2 * ua + uf) * (ua + 2 * uf) / 9
  have hP_ge : ua * uf ≤ P := by dsimp only [P]; nlinarith [sq_nonneg (ua - uf)]
  have h2ua_uf : 0 < 2 * ua + uf := by linarith
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hP_le : P ≤ s₀ * s₁ := by
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ (2 * ua + uf) / 3),
        max_eq_right (by linarith : (0 : ℝ) ≤ (ua + 2 * uf) / 3)] at hsnc_u
    dsimp only [P]; linarith
  have hs0_pos : 0 < s₀ := by
    by_contra h; have h0 : s₀ = 0 := by linarith
    rw [h0, zero_mul] at hP_le; linarith
  set ρ := W₁ / W₀
  have hρ_pos : 0 < ρ := div_pos hW₁ hW₀
  have hρ_le : ρ ≤ uc := (div_le_iff₀ hW₀).mpr (by linarith [mul_nonneg hs₂ hW₂])
  set z := ub * ρ
  have hz_le : z ≤ 1 / 4 := by
    have h1 : ub * ρ ≤ ub * uc := mul_le_mul_of_nonneg_left hρ_le hub.le
    dsimp only [z]; linarith
  have helim : ub * s₀ + s₁ * ρ < uf + ua * z := by
    have he1_mul : ub * (s₀ * W₀ + W₂) < ub * (ua * W₁) := mul_lt_mul_of_pos_left e1 hub
    have hcomb : ub * (s₀ * W₀) + s₁ * W₁ < uf * W₀ + ua * ub * W₁ := by linarith
    have hdiv : (ub * (s₀ * W₀) + s₁ * W₁) / W₀ < (uf * W₀ + ua * ub * W₁) / W₀ :=
      div_lt_div_of_pos_right hcomb hW₀
    have hL : (ub * (s₀ * W₀) + s₁ * W₁) / W₀ = ub * s₀ + s₁ * ρ := by
      dsimp only [ρ]; field_simp [ne_of_gt hW₀]
    have hR : (uf * W₀ + ua * ub * W₁) / W₀ = uf + ua * z := by
      dsimp only [z, ρ]; field_simp [ne_of_gt hW₀]
    linarith
  have hs0_lt : s₀ < ua * ρ := by
    have h1 : s₀ * W₀ < ua * W₁ := by linarith
    have h2 := (lt_div_iff₀ hW₀).mpr h1
    dsimp only [ρ]; linarith [show ua * W₁ / W₀ = ua * (W₁ / W₀) by ring]
  have hquad : ub * s₀ ^ 2 + P * ρ < (uf + ua * z) * s₀ := by
    have h1 : P * ρ ≤ s₀ * s₁ * ρ := mul_le_mul_of_nonneg_right hP_le hρ_pos.le
    have h2 : (ub * s₀ + s₁ * ρ) * s₀ < (uf + ua * z) * s₀ := mul_lt_mul_of_pos_right helim hs0_pos
    linarith [show (ub * s₀ + s₁ * ρ) * s₀ = ub * s₀ ^ 2 + s₀ * s₁ * ρ by ring]
  by_cases hPbig : ua ^ 2 * z ≤ P
  · have hfac : ub * s₀ ^ 2 + P * ρ - (P / ua + ua * z) * s₀ =
        (ua * ρ - s₀) * (P / ua - ub * s₀) := by
      dsimp only [z]; field_simp [ne_of_gt hua]; ring
    have hB : 0 ≤ P / ua - ub * s₀ := by
      have hPdiv : ua * z ≤ P / ua :=
        (le_div_iff₀ hua).mpr (by linarith [show ua * z * ua = ua ^ 2 * z by ring])
      have hub_lt : ub * s₀ ≤ ua * z := by
        have h1 : ub * s₀ ≤ ub * (ua * ρ) := mul_le_mul_of_nonneg_left hs0_lt.le hub.le
        linarith [show ub * (ua * ρ) = ua * z by dsimp only [z]; ring]
      linarith
    have hge : (P / ua + ua * z) * s₀ ≤ ub * s₀ ^ 2 + P * ρ := by
      have hprod := mul_nonneg (show 0 ≤ ua * ρ - s₀ by linarith) hB
      linarith
    have hPu : uf ≤ P / ua :=
      (le_div_iff₀ hua).mpr (by linarith [show uf * ua = ua * uf by ring])
    have hPus : uf * s₀ ≤ (P / ua) * s₀ := mul_le_mul_of_nonneg_right hPu hs0_pos.le
    linarith
  · push Not at hPbig
    have hdisc : 4 * P * z < (uf + ua * z) ^ 2 := by
      have hsq : 0 ≤ (2 * ub * s₀ - (uf + ua * z)) ^ 2 := sq_nonneg _
      have h4 : 4 * ub * (ub * s₀ ^ 2 + P * ρ) < 4 * ub * ((uf + ua * z) * s₀) :=
        mul_lt_mul_of_pos_left hquad (by positivity)
      have hPz : 4 * ub * (P * ρ) = 4 * P * z := by dsimp only [z]; ring
      have hexp : (2 * ub * s₀ - (uf + ua * z)) ^ 2 =
          4 * ub * (ub * s₀ ^ 2) - 4 * ub * ((uf + ua * z) * s₀) + (uf + ua * z) ^ 2 := by ring
      linarith
    set r := uf / ua
    have huf_eq : uf = r * ua := (div_mul_cancel₀ uf (ne_of_gt hua)).symm
    have hP_eq : P = ((2 + r) * (1 + 2 * r) / 9) * ua ^ 2 := by
      dsimp only [P]; rw [huf_eq]; ring
    have hpos_sq : 0 < ua ^ 2 := sq_pos_of_pos hua
    have hP'_lt_z : (2 + r) * (1 + 2 * r) / 9 < z := by
      rw [hP_eq] at hPbig
      exact lt_of_mul_lt_mul_right (by linarith) hpos_sq.le
    have hq_pos_val : 4 * ((2 + r) * (1 + 2 * r) / 9) * z < (r + z) ^ 2 := by
      rw [hP_eq, huf_eq] at hdisc
      have h1 : (r * ua + ua * z) ^ 2 = (r + z) ^ 2 * ua ^ 2 := by ring
      have h2 : 4 * (((2 + r) * (1 + 2 * r) / 9) * ua ^ 2) * z =
          (4 * ((2 + r) * (1 + 2 * r) / 9) * z) * ua ^ 2 := by ring
      rw [h1, h2] at hdisc
      exact lt_of_mul_lt_mul_right hdisc hpos_sq.le
    have hrz_pos : 0 < r + z := by
      have hsum_pos : 0 < uf + ua * z := by
        have hpos : 0 < ub * s₀ ^ 2 + P * ρ := by positivity
        exact pos_of_mul_pos_left (lt_trans hpos hquad) hs0_pos.le
      rw [huf_eq] at hsum_pos
      exact pos_of_mul_pos_left (by linarith : 0 < (r + z) * ua) hua.le
    exact threeBlock_subcase2b_convex_contradiction hz_le hrz_pos hP'_lt_z hq_pos_val

/-- **Zero-Threshold 3-Block Biregular Directed-Bridge Quotient Law (`Neon 166` Theorem 2.2(1)):**
For ANY `s₀, s₁, s₂ ≥ 0`, `a, b, c, f ≥ 0` with `b + c ≤ 1` and the 2-block SNC product inequality
`max 0 (2*a + f - 1) * max 0 (a + 2*f - 1) ≤ s₀ * s₁`, NO nonnegative triple `(W₀, W₁, W₂) ≥ 0`
can satisfy all three strict inequalities:
- `(1 - s₀) * W₀ + 3 * a * W₁ > W₀ + W₁ + W₂`,
- `3 * f * W₀ + (1 - s₁) * W₁ + 3 * b * W₂ > W₀ + W₁ + W₂`,
- `3 * c * W₀ + (1 - s₂) * W₂ > W₀ + W₁ + W₂`. -/
theorem threeBlock_bridge_quotient_no_strict_violation
    {s₀ s₁ s₂ a b c f W₀ W₁ W₂ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hbc : b + c ≤ 1)
    (hsnc : max 0 (2 * a + f - 1) * max 0 (a + 2 * f - 1) ≤ s₀ * s₁)
    (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hE1 : W₀ + W₁ + W₂ < (1 - s₀) * W₀ + 3 * a * W₁)
    (hE2 : W₀ + W₁ + W₂ < 3 * f * W₀ + (1 - s₁) * W₁ + 3 * b * W₂)
    (hE3 : W₀ + W₁ + W₂ < 3 * c * W₀ + (1 - s₂) * W₂) :
    False := by
  set ua := 3 * a - 1
  set ub := 3 * b - 1
  set uc := 3 * c - 1
  set uf := 3 * f - 1
  have e1 : s₀ * W₀ + W₂ < ua * W₁ := by dsimp only [ua]; linarith
  have e2 : s₁ * W₁ < uf * W₀ + ub * W₂ := by dsimp only [ub, uf]; linarith
  have e3 : W₁ + s₂ * W₂ < uc * W₀ := by dsimp only [uc]; linarith
  have hW1_pos : 0 < W₁ := by
    by_contra h; have h0 : W₁ = 0 := by linarith
    rw [h0, mul_zero] at e1; nlinarith
  have hua_pos : 0 < ua := by nlinarith
  have hW0_pos : 0 < W₀ := by
    by_contra h; have h0 : W₀ = 0 := by linarith
    rw [h0, mul_zero] at e3; nlinarith
  have huc_pos : 0 < uc := by nlinarith
  have hub_uc : ub + uc ≤ 1 := by dsimp only [ub, uc]; linarith
  have hsnc_u : max 0 ((2 * ua + uf) / 3) * max 0 ((ua + 2 * uf) / 3) ≤ s₀ * s₁ := by
    have h1 : 2 * a + f - 1 = (2 * ua + uf) / 3 := by dsimp only [ua, uf]; ring
    have h2 : a + 2 * f - 1 = (ua + 2 * uf) / 3 := by dsimp only [ua, uf]; ring
    rwa [h1, h2] at hsnc
  set P := (2 * ua + uf) * (ua + 2 * uf) / 9
  have hP_ge : ua * uf ≤ P := by
    dsimp only [P]
    nlinarith [sq_nonneg (ua - uf)]
  -- Case 1: `ub ≤ 0`.
  by_cases hub : ub ≤ 0
  · have e2' : s₁ * W₁ < uf * W₀ := by nlinarith
    have huf_pos : 0 < uf := by nlinarith
    have h1pos : 0 < (2 * ua + uf) / 3 := by linarith
    have h2pos : 0 < (ua + 2 * uf) / 3 := by linarith
    have hP_le : P ≤ s₀ * s₁ := by
      rw [max_eq_right h1pos.le, max_eq_right h2pos.le] at hsnc_u
      dsimp only [P]; linarith
    have hs0_lt : s₀ * W₀ < ua * W₁ := by linarith
    have hmul : (s₀ * W₀) * (s₁ * W₁) < (ua * W₁) * (uf * W₀) := by
      nlinarith [mul_pos hW0_pos hW1_pos]
    have hprod_pos : 0 < W₀ * W₁ := mul_pos hW0_pos hW1_pos
    nlinarith
  · -- Case 2: `0 < ub`.
    push Not at hub
    have hub_uc_prod : ub * uc ≤ 1 / 4 := by nlinarith [sq_nonneg (ub - uc)]
    -- Subcase 2a: `ua + 2 * uf ≤ 0`.
    by_cases hsub : ua + 2 * uf ≤ 0
    · have hW2_lt : W₂ < ua * W₁ := by nlinarith
      have hW1_lt : W₁ < uc * W₀ := by nlinarith
      have hW2_lt' : W₂ < ua * uc * W₀ := by nlinarith
      have h1 : ub * W₂ < (ub * uc) * (ua * W₀) := by nlinarith
      have h2 : (ub * uc) * (ua * W₀) ≤ (1 / 4) * (ua * W₀) :=
        mul_le_mul_of_nonneg_right hub_uc_prod (by nlinarith)
      have h3 : uf * W₀ ≤ -(1 / 2) * (ua * W₀) := by nlinarith
      have h4 : 0 ≤ s₁ * W₁ := mul_nonneg hs₁ hW1_pos.le
      have h5 : 0 < ua * W₀ := mul_pos hua_pos hW0_pos
      linarith
    · -- Subcase 2b: `0 < ua + 2 * uf`.
      push Not at hsub
      exact threeBlock_subcase2b_contradiction hs₀ hs₂ hW0_pos hW1_pos hW₂
        hua_pos hub hub_uc_prod hsub e1 e2 e3 hsnc_u

/-- Threshold-free 3-block biregular directed-bridge structure (`Neon 166` Theorem 2.2), strictly
generalizing `DenseBridgeRigidity.DenseBridgeData` by dropping ALL density thresholds (`a, b, c, f ≥ 0`
completely arbitrary!). -/
structure ThreeBlockDirectedBridgeData {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) where
  qFree3 : GaloisResidual.QFree D 3
  X : Finset V
  Y : Finset V
  Z : Finset V
  X_nonempty : X.Nonempty
  Y_nonempty : Y.Nonempty
  Z_nonempty : Z.Nonempty
  disj_XY : Disjoint X Y
  disj_YZ : Disjoint Y Z
  disj_ZX : Disjoint Z X
  cover : X ∪ Y ∪ Z = Finset.univ
  no_XZ : ∀ x ∈ X, ∀ z ∈ Z, ¬ D.adj x z
  no_ZY : ∀ z ∈ Z, ∀ y ∈ Y, ¬ D.adj z y
  a : ℝ
  b : ℝ
  c : ℝ
  f : ℝ
  out_XY : ∀ x ∈ X, ((outNbhd D x ∩ Y).card : ℝ) = a * (Y.card : ℝ)
  in_XY : ∀ y ∈ Y, ((inNbhd D y ∩ X).card : ℝ) = a * (X.card : ℝ)
  out_YZ : ∀ y ∈ Y, ((outNbhd D y ∩ Z).card : ℝ) = b * (Z.card : ℝ)
  in_YZ : ∀ z ∈ Z, ((inNbhd D z ∩ Y).card : ℝ) = b * (Y.card : ℝ)
  out_ZX : ∀ z ∈ Z, ((outNbhd D z ∩ X).card : ℝ) = c * (X.card : ℝ)
  in_ZX : ∀ x ∈ X, ((inNbhd D x ∩ Z).card : ℝ) = c * (Z.card : ℝ)
  out_YX : ∀ y ∈ Y, ((outNbhd D y ∩ X).card : ℝ) = f * (X.card : ℝ)
  in_YX : ∀ x ∈ X, ((inNbhd D x ∩ Y).card : ℝ) = f * (Y.card : ℝ)

/-- Every `DenseBridgeData` is a special case of `ThreeBlockDirectedBridgeData`. -/
def ThreeBlockDirectedBridgeData.ofDenseBridge {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (B : DenseBridgeData D) : ThreeBlockDirectedBridgeData D where
  qFree3 := B.qFree3
  X := B.X; Y := B.Y; Z := B.Z
  X_nonempty := B.X_nonempty; Y_nonempty := B.Y_nonempty; Z_nonempty := B.Z_nonempty
  disj_XY := B.disj_XY; disj_YZ := B.disj_YZ; disj_ZX := B.disj_ZX
  cover := B.cover; no_XZ := B.no_XZ; no_ZY := B.no_ZY
  a := B.a; b := B.b; c := B.c; f := B.f
  out_XY := B.out_XY; in_XY := B.in_XY; out_YZ := B.out_YZ; in_YZ := B.in_YZ
  out_ZX := B.out_ZX; in_ZX := B.in_ZX; out_YX := B.out_YX; in_YX := B.in_YX

/-- **Unconditional Zero-Threshold 3-Block Biregular Directed-Bridge `WeightedCH D 3` (`Neon 166` Thm 2.2(2)):**
EVERY finite 3-block biregular `QFree(3)` digraph `D` on `X ⊔ Y ⊔ Z` with `no_XZ`, `no_ZY`,
internally regular blocks (`IsBlockInternalRegular`), and ARBITRARY cross densities `a, b, c, f ≥ 0`
satisfies **`WeightedCH D 3`** unconditionally! -/
theorem zeroThreshold_threeBlock_directedBridge_weighted_ch3 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (B : ThreeBlockDirectedBridgeData D)
    {dX dY dZ : ℕ}
    (hregX : IsBlockInternalRegular D B.X dX)
    (hregY : IsBlockInternalRegular D B.Y dY)
    (hregZ : IsBlockInternalRegular D B.Z dZ) :
    WeightedCH D 3 := by
  have hXpos : (0 : ℝ) < (B.X.card : ℝ) := Nat.cast_pos.mpr B.X_nonempty.card_pos
  have hYpos : (0 : ℝ) < (B.Y.card : ℝ) := Nat.cast_pos.mpr B.Y_nonempty.card_pos
  have hZpos : (0 : ℝ) < (B.Z.card : ℝ) := Nat.cast_pos.mpr B.Z_nonempty.card_pos
  -- Step 1: 3-cycle pigeonhole `b + c ≤ 1` when `a > 0` (and if `a = 0` or `c = 0`, trivial!).
  -- Actually prove `b + c ≤ 1` whenever `0 < B.a`!
  have ha_nn : 0 ≤ B.a := by
    obtain ⟨x, hx⟩ := B.X_nonempty
    have h := B.out_XY x hx; nlinarith [Nat.cast_nonneg (α := ℝ) (outNbhd D x ∩ B.Y).card]
  have hb_nn : 0 ≤ B.b := by
    obtain ⟨y, hy⟩ := B.Y_nonempty
    have h := B.out_YZ y hy; nlinarith [Nat.cast_nonneg (α := ℝ) (outNbhd D y ∩ B.Z).card]
  have hc_nn : 0 ≤ B.c := by
    obtain ⟨z, hz⟩ := B.Z_nonempty
    have h := B.out_ZX z hz; nlinarith [Nat.cast_nonneg (α := ℝ) (outNbhd D z ∩ B.X).card]
  have hbc_of_apos : 0 < B.a → B.b + B.c ≤ 1 := by
    intro ha_pos
    obtain ⟨x, hx⟩ := B.X_nonempty
    have hxy_pos : 0 < (outNbhd D x ∩ B.Y).card := by
      have h := B.out_XY x hx
      have hpos : (0 : ℝ) < ((outNbhd D x ∩ B.Y).card : ℝ) := by rw [h]; exact mul_pos ha_pos hYpos
      exact_mod_cast hpos
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hxy_pos
    have hxy : D.adj x y := mem_outNbhd.mp (Finset.mem_inter.mp hy).1
    have hyY : y ∈ B.Y := (Finset.mem_inter.mp hy).2
    have hdisj : Disjoint (outNbhd D y ∩ B.Z) (inNbhd D x ∩ B.Z) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hyz : D.adj y z := mem_outNbhd.mp (Finset.mem_inter.mp hz1).1
      have hzx : D.adj z x := mem_inNbhd.mp (Finset.mem_inter.mp hz2).1
      exact B.qFree3 3 (by omega) le_rfl ⟨x, y, hxy, z, hyz, x, hzx, rfl⟩
    have hsub : (outNbhd D y ∩ B.Z) ∪ (inNbhd D x ∩ B.Z) ⊆ B.Z :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have hcR : ((outNbhd D y ∩ B.Z).card : ℝ) + ((inNbhd D x ∩ B.Z).card : ℝ) ≤ (B.Z.card : ℝ) := by
      exact_mod_cast hc
    rw [B.out_YZ y hyY, B.in_ZX x hx] at hcR
    nlinarith
  -- Step 2: Internal block slacks `s₀, s₁, s₂ ≥ 0` and 2-block SNC on `D.induce (X ∪ Y)`!
  set s₀ : ℝ := 1 - (1 + 3 * (dX : ℝ)) / (B.X.card : ℝ)
  set s₁ : ℝ := 1 - (1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ)
  set s₂ : ℝ := 1 - (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ)
  have hblock_slack_nn : ∀ (S : Finset V) (d : ℕ), S.Nonempty → IsBlockInternalRegular D S d →
      0 ≤ 1 - (1 + 3 * (d : ℝ)) / (S.card : ℝ) := by
    intro S d hSne hreg
    obtain ⟨v₀, hv₀⟩ := hSne
    have : Nonempty {x : V // x ∈ S} := ⟨⟨v₀, hv₀⟩⟩
    have hQS : GaloisResidual.QFree (D.induce S) 3 := by
      intro m hm1 hmq ⟨v, hcyc⟩
      have hlift : ∀ {k : ℕ} {a b : {x : V // x ∈ S}}, ReachIn (D.induce S) k a b → ReachIn D k a.1 b.1 := by
        intro k; induction k with
        | zero => intro a b h; exact congrArg Subtype.val h
        | succ k ih => rintro a b ⟨w, haw, hwb⟩; exact ⟨w.1, haw, ih hwb⟩
      exact B.qFree3 m hm1 hmq ⟨v.1, hlift hcyc⟩
    have hregS : ∀ v : {x : V // x ∈ S}, (outNbhd (D.induce S) v).card = d ∧
        (inNbhd (D.induce S) v).card = d := by
      intro v; constructor
      · have hbij : (outNbhd (D.induce S) v).card = (outNbhd D v.1 ∩ S).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy; exact Finset.mem_inter.mpr ⟨mem_outNbhd_induce.mp hy, y.2⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hzS⟩
            exact ⟨⟨z, hzS⟩, mem_outNbhd_induce.mpr hzO, rfl⟩
        rw [hbij]; exact (hreg v.1 v.2).1
      · have hbij : (inNbhd (D.induce S) v).card = (inNbhd D v.1 ∩ S).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy; exact Finset.mem_inter.mpr ⟨mem_inNbhd_induce.mp hy, y.2⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hzS⟩
            exact ⟨⟨z, hzS⟩, mem_inNbhd_induce.mpr hzI, rfl⟩
        rw [hbij]; exact (hreg v.1 v.2).2
    have h3d := regular_qFree3_card_ge hQS hregS
    rw [Fintype.card_coe] at h3d
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, hv₀⟩)
    have h3dR : 1 + 3 * (d : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h3d
    rw [sub_nonneg, div_le_one hSpos]; exact h3dR
  have hs₀ : 0 ≤ s₀ := hblock_slack_nn B.X dX B.X_nonempty hregX
  have hs₁ : 0 ≤ s₁ := hblock_slack_nn B.Y dY B.Y_nonempty hregY
  have hs₂ : 0 ≤ s₂ := hblock_slack_nn B.Z dZ B.Z_nonempty hregZ
  -- 2-block SNC product inequality on `D.induce (X ∪ Y)` via `StationaryQuadratic.biregular_twoBlock_secondNbhd_product_bound`!
  have hsnc : max 0 (2 * B.a + B.f - 1) * max 0 (B.a + 2 * B.f - 1) ≤ s₀ * s₁ := by
    let XY : Finset V := B.X ∪ B.Y
    let V0 : Finset {v : V // v ∈ XY} := Finset.univ.filter fun v => v.1 ∈ B.X
    let V1 : Finset {v : V // v ∈ XY} := Finset.univ.filter fun v => v.1 ∈ B.Y
    have hV0_card : V0.card = B.X.card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, Finset.mem_union_left _ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hV1_card : V1.card = B.Y.card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy; exact ⟨⟨y, Finset.mem_union_right _ hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    obtain ⟨x₀, hx₀⟩ := B.X_nonempty
    obtain ⟨y₀, hy₀⟩ := B.Y_nonempty
    set d01 : ℕ := (outNbhd D x₀ ∩ B.Y).card
    set d10 : ℕ := (outNbhd D y₀ ∩ B.X).card
    have hd01_eq : (d01 : ℝ) = B.a * (B.Y.card : ℝ) := B.out_XY x₀ hx₀
    have hd10_eq : (d10 : ℝ) = B.f * (B.X.card : ℝ) := B.out_YX y₀ hy₀
    have hQXY : GaloisResidual.QFree (D.induce XY) 3 := by
      intro m hm1 hmq ⟨v, hcyc⟩
      have hlift : ∀ {k : ℕ} {u w : {x : V // x ∈ XY}}, ReachIn (D.induce XY) k u w → ReachIn D k u.1 w.1 := by
        intro k; induction k with
        | zero => intro u w h; exact congrArg Subtype.val h
        | succ k ih => rintro u w ⟨z, huz, hzw⟩; exact ⟨z.1, huz, ih hzw⟩
      exact B.qFree3 m hm1 hmq ⟨v.1, hlift hcyc⟩
    have hB2 : IsBiregularTwoBlock (D.induce XY) V0 V1 dX dY d01 d10 := by
      refine
        { disj := by
            rw [Finset.disjoint_left]; intro v h1 h2
            exact Finset.disjoint_left.mp B.disj_XY (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          cover := by
            ext v; simp only [V0, V1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact Finset.mem_union.mp v.2
          nonempty₀ := ⟨⟨x₀, Finset.mem_union_left _ hx₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
          nonempty₁ := ⟨⟨y₀, Finset.mem_union_right _ hy₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩⟩
          out₀₀ := fun v hv => by
            have hbij : (outNbhd (D.induce XY) v ∩ V0).card = (outNbhd D v.1 ∩ B.X).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hz0⟩
                exact Finset.mem_inter.mpr ⟨mem_outNbhd_induce.mp hzO, (Finset.mem_filter.mp hz0).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hzX⟩
                exact ⟨⟨z, Finset.mem_union_left _ hzX⟩, Finset.mem_inter.mpr
                  ⟨mem_outNbhd_induce.mpr hzO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzX⟩⟩, rfl⟩
            rw [hbij]; exact (hregX v.1 (Finset.mem_filter.mp hv).2).1
          in₀₀ := fun v hv => by
            have hbij : (inNbhd (D.induce XY) v ∩ V0).card = (inNbhd D v.1 ∩ B.X).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hz0⟩
                exact Finset.mem_inter.mpr ⟨mem_inNbhd_induce.mp hzI, (Finset.mem_filter.mp hz0).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hzX⟩
                exact ⟨⟨z, Finset.mem_union_left _ hzX⟩, Finset.mem_inter.mpr
                  ⟨mem_inNbhd_induce.mpr hzI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzX⟩⟩, rfl⟩
            rw [hbij]; exact (hregX v.1 (Finset.mem_filter.mp hv).2).2
          out₁₁ := fun v hv => by
            have hbij : (outNbhd (D.induce XY) v ∩ V1).card = (outNbhd D v.1 ∩ B.Y).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hz1⟩
                exact Finset.mem_inter.mpr ⟨mem_outNbhd_induce.mp hzO, (Finset.mem_filter.mp hz1).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hzY⟩
                exact ⟨⟨z, Finset.mem_union_right _ hzY⟩, Finset.mem_inter.mpr
                  ⟨mem_outNbhd_induce.mpr hzO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzY⟩⟩, rfl⟩
            rw [hbij]; exact (hregY v.1 (Finset.mem_filter.mp hv).2).1
          in₁₁ := fun v hv => by
            have hbij : (inNbhd (D.induce XY) v ∩ V1).card = (inNbhd D v.1 ∩ B.Y).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hz1⟩
                exact Finset.mem_inter.mpr ⟨mem_inNbhd_induce.mp hzI, (Finset.mem_filter.mp hz1).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hzY⟩
                exact ⟨⟨z, Finset.mem_union_right _ hzY⟩, Finset.mem_inter.mpr
                  ⟨mem_inNbhd_induce.mpr hzI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzY⟩⟩, rfl⟩
            rw [hbij]; exact (hregY v.1 (Finset.mem_filter.mp hv).2).2
          out₀₁ := fun v hv => by
            have hbij : (outNbhd (D.induce XY) v ∩ V1).card = (outNbhd D v.1 ∩ B.Y).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hz1⟩
                exact Finset.mem_inter.mpr ⟨mem_outNbhd_induce.mp hzO, (Finset.mem_filter.mp hz1).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hzY⟩
                exact ⟨⟨z, Finset.mem_union_right _ hzY⟩, Finset.mem_inter.mpr
                  ⟨mem_outNbhd_induce.mpr hzO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzY⟩⟩, rfl⟩
            rw [hbij]
            exact_mod_cast (B.out_XY v.1 (Finset.mem_filter.mp hv).2).trans hd01_eq.symm
          out₁₀ := fun v hv => by
            have hbij : (outNbhd (D.induce XY) v ∩ V0).card = (outNbhd D v.1 ∩ B.X).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hz0⟩
                exact Finset.mem_inter.mpr ⟨mem_outNbhd_induce.mp hzO, (Finset.mem_filter.mp hz0).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hzX⟩
                exact ⟨⟨z, Finset.mem_union_left _ hzX⟩, Finset.mem_inter.mpr
                  ⟨mem_outNbhd_induce.mpr hzO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzX⟩⟩, rfl⟩
            rw [hbij]
            exact_mod_cast (B.out_YX v.1 (Finset.mem_filter.mp hv).2).trans hd10_eq.symm
          in₀₁ := fun v hv => by
            have hbij : (inNbhd (D.induce XY) v ∩ V0).card = (inNbhd D v.1 ∩ B.X).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hz0⟩
                exact Finset.mem_inter.mpr ⟨mem_inNbhd_induce.mp hzI, (Finset.mem_filter.mp hz0).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hzX⟩
                exact ⟨⟨z, Finset.mem_union_left _ hzX⟩, Finset.mem_inter.mpr
                  ⟨mem_inNbhd_induce.mpr hzI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzX⟩⟩, rfl⟩
            rw [hbij, hV0_card, hV1_card]
            have hR : ((inNbhd D v.1 ∩ B.X).card : ℝ) * (B.Y.card : ℝ) = (d01 : ℝ) * (B.X.card : ℝ) := by
              rw [B.in_XY v.1 (Finset.mem_filter.mp hv).2, hd01_eq]; ring
            exact_mod_cast hR
          in₁₀ := fun v hv => by
            have hbij : (inNbhd (D.induce XY) v ∩ V1).card = (inNbhd D v.1 ∩ B.Y).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hz1⟩
                exact Finset.mem_inter.mpr ⟨mem_inNbhd_induce.mp hzI, (Finset.mem_filter.mp hz1).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzI, hzY⟩
                exact ⟨⟨z, Finset.mem_union_right _ hzY⟩, Finset.mem_inter.mpr
                  ⟨mem_inNbhd_induce.mpr hzI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzY⟩⟩, rfl⟩
            rw [hbij, hV0_card, hV1_card]
            have hR : ((inNbhd D v.1 ∩ B.Y).card : ℝ) * (B.X.card : ℝ) = (d10 : ℝ) * (B.Y.card : ℝ) := by
              rw [B.in_YX v.1 (Finset.mem_filter.mp hv).2, hd10_eq]; ring
            exact_mod_cast hR }
    have hprod := (biregular_twoBlock_secondNbhd_product_bound hQXY hB2).2.2.2
    have hAeq : twoBlockA V0 dX = s₀ := by unfold twoBlockA; rw [hV0_card]
    have hBeq : twoBlockB V1 dY = s₁ := by unfold twoBlockB; rw [hV1_card]
    have hPeq : twoBlockP V1 d01 = B.a := by
      unfold twoBlockP; rw [hV1_card, hd01_eq, mul_div_cancel_right₀ _ (ne_of_gt hYpos)]
    have hQeq : twoBlockQ V0 d10 = B.f := by
      unfold twoBlockQ; rw [hV0_card, hd10_eq, mul_div_cancel_right₀ _ (ne_of_gt hXpos)]
    rwa [hAeq, hBeq, hPeq, hQeq] at hprod
  -- Step 3: Average `w v + 3 * w(O_v)` over each block `X, Y, Z`!
  intro w hw
  by_contra hfail
  push Not at hfail
  set W₀ := mass w B.X
  set W₁ := mass w B.Y
  set W₂ := mass w B.Z
  have hW₀ : 0 ≤ W₀ := Finset.sum_nonneg fun v _ => hw v
  have hW₁ : 0 ≤ W₁ := Finset.sum_nonneg fun v _ => hw v
  have hW₂ : 0 ≤ W₂ := Finset.sum_nonneg fun v _ => hw v
  have hW_tot : mass w Finset.univ = W₀ + W₁ + W₂ := by
    dsimp only [W₀, W₁, W₂]; unfold mass
    rw [← B.cover, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨B.disj_ZX.symm, B.disj_YZ⟩),
      Finset.sum_union B.disj_XY]
  -- Helper: double-count `∑_{v ∈ S} w(O_v ∩ T) = ∑_{u ∈ T} w u * |I_u ∩ S|`.
  have hdc : ∀ (S T : Finset V),
      ∑ v ∈ S, mass w (outNbhd D v ∩ T) = ∑ u ∈ T, w u * ((inNbhd D u ∩ S).card : ℝ) := by
    intro S T
    have hL : ∀ v ∈ S, mass w (outNbhd D v ∩ T) = ∑ u ∈ T, if D.adj v u then w u else 0 := by
      intro v _
      unfold mass
      have hf : outNbhd D v ∩ T = T.filter fun u => D.adj v u := by ext u; simp [mem_outNbhd, and_comm]
      rw [hf, Finset.sum_filter]
    have hR : ∀ u ∈ T, w u * ((inNbhd D u ∩ S).card : ℝ) = ∑ v ∈ S, if D.adj v u then w u else 0 := by
      intro u _
      have hf : inNbhd D u ∩ S = S.filter fun v => D.adj v u := by ext v; simp [mem_inNbhd, and_comm]
      rw [hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl fun u hu => (hR u hu).symm]
  have hout_split3 : ∀ v : V,
      mass w (outNbhd D v) = mass w (outNbhd D v ∩ B.X) + mass w (outNbhd D v ∩ B.Y) + mass w (outNbhd D v ∩ B.Z) := by
    intro v
    have h1 : (outNbhd D v ∩ B.X) ∪ (outNbhd D v ∩ B.Y) ∪ (outNbhd D v ∩ B.Z) = outNbhd D v := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hu
        have hmem : u ∈ B.X ∪ B.Y ∪ B.Z := B.cover ▸ Finset.mem_univ u
        rcases Finset.mem_union.mp hmem with hXY | hZ
        · rcases Finset.mem_union.mp hXY with hX | hY
          · exact Or.inl (Or.inl ⟨hu, hX⟩)
          · exact Or.inl (Or.inr ⟨hu, hY⟩)
        · exact Or.inr ⟨hu, hZ⟩
    have hd1 : Disjoint (outNbhd D v ∩ B.X) (outNbhd D v ∩ B.Y) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right B.disj_XY
    have hd2 : Disjoint ((outNbhd D v ∩ B.X) ∪ (outNbhd D v ∩ B.Y)) (outNbhd D v ∩ B.Z) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right B.disj_ZX.symm,
         Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right B.disj_YZ⟩
    unfold mass; conv_lhs => rw [← h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  -- Block X average inequality:
  have hE1 : W₀ + W₁ + W₂ < (1 - s₀) * W₀ + 3 * B.a * W₁ := by
    have hsum : (B.X.card : ℝ) * (W₀ + W₁ + W₂) < ∑ x ∈ B.X, (w x + 3 * mass w (outNbhd D x)) := by
      calc (B.X.card : ℝ) * (W₀ + W₁ + W₂) = ∑ _x ∈ B.X, mass w Finset.univ := by
            rw [hW_tot, Finset.sum_const, nsmul_eq_mul]
        _ < ∑ x ∈ B.X, (w x + 3 * mass w (outNbhd D x)) := Finset.sum_lt_sum_of_nonempty B.X_nonempty
              fun x _ => by have := hfail x; norm_num at this ⊢; exact this
    have heval : ∑ x ∈ B.X, (w x + 3 * mass w (outNbhd D x)) =
        (1 + 3 * (dX : ℝ)) * W₀ + 3 * B.a * (B.X.card : ℝ) * W₁ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hout_split3, Finset.sum_add_distrib]
      have hXX : ∑ x ∈ B.X, mass w (outNbhd D x ∩ B.X) = (dX : ℝ) * W₀ := by
        rw [hdc B.X B.X]
        calc ∑ u ∈ B.X, w u * ((inNbhd D u ∩ B.X).card : ℝ)
            = ∑ u ∈ B.X, w u * (dX : ℝ) := Finset.sum_congr rfl fun u hu => by rw [(hregX u hu).2]
          _ = (dX : ℝ) * W₀ := by rw [← Finset.sum_mul, mul_comm]; rfl
      have hXY : ∑ x ∈ B.X, mass w (outNbhd D x ∩ B.Y) = B.a * (B.X.card : ℝ) * W₁ := by
        rw [hdc B.X B.Y]
        calc ∑ u ∈ B.Y, w u * ((inNbhd D u ∩ B.X).card : ℝ)
            = ∑ u ∈ B.Y, w u * (B.a * (B.X.card : ℝ)) := Finset.sum_congr rfl fun u hu => by rw [B.in_XY u hu]
          _ = B.a * (B.X.card : ℝ) * W₁ := by rw [← Finset.sum_mul, mul_comm]; rfl
      have hXZ : ∑ x ∈ B.X, mass w (outNbhd D x ∩ B.Z) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hemp : outNbhd D x ∩ B.Z = ∅ := by
            ext z; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
            intro hxz hzZ; exact B.no_XZ x hx z hzZ hxz
          rw [hemp, mass_empty]
      rw [hXX, hXY, hXZ]; unfold W₀ mass; ring
    rw [heval] at hsum
    have hdiv : (1 - s₀) * (B.X.card : ℝ) = 1 + 3 * (dX : ℝ) := by
      dsimp only [s₀]; field_simp [ne_of_gt hXpos]; ring
    nlinarith
  -- Block Y average inequality:
  have hE2 : W₀ + W₁ + W₂ < 3 * B.f * W₀ + (1 - s₁) * W₁ + 3 * B.b * W₂ := by
    have hsum : (B.Y.card : ℝ) * (W₀ + W₁ + W₂) < ∑ y ∈ B.Y, (w y + 3 * mass w (outNbhd D y)) := by
      calc (B.Y.card : ℝ) * (W₀ + W₁ + W₂) = ∑ _y ∈ B.Y, mass w Finset.univ := by
            rw [hW_tot, Finset.sum_const, nsmul_eq_mul]
        _ < ∑ y ∈ B.Y, (w y + 3 * mass w (outNbhd D y)) := Finset.sum_lt_sum_of_nonempty B.Y_nonempty
              fun y _ => by have := hfail y; norm_num at this ⊢; exact this
    have heval : ∑ y ∈ B.Y, (w y + 3 * mass w (outNbhd D y)) =
        3 * B.f * (B.Y.card : ℝ) * W₀ + (1 + 3 * (dY : ℝ)) * W₁ + 3 * B.b * (B.Y.card : ℝ) * W₂ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hout_split3, Finset.sum_add_distrib]
      have hYX : ∑ y ∈ B.Y, mass w (outNbhd D y ∩ B.X) = B.f * (B.Y.card : ℝ) * W₀ := by
        rw [hdc B.Y B.X]
        calc ∑ u ∈ B.X, w u * ((inNbhd D u ∩ B.Y).card : ℝ)
            = ∑ u ∈ B.X, w u * (B.f * (B.Y.card : ℝ)) := Finset.sum_congr rfl fun u hu => by rw [B.in_YX u hu]
          _ = B.f * (B.Y.card : ℝ) * W₀ := by rw [← Finset.sum_mul, mul_comm]; rfl
      have hYY : ∑ y ∈ B.Y, mass w (outNbhd D y ∩ B.Y) = (dY : ℝ) * W₁ := by
        rw [hdc B.Y B.Y]
        calc ∑ u ∈ B.Y, w u * ((inNbhd D u ∩ B.Y).card : ℝ)
            = ∑ u ∈ B.Y, w u * (dY : ℝ) := Finset.sum_congr rfl fun u hu => by rw [(hregY u hu).2]
          _ = (dY : ℝ) * W₁ := by rw [← Finset.sum_mul, mul_comm]; rfl
      have hYZ : ∑ y ∈ B.Y, mass w (outNbhd D y ∩ B.Z) = B.b * (B.Y.card : ℝ) * W₂ := by
        rw [hdc B.Y B.Z]
        calc ∑ u ∈ B.Z, w u * ((inNbhd D u ∩ B.Y).card : ℝ)
            = ∑ u ∈ B.Z, w u * (B.b * (B.Y.card : ℝ)) := Finset.sum_congr rfl fun u hu => by rw [B.in_YZ u hu]
          _ = B.b * (B.Y.card : ℝ) * W₂ := by rw [← Finset.sum_mul, mul_comm]; rfl
      rw [hYX, hYY, hYZ]; unfold W₁ mass; ring
    rw [heval] at hsum
    have hdiv : (1 - s₁) * (B.Y.card : ℝ) = 1 + 3 * (dY : ℝ) := by
      dsimp only [s₁]; field_simp [ne_of_gt hYpos]; ring
    nlinarith
  -- Block Z average inequality:
  have hE3 : W₀ + W₁ + W₂ < 3 * B.c * W₀ + (1 - s₂) * W₂ := by
    have hsum : (B.Z.card : ℝ) * (W₀ + W₁ + W₂) < ∑ z ∈ B.Z, (w z + 3 * mass w (outNbhd D z)) := by
      calc (B.Z.card : ℝ) * (W₀ + W₁ + W₂) = ∑ _z ∈ B.Z, mass w Finset.univ := by
            rw [hW_tot, Finset.sum_const, nsmul_eq_mul]
        _ < ∑ z ∈ B.Z, (w z + 3 * mass w (outNbhd D z)) := Finset.sum_lt_sum_of_nonempty B.Z_nonempty
              fun z _ => by have := hfail z; norm_num at this ⊢; exact this
    have heval : ∑ z ∈ B.Z, (w z + 3 * mass w (outNbhd D z)) =
        3 * B.c * (B.Z.card : ℝ) * W₀ + (1 + 3 * (dZ : ℝ)) * W₂ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hout_split3, Finset.sum_add_distrib]
      have hZX : ∑ z ∈ B.Z, mass w (outNbhd D z ∩ B.X) = B.c * (B.Z.card : ℝ) * W₀ := by
        rw [hdc B.Z B.X]
        calc ∑ u ∈ B.X, w u * ((inNbhd D u ∩ B.Z).card : ℝ)
            = ∑ u ∈ B.X, w u * (B.c * (B.Z.card : ℝ)) := Finset.sum_congr rfl fun u hu => by rw [B.in_ZX u hu]
          _ = B.c * (B.Z.card : ℝ) * W₀ := by rw [← Finset.sum_mul, mul_comm]; rfl
      have hZY : ∑ z ∈ B.Z, mass w (outNbhd D z ∩ B.Y) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hemp : outNbhd D z ∩ B.Y = ∅ := by
            ext y; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
            intro hzy hyY; exact B.no_ZY z hz y hyY hzy
          rw [hemp, mass_empty]
      have hZZ : ∑ z ∈ B.Z, mass w (outNbhd D z ∩ B.Z) = (dZ : ℝ) * W₂ := by
        rw [hdc B.Z B.Z]
        calc ∑ u ∈ B.Z, w u * ((inNbhd D u ∩ B.Z).card : ℝ)
            = ∑ u ∈ B.Z, w u * (dZ : ℝ) := Finset.sum_congr rfl fun u hu => by rw [(hregZ u hu).2]
          _ = (dZ : ℝ) * W₂ := by rw [← Finset.sum_mul, mul_comm]; rfl
      rw [hZX, hZY, hZZ]; unfold W₂ mass; ring
    rw [heval] at hsum
    have hdiv : (1 - s₂) * (B.Z.card : ℝ) = 1 + 3 * (dZ : ℝ) := by
      dsimp only [s₂]; field_simp [ne_of_gt hZpos]; ring
    nlinarith
  -- If `B.a = 0`, `hE1` immediately fails; otherwise `0 < B.a` gives `b + c ≤ 1` and Part 1 closes!
  by_cases ha0 : B.a = 0
  · rw [ha0] at hE1; nlinarith
  · exact threeBlock_bridge_quotient_no_strict_violation hs₀ hs₁ hs₂
      (hbc_of_apos (lt_of_le_of_ne ha_nn (Ne.symm ha0))) hsnc hW₀ hW₁ hW₂ hE1 hE2 hE3

/-- **4-Line Zero-Induction Weighted `CH(q)` for `(q - 1)`-Shell Sink-Admitting Digraphs
(`Neon 172` Theorem 1.2(1), All `q ≥ 2`):**
Let `D ∈ QFree(q)` (`q ≥ 2`) be a finite nonempty digraph in which for every vertex `v` and every
`k ∈ {1, ..., q - 1}`, the punctured forward BFS ball `B_k^+(v) = outBall D v k \ {v}` is either
empty or contains a sink `u_k ∈ B_k^+(v)` (`∀ z ∈ B_k^+(v), ¬ D.adj u_k z`). Then `D` satisfies
**`WeightedCH D q`** unconditionally! -/
theorem qFree_shell_sink_weighted_ch {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : GaloisResidual.QFree D q)
    (hshell : ∀ v : V, ∀ k : ℕ, 1 ≤ k → k ≤ q - 1 →
      (outBall D v k \ {v}).Nonempty →
      ∃ u ∈ outBall D v k \ {v}, ∀ z ∈ outBall D v k \ {v}, ¬ D.adj u z) :
    WeightedCH D q := by
  intro w hw
  by_contra hfail
  push Not at hfail
  -- Pick `v* ∈ argmax_v w v`.
  obtain ⟨vStar, _, hv_max⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
  set W := mass w Finset.univ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- For `k = 1, ..., q - 1`, `B_k^+(v*)` is nonempty (since `O_{v*} ≠ ∅`), so pick a sink `u_k`!
  have hO_ne : (outNbhd D vStar).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := hfail vStar
    rw [hemp, mass_empty, mul_zero, add_zero] at h1
    have hle : w vStar ≤ W := Finset.single_le_sum (fun v _ => hw v) (Finset.mem_univ vStar)
    linarith
  have hball_ne : ∀ k : ℕ, 1 ≤ k → (outBall D vStar k \ {vStar}).Nonempty := by
    intro k hk
    obtain ⟨y, hy⟩ := hO_ne
    have hvy : D.adj vStar y := mem_outNbhd.mp hy
    refine ⟨y, Finset.mem_sdiff.mpr ⟨(mem_outBall D).mpr ((dirDist_le_coe_iff D).mpr ⟨1, hk, ⟨y, hvy, rfl⟩⟩), ?_⟩⟩
    simp only [Finset.mem_singleton]
    intro hyv; rw [hyv] at hvy; exact D.loopless vStar hvy
  have hex_u : ∀ k : ℕ, 1 ≤ k → k ≤ q - 1 →
      ∃ u : V, u ∈ outBall D vStar k \ {vStar} ∧
        outNbhd D u ⊆ outBall D vStar (k + 1) \ outBall D vStar k := by
    intro k hk1 hkq
    obtain ⟨u, huB, hu_sink⟩ := hshell vStar k hk1 hkq (hball_ne k hk1)
    refine ⟨u, huB, fun z hz => ?_⟩
    have huz : D.adj u z := mem_outNbhd.mp hz
    rcases Finset.mem_sdiff.mp huB with ⟨hu_ball, _⟩
    obtain ⟨d, hdk, hwalk⟩ := (dirDist_le_coe_iff D).mp ((mem_outBall D).mp hu_ball)
    have hz_in : z ∈ outBall D vStar (k + 1) :=
      (mem_outBall D).mpr ((dirDist_le_coe_iff D).mpr ⟨d + 1, by omega,
        (hasDirWalk_succ_iff_snoc D vStar z d).mpr ⟨u, hwalk, huz⟩⟩)
    have hz_not : z ∉ outBall D vStar k := by
      intro hzB
      by_cases hzv : z = vStar
      · rw [hzv] at huz
        have hcyc : ReachIn D (d + 1) vStar vStar :=
          (hasDirWalk_succ_iff_snoc D vStar vStar d).mpr ⟨u, hwalk, huz⟩
        exact hQ (d + 1) (by omega) (by omega) ⟨vStar, hcyc⟩
      · exact hu_sink z (Finset.mem_sdiff.mpr ⟨hzB, by simp [hzv]⟩) huz
    exact Finset.mem_sdiff.mpr ⟨hz_in, hz_not⟩
  let uFin : ∀ j : Fin (q - 1), V := fun j =>
    Classical.choose (hex_u (j.1 + 1) (by omega) (by omega))
  have huFin_sub : ∀ j : Fin (q - 1),
      outNbhd D (uFin j) ⊆ outBall D vStar (j.1 + 2) \ outBall D vStar (j.1 + 1) := fun j =>
    (Classical.choose_spec (hex_u (j.1 + 1) (by omega) (by omega))).2
  -- Verify `outNbhd D v* ⊆ outBall D v* 1 \ outBall D v* 0`!
  have hO_sub : outNbhd D vStar ⊆ outBall D vStar 1 \ outBall D vStar 0 := by
    intro z hz
    have hvz : D.adj vStar z := mem_outNbhd.mp hz
    refine Finset.mem_sdiff.mpr ⟨(mem_outBall D).mpr ((dirDist_le_coe_iff D).mpr ⟨1, le_rfl, ⟨z, hvz, rfl⟩⟩), ?_⟩
    rw [outBall_zero]; simp only [Finset.mem_singleton]
    intro hzv; rw [hzv] at hvz; exact D.loopless vStar hvz
  -- Define `Layer : Fin (q + 1) → Finset V` sitting inside pairwise disjoint shells!
  let Shell : Fin (q + 1) → Finset V := fun i =>
    if i.1 = 0 then outBall D vStar 0
    else outBall D vStar i.1 \ outBall D vStar (i.1 - 1)
  have hShell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (q + 1))) Shell := by
    intro i _ j _ hij
    change Disjoint (Shell i) (Shell j)
    rw [Finset.disjoint_left]
    intro z hzi hzj
    have haux : ∀ a b : Fin (q + 1), a.1 < b.1 → z ∈ Shell a → z ∈ Shell b → False := by
      intro a b hab hza hzb
      have hb0 : b.1 ≠ 0 := by omega
      simp only [Shell, hb0, ↓reduceIte] at hzb
      have hza_ball : z ∈ outBall D vStar a.1 := by
        dsimp only [Shell] at hza; split_ifs at hza with ha0
        · rw [ha0]; exact hza
        · exact (Finset.mem_sdiff.mp hza).1
      exact (Finset.mem_sdiff.mp hzb).2 (outBall_mono D vStar (by omega : a.1 ≤ b.1 - 1) hza_ball)
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact haux i j hlt hzi hzj
    · exact hij (Fin.ext heq)
    · exact haux j i hgt hzj hzi
  -- Sum the masses of the disjoint shells (`≤ W`) and compare with `hfail`!
  have htot_ge : mass w (Shell ⟨0, by omega⟩) + mass w (Shell ⟨1, by omega⟩) +
      ∑ j : Fin (q - 1), mass w (Shell ⟨j.1 + 2, by omega⟩) ≤ W := by
    have hidx : (∑ i : Fin (q + 1), mass w (Shell i)) =
        mass w (Shell ⟨0, by omega⟩) + mass w (Shell ⟨1, by omega⟩) +
        ∑ j : Fin (q - 1), mass w (Shell ⟨j.1 + 2, by omega⟩) := by
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin q, mass w (Shell i.succ)) =
          mass w (Shell ⟨1, by omega⟩) + ∑ j : Fin (q - 1), mass w (Shell ⟨j.1 + 2, by omega⟩) := by
        let e : Fin ((q - 1) + 1) ≃ Fin q := finCongr (by omega)
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
        · exact congrArg (fun k => mass w (Shell k)) (Fin.ext (by simp [e]))
        · exact congrArg (fun k => mass w (Shell k)) (Fin.ext (by simp [e]))
      have h0 : (0 : Fin (q + 1)) = ⟨0, by omega⟩ := rfl
      rw [h0, htail]; ring
    rw [← hidx]
    unfold W mass
    rw [← Finset.sum_biUnion hShell_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hw v
  have hS0 : w vStar = mass w (Shell ⟨0, by omega⟩) := by
    simp [Shell, outBall_zero, mass]
  have hS1 : mass w (outNbhd D vStar) ≤ mass w (Shell ⟨1, by omega⟩) :=
    mass_mono hw hO_sub
  have hSj : ∀ j : Fin (q - 1), mass w (outNbhd D (uFin j)) ≤ mass w (Shell ⟨j.1 + 2, by omega⟩) :=
    fun j => mass_mono hw (huFin_sub j)
  -- Multiply `htot_ge` by `q` and substitute `q * w(O_x) > W - w x`!
  have hsum_gt : (W - w vStar) + ∑ j : Fin (q - 1), (W - w (uFin j)) <
      (q : ℝ) * (mass w (outNbhd D vStar) + ∑ j : Fin (q - 1), mass w (outNbhd D (uFin j))) := by
    rw [mul_add, Finset.mul_sum]
    have h0 : W - w vStar < (q : ℝ) * mass w (outNbhd D vStar) := by linarith [hfail vStar]
    have hj : ∑ j : Fin (q - 1), (W - w (uFin j)) ≤
        ∑ j : Fin (q - 1), (q : ℝ) * mass w (outNbhd D (uFin j)) :=
      Finset.sum_le_sum fun j _ => by linarith [hfail (uFin j)]
    linarith
  have hmax_sum : ∑ j : Fin (q - 1), w (uFin j) ≤ ((q : ℝ) - 1) * w vStar := by
    calc ∑ j : Fin (q - 1), w (uFin j)
        ≤ ∑ _j : Fin (q - 1), w vStar := Finset.sum_le_sum fun j _ => hv_max _ (Finset.mem_univ _)
      _ = ((q - 1 : ℕ) : ℝ) * w vStar := by simp
      _ = ((q : ℝ) - 1) * w vStar := by rw [Nat.cast_sub (by omega)]; simp
  have hsum_W : ∑ _j : Fin (q - 1), W = ((q : ℝ) - 1) * W := by
    simp [Nat.cast_sub (by omega : 1 ≤ q)]
  have hL : (W - w vStar) + ∑ j : Fin (q - 1), (W - w (uFin j)) =
      (q : ℝ) * W - w vStar - ∑ j : Fin (q - 1), w (uFin j) := by
    rw [Finset.sum_sub_distrib, hsum_W]; ring
  have hShell_le : mass w (outNbhd D vStar) + ∑ j : Fin (q - 1), mass w (outNbhd D (uFin j)) ≤
      mass w (Shell ⟨1, by omega⟩) + ∑ j : Fin (q - 1), mass w (Shell ⟨j.1 + 2, by omega⟩) :=
    add_le_add hS1 (Finset.sum_le_sum fun j _ => hSj j)
  nlinarith

end ThreeBlockAndShellSinks

/-! ## Section 3: 4-Line Real Non-Normal Filtration Pair-Law, `5d + 3 ≤ 2n`, & `v_∞ < 2/5` (`Neon 175` Thm 1.1(3)) -/

section RealFiltrationTwoFifths

/-- **Weighted 3-Step Filtration Pair-Law (`Neon 175` Theorem 1.1(3) / `Neon 168` Thm 5):**
For EVERY finite `QFree(3)` digraph `D` and EVERY nonnegative probability weight `w` (`∑ w = 1`),
summing `w u * w v * (3 * w(O_u ∩ R_v) + 3 * w(R_u ∩ I_v) + 4 * w(R_u ∩ R_v)) ≥ 0` over all arcs
`u → v` cancels the transitive-triangle triple sum identically and yields:
`0 ≤ ∑_{u → v} w u * w v * (4 - 3 * (w u + w v) - outMass D w u - 4 * outMass D w v - 4 * inMass D w u - inMass D w v)`. -/
theorem qFree3_weighted_pairLaw_twoFifths {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (hsum1 : ∑ v : V, w v = 1) :
    0 ≤ ∑ u : V, ∑ v : V, if D.adj u v then
      w u * w v * (4 - 3 * (w u + w v) - outMass D w u - 4 * outMass D w v -
        4 * inMass D w u - inMass D w v) else 0 := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hno3 : ∀ a b c : V, D.adj a b → D.adj b c → ¬ D.adj c a := fun a b c hab hbc hca =>
    hQ 3 (by omega) le_rfl ⟨a, b, hab, c, hbc, a, hca, rfl⟩
  -- For any `x`, partition `V = {x} ⊔ O_x ⊔ I_x ⊔ R_x`.
  let R : V → Finset V := fun x => Finset.univ \ (insert x (outNbhd D x ∪ inNbhd D x))
  have hpart_x : ∀ x : V, mass w (R x) = 1 - w x - outMass D w x - inMass D w x := by
    intro x
    have hxO : x ∉ outNbhd D x := fun h => D.loopless x (mem_outNbhd.mp h)
    have hxI : x ∉ inNbhd D x := fun h => D.loopless x (mem_inNbhd.mp h)
    have hdOI : Disjoint (outNbhd D x) (inNbhd D x) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact hOr x z (mem_outNbhd.mp h1) (mem_inNbhd.mp h2)
    have h1 : mass w (R x) + mass w (insert x (outNbhd D x ∪ inNbhd D x)) = mass w Finset.univ := by
      unfold R mass; exact Finset.sum_sdiff (Finset.subset_univ _)
    have h2 : mass w (insert x (outNbhd D x ∪ inNbhd D x)) =
        w x + outMass D w x + inMass D w x := by
      unfold outMass inMass mass
      rw [Finset.sum_insert (by simp [hxO, hxI]), Finset.sum_union hdOI]; ring
    have h3 : mass w Finset.univ = 1 := hsum1
    linarith
  -- Helper: on any arc `u → v`, express the 3 nonnegative pair-law cells in terms of `O∩O, O∩I, I∩I`!
  have hcells : ∀ u v : V, D.adj u v →
      mass w (outNbhd D u ∩ R v) = outMass D w u - w v -
        mass w (outNbhd D u ∩ outNbhd D v) - mass w (outNbhd D u ∩ inNbhd D v) ∧
      mass w (R u ∩ inNbhd D v) = inMass D w v - w u -
        mass w (outNbhd D u ∩ inNbhd D v) - mass w (inNbhd D u ∩ inNbhd D v) ∧
      mass w (R u ∩ R v) = 1 - outMass D w u - inMass D w u - outMass D w v - inMass D w v +
        mass w (outNbhd D u ∩ outNbhd D v) + mass w (outNbhd D u ∩ inNbhd D v) +
        mass w (inNbhd D u ∩ inNbhd D v) := by
    intro u v huv
    have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
    have hO_I_emp : outNbhd D v ∩ inNbhd D u = ∅ := by
      ext z; simp only [Finset.mem_inter, mem_outNbhd, mem_inNbhd, Finset.notMem_empty, iff_false, not_and]
      intro hvz hzu; exact hno3 u v z huv hvz hzu
    -- Cell 1: `O_u = {v} ⊔ (O_u ∩ O_v) ⊔ (O_u ∩ I_v) ⊔ (O_u ∩ R_v)`.
    have hC1 : mass w (outNbhd D u ∩ R v) = outMass D w u - w v -
        mass w (outNbhd D u ∩ outNbhd D v) - mass w (outNbhd D u ∩ inNbhd D v) := by
      have hsum_Ou : outMass D w u = w v + mass w (outNbhd D u ∩ outNbhd D v) +
          mass w (outNbhd D u ∩ inNbhd D v) + mass w (outNbhd D u ∩ R v) := by
        unfold outMass mass
        have hvOu : v ∈ outNbhd D u := mem_outNbhd.mpr huv
        have hpart : outNbhd D u = insert v ((outNbhd D u ∩ outNbhd D v) ∪
            (outNbhd D u ∩ inNbhd D v) ∪ (outNbhd D u ∩ R v)) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          constructor
          · intro hz
            by_cases hzv : z = v
            · exact Or.inl hzv
            · right
              by_cases hzOv : z ∈ outNbhd D v
              · exact Or.inl (Or.inl ⟨hz, hzOv⟩)
              · by_cases hzIv : z ∈ inNbhd D v
                · exact Or.inl (Or.inr ⟨hz, hzIv⟩)
                · exact Or.inr ⟨hz, by simp [hzv, hzOv, hzIv]⟩
          · rintro (rfl | ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩))
            · exact hvOu
            · exact h
            · exact h
            · exact h
        have hd1 : Disjoint (outNbhd D u ∩ outNbhd D v) (outNbhd D u ∩ inNbhd D v) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact hOr v z (mem_outNbhd.mp (Finset.mem_inter.mp h1).2) (mem_inNbhd.mp (Finset.mem_inter.mp h2).2)
        have hd2 : Disjoint ((outNbhd D u ∩ outNbhd D v) ∪ (outNbhd D u ∩ inNbhd D v)) (outNbhd D u ∩ R v) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
          rcases Finset.mem_union.mp h1 with h | h
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mp h).2))
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mp h).2))
        have hvnot : v ∉ (outNbhd D u ∩ outNbhd D v) ∪ (outNbhd D u ∩ inNbhd D v) ∪ (outNbhd D u ∩ R v) := by
          simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ,
            true_and, not_or, not_and]
          exact ⟨⟨fun _ h => D.loopless v (mem_outNbhd.mp h), fun _ h => D.loopless v (mem_inNbhd.mp h)⟩,
            fun _ h => h (Finset.mem_insert_self v _)⟩
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert hvnot, Finset.sum_union hd2, Finset.sum_union hd1]; ring
      linarith
    -- Cell 2: `I_v = {u} ⊔ (O_u ∩ I_v) ⊔ (I_u ∩ I_v) ⊔ (R_u ∩ I_v)`.
    have hC2 : mass w (R u ∩ inNbhd D v) = inMass D w v - w u -
        mass w (outNbhd D u ∩ inNbhd D v) - mass w (inNbhd D u ∩ inNbhd D v) := by
      have hsum_Iv : inMass D w v = w u + mass w (outNbhd D u ∩ inNbhd D v) +
          mass w (inNbhd D u ∩ inNbhd D v) + mass w (R u ∩ inNbhd D v) := by
        unfold inMass mass
        have huIv : u ∈ inNbhd D v := mem_inNbhd.mpr huv
        have hpart : inNbhd D v = insert u ((outNbhd D u ∩ inNbhd D v) ∪
            (inNbhd D u ∩ inNbhd D v) ∪ (R u ∩ inNbhd D v)) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          constructor
          · intro hz
            by_cases hzu : z = u
            · exact Or.inl hzu
            · right
              by_cases hzOu : z ∈ outNbhd D u
              · exact Or.inl (Or.inl ⟨hzOu, hz⟩)
              · by_cases hzIu : z ∈ inNbhd D u
                · exact Or.inl (Or.inr ⟨hzIu, hz⟩)
                · exact Or.inr ⟨by simp [hzu, hzOu, hzIu], hz⟩
          · rintro (rfl | ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩))
            · exact huIv
            · exact h
            · exact h
            · exact h
        have hd1 : Disjoint (outNbhd D u ∩ inNbhd D v) (inNbhd D u ∩ inNbhd D v) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact hOr u z (mem_outNbhd.mp (Finset.mem_inter.mp h1).1) (mem_inNbhd.mp (Finset.mem_inter.mp h2).1)
        have hd2 : Disjoint ((outNbhd D u ∩ inNbhd D v) ∪ (inNbhd D u ∩ inNbhd D v)) (R u ∩ inNbhd D v) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
          rcases Finset.mem_union.mp h1 with h | h
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mp h).1))
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mp h).1))
        have hunot : u ∉ (outNbhd D u ∩ inNbhd D v) ∪ (inNbhd D u ∩ inNbhd D v) ∪ (R u ∩ inNbhd D v) := by
          simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ,
            true_and, not_or, not_and]
          exact ⟨⟨fun h _ => D.loopless u (mem_outNbhd.mp h), fun h _ => D.loopless u (mem_inNbhd.mp h)⟩,
            fun h _ => h (Finset.mem_insert_self u _)⟩
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert hunot, Finset.sum_union hd2, Finset.sum_union hd1]; ring
      linarith
    -- Cell 3: `R_u = (R_u ∩ O_v) ⊔ (R_u ∩ I_v) ⊔ (R_u ∩ R_v)` (since `v ∉ R_u`) and
    -- `O_v = (O_u ∩ O_v) ⊔ (R_u ∩ O_v)` (since `u ∉ O_v` and `I_u ∩ O_v = ∅`)!
    have hC3 : mass w (R u ∩ R v) = 1 - outMass D w u - inMass D w u - outMass D w v - inMass D w v +
        mass w (outNbhd D u ∩ outNbhd D v) + mass w (outNbhd D u ∩ inNbhd D v) +
        mass w (inNbhd D u ∩ inNbhd D v) := by
      have hRu_part : mass w (R u) = mass w (R u ∩ outNbhd D v) + mass w (R u ∩ inNbhd D v) +
          mass w (R u ∩ R v) := by
        have hpart : R u = (R u ∩ outNbhd D v) ∪ (R u ∩ inNbhd D v) ∪ (R u ∩ R v) := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · intro hz
            have hzv : z ≠ v := fun h => hz (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_outNbhd.mpr huv)))
            by_cases hzOv : z ∈ outNbhd D v
            · exact Or.inl (Or.inl ⟨hz, hzOv⟩)
            · by_cases hzIv : z ∈ inNbhd D v
              · exact Or.inl (Or.inr ⟨hz, hzIv⟩)
              · exact Or.inr ⟨hz, by simp [hzv, hzOv, hzIv]⟩
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have hd1 : Disjoint (R u ∩ outNbhd D v) (R u ∩ inNbhd D v) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact hOr v z (mem_outNbhd.mp (Finset.mem_inter.mp h1).2) (mem_inNbhd.mp (Finset.mem_inter.mp h2).2)
        have hd2 : Disjoint ((R u ∩ outNbhd D v) ∪ (R u ∩ inNbhd D v)) (R u ∩ R v) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
          rcases Finset.mem_union.mp h1 with h | h
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mp h).2))
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mp h).2))
        unfold mass; conv_lhs => rw [hpart]
        rw [Finset.sum_union hd2, Finset.sum_union hd1]
      have hOv_part : outMass D w v = mass w (outNbhd D u ∩ outNbhd D v) + mass w (R u ∩ outNbhd D v) := by
        have hpart : outNbhd D v = (outNbhd D u ∩ outNbhd D v) ∪ (R u ∩ outNbhd D v) := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · intro hz
            have hzu : z ≠ u := fun h => hOr u v huv (h ▸ mem_outNbhd.mp hz)
            have hzIu : z ∉ inNbhd D u := fun h => hno3 u v z huv (mem_outNbhd.mp hz) (mem_inNbhd.mp h)
            by_cases hzOu : z ∈ outNbhd D u
            · exact Or.inl ⟨hzOu, hz⟩
            · exact Or.inr ⟨by simp [hzu, hzOu, hzIu], hz⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        have hd : Disjoint (outNbhd D u ∩ outNbhd D v) (R u ∩ outNbhd D v) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mp h1).1))
        unfold outMass mass; conv_lhs => rw [hpart]
        rw [Finset.sum_union hd]
      linarith [hpart_x u, hC2]
    exact ⟨hC1, hC2, hC3⟩
  -- All three weighted transitive-triangle sums equal `T₃(w) = ∑_{a → b → c, a → c} w a * w b * w c`!
  let T3 : ℝ := ∑ a : V, ∑ b : V, ∑ c : V,
    if D.adj a b ∧ D.adj b c ∧ D.adj a c then w a * w b * w c else 0
  have hT_OO : (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * mass w (outNbhd D u ∩ outNbhd D v) else 0) = T3 := by
    unfold T3 mass
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : D.adj u v
    · simp only [huv, true_and, ↓reduceIte, Finset.mul_sum]
      have hf : outNbhd D u ∩ outNbhd D v = Finset.univ.filter fun z => D.adj v z ∧ D.adj u z := by
        ext z; simp [mem_outNbhd, and_comm]
      rw [hf, Finset.sum_filter]
    · simp [huv]
  have hT_OI : (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * mass w (outNbhd D u ∩ inNbhd D v) else 0) = T3 := by
    unfold T3 mass
    have h1 : ∀ u v : V, (if D.adj u v then w u * w v * ∑ z ∈ outNbhd D u ∩ inNbhd D v, w z else 0) =
        ∑ z : V, if D.adj u z ∧ D.adj z v ∧ D.adj u v then w u * w z * w v else 0 := by
      intro u v
      by_cases huv : D.adj u v
      · simp only [huv, and_true, ↓reduceIte, Finset.mul_sum]
        have hf : outNbhd D u ∩ inNbhd D v = Finset.univ.filter fun z => D.adj u z ∧ D.adj z v := by
          ext z; simp [mem_outNbhd, mem_inNbhd]
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · simp [huv]
    simp_rw [h1]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have hT_II : (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * mass w (inNbhd D u ∩ inNbhd D v) else 0) = T3 := by
    unfold T3 mass
    have h1 : ∀ u v : V, (if D.adj u v then w u * w v * ∑ z ∈ inNbhd D u ∩ inNbhd D v, w z else 0) =
        ∑ z : V, if D.adj z u ∧ D.adj u v ∧ D.adj z v then w z * w u * w v else 0 := by
      intro u v
      by_cases huv : D.adj u v
      · simp only [huv, true_and, ↓reduceIte, Finset.mul_sum]
        have hf : inNbhd D u ∩ inNbhd D v = Finset.univ.filter fun z => D.adj z u ∧ D.adj z v := by
          ext z; simp [mem_inNbhd]
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · simp [huv]
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  -- Nonnegative combination: `3 * w(O_u ∩ R_v) + 3 * w(R_u ∩ I_v) + 4 * w(R_u ∩ R_v) ≥ 0`!
  have hnn : 0 ≤ ∑ u : V, ∑ v : V, if D.adj u v then
      w u * w v * (3 * mass w (outNbhd D u ∩ R v) + 3 * mass w (R u ∩ inNbhd D v) +
        4 * mass w (R u ∩ R v)) else 0 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · refine mul_nonneg (mul_nonneg (hw u) (hw v)) ?_
        have h1 : 0 ≤ mass w (outNbhd D u ∩ R v) := Finset.sum_nonneg fun z _ => hw z
        have h2 : 0 ≤ mass w (R u ∩ inNbhd D v) := Finset.sum_nonneg fun z _ => hw z
        have h3 : 0 ≤ mass w (R u ∩ R v) := Finset.sum_nonneg fun z _ => hw z
        linarith
      · exact le_rfl
  -- Expand using `hcells` and cancel `-2 T₃ - 2 T₃ + 4 T₃ = 0`!
  have heq : (∑ u : V, ∑ v : V, if D.adj u v then
        w u * w v * (3 * mass w (outNbhd D u ∩ R v) + 3 * mass w (R u ∩ inNbhd D v) +
          4 * mass w (R u ∩ R v)) else 0) =
      (∑ u : V, ∑ v : V, if D.adj u v then
        w u * w v * (4 - 3 * (w u + w v) - outMass D w u - 4 * outMass D w v -
          4 * inMass D w u - inMass D w v) else 0) +
      (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * mass w (outNbhd D u ∩ outNbhd D v) else 0) -
      2 * (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * mass w (outNbhd D u ∩ inNbhd D v) else 0) +
      (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * mass w (inNbhd D u ∩ inNbhd D v) else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : D.adj u v
    · obtain ⟨hC1, hC2, hC3⟩ := hcells u v huv
      simp only [huv, ↓reduceIte, hC1, hC2, hC3]
      ring
    · simp [huv]
  rw [hT_OO, hT_OI, hT_II] at heq
  linarith

/-- **4-Line Real Non-Normal Proof of `5 * d + 3 ≤ 2 * n` (`Neon 175` Thm 1.1(3) / `Neon 168` Thm 5):**
Every finite nonempty `d`-regular (`d ≥ 1`) `QFree(3)` digraph satisfies **`5 * d + 3 ≤ 2 * |V|`**
(zero spectral theory, zero complex numbers!). -/
theorem qFree3_regular_five_mul_deg_add_three_le_two_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {D : Digraph V} (hQ : GaloisResidual.QFree D 3) {d : ℕ} (hd : 1 ≤ d)
    (hout : ∀ v : V, (outNbhd D v).card = d) (hin : ∀ v : V, (inNbhd D v).card = d) :
    5 * d + 3 ≤ 2 * Fintype.card V := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ)
  have hw : ∀ v : V, 0 ≤ w v := fun _ => by positivity
  have hsum1 : ∑ v : V, w v = 1 := by simp [w, ne_of_gt hn_pos]
  have houtM : ∀ v : V, outMass D w v = (d : ℝ) / (Fintype.card V : ℝ) := fun v => by
    unfold outMass mass; simp [w, hout v, div_eq_mul_inv]
  have hinM : ∀ v : V, inMass D w v = (d : ℝ) / (Fintype.card V : ℝ) := fun v => by
    unfold inMass mass; simp [w, hin v, div_eq_mul_inv]
  have hpair := qFree3_weighted_pairLaw_twoFifths hQ hw hsum1
  have heval : (∑ u : V, ∑ v : V, if D.adj u v then
        w u * w v * (4 - 3 * (w u + w v) - outMass D w u - 4 * outMass D w v -
          4 * inMass D w u - inMass D w v) else 0) =
      (d : ℝ) / (Fintype.card V : ℝ) ^ 2 * (4 * (Fintype.card V : ℝ) - 6 - 10 * (d : ℝ)) := by
    have hconst : ∀ u v : V, (if D.adj u v then
        w u * w v * (4 - 3 * (w u + w v) - outMass D w u - 4 * outMass D w v -
          4 * inMass D w u - inMass D w v) else 0) =
        (if D.adj u v then (1 : ℝ) else 0) *
          ((4 * (Fintype.card V : ℝ) - 6 - 10 * (d : ℝ)) / (Fintype.card V : ℝ) ^ 3) := by
      intro u v
      split_ifs
      · simp only [w, houtM, hinM]; field_simp [ne_of_gt hn_pos]; ring
      · ring
    simp_rw [hconst, ← Finset.sum_mul]
    have harcs : (∑ u : V, ∑ v : V, if D.adj u v then (1 : ℝ) else 0) = (Fintype.card V : ℝ) * (d : ℝ) := by
      have h1 : ∀ u : V, (∑ v : V, if D.adj u v then (1 : ℝ) else 0) = (d : ℝ) := fun u => by
        have hf : outNbhd D u = Finset.univ.filter fun v => D.adj u v := by ext v; simp [mem_outNbhd]
        rw [← Finset.sum_filter, ← hf]; simp [hout u]
      simp_rw [h1]; simp
    rw [harcs]; field_simp [ne_of_gt hn_pos]
  rw [heval] at hpair
  have hfac_pos : 0 < (d : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  have hineqR : 0 ≤ 4 * (Fintype.card V : ℝ) - 6 - 10 * (d : ℝ) := by nlinarith
  have hineqN : (5 * d + 3 : ℝ) ≤ (2 * Fintype.card V : ℝ) := by linarith
  exact_mod_cast hineqN

/-- **Strict Weighted Out-Degree Floor `v_∞(D) < 2/5` (`Neon 175` Theorem 1.1(3)):**
For EVERY finite nonempty `QFree(3)` digraph `D` and EVERY probability weight `w ≥ 0` (`∑ w = 1`),
there exists a vertex `u` with **`outMass D w u < 2 / 5`** strictly! -/
theorem qFree3_weighted_exists_outMass_lt_two_fifths {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (hsum1 : ∑ v : V, w v = 1) :
    ∃ u : V, outMass D w u < 2 / 5 := by
  by_contra hge
  push Not at hge
  have hpair := qFree3_weighted_pairLaw_twoFifths hQ hw hsum1
  set E : ℝ := ∑ u : V, ∑ v : V, if D.adj u v then w u * w v else 0
  have hE_eq_out : E = ∑ u : V, w u * outMass D w u := by
    unfold E outMass mass
    refine Finset.sum_congr rfl fun u _ => ?_
    have hf : outNbhd D u = Finset.univ.filter fun v => D.adj u v := by ext v; simp [mem_outNbhd]
    rw [hf, Finset.mul_sum, Finset.sum_filter]
  have hE_eq_in : E = ∑ v : V, w v * inMass D w v := by
    unfold E inMass mass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hf : inNbhd D v = Finset.univ.filter fun u => D.adj u v := by ext u; simp [mem_inNbhd]
    rw [hf, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  have hE_ge : (2 / 5 : ℝ) ≤ E := by
    rw [hE_eq_out]
    calc (2 / 5 : ℝ) = ∑ u : V, w u * (2 / 5) := by rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ u : V, w u * outMass D w u := Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (hge u) (hw u)
  -- Cauchy–Schwarz: `∑ w_u * outMass_u² ≥ E²` and `∑ w_v * inMass_v² ≥ E²`!
  have hCS_out : E ^ 2 ≤ ∑ u : V, w u * (outMass D w u) ^ 2 := by
    have hnn : 0 ≤ ∑ u : V, w u * (outMass D w u - E) ^ 2 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (sq_nonneg _)
    have hexp : ∑ u : V, w u * (outMass D w u - E) ^ 2 =
        (∑ u : V, w u * (outMass D w u) ^ 2) - 2 * E * (∑ u : V, w u * outMass D w u) +
        E ^ 2 * ∑ u : V, w u := by
      simp_rw [show ∀ u : V, w u * (outMass D w u - E) ^ 2 =
        w u * (outMass D w u) ^ 2 - 2 * E * (w u * outMass D w u) + E ^ 2 * w u by intro u; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, ← hE_eq_out, hsum1] at hnn; linarith
  have hCS_in : E ^ 2 ≤ ∑ v : V, w v * (inMass D w v) ^ 2 := by
    have hnn : 0 ≤ ∑ v : V, w v * (inMass D w v - E) ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (hw v) (sq_nonneg _)
    have hexp : ∑ v : V, w v * (inMass D w v - E) ^ 2 =
        (∑ v : V, w v * (inMass D w v) ^ 2) - 2 * E * (∑ v : V, w v * inMass D w v) +
        E ^ 2 * ∑ v : V, w v := by
      simp_rw [show ∀ v : V, w v * (inMass D w v - E) ^ 2 =
        w v * (inMass D w v) ^ 2 - 2 * E * (w v * inMass D w v) + E ^ 2 * w v by intro v; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, ← hE_eq_in, hsum1] at hnn; linarith
  -- Strict positivity of diagonal weight term: `∑_{u → v} w_u w_v (w_u + w_v) > 0`!
  have hdiag_pos : 0 < ∑ u : V, ∑ v : V, if D.adj u v then w u * w v * (w u + w v) else 0 := by
    by_contra hle
    have hzero : (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * (w u + w v) else 0) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        split_ifs; exact mul_nonneg (mul_nonneg (hw u) (hw v)) (by linarith [hw u, hw v]); exact le_rfl)
    have hE0 : E = 0 := by
      unfold E
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => by
        split_ifs; exact mul_nonneg (mul_nonneg (hw a) (hw b)) (by linarith [hw a, hw b]); exact le_rfl)).mp
        hzero u (Finset.mem_univ u)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
        split_ifs; exact mul_nonneg (mul_nonneg (hw u) (hw b)) (by linarith [hw u, hw b]); exact le_rfl)).mp
        h1 v (Finset.mem_univ v)
      by_cases huv : D.adj u v
      · simp only [huv, ↓reduceIte] at h2 ⊢
        rcases mul_eq_zero.mp h2 with hwu | hwsum
        · exact hwu
        · have : w u = 0 := by linarith [hw u, hw v]
          simp [this]
      · simp [huv]
    linarith
  -- Evaluate the 4 degree terms inside `hpair`:
  have hS_Ou : (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * outMass D w u else 0) =
      ∑ u : V, w u * (outMass D w u) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hf : outNbhd D u = Finset.univ.filter fun v => D.adj u v := by ext v; simp [mem_outNbhd]
    unfold outMass mass; rw [hf, Finset.sum_filter]
    simp_rw [show ∀ v : V, (if D.adj u v then w u * w v * (∑ z : V, if D.adj u z then w z else 0) else 0) =
      (if D.adj u v then w v else 0) * (w u * ∑ z : V, if D.adj u z then w z else 0) by
        intro v; split_ifs <;> ring, ← Finset.sum_mul]
    ring
  have hS_Iv : (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * inMass D w v else 0) =
      ∑ v : V, w v * (inMass D w v) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hf : inNbhd D v = Finset.univ.filter fun u => D.adj u v := by ext u; simp [mem_inNbhd]
    unfold inMass mass; rw [hf, Finset.sum_filter]
    simp_rw [show ∀ u : V, (if D.adj u v then w u * w v * (∑ z : V, if D.adj z v then w z else 0) else 0) =
      (if D.adj u v then w u else 0) * (w v * ∑ z : V, if D.adj z v then w z else 0) by
        intro u; split_ifs <;> ring, ← Finset.sum_mul]
    ring
  have hS_Ov : (2 / 5 : ℝ) * E ≤ ∑ u : V, ∑ v : V, if D.adj u v then w u * w v * outMass D w v else 0 := by
    unfold E; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs
    · nlinarith [hge v, mul_nonneg (hw u) (hw v)]
    · simp
  have hS_Iu : (2 / 5 : ℝ) * E ≤ ∑ u : V, ∑ v : V, if D.adj u v then w u * w v * inMass D w u else 0 := by
    have h1 : (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * inMass D w u else 0) =
        ∑ u : V, w u * outMass D w u * inMass D w u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hf : outNbhd D u = Finset.univ.filter fun v => D.adj u v := by ext v; simp [mem_outNbhd]
      unfold outMass mass; rw [hf, Finset.sum_filter]
      simp_rw [show ∀ v : V, (if D.adj u v then w u * w v * inMass D w u else 0) =
        (if D.adj u v then w v else 0) * (w u * inMass D w u) by intro v; split_ifs <;> ring,
        ← Finset.sum_mul]
      ring
    rw [h1, hE_eq_in, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hi_nn : 0 ≤ inMass D w u := Finset.sum_nonneg fun z _ => hw z
    nlinarith [hge u, mul_nonneg (hw u) hi_nn]
  -- Split `hpair` into its 6 summands and derive `4 E > 2 E² + 8 * (2/5) * E ≥ 4 E`!
  have hsplit : (∑ u : V, ∑ v : V, if D.adj u v then
        w u * w v * (4 - 3 * (w u + w v) - outMass D w u - 4 * outMass D w v -
          4 * inMass D w u - inMass D w v) else 0) =
      4 * E - 3 * (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * (w u + w v) else 0) -
      (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * outMass D w u else 0) -
      4 * (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * outMass D w v else 0) -
      4 * (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * inMass D w u else 0) -
      (∑ u : V, ∑ v : V, if D.adj u v then w u * w v * inMass D w v else 0) := by
    unfold E
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hsplit, hS_Ou, hS_Iv] at hpair
  nlinarith

end RealFiltrationTwoFifths

/-! ## Section 4: Continuous Weighted `CH(φ²)` (`Neon 171` Thm 3.2(3)) & Shortcut-Free Weighted CSS (`Neon 170` Thm 2.1) -/

section ContinuousPhiSqAndWeightedCSS

/-- Continuous real-parameter weighted `CH(t)` predicate on a finite digraph `D`:
for every nonnegative weight `w ≥ 0`, some vertex `x` obeys `w x + t * w(O_x) ≤ w(V)`. -/
def WeightedCHReal {V : Type*} [Fintype V] (D : Digraph V) (t : ℝ) : Prop :=
  ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
    ∃ x : V, w x + t * mass w (outNbhd D x) ≤ mass w Finset.univ

/-- Continuous real-parameter load matrix `M(t) = I + t • A`. -/
noncomputable def chLoadMatReal {V : Type*} [DecidableEq V] (D : Digraph V) (t : ℝ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) + t • SignedInverseAndStability.adjMat D

/-- Continuous real-parameter signed matrix `N(t) = I + t • A - J`. -/
noncomputable def chSignedMatReal {V : Type*} [DecidableEq V] (D : Digraph V) (t : ℝ) : Matrix V V ℝ :=
  chLoadMatReal D t - allOnes

lemma chLoadMatReal_mulVec {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (t : ℝ)
    (w : V → ℝ) (i : V) :
    (chLoadMatReal D t *ᵥ w) i = w i + t * mass w (outNbhd D i) := by
  simp only [chLoadMatReal, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, SignedInverseAndStability.adjMat, Matrix.of_apply, mass]
  have hf : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by ext j; simp [mem_outNbhd]
  rw [hf, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma chSignedMatReal_mulVec {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (t : ℝ)
    (w : V → ℝ) (i : V) :
    (chSignedMatReal D t *ᵥ w) i = w i + t * mass w (outNbhd D i) - mass w Finset.univ := by
  rw [chSignedMatReal, sub_allOnes_mulVec, chLoadMatReal_mulVec]; rfl

lemma chSignedMatReal_principalSub {V : Type*} [DecidableEq V] (D : Digraph V) (t : ℝ) (S : Finset V) :
    principalSub (chSignedMatReal D t) S = chSignedMatReal (D.induce S) t := by
  ext i j
  have hadj : (D.induce S).adj i j ↔ D.adj i.1 j.1 := Iff.rfl
  simp only [principalSub, Matrix.submatrix_apply, chSignedMatReal, chLoadMatReal,
    SignedInverseAndStability.adjMat, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, allOnes_apply, smul_eq_mul, hadj]
  by_cases h : i = j
  · subst h; simp [D.loopless i.1]
  · have h' : i.1 ≠ j.1 := fun hv => h (Subtype.ext hv)
    by_cases ha : D.adj i.1 j.1 <;> simp [h, h', ha]

/-- **Unconditional Continuous Weighted `CH(φ²)` Theorem (`Neon 171` Theorem 3.2(3)):**
For EVERY finite nonempty `QFree(3)` digraph `D` and EVERY real `t ∈ [0, (3 + √5) / 2]`
(covering `φ² ≈ 2.618034`, `61.8%` of the `[2, 3]` homotopy interval with exact finite diagonal!),
**`WeightedCHReal D t`** holds unconditionally! -/
theorem qFree3_weighted_ch_real_le_phiSq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_phi : t ≤ (3 + Real.sqrt 5) / 2) :
    WeightedCHReal D t := by
  -- First handle `t ≤ 2` directly from orientation (`∑ w_x² + 2 * ∑_{x → y} w_x w_y ≤ (∑ w)²`)!
  by_cases ht2 : t ≤ 2
  · intro w hw
    by_contra hfail
    push Not at hfail
    have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
    have hW_pos : 0 < mass w Finset.univ := by
      by_contra hle
      have h0 : mass w Finset.univ = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun v _ => hw v)
      have hall0 : ∀ v : V, w v = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hw u).mp h0 v (Finset.mem_univ v)
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have h1 := hfail v₀
      have hm0 : mass w (outNbhd D v₀) = 0 := Finset.sum_eq_zero fun u _ => hall0 u
      rw [h0, hall0 v₀, hm0] at h1; linarith
    have hstrict : (mass w Finset.univ) ^ 2 <
        ∑ x : V, w x * (w x + t * mass w (outNbhd D x)) := by
      have hL : (mass w Finset.univ) ^ 2 = ∑ x : V, w x * mass w Finset.univ := by
        unfold mass; rw [← Finset.sum_mul, sq]
      rw [hL]
      have hex_pos : ∃ x ∈ (Finset.univ : Finset V), w x * mass w Finset.univ <
          w x * (w x + t * mass w (outNbhd D x)) := by
        by_contra hno; push Not at hno
        have hall0 : ∀ x : V, w x = 0 := fun x => by
          by_contra hne
          have hpos : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hne)
          linarith [mul_lt_mul_of_pos_left (hfail x) hpos, hno x (Finset.mem_univ x)]
        have h0 : mass w Finset.univ = 0 := Finset.sum_eq_zero fun x _ => hall0 x
        linarith
      exact Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hfail x).le (hw x)) hex_pos
    set E : ℝ := ∑ x : V, ∑ y : V, if D.adj x y then w x * w y else 0
    have hE_nn : 0 ≤ E := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs; exact mul_nonneg (hw x) (hw y); exact le_rfl
    have hRHS : ∑ x : V, w x * (w x + t * mass w (outNbhd D x)) = (∑ x : V, w x ^ 2) + t * E := by
      have h1 : ∀ x : V, w x * mass w (outNbhd D x) = ∑ y : V, if D.adj x y then w x * w y else 0 := fun x => by
        unfold mass; have hf : outNbhd D x = Finset.univ.filter fun y => D.adj x y := by ext y; simp [mem_outNbhd]
        rw [hf, Finset.mul_sum, Finset.sum_filter]
      simp_rw [mul_add, Finset.sum_add_distrib, ← sq, ← mul_assoc, mul_comm (w _) t, mul_assoc,
        ← Finset.mul_sum, h1]
      rfl
    have h2E : (∑ x : V, w x ^ 2) + 2 * E ≤ (mass w Finset.univ) ^ 2 := by
      have hsq : (mass w Finset.univ) ^ 2 = ∑ x : V, ∑ y : V, w x * w y := by
        unfold mass; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      have hswap : E = ∑ x : V, ∑ y : V, if D.adj y x then w x * w y else 0 := by
        unfold E; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have hdiag : (∑ x : V, w x ^ 2) = ∑ x : V, ∑ y : V, if x = y then w x * w y else 0 :=
        Finset.sum_congr rfl fun x _ => by simp [sq]
      rw [hsq, hdiag, two_mul]
      conv_lhs => arg 2; arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy; simp [D.loopless x]
      · by_cases ha : D.adj x y
        · have hna : ¬ D.adj y x := hOr x y ha
          simp [hxy, ha, hna]
        · by_cases hb : D.adj y x
          · simp [hxy, ha, hb]
          · simp [hxy, ha, hb]; exact mul_nonneg (hw x) (hw y)
    nlinarith
  -- Now `2 < t ≤ (3 + √5) / 2`, so `t² - 3 * t + 1 ≤ 0`!
  push Not at ht2
  have ht_quad : t ^ 2 - 3 * t + 1 ≤ 0 := by
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h1 : 2 * t - 3 ≤ Real.sqrt 5 := by linarith
    have h2 : 0 ≤ 2 * t - 3 := by linarith
    have h3 : (2 * t - 3) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by nlinarith
    nlinarith
  -- Suppose `WeightedCHReal D t` fails; extract a minimal-support principal submatrix `S`!
  intro w hw
  by_contra hfail
  push Not at hfail
  have hsw : HasStrictPosWitness (chSignedMatReal D t) :=
    ⟨w, hw, fun i => by rw [chSignedMatReal_mulVec]; linarith [hfail i]⟩
  obtain ⟨S, hSne, hSmin⟩ := exists_minimalPosSupport_of_hasStrictPosWitness hsw
  rw [chSignedMatReal_principalSub] at hSmin
  let DS := D.induce S
  have hQS : GaloisResidual.QFree DS 3 := by
    intro m hm1 hmq ⟨v, hcyc⟩
    have hlift : ∀ {k : ℕ} {a b : {x : V // x ∈ S}}, ReachIn DS k a b → ReachIn D k a.1 b.1 := by
      intro k; induction k with
      | zero => intro a b h; exact congrArg Subtype.val h
      | succ k ih => rintro a b ⟨z, haz, hzb⟩; exact ⟨z.1, haz, ih hzb⟩
    exact hQ m hm1 hmq ⟨v.1, hlift hcyc⟩
  have hOrS : IsOriented DS := isOriented_of_qFree (by omega) hQS
  -- Extract `u > 0`, `M(t) u = (T + 1) 1`, `T = ∑ u > 0`; set `x := u / (T + 1) > 0`, `σ := T / (T + 1) < 1`!
  obtain ⟨hu_pos, _, _, hMu, _⟩ := minimal_support_sub_allOnes_primal_dual_eq (M := chLoadMatReal DS t) hSmin
  set u := (chSignedMatReal DS t)⁻¹ *ᵥ fun _ => 1
  set T := ∑ j : {x : V // x ∈ S}, u j
  have hu_pos' : ∀ i, 0 < u i := hu_pos
  have hu_row : ∀ i, u i + t * mass u (outNbhd DS i) = T + 1 := fun i => by
    have hi := hMu i; rw [chLoadMatReal_mulVec] at hi; exact hi
  have : Nonempty {x : V // x ∈ S} := by obtain ⟨s, hs⟩ := hSne; exact ⟨⟨s, hs⟩⟩
  have hT_pos : 0 < T := by
    obtain ⟨v₀⟩ := ‹Nonempty {x : V // x ∈ S}›
    have h1 : u v₀ ≤ T := Finset.single_le_sum (fun j _ => (hu_pos' j).le) (Finset.mem_univ v₀)
    linarith [hu_pos' v₀]
  set x : {v : V // v ∈ S} → ℝ := fun i => u i / (T + 1)
  set σ : ℝ := T / (T + 1)
  have hx_pos : ∀ i, 0 < x i := fun i => div_pos (hu_pos' i) (by linarith)
  have hx_nn : ∀ i, 0 ≤ x i := fun i => (hx_pos i).le
  have hσ_pos : 0 < σ := div_pos hT_pos (by linarith)
  have hσ_lt1 : σ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hx_sum : ∑ i, x i = σ := by simp only [x, ← Finset.sum_div]; rfl
  have hx_row : ∀ i, x i + t * mass x (outNbhd DS i) = 1 := by
    intro i
    have hi := hu_row i
    have hm : mass x (outNbhd DS i) = mass u (outNbhd DS i) / (T + 1) := by
      unfold mass; simp only [x, Finset.sum_div]
    rw [hm]; dsimp only [x]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < T + 1)]
    linarith
  -- Every `i` has nonempty proper `O_i = outNbhd DS i`, so `WeightedCHReal (DS.induce O_i) t` holds!
  have hR_lb : ∀ i, (t - 1 + x i) / t ^ 2 ≤
      mass x (Finset.univ \ (insert i (outNbhd DS i ∪ inNbhd DS i))) := by
    intro i
    let Oi := outNbhd DS i
    have hOi_ne : Oi.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 : x i + t * mass x Oi = 1 := hx_row i
      rw [hemp, mass_empty, mul_zero, add_zero] at h1
      have hle : x i ≤ σ := by
        rw [← hx_sum]; exact Finset.single_le_sum (fun j _ => hx_nn j) (Finset.mem_univ i)
      linarith
    have hOi_prop : Oi ≠ Finset.univ := fun heq =>
      DS.loopless i (mem_outNbhd.mp (show i ∈ outNbhd DS i by change i ∈ Oi; rw [heq]; exact Finset.mem_univ i))
    have hOi_W : WeightedCHReal (DS.induce Oi) t := by
      intro w' hw'
      by_contra hnf; push Not at hnf
      apply hSmin.2 Oi hOi_ne hOi_prop
      refine ⟨w', hw', fun j => ?_⟩
      rw [chSignedMatReal_principalSub, chSignedMatReal_mulVec]
      linarith [hnf j]
    obtain ⟨j, hj⟩ := hOi_W (fun z => x z.1) (fun z => hx_nn z.1)
    have hmass_u : mass (fun z : {v // v ∈ Oi} => x z.1) Finset.univ = mass x Oi :=
      Finset.sum_coe_sort Oi x
    have hmass_o : mass (fun z : {v // v ∈ Oi} => x z.1) (outNbhd (DS.induce Oi) j) =
        mass x (outNbhd DS j.1 ∩ Oi) := by
      unfold mass
      refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
      · intro y hy; exact Finset.mem_inter.mpr ⟨mem_outNbhd_induce.mp hy, y.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzO, hzOi⟩
        exact ⟨⟨z, hzOi⟩, mem_outNbhd_induce.mpr hzO, rfl⟩
      · intro _ _; rfl
    rw [hmass_u, hmass_o] at hj
    -- `outNbhd DS j.1 ⊆ Oi ∪ R_i` by `QFree(3)`!
    let Ri := Finset.univ \ (insert i (outNbhd DS i ∪ inNbhd DS i))
    have hsub : outNbhd DS j.1 \ (outNbhd DS j.1 ∩ Oi) ⊆ Ri := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hzO, hznot⟩
      have hij : DS.adj i j.1 := mem_outNbhd.mp j.2
      have hjz : DS.adj j.1 z := mem_outNbhd.mp hzO
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨fun h => hOrS i j.1 hij (h ▸ hjz),
        fun h => hznot (Finset.mem_inter.mpr ⟨hzO, h⟩),
        fun h => hQS 3 (by omega) le_rfl ⟨i, j.1, hij, z, hjz, i, mem_inNbhd.mp h, rfl⟩⟩
    have hdiff : mass x (outNbhd DS j.1) - mass x (outNbhd DS j.1 ∩ Oi) ≤ mass x Ri := by
      have h1 : mass x (outNbhd DS j.1 \ (outNbhd DS j.1 ∩ Oi)) + mass x (outNbhd DS j.1 ∩ Oi) =
          mass x (outNbhd DS j.1) := by unfold mass; exact Finset.sum_sdiff Finset.inter_subset_left
      have h2 := mass_mono hx_nn hsub
      linarith
    have hri := hx_row i; have hrj := hx_row j.1
    -- `1 = x j + t * x(O_j) ≤ x(O_i) + t * x(R_i)`!
    have h1le : 1 ≤ mass x Oi + t * mass x Ri := by nlinarith
    have ht_pos : 0 < t := by linarith
    rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
    nlinarith
  -- Hence for every `i`, `x(I_i) ≤ σ - (2t - 1)/t² - (t² - t + 1)/t² * x i`!
  have hI_ub : ∀ i, mass x (inNbhd DS i) ≤ σ - (2 * t - 1) / t ^ 2 - (t ^ 2 - t + 1) / t ^ 2 * x i := by
    intro i
    let Ri := Finset.univ \ (insert i (outNbhd DS i ∪ inNbhd DS i))
    have hiO : i ∉ outNbhd DS i := fun h => DS.loopless i (mem_outNbhd.mp h)
    have hiI : i ∉ inNbhd DS i := fun h => DS.loopless i (mem_inNbhd.mp h)
    have hdOI : Disjoint (outNbhd DS i) (inNbhd DS i) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact hOrS i z (mem_outNbhd.mp h1) (mem_inNbhd.mp h2)
    have hpart : mass x Ri + x i + mass x (outNbhd DS i) + mass x (inNbhd DS i) = σ := by
      have h1 : mass x Ri + mass x (insert i (outNbhd DS i ∪ inNbhd DS i)) = mass x Finset.univ := by
        unfold Ri mass; exact Finset.sum_sdiff (Finset.subset_univ _)
      have h2 : mass x (insert i (outNbhd DS i ∪ inNbhd DS i)) =
          x i + mass x (outNbhd DS i) + mass x (inNbhd DS i) := by
        unfold mass; rw [Finset.sum_insert (by simp [hiO, hiI]), Finset.sum_union hdOI]; ring
      have h3 : mass x Finset.univ = σ := hx_sum
      linarith
    have hOi_eq : mass x (outNbhd DS i) = (1 - x i) / t := by
      have := hx_row i; field_simp [ne_of_gt (by linarith : (0 : ℝ) < t)]; linarith
    have hR := hR_lb i
    have hcomb : x i + (1 - x i) / t + (t - 1 + x i) / t ^ 2 =
        (2 * t - 1) / t ^ 2 + (t ^ 2 - t + 1) / t ^ 2 * x i := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < t)]; ring
    linarith
  -- Multiply by `x i > 0`, sum over `i`, use exact arc transposition `∑ x_i x(I_i) = (σ - ‖x‖²)/t`!
  set Q2 : ℝ := ∑ i, (x i) ^ 2
  have hQ2_pos : 0 < Q2 := by
    obtain ⟨v₀⟩ := ‹Nonempty {v : V // v ∈ S}›
    have h1 : (x v₀) ^ 2 ≤ Q2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ v₀)
    linarith [sq_pos_of_pos (hx_pos v₀)]
  have htrans : ∑ i, x i * mass x (inNbhd DS i) = (σ - Q2) / t := by
    have hswap : ∑ i, x i * mass x (inNbhd DS i) = ∑ i, x i * mass x (outNbhd DS i) := by
      have hL : ∀ i, x i * mass x (inNbhd DS i) = ∑ j, if DS.adj j i then x j * x i else 0 := fun i => by
        unfold mass; have hf : inNbhd DS i = Finset.univ.filter fun j => DS.adj j i := by ext j; simp [mem_inNbhd]
        rw [hf, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hR : ∀ j, x j * mass x (outNbhd DS j) = ∑ i, if DS.adj j i then x j * x i else 0 := fun j => by
        unfold mass; have hf : outNbhd DS j = Finset.univ.filter fun i => DS.adj j i := by ext i; simp [mem_outNbhd]
        rw [hf, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_comm, Finset.sum_congr rfl fun j _ => (hR j).symm]
    rw [hswap]
    have hterm : ∀ i, x i * mass x (outNbhd DS i) = (x i - (x i) ^ 2) / t := fun i => by
      have hi := hx_row i
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < t)]
      have h1 : x i * mass x (outNbhd DS i) * t = x i * (t * mass x (outNbhd DS i)) := by ring
      rw [h1, show t * mass x (outNbhd DS i) = 1 - x i by linarith]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hx_sum]; rfl
  have hsum_le : (σ - Q2) / t ≤
      (σ - (2 * t - 1) / t ^ 2) * σ - (t ^ 2 - t + 1) / t ^ 2 * Q2 := by
    rw [← htrans]
    calc ∑ i, x i * mass x (inNbhd DS i)
        ≤ ∑ i, x i * (σ - (2 * t - 1) / t ^ 2 - (t ^ 2 - t + 1) / t ^ 2 * x i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hI_ub i) (hx_nn i)
      _ = (σ - (2 * t - 1) / t ^ 2) * (∑ i, x i) - (t ^ 2 - t + 1) / t ^ 2 * (∑ i, (x i) ^ 2) := by
          simp_rw [show ∀ i, x i * (σ - (2 * t - 1) / t ^ 2 - (t ^ 2 - t + 1) / t ^ 2 * x i) =
            (σ - (2 * t - 1) / t ^ 2) * x i - (t ^ 2 - t + 1) / t ^ 2 * (x i) ^ 2 by intro i; ring,
            Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (σ - (2 * t - 1) / t ^ 2) * σ - (t ^ 2 - t + 1) / t ^ 2 * Q2 := by rw [hx_sum]
  -- Multiply by `t² > 0`: `t² * σ² ≥ (3t - 1)*σ + (t - 1)²*Q2 > (3t - 1)*σ`, contradicting `σ < 1` and `t² ≤ 3t - 1`!
  have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg t)
  have hclean : t * (σ - Q2) ≤ (t ^ 2 * σ - (2 * t - 1)) * σ - (t ^ 2 - t + 1) * Q2 := by
    have hL : t ^ 2 * ((σ - Q2) / t) = t * (σ - Q2) := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < t)]
    have hR : t ^ 2 * ((σ - (2 * t - 1) / t ^ 2) * σ - (t ^ 2 - t + 1) / t ^ 2 * Q2) =
        (t ^ 2 * σ - (2 * t - 1)) * σ - (t ^ 2 - t + 1) * Q2 := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < t)]
    linarith
  have hstep : (3 * t - 1) * σ + (t - 1) ^ 2 * Q2 ≤ t ^ 2 * σ ^ 2 := by
    linarith [show (t ^ 2 * σ - (2 * t - 1)) * σ - (t ^ 2 - t + 1) * Q2 - t * (σ - Q2) =
      t ^ 2 * σ ^ 2 - (3 * t - 1) * σ - (t - 1) ^ 2 * Q2 by ring]
  have hstrict : (3 * t - 1) * σ < t ^ 2 * σ ^ 2 := by
    have : 0 < (t - 1) ^ 2 * Q2 := mul_pos (sq_pos_of_pos (by linarith)) hQ2_pos
    linarith
  -- Since `σ < 1` and `t² > 0`, `t² * σ² < t² * σ ≤ (3 * t - 1) * σ`, contradiction!
  have h1 : t ^ 2 * σ ^ 2 < t ^ 2 * σ := by
    have hsq : σ ^ 2 < σ := by nlinarith
    exact mul_lt_mul_of_pos_left hsq (sq_pos_of_pos (by linarith))
  have h2 : t ^ 2 * σ ≤ (3 * t - 1) * σ := mul_le_mul_of_nonneg_right (by linarith) hσ_pos.le
  linarith

/-- **Unconditional Weighted CSS on ALL Shortcut-Free `QFree(3)` Digraphs (`Neon 170` Theorem 2.1(2)):**
For EVERY finite shortcut-free `QFree(3)` digraph `D` (equivalently every finite triangle-free
oriented graph, arbitrary chromatic number!) and EVERY nonnegative vertex weight `w ≥ 0`:
**`2 * fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w`**! -/
theorem shortcutFree_qFree3_two_mul_fasWeight_le_nonEdgeWeight.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    (hsf : ∀ u v z : V, D.adj u v → D.adj v z → ¬ D.adj u z)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    2 * fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w := by
  -- Strong induction on `n = Fintype.card V`!
  suffices hind : ∀ (n : ℕ) (U : Type u) [Fintype U] [DecidableEq U],
      Fintype.card U = n →
      ∀ (G : Digraph U), GaloisResidual.QFree G 3 →
        (∀ u v z : U, G.adj u v → G.adj v z → ¬ G.adj u z) →
        ∀ (w : U → ℝ), (∀ v : U, 0 ≤ w v) →
          2 * fasWeight G (fun u v => w u * w v) ≤ nonEdgeWeight G w by
    exact hind (Fintype.card V) V rfl D hQ hsf w hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ hcard G hQG hsfG w hw
    have hOr : IsOriented G := isOriented_of_qFree (by omega) hQG
    -- Triangle-freeness of the underlying undirected graph of `G`!
    have htf : ∀ a b c : U, (G.adj a b ∨ G.adj b a) → (G.adj b c ∨ G.adj c b) →
        ¬ (G.adj a c ∨ G.adj c a) := by
      intro a b c e1 e2 e3
      rcases e1 with h12 | h21 <;> rcases e2 with h23 | h32 <;> rcases e3 with h13 | h31
      · exact hsfG a b c h12 h23 h13
      · exact hQG 3 (by omega) le_rfl ⟨a, b, h12, c, h23, a, h31, rfl⟩
      · exact hsfG a c b h13 h32 h12
      · exact hsfG c a b h31 h12 h32
      · exact hsfG b a c h21 h13 h23
      · exact hsfG b c a h23 h31 h21
      · exact hQG 3 (by omega) le_rfl ⟨a, c, h13, b, h32, a, h21, rfl⟩
      · exact hsfG c b a h32 h21 h31
    by_cases hn0 : n = 0
    · have hemp : IsEmpty U := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      have hfas0 : fasWeight G (fun u v => w u * w v) ≤ 0 := by
        let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
        calc fasWeight G (fun u v => w u * w v)
            ≤ backArcWeight G e (fun u v => w u * w v) := fasWeight_le_backArcWeight G e _
          _ = 0 := by unfold backArcWeight arcWeightSum; exact Finset.sum_eq_zero fun x _ => hemp.elim x.1
      have hne0 : 0 ≤ nonEdgeWeight G w := nonEdgeWeight_nonneg G hw
      linarith
    have hUne : (Finset.univ : Finset U).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    set W : ℝ := ∑ v : U, w v
    let N : U → Finset U := fun u => outNbhd G u ∪ inNbhd G u
    -- Case 1: Some vertex `u` has `2 * w(N(u)) + w u ≤ W` (i.e. `w(N(u)) ≤ w(R_u)`) -> peel `u`!
    by_cases hex_peel : ∃ u : U, 2 * mass w (N u) + w u ≤ W
    · obtain ⟨u, hu_peel⟩ := hex_peel
      let S : Finset U := Finset.univ.erase u
      have hS_card : Fintype.card {x : U // x ∈ S} < n := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
      have hGS_Q : GaloisResidual.QFree (G.induce S) 3 := by
        intro m hm1 hmq ⟨v, hcyc⟩
        have hlift : ∀ {k : ℕ} {a b : {x : U // x ∈ S}}, ReachIn (G.induce S) k a b → ReachIn G k a.1 b.1 := by
          intro k; induction k with
          | zero => intro a b h; exact congrArg Subtype.val h
          | succ k ihk => rintro a b ⟨z, haz, hzb⟩; exact ⟨z.1, haz, ihk hzb⟩
        exact hQG m hm1 hmq ⟨v.1, hlift hcyc⟩
      have hIH := ih (Fintype.card {x : U // x ∈ S}) hS_card {x : U // x ∈ S} rfl (G.induce S) hGS_Q
        (fun a b c => hsfG a.1 b.1 c.1) (fun x => w x.1) (fun x => hw x.1)
      -- Compare `fasWeight G` with `fasWeight (G.induce S) + w u * min(w(I_u), w(O_u))` via `fasWeight_partition_le`!
      have hd_uS : Disjoint ({u} : Finset U) S := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u _)
      have hcov_uS : ({u} : Finset U) ∪ S = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, S, Finset.mem_erase, Finset.mem_univ,
          and_true, iff_true]; exact em (x = u)
      have hc_nn : ∀ a b : U, 0 ≤ w a * w b := fun a b => mul_nonneg (hw a) (hw b)
      have hfas_pre := fasWeight_partition_le G hc_nn hd_uS hcov_uS
      have hfas_app := fasWeight_partition_le G hc_nn hd_uS.symm (by rw [Finset.union_comm]; exact hcov_uS)
      have hsing0 : fasWeight (G.induce ({u} : Finset U)) (fun a b => w a.1 * w b.1) = 0 :=
        fasWeight_singleton_eq_zero G hc_nn u
      have hcut_in : cutArcWeight G (fun a b => w a * w b) S {u} = w u * mass w (inNbhd G u) := by
        unfold cutArcWeight mass
        simp only [Finset.sum_singleton]
        have hf : inNbhd G u = S.filter fun x => G.adj x u := by
          ext x; simp only [mem_inNbhd, Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => ⟨fun heq => G.loopless u (heq ▸ h), h⟩, fun h => h.2⟩
        rw [hf, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      have hcut_out : cutArcWeight G (fun a b => w a * w b) {u} S = w u * mass w (outNbhd G u) := by
        unfold cutArcWeight mass
        simp only [Finset.sum_singleton]
        have hf : outNbhd G u = S.filter fun x => G.adj u x := by
          ext x; simp only [mem_outNbhd, Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => ⟨fun heq => G.loopless u (heq ▸ h), h⟩, fun h => h.2⟩
        rw [hf, Finset.mul_sum, Finset.sum_filter]
      rw [hsing0, zero_add, hcut_in] at hfas_pre
      rw [hsing0, add_zero, hcut_out] at hfas_app
      -- Non-edge partition: `nonEdgeWeight G w = nonEdgeWeight (G.induce S) + w u * w(R_u)`!
      have hne_part := nonEdgeWeight_partition G w hd_uS hcov_uS
      have hne_sing : nonEdgeWeight (G.induce ({u} : Finset U)) (fun a => w a.1) = 0 := by
        have h2 := two_mul_nonEdgeWeight (G.induce ({u} : Finset U)) (fun a => w a.1)
        have hsum0 : (∑ a : {x : U // x ∈ ({u} : Finset U)}, ∑ b : {x : U // x ∈ ({u} : Finset U)},
            if NonEdge (G.induce ({u} : Finset U)) a b then w a.1 * w b.1 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
            have hab : a = b := Subtype.ext (by
              have ha := Finset.mem_singleton.mp a.2; have hb := Finset.mem_singleton.mp b.2; rw [ha, hb])
            simp [hab, NonEdge]
        linarith
      have hcut_ne : cutNonEdgeWeight G w {u} S = w u * (W - w u - mass w (N u)) := by
        unfold cutNonEdgeWeight
        simp only [Finset.sum_singleton]
        have hsub : N u ⊆ S := fun x hx => by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
          intro hxu; rw [hxu] at hx
          rcases Finset.mem_union.mp hx with h | h
          · exact G.loopless u (mem_outNbhd.mp h)
          · exact G.loopless u (mem_inNbhd.mp h)
        have hRu : (S.filter fun x => NonEdge G u x) = S \ N u := by
          ext x
          rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union,
            mem_outNbhd, mem_inNbhd]
          simp only [Finset.mem_univ, and_true, NonEdge, not_or]
          constructor
          · rintro ⟨hxne, _, h1, h2⟩; exact ⟨hxne, h1, h2⟩
          · rintro ⟨hxne, h1, h2⟩; exact ⟨hxne, hxne.symm, h1, h2⟩
        have hsum_filt : (∑ x ∈ S, if NonEdge G u x then w u * w x else 0) =
            w u * mass w (S \ N u) := by
          rw [← Finset.sum_filter, hRu, ← Finset.mul_sum]; rfl
        have hmass_S : mass w (S \ N u) = W - w u - mass w (N u) := by
          have h1 : mass w (S \ N u) + mass w (N u) = mass w S := by
            unfold mass; exact Finset.sum_sdiff hsub
          have h2 : mass w S + w u = W := by
            unfold mass S W; exact Finset.sum_erase_add Finset.univ w (Finset.mem_univ u)
          linarith
        rw [hsum_filt, hmass_S]
      have hdOI : Disjoint (outNbhd G u) (inNbhd G u) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact hOr u z (mem_outNbhd.mp h1) (mem_inNbhd.mp h2)
      have hN_eq : mass w (N u) = mass w (outNbhd G u) + mass w (inNbhd G u) := by
        unfold N mass; exact Finset.sum_union hdOI
      rw [hne_sing, zero_add, hcut_ne] at hne_part
      nlinarith [hw u]
    · -- Case 2: Every `u` has `W < 2 * w(N(u)) + w u` -> `G` is BIPARTITE on `(N z, univ \ N z)`!
      push Not at hex_peel
      obtain ⟨z, _, hz_max⟩ := Finset.univ.exists_max_image w hUne
      let A : Finset U := N z
      let B : Finset U := Finset.univ \ A
      have hBip : IsBipartite G A B := by
        refine ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ A), ?_, ?_⟩
        · -- `A = N z` is independent (triangle-free)!
          intro x hx y hy hxy
          have hzx : G.adj z x ∨ G.adj x z := by
            rcases Finset.mem_union.mp hx with h | h
            · exact Or.inl (mem_outNbhd.mp h)
            · exact Or.inr (mem_inNbhd.mp h)
          have hzy : G.adj z y ∨ G.adj y z := by
            rcases Finset.mem_union.mp hy with h | h
            · exact Or.inl (mem_outNbhd.mp h)
            · exact Or.inr (mem_inNbhd.mp h)
          exact htf z x y hzx (Or.inl hxy) hzy
        · -- `B = univ \ N z` is independent (else `z, N x, N y` are pairwise disjoint with total mass `> W`)!
          intro x hx y hy hxy
          have hz_notx : z ∉ N x := by
            intro hzx
            have hxA : x ∈ A := by
              rcases Finset.mem_union.mp hzx with h | h
              · exact Finset.mem_union_right _ (mem_inNbhd.mpr (mem_outNbhd.mp h))
              · exact Finset.mem_union_left _ (mem_outNbhd.mpr (mem_inNbhd.mp h))
            exact (Finset.mem_sdiff.mp hx).2 hxA
          have hz_noty : z ∉ N y := by
            intro hzy
            have hyA : y ∈ A := by
              rcases Finset.mem_union.mp hzy with h | h
              · exact Finset.mem_union_right _ (mem_inNbhd.mpr (mem_outNbhd.mp h))
              · exact Finset.mem_union_left _ (mem_outNbhd.mpr (mem_inNbhd.mp h))
            exact (Finset.mem_sdiff.mp hy).2 hyA
          have hd_xy : Disjoint (N x) (N y) := by
            rw [Finset.disjoint_left]; intro v hvx hvy
            have hxv : G.adj x v ∨ G.adj v x := by
              rcases Finset.mem_union.mp hvx with h | h
              · exact Or.inl (mem_outNbhd.mp h)
              · exact Or.inr (mem_inNbhd.mp h)
            have hyv : G.adj y v ∨ G.adj v y := by
              rcases Finset.mem_union.mp hvy with h | h
              · exact Or.inl (mem_outNbhd.mp h)
              · exact Or.inr (mem_inNbhd.mp h)
            exact htf x y v (Or.inl hxy) hyv hxv
          have hsum_le : w z + mass w (N x) + mass w (N y) ≤ W := by
            have h1 : mass w (insert z (N x ∪ N y)) ≤ W :=
              mass_mono hw (Finset.subset_univ _)
            unfold mass at h1 ⊢
            rw [Finset.sum_insert (by simp [hz_notx, hz_noty]), Finset.sum_union hd_xy] at h1
            linarith
          have hwx := hz_max x (Finset.mem_univ x)
          have hwy := hz_max y (Finset.mem_univ y)
          linarith [hex_peel x, hex_peel y]
      exact bipartite_vertexWeighted_two_mul_fas_le_nonEdgeWeight hOr hBip hw

/-- Helper: double-sum expansion of `backArcWeight`. -/
private lemma backArcWeight_eq_double_sum {U : Type*} [Fintype U] [DecidableEq U]
    (G : Digraph U) (σ : U ≃ Fin (Fintype.card U)) (c : U → U → ℝ) :
    backArcWeight G σ c = ∑ u : U, ∑ v : U, if G.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0 := by
  unfold backArcWeight arcWeightSum backArcs
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- **Iterated Lexicographic Blowup Closure of Weighted CSS (`Neon 170` Theorem 2.1(3)):**
If base `B` and every fiber `K i` satisfy weighted CSS (`2 * β_w ≤ γ_w` for all `w ≥ 0`), then
the lexicographic blowup `Digraph.lex B K` also satisfies `2 * β_w ≤ γ_w` for EVERY `w ≥ 0`! -/
theorem lex_two_mul_fasWeight_le_nonEdgeWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (B : Digraph ι) (K : ∀ i, Digraph (α i))
    (hB : ∀ W : ι → ℝ, (∀ i, 0 ≤ W i) → 2 * fasWeight B (fun i j => W i * W j) ≤ nonEdgeWeight B W)
    (hK : ∀ (i : ι) (wi : α i → ℝ), (∀ a, 0 ≤ wi a) →
      2 * fasWeight (K i) (fun a b => wi a * wi b) ≤ nonEdgeWeight (K i) wi)
    {w : (Σ i, α i) → ℝ} (hw : ∀ u, 0 ≤ w u) :
    2 * fasWeight (Digraph.lex B K) (fun u v => w u * w v) ≤ nonEdgeWeight (Digraph.lex B K) w := by
  let W : ι → ℝ := fun i => ∑ a : α i, w ⟨i, a⟩
  have hW_nn : ∀ i, 0 ≤ W i := fun i => Finset.sum_nonneg fun a _ => hw ⟨i, a⟩
  -- 1. Exact non-edge weight additivity: `nonEdgeWeight (lex B K) w = nonEdgeWeight B W + ∑ i, nonEdgeWeight (K i) w_i`!
  have hne_lex : nonEdgeWeight (Digraph.lex B K) w =
      nonEdgeWeight B W + ∑ i : ι, nonEdgeWeight (K i) (fun a => w ⟨i, a⟩) := by
    have h2L := two_mul_nonEdgeWeight (Digraph.lex B K) w
    have h2B := two_mul_nonEdgeWeight B W
    have h2K : ∀ i : ι, 2 * nonEdgeWeight (K i) (fun a => w ⟨i, a⟩) =
        ∑ a : α i, ∑ b : α i, if NonEdge (K i) a b then w ⟨i, a⟩ * w ⟨i, b⟩ else 0 := fun i =>
      two_mul_nonEdgeWeight (K i) (fun a => w ⟨i, a⟩)
    suffices h2eq : (∑ u : Σ i, α i, ∑ v : Σ i, α i, if NonEdge (Digraph.lex B K) u v then w u * w v else 0) =
        (∑ i : ι, ∑ j : ι, if NonEdge B i j then W i * W j else 0) +
        ∑ i : ι, ∑ a : α i, ∑ b : α i, if NonEdge (K i) a b then w ⟨i, a⟩ * w ⟨i, b⟩ else 0 by
      have hsumK : 2 * ∑ i : ι, nonEdgeWeight (K i) (fun a => w ⟨i, a⟩) =
          ∑ i : ι, ∑ a : α i, ∑ b : α i, if NonEdge (K i) a b then w ⟨i, a⟩ * w ⟨i, b⟩ else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => h2K i
      linarith
    rw [Fintype.sum_sigma]
    have hinner : ∀ (i : ι) (a : α i),
        (∑ v : Σ j, α j, if NonEdge (Digraph.lex B K) ⟨i, a⟩ v then w ⟨i, a⟩ * w v else 0) =
        (∑ j : ι, if NonEdge B i j then w ⟨i, a⟩ * W j else 0) +
        (∑ b : α i, if NonEdge (K i) a b then w ⟨i, a⟩ * w ⟨i, b⟩ else 0) := by
      intro i a
      rw [Fintype.sum_sigma]
      have hterm : ∀ j : ι,
          (∑ b : α j, if NonEdge (Digraph.lex B K) ⟨i, a⟩ ⟨j, b⟩ then w ⟨i, a⟩ * w ⟨j, b⟩ else 0) =
          (if NonEdge B i j then w ⟨i, a⟩ * W j else 0) +
          (if h : i = j then ∑ b : α j, if NonEdge (K j) (h ▸ a) b then w ⟨i, a⟩ * w ⟨j, b⟩ else 0 else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          have hneB : ¬ NonEdge B i i := fun h => h.1 rfl
          simp only [hneB, ↓reduceIte, zero_add, ↓reduceDIte]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hiff : NonEdge (Digraph.lex B K) ⟨i, a⟩ ⟨i, b⟩ ↔ NonEdge (K i) a b := by
            simp [NonEdge, Digraph.lex, B.loopless i]
          simp [hiff]
        · simp only [hij, ↓reduceDIte, add_zero]
          have hiff : ∀ b : α j, NonEdge (Digraph.lex B K) ⟨i, a⟩ ⟨j, b⟩ ↔ NonEdge B i j := fun b => by
            simp [NonEdge, Digraph.lex, hij, Ne.symm hij]
          simp_rw [hiff]
          by_cases hneB : NonEdge B i j
          · simp only [hneB, ↓reduceIte, W, Finset.mul_sum]
          · simp [hneB]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1; simp
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hneB : NonEdge B i j
    · simp only [hneB, ↓reduceIte, W, Finset.sum_mul]
    · simp [hneB]
  -- 2. FAS subadditivity via `fasWeight_eq_min_backArcWeight` and lexicographic concatenation of optimal orderings!
  have hfas_lex : fasWeight (Digraph.lex B K) (fun u v => w u * w v) ≤
      fasWeight B (fun i j => W i * W j) + ∑ i : ι, fasWeight (K i) (fun a b => w ⟨i, a⟩ * w ⟨i, b⟩) := by
    obtain ⟨_, σB, hσB⟩ := fasWeight_eq_min_backArcWeight (D := B) (c := fun i j => W i * W j)
      (fun i j => mul_nonneg (hW_nn i) (hW_nn j))
    have hexK : ∀ i : ι, ∃ σi : α i ≃ Fin (Fintype.card (α i)),
        backArcWeight (K i) σi (fun a b => w ⟨i, a⟩ * w ⟨i, b⟩) =
          fasWeight (K i) (fun a b => w ⟨i, a⟩ * w ⟨i, b⟩) := fun i =>
      (fasWeight_eq_min_backArcWeight (D := K i) (c := fun a b => w ⟨i, a⟩ * w ⟨i, b⟩)
        (fun a b => mul_nonneg (hw ⟨i, a⟩) (hw ⟨i, b⟩))).2
    choose σK hσK using hexK
    -- Build the block-lexicographic ordering `Φ : (Σ i, α i) ≃ Fin (Fintype.card (Σ i, α i))`!
    let m : ℕ := Fintype.card ι
    let n : Fin m → ℕ := fun k => Fintype.card (α (σB.symm k))
    have hsum_n : ∑ k : Fin m, n k = Fintype.card (Σ i, α i) := by
      rw [Fintype.card_sigma]
      exact Fintype.sum_equiv σB.symm _ _ (fun _ => rfl)
    let eSig : (Σ i : ι, α i) ≃ Σ k : Fin m, Fin (n k) :=
      Equiv.sigmaCongr σB (fun i => (σK i).trans (finCongr (by simp [n])))
    let Φ : (Σ i : ι, α i) ≃ Fin (Fintype.card (Σ i, α i)) :=
      eSig.trans (finSigmaFinEquiv.trans (finCongr hsum_n))
    -- Order characterization of `Φ`: `(Φ ⟨i, a⟩).1 < (Φ ⟨j, b⟩).1 ↔ (σB i).1 < (σB j).1 ∨ (i = j ∧ (σK i a).1 < (σK i b).1)`.
    have hval_lin : ∀ (k : Fin m) (r : Fin (n k)),
        ((finSigmaFinEquiv.trans (finCongr hsum_n)) ⟨k, r⟩).1 =
        (∑ j : Fin m, if j.1 < k.1 then n j else 0) + r.1 := by
      intro k r
      change (finSigmaFinEquiv ⟨k, r⟩).1 = _
      rw [finSigmaFinEquiv_apply]
      have hsum_cast : (∑ x : Fin k.1, n (Fin.castLE k.isLt.le x)) =
          ∑ j : Fin m, if j.1 < k.1 then n j else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (x : Fin k.1) _ => Fin.castLE k.isLt.le x) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩
        · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin m => z.1) h)
        · intro j hj
          have hlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      simp [hsum_cast]
    have hΦ_lt : ∀ (i j : ι) (a : α i) (b : α j),
        (Φ ⟨i, a⟩).1 < (Φ ⟨j, b⟩).1 ↔
        (σB i).1 < (σB j).1 ∨ (∃ h : i = j, (σK j (h ▸ a)).1 < (σK j b).1) := by
      intro i j a b
      have hstep : ∀ (p q : Fin m), p.1 < q.1 →
          (∑ t : Fin m, if t.1 < p.1 then n t else 0) + n p ≤
          ∑ t : Fin m, if t.1 < q.1 then n t else 0 := by
        intro p q hpq
        have hsub : insert p (Finset.univ.filter fun t : Fin m => t.1 < p.1) ⊆
            Finset.univ.filter fun t : Fin m => t.1 < q.1 := by
          intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp ht').2 hpq⟩
        have hnotp : p ∉ Finset.univ.filter (fun t : Fin m => t.1 < p.1) := by simp
        have hc := Finset.sum_le_sum_of_subset (f := n) hsub
        rw [Finset.sum_insert hnotp, add_comm] at hc
        simpa only [Finset.sum_filter] using hc
      have heS_i : eSig ⟨i, a⟩ = ⟨σB i, (σK i a).cast (by simp [n])⟩ := rfl
      have heS_j : eSig ⟨j, b⟩ = ⟨σB j, (σK j b).cast (by simp [n])⟩ := rfl
      have hv_i : (Φ ⟨i, a⟩).1 = (∑ t : Fin m, if t.1 < (σB i).1 then n t else 0) + (σK i a).1 := by
        change ((finSigmaFinEquiv.trans (finCongr hsum_n)) (eSig ⟨i, a⟩)).1 = _
        rw [heS_i, hval_lin]; rfl
      have hv_j : (Φ ⟨j, b⟩).1 = (∑ t : Fin m, if t.1 < (σB j).1 then n t else 0) + (σK j b).1 := by
        change ((finSigmaFinEquiv.trans (finCongr hsum_n)) (eSig ⟨j, b⟩)).1 = _
        rw [heS_j, hval_lin]; rfl
      rw [hv_i, hv_j]
      have hra : (σK i a).1 < n (σB i) := by simp [n]
      have hrb : (σK j b).1 < n (σB j) := by simp [n]
      rcases lt_trichotomy (σB i).1 (σB j).1 with hlt | heq | hgt
      · have := hstep (σB i) (σB j) hlt
        constructor
        · intro _; exact Or.inl hlt
        · intro _; omega
      · have hij : i = j := σB.injective (Fin.ext heq)
        subst hij
        constructor
        · intro h; exact Or.inr ⟨rfl, by dsimp only; omega⟩
        · rintro (h | ⟨_, h⟩)
          · omega
          · simp only at h; omega
      · have := hstep (σB j) (σB i) hgt
        constructor
        · intro h; omega
        · rintro (h | ⟨hij, _⟩)
          · omega
          · subst hij; omega
    -- Compute `backArcWeight (lex B K) Φ = backArcWeight B σB + ∑ i, backArcWeight (K i) (σK i)`!
    have hback_eq : backArcWeight (Digraph.lex B K) Φ (fun u v => w u * w v) =
        backArcWeight B σB (fun i j => W i * W j) +
        ∑ i : ι, backArcWeight (K i) (σK i) (fun a b => w ⟨i, a⟩ * w ⟨i, b⟩) := by
      rw [backArcWeight_eq_double_sum, backArcWeight_eq_double_sum]
      simp_rw [backArcWeight_eq_double_sum]
      rw [Fintype.sum_sigma]
      have hinner : ∀ (i : ι) (a : α i),
          (∑ v : Σ j, α j, if (Digraph.lex B K).adj ⟨i, a⟩ v ∧ (Φ v).1 < (Φ ⟨i, a⟩).1 then w ⟨i, a⟩ * w v else 0) =
          (∑ j : ι, if B.adj i j ∧ (σB j).1 < (σB i).1 then w ⟨i, a⟩ * W j else 0) +
          (∑ b : α i, if (K i).adj a b ∧ (σK i b).1 < (σK i a).1 then w ⟨i, a⟩ * w ⟨i, b⟩ else 0) := by
        intro i a
        rw [Fintype.sum_sigma]
        have hterm : ∀ j : ι,
            (∑ b : α j, if (Digraph.lex B K).adj ⟨i, a⟩ ⟨j, b⟩ ∧ (Φ ⟨j, b⟩).1 < (Φ ⟨i, a⟩).1 then
              w ⟨i, a⟩ * w ⟨j, b⟩ else 0) =
            (if B.adj i j ∧ (σB j).1 < (σB i).1 then w ⟨i, a⟩ * W j else 0) +
            (if h : i = j then ∑ b : α j, if (K j).adj (h ▸ a) b ∧ (σK j b).1 < (σK j (h ▸ a)).1 then
              w ⟨i, a⟩ * w ⟨j, b⟩ else 0 else 0) := by
          intro j
          by_cases hij : i = j
          · subst hij
            have hnoB : ¬ B.adj i i := B.loopless i
            simp only [hnoB, false_and, ↓reduceIte, zero_add, ↓reduceDIte]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hiff : ((Digraph.lex B K).adj ⟨i, a⟩ ⟨i, b⟩ ∧ (Φ ⟨i, b⟩).1 < (Φ ⟨i, a⟩).1) ↔
                ((K i).adj a b ∧ (σK i b).1 < (σK i a).1) := by
              rw [hΦ_lt i i b a]
              simp [Digraph.lex, hnoB]
            rw [if_congr hiff rfl rfl]
          · simp only [hij, ↓reduceDIte, add_zero]
            have hiff : ∀ b : α j, ((Digraph.lex B K).adj ⟨i, a⟩ ⟨j, b⟩ ∧ (Φ ⟨j, b⟩).1 < (Φ ⟨i, a⟩).1) ↔
                (B.adj i j ∧ (σB j).1 < (σB i).1) := fun b => by
              rw [hΦ_lt j i b a]
              simp [Digraph.lex, hij, Ne.symm hij]
            simp_rw [hiff]
            by_cases hcond : B.adj i j ∧ (σB j).1 < (σB i).1
            · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, W, Finset.mul_sum]
            · simp only [hcond, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1; simp
      simp_rw [hinner, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hcond : B.adj i j ∧ (σB j).1 < (σB i).1
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, W, Finset.sum_mul]
      · simp only [hcond, ↓reduceIte, Finset.sum_const_zero]
    calc fasWeight (Digraph.lex B K) (fun u v => w u * w v)
        ≤ backArcWeight (Digraph.lex B K) Φ (fun u v => w u * w v) :=
          fasWeight_le_backArcWeight _ Φ _
      _ = backArcWeight B σB (fun i j => W i * W j) +
          ∑ i : ι, backArcWeight (K i) (σK i) (fun a b => w ⟨i, a⟩ * w ⟨i, b⟩) := hback_eq
      _ = fasWeight B (fun i j => W i * W j) +
          ∑ i : ι, fasWeight (K i) (fun a b => w ⟨i, a⟩ * w ⟨i, b⟩) := by
          rw [hσB]; congr 1; exact Finset.sum_congr rfl fun i _ => hσK i
  have hB_le := hB W hW_nn
  have hK_le : 2 * ∑ i : ι, fasWeight (K i) (fun a b => w ⟨i, a⟩ * w ⟨i, b⟩) ≤
      ∑ i : ι, nonEdgeWeight (K i) (fun a => w ⟨i, a⟩) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hK i (fun a => w ⟨i, a⟩) (fun a => hw ⟨i, a⟩)
  linarith

end ContinuousPhiSqAndWeightedCSS

end DATG.Targets.CH.GlobalStructureAndSpectral
