/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.Bridges
import DATG.Targets.ES
import DATG.Targets.ES.TotalBipartite

/-!
# DATG.Targets.ES.IndegreeFive — Small Quasi-Kernels at `Δ⁻ ≤ 5`, `v_QK ≤ 19/30` at `Δ⁻ ≤ 4`, All-`c` Strong-Prime Reduction, & All-Degree Subcubic Savings

Machine-checked Lean 4.35 formalization of all four Erdős–Székely breakthroughs of `Astra #116`
(digons allowed and out-degree `Δ⁺` completely unbounded throughout!):

1. **Priority #1 (`Δ⁻(D) ≤ 5 ⇒ 2 * q₂(D) ≤ n`):**
   - Minimum-QK decomposition, extra-predecessor exchange, and localized pruning inequality
     `(d + 1) * E + d * τ + σ ≤ d * y` (`min_qk_pruning_engine`).
   - Two-color hole-rotation lemma with self-loops and distinct red/blue arc sets
     (`two_color_hole_rotation_loops`, `2 * h ≤ #loops`).
   - Heavy-graph contraction onto `V₂`, pure `V₃`-cycle credit, and exact `Δ⁻ ≤ 5` closure
     (`deltaIn_le_five_es_qk_hr` and `deltaIn_le_five_q2_le_half`).
2. **Priority #2 (`Δ⁻(D) ≤ 4 ⇒ v_QK(D) ≤ 19 / 30 < 23 / 35`):**
   - Self-contained Brooks' Theorem (`brooks_regular_coloring`), regular 7-tournament kernel-perfect
     cover (`regular_seven_tournament_kp_cover`), and 6-color 3-block pairing
     (`inDegOn_le_three_kp_cover_11_30`, `deltaIn_le_four_vQK_dist_19_30`,
     `deltaIn_le_four_vQK_le_19_30`).
3. **Priority #3 (All-`c` Strong-Prime Reduction for every `0 < c ≤ 1 / 2`):**
   - Prime extension (`prime_extension_lemma`) and full three-way equivalence between strongly
     connected prime half-coverage, general half-coverage, and sink-free `q₂ ≤ (1 - c) * n`
     (`strong_prime_reduction_all_c`, `strong_prime_reduction_all_c_oriented`).
4. **Priority #4 (All-Degree Subcubic Savings `Ω(n / (d^{1/3} log(2d)))`):**
   - Degree-sensitive deletion-record counting (`subcubic_closedIn_coverage`) and geometric decay
     via minimum-QK pruning (`all_degree_es_qk_subcubic_savings_hr`,
     `all_degree_es_qk_subcubic_savings`) with explicit positive constant `c₀ = 2^(-601)`.
-/

namespace DATG.Targets.ES.IndegreeFive

open DATG.Core
open DATG.Core.Bridges
open scoped BigOperators Classical

/-! ## Section 1: Local Target Lemma & Minimum-QK Pruning Inequality (`Astra #116 §1`) -/

section MinQKPruning

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- **Induced Target Lemma (on any subset `F ⊆ V`):**
For any `K ⊆ F` whose asymmetric arc subgraph is acyclic, there exists a 2-QK `R₀` of `D[F]`
that directly covers `K` inside `F` (`K ⊆ D.closedInOn F R₀`). -/
theorem target_lemma_on_asym_acyclic (D : HoleRotation.Digraph V) (F K : Finset V)
    (hKF : K ⊆ F) (hK : D.asym.IsAcyclic K) :
    ∃ R₀ : Finset V, D.IsQuasiKernelOn F 2 R₀ ∧ K ⊆ D.closedInOn F R₀ := by
  obtain ⟨R, hR_sub, hR_ind, hR_abs⟩ := D.exists_quasiKernelOn_two (F \ D.closedInOn F K)
  have hK'_sub : K \ D.inNbrsOnSet F R ⊆ K := Finset.sdiff_subset
  obtain ⟨K₀, hK₀_sub, hK₀_ind, hK₀_abs⟩ :=
    D.exists_kernelOn_of_asym_isAcyclic (K \ D.inNbrsOnSet F R) (hK.mono hK'_sub)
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
        rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hvF, Or.inr ⟨k, hk1, hvk⟩⟩
    · have hvRem : v ∈ F \ D.closedInOn F K := Finset.mem_sdiff.mpr ⟨hvF, hvB⟩
      exact D.iterClosedInOn_mono Finset.sdiff_subset Finset.subset_union_right 2 (hR_abs hvRem)
  exact ⟨R₀, ⟨hR₀_F, hR₀_ind, hF_abs⟩, hK_cov⟩

/-- Every finite loopless digraph has a minimum-cardinality classical 2-QK. -/
lemma exists_min_qk (D : HoleRotation.Digraph V) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card := by
  obtain ⟨Q, hQ_mem, hQ_min⟩ :=
    Finset.exists_min_image (D.qkFinset 2) Finset.card (D.qkFinset_nonempty le_rfl)
  exact ⟨Q, D.mem_qkFinset.mp hQ_mem, fun Q' hQ' => hQ_min Q' (D.mem_qkFinset.mpr hQ')⟩

/-- Given a 2-QK `Q`, there exists an inclusion-minimal `P ⊆ Q` with `I(P) = I(Q)`,
providing an injective private predecessor in `A = I(Q)` for every `p ∈ P`. -/
lemma exists_minimal_inCover (D : HoleRotation.Digraph V) (Q : Finset V) :
    let A := D.inNbrsSet Q
    ∃ P : Finset V, P ⊆ Q ∧ D.inNbrsSet P = A ∧
      ∃ priv : V → V,
        Set.InjOn priv P ∧
        ∀ p ∈ P, priv p ∈ A ∧ D.adj (priv p) p ∧ priv p ∉ D.inNbrsSet (P.erase p) := by
  intro A
  let cand : Finset (Finset V) := Q.powerset.filter (fun P => D.inNbrsSet P = A)
  have hQ_mem : Q ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, rfl⟩
  obtain ⟨P, hP_mem, hP_min⟩ := Finset.exists_min_image cand Finset.card ⟨Q, hQ_mem⟩
  have hPQ : P ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hP_mem).1
  have hPA : D.inNbrsSet P = A := (Finset.mem_filter.mp hP_mem).2
  have hex_priv : ∀ p ∈ P, ∃ a ∈ A, D.adj a p ∧ a ∉ D.inNbrsSet (P.erase p) := by
    intro p hpP
    have hnot_eq : D.inNbrsSet (P.erase p) ≠ A := by
      intro heq
      have hmem : P.erase p ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p P).trans hPQ), heq⟩
      have hlt : (P.erase p).card < P.card := Finset.card_erase_lt_of_mem hpP
      have hle := hP_min (P.erase p) hmem
      omega
    have hsub : D.inNbrsSet (P.erase p) ⊆ A := by
      rw [← hPA]
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨x, hx, hux⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨x, Finset.erase_subset p P hx, hux⟩⟩
    have hex_a : ∃ a ∈ A, a ∉ D.inNbrsSet (P.erase p) := by
      by_contra hnone
      push Not at hnone
      exact hnot_eq (Finset.Subset.antisymm hsub hnone)
    rcases hex_a with ⟨a, haA, haNot⟩
    have haIP : a ∈ D.inNbrsSet P := hPA.symm ▸ haA
    rcases (Finset.mem_filter.mp haIP).2 with ⟨x, hxP, hax⟩
    have hxp : x = p := by
      by_contra hne
      exact haNot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨x, Finset.mem_erase.mpr ⟨hne, hxP⟩, hax⟩⟩)
    subst hxp
    exact ⟨a, haA, hax, haNot⟩
  let priv : V → V := fun p => if hp : p ∈ P then (hex_priv p hp).choose else p
  have hpriv_spec : ∀ p ∈ P, priv p ∈ A ∧ D.adj (priv p) p ∧ priv p ∉ D.inNbrsSet (P.erase p) := by
    intro p hp
    simp only [priv, hp, ↓reduceDIte]
    exact (hex_priv p hp).choose_spec
  have hpriv_inj : Set.InjOn priv P := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ P := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ P := Finset.mem_coe.mp hp₂
    by_contra hne
    have h1 := (hpriv_spec p₁ hp₁').2.2
    have h2 := (hpriv_spec p₂ hp₂').2.1
    exact h1 (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨p₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂'⟩, heq ▸ h2⟩⟩)
  exact ⟨P, hPQ, hPA, priv, hpriv_inj, hpriv_spec⟩

/-- Core localized pruning inequality (eqs. (3)–(6)) factored cleanly from the decomposition. -/
private lemma pruning_from_decomp (D : HoleRotation.Digraph V) {d : ℕ}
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
    let y := Z.card + (A.card - P.card)
    let D₀ := T ∩ D.closedInOn F R₀
    let E := ∑ v ∈ D₀, (w v - 1)
    let τ := (T ∩ D.inNbrsOnSet F R₀).card
    let σ := (T ∩ D.inNbrsOnSet F (R₀ ∩ T)).card
    (d + 1) * E + d * τ + σ ≤ d * y ∧ ∑ v ∈ D₀, w v ≤ R₀.card := by
  intro A F X w T Z y D₀ E τ σ
  rcases hR₀ with ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  change D.inNbrsSet P = A at hPA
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
  let δ : ℕ := A.card - P.card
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
  have hdisj_R₀T_I : Disjoint (R₀ ∩ T) I_R₀ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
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
    dsimp only [E, τ] at h1 hD₀_card ⊢
    omega
  let U (R : Finset V) : Finset V := P.filter (fun p => ∃ r ∈ R, D.adj p r)
  let Dis (R : Finset V) : Finset V := A.filter (fun a => ∀ p ∈ P \ U R, ¬ D.adj a p)
  let J (R : Finset V) : Finset V := F.filter (fun v => ∀ a ∈ A \ Dis R, ¬ D.adj v a)
  have hDis_card : ∀ R : Finset V, (Dis R).card ≤ δ + (U R).card := by
    intro R
    have hsub : (P \ U R).image priv ⊆ A \ Dis R := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
      refine Finset.mem_sdiff.mpr ⟨(hpriv_spec p hpP).1, fun hdis => ?_⟩
      exact (Finset.mem_filter.mp hdis).2 p hp (hpriv_spec p hpP).2
    have h1 : (P \ U R).card ≤ (A \ Dis R).card := by
      rw [← Finset.card_image_of_injOn (hpriv_inj.mono Finset.sdiff_subset)]
      exact Finset.card_le_card hsub
    have h2 : (P \ U R).card = P.card - (U R).card := Finset.card_sdiff_of_subset (Finset.filter_subset _ P)
    have h3 : (A \ Dis R).card = A.card - (Dis R).card := Finset.card_sdiff_of_subset (Finset.filter_subset _ A)
    have h4 : (U R).card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ P)
    have h5 : (Dis R).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ A)
    dsimp only [δ]; omega
  have hJ_card : ∀ R : Finset V, (J R).card ≤ d * (δ + (U R).card) := by
    intro R
    have hsub : J R ⊆ (Dis R).biUnion (fun a => D.inNbrs a) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvF, hno⟩
      obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
      have haDis : a ∈ Dis R := by
        by_contra hnot
        exact hno a (Finset.mem_sdiff.mpr ⟨haA, hnot⟩) hva
      exact Finset.mem_biUnion.mpr ⟨a, haDis, D.mem_inNbrsOn.mpr ⟨Finset.mem_univ v, hva⟩⟩
    calc (J R).card
        ≤ ((Dis R).biUnion (fun a => D.inNbrs a)).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Dis R, (D.inNbrs a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ Dis R, d := Finset.sum_le_sum fun a _ => hΔ a
      _ = (Dis R).card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ = d * (Dis R).card := mul_comm _ _
      _ ≤ d * (δ + (U R).card) := Nat.mul_le_mul_left d (hDis_card R)
  have hJ_mono : ∀ {R₁ R₂ : Finset V}, R₁ ⊆ R₂ → J R₁ ⊆ J R₂ := by
    intro R₁ R₂ h12 v hv
    rcases Finset.mem_filter.mp hv with ⟨hvF, hno⟩
    refine Finset.mem_filter.mpr ⟨hvF, fun a ha => hno a ?_⟩
    rcases Finset.mem_sdiff.mp ha with ⟨haA, haNotDis2⟩
    refine Finset.mem_sdiff.mpr ⟨haA, fun haDis1 => haNotDis2 ?_⟩
    refine Finset.mem_filter.mpr ⟨haA, fun p hp2 => ?_⟩
    apply (Finset.mem_filter.mp haDis1).2 p
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp2).1, fun hpU1 => (Finset.mem_sdiff.mp hp2).2 ?_⟩
    rcases Finset.mem_filter.mp hpU1 with ⟨hpP, r, hr1, hpr⟩
    exact Finset.mem_filter.mpr ⟨hpP, r, h12 hr1, hpr⟩
  have hExchange : ∀ R : Finset V, R ⊆ R₀ → D₀ ⊆ D.closedInOn F R →
      J R ⊆ D.iterClosedInOn F 2 R → ∑ v ∈ D₀, w v + (U R).card ≤ R.card := by
    intro R hRR₀ hD₀_R hJ_R
    have hRF : R ⊆ F := hRR₀.trans hR₀_F
    have hR_ind : D.IsIndep R := fun a ha b hb => hR₀_ind a (hRR₀ ha) b (hRR₀ hb)
    let Qnew : Finset V := (P \ U R) ∪ (X \ D.iterClosedIn 2 R) ∪ R
    have hQnew_ind : D.IsIndep Qnew := by
      intro a ha b hb hadj
      have hpartQ : ∀ z, z ∈ (P \ U R) ∪ (X \ D.iterClosedIn 2 R) → z ∈ Q := fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact hPQ (Finset.mem_sdiff.mp h1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
      rcases Finset.mem_union.mp ha with haQ | haR <;> rcases Finset.mem_union.mp hb with hbQ | hbR
      · exact hQ.2.1 a (hpartQ a haQ) b (hpartQ b hbQ) hadj
      · rcases Finset.mem_union.mp haQ with haP | haX
        · exact (Finset.mem_sdiff.mp haP).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haP).1, b, hbR, hadj⟩)
        · apply (Finset.mem_sdiff.mp haX).2
          have ha1 : a ∈ D.iterClosedIn 1 R := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨b, hbR, hadj⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R ha1
      · exact hF_no_Q a (hRF haR) b (hpartQ b hbQ) hadj
      · exact hR_ind a haR b hbR hadj
    have hQnew_qk : D.IsQuasiKernel 2 Qnew := by
      refine ⟨Finset.subset_univ _, hQnew_ind, fun v _ => ?_⟩
      change v ∈ D.iterClosedIn 2 Qnew
      have hP_sub_Qnew : P \ U R ⊆ Qnew :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hR_sub_Qnew : R ⊆ Qnew := Finset.subset_union_right
      by_cases hvP : v ∈ P
      · by_cases hvU : v ∈ U R
        · rcases (Finset.mem_filter.mp hvU).2 with ⟨r, hrR, hvr⟩
          have hv1 : v ∈ D.iterClosedIn 1 Qnew := by
            rw [D.iterClosedIn_one, D.mem_closedIn]
            exact Or.inr ⟨r, hR_sub_Qnew hrR, hvr⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qnew hv1
        · have hv0 : v ∈ D.iterClosedIn 0 Qnew := by
            rw [D.iterClosedIn_zero]; exact hP_sub_Qnew (Finset.mem_sdiff.mpr ⟨hvP, hvU⟩)
          exact D.iterClosedIn_mono_step (Nat.zero_le 2) Qnew hv0
      · by_cases hvX : v ∈ X
        · by_cases hvB2 : v ∈ D.iterClosedIn 2 R
          · exact D.iterClosedIn_mono hR_sub_Qnew 2 hvB2
          · have hv0 : v ∈ D.iterClosedIn 0 Qnew := by
              rw [D.iterClosedIn_zero]
              exact Finset.mem_union_left R (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvX, hvB2⟩))
            exact D.iterClosedIn_mono_step (Nat.zero_le 2) Qnew hv0
        · by_cases hvA : v ∈ A
          · rw [← hPA] at hvA
            rcases (Finset.mem_filter.mp hvA).2 with ⟨p, hpP, hvp⟩
            by_cases hpU : p ∈ U R
            · rcases (Finset.mem_filter.mp hpU).2 with ⟨r, hrR, hpr⟩
              have hp1 : p ∈ D.iterClosedIn 1 Qnew := by
                rw [D.iterClosedIn_one, D.mem_closedIn]
                exact Or.inr ⟨r, hR_sub_Qnew hrR, hpr⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨p, hp1, hvp⟩
            · have hv1 : v ∈ D.iterClosedIn 1 Qnew := by
                rw [D.iterClosedIn_one, D.mem_closedIn]
                exact Or.inr ⟨p, hP_sub_Qnew (Finset.mem_sdiff.mpr ⟨hpP, hpU⟩), hvp⟩
              exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qnew hv1
          · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
              rcases D.mem_closedIn.mp hvB with hvQ | ⟨q, hqQ, hvq⟩
              · exact hvX (Finset.mem_sdiff.mpr ⟨hvQ, hvP⟩)
              · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hqQ, hvq⟩⟩)⟩
            by_cases hvJ : v ∈ J R
            · exact D.iterClosedInOn_mono (Finset.subset_univ F) hR_sub_Qnew 2 (hJ_R hvJ)
            · have hex_a : ∃ a ∈ A \ Dis R, D.adj v a := by
                by_contra hnone; push Not at hnone
                exact hvJ (Finset.mem_filter.mpr ⟨hvF, hnone⟩)
              rcases hex_a with ⟨a, ha, hva⟩
              have hex_p : ∃ p ∈ P \ U R, D.adj a p := by
                by_contra hnone; push Not at hnone
                exact (Finset.mem_sdiff.mp ha).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hnone⟩)
              rcases hex_p with ⟨p, hp, hap⟩
              have ha1 : a ∈ D.iterClosedIn 1 Qnew := by
                rw [D.iterClosedIn_one, D.mem_closedIn]
                exact Or.inr ⟨p, hP_sub_Qnew hp, hap⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨a, ha1, hva⟩
    have hmin_le : Q.card ≤ Qnew.card := hQ_min Qnew hQnew_qk
    have hQnew_card : Qnew.card ≤ (P \ U R).card + (X \ D.iterClosedIn 2 R).card + R.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hXrem_ge : ∑ v ∈ D₀, w v ≤ (X ∩ D.iterClosedIn 2 R).card := by
      have hdisj_fib : Set.PairwiseDisjoint (↑D₀ : Set V) (fun v => X.filter (fun x => ex x = v)) := by
        intro v₁ _ v₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 =>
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
    have hP_sub : (P \ U R).card = P.card - (U R).card := Finset.card_sdiff_of_subset (Finset.filter_subset _ P)
    have hX_split : (X \ D.iterClosedIn 2 R).card + (X ∩ D.iterClosedIn 2 R).card = X.card :=
      Finset.card_sdiff_add_card_inter X (D.iterClosedIn 2 R)
    have hQ_split : Q.card = P.card + X.card := by
      have h1 := Finset.card_sdiff_of_subset hPQ
      have h2 := Finset.card_le_card hPQ
      dsimp only [X]; omega
    have hU_le_P : (U R).card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ P)
    omega
  have hEq6 : ∑ v ∈ D₀, w v ≤ R₀.card := by
    have h := hExchange R₀ Finset.Subset.rfl Finset.inter_subset_right
      ((Finset.filter_subset _ F).trans hR₀_abs)
    omega
  let Qual (R : Finset V) : Prop :=
    R₀ ∩ T ⊆ R ∧ D₀ ⊆ D.closedInOn F R ∧ J R ⊆ D.iterClosedInOn F 2 R
  let cands : Finset (Finset V) := R₀.powerset.filter Qual
  have hR₀_qual : R₀ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.inter_subset_left, Finset.inter_subset_right,
      (Finset.filter_subset _ F).trans hR₀_abs⟩
  obtain ⟨R, hR_mem, hR_min⟩ := Finset.exists_min_image cands Finset.card ⟨R₀, hR₀_qual⟩
  have hRR₀ : R ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hR_mem).1
  rcases (Finset.mem_filter.mp hR_mem).2 with ⟨hR₀T_sub, hD₀_R, hJ_R⟩
  have hRF : R ⊆ F := hRR₀.trans hR₀_F
  let S₁ : Finset V := I_R₀ \ I_R₀T
  have hI_sub : I_R₀T ⊆ I_R₀ := fun u hu => by
    rcases Finset.mem_inter.mp hu with ⟨huT, huIn⟩
    rcases (Finset.mem_filter.mp huIn).2 with ⟨r, hr, hur⟩
    exact Finset.mem_inter.mpr ⟨huT, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp huIn).1, r, (Finset.mem_inter.mp hr).1, hur⟩⟩
  have hS₁_card : S₁.card = τ - σ := Finset.card_sdiff_of_subset hI_sub
  have hex_z1 : ∀ v ∈ S₁, ∃ r ∈ R ∩ Z, D.adj v r := by
    intro v hvS₁
    rcases Finset.mem_sdiff.mp hvS₁ with ⟨hvI, hvNotIT⟩
    have hvD₀ : v ∈ D₀ := by rw [hD₀_split]; exact Finset.mem_union_right _ hvI
    rcases (D.mem_closedInOn.mp (hD₀_R hvD₀)).2 with hvR | ⟨r, hrR, hvr⟩
    · exfalso
      exact Finset.disjoint_left.mp hdisj_R₀T_I
        (Finset.mem_inter.mpr ⟨hRR₀ hvR, (Finset.mem_inter.mp hvI).1⟩) hvI
    · have hrNotT : r ∉ T := fun hrT => hvNotIT
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvI).1,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).2).1,
            ⟨r, Finset.mem_inter.mpr ⟨hRR₀ hrR, hrT⟩, hvr⟩⟩⟩)
      exact ⟨r, Finset.mem_inter.mpr ⟨hrR, Finset.mem_sdiff.mpr ⟨hRF hrR, hrNotT⟩⟩, hvr⟩
  let f₁ : V → V := fun v => if hv : v ∈ S₁ then (hex_z1 v hv).choose else v
  let Z₁ : Finset V := S₁.image f₁
  have hZ₁_sub : Z₁ ⊆ R ∩ Z := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hvS₁, rfl⟩
    simp only [f₁, hvS₁, ↓reduceDIte]
    exact (hex_z1 v hvS₁).choose_spec.1
  have hex_w2 : ∀ j ∈ J R, ∃ r ∈ R, j ∈ D.iterClosedInOn F 2 {r} := by
    intro j hj
    have hj2 := hJ_R hj
    have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
    rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hj2
    rcases hj2.2 with hj1 | ⟨w', hw1, hjw⟩
    · rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hj1
      rcases hj1.2 with hj0 | ⟨r, hr0, hjr⟩
      · refine ⟨j, (Finset.mem_inter.mp hj0).2, ?_⟩
        exact D.iterClosedInOn_mono_step F (Nat.zero_le 2) {j}
          (Finset.mem_inter.mpr ⟨hjF, Finset.mem_singleton_self j⟩)
      · have hrR : r ∈ R := (Finset.mem_inter.mp hr0).2
        refine ⟨r, hrR, D.iterClosedInOn_mono_step F (by omega : 1 ≤ 2) {r} ?_⟩
        rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hjF, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hRF hrR, Finset.mem_singleton_self r⟩, hjr⟩⟩
    · rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hw1
      rcases hw1.2 with hw0 | ⟨r, hr0, hwr⟩
      · have hwR : w' ∈ R := (Finset.mem_inter.mp hw0).2
        refine ⟨w', hwR, D.iterClosedInOn_mono_step F (by omega : 1 ≤ 2) {w'} ?_⟩
        rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hjF, Or.inr ⟨w', Finset.mem_inter.mpr ⟨hRF hwR, Finset.mem_singleton_self w'⟩, hjw⟩⟩
      · have hrR : r ∈ R := (Finset.mem_inter.mp hr0).2
        refine ⟨r, hrR, ?_⟩
        have hw1' : w' ∈ D.iterClosedInOn F 1 {r} := by
          rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
          exact ⟨hw1.1, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hRF hrR, Finset.mem_singleton_self r⟩, hwr⟩⟩
        rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hjF, Or.inr ⟨w', hw1', hjw⟩⟩
  let f₂ : V → V := fun j => if hj : j ∈ J R then (hex_w2 j hj).choose else j
  let W₂ : Finset V := (J R).image f₂
  have hW₂_sub : W₂ ⊆ R := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    simp only [f₂, hj, ↓reduceDIte]
    exact (hex_w2 j hj).choose_spec.1
  let R' : Finset V := (R₀ ∩ T) ∪ Z₁ ∪ W₂
  have hR'_sub_R : R' ⊆ R :=
    Finset.union_subset (Finset.union_subset hR₀T_sub (hZ₁_sub.trans Finset.inter_subset_left)) hW₂_sub
  have hR'_qual : R' ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hR'_sub_R.trans hRR₀),
      Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_⟩
    · intro v hvD₀
      rw [hD₀_split] at hvD₀
      rcases Finset.mem_union.mp hvD₀ with hvRT | hvI
      · exact D.mem_closedInOn.mpr ⟨hR₀_F (Finset.mem_inter.mp hvRT).1,
          Or.inl (Finset.mem_union_left W₂ (Finset.mem_union_left Z₁ hvRT))⟩
      · by_cases hvIT : v ∈ I_R₀T
        · rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvIT).2).2 with ⟨r, hrRT, hvr⟩
          exact D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).1).1,
            Or.inr ⟨r, Finset.mem_union_left W₂ (Finset.mem_union_left Z₁ hrRT), hvr⟩⟩
        · have hvS₁ : v ∈ S₁ := Finset.mem_sdiff.mpr ⟨hvI, hvIT⟩
          have hadj : D.adj v (f₁ v) := by
            simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_z1 v hvS₁).choose_spec.2
          exact D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).1).1,
            Or.inr ⟨f₁ v, Finset.mem_union_left W₂ (Finset.mem_union_right _
              (Finset.mem_image_of_mem f₁ hvS₁)), hadj⟩⟩
    · intro j hj'
      have hj : j ∈ J R := hJ_mono hR'_sub_R hj'
      have hspec : j ∈ D.iterClosedInOn F 2 {f₂ j} := by
        simp only [f₂, hj, ↓reduceDIte]; exact (hex_w2 j hj).choose_spec.2
      exact D.iterClosedInOn_mono Finset.Subset.rfl
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ hj)))
        2 hspec
  have hR'_eq : R' = R := Finset.eq_of_subset_of_card_le hR'_sub_R (hR_min R' hR'_qual)
  have hEq4 : (R ∩ Z).card ≤ (τ - σ) + d * (δ + (U R).card) := by
    have hsub : R ∩ Z ⊆ Z₁ ∪ W₂ := by
      intro r hr
      rcases Finset.mem_inter.mp hr with ⟨hrR, hrZ⟩
      rw [← hR'_eq] at hrR
      rcases Finset.mem_union.mp hrR with h1 | h2
      · rcases Finset.mem_union.mp h1 with hRT | hZ₁
        · exact False.elim ((Finset.mem_sdiff.mp hrZ).2 (Finset.mem_inter.mp hRT).2)
        · exact Finset.mem_union_left W₂ hZ₁
      · exact Finset.mem_union_right Z₁ h2
    calc (R ∩ Z).card
        ≤ (Z₁ ∪ W₂).card := Finset.card_le_card hsub
      _ ≤ Z₁.card + W₂.card := Finset.card_union_le Z₁ W₂
      _ ≤ S₁.card + (J R).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ (τ - σ) + d * (δ + (U R).card) := by rw [hS₁_card]; exact Nat.add_le_add_left (hJ_card R) _
  have hR_split : R.card = (R₀ ∩ T).card + (R ∩ Z).card := by
    have hRT_eq : R ∩ T = R₀ ∩ T := Finset.Subset.antisymm
      (Finset.inter_subset_inter_right hRR₀) (Finset.subset_inter hR₀T_sub Finset.inter_subset_right)
    have hunion : R = (R ∩ T) ∪ (R ∩ Z) := by
      ext v
      simp only [Z, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro hvR
        by_cases hvT : v ∈ T
        · exact Or.inl ⟨hvR, hvT⟩
        · exact Or.inr ⟨hvR, hRF hvR, hvT⟩
      · rintro (⟨hvR, _⟩ | ⟨hvR, _⟩) <;> exact hvR
    have hdisj : Disjoint (R ∩ T) (R ∩ Z) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj, hRT_eq]
  have hEq5 : E + τ + (U R).card ≤ (R ∩ Z).card := by
    have h := hExchange R hRR₀ hD₀_R hJ_R
    omega
  have hRZ_le_Z : (R ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
  have hσ_le_τ : σ ≤ τ := Finset.card_le_card hI_sub
  have hMain : (d + 1) * E + d * τ + σ ≤ d * y := by
    have hmul : d * (δ + (U R).card) = d * δ + d * (U R).card := Nat.mul_add d δ (U R).card
    have hStep1 : E + σ ≤ d * δ + d * (U R).card := by omega
    have hStep2 : d * E + d * τ + d * (U R).card ≤ d * Z.card := by nlinarith
    dsimp only [y, δ] at hStep1 ⊢
    nlinarith
  exact ⟨hMain, hEq6⟩

/-- **Minimum-QK Exit Decomposition, Extra-Predecessor Lemma & Pruning Inequality (`Astra #116 §1`, eqs. (1)–(6)):**
For any minimum-cardinality 2-QK `Q` of a sink-free digraph `D` with `Δ⁻(D) ≤ d` (`d ≥ 1`),
there exist `P ⊆ Q`, `X = Q \ P`, `A = I(Q)`, `F = V \ B(Q)`, and a weight `w : V → ℕ`
supported on `T ⊆ F` satisfying eqs. (1), (2), (3), and (6). -/
theorem min_qk_pruning_engine (D : HoleRotation.Digraph V) {d : ℕ}
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d)
    {Q : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card) :
    let A := D.inNbrsSet Q
    let F := Finset.univ \ D.closedIn Q
    ∃ (P : Finset V) (w : V → ℕ),
      P ⊆ Q ∧
      P.card ≤ A.card ∧
      (∀ v, 0 < w v → v ∈ F) ∧
      (let T := F.filter (fun v => 0 < w v)
       let Z := F \ T
       let y := Z.card + (A.card - P.card)
       let L := ∑ v ∈ T, (w v - 1)
       Fintype.card V + L = 2 * Q.card + y ∧
       (∀ v ∈ F, 2 ≤ w v → D.inDegOn F v + w v + 1 ≤ d) ∧
       (∀ R₀ : Finset V, D.IsQuasiKernelOn F 2 R₀ →
         let D₀ := T ∩ D.closedInOn F R₀
         let E := ∑ v ∈ D₀, (w v - 1)
         let τ := (T ∩ D.inNbrsOnSet F R₀).card
         let σ := (T ∩ D.inNbrsOnSet F (R₀ ∩ T)).card
         (d + 1) * E + d * τ + σ ≤ d * y ∧
         ∑ v ∈ D₀, w v ≤ R₀.card)) := by
  intro A F
  obtain ⟨P, hPQ, hPA, priv, hpriv_inj, hpriv_spec⟩ := exists_minimal_inCover D Q
  change D.inNbrsSet P = A at hPA
  let X : Finset V := Q \ P
  have hP_le_A : P.card ≤ A.card := by
    have hsub : P.image priv ⊆ A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hpP, rfl⟩; exact (hpriv_spec p hpP).1
    rw [← Finset.card_image_of_injOn hpriv_inj]
    exact Finset.card_le_card hsub
  have hdisj_QA : Disjoint Q A := by
    rw [Finset.disjoint_left]
    intro q hqQ hqA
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
        · have hv0 : v ∈ D.iterClosedIn 0 Q' := by rwa [D.iterClosedIn_zero]
          exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q' hv0
        · by_cases hvx : v = x
          · subst hvx
            have hu1 : u ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]
              exact Or.inr ⟨p, hPQ' hpP, hup⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨u, hu1, hxu⟩
          · by_cases hvA : v ∈ A
            · rw [← hPA] at hvA
              rcases (Finset.mem_filter.mp hvA).2 with ⟨p', hp'P, hvp'⟩
              have hv1 : v ∈ D.iterClosedIn 1 Q' := by
                rw [D.iterClosedIn_one, D.mem_closedIn]
                exact Or.inr ⟨p', hPQ' hp'P, hvp'⟩
              exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
                rcases D.mem_closedIn.mp hvB with hvQ | ⟨q', hq'Q, hvq'⟩
                · exact hvQ' (Finset.mem_erase.mpr ⟨hvx, hvQ⟩)
                · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q', hq'Q, hvq'⟩⟩)⟩
              obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
              rw [← hPA] at haA
              rcases (Finset.mem_filter.mp haA).2 with ⟨p', hp'P, hap'⟩
              have ha1 : a ∈ D.iterClosedIn 1 Q' := by
                rw [D.iterClosedIn_one, D.mem_closedIn]
                exact Or.inr ⟨p', hPQ' hp'P, hap'⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨a, ha1, hva⟩
      have hle := hQ_min Q' hQ'_qk
      have hlt : Q'.card < Q.card := Finset.card_erase_lt_of_mem hxQ
      omega
  choose ex hex using hsf
  have hex_F : ∀ x ∈ X, ex x ∈ F := fun x hxX => hX_exit_F x hxX (ex x) (hex x)
  let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
  have hw_F : ∀ v, 0 < w v → v ∈ F := by
    intro v hv
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hv
    rcases Finset.mem_filter.mp hx with ⟨hxX, hxv⟩
    exact hxv ▸ hex_F x hxX
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let δ : ℕ := A.card - P.card
  let y : ℕ := Z.card + δ
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  have hsum_w_T : ∑ v ∈ T, w v = X.card := by
    have hpart : T.biUnion (fun v => X.filter (fun x => ex x = v)) = X := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, T]
      constructor
      · rintro ⟨_, _, hxX, _⟩; exact hxX
      · intro hxX
        refine ⟨ex x, ⟨hex_F x hxX, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, rfl⟩⟩⟩,
          hxX, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑T : Set V) (fun v => X.filter (fun x => ex x = v)) := by
      intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [w]
    rw [← Finset.card_biUnion hdisj, hpart]
  have hEq1 : Fintype.card V + L = 2 * Q.card + y := by
    have hX_split : L + T.card = X.card := by
      have h1 : ∑ v ∈ T, (w v - 1) + ∑ _v ∈ T, 1 = ∑ v ∈ T, w v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hvT => ?_
        have hw1 : 1 ≤ w v := (Finset.mem_filter.mp hvT).2
        omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, hsum_w_T] at h1
      exact h1
    have hQ_split : Q.card = P.card + X.card := by
      have h1 := Finset.card_sdiff_of_subset hPQ
      have h2 := Finset.card_le_card hPQ
      dsimp only [X]; omega
    have hF_split : F.card = T.card + Z.card := by
      have hTF : T ⊆ F := Finset.filter_subset _ F
      have h1 := Finset.card_sdiff_of_subset hTF
      have h2 := Finset.card_le_card hTF
      dsimp only [Z]; omega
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
    by_contra hnoP
    push Not at hnoP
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
            rw [D.iterClosedIn_one, D.mem_closedIn]
            exact Or.inr ⟨v, Finset.mem_insert_self v _, huv⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hu1
        · have huQ' : u ∈ Q' := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huQ, huv⟩)
          have hu0 : u ∈ D.iterClosedIn 0 Q' := by rwa [D.iterClosedIn_zero]
          exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q' hu0
      · by_cases huA : u ∈ A
        · rw [← hPA] at huA
          rcases (Finset.mem_filter.mp huA).2 with ⟨p, hpP, hup⟩
          have hu1 : u ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]
            exact Or.inr ⟨p, hPQ' hpP, hup⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hu1
        · have huF : u ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => by
            rcases D.mem_closedIn.mp huB with h1 | ⟨q, hqQ, huq⟩
            · exact huQ h1
            · exact huA (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩)⟩
          obtain ⟨a, haA, hua⟩ := hF_exit_A u huF
          rw [← hPA] at haA
          rcases (Finset.mem_filter.mp haA).2 with ⟨p, hpP, hap⟩
          have ha1 : a ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]
            exact Or.inr ⟨p, hPQ' hpP, hap⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
          exact Or.inr ⟨a, ha1, hua⟩
    have hrem_ge : 2 ≤ (Q.filter (fun q => D.adj q v)).card := by
      have hsub : X.filter (fun x => ex x = v) ⊆ Q.filter (fun q => D.adj q v) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hxv⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxX).1, hxv ▸ hex x⟩
      exact hw2.trans (Finset.card_le_card hsub)
    have hQ_part : (Q.filter (fun q => ¬ D.adj q v)).card + (Q.filter (fun q => D.adj q v)).card =
        Q.card := by
      have hd : Disjoint (Q.filter (fun q => ¬ D.adj q v)) (Q.filter (fun q => D.adj q v)) :=
        Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hQ'_card : Q'.card ≤ (Q.filter (fun q => ¬ D.adj q v)).card + 1 := Finset.card_insert_le _ _
    have hle := hQ_min Q' hQ'_qk
    omega
  have hDegBound : ∀ v ∈ F, 2 ≤ w v → D.inDegOn F v + w v + 1 ≤ d := by
    intro v hvF hw2
    obtain ⟨p, hpP, hpv⟩ := hExtraPred v hvF hw2
    let Xv : Finset V := X.filter (fun x => ex x = v)
    have hsub : D.inNbrsOn F v ∪ insert p Xv ⊆ D.inNbrs v := by
      intro u hu
      rcases Finset.mem_union.mp hu with huF | huQ
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huF).2⟩
      · rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ hex u⟩
    have hdisj : Disjoint (D.inNbrsOn F v) (insert p Xv) := by
      rw [Finset.disjoint_left]
      intro u huF huQ
      have huF' : u ∈ F := (D.mem_inNbrsOn.mp huF).1
      have huNotQ : u ∉ Q := fun hq =>
        (Finset.mem_sdiff.mp huF').2 (D.mem_closedIn.mpr (Or.inl hq))
      rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact huNotQ (hPQ hpP)
      · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
    have hΔv : (D.inNbrs v).card ≤ d := hΔ v
    unfold HoleRotation.Digraph.inDegOn
    dsimp only [w, Xv] at hcard ⊢
    omega
  exact ⟨P, w, hPQ, hP_le_A, hw_F, hEq1, hDegBound, fun R₀ hR₀ =>
    pruning_from_decomp D hΔ hQ hQ_min hPQ hPA hpriv_inj
      (fun p hp => ⟨(hpriv_spec p hp).1, (hpriv_spec p hp).2.1⟩)
      (fun x hx => ⟨hex x, hex_F x hx⟩) hR₀⟩

end MinQKPruning

/-! ## Section 2: Two-Color Hole-Rotation Lemma with Loops & Asymmetric Blue Subgraph (`Astra #116 §2`) -/

section TwoColorLoops

/-- A directed graph on `α` allowing self-loops (counted once in each degree direction). -/
structure LoopDigraph (α : Type*) where
  /-- Directed adjacency `u → v` (loops `u → u` allowed). -/
  adj : α → α → Prop

namespace LoopDigraph

variable {α : Type*}

/-- In-neighbors of `v` inside `S`. -/
noncomputable def inNbrsOn (G : LoopDigraph α) (S : Finset α) (v : α) : Finset α :=
  S.filter (fun u => G.adj u v)

/-- Out-neighbors of `v` inside `S`. -/
noncomputable def outNbrsOn (G : LoopDigraph α) (S : Finset α) (v : α) : Finset α :=
  S.filter (fun u => G.adj v u)

/-- In-degree of `v` inside `S` (a loop at `v ∈ S` contributes `1`). -/
noncomputable def inDegOn (G : LoopDigraph α) (S : Finset α) (v : α) : ℕ :=
  (G.inNbrsOn S v).card

/-- Out-degree of `v` inside `S` (a loop at `v ∈ S` contributes `1`). -/
noncomputable def outDegOn (G : LoopDigraph α) (S : Finset α) (v : α) : ℕ :=
  (G.outNbrsOn S v).card

/-- Global in-degree of `v`. -/
noncomputable def inDeg [Fintype α] (G : LoopDigraph α) (v : α) : ℕ :=
  G.inDegOn Finset.univ v

/-- Step relation restricted to `S`. -/
def stepIn (G : LoopDigraph α) (S : Finset α) (x y : α) : Prop :=
  x ∈ S ∧ y ∈ S ∧ G.adj x y

/-- Acyclicity on `S` (forbids all directed closed walks of length `≥ 1`, including loops). -/
def IsAcyclic (G : LoopDigraph α) (S : Finset α) : Prop :=
  ∀ v, ¬ Relation.TransGen (G.stepIn S) v v

/-- Directed reachability `u ⇝ v` in `G`. -/
def Reaches (G : LoopDigraph α) (u v : α) : Prop :=
  Relation.ReflTransGen G.adj u v

/-- Underlying simple undirected adjacency (irreflexive, symmetric). -/
def undirSimple (G : LoopDigraph α) (u v : α) : Prop :=
  u ≠ v ∧ (G.adj u v ∨ G.adj v u)

/-- Undirected reachability inside `S` via `undirSimple`. -/
def undirReach (G : LoopDigraph α) (S : Finset α) (u v : α) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ G.undirSimple x y) u v

/-- Simple undirected path in `S` under `undirSimple`. -/
def IsSimplePath (G : LoopDigraph α) (S : Finset α) (L : List α) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ∈ S) ∧ ∀ (i : ℕ) (hi : i + 1 < L.length), G.undirSimple L[i] L[i + 1]

/-- Vertices carrying a self-loop in `G`. -/
noncomputable def loops [Fintype α] (G : LoopDigraph α) : Finset α :=
  Finset.univ.filter (fun v => G.adj v v)

lemma mem_inNbrsOn {G : LoopDigraph α} {S : Finset α} {v u : α} :
    u ∈ G.inNbrsOn S v ↔ u ∈ S ∧ G.adj u v := by
  simp [inNbrsOn]

lemma mem_outNbrsOn {G : LoopDigraph α} {S : Finset α} {v u : α} :
    u ∈ G.outNbrsOn S v ↔ u ∈ S ∧ G.adj v u := by
  simp [outNbrsOn]

lemma mem_loops [Fintype α] {G : LoopDigraph α} {v : α} :
    v ∈ G.loops ↔ G.adj v v := by
  simp [loops]

lemma sum_outDegOn_eq_sum_inDegOn (G : LoopDigraph α) (S : Finset α) :
    ∑ v ∈ S, G.outDegOn S v = ∑ v ∈ S, G.inDegOn S v := by
  simp only [outDegOn, inDegOn, outNbrsOn, inNbrsOn, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

lemma undirSimple_symm {G : LoopDigraph α} {u v : α} (h : G.undirSimple u v) : G.undirSimple v u :=
  ⟨h.1.symm, h.2.symm⟩

lemma isAcyclic_mono {G : LoopDigraph α} {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂)
    (hA : G.IsAcyclic S₂) : G.IsAcyclic S₁ := by
  intro v hv
  have hlift : ∀ {a b}, Relation.TransGen (G.stepIn S₁) a b → Relation.TransGen (G.stepIn S₂) a b := by
    intro a b hab
    induction hab with
    | single hxy => exact Relation.TransGen.single ⟨h hxy.1, h hxy.2.1, hxy.2.2⟩
    | tail _ hbc ih => exact Relation.TransGen.tail ih ⟨h hbc.1, h hbc.2.1, hbc.2.2⟩
  exact hA v (hlift hv)

lemma isAcyclic_empty (G : LoopDigraph α) : G.IsAcyclic ∅ := by
  intro v hv
  cases hv with
  | single h => exact Finset.notMem_empty _ h.1
  | tail _ h => exact Finset.notMem_empty _ h.2.1

/-- If `S` is `G`-acyclic and `v` has no `G`-in-neighbor in `insert v S` (in particular no loop),
then `insert v S` is `G`-acyclic. -/
lemma isAcyclic_insert_of_no_in [DecidableEq α] {G : LoopDigraph α} {S : Finset α} {v : α}
    (hA : G.IsAcyclic S) (hin : ∀ u ∈ insert v S, ¬ G.adj u v) :
    G.IsAcyclic (insert v S) := by
  have no_in : ∀ {x y : α}, G.stepIn (insert v S) x y → y ≠ v := by
    intro x y hxy hy
    subst hy
    exact hin x hxy.1 hxy.2.2
  have lift : ∀ {a b : α}, Relation.TransGen (G.stepIn (insert v S)) a b →
      a ≠ v → Relation.TransGen (G.stepIn S) a b := by
    intro a b h ha
    induction h with
    | @single b hab =>
      have hb : b ≠ v := no_in hab
      exact Relation.TransGen.single
        ⟨(Finset.mem_insert.mp hab.1).resolve_left ha,
          (Finset.mem_insert.mp hab.2.1).resolve_left hb, hab.2.2⟩
    | @tail b c hpath hbc ih =>
      have hb : c ≠ v := no_in hbc
      have hmid : b ≠ v := by
        cases hpath with
        | single h1 => exact no_in h1
        | tail _ h1 => exact no_in h1
      exact Relation.TransGen.tail ih
        ⟨(Finset.mem_insert.mp hbc.1).resolve_left hmid,
          (Finset.mem_insert.mp hbc.2.1).resolve_left hb, hbc.2.2⟩
  intro x hx
  have hx_ne : x ≠ v := by
    cases hx with
    | single h => exact no_in h
    | tail _ h => exact no_in h
  exact hA x (lift hx hx_ne)

/-- If `S` is `G`-acyclic and `insert v S` is NOT `G`-acyclic, then either `v` has a loop
or there exist `r_in, r_out ∈ S` with `r_in → v → r_out` and `r_out ⇝ r_in` inside `S`. -/
lemma cycle_witness_of_not_isAcyclic_insert [DecidableEq α] {G : LoopDigraph α}
    {S : Finset α} {v : α} (hA : G.IsAcyclic S) (hnot : ¬ G.IsAcyclic (insert v S)) :
    G.adj v v ∨
      ∃ r_in ∈ S, ∃ r_out ∈ S, G.adj r_in v ∧ G.adj v r_out ∧
        Relation.ReflTransGen (G.stepIn S) r_out r_in := by
  by_cases hloop : G.adj v v
  · exact Or.inl hloop
  · right
    unfold IsAcyclic at hnot
    push Not at hnot
    rcases hnot with ⟨x, hx⟩
    have hv_cyc : Relation.TransGen (G.stepIn (insert v S)) v v := by
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hx
      have hex_v : ∃ i < k, f i = v := by
        by_contra hnone
        push Not at hnone
        apply hA x
        rw [HoleRotation.Digraph.transGen_iff_exists_walk]
        refine ⟨k, f, hk, hf0, hfk, fun i hi => ?_⟩
        have h1 := hstep i hi
        have hfi_ne : f i ≠ v := hnone i hi
        have hfi1_ne : f (i + 1) ≠ v := by
          by_cases hlt : i + 1 < k
          · exact hnone (i + 1) hlt
          · have : i + 1 = k := by omega
            rw [this, hfk, ← hf0]; exact hnone 0 hk
        exact ⟨(Finset.mem_insert.mp h1.1).resolve_left hfi_ne,
          (Finset.mem_insert.mp h1.2.1).resolve_left hfi1_ne, h1.2.2⟩
      rcases hex_v with ⟨i₀, hi₀, hfi₀⟩
      let g : ℕ → α := fun t => f ((i₀ + t) % k)
      rw [HoleRotation.Digraph.transGen_iff_exists_walk]
      refine ⟨k, g, hk, ?_, ?_, fun t _ => ?_⟩
      · simp [g, Nat.mod_eq_of_lt hi₀, hfi₀]
      · simp [g, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀, hfi₀]
      · have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
        by_cases hlast : (i₀ + t) % k + 1 < k
        · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
            have heq : i₀ + (t + 1) = (i₀ + t) + 1 := by omega
            rw [heq]
            conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
            rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
          simpa only [g, hmod] using hstep ((i₀ + t) % k) hlt
        · have hlast' : (i₀ + t) % k + 1 = k := by omega
          have hmod : (i₀ + (t + 1)) % k = 0 := by
            have hdm := Nat.div_add_mod (i₀ + t) k
            have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
            rw [hmul, Nat.mul_mod_right]
          have hs := hstep ((i₀ + t) % k) hlt
          rw [hlast', hfk, ← hf0] at hs
          simpa only [g, hmod] using hs
    have hex_len : ∃ k, 0 < k ∧ ∃ f : ℕ → α, f 0 = v ∧ f k = v ∧
        ∀ i < k, G.stepIn (insert v S) (f i) (f (i + 1)) := by
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv_cyc
      exact ⟨k, hk, f, hf0, hfk, hstep⟩
    let k := Nat.find hex_len
    rcases Nat.find_spec hex_len with ⟨hk_pos, f, hf0, hfk, hstep⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      have hs := hstep 0 (by omega)
      rw [hf0, show (0 : ℕ) + 1 = k by omega, hfk] at hs
      exact hloop hs.2.2
    have hno_mid : ∀ i, 0 < i → i < k → f i ≠ v := by
      intro i hi0 hik hfv
      exact Nat.find_min hex_len hik ⟨hi0, f, hf0, hfv, fun j hj => hstep j (by omega)⟩
    have hmem_S : ∀ i, 0 < i → i < k → f i ∈ S := fun i hi0 hik =>
      (Finset.mem_insert.mp (hstep i hik).1).resolve_left (hno_mid i hi0 hik)
    refine ⟨f (k - 1), hmem_S (k - 1) (by omega) (by omega),
      f 1, hmem_S 1 (by omega) (by omega), ?_, ?_, ?_⟩
    · have hs := hstep (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hfk] at hs
      exact hs.2.2
    · have hs := hstep 0 (by omega)
      rw [hf0] at hs
      exact hs.2.2
    · suffices ∀ m, 1 ≤ m → m ≤ k - 1 → Relation.ReflTransGen (G.stepIn S) (f 1) (f m) from
        this (k - 1) (by omega) le_rfl
      intro m hm1 hmk
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.tail (ih (by omega) (by omega))
            ⟨hmem_S m (by omega) (by omega), hmem_S (m + 1) (by omega) (by omega),
              (hstep m (by omega)).2.2⟩

/-- Any undirected walk in `S` yields a list walk from `u` to `w` inside `S`. -/
lemma exists_undirWalk_of_undirReach {G : LoopDigraph α} {S : Finset α} {u w : α}
    (hu : u ∈ S) (hreach : G.undirReach S u w) :
    ∃ L : List α, (∀ x ∈ L, x ∈ S) ∧
      (∀ i (hi : i + 1 < L.length), G.undirSimple L[i] L[i + 1]) ∧
      ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = w := by
  induction hreach with
  | refl => exact ⟨[u], by simp [hu], fun _ hi => by simp at hi, List.cons_ne_nil _ _, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨L, hLS, hLadj, hLne, hLhd, hLlast⟩
    refine ⟨L ++ [c], ?_, ?_, List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _),
      by rw [List.head_append_of_ne_nil hLne]; exact hLhd, by simp⟩
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxc
      · exact hLS x hxL
      · rw [List.mem_singleton.mp hxc]; exact hbc.2.1
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
        exact hLadj i hilt
      · have hi_eq : i + 1 = L.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [show i + 1 - L.length = 0 by omega, List.getElem_singleton]
        have hlast_eq : L[i]'(by omega) = L.getLast hLne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast_eq, hLlast]; exact hbc.2.2

/-- Any undirected walk in `S` from `u` to `w` can be shortened to an INDUCED simple path! -/
lemma exists_induced_simplePath_of_undirReach {G : LoopDigraph α} {S : Finset α} {u w : α}
    (hu : u ∈ S) (hreach : G.undirReach S u w) :
    ∃ L : List α, G.IsSimplePath S L ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 2 ≤ j → ¬ G.undirSimple L[i] L[j]) ∧
      ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = w := by
  have hex : ∃ n, ∃ L : List α, L.length = n ∧ (∀ x ∈ L, x ∈ S) ∧
      (∀ i (hi : i + 1 < L.length), G.undirSimple L[i] L[i + 1]) ∧
      ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = w := by
    rcases G.exists_undirWalk_of_undirReach hu hreach with ⟨L, h1, h2, h3⟩
    exact ⟨L.length, L, rfl, h1, h2, h3⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨L, hLlen, hLS, hLadj, hLne, hLhd, hLlast⟩
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hshort : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j → L[i] = L[j] → False := by
      intro i j hi hj hlt heq
      let L' := L.take (i + 1) ++ L.drop (j + 1)
      have htake_len : (L.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      have hdrop_len : (L.drop (j + 1)).length = L.length - (j + 1) := List.length_drop
      have hL'_lt : L'.length < n := by simp only [L', List.length_append, htake_len, hdrop_len]; omega
      have htake_ne : L.take (i + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
      have hL'_ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
      refine Nat.find_min hex hL'_lt ⟨L', rfl, ?_, ?_, hL'_ne, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hLS x (List.mem_of_mem_take h1)
        · exact hLS x (List.mem_of_mem_drop h2)
      · intro k hk
        have hk_b : k + 1 < i + 1 + (L.length - (j + 1)) := by
          simpa only [L', List.length_append, htake_len, hdrop_len] using hk
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by rw [htake_len]; omega),
            List.getElem_append_left (by rw [htake_len]; omega),
            List.getElem_take, List.getElem_take]
          exact hLadj k (by omega)
        · by_cases hk2 : k = i
          · subst hk2
            rw [List.getElem_append_left (by rw [htake_len]; omega),
              List.getElem_append_right (by rw [htake_len]),
              List.getElem_take, List.getElem_drop]
            simp only [show k + 1 - (L.take (k + 1)).length = 0 by rw [htake_len]; omega,
              Nat.add_zero, heq]
            exact hLadj j (by omega)
          · rw [List.getElem_append_right (by rw [htake_len]; omega),
              List.getElem_append_right (by rw [htake_len]; omega),
              List.getElem_drop, List.getElem_drop]
            convert hLadj (j + 1 + (k - (L.take (i + 1)).length)) (by omega) using 2; omega
      · rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero, List.getElem_take,
          ← List.head_eq_getElem_zero hLne]
        exact hLhd
      · by_cases hdrop : L.drop (j + 1) = []
        · have hj_last : j + 1 = L.length := by
            have := congrArg List.length hdrop; rw [hdrop_len, List.length_nil] at this; omega
          rw [List.getLast_eq_getElem]
          have hidx : L'[L'.length - 1]'(by have := List.length_pos_of_ne_nil hL'_ne; omega) = L[i] := by
            simp only [L', hdrop, List.append_nil, List.getElem_take]
            congr 1; simp only [htake_len]; omega
          rw [hidx, heq, ← hLlast, List.getLast_eq_getElem]; congr 1; omega
        · rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop hdrop]; exact hLlast
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hshort i j hi hj hlt heq
    · exact hshort j i hj hi hgt heq.symm
  have hind : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i + 2 ≤ j → ¬ G.undirSimple L[i] L[j] := by
    intro i j hi hj hij hadj
    let L' := L.take (i + 1) ++ L.drop j
    have htake_len : (L.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
    have hdrop_len : (L.drop j).length = L.length - j := List.length_drop
    have hL'_lt : L'.length < n := by simp only [L', List.length_append, htake_len, hdrop_len]; omega
    have htake_ne : L.take (i + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hdrop_ne : L.drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hL'_ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
    refine Nat.find_min hex hL'_lt ⟨L', rfl, ?_, ?_, hL'_ne, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact hLS z (List.mem_of_mem_take h1)
      · exact hLS z (List.mem_of_mem_drop h2)
    · intro k hk
      have hk_b : k + 1 < i + 1 + (L.length - j) := by
        simpa only [L', List.length_append, htake_len, hdrop_len] using hk
      by_cases hk1 : k + 1 < i + 1
      · rw [List.getElem_append_left (by rw [htake_len]; omega),
          List.getElem_append_left (by rw [htake_len]; omega),
          List.getElem_take, List.getElem_take]
        exact hLadj k (by omega)
      · by_cases hk2 : k = i
        · subst hk2
          rw [List.getElem_append_left (by rw [htake_len]; omega),
            List.getElem_append_right (by rw [htake_len]),
            List.getElem_take, List.getElem_drop]
          simp only [show k + 1 - (L.take (k + 1)).length = 0 by rw [htake_len]; omega, Nat.add_zero]
          exact hadj
        · rw [List.getElem_append_right (by rw [htake_len]; omega),
            List.getElem_append_right (by rw [htake_len]; omega),
            List.getElem_drop, List.getElem_drop]
          convert hLadj (j + (k - (L.take (i + 1)).length)) (by omega) using 2; omega
    · rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero, List.getElem_take,
        ← List.head_eq_getElem_zero hLne]
      exact hLhd
    · rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]; exact hLlast
  exact ⟨L, ⟨hnodup, hLS, hLadj⟩, hind, hLne, hLhd, hLlast⟩

/-- In any finite connected simple graph on `U` (`2 ≤ U.card`), there exist two distinct non-cut vertices.
Proof: both endpoints of a longest simple path in `U` are non-cut vertices! -/
lemma exists_two_noncut_vertices [DecidableEq α] (G : LoopDigraph α) (U : Finset α)
    (hU2 : 2 ≤ U.card)
    (hconn : ∀ u ∈ U, ∀ w ∈ U, G.undirReach U u w) :
    ∃ x₁ ∈ U, ∃ x₂ ∈ U, x₁ ≠ x₂ ∧
      (∀ u ∈ U.erase x₁, ∀ w ∈ U.erase x₁, G.undirReach (U.erase x₁) u w) ∧
      (∀ u ∈ U.erase x₂, ∀ w ∈ U.erase x₂, G.undirReach (U.erase x₂) u w) := by
  have hex_len2 : ∃ L : List α, G.IsSimplePath U L ∧ 2 ≤ L.length := by
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    obtain ⟨L, hLp, _, hLne, hLhd, hLlast⟩ := G.exists_induced_simplePath_of_undirReach hu (hconn u hu w hw)
    have h2 : 2 ≤ L.length := by
      by_contra hlt
      have h1 : L.length = 1 := by have := List.length_pos_of_ne_nil hLne; omega
      have e1 : L.head hLne = L[0] := List.head_eq_getElem_zero hLne
      have e2 : L.getLast hLne = L[0] := by rw [List.getLast_eq_getElem]; congr 1; omega
      exact huw (hLhd.symm.trans (e1.trans (e2.symm.trans hLlast)))
    exact ⟨L, hLp, h2⟩
  have hlen_le : ∀ L : List α, G.IsSimplePath U L → L.length ≤ U.card := fun L hLp => by
    have hsub : L.toFinset ⊆ U := fun x hx => hLp.2.1 x (List.mem_toFinset.mp hx)
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hLp.1] at hcard
  let lens : Finset ℕ := (Finset.range (U.card + 1)).filter (fun m => ∃ L, G.IsSimplePath U L ∧ L.length = m)
  have hlens_ne : lens.Nonempty := by
    rcases hex_len2 with ⟨L, hLp, _⟩
    exact ⟨L.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hLp)), L, hLp, rfl⟩⟩
  obtain ⟨mMax, hmMax_mem, hmMax⟩ := Finset.exists_max_image lens id hlens_ne
  rcases (Finset.mem_filter.mp hmMax_mem).2 with ⟨P, hPp, hPlen⟩
  have hP2 : 2 ≤ P.length := by
    rcases hex_len2 with ⟨L, hLp, hL2⟩
    have hLmem : L.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hLp)), L, hLp, rfl⟩
    have hle : L.length ≤ mMax := hmMax L.length hLmem
    omega
  have hPmax : ∀ L : List α, G.IsSimplePath U L → L.length ≤ P.length := fun L hLp => by
    have hLmem : L.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hLp)), L, hLp, rfl⟩
    have hle : L.length ≤ mMax := hmMax L.length hLmem
    omega
  have hhead_noncut : ∀ (L : List α) (hLp : G.IsSimplePath U L) (hL2 : 2 ≤ L.length)
      (hLmax : ∀ L', G.IsSimplePath U L' → L'.length ≤ L.length),
      ∀ u ∈ U.erase L[0], ∀ w ∈ U.erase L[0], G.undirReach (U.erase L[0]) u w := by
    intro L hLp hL2 hLmax
    let x := L[0]
    let y := L[1]
    have hxU : x ∈ U := hLp.2.1 x (List.getElem_mem _)
    have hy_ne : y ≠ x := fun h => by
      have hinj := List.nodup_iff_injective_getElem.mp hLp.1
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (@hinj ⟨1, by omega⟩ ⟨0, by omega⟩ h)
      omega
    have hL_reach : ∀ (i : ℕ) (hi : i < L.length), 1 ≤ i → G.undirReach (U.erase x) y L[i] := by
      intro i hi hi1
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases hi0 : i = 0
        · subst hi0; exact Relation.ReflTransGen.refl
        · have hi_ne : L[i]'(by omega) ≠ x := fun h => by
            have hinj := List.nodup_iff_injective_getElem.mp hLp.1
            have hval : i = 0 := congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨0, by omega⟩ h)
            omega
          have hi1_ne : L[i + 1] ≠ x := fun h => by
            have hinj := List.nodup_iff_injective_getElem.mp hLp.1
            have hval : i + 1 = 0 := congrArg Fin.val (@hinj ⟨i + 1, hi⟩ ⟨0, by omega⟩ h)
            omega
          exact Relation.ReflTransGen.tail (ih (by omega) (by omega))
            ⟨Finset.mem_erase.mpr ⟨hi_ne, hLp.2.1 _ (List.getElem_mem _)⟩,
              Finset.mem_erase.mpr ⟨hi1_ne, hLp.2.1 _ (List.getElem_mem _)⟩, hLp.2.2 i hi⟩
    have hall : ∀ u ∈ U.erase x, G.undirReach (U.erase x) y u := by
      let A : Finset α := (U.erase x).filter (fun u => G.undirReach (U.erase x) y u)
      let B : Finset α := (U.erase x) \ A
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨u₀, hu₀, hnoReach⟩
      have hu₀B : u₀ ∈ B := Finset.mem_sdiff.mpr ⟨hu₀, fun h => hnoReach (Finset.mem_filter.mp h).2⟩
      obtain ⟨W, hWp, _, hWne, hWhd, hWlast⟩ :=
        G.exists_induced_simplePath_of_undirReach hxU (hconn x hxU u₀ (Finset.mem_erase.mp hu₀).2)
      have hex_b : ∃ i, ∃ (hi : i < W.length), W[i] ∈ B :=
        ⟨W.length - 1, by have := List.length_pos_of_ne_nil hWne; omega, by
          rwa [← List.getLast_eq_getElem, hWlast]⟩
      let i₀ := Nat.find hex_b
      rcases Nat.find_spec hex_b with ⟨hi₀_lt, hWi₀_B⟩
      have hi₀_pos : 0 < i₀ := by
        by_contra h0
        have hi0 : i₀ = 0 := by omega
        have hW0_eq : W[0]'(by omega) = W[i₀] := by congr 1; exact hi0.symm
        have hW0_B : W[0]'(by omega) ∈ B := hW0_eq ▸ hWi₀_B
        have hW0 : W[0]'(by omega) = x := by rw [← List.head_eq_getElem_zero hWne]; exact hWhd
        rw [hW0] at hW0_B
        exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hW0_B).1).1 rfl
      let prev := W[i₀ - 1]'(by omega)
      let cur := W[i₀]
      have hadj_pc : G.undirSimple prev cur := by
        have h := hWp.2.2 (i₀ - 1) (by omega)
        simpa only [show i₀ - 1 + 1 = i₀ by omega] using h
      have hprev_notB : prev ∉ B := fun hB =>
        Nat.find_min hex_b (show i₀ - 1 < i₀ by omega) ⟨by omega, hB⟩
      have hprev_eq_x : prev = x := by
        by_contra hne
        have hprev_U' : prev ∈ U.erase x :=
          Finset.mem_erase.mpr ⟨hne, hWp.2.1 prev (List.getElem_mem _)⟩
        have hprev_A : prev ∈ A := by
          by_contra hnotA
          exact hprev_notB (Finset.mem_sdiff.mpr ⟨hprev_U', hnotA⟩)
        have hreach_cur : G.undirReach (U.erase x) y cur :=
          Relation.ReflTransGen.tail (Finset.mem_filter.mp hprev_A).2
            ⟨hprev_U', (Finset.mem_sdiff.mp hWi₀_B).1, hadj_pc⟩
        exact (Finset.mem_sdiff.mp hWi₀_B).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hWi₀_B).1, hreach_cur⟩)
      have hcur_notL : cur ∉ L := by
        intro hmem
        obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hmem
        by_cases hj0 : j = 0
        · subst hj0
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hWi₀_B).1).1 hLj.symm
        · exact (Finset.mem_sdiff.mp hWi₀_B).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hWi₀_B).1, by
              change G.undirReach (U.erase x) y cur; rw [← hLj]; exact hL_reach j hj (by omega)⟩)
      have hcons_simple : G.IsSimplePath U (cur :: L) := by
        refine ⟨List.nodup_cons.mpr ⟨hcur_notL, hLp.1⟩, fun z hz => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hzL
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hWi₀_B).1).2
          · exact hLp.2.1 z hzL
        · cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h1 : G.undirSimple x cur := hprev_eq_x ▸ hadj_pc
            exact G.undirSimple_symm h1
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hLp.2.2 i' (by simpa using hi)
      have hle := hLmax (cur :: L) hcons_simple
      simp only [List.length_cons] at hle
      omega
    have hsymm : ∀ {a b}, G.undirReach (U.erase x) a b → G.undirReach (U.erase x) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, G.undirSimple_symm hstep.2.2⟩ ih
    intro u hu w hw
    exact (hsymm (hall u hu)).trans (hall w hw)
  have hPrev_simple : G.IsSimplePath U P.reverse := by
    refine ⟨List.nodup_reverse.mpr hPp.1, fun z hz => hPp.2.1 z (List.mem_reverse.mp hz), fun i hi => ?_⟩
    simp only [List.length_reverse] at hi
    rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
    have h1 := G.undirSimple_symm (hPp.2.2 (P.length - 1 - (i + 1)) (by omega))
    convert h1 using 2; omega
  have hPrev_max : ∀ L', G.IsSimplePath U L' → L'.length ≤ P.reverse.length := fun L' hL' => by
    rw [List.length_reverse]; exact hPmax L' hL'
  have hx1_ne_x2 : P[0] ≠ P.reverse[0]'(by rw [List.length_reverse]; omega) := by
    rw [List.getElem_reverse (by rw [List.length_reverse]; omega)]
    intro h
    have hinj := List.nodup_iff_injective_getElem.mp hPp.1
    have hval : (0 : ℕ) = P.length - 1 := congrArg Fin.val (@hinj ⟨0, by omega⟩ ⟨P.length - 1, by omega⟩ h)
    omega
  exact ⟨P[0], hPp.2.1 _ (List.getElem_mem _),
    P.reverse[0]'(by rw [List.length_reverse]; omega),
    hPrev_simple.2.1 _ (List.getElem_mem _),
    hx1_ne_x2,
    hhead_noncut P hPp hP2 hPmax,
    hhead_noncut P.reverse hPrev_simple (by rw [List.length_reverse]; exact hP2) hPrev_max⟩

end LoopDigraph

/-- Helper: monotone map for `Relation.ReflTransGen`. -/
private lemma reflTransGen_mono {β : Type*} {r s : β → β → Prop}
    (h : ∀ a b, r a b → s a b) {a b : β} (hp : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b :=
  Relation.ReflTransGen.mono h a b hp

/-- Helper: cyclic lap-rotation contradiction showing a non-cut vertex `x ∈ U` MUST carry a self-loop. -/
private lemma noncut_has_loop_in_basin {α : Type*} [Fintype α]
    (G : LoopDigraph α) (Gb : HoleRotation.Digraph α)
    (hGb_ori : Gb.IsOriented)
    (U : Finset α)
    (hreg : ∀ v ∈ U, G.inDegOn U v = 2 ∧ G.outDegOn U v = 2)
    (State : Type*)
    (colOf : State → α → Fin 2)
    (holeOf : State → α)
    (hMove_undir : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → G.undirSimple (holeOf st) y →
      ∃ st' : State, holeOf st' = y ∧
        ∀ z ∈ U.erase y, colOf st' z = if z = holeOf st then colOf st y else colOf st z)
    (hRule_nonblue : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → y ≠ holeOf st →
      ((G.adj y (holeOf st) ∧ ¬ Gb.adj y (holeOf st)) ∨
       (G.adj (holeOf st) y ∧ ¬ Gb.adj (holeOf st) y)) → colOf st y = 0)
    (hRule_loop : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → y ≠ holeOf st →
      G.adj (holeOf st) (holeOf st) → (G.adj y (holeOf st) ∨ G.adj (holeOf st) y) → colOf st y = 1)
    (hRule_diff : ∀ (st : State) (y₁ y₂ : α), holeOf st ∈ U → y₁ ∈ U → y₂ ∈ U →
      y₁ ≠ holeOf st → y₂ ≠ holeOf st → y₁ ≠ y₂ →
      ((G.adj y₁ (holeOf st) ∧ G.adj y₂ (holeOf st)) ∨
       (G.adj (holeOf st) y₁ ∧ G.adj (holeOf st) y₂)) → colOf st y₁ ≠ colOf st y₂)
    {x : α} (hxU : x ∈ U) (st₀ : State) (hst₀ : holeOf st₀ = x)
    (hconn_x : ∀ u ∈ U.erase x, ∀ w ∈ U.erase x, G.undirReach (U.erase x) u w) :
    G.adj x x := by
  by_contra hno_loop
  have hxin_card : (G.inNbrsOn U x).card = 2 := (hreg x hxU).1
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.inNbrsOn U x).card)
  have huU' : u ∈ U.erase x :=
    Finset.mem_erase.mpr ⟨fun h => hno_loop (h ▸ (G.mem_inNbrsOn.mp hu).2), (G.mem_inNbrsOn.mp hu).1⟩
  have hwU' : w ∈ U.erase x :=
    Finset.mem_erase.mpr ⟨fun h => hno_loop (h ▸ (G.mem_inNbrsOn.mp hw).2), (G.mem_inNbrsOn.mp hw).1⟩
  obtain ⟨P, ⟨hPnodup, hPU', hPadj⟩, hPind, hPne, hPhd, hPlast⟩ :=
    G.exists_induced_simplePath_of_undirReach huU' (hconn_x u huU' w hwU')
  have hP2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hPne; omega
    have e1 : P.head hPne = P[0] := List.head_eq_getElem_zero hPne
    have e2 : P.getLast hPne = P[0] := by rw [List.getLast_eq_getElem]; congr 1; omega
    exact huw (hPhd.symm.trans (e1.trans (e2.symm.trans hPlast)))
  let ℓ : ℕ := P.length + 1
  have hℓ : 3 ≤ ℓ := by omega
  let hℓ0 : 0 < ℓ := by omega
  let C : Fin ℓ → α := fun i => if hi : i.val = 0 then x else P[i.val - 1]'(by omega)
  have hC0 : C ⟨0, hℓ0⟩ = x := by simp [C]
  have hCpos : ∀ (i : Fin ℓ), 0 < i.val → C i = P[i.val - 1]'(by omega) := fun i hi => by
    simp only [C, show i.val ≠ 0 by omega, ↓reduceDIte]
  have hC_inj : Function.Injective C := by
    intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso; rw [hCpos j (by omega)] at hij; simp only [C, hi0, ↓reduceDIte] at hij
      exact (Finset.mem_erase.mp (hPU' _ (hij ▸ List.getElem_mem _))).1 rfl
    · exfalso; rw [hCpos i (by omega)] at hij; simp only [C, hj0, ↓reduceDIte] at hij
      exact (Finset.mem_erase.mp (hPU' _ (hij.symm ▸ List.getElem_mem _))).1 rfl
    · rw [hCpos i (by omega), hCpos j (by omega)] at hij
      have hinj := List.nodup_iff_injective_getElem.mp hPnodup
      have hval : i.val - 1 = j.val - 1 :=
        congrArg Fin.val (@hinj ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij)
      exact Fin.ext (by omega)
  have hC_mem : ∀ i : Fin ℓ, C i ∈ U := fun i => by
    by_cases hi0 : i.val = 0
    · simp only [C, hi0, ↓reduceDIte]; exact hxU
    · rw [hCpos i (by omega)]; exact (Finset.mem_erase.mp (hPU' _ (List.getElem_mem _))).2
  have hC1_in : G.adj (C ⟨1, by omega⟩) x := by
    rw [hCpos ⟨1, by omega⟩ (by dsimp only; omega)]
    have hP0 : P[0]'(by omega) = u := (List.head_eq_getElem_zero hPne).symm.trans hPhd
    simpa only [hP0] using (G.mem_inNbrsOn.mp hu).2
  have hClast_in : G.adj (C ⟨ℓ - 1, by omega⟩) x := by
    rw [hCpos ⟨ℓ - 1, by omega⟩ (by dsimp only; omega)]
    have hPl : P[ℓ - 1 - 1]'(by omega) = w := by
      have : P.getLast hPne = P[ℓ - 1 - 1]'(by omega) := by rw [List.getLast_eq_getElem]; rfl
      exact this.symm.trans hPlast
    simpa only [hPl] using (G.mem_inNbrsOn.mp hw).2
  have hC_adj : ∀ i : Fin ℓ, G.undirSimple (C i) (C (HoleRotation.Digraph.cycNext hℓ0 i)) := by
    intro i
    have hneC : C i ≠ C (HoleRotation.Digraph.cycNext hℓ0 i) :=
      fun h => HoleRotation.Digraph.cycNext_ne_self (by omega) i (hC_inj h).symm
    refine ⟨hneC, ?_⟩
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hℓ0⟩ := Fin.ext hi0
      have hnx : HoleRotation.Digraph.cycNext hℓ0 i = ⟨1, by omega⟩ := by
        apply Fin.ext; simp only [HoleRotation.Digraph.cycNext, hi0, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hi_eq, hC0, ← hi_eq, hnx]; exact Or.inr hC1_in
    · by_cases hilast : i.val + 1 = ℓ
      · have hi_eq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hnx : HoleRotation.Digraph.cycNext hℓ0 i = ⟨0, hℓ0⟩ := by
          apply Fin.ext; simp [HoleRotation.Digraph.cycNext, hilast]
        rw [hnx, hC0, hi_eq]; exact Or.inl hClast_in
      · have hnx_val : (HoleRotation.Digraph.cycNext hℓ0 i).val = i.val + 1 := by
          simp only [HoleRotation.Digraph.cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hCpos i (by omega), hCpos (HoleRotation.Digraph.cycNext hℓ0 i) (by omega)]
        have heq : (HoleRotation.Digraph.cycNext hℓ0 i).val - 1 = (i.val - 1) + 1 := by omega
        simp only [heq]
        exact (hPadj (i.val - 1) (by omega)).2
  -- Couple `HoleRotation.Digraph.lapWalk` with `State` moves along `C`!
  let c₀ : α → Fin 2 := colOf st₀
  have hlap : ∀ t : ℕ, ∃ st : State,
      holeOf st = C ⟨t % ℓ, Nat.mod_lt t hℓ0⟩ ∧
      ∀ z ∈ U.erase (C ⟨t % ℓ, Nat.mod_lt t hℓ0⟩),
        colOf st z = HoleRotation.Digraph.lapWalk hℓ0 C c₀ t z := by
    intro t
    induction t with
    | zero =>
      refine ⟨st₀, ?_, fun z _ => rfl⟩
      have h0 : (⟨0 % ℓ, Nat.mod_lt 0 hℓ0⟩ : Fin ℓ) = ⟨0, hℓ0⟩ := Fin.ext (Nat.zero_mod ℓ)
      rw [h0, hC0]; exact hst₀
    | succ t ih =>
      rcases ih with ⟨st, hhole, hcol⟩
      let p : Fin ℓ := ⟨t % ℓ, Nat.mod_lt t hℓ0⟩
      let p' : Fin ℓ := HoleRotation.Digraph.cycNext hℓ0 p
      have hp'_eq : p' = ⟨(t + 1) % ℓ, Nat.mod_lt (t + 1) hℓ0⟩ := by
        apply Fin.ext; simp only [p', p, HoleRotation.Digraph.cycNext]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      obtain ⟨st', hhole', hcol'⟩ :=
        hMove_undir st (C p') (hhole ▸ hC_mem p) (hC_mem p') (hhole ▸ hC_adj p)
      refine ⟨st', by rw [← hp'_eq]; exact hhole', fun z hz => ?_⟩
      rw [← hp'_eq] at hz
      have hzU : z ∈ U := (Finset.mem_erase.mp hz).2
      have hupd := hcol' z hz
      rw [hhole] at hupd
      rw [hupd]
      simp only [HoleRotation.Digraph.lapWalk]
      by_cases hzp : z = C p
      · subst hzp
        rw [show (if C p = C p then colOf st (C p') else colOf st (C p)) = colOf st (C p') by simp]
        change colOf st (C p') = Function.update (HoleRotation.Digraph.lapWalk hℓ0 C c₀ t) (C p)
          (HoleRotation.Digraph.lapWalk hℓ0 C c₀ t (C p')) (C p)
        rw [Function.update_self]
        exact hcol (C p') (Finset.mem_erase.mpr ⟨(hC_adj p).1.symm, hC_mem p'⟩)
      · rw [show (if z = C p then colOf st (C p') else colOf st z) = colOf st z by simp [hzp]]
        change colOf st z = Function.update (HoleRotation.Digraph.lapWalk hℓ0 C c₀ t) (C p)
          (HoleRotation.Digraph.lapWalk hℓ0 C c₀ t (C p')) z
        rw [Function.update_of_ne hzp]
        exact hcol z (Finset.mem_erase.mpr ⟨hzp, hzU⟩)
  -- Alternating circular word `word : Fin (ℓ - 1) → Fin 2`.
  let m : ℕ := ℓ - 1
  have hm : 0 < m := by omega
  let word : Fin m → Fin 2 := fun a => c₀ (C ⟨a.val + 1, by omega⟩)
  have hword_alt : ∀ q : ℕ, word ⟨q % m, Nat.mod_lt _ hm⟩ ≠ word ⟨(q + 1) % m, Nat.mod_lt _ hm⟩ := by
    intro q
    let t := (q + 1) * ℓ + 0
    obtain ⟨st, hhole, hcol⟩ := hlap t
    have ht_mod : t % ℓ = 0 := by simp [t]
    have hCt : C ⟨t % ℓ, Nat.mod_lt t hℓ0⟩ = x := by
      rw [show (⟨t % ℓ, Nat.mod_lt t hℓ0⟩ : Fin ℓ) = ⟨0, hℓ0⟩ from Fin.ext ht_mod, hC0]
    rw [hCt] at hhole hcol
    have h1_ne : C ⟨1, by omega⟩ ≠ x := fun h => by
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (hC_inj (h.trans hC0.symm))
      omega
    have hl_ne : C ⟨ℓ - 1, by omega⟩ ≠ x := fun h => by
      have hval : ℓ - 1 = 0 := congrArg Fin.val (hC_inj (h.trans hC0.symm))
      omega
    have h1l_ne : C ⟨1, by omega⟩ ≠ C ⟨ℓ - 1, by omega⟩ := fun h => by
      have hval : (1 : ℕ) = ℓ - 1 := congrArg Fin.val (hC_inj h)
      omega
    have hdiff := hRule_diff st (C ⟨1, by omega⟩) (C ⟨ℓ - 1, by omega⟩)
      (hhole ▸ hxU) (hC_mem _) (hC_mem _) (hhole ▸ h1_ne) (hhole ▸ hl_ne) h1l_ne
      (Or.inl ⟨hhole ▸ hC1_in, hhole ▸ hClast_in⟩)
    rw [hcol _ (Finset.mem_erase.mpr ⟨h1_ne, hC_mem _⟩),
      hcol _ (Finset.mem_erase.mpr ⟨hl_ne, hC_mem _⟩)] at hdiff
    have hnext0 : HoleRotation.Digraph.cycNext hℓ0 ⟨0, hℓ0⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext; simp [HoleRotation.Digraph.cycNext, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
    have hprev0 : HoleRotation.Digraph.cycPrev hℓ0 ⟨0, hℓ0⟩ = ⟨ℓ - 1, by omega⟩ := by
      apply Fin.ext; simp [HoleRotation.Digraph.cycPrev, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
    have hval_next := HoleRotation.Digraph.lapWalk_next_eq hℓ hC_inj c₀ (q + 1) ⟨0, hℓ0⟩
    have hval_prev := HoleRotation.Digraph.lapWalk_prev_eq hℓ hC_inj c₀ (q + 1) ⟨0, hℓ0⟩
    dsimp only at hval_next hval_prev
    rw [hnext0] at hval_next
    rw [hprev0] at hval_prev
    dsimp only [t] at hdiff
    rw [hval_next, hval_prev] at hdiff
    have hidx1 : (q + 1 + 0) % m = (q + 1) % m := by simp
    have hidx2 : (q + 1 + 0 + m - 1) % m = q % m := by
      rw [show q + 1 + 0 + m - 1 = q + m by omega, Nat.add_mod_right]
    have hne' : word ⟨(q + 1) % m, Nat.mod_lt _ hm⟩ ≠ word ⟨q % m, Nat.mod_lt _ hm⟩ := by
      simpa only [word, m, hidx1, hidx2] using hdiff
    exact hne'.symm
  have hm_even : Even m := by
    let a0 := word ⟨0, hm⟩
    let a1 : Fin 2 := ⟨1 - a0.val, by omega⟩
    have ha01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp only [a1] at this; omega
    have hfin2 : ∀ z : Fin 2, z = a0 ∨ z = a1 := fun z => by
      by_cases h : z.val = a0.val
      · exact Or.inl (Fin.ext h)
      · right; apply Fin.ext; dsimp only [a1]; omega
    have halt : ∀ k : ℕ, word ⟨k % m, Nat.mod_lt _ hm⟩ = if Even k then a0 else a1 := by
      intro k
      induction k with
      | zero => simp [a0]
      | succ k ih =>
        have hcur := hword_alt k
        rw [ih] at hcur
        by_cases hk : Even k
        · have hk1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
          simp only [hk, hk1, ↓reduceIte] at hcur ⊢
          exact (hfin2 _).resolve_left hcur.symm
        · have hk1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
          simp only [hk, hk1, ↓reduceIte] at hcur ⊢
          exact (hfin2 _).resolve_right hcur.symm
    have hm0 := halt m
    have hmod : (⟨m % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.mod_self m)
    rw [hmod] at hm0
    by_contra hodd
    simp only [hodd, ↓reduceIte] at hm0
    exact ha01 hm0
  have hboth_colors : ∀ (r j : Fin ℓ), j ≠ r →
      HoleRotation.Digraph.lapWalk hℓ0 C c₀ (0 * ℓ + r.val) (C j) ≠
      HoleRotation.Digraph.lapWalk hℓ0 C c₀ (1 * ℓ + r.val) (C j) := by
    intro r j hjr
    have hmod0 : (0 * ℓ + r.val) % ℓ = r.val := by simp [Nat.mod_eq_of_lt r.isLt]
    have hmod1 : (1 * ℓ + r.val) % ℓ = r.val := by
      rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    have hdiv0 : (0 * ℓ + r.val) / ℓ = 0 := by simp [Nat.div_eq_of_lt r.isLt]
    have hdiv1 : (1 * ℓ + r.val) / ℓ = 1 := by
      rw [one_mul, add_comm, Nat.add_div_right _ hℓ0, Nat.div_eq_of_lt r.isLt]
    have hj_ne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
    have h0 := HoleRotation.Digraph.lapWalk_on_cycle hℓ hC_inj c₀ (0 * ℓ + r.val) j (by rw [hmod0]; exact hj_ne)
    have h1 := HoleRotation.Digraph.lapWalk_on_cycle hℓ hC_inj c₀ (1 * ℓ + r.val) j (by rw [hmod1]; exact hj_ne)
    dsimp only at h0 h1
    rw [h0, h1, hmod0, hmod1, hdiv0, hdiv1]
    by_cases hlt : j.val < r.val
    · simp only [hlt, ↓reduceIte, Nat.zero_add]
      simpa only [word, m, Nat.add_comm 1 j.val] using hword_alt j.val
    · simp only [hlt, ↓reduceIte, Nat.zero_add]
      have hjpos : 1 ≤ j.val := by omega
      have heq : 1 + j.val - 1 = (j.val - 1) + 1 := by omega
      simpa only [word, m, heq] using hword_alt (j.val - 1)
  have hC_in_Gb : ∀ (i j : Fin ℓ), i ≠ j → G.adj (C i) (C j) → Gb.adj (C i) (C j) := by
    intro i j hij hadj
    by_contra hnot
    have hdiff := hboth_colors i j hij.symm
    obtain ⟨st0, hh0, hcol0⟩ := hlap (0 * ℓ + i.val)
    obtain ⟨st1, hh1, hcol1⟩ := hlap (1 * ℓ + i.val)
    have hm0 : (0 * ℓ + i.val) % ℓ = i.val := by simp [Nat.mod_eq_of_lt i.isLt]
    have hm1 : (1 * ℓ + i.val) % ℓ = i.val := by rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    rw [show (⟨(0 * ℓ + i.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = i from Fin.ext hm0] at hh0 hcol0
    rw [show (⟨(1 * ℓ + i.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = i from Fin.ext hm1] at hh1 hcol1
    have hneC : C j ≠ C i := fun h => hij (hC_inj h).symm
    have hc0 := hRule_nonblue st0 (C j) (hh0 ▸ hC_mem i) (hC_mem j) (hh0 ▸ hneC) (Or.inr ⟨hh0 ▸ hadj, hh0 ▸ hnot⟩)
    have hc1 := hRule_nonblue st1 (C j) (hh1 ▸ hC_mem i) (hC_mem j) (hh1 ▸ hneC) (Or.inr ⟨hh1 ▸ hadj, hh1 ▸ hnot⟩)
    rw [hcol0 (C j) (Finset.mem_erase.mpr ⟨hneC, hC_mem j⟩)] at hc0
    rw [hcol1 (C j) (Finset.mem_erase.mpr ⟨hneC, hC_mem j⟩)] at hc1
    exact hdiff (hc0.trans hc1.symm)
  have hC_no_loop : ∀ r : Fin ℓ, ¬ G.adj (C r) (C r) := by
    intro r hloop
    let j := HoleRotation.Digraph.cycNext hℓ0 r
    have hjr : j ≠ r := HoleRotation.Digraph.cycNext_ne_self (by omega) r
    have hdiff := hboth_colors r j hjr
    obtain ⟨st0, hh0, hcol0⟩ := hlap (0 * ℓ + r.val)
    obtain ⟨st1, hh1, hcol1⟩ := hlap (1 * ℓ + r.val)
    have hm0 : (0 * ℓ + r.val) % ℓ = r.val := by simp [Nat.mod_eq_of_lt r.isLt]
    have hm1 : (1 * ℓ + r.val) % ℓ = r.val := by rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    rw [show (⟨(0 * ℓ + r.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = r from Fin.ext hm0] at hh0 hcol0
    rw [show (⟨(1 * ℓ + r.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = r from Fin.ext hm1] at hh1 hcol1
    have hneC : C j ≠ C r := fun h => hjr (hC_inj h)
    have hadj : G.adj (C j) (C r) ∨ G.adj (C r) (C j) := (hC_adj r).2.symm
    have hc0 := hRule_loop st0 (C j) (hh0 ▸ hC_mem r) (hC_mem j) (hh0 ▸ hneC) (hh0 ▸ hloop) (hh0 ▸ hadj)
    have hc1 := hRule_loop st1 (C j) (hh1 ▸ hC_mem r) (hC_mem j) (hh1 ▸ hneC) (hh1 ▸ hloop) (hh1 ▸ hadj)
    rw [hcol0 (C j) (Finset.mem_erase.mpr ⟨hneC, hC_mem j⟩)] at hc0
    rw [hcol1 (C j) (Finset.mem_erase.mpr ⟨hneC, hC_mem j⟩)] at hc1
    exact hdiff (hc0.trans hc1.symm)
  have hex_z : ∃ r : Fin ℓ, r.val ≠ 0 ∧
      ((G.adj (C (HoleRotation.Digraph.cycPrev hℓ0 r)) (C r) ∧
        G.adj (C r) (C (HoleRotation.Digraph.cycNext hℓ0 r))) ∨
       (G.adj (C (HoleRotation.Digraph.cycNext hℓ0 r)) (C r) ∧
        G.adj (C r) (C (HoleRotation.Digraph.cycPrev hℓ0 r)))) := by
    let dir (i : Fin ℓ) : Bool := decide (G.adj (C i) (C (HoleRotation.Digraph.cycNext hℓ0 i)))
    have hdir_iff : ∀ i : Fin ℓ,
        (dir i = true → G.adj (C i) (C (HoleRotation.Digraph.cycNext hℓ0 i))) ∧
        (dir i = false → G.adj (C (HoleRotation.Digraph.cycNext hℓ0 i)) (C i)) := fun i =>
      ⟨fun h => of_decide_eq_true h, fun h => (hC_adj i).2.resolve_left (of_decide_eq_false h)⟩
    have hex_same : ∃ r : Fin ℓ, dir (HoleRotation.Digraph.cycPrev hℓ0 r) = dir r := by
      by_contra hnone
      push Not at hnone
      have halt : ∀ k : ℕ, dir ⟨k % ℓ, Nat.mod_lt _ hℓ0⟩ =
          if Even k then dir ⟨0, hℓ0⟩ else !(dir ⟨0, hℓ0⟩) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          let r : Fin ℓ := ⟨(k + 1) % ℓ, Nat.mod_lt _ hℓ0⟩
          have hprev : HoleRotation.Digraph.cycPrev hℓ0 r = ⟨k % ℓ, Nat.mod_lt _ hℓ0⟩ := by
            have hnx : HoleRotation.Digraph.cycNext hℓ0 ⟨k % ℓ, Nat.mod_lt _ hℓ0⟩ = r := by
              apply Fin.ext; simp only [r, HoleRotation.Digraph.cycNext]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [← hnx, HoleRotation.Digraph.cycPrev_cycNext]
          have hne := hnone r
          rw [hprev, ih] at hne
          by_cases hk : Even k
          · have hk1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
            simp only [hk, hk1, ↓reduceIte] at hne ⊢
            cases hd0 : dir ⟨0, hℓ0⟩ <;> cases hdr : dir r <;> simp_all
          · have hk1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
            simp only [hk, hk1, ↓reduceIte] at hne ⊢
            cases hd0 : dir ⟨0, hℓ0⟩ <;> cases hdr : dir r <;> simp_all
      have hℓ_odd : ¬ Even ℓ := by rcases hm_even with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
      have hcontra := halt ℓ
      have hmod : (⟨ℓ % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = ⟨0, hℓ0⟩ := Fin.ext (Nat.mod_self ℓ)
      rw [hmod] at hcontra
      simp only [hℓ_odd, ↓reduceIte] at hcontra
      cases hd0 : dir ⟨0, hℓ0⟩ <;> simp at hcontra
    rcases hex_same with ⟨r, hr_eq⟩
    have hr_ne0 : r.val ≠ 0 := by
      intro hr0
      have hr_fin : r = ⟨0, hℓ0⟩ := Fin.ext hr0
      subst hr_fin
      have hnext0 : HoleRotation.Digraph.cycNext hℓ0 ⟨0, hℓ0⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; simp [HoleRotation.Digraph.cycNext, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      have hprev0 : HoleRotation.Digraph.cycPrev hℓ0 ⟨0, hℓ0⟩ = ⟨ℓ - 1, by omega⟩ := by
        apply Fin.ext; simp [HoleRotation.Digraph.cycPrev, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
      have hnx_prev : HoleRotation.Digraph.cycNext hℓ0 (HoleRotation.Digraph.cycPrev hℓ0 ⟨0, hℓ0⟩) = ⟨0, hℓ0⟩ :=
        HoleRotation.Digraph.cycNext_cycPrev hℓ0 ⟨0, hℓ0⟩
      have hd_prev : dir (HoleRotation.Digraph.cycPrev hℓ0 ⟨0, hℓ0⟩) = true := by
        dsimp only [dir]; rw [hnx_prev, hprev0, hC0]; exact decide_eq_true hClast_in
      have hno_out : ¬ G.adj (C ⟨0, hℓ0⟩) (C ⟨1, by omega⟩) := fun hadj => by
        have h1 := hC_in_Gb ⟨0, hℓ0⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hadj
        have h2 := hC_in_Gb ⟨1, by omega⟩ ⟨0, hℓ0⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by rwa [hC0])
        exact hGb_ori _ _ h1 h2
      have hd_0 : dir ⟨0, hℓ0⟩ = false := by
        dsimp only [dir]; rw [hnext0]; exact decide_eq_false hno_out
      rw [hd_prev, hd_0] at hr_eq
      cases hr_eq
    refine ⟨r, hr_ne0, ?_⟩
    have hnx_prev := HoleRotation.Digraph.cycNext_cycPrev hℓ0 r
    cases hval : dir r
    · right
      rw [hval] at hr_eq
      exact ⟨(hdir_iff r).2 hval, by have := (hdir_iff _).2 hr_eq; rwa [hnx_prev] at this⟩
    · left
      rw [hval] at hr_eq
      exact ⟨by have := (hdir_iff _).1 hr_eq; rwa [hnx_prev] at this, (hdir_iff r).1 hval⟩
  rcases hex_z with ⟨r, hr_ne0, hz_edges⟩
  let rng : Finset α := Finset.univ.image C
  let IN_C : Finset α := G.inNbrsOn U (C r) ∩ rng
  let OUT_C : Finset α := G.outNbrsOn U (C r) ∩ rng
  have hIN_ge1 : 1 ≤ IN_C.card := by
    rcases hz_edges with ⟨hin, _⟩ | ⟨hin, _⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
        ⟨G.mem_inNbrsOn.mpr ⟨hC_mem _, hin⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
        ⟨G.mem_inNbrsOn.mpr ⟨hC_mem _, hin⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩⟩
  have hOUT_ge1 : 1 ≤ OUT_C.card := by
    rcases hz_edges with ⟨_, hout⟩ | ⟨_, hout⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
        ⟨G.mem_outNbrsOn.mpr ⟨hC_mem _, hout⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
        ⟨G.mem_outNbrsOn.mpr ⟨hC_mem _, hout⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩⟩
  have hdisj_IO : Disjoint IN_C OUT_C := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hy1).2 with ⟨j, _, rfl⟩
    have h1 : G.adj (C j) (C r) := (G.mem_inNbrsOn.mp (Finset.mem_inter.mp hy1).1).2
    have h2 : G.adj (C r) (C j) := (G.mem_outNbrsOn.mp (Finset.mem_inter.mp hy2).1).2
    by_cases hjr : j = r
    · subst hjr; exact hC_no_loop j h1
    · exact hGb_ori _ _ (hC_in_Gb j r hjr h1) (hC_in_Gb r j (Ne.symm hjr) h2)
  have hunion_le3 : (IN_C ∪ OUT_C).card ≤ 3 := by
    let allowed : Finset α := {C ⟨0, hℓ0⟩, C (HoleRotation.Digraph.cycPrev hℓ0 r),
      C (HoleRotation.Digraph.cycNext hℓ0 r)}
    have hsub : IN_C ∪ OUT_C ⊆ allowed := by
      intro y hy
      have hy_rng : y ∈ rng := by
        rcases Finset.mem_union.mp hy with h | h <;> exact (Finset.mem_inter.mp h).2
      rcases Finset.mem_image.mp hy_rng with ⟨j, _, rfl⟩
      have hadj : G.adj (C j) (C r) ∨ G.adj (C r) (C j) := by
        rcases Finset.mem_union.mp hy with h | h
        · exact Or.inl (G.mem_inNbrsOn.mp (Finset.mem_inter.mp h).1).2
        · exact Or.inr (G.mem_outNbrsOn.mp (Finset.mem_inter.mp h).1).2
      have hjr : j ≠ r := by
        rintro rfl; rcases hadj with h | h <;> exact hC_no_loop j h
      by_cases hj0 : j.val = 0
      · rw [show j = ⟨0, hℓ0⟩ from Fin.ext hj0]; exact Finset.mem_insert_self _ _
      · by_cases hjp : j = HoleRotation.Digraph.cycPrev hℓ0 r
        · rw [hjp]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · by_cases hjn : j = HoleRotation.Digraph.cycNext hℓ0 r
          · rw [hjn]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exfalso
            have hne_prev : j.val + 1 ≠ r.val := by
              intro heq
              apply hjp; apply Fin.ext; simp only [HoleRotation.Digraph.cycPrev]
              rw [show r.val + ℓ - 1 = j.val + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            have hne_next : r.val + 1 ≠ j.val := by
              intro heq
              apply hjn; apply Fin.ext; simp only [HoleRotation.Digraph.cycNext]
              rw [heq, Nat.mod_eq_of_lt j.isLt]
            have hne_val : j.val ≠ r.val := fun h => hjr (Fin.ext h)
            have hsimp : G.undirSimple (C j) (C r) := ⟨fun h => hjr (hC_inj h), hadj⟩
            rw [hCpos j (by omega), hCpos r (by omega)] at hsimp
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · exact hPind (j.val - 1) (r.val - 1) (by omega) (by omega) (by omega) hsimp
            · exact hPind (r.val - 1) (j.val - 1) (by omega) (by omega) (by omega)
                (G.undirSimple_symm hsimp)
    have hc : allowed.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
    exact (Finset.card_le_card hsub).trans hc
  have hIO_sum : IN_C.card + OUT_C.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj_IO]; exact hunion_le3
  have hContra_side : ∀ (N : Finset α),
      (N = G.inNbrsOn U (C r) ∨ N = G.outNbrsOn U (C r)) → (N ∩ rng).card = 1 → False := by
    intro N hN h1
    have hN_card : N.card = 2 := by
      rcases hN with rfl | rfl
      · exact (hreg _ (hC_mem r)).1
      · exact (hreg _ (hC_mem r)).2
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hc_in : c ∈ N ∩ rng := by rw [hc]; exact Finset.mem_singleton_self c
    have hcN : c ∈ N := (Finset.mem_inter.mp hc_in).1
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hc_in).2 with ⟨j, _, rfl⟩
    have hN_sdiff : (N \ rng).card = 1 := by
      have := Finset.card_sdiff_add_card_inter N rng; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hN_sdiff
    have hy_mem : y ∈ N \ rng := by rw [hy]; exact Finset.mem_singleton_self y
    have hyN : y ∈ N := (Finset.mem_sdiff.mp hy_mem).1
    have hy_notRng : y ∉ rng := (Finset.mem_sdiff.mp hy_mem).2
    have hy_notRange : y ∉ Set.range C := fun ⟨k, hk⟩ =>
      hy_notRng (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    have hjr : j ≠ r := by
      rintro rfl
      rcases hN with rfl | rfl
      · exact hC_no_loop j (G.mem_inNbrsOn.mp hcN).2
      · exact hC_no_loop j (G.mem_outNbrsOn.mp hcN).2
    have hCj_ne : C j ≠ C r := fun h => hjr (hC_inj h)
    have hy_ne : y ≠ C r := fun h => hy_notRng (h ▸ Finset.mem_image_of_mem C (Finset.mem_univ r))
    have hCj_ne_y : C j ≠ y := fun h => hy_notRng (h ▸ Finset.mem_image_of_mem C (Finset.mem_univ j))
    have hyU : y ∈ U := by
      rcases hN with rfl | rfl
      · exact (G.mem_inNbrsOn.mp hyN).1
      · exact (G.mem_outNbrsOn.mp hyN).1
    have hside_adj : (G.adj (C j) (C r) ∧ G.adj y (C r)) ∨ (G.adj (C r) (C j) ∧ G.adj (C r) y) := by
      rcases hN with rfl | rfl
      · exact Or.inl ⟨(G.mem_inNbrsOn.mp hcN).2, (G.mem_inNbrsOn.mp hyN).2⟩
      · exact Or.inr ⟨(G.mem_outNbrsOn.mp hcN).2, (G.mem_outNbrsOn.mp hyN).2⟩
    obtain ⟨st0, hh0, hcol0⟩ := hlap (0 * ℓ + r.val)
    obtain ⟨st1, hh1, hcol1⟩ := hlap (1 * ℓ + r.val)
    have hm0 : (0 * ℓ + r.val) % ℓ = r.val := by simp [Nat.mod_eq_of_lt r.isLt]
    have hm1 : (1 * ℓ + r.val) % ℓ = r.val := by rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    rw [show (⟨(0 * ℓ + r.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = r from Fin.ext hm0] at hh0 hcol0
    rw [show (⟨(1 * ℓ + r.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = r from Fin.ext hm1] at hh1 hcol1
    have hd0 := hRule_diff st0 (C j) y (hh0 ▸ hC_mem r) (hC_mem j) hyU (hh0 ▸ hCj_ne) (hh0 ▸ hy_ne) hCj_ne_y (hh0 ▸ hside_adj)
    have hd1 := hRule_diff st1 (C j) y (hh1 ▸ hC_mem r) (hC_mem j) hyU (hh1 ▸ hCj_ne) (hh1 ▸ hy_ne) hCj_ne_y (hh1 ▸ hside_adj)
    rw [hcol0 (C j) (Finset.mem_erase.mpr ⟨hCj_ne, hC_mem j⟩),
      hcol0 y (Finset.mem_erase.mpr ⟨hy_ne, hyU⟩),
      HoleRotation.Digraph.lapWalk_outside hℓ0 C c₀ hy_notRange] at hd0
    rw [hcol1 (C j) (Finset.mem_erase.mpr ⟨hCj_ne, hC_mem j⟩),
      hcol1 y (Finset.mem_erase.mpr ⟨hy_ne, hyU⟩),
      HoleRotation.Digraph.lapWalk_outside hℓ0 C c₀ hy_notRange] at hd1
    have hboth := hboth_colors r j hjr
    have heq_fin2 : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := fun a b c hac hbc => by
      apply Fin.ext; omega
    exact hboth (heq_fin2 _ _ _ hd0 hd1)
  by_cases h1 : IN_C.card = 1
  · exact hContra_side (G.inNbrsOn U (C r)) (Or.inl rfl) h1
  · exact hContra_side (G.outNbrsOn U (C r)) (Or.inr rfl) (by change OUT_C.card = 1; omega)

/-- **Two-Color Hole-Rotation Lemma (`Astra #116 §2`, eq. (7)):**
Let `G` be a finite digraph with loops allowed (`Δ⁻(G) ≤ 2`), and `Gb ⊆ G` a spanning oriented
subgraph (loopless, digon-free). Among disjoint sets `R, B` with `G[R]` and `Gb[B]` acyclic,
maximizing first `|R|` and then `|B|`, the number of uncolored vertices `h = |V \ (R ∪ B)|`
satisfies `2 * h ≤ |{v | G.adj v v}|`. -/
theorem two_color_hole_rotation_loops {α : Type*} [Fintype α]
    (G : LoopDigraph α) (Gb : HoleRotation.Digraph α)
    (hGb_ori : Gb.IsOriented)
    (hGb_sub : ∀ u v : α, Gb.adj u v → G.adj u v)
    (hΔ : ∀ v : α, G.inDeg v ≤ 2) :
    ∃ R B : Finset α,
      Disjoint R B ∧
      G.IsAcyclic R ∧
      Gb.IsAcyclic B ∧
      (∀ R' : Finset α, G.IsAcyclic R' → R'.card ≤ R.card) ∧
      2 * (Finset.univ \ (R ∪ B)).card ≤ G.loops.card := by
  let IsValid (R B : Finset α) : Prop := Disjoint R B ∧ G.IsAcyclic R ∧ Gb.IsAcyclic B
  let redCands : Finset (Finset α) := Finset.univ.filter G.IsAcyclic
  have hred_ne : redCands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.isAcyclic_empty⟩⟩
  obtain ⟨Rinit, hRinit_mem, hRinit_max⟩ := Finset.exists_max_image redCands Finset.card hred_ne
  let maxR : ℕ := Rinit.card
  have hmaxR : ∀ R' : Finset α, G.IsAcyclic R' → R'.card ≤ maxR := fun R' hR' =>
    hRinit_max R' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'⟩)
  let pairCands : Finset (Finset α × Finset α) :=
    Finset.univ.filter (fun p => IsValid p.1 p.2 ∧ p.1.card = maxR)
  have hpair_ne : pairCands.Nonempty :=
    ⟨(Rinit, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨Finset.disjoint_empty_right Rinit, (Finset.mem_filter.mp hRinit_mem).2, Gb.isAcyclic_empty⟩, rfl⟩⟩
  obtain ⟨⟨R₀, B₀⟩, hRB₀_mem, hRB₀_max⟩ := Finset.exists_max_image pairCands (fun p => p.2.card) hpair_ne
  let maxB : ℕ := B₀.card
  let IsOpt (R B : Finset α) : Prop := IsValid R B ∧ R.card = maxR ∧ B.card = maxB
  have hOpt₀ : IsOpt R₀ B₀ := by
    have h := (Finset.mem_filter.mp hRB₀_mem).2
    exact ⟨h.1, h.2, rfl⟩
  have hOpt_maxB : ∀ R B, IsValid R B → R.card = maxR → B.card ≤ maxB := fun R B h hR =>
    hRB₀_max (R, B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hR⟩)
  let holes (R B : Finset α) : Finset α := Finset.univ \ (R ∪ B)
  have hGb_cycle_witness : ∀ {B : Finset α} {v : α}, Gb.IsAcyclic B → ¬ Gb.IsAcyclic (insert v B) →
      ∃ b_in ∈ B, ∃ b_out ∈ B, b_in ≠ b_out ∧ Gb.adj b_in v ∧ Gb.adj v b_out ∧
        Relation.ReflTransGen (Gb.stepIn B) b_out b_in := by
    intro B v hBA hnot
    let GbL : LoopDigraph α := ⟨Gb.adj⟩
    rcases GbL.cycle_witness_of_not_isAcyclic_insert hBA hnot with hloop | ⟨bi, hbi, bo, hbo, h1, h2, h3⟩
    · exact False.elim (Gb.loopless v hloop)
    · have hne : bi ≠ bo := by rintro rfl; exact hGb_ori v bi h2 h1
      exact ⟨bi, hbi, bo, hbo, hne, h1, h2, h3⟩
  have hHole_props : ∀ {R B : Finset α} {v : α}, IsOpt R B → v ∈ holes R B →
      (G.adj v v ∨ ∃ r_in ∈ R, ∃ r_out ∈ R, G.adj r_in v ∧ G.adj v r_out ∧
        Relation.ReflTransGen (G.stepIn R) r_out r_in) ∧
      (∃ b_in ∈ B, ∃ b_out ∈ B, b_in ≠ b_out ∧ Gb.adj b_in v ∧ Gb.adj v b_out ∧
        Relation.ReflTransGen (Gb.stepIn B) b_out b_in) := by
    intro R B v hOpt hvH
    have hv_notR : v ∉ R := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_left B h)
    have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_right R h)
    have hnotR : ¬ G.IsAcyclic (insert v R) := by
      intro hA
      have hcard : (insert v R).card = maxR + 1 := by rw [Finset.card_insert_of_notMem hv_notR, hOpt.2.1]
      have hle := hmaxR (insert v R) hA
      omega
    have hnotB : ¬ Gb.IsAcyclic (insert v B) := by
      intro hA
      have hdisj : Disjoint R (insert v B) := Finset.disjoint_insert_right.mpr ⟨hv_notR, hOpt.1.1⟩
      have hcard : (insert v B).card = maxB + 1 := by rw [Finset.card_insert_of_notMem hv_notB, hOpt.2.2]
      have hle := hOpt_maxB R (insert v B) ⟨hdisj, hOpt.1.2.1, hA⟩ hOpt.2.1
      omega
    exact ⟨G.cycle_witness_of_not_isAcyclic_insert hOpt.1.2.1 hnotR,
      hGb_cycle_witness hOpt.1.2.2 hnotB⟩
  have hHole_in : ∀ {R B : Finset α} {v : α}, IsOpt R B → v ∈ holes R B →
      G.inDeg v = 2 ∧
      (∃ r_in ∈ insert v R, ∃ b_in ∈ B,
        G.inNbrsOn Finset.univ v = {r_in, b_in} ∧ Gb.adj b_in v ∧ r_in ≠ b_in) := by
    intro R B v hOpt hvH
    have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_right R h)
    obtain ⟨hRed, b_in, hb_in, _, _, _, hGb_in, _, _⟩ := hHole_props hOpt hvH
    have hex_r : ∃ r_in ∈ insert v R, G.adj r_in v := by
      rcases hRed with hloop | ⟨r_in, hr_in, _, _, hadj, _, _⟩
      · exact ⟨v, Finset.mem_insert_self v R, hloop⟩
      · exact ⟨r_in, Finset.mem_insert_of_mem hr_in, hadj⟩
    rcases hex_r with ⟨r_in, hr_in, hGr_in⟩
    have hrb_ne : r_in ≠ b_in := by
      rintro rfl
      rcases Finset.mem_insert.mp hr_in with rfl | hrR
      · exact hv_notB hb_in
      · exact Finset.disjoint_left.mp hOpt.1.1 hrR hb_in
    have hpair_sub : ({r_in, b_in} : Finset α) ⊆ G.inNbrsOn Finset.univ v := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu1
      · exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hGr_in⟩
      · rw [Finset.mem_singleton.mp hu1]
        exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hGb_sub _ _ hGb_in⟩
    have hcard_le : (G.inNbrsOn Finset.univ v).card ≤ ({r_in, b_in} : Finset α).card := by
      rw [Finset.card_pair hrb_ne]; exact hΔ v
    have heq := Finset.eq_of_subset_of_card_le hpair_sub hcard_le
    refine ⟨?_, r_in, hr_in, b_in, hb_in, heq.symm, hGb_in, hrb_ne⟩
    unfold LoopDigraph.inDeg LoopDigraph.inDegOn
    rw [← heq, Finset.card_pair hrb_ne]
  have hMove_in : ∀ {R B : Finset α} {v u : α}, IsOpt R B → v ∈ holes R B → u ≠ v → G.adj u v →
      u ∉ holes R B ∧
      let R' := if u ∈ R then insert v (R.erase u) else R
      let B' := if u ∈ R then B else insert v (B.erase u)
      IsOpt R' B' ∧ holes R' B' = insert u ((holes R B).erase v) := by
    intro R B v u hOpt hvH huv hadj
    obtain ⟨_, r_in, hr_in, b_in, hb_in, hin_eq, _, _⟩ := hHole_in hOpt hvH
    have hu_in : u ∈ ({r_in, b_in} : Finset α) := by
      rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, hadj⟩
    have hv_notR : v ∉ R := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_left B h)
    have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_right R h)
    have hu_RB : u ∈ R ∨ u ∈ B := by
      rcases Finset.mem_insert.mp hu_in with rfl | hu1
      · exact Or.inl ((Finset.mem_insert.mp hr_in).resolve_left huv)
      · rw [Finset.mem_singleton.mp hu1]; exact Or.inr hb_in
    have hu_notH : u ∉ holes R B := fun h => by
      have := (Finset.mem_sdiff.mp h).2
      rcases hu_RB with hR | hB
      · exact this (Finset.mem_union_left B hR)
      · exact this (Finset.mem_union_right R hB)
    refine ⟨hu_notH, ?_⟩
    dsimp only
    by_cases huR : u ∈ R
    · simp only [huR, ↓reduceIte]
      have hu_eq_r : u = r_in := by
        rcases Finset.mem_insert.mp hu_in with h | hu1
        · exact h
        · rw [Finset.mem_singleton.mp hu1] at huR
          exact False.elim (Finset.disjoint_left.mp hOpt.1.1 huR hb_in)
      have hR'_acyc : G.IsAcyclic (insert v (R.erase u)) := by
        refine G.isAcyclic_insert_of_no_in (G.isAcyclic_mono (Finset.erase_subset u R) hOpt.1.2.1) ?_
        intro w hw hwu
        have hw_in : w ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ w, hwu⟩
        rcases Finset.mem_insert.mp hw_in with rfl | hw1
        · rw [← hu_eq_r] at hw
          rcases Finset.mem_insert.mp hw with h | h
          · exact huv h
          · exact (Finset.mem_erase.mp h).1 rfl
        · rw [Finset.mem_singleton.mp hw1] at hw
          rcases Finset.mem_insert.mp hw with rfl | h
          · exact hv_notB hb_in
          · exact Finset.disjoint_left.mp hOpt.1.1 (Finset.erase_subset u R h) hb_in
      have hdisj : Disjoint (insert v (R.erase u)) B :=
        Finset.disjoint_insert_left.mpr ⟨hv_notB, hOpt.1.1.mono_left (Finset.erase_subset u R)⟩
      have hcard : (insert v (R.erase u)).card = maxR := by
        rw [Finset.card_insert_of_notMem (fun h => hv_notR (Finset.erase_subset u R h)),
          Finset.card_erase_of_mem huR]
        have hpos : 0 < R.card := Finset.card_pos.mpr ⟨u, huR⟩
        have := hOpt.2.1; omega
      refine ⟨⟨⟨hdisj, hR'_acyc, hOpt.1.2.2⟩, hcard, hOpt.2.2⟩, ?_⟩
      ext z
      simp only [holes, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_erase]
      by_cases hzu : z = u
      · subst hzu; have hzNotB : z ∉ B := Finset.disjoint_left.mp hOpt.1.1 huR; simp [huv, hzNotB]
      · by_cases hzv : z = v
        · subst hzv; simp [hzu]
        · simp [hzu, hzv]
    · simp only [huR, ↓reduceIte]
      have huB : u ∈ B := hu_RB.resolve_left huR
      have hu_eq_b : u = b_in := by
        rcases Finset.mem_insert.mp hu_in with h | hu1
        · exfalso; rw [h] at huR
          exact huR ((Finset.mem_insert.mp hr_in).resolve_left (h ▸ huv))
        · exact Finset.mem_singleton.mp hu1
      have hB'_acyc : Gb.IsAcyclic (insert v (B.erase u)) := by
        refine Gb.isAcyclic_insert_of_no_in (hOpt.1.2.2.mono (Finset.erase_subset u B)) ?_
        intro w hw hwu
        have hw_in : w ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ w, hGb_sub _ _ hwu⟩
        rcases Finset.mem_insert.mp hw_in with rfl | hw1
        · rcases Finset.mem_insert.mp hr_in with rfl | hrR
          · exact hv_notB (Finset.erase_subset u B hw)
          · exact Finset.disjoint_left.mp hOpt.1.1 hrR (Finset.erase_subset u B hw)
        · rw [Finset.mem_singleton.mp hw1, ← hu_eq_b] at hw
          exact (Finset.mem_erase.mp hw).1 rfl
      have hdisj : Disjoint R (insert v (B.erase u)) :=
        Finset.disjoint_insert_right.mpr ⟨hv_notR, hOpt.1.1.mono_right (Finset.erase_subset u B)⟩
      have hcard : (insert v (B.erase u)).card = maxB := by
        rw [Finset.card_insert_of_notMem (fun h => hv_notB (Finset.erase_subset u B h)),
          Finset.card_erase_of_mem huB]
        have hpos : 0 < B.card := Finset.card_pos.mpr ⟨u, huB⟩
        have := hOpt.2.2; omega
      refine ⟨⟨⟨hdisj, hOpt.1.2.1, hB'_acyc⟩, hOpt.2.1, hcard⟩, ?_⟩
      ext z
      simp only [holes, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_erase]
      by_cases hzu : z = u
      · subst hzu; simp [huv, huR]
      · by_cases hzv : z = v
        · subst hzv; simp [hzu]
        · simp [hzu, hzv]
  let basin (v₀ : α) : Finset α := Finset.univ.filter (fun x => G.Reaches x v₀)
  have hbasin_pred : ∀ {v₀ x y : α}, y ∈ basin v₀ → G.adj x y → x ∈ basin v₀ := fun hy hxy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.head hxy (Finset.mem_filter.mp hy).2⟩
  have hbasin_reach : ∀ {v₀ : α}, v₀ ∈ holes R₀ B₀ → ∀ x ∈ basin v₀,
      (x ∈ holes R₀ B₀ → x = v₀) ∧
      ∃ R B : Finset α, IsOpt R B ∧ holes R B = insert x ((holes R₀ B₀).erase v₀) := by
    intro v₀ hv₀ x hx
    have hreach : G.Reaches x v₀ := (Finset.mem_filter.mp hx).2
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨fun _ => rfl, R₀, B₀, hOpt₀, by rw [Finset.insert_erase hv₀]⟩
    | @head a b hab hbv ih =>
      rcases ih (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbv⟩) with ⟨hb_eq, R, B, hOpt, hHoles⟩
      by_cases hab_eq : a = b
      · subst hab_eq; exact ⟨hb_eq, R, B, hOpt, hHoles⟩
      · have hbH : b ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self b _
        obtain ⟨ha_notH, hOpt', hHoles'⟩ := hMove_in hOpt hbH hab_eq hab
        have ha_not_er : a ∉ (holes R₀ B₀).erase v₀ := fun h =>
          ha_notH (by rw [hHoles]; exact Finset.mem_insert_of_mem h)
        have hHoles_eq : insert a ((holes R B).erase b) = insert a ((holes R₀ B₀).erase v₀) := by
          rw [hHoles, Finset.erase_insert]
          intro hb_er
          exact (Finset.mem_erase.mp hb_er).1 (hb_eq (Finset.mem_erase.mp hb_er).2)
        refine ⟨fun haH₀ => ?_, _, _, hOpt', hHoles'.trans hHoles_eq⟩
        by_contra hne
        exact ha_not_er (Finset.mem_erase.mpr ⟨hne, haH₀⟩)
  have hbasin_struct : ∀ {v₀ : α}, v₀ ∈ holes R₀ B₀ →
      let U := basin v₀
      (∀ v ∈ U, G.inDegOn U v = 2 ∧ G.outDegOn U v = 2) ∧
      (∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (G.stepIn U) x y) ∧
      3 ≤ U.card := by
    intro v₀ hv₀ U
    have hin_eq : ∀ v ∈ U, G.inDegOn U v = 2 := by
      intro v hvU
      obtain ⟨_, R, B, hOpt, hHoles⟩ := hbasin_reach hv₀ v hvU
      have hvH : v ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self v _
      have h2 := (hHole_in hOpt hvH).1
      have hsame : G.inNbrsOn U v = G.inNbrsOn Finset.univ v := by
        ext u; simp only [G.mem_inNbrsOn, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun huv => hbasin_pred hvU huv
      unfold LoopDigraph.inDegOn; rw [hsame]; exact h2
    have hout_ge : ∀ v ∈ U, 2 ≤ G.outDegOn U v := by
      intro v hvU
      obtain ⟨_, R, B, hOpt, hHoles⟩ := hbasin_reach hv₀ v hvU
      have hvH : v ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self v _
      have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_right R h)
      obtain ⟨hRed, b_in, _, b_out, hb_out, _, hGb_in, hGb_out, hGb_path⟩ := hHole_props hOpt hvH
      have hb_out_U : b_out ∈ U := by
        have h1 : G.Reaches b_out b_in := reflTransGen_mono (fun _ _ h => hGb_sub _ _ h.2.2) hGb_path
        have h2 : G.Reaches b_out v := Relation.ReflTransGen.tail h1 (hGb_sub _ _ hGb_in)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (Finset.mem_filter.mp hvU).2⟩
      have hex_r : ∃ r_out ∈ insert v R, r_out ∈ U ∧ G.adj v r_out := by
        rcases hRed with hloop | ⟨r_in, _, r_out, hr_out, hGr_in, hGr_out, hGr_path⟩
        · exact ⟨v, Finset.mem_insert_self v R, hvU, hloop⟩
        · have h1 : G.Reaches r_out r_in := reflTransGen_mono (fun _ _ h => h.2.2) hGr_path
          have h2 : G.Reaches r_out v := Relation.ReflTransGen.tail h1 hGr_in
          exact ⟨r_out, Finset.mem_insert_of_mem hr_out,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (Finset.mem_filter.mp hvU).2⟩, hGr_out⟩
      rcases hex_r with ⟨r_out, hr_out, hr_out_U, hGr_out⟩
      have hrb_ne : r_out ≠ b_out := by
        rintro rfl
        rcases Finset.mem_insert.mp hr_out with rfl | hrR
        · exact hv_notB hb_out
        · exact Finset.disjoint_left.mp hOpt.1.1 hrR hb_out
      have hsub : ({r_out, b_out} : Finset α) ⊆ G.outNbrsOn U v := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact G.mem_outNbrsOn.mpr ⟨hr_out_U, hGr_out⟩
        · rw [Finset.mem_singleton.mp hu1]; exact G.mem_outNbrsOn.mpr ⟨hb_out_U, hGb_sub _ _ hGb_out⟩
      calc 2 = ({r_out, b_out} : Finset α).card := (Finset.card_pair hrb_ne).symm
        _ ≤ G.outDegOn U v := Finset.card_le_card hsub
    have hreg : ∀ v ∈ U, G.inDegOn U v = 2 ∧ G.outDegOn U v = 2 := by
      have hsum : ∑ v ∈ U, G.outDegOn U v = ∑ _v ∈ U, 2 := by
        rw [G.sum_outDegOn_eq_sum_inDegOn U]
        exact Finset.sum_congr rfl fun v hv => hin_eq v hv
      intro v hv
      refine ⟨hin_eq v hv, ?_⟩
      by_contra hne
      have hgt : 2 < G.outDegOn U v := by have := hout_ge v hv; omega
      have hlt : ∑ _u ∈ U, 2 < ∑ u ∈ U, G.outDegOn U u :=
        Finset.sum_lt_sum (fun u hu => hout_ge u hu) ⟨v, hv, hgt⟩
      omega
    have hstrong : ∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (G.stepIn U) x y := by
      intro x hxU y hyU
      let S : Finset α := U.filter (fun z => Relation.ReflTransGen (G.stepIn U) x z)
      have hSU : S ⊆ U := Finset.filter_subset _ U
      have hS_out : ∀ z ∈ S, G.outDegOn S z = 2 := by
        intro z hzS
        have hsame : G.outNbrsOn S z = G.outNbrsOn U z := by
          ext w; simp only [G.mem_outNbrsOn]
          constructor
          · rintro ⟨hwS, hzw⟩; exact ⟨hSU hwS, hzw⟩
          · rintro ⟨hwU, hzw⟩
            exact ⟨Finset.mem_filter.mpr ⟨hwU,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hzS).2 ⟨hSU hzS, hwU, hzw⟩⟩, hzw⟩
        unfold LoopDigraph.outDegOn; rw [hsame]; exact (hreg z (hSU hzS)).2
      have hS_in_le : ∀ z ∈ S, G.inDegOn S z ≤ 2 := fun z hzS => by
        rw [← (hreg z (hSU hzS)).1]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hSU)
      have hS_in : ∀ z ∈ S, G.inDegOn S z = 2 := by
        have hsum : ∑ z ∈ S, G.inDegOn S z = ∑ _z ∈ S, 2 := by
          rw [← G.sum_outDegOn_eq_sum_inDegOn S]
          exact Finset.sum_congr rfl fun z hz => hS_out z hz
        intro z hz
        by_contra hne
        have hlt1 : G.inDegOn S z < 2 := by have := hS_in_le z hz; omega
        have hlt : ∑ w ∈ S, G.inDegOn S w < ∑ _w ∈ S, 2 :=
          Finset.sum_lt_sum (fun w hw => hS_in_le w hw) ⟨z, hz, hlt1⟩
        omega
      have hS_pred : ∀ {w z : α}, z ∈ S → w ∈ U → G.adj w z → w ∈ S := by
        intro w z hzS hwU hwz
        have hsub : G.inNbrsOn S z ⊆ G.inNbrsOn U z := Finset.filter_subset_filter _ hSU
        have hcard : (G.inNbrsOn U z).card ≤ (G.inNbrsOn S z).card := by
          change G.inDegOn U z ≤ G.inDegOn S z
          rw [hS_in z hzS, (hreg z (hSU hzS)).1]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard
        exact (G.mem_inNbrsOn.mp (heq ▸ G.mem_inNbrsOn.mpr ⟨hwU, hwz⟩)).1
      have hv₀_S : v₀ ∈ S := by
        have hrx : G.Reaches x v₀ := (Finset.mem_filter.mp hxU).2
        have hstep : ∀ a, G.Reaches a v₀ → a ∈ S → v₀ ∈ S := by
          intro a hra haS
          induction hra using Relation.ReflTransGen.head_induction_on with
          | refl => exact haS
          | @head u w huw hwv ih =>
            have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩
            exact ih (Finset.mem_filter.mpr ⟨hwU,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp haS).2 ⟨hSU haS, hwU, huw⟩⟩)
        exact hstep x hrx (Finset.mem_filter.mpr ⟨hxU, Relation.ReflTransGen.refl⟩)
      have hy_S : y ∈ S := by
        have hry : G.Reaches y v₀ := (Finset.mem_filter.mp hyU).2
        induction hry using Relation.ReflTransGen.head_induction_on with
        | refl => exact hv₀_S
        | @head u w huw hwv ih =>
          have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.head huw hwv⟩
          exact hS_pred (ih (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩)) huU huw
      exact (Finset.mem_filter.mp hy_S).2
    have hcard3 : 3 ≤ U.card := by
      obtain ⟨_, b_in, hb_in, b_out, hb_out, hne, hGb_in, _, hGb_path⟩ := hHole_props hOpt₀ hv₀
      have hv₀U : v₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Relation.ReflTransGen.refl⟩
      have hbi_U : b_in ∈ U := hbasin_pred hv₀U (hGb_sub _ _ hGb_in)
      have hbo_U : b_out ∈ U := by
        have h1 : G.Reaches b_out b_in := reflTransGen_mono (fun _ _ h => hGb_sub _ _ h.2.2) hGb_path
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (Finset.mem_filter.mp hbi_U).2⟩
      have hbi_ne : b_in ≠ v₀ := fun h => (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_union_right R₀ (h ▸ hb_in))
      have hbo_ne : b_out ≠ v₀ := fun h => (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_union_right R₀ (h ▸ hb_out))
      have hsub : ({v₀, b_in, b_out} : Finset α) ⊆ U := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact hv₀U
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact hbi_U
          · rw [Finset.mem_singleton.mp hz2]; exact hbo_U
      have hc3 : ({v₀, b_in, b_out} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hbi_ne.symm, hbo_ne.symm]
      calc 3 = ({v₀, b_in, b_out} : Finset α).card := hc3.symm
        _ ≤ U.card := Finset.card_le_card hsub
    exact ⟨hreg, hstrong, hcard3⟩
  have hbasin_disj : Set.PairwiseDisjoint (↑(holes R₀ B₀) : Set α) basin := by
    intro v₀ hv₀ v₁ hv₁ hne
    change Disjoint (basin v₀) (basin v₁)
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    have hstrong0 := (hbasin_struct hv₀).2.1
    have hv₀U : v₀ ∈ basin v₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Relation.ReflTransGen.refl⟩
    have hv₀_z : G.Reaches v₀ z := reflTransGen_mono (fun _ _ h => h.2.2) (hstrong0 v₀ hv₀U z hz0)
    have hv₀_in1 : v₀ ∈ basin v₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_z.trans (Finset.mem_filter.mp hz1).2⟩
    exact hne ((hbasin_reach hv₁ v₀ hv₀_in1).1 hv₀)
  have hbasin_two_loops : ∀ v₀ ∈ holes R₀ B₀, 2 ≤ (basin v₀ ∩ G.loops).card := by
    intro v₀ hv₀
    let U := basin v₀
    obtain ⟨hreg, hstrong, hcard3⟩ := hbasin_struct hv₀
    let Hrest : Finset α := (holes R₀ B₀).erase v₀
    have hU_disj_Hrest : Disjoint U Hrest := by
      rw [Finset.disjoint_left]
      intro z hzU hzH
      exact (Finset.mem_erase.mp hzH).1 ((hbasin_reach hv₀ z hzU).1 (Finset.mem_erase.mp hzH).2)
    have hOut_exhaust : ∀ {R B : Finset α} {x : α}, x ∈ U → IsOpt R B → holes R B = insert x Hrest →
        ∃ r_out ∈ insert x R, ∃ b_out ∈ B,
          G.outNbrsOn U x = {r_out, b_out} ∧ Gb.adj x b_out ∧ r_out ≠ b_out := by
      intro R B x hxU hOpt hHoles
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      have hx_notB : x ∉ B := fun h => (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_right R h)
      obtain ⟨hRed, b_in, _, b_out, hb_out, _, hGb_in, hGb_out, hGb_path⟩ := hHole_props hOpt hxH
      have hb_out_U : b_out ∈ U := by
        have h1 : G.Reaches b_out b_in := reflTransGen_mono (fun _ _ h => hGb_sub _ _ h.2.2) hGb_path
        have h2 : G.Reaches b_out x := Relation.ReflTransGen.tail h1 (hGb_sub _ _ hGb_in)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (Finset.mem_filter.mp hxU).2⟩
      have hex_r : ∃ r_out ∈ insert x R, r_out ∈ U ∧ G.adj x r_out := by
        rcases hRed with hloop | ⟨r_in, _, r_out, hr_out, hGr_in, hGr_out, hGr_path⟩
        · exact ⟨x, Finset.mem_insert_self x R, hxU, hloop⟩
        · have h1 : G.Reaches r_out r_in := reflTransGen_mono (fun _ _ h => h.2.2) hGr_path
          have h2 : G.Reaches r_out x := Relation.ReflTransGen.tail h1 hGr_in
          exact ⟨r_out, Finset.mem_insert_of_mem hr_out,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (Finset.mem_filter.mp hxU).2⟩, hGr_out⟩
      rcases hex_r with ⟨r_out, hr_out, hr_out_U, hGr_out⟩
      have hrb_ne : r_out ≠ b_out := by
        rintro rfl
        rcases Finset.mem_insert.mp hr_out with rfl | hrR
        · exact hx_notB hb_out
        · exact Finset.disjoint_left.mp hOpt.1.1 hrR hb_out
      have hpair_sub : ({r_out, b_out} : Finset α) ⊆ G.outNbrsOn U x := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact G.mem_outNbrsOn.mpr ⟨hr_out_U, hGr_out⟩
        · rw [Finset.mem_singleton.mp hu1]; exact G.mem_outNbrsOn.mpr ⟨hb_out_U, hGb_sub _ _ hGb_out⟩
      have hcard_le : (G.outNbrsOn U x).card ≤ ({r_out, b_out} : Finset α).card := by
        rw [Finset.card_pair hrb_ne]; exact (hreg x hxU).2.le
      have heq := Finset.eq_of_subset_of_card_le hpair_sub hcard_le
      exact ⟨r_out, hr_out, b_out, hb_out, heq.symm, hGb_out, hrb_ne⟩
    have hMove_out : ∀ {R B : Finset α} {x y : α}, x ∈ U → y ∈ U → y ≠ x → G.adj x y →
        IsOpt R B → holes R B = insert x Hrest →
        let R' := if y ∈ R then insert x (R.erase y) else R
        let B' := if y ∈ R then B else insert x (B.erase y)
        IsOpt R' B' ∧ holes R' B' = insert y Hrest := by
      intro R B x y hxU hyU hyx hadj hOpt hHoles
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      have hx_notR : x ∉ R := fun h => (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_left B h)
      have hx_notB : x ∉ B := fun h => (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_right R h)
      have hy_notH : y ∉ holes R B := by
        rw [hHoles, Finset.mem_insert]
        rintro (rfl | hyHr)
        · exact hyx rfl
        · exact Finset.disjoint_left.mp hU_disj_Hrest hyU hyHr
      obtain ⟨r_out, hr_out, b_out, hb_out, hout_eq, _, _⟩ := hOut_exhaust hxU hOpt hHoles
      have hy_out : y ∈ ({r_out, b_out} : Finset α) := by
        rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hyU, hadj⟩
      have hy_RB : y ∈ R ∨ y ∈ B := by
        by_contra hnone; push Not at hnone
        exact hy_notH (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hnone.1, hnone.2]⟩)
      dsimp only
      by_cases hyR : y ∈ R
      · simp only [hyR, ↓reduceIte]
        have hy_eq_r : y = r_out := by
          rcases Finset.mem_insert.mp hy_out with h | h1
          · exact h
          · rw [Finset.mem_singleton.mp h1] at hyR
            exact False.elim (Finset.disjoint_left.mp hOpt.1.1 hyR hb_out)
        have hR'_acyc : G.IsAcyclic (insert x (R.erase y)) := by
          by_contra hnot
          rcases G.cycle_witness_of_not_isAcyclic_insert
            (G.isAcyclic_mono (Finset.erase_subset y R) hOpt.1.2.1) hnot with
            hloop | ⟨_, _, z, hz, hz_in, hxz, hz_path⟩
          · have hx_out : x ∈ ({r_out, b_out} : Finset α) := by
              rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hxU, hloop⟩
            rcases Finset.mem_insert.mp hx_out with h | h1
            · exact hyx (hy_eq_r.trans h.symm)
            · rw [Finset.mem_singleton.mp h1] at hx_notB; exact hx_notB hb_out
          · have hzU : z ∈ U := by
              have h1 : G.Reaches z x := Relation.ReflTransGen.tail
                (reflTransGen_mono (fun _ _ h => h.2.2) hz_path) hz_in
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (Finset.mem_filter.mp hxU).2⟩
            have hz_out : z ∈ ({r_out, b_out} : Finset α) := by
              rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hzU, hxz⟩
            rcases Finset.mem_insert.mp hz_out with rfl | h1
            · exact (Finset.mem_erase.mp hz).1 hy_eq_r.symm
            · rw [Finset.mem_singleton.mp h1] at hz
              exact Finset.disjoint_left.mp hOpt.1.1 (Finset.erase_subset y R hz) hb_out
        have hdisj : Disjoint (insert x (R.erase y)) B :=
          Finset.disjoint_insert_left.mpr ⟨hx_notB, hOpt.1.1.mono_left (Finset.erase_subset y R)⟩
        have hcard : (insert x (R.erase y)).card = maxR := by
          rw [Finset.card_insert_of_notMem (fun h => hx_notR (Finset.erase_subset y R h)),
            Finset.card_erase_of_mem hyR]
          have hpos : 0 < R.card := Finset.card_pos.mpr ⟨y, hyR⟩
          have := hOpt.2.1; omega
        refine ⟨⟨⟨hdisj, hR'_acyc, hOpt.1.2.2⟩, hcard, hOpt.2.2⟩, ?_⟩
        ext z
        have hmem_z : z ∈ holes R B ↔ z = x ∨ z ∈ Hrest := by rw [hHoles, Finset.mem_insert]
        simp only [holes, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_erase] at hmem_z ⊢
        by_cases hzy : z = y
        · subst hzy; have hzNotB : z ∉ B := Finset.disjoint_left.mp hOpt.1.1 hyR; simp [hyx, hzNotB]
        · by_cases hzx : z = x
          · subst hzx; simp [hzy, Finset.disjoint_left.mp hU_disj_Hrest hxU]
          · simp [hzy, hzx] at hmem_z ⊢; exact hmem_z
      · simp only [hyR, ↓reduceIte]
        have hyB : y ∈ B := hy_RB.resolve_left hyR
        have hy_eq_b : y = b_out := by
          rcases Finset.mem_insert.mp hy_out with h | h1
          · exfalso; rw [h] at hyR
            exact hyR ((Finset.mem_insert.mp hr_out).resolve_left (h ▸ hyx))
          · exact Finset.mem_singleton.mp h1
        have hB'_acyc : Gb.IsAcyclic (insert x (B.erase y)) := by
          by_contra hnot
          obtain ⟨_, _, z, hz, _, hGb_in, hGb_out, hGb_path⟩ :=
            hGb_cycle_witness (hOpt.1.2.2.mono (Finset.erase_subset y B)) hnot
          have hzU : z ∈ U := by
            have h1 : G.Reaches z x := Relation.ReflTransGen.tail
              (reflTransGen_mono (fun _ _ h => hGb_sub _ _ h.2.2) hGb_path) (hGb_sub _ _ hGb_in)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (Finset.mem_filter.mp hxU).2⟩
          have hz_out : z ∈ ({r_out, b_out} : Finset α) := by
            rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hzU, hGb_sub _ _ hGb_out⟩
          rcases Finset.mem_insert.mp hz_out with rfl | h1
          · rcases Finset.mem_insert.mp hr_out with rfl | hrR
            · exact hx_notB (Finset.erase_subset y B hz)
            · exact Finset.disjoint_left.mp hOpt.1.1 hrR (Finset.erase_subset y B hz)
          · rw [Finset.mem_singleton.mp h1, ← hy_eq_b] at hz
            exact (Finset.mem_erase.mp hz).1 rfl
        have hdisj : Disjoint R (insert x (B.erase y)) :=
          Finset.disjoint_insert_right.mpr ⟨hx_notR, hOpt.1.1.mono_right (Finset.erase_subset y B)⟩
        have hcard : (insert x (B.erase y)).card = maxB := by
          rw [Finset.card_insert_of_notMem (fun h => hx_notB (Finset.erase_subset y B h)),
            Finset.card_erase_of_mem hyB]
          have hpos : 0 < B.card := Finset.card_pos.mpr ⟨y, hyB⟩
          have := hOpt.2.2; omega
        refine ⟨⟨⟨hdisj, hOpt.1.2.1, hB'_acyc⟩, hOpt.2.1, hcard⟩, ?_⟩
        ext z
        have hmem_z : z ∈ holes R B ↔ z = x ∨ z ∈ Hrest := by rw [hHoles, Finset.mem_insert]
        simp only [holes, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_erase] at hmem_z ⊢
        by_cases hzy : z = y
        · subst hzy; simp [hyx, hyR]
        · by_cases hzx : z = x
          · subst hzx; simp [hzy, Finset.disjoint_left.mp hU_disj_Hrest hxU]
          · simp [hzy, hzx] at hmem_z ⊢; exact hmem_z
    -- Bundle basin optimal states into `State` and call `noncut_has_loop_in_basin`!
    let State := {p : Finset α × Finset α × α // IsOpt p.1 p.2.1 ∧ holes p.1 p.2.1 = insert p.2.2 Hrest}
    let colOf : State → α → Fin 2 := fun st z => if z ∈ st.1.1 then 0 else 1
    let holeOf : State → α := fun st => st.1.2.2
    have hMove_st : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → G.undirSimple (holeOf st) y →
        ∃ st' : State, holeOf st' = y ∧
          ∀ z ∈ U.erase y, colOf st' z = if z = holeOf st then colOf st y else colOf st z := by
      intro ⟨⟨R, B, x⟩, hOpt, hHoles⟩ y hxU hyU hxy
      let R' : Finset α := if y ∈ R then insert x (R.erase y) else R
      let B' : Finset α := if y ∈ R then B else insert x (B.erase y)
      have hstep : IsOpt R' B' ∧ holes R' B' = insert y Hrest := by
        rcases hxy.2 with hfwd | hbwd
        · exact hMove_out hxU hyU hxy.1.symm hfwd hOpt hHoles
        · have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
          have h := hMove_in hOpt hxH hxy.1.symm hbwd
          have hH_er : insert y ((holes R B).erase x) = insert y Hrest := by
            rw [hHoles, Finset.erase_insert (Finset.disjoint_left.mp hU_disj_Hrest hxU)]
          exact ⟨h.2.1, h.2.2.trans hH_er⟩
      refine ⟨⟨(R', B', y), hstep⟩, rfl, fun z hz => ?_⟩
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hx_notR : x ∉ R := fun h => by
        have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
        exact (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_left B h)
      dsimp only [colOf, holeOf, R']
      by_cases hzx : z = x
      · subst hzx
        by_cases hyR : y ∈ R
        · simp [hyR]
        · simp [hyR, hx_notR]
      · by_cases hyR : y ∈ R
        · simp [hyR, hzx, hzy]
        · simp [hyR, hzx]
    have hRule_nb : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → y ≠ holeOf st →
        ((G.adj y (holeOf st) ∧ ¬ Gb.adj y (holeOf st)) ∨
         (G.adj (holeOf st) y ∧ ¬ Gb.adj (holeOf st) y)) → colOf st y = 0 := by
      intro ⟨⟨R, B, x⟩, hOpt, hHoles⟩ y hxU hyU hyx hnb
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      dsimp only [colOf, holeOf] at hnb hyx ⊢
      rcases hnb with ⟨hyxG, hyxNotB⟩ | ⟨hxyG, hxyNotB⟩
      · obtain ⟨_, r_in, hr_in, b_in, _, hin_eq, hGb_in, _⟩ := hHole_in hOpt hxH
        have hy_in : y ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ y, hyxG⟩
        rcases Finset.mem_insert.mp hy_in with rfl | h1
        · simp [(Finset.mem_insert.mp hr_in).resolve_left hyx]
        · rw [Finset.mem_singleton.mp h1] at hyxNotB; exact False.elim (hyxNotB hGb_in)
      · obtain ⟨r_out, hr_out, b_out, _, hout_eq, hGb_out, _⟩ := hOut_exhaust hxU hOpt hHoles
        have hy_out : y ∈ ({r_out, b_out} : Finset α) := by
          rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hyU, hxyG⟩
        rcases Finset.mem_insert.mp hy_out with rfl | h1
        · simp [(Finset.mem_insert.mp hr_out).resolve_left hyx]
        · rw [Finset.mem_singleton.mp h1] at hxyNotB; exact False.elim (hxyNotB hGb_out)
    have hRule_lp : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → y ≠ holeOf st →
        G.adj (holeOf st) (holeOf st) → (G.adj y (holeOf st) ∨ G.adj (holeOf st) y) → colOf st y = 1 := by
      intro ⟨⟨R, B, x⟩, hOpt, hHoles⟩ y hxU hyU hyx hloop hadj
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      have hx_notB : x ∉ B := fun h => (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_right R h)
      dsimp only [colOf, holeOf] at hyx hloop hadj ⊢
      rcases hadj with hyxG | hxyG
      · obtain ⟨_, r_in, _, b_in, hb_in, hin_eq, _, _⟩ := hHole_in hOpt hxH
        have hx_in : x ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ x, hloop⟩
        have hrx : x = r_in := (Finset.mem_insert.mp hx_in).resolve_right fun h1 =>
          hx_notB (Finset.mem_singleton.mp h1 ▸ hb_in)
        have hy_in : y ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ y, hyxG⟩
        rcases Finset.mem_insert.mp hy_in with rfl | h1
        · exact False.elim (hyx hrx.symm)
        · simp [Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp h1 ▸ hb_in)]
      · obtain ⟨r_out, _, b_out, hb_out, hout_eq, _, _⟩ := hOut_exhaust hxU hOpt hHoles
        have hx_out : x ∈ ({r_out, b_out} : Finset α) := by
          rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hxU, hloop⟩
        have hrx : x = r_out := (Finset.mem_insert.mp hx_out).resolve_right fun h1 =>
          hx_notB (Finset.mem_singleton.mp h1 ▸ hb_out)
        have hy_out : y ∈ ({r_out, b_out} : Finset α) := by
          rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hyU, hxyG⟩
        rcases Finset.mem_insert.mp hy_out with rfl | h1
        · exact False.elim (hyx hrx.symm)
        · simp [Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp h1 ▸ hb_out)]
    have hRule_df : ∀ (st : State) (y₁ y₂ : α), holeOf st ∈ U → y₁ ∈ U → y₂ ∈ U →
        y₁ ≠ holeOf st → y₂ ≠ holeOf st → y₁ ≠ y₂ →
        ((G.adj y₁ (holeOf st) ∧ G.adj y₂ (holeOf st)) ∨
         (G.adj (holeOf st) y₁ ∧ G.adj (holeOf st) y₂)) → colOf st y₁ ≠ colOf st y₂ := by
      intro ⟨⟨R, B, x⟩, hOpt, hHoles⟩ y₁ y₂ hxU hy₁U hy₂U hy₁x hy₂x h12 hside
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      dsimp only [colOf, holeOf] at hy₁x hy₂x hside ⊢
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨_, r_in, hr_in, b_in, hb_in, hin_eq, _, _⟩ := hHole_in hOpt hxH
        have hy1 : y₁ ∈ ({r_in, b_in} : Finset α) := by rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, h1⟩
        have hy2 : y₂ ∈ ({r_in, b_in} : Finset α) := by rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, h2⟩
        rcases Finset.mem_insert.mp hy1 with rfl | hy1' <;> rcases Finset.mem_insert.mp hy2 with rfl | hy2'
        · exact False.elim (h12 rfl)
        · simp [(Finset.mem_insert.mp hr_in).resolve_left hy₁x,
            Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp hy2' ▸ hb_in)]
        · simp [(Finset.mem_insert.mp hr_in).resolve_left hy₂x,
            Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp hy1' ▸ hb_in)]
        · exact False.elim (h12 ((Finset.mem_singleton.mp hy1').trans (Finset.mem_singleton.mp hy2').symm))
      · obtain ⟨r_out, hr_out, b_out, hb_out, hout_eq, _, _⟩ := hOut_exhaust hxU hOpt hHoles
        have hy1 : y₁ ∈ ({r_out, b_out} : Finset α) := by rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hy₁U, h1⟩
        have hy2 : y₂ ∈ ({r_out, b_out} : Finset α) := by rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hy₂U, h2⟩
        rcases Finset.mem_insert.mp hy1 with rfl | hy1' <;> rcases Finset.mem_insert.mp hy2 with rfl | hy2'
        · exact False.elim (h12 rfl)
        · simp [(Finset.mem_insert.mp hr_out).resolve_left hy₁x,
            Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp hy2' ▸ hb_out)]
        · simp [(Finset.mem_insert.mp hr_out).resolve_left hy₂x,
            Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp hy1' ▸ hb_out)]
        · exact False.elim (h12 ((Finset.mem_singleton.mp hy1').trans (Finset.mem_singleton.mp hy2').symm))
    have hU_conn : ∀ u ∈ U, ∀ w ∈ U, G.undirReach U u w := by
      intro u hu w hw
      have hdir := hstrong u hu w hw
      induction hdir with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        by_cases hEq : b = c
        · subst hEq; exact ih hbc.1
        · exact Relation.ReflTransGen.tail (ih hbc.1) ⟨hbc.1, hbc.2.1, hEq, Or.inl hbc.2.2⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, h12, hnc1, hnc2⟩ :=
      G.exists_two_noncut_vertices U (by dsimp only [U]; omega) hU_conn
    obtain ⟨_, R₁, B₁, hOpt₁, hH₁⟩ := hbasin_reach hv₀ x₁ hx₁
    obtain ⟨_, R₂, B₂, hOpt₂, hH₂⟩ := hbasin_reach hv₀ x₂ hx₂
    have hl1 : G.adj x₁ x₁ := noncut_has_loop_in_basin G Gb hGb_ori U hreg State colOf holeOf
      hMove_st hRule_nb hRule_lp hRule_df hx₁ ⟨(R₁, B₁, x₁), hOpt₁, hH₁⟩ rfl hnc1
    have hl2 : G.adj x₂ x₂ := noncut_has_loop_in_basin G Gb hGb_ori U hreg State colOf holeOf
      hMove_st hRule_nb hRule_lp hRule_df hx₂ ⟨(R₂, B₂, x₂), hOpt₂, hH₂⟩ rfl hnc2
    have hsub : ({x₁, x₂} : Finset α) ⊆ U ∩ G.loops := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact Finset.mem_inter.mpr ⟨hx₁, G.mem_loops.mpr hl1⟩
      · rw [Finset.mem_singleton.mp hz1]; exact Finset.mem_inter.mpr ⟨hx₂, G.mem_loops.mpr hl2⟩
    calc 2 = ({x₁, x₂} : Finset α).card := (Finset.card_pair h12).symm
      _ ≤ (U ∩ G.loops).card := Finset.card_le_card hsub
  refine ⟨R₀, B₀, hOpt₀.1.1, hOpt₀.1.2.1, hOpt₀.1.2.2, fun R' hR' => hOpt₀.2.1 ▸ hmaxR R' hR', ?_⟩
  have hdisj_loops : Set.PairwiseDisjoint (↑(holes R₀ B₀) : Set α) (fun v₀ => basin v₀ ∩ G.loops) :=
    fun a ha b hb hne => (hbasin_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
  calc 2 * (holes R₀ B₀).card
      = ∑ _v₀ ∈ holes R₀ B₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v₀ ∈ holes R₀ B₀, (basin v₀ ∩ G.loops).card := Finset.sum_le_sum hbasin_two_loops
    _ = ((holes R₀ B₀).biUnion (fun v₀ => basin v₀ ∩ G.loops)).card :=
        (Finset.card_biUnion hdisj_loops).symm
    _ ≤ G.loops.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)

end TwoColorLoops

/-! ## Section 3: The Indegree-Five Theorem (`Δ⁻(D) ≤ 5 ⇒ 2 * q₂(D) ≤ n`, `Astra #116 §3`) -/

section IndegreeFiveTheorem

variable {V : Type*} [Fintype V]

/-- Helper: every element under a finite permutation has a positive period. -/
private lemma perm_exists_period {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    ∃ p > 0, (σ^[p]) a = a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ^[n]) a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply σ.injective.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply σ.injective.iterate j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
    exact heq

/-- Helper: finite permutation reachability is symmetric and backward-reachable. -/
private lemma perm_iter_symm {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) (k : ℕ) :
    ∃ m : ℕ, (σ^[m]) ((σ^[k]) a) = a ∧ (σ.symm^[m]) a = (σ^[k]) a := by
  obtain ⟨p, hp, hpa⟩ := perm_exists_period σ a
  have hmul_p : ∀ q : ℕ, (σ^[q * p]) a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
  have hkq : k ≤ (k + 1) * p := by
    calc k ≤ k + 1 := Nat.le_succ k
      _ = (k + 1) * 1 := (mul_one _).symm
      _ ≤ (k + 1) * p := Nat.mul_le_mul_left (k + 1) hp
  let m := (k + 1) * p - k
  have hfwd : (σ^[m]) ((σ^[k]) a) = a := by
    rw [← Function.iterate_add_apply, show m + k = (k + 1) * p by omega, hmul_p (k + 1)]
  have hcomp : ∀ (n : ℕ) (x : β), (σ^[n]) ((σ.symm^[n]) x) = x := by
    intro n x
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  have hbwd : (σ.symm^[m]) a = (σ^[k]) a := by
    apply σ.injective.iterate m
    rw [hcomp m a, hfwd]
  exact ⟨m, hfwd, hbwd⟩

/-- Helper: `TransGen` followed by `ReflTransGen` stays `TransGen`. -/
private lemma transGen_of_trans_reflTrans {β : Type*} {r : β → β → Prop} {a b c : β}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

omit [Fintype V] in
/-- Helper: union of two `H`-acyclic sets with zero arcs from the second into the first is `H`-acyclic. -/
private lemma isAcyclic_union_of_no_back_arcs (H : HoleRotation.Digraph V) {A B : Finset V}
    (hA : H.IsAcyclic A) (hB : H.IsAcyclic B)
    (hno : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) : H.IsAcyclic (A ∪ B) := by
  intro v hv
  obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
  by_cases hhasB : ∃ i < k, f i ∈ B
  · rcases hhasB with ⟨i₀, hi₀, hfi₀B⟩
    have hstay : ∀ t : ℕ, f ((i₀ + t) % k) ∈ B := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt hi₀] using hfi₀B
      | succ t ih =>
        have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
        have hs := hstep ((i₀ + t) % k) hlt
        have hnext_mem : f ((i₀ + (t + 1)) % k) ∈ A ∪ B ∧ H.adj (f ((i₀ + t) % k)) (f ((i₀ + (t + 1)) % k)) := by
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
/-- Helper: contraction of `W` onto `V₂` + two-color hole rotation giving the maximum-cardinality
`H`-acyclic target `K' = R ∪ W ∪ V₄ ⊆ H' = V₂ ∪ W ∪ V₄` and blue set `B ⊆ V₂` with
`4 * |V₂ \ (R ∪ B)| ≤ |W|`. -/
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
      have hsub : ({u₁, u₂} : Finset V) ⊆ H.inNbrsOn Hv w' := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₁, h1⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₂, h2⟩
      calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn Hv w' := Finset.card_le_card hsub
    have := hW_in w' hw; omega
  let WReachFrom (u : V) (x : V) : Prop :=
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
      | @tail a b hra hab ih =>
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
  have hGb_sub : ∀ u v : α, Gb.adj u v → G.adj u v := fun _ _ h => Or.inl h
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
      have hadj : G.adj u v := (G.mem_inNbrsOn.mp hu).2
      rcases hadj with hdir | ⟨x, hxW, hxv, hreach⟩
      · refine Finset.mem_image.mpr ⟨u.1, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_left W u.2), hdir⟩, ?_⟩
        simp [psi, u.2]
      · refine Finset.mem_image.mpr ⟨x, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hxW), hxv⟩, ?_⟩
        have hxNot2 : x ∉ V₂ := Finset.disjoint_right.mp hdisj_V₂W hxW
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [psi, hxNot2, ↓reduceDIte, hex]
        congr 1
        exact Subtype.ext (hWReach_uniq hex.choose_spec hreach)
    have hcard_some : ((G.inNbrsOn Finset.univ v).image (some : α → Option α)).card = G.inDeg v :=
      Finset.card_image_of_injective _ (Option.some_injective α)
    calc G.inDeg v
        = ((G.inNbrsOn Finset.univ v).image (some : α → Option α)).card := hcard_some.symm
      _ ≤ ((H.inNbrsOn H' v.1).image psi).card := Finset.card_le_card hsub
      _ ≤ (H.inNbrsOn H' v.1).card := Finset.card_image_le
      _ ≤ H.inDegOn Hv v.1 := Finset.card_le_card (Finset.filter_subset_filter _ hH'_sub_Hv)
      _ ≤ 2 := hV₂_in v.1 v.2
  have hG_loops_le : 2 * G.loops.card ≤ W.card := by
    let fib (v : α) : Finset V := W.filter (fun x => WReachFrom v.1 x)
    have hdisj : Set.PairwiseDisjoint (↑G.loops : Set α) fib := by
      intro v₁ _ v₂ _ hne
      change Disjoint (fib v₁) (fib v₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne (Subtype.ext (hWReach_uniq (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2))
    have hge2 : ∀ v ∈ G.loops, 2 ≤ (fib v).card := by
      intro v hv
      have hloop : G.adj v v := G.mem_loops.mp hv
      rcases hloop with hself | ⟨x₁, hx₁W, hx₁v, hreach⟩
      · exact False.elim (H.loopless v.1 hself)
      · rcases hreach with ⟨hv2, _, x₀, hx₀W, hvx₀, hpath⟩
        have hne01 : x₀ ≠ x₁ := by rintro rfl; exact hH_ori v.1 x₀ hvx₀ hx₁v
        have hx₀_fib : x₀ ∈ fib v :=
          Finset.mem_filter.mpr ⟨hx₀W, hv2, hx₀W, x₀, hx₀W, hvx₀, Relation.ReflTransGen.refl⟩
        have hx₁_fib : x₁ ∈ fib v :=
          Finset.mem_filter.mpr ⟨hx₁W, hv2, hx₁W, x₀, hx₀W, hvx₀, hpath⟩
        have hsub : ({x₀, x₁} : Finset V) ⊆ fib v := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact hx₀_fib
          · rw [Finset.mem_singleton.mp hz1]; exact hx₁_fib
        calc 2 = ({x₀, x₁} : Finset V).card := (Finset.card_pair hne01).symm
          _ ≤ (fib v).card := Finset.card_le_card hsub
    calc 2 * G.loops.card
        = ∑ _v ∈ G.loops, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ G.loops, (fib v).card := Finset.sum_le_sum hge2
      _ = (G.loops.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ W)
  obtain ⟨Rα, Bα, _, hRα_acyc, hBα_acyc, hRα_max, h2h_le⟩ :=
    two_color_hole_rotation_loops G Gb hGb_ori hGb_sub hG_inDeg
  let R : Finset V := Rα.image Subtype.val
  let B : Finset V := Bα.image Subtype.val
  have hR_sub_V₂ : R ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_sub_V₂ : B ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hR_card : R.card = Rα.card := Finset.card_image_of_injective Rα Subtype.val_injective
  have hmem_Rα : ∀ {a : V} (ha : a ∈ V₂), a ∈ R → (⟨a, ha⟩ : α) ∈ Rα := by
    intro a ha haR
    rcases Finset.mem_image.mp haR with ⟨u, hu, heq⟩
    have : u = ⟨a, ha⟩ := Subtype.ext heq
    exact this ▸ hu
  have hmem_Bα : ∀ {a : V} (ha : a ∈ V₂), a ∈ B → (⟨a, ha⟩ : α) ∈ Bα := by
    intro a ha haB
    rcases Finset.mem_image.mp haB with ⟨u, hu, heq⟩
    have : u = ⟨a, ha⟩ := Subtype.ext heq
    exact this ▸ hu
  have hB_acyc : H.IsAcyclic B := by
    intro v hv
    have hvB : v ∈ B := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hlift : ∀ {a b}, Relation.TransGen (H.stepIn B) a b →
        ∀ (ha : a ∈ V₂) (hb : b ∈ V₂), Relation.TransGen (Gb.stepIn Bα) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | single hxy =>
        intro ha hb
        exact Relation.TransGen.single ⟨hmem_Bα ha hxy.1, hmem_Bα hb hxy.2.1, hxy.2.2⟩
      | @tail y z _ hyz ih =>
        intro ha hb
        have hy2 : y ∈ V₂ := hB_sub_V₂ hyz.1
        exact Relation.TransGen.tail (ih ha hy2) ⟨hmem_Bα hy2 hyz.1, hmem_Bα hb hyz.2.1, hyz.2.2⟩
    exact hBα_acyc ⟨v, hB_sub_V₂ hvB⟩ (hlift hv (hB_sub_V₂ hvB) (hB_sub_V₂ hvB))
  let K' : Finset V := R ∪ W ∪ V₄
  have hK'_acyc : H.IsAcyclic K' := by
    have hRW_acyc : H.IsAcyclic (R ∪ W) := by
      intro v hv
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
      have hex_R : ∃ i < k, f i ∈ R := by
        by_contra hnone; push Not at hnone
        apply hW_acyc v
        rw [HoleRotation.Digraph.transGen_iff_exists_walk]
        refine ⟨k, f, hk, hf0, hfk, fun i hi => ?_⟩
        have h1 := (Finset.mem_union.mp (hstep i hi).1).resolve_left (hnone i hi)
        have h2 := (Finset.mem_union.mp (hstep i hi).2.1).resolve_left (by
          by_cases hlt : i + 1 < k
          · exact hnone (i + 1) hlt
          · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hnone 0 hk)
        exact ⟨h1, h2, (hstep i hi).2.2⟩
      rcases hex_R with ⟨i₀, hi₀, hfi₀⟩
      let fp : ℕ → V := fun t => f ((i₀ + t) % k)
      have hfp_step : ∀ t, H.stepIn (R ∪ W) (fp t) (fp (t + 1)) := by
        intro t
        have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
        have hs := hstep ((i₀ + t) % k) hlt
        by_cases hlast : (i₀ + t) % k + 1 < k
        · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
            rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
            conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
            rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
          simpa only [fp, hmod] using hs
        · have hlast' : (i₀ + t) % k + 1 = k := by omega
          have hmod : (i₀ + (t + 1)) % k = 0 := by
            have hdm := Nat.div_add_mod (i₀ + t) k
            have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
            rw [hmul, Nat.mul_mod_right]
          rw [hlast', hfk, ← hf0] at hs
          simpa only [fp, hmod] using hs
      have hfp0 : fp 0 ∈ R := by simpa [fp, Nat.mod_eq_of_lt hi₀] using hfi₀
      have hfpk : fp k = fp 0 := by simp [fp, Nat.add_mod_right]
      have hproj : ∀ (d a : ℕ), 0 < d → fp a ∈ R → fp (a + d) ∈ R →
          ∀ (ha : fp a ∈ V₂) (hb : fp (a + d) ∈ V₂),
            Relation.TransGen (G.stepIn Rα) ⟨fp a, ha⟩ ⟨fp (a + d), hb⟩ := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro a hd hfa hfb ha hb
          by_cases hmid : ∃ m, 0 < m ∧ m < d ∧ fp (a + m) ∈ R
          · rcases hmid with ⟨m, hm0, hmd, hfm⟩
            have h1 := ih m hmd a hm0 hfa hfm ha (hR_sub_V₂ hfm)
            have heq_idx : a + m + (d - m) = a + d := by omega
            have h2 := ih (d - m) (by omega) (a + m) (by omega) hfm
              (heq_idx ▸ hfb) (hR_sub_V₂ hfm) (heq_idx ▸ hb)
            have h2_eq : (⟨fp (a + m + (d - m)), heq_idx ▸ hb⟩ : α) = ⟨fp (a + d), hb⟩ :=
              Subtype.ext (congrArg fp heq_idx)
            exact h1.trans (h2_eq ▸ h2)
          · push Not at hmid
            refine Relation.TransGen.single ⟨hmem_Rα ha hfa, hmem_Rα hb hfb, ?_⟩
            by_cases hd1 : d = 1
            · subst hd1; exact Or.inl (hfp_step a).2.2
            · right
              have hW_int : ∀ m, 0 < m → m < d → fp (a + m) ∈ W := fun m hm0 hmd =>
                (Finset.mem_union.mp (hfp_step (a + m)).1).resolve_left (hmid m hm0 hmd)
              have hpath : ∀ m, 1 ≤ m → m < d → Relation.ReflTransGen (H.stepIn W) (fp (a + 1)) (fp (a + m)) := by
                intro m hm1 hmd
                induction m with
                | zero => omega
                | succ m ihm =>
                  by_cases hm0 : m = 0
                  · subst hm0; exact Relation.ReflTransGen.refl
                  · exact Relation.ReflTransGen.tail (ihm (by omega) (by omega))
                      ⟨hW_int m (by omega) (by omega), hW_int (m + 1) (by omega) hmd,
                        by simpa [Nat.add_assoc] using (hfp_step (a + m)).2.2⟩
              refine ⟨fp (a + (d - 1)), hW_int (d - 1) (by omega) (by omega),
                by simpa [show a + (d - 1) + 1 = a + d by omega] using (hfp_step (a + (d - 1))).2.2,
                ha, hW_int (d - 1) (by omega) (by omega), fp (a + 1), hW_int 1 (by omega) (by omega),
                (hfp_step a).2.2, hpath (d - 1) (by omega) (by omega)⟩
      have hfpk_R : fp (0 + k) ∈ R := by simpa [hfpk] using hfp0
      have hcyc_Rα := hproj k 0 hk hfp0 hfpk_R (hR_sub_V₂ hfp0) (hR_sub_V₂ hfpk_R)
      have hsub_eq : (⟨fp (0 + k), hR_sub_V₂ hfpk_R⟩ : α) = ⟨fp 0, hR_sub_V₂ hfp0⟩ :=
        Subtype.ext (by simpa using hfpk)
      exact hRα_acyc ⟨fp 0, hR_sub_V₂ hfp0⟩ (hsub_eq ▸ hcyc_Rα)
    have hV₄_acyc : H.IsAcyclic V₄ := H.isAcyclic_of_isIndep fun u hu v hv hadj => by
      have h0 := hV₄_in v hv
      have hpos : 0 < H.inDegOn Hv v := Finset.card_pos.mpr ⟨u, H.mem_inNbrsOn.mpr ⟨hV₄_sub hu, hadj⟩⟩
      omega
    have hcomm : K' = V₄ ∪ (R ∪ W) := Finset.union_comm _ _
    rw [hcomm]
    refine isAcyclic_union_of_no_back_arcs H hV₄_acyc hRW_acyc fun b hb a ha hadj => ?_
    have hbHv : b ∈ Hv := by
      rcases Finset.mem_union.mp hb with hbR | hbW
      · exact hV₂_sub (hR_sub_V₂ hbR)
      · exact hW_sub hbW
    have h0 := hV₄_in a ha
    have hpos : 0 < H.inDegOn Hv a := Finset.card_pos.mpr ⟨b, H.mem_inNbrsOn.mpr ⟨hbHv, hadj⟩⟩
    omega
  have hK'_max : ∀ S : Finset V, S ⊆ H' → H.IsAcyclic S → S.card ≤ K'.card := by
    intro S hSH' hS_acyc
    let Wmiss : Finset V := W \ S
    let Del : Finset α := Finset.univ.filter (fun u : α => ∃ x ∈ Wmiss, WReachFrom u.1 x)
    have hDel_le : Del.card ≤ Wmiss.card := by
      let f : V → Option α := fun x =>
        if hex : ∃ u : α, WReachFrom u.1 x then some hex.choose else none
      have hsub : Del.image (some : α → Option α) ⊆ Wmiss.image f := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨u, hu, rfl⟩
        rcases (Finset.mem_filter.mp hu).2 with ⟨x, hxW, hreach⟩
        refine Finset.mem_image.mpr ⟨x, hxW, ?_⟩
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [f, hex, ↓reduceDIte]
        congr 1; exact Subtype.ext (hWReach_uniq hex.choose_spec hreach)
      rw [← Finset.card_image_of_injective Del (Option.some_injective α)]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    let RS : Finset α := Finset.univ.filter (fun u : α => u.1 ∈ S ∧ u ∉ Del)
    have hRS_acyc : G.IsAcyclic RS := by
      intro u hu
      have hlift_step : ∀ {a b : α}, G.stepIn RS a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab
        have haS : a.1 ∈ S := (Finset.mem_filter.mp hab.1).2.1
        have haNotDel : a ∉ Del := (Finset.mem_filter.mp hab.1).2.2
        have hbS : b.1 ∈ S := (Finset.mem_filter.mp hab.2.1).2.1
        rcases hab.2.2 with hdir | ⟨x, hxW, hxb, hreach⟩
        · exact Relation.TransGen.single ⟨haS, hbS, hdir⟩
        · rcases hreach with ⟨ha2, _, x₀, hx₀W, hax₀, hpath⟩
          have hinS : ∀ z ∈ W, Relation.ReflTransGen (H.stepIn W) x₀ z → z ∈ S := by
            intro z hzW hrz
            by_contra hzNotS
            exact haNotDel (Finset.mem_filter.mpr ⟨Finset.mem_univ a, z,
              Finset.mem_sdiff.mpr ⟨hzW, hzNotS⟩, ha2, hzW, x₀, hx₀W, hax₀, hrz⟩)
          have hlift_path : ∀ z, Relation.ReflTransGen (H.stepIn W) x₀ z →
              Relation.ReflTransGen (H.stepIn S) x₀ z := by
            intro z hrz
            induction hrz with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q hrp hpq ih =>
              exact Relation.ReflTransGen.tail ih
                ⟨hinS p hpq.1 hrp, hinS q hpq.2.1 (Relation.ReflTransGen.tail hrp hpq), hpq.2.2⟩
          have h1 : Relation.TransGen (H.stepIn S) a.1 x₀ :=
            Relation.TransGen.single ⟨haS, hinS x₀ hx₀W Relation.ReflTransGen.refl, hax₀⟩
          have h2 : Relation.TransGen (H.stepIn S) a.1 x :=
            transGen_of_trans_reflTrans h1 (hlift_path x hpath)
          exact Relation.TransGen.tail h2 ⟨hinS x hxW hpath, hbS, hxb⟩
      have hlift : ∀ {a b : α}, Relation.TransGen (G.stepIn RS) a b →
          Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab
        induction hab with
        | single h => exact hlift_step h
        | tail _ hbc ih => exact ih.trans (hlift_step hbc)
      exact hS_acyc u.1 (hlift hu)
    have hRS_le_R : RS.card ≤ Rα.card := hRα_max RS hRS_acyc
    have hK'_card : K'.card = Rα.card + W.card + V₄.card := by
      have hdisj_RW : Disjoint R W := hdisj_V₂W.mono_left hR_sub_V₂
      have hdisj_RW_V₄ : Disjoint (R ∪ W) V₄ := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono_left hR_sub_V₂, hdisj_WV₄⟩
      rw [Finset.card_union_of_disjoint hdisj_RW_V₄, Finset.card_union_of_disjoint hdisj_RW, hR_card]
    have hS_V₂_le : (S ∩ V₂).card ≤ RS.card + Del.card := by
      have hsub : S ∩ V₂ ⊆ (RS ∪ Del).image Subtype.val := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzS, hz2⟩
        by_cases hD : (⟨z, hz2⟩ : α) ∈ Del
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_right RS hD, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_left Del
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hD⟩), rfl⟩
      calc (S ∩ V₂).card
          ≤ ((RS ∪ Del).image Subtype.val).card := Finset.card_le_card hsub
        _ ≤ (RS ∪ Del).card := Finset.card_image_le
        _ ≤ RS.card + Del.card := Finset.card_union_le RS Del
    have hS_split : S.card = (S ∩ V₂).card + (S ∩ W).card + (S ∩ V₄).card := by
      have hEq : S = (S ∩ V₂) ∪ (S ∩ W) ∪ (S ∩ V₄) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hzS
          rcases Finset.mem_union.mp (hSH' hzS) with h1 | h4
          · rcases Finset.mem_union.mp h1 with h2 | hW
            · exact Or.inl (Or.inl ⟨hzS, h2⟩)
            · exact Or.inl (Or.inr ⟨hzS, hW⟩)
          · exact Or.inr ⟨hzS, h4⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint (S ∩ V₂) (S ∩ W) := hdisj_V₂W.mono Finset.inter_subset_right Finset.inter_subset_right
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
    have hsub : V₂ \ (R ∪ B) ⊆ (Finset.univ \ (Rα ∪ Bα)).image Subtype.val := by
      intro v hv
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

/-- **CROWN JEWEL #1 (`Astra #116 §3`, `HoleRotation` form):**
Every finite loopless sink-free digraph `D` (digons allowed, unbounded `Δ⁺`!) with `Δ⁻(D) ≤ 5`
admits a classical 2-step quasi-kernel `Q` of size `2 * |Q| ≤ |V|`. -/
theorem deltaIn_le_five_es_qk_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 5) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
  obtain ⟨Q, hQ, hQ_min⟩ := exists_min_qk D
  obtain ⟨P, w, _, _, _, hEq1, hDegBound, hPrune⟩ :=
    min_qk_pruning_engine D (d := 5) hsf hΔ hQ hQ_min
  let A : Finset V := D.inNbrsSet Q
  let F : Finset V := Finset.univ \ D.closedIn Q
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let y : ℕ := Z.card + (A.card - P.card)
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  let H : HoleRotation.Digraph V := D.asym
  have hH_ori : H.IsOriented := D.asym_isOriented
  let Hv : Finset V := F.filter (fun v => 2 ≤ w v)
  let V₂ : Finset V := F.filter (fun v => w v = 2)
  let V₃ : Finset V := F.filter (fun v => w v = 3)
  let V₄ : Finset V := F.filter (fun v => w v = 4)
  have hHv_part : Hv = V₂ ∪ V₃ ∪ V₄ := by
    ext v
    simp only [Hv, V₂, V₃, V₄, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvF, hw2⟩
      have hdeg := hDegBound v hvF hw2
      have hcases : w v = 2 ∨ w v = 3 ∨ w v = 4 := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hvF, h⟩)
      · exact Or.inl (Or.inr ⟨hvF, h⟩)
      · exact Or.inr ⟨hvF, h⟩
    · rintro ((⟨hvF, h⟩ | ⟨hvF, h⟩) | ⟨hvF, h⟩) <;> exact ⟨hvF, by omega⟩
  have hHin_le : ∀ v ∈ Hv, H.inDegOn Hv v + w v ≤ 4 := by
    intro v hv
    have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
    have hw2 : 2 ≤ w v := (Finset.mem_filter.mp hv).2
    have h1 : H.inDegOn Hv v ≤ D.inDegOn F v := by
      unfold HoleRotation.Digraph.inDegOn
      refine Finset.card_le_card fun u hu => ?_
      rcases H.mem_inNbrsOn.mp hu with ⟨huHv, huv⟩
      exact D.mem_inNbrsOn.mpr ⟨(Finset.mem_filter.mp huHv).1, huv.1⟩
    have h2 : D.inDegOn F v + w v + 1 ≤ 5 := hDegBound v hvF hw2
    omega
  have hV₂_in : ∀ v ∈ V₂, H.inDegOn Hv v ≤ 2 := fun v hv => by
    have hvHv : v ∈ Hv := by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ hv)
    have := hHin_le v hvHv; have := (Finset.mem_filter.mp hv).2; omega
  have hV₃_in : ∀ v ∈ V₃, H.inDegOn Hv v ≤ 1 := fun v hv => by
    have hvHv : v ∈ Hv := by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hv)
    have := hHin_le v hvHv; have := (Finset.mem_filter.mp hv).2; omega
  have hV₄_in : ∀ v ∈ V₄, H.inDegOn Hv v = 0 := fun v hv => by
    have hvHv : v ∈ Hv := by rw [hHv_part]; exact Finset.mem_union_right _ hv
    have := hHin_le v hvHv; have := (Finset.mem_filter.mp hv).2; omega
  -- Step 1: Extract pure `V₃` cycles (`Cyc`) and decompose them into disjoint orbits of length `≥ 3`.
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
      cases hcyc with
      | single h => exact ⟨v, hvV₃, h.2.2⟩
      | tail _ h => exact ⟨_, h.1, h.2.2⟩
    rcases hex_u with ⟨u, huV₃, huv⟩
    have huHv : u ∈ Hv := by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ huV₃)
    refine ⟨u, ⟨huHv, huv⟩, fun u' ⟨hu'Hv, hu'v⟩ => ?_⟩
    by_contra hne
    have h2 : 2 ≤ H.inDegOn Hv v := by
      have hsub : ({u', u} : Finset V) ⊆ H.inNbrsOn Hv v := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hu'Hv, hu'v⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨huHv, huv⟩
      calc 2 = ({u', u} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn Hv v := Finset.card_le_card hsub
    have := hV₃_in v hvV₃; omega
  have hCyc_pred_in_Cyc : ∀ v ∈ Cyc, ∀ u ∈ Hv, H.adj u v → u ∈ Cyc := by
    intro v hv u huHv huv
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have huniq := (hCyc_unique_in v hv).choose_spec
    have hex_in_cyc : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv =>
        exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex_in_cyc with ⟨w', hwCyc, hwv⟩
    have hu_eq : u = w' := (huniq.2 u ⟨huHv, huv⟩).trans (huniq.2 w' ⟨hCyc_sub_Hv hwCyc, hwv⟩).symm
    exact hu_eq ▸ hwCyc
  let predCyc : {v // v ∈ Cyc} → {v // v ∈ Cyc} := fun v =>
    ⟨(hCyc_unique_in v.1 v.2).choose,
      hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_unique_in v.1 v.2).choose_spec.1.1
        (hCyc_unique_in v.1 v.2).choose_spec.1.2⟩
  have hpred_adj : ∀ v : {v // v ∈ Cyc}, H.adj (predCyc v).1 v.1 := fun v =>
    (hCyc_unique_in v.1 v.2).choose_spec.1.2
  have hpred_surj : Function.Surjective predCyc := by
    intro u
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
    refine ⟨⟨v, hvCyc⟩, Subtype.ext ?_⟩
    exact ((hCyc_unique_in v hvCyc).choose_spec.2 u.1 ⟨hCyc_sub_Hv u.2, huv⟩).symm
  let predEquiv : Equiv.Perm {v // v ∈ Cyc} :=
    Equiv.ofBijective predCyc ⟨Finite.injective_iff_surjective.mpr hpred_surj, hpred_surj⟩
  let succCyc : Equiv.Perm {v // v ∈ Cyc} := predEquiv.symm
  have hsucc_adj : ∀ u : {v // v ∈ Cyc}, H.adj u.1 (succCyc u).1 := fun u => by
    have h := hpred_adj (succCyc u)
    have hinv : predCyc (succCyc u) = u := predEquiv.apply_symm_apply u
    rwa [hinv] at h
  let orb (v : {v // v ∈ Cyc}) : Finset V :=
    Cyc.filter (fun w => ∃ hw : w ∈ Cyc, ∃ k : ℕ, (succCyc^[k]) v = ⟨w, hw⟩)
  have horb_self : ∀ v : {v // v ∈ Cyc}, v.1 ∈ orb v := fun v =>
    Finset.mem_filter.mpr ⟨v.2, v.2, 0, rfl⟩
  have horb_sub_Cyc : ∀ v, orb v ⊆ Cyc := fun v => Finset.filter_subset _ Cyc
  have horb_closed_succ : ∀ (v u : {v // v ∈ Cyc}), u.1 ∈ orb v → (succCyc u).1 ∈ orb v := by
    intro v u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, k, hk⟩
    refine Finset.mem_filter.mpr ⟨(succCyc u).2, (succCyc u).2, k + 1, ?_⟩
    rw [Function.iterate_succ_apply', hk]
  have horb_eq_or_disj : ∀ (v₁ v₂ : {v // v ∈ Cyc}), orb v₁ = orb v₂ ∨ Disjoint (orb v₁) (orb v₂) := by
    intro v₁ v₂
    by_cases hdisj : Disjoint (orb v₁) (orb v₂)
    · exact Or.inr hdisj
    · left
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz1, hz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨hzC, k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨_, k₂, hk₂⟩
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm succCyc v₁ k₁
      obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm succCyc v₂ k₂
      rw [hk₁] at hm₁; rw [hk₂] at hm₂
      ext w'
      simp only [orb, Finset.mem_filter]
      constructor
      · rintro ⟨hwC, _, k, hk⟩
        refine ⟨hwC, hwC, k + m₁ + k₂, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₂, hm₁, hk]
      · rintro ⟨hwC, _, k, hk⟩
        refine ⟨hwC, hwC, k + m₂ + k₁, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hm₂, hk]
  let orbits : Finset (Finset V) := (Finset.univ : Finset {v // v ∈ Cyc}).image orb
  have horbits_disj : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨v₂, _, rfl⟩
    exact (horb_eq_or_disj v₁ v₂).resolve_left hne
  have horbits_biUnion : orbits.biUnion id = Cyc := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, hv⟩; exact horb_sub_Cyc u hv
    · intro hv; exact ⟨orb ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, horb_self ⟨v, hv⟩⟩
  have horbits_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    exact ⟨v.1, horb_self v⟩
  have horbits_card3 : ∀ O ∈ orbits, 3 ≤ O.card := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    let v₁ := succCyc v
    let v₂ := succCyc v₁
    have h01 : v.1 ≠ v₁.1 := fun h => H.loopless v.1 (by have := hsucc_adj v; rwa [← h] at this)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (by have := hsucc_adj v₁; rwa [← h] at this)
    have h02 : v.1 ≠ v₂.1 := fun h => hH_ori v.1 v₁.1 (hsucc_adj v) (by have := hsucc_adj v₁; rwa [← h] at this)
    have hsub : ({v.1, v₁.1, v₂.1} : Finset V) ⊆ orb v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact horb_self v
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact horb_closed_succ v v (horb_self v)
        · rw [Finset.mem_singleton.mp hz2]
          exact horb_closed_succ v v₁ (horb_closed_succ v v (horb_self v))
    have hc3 : ({v.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
      simp [h01, h02]
    calc 3 = ({v.1, v₁.1, v₂.1} : Finset V).card := hc3.symm
      _ ≤ (orb v).card := Finset.card_le_card hsub
  let rep (O : Finset V) (hO : O ∈ orbits) : V := (horbits_ne O hO).choose
  have hrep_mem : ∀ O (hO : O ∈ orbits), rep O hO ∈ O := fun O hO => (horbits_ne O hO).choose_spec
  let Reps : Finset V := orbits.attach.image (fun O => rep O.1 O.2)
  have hReps_inter : ∀ O (hO : O ∈ orbits), O ∩ Reps = {rep O hO} := by
    intro O hO
    ext z
    simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hzO, ⟨O', hO'⟩, rfl⟩
      by_cases hEq : O' = O
      · subst hEq; rfl
      · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO)
    · rintro rfl
      exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩
  -- Step 2: `H` is acyclic on `W = V₃ \ Cyc`, giving unique `V₂`-root reachability.
  have hW_acyc : H.IsAcyclic W := by
    intro v hv
    have hvW : v ∈ W := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hV₃_cyc : Relation.TransGen (H.stepIn V₃) v v := by
      have hlift : ∀ {a b}, Relation.TransGen (H.stepIn W) a b → Relation.TransGen (H.stepIn V₃) a b := by
        intro a b h
        induction h with
        | single hxy => exact Relation.TransGen.single ⟨(Finset.mem_sdiff.mp hxy.1).1, (Finset.mem_sdiff.mp hxy.2.1).1, hxy.2.2⟩
        | tail _ hbc ih => exact Relation.TransGen.tail ih ⟨(Finset.mem_sdiff.mp hbc.1).1, (Finset.mem_sdiff.mp hbc.2.1).1, hbc.2.2⟩
      exact hlift hv
    exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvW).1, hV₃_cyc⟩)
  have hdisj_V₂W : Disjoint V₂ W := Finset.disjoint_left.mpr fun z h2 hW => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; omega
  have hdisj_V₂V₄ : Disjoint V₂ V₄ := Finset.disjoint_left.mpr fun z h2 h4 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
  have hdisj_WV₄ : Disjoint W V₄ := Finset.disjoint_left.mpr fun z hW h4 => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; have := (Finset.mem_filter.mp h4).2; omega
  have hV₂_sub_Hv : V₂ ⊆ Hv := fun v hv => by
    rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ hv)
  have hW_sub_Hv : W ⊆ Hv := fun v hv => by
    rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (Finset.mem_sdiff.mp hv).1)
  have hV₄_sub_Hv : V₄ ⊆ Hv := fun v hv => by
    rw [hHv_part]; exact Finset.mem_union_right _ hv
  obtain ⟨R, B, hR_sub_V₂, _, hB_acyc, hK'_acyc, hK'_max, h4h_le_W⟩ :=
    heavy_two_color_target H hH_ori Hv V₂ W V₄ hV₂_sub_Hv hW_sub_Hv hV₄_sub_Hv
      hdisj_V₂W hdisj_V₂V₄ hdisj_WV₄ hV₂_in (fun v hv => hV₃_in v (Finset.mem_sdiff.mp hv).1) hV₄_in hW_acyc
  let h : ℕ := (V₂ \ (R ∪ B)).card
  let K' : Finset V := R ∪ W ∪ V₄
  -- Step 5: Form `K = K' ∪ (Cyc \ Reps)`, prove `H.IsAcyclic K`, apply Target Lemma inside `F`!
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
    have hCyc_no_reps_acyc : H.IsAcyclic (Cyc \ Reps) := by
      intro v hv
      have hvC : v ∈ Cyc := (Finset.mem_sdiff.mp (by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1)).1
      -- Every vertex on a cycle inside `Cyc \ Reps` has its unique `predEquiv` also on a cycle inside `Cyc \ Reps`!
      have hpred_closed : ∀ (x : {z // z ∈ Cyc}),
          Relation.TransGen (H.stepIn (Cyc \ Reps)) x.1 x.1 →
          Relation.TransGen (H.stepIn (Cyc \ Reps)) (predEquiv x).1 (predEquiv x).1 := by
        intro x hx
        cases hx with
        | single h => exact False.elim (H.loopless _ h.2.2)
        | @tail y _ hxy hyx =>
          have hy_eq : y = (predEquiv x).1 :=
            (hCyc_unique_in x.1 x.2).choose_spec.2 y ⟨hCyc_sub_Hv (Finset.mem_sdiff.mp hyx.1).1, hyx.2.2⟩
          exact hy_eq ▸ Relation.TransGen.head hyx hxy
      have hback : ∀ n : ℕ, ((predEquiv^[n]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := by
        have hcyc_n : ∀ n : ℕ, Relation.TransGen (H.stepIn (Cyc \ Reps))
            ((predEquiv^[n]) ⟨v, hvC⟩).1 ((predEquiv^[n]) ⟨v, hvC⟩).1 := by
          intro n
          induction n with
          | zero => exact hv
          | succ n ih => rw [Function.iterate_succ_apply']; exact hpred_closed _ ih
        intro n
        cases hcyc_n n with
        | single h => exact h.1
        | tail _ h => exact h.2.1
      have horb_mem : orb ⟨v, hvC⟩ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
      have hrep_in_orb := hrep_mem (orb ⟨v, hvC⟩) horb_mem
      rcases (Finset.mem_filter.mp hrep_in_orb).2 with ⟨hrC, k, hk⟩
      obtain ⟨m, _, hbwd⟩ := perm_iter_symm succCyc ⟨v, hvC⟩ k
      have hnotRep : ((predEquiv^[m]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := hback m
      have hsymm_eq : succCyc.symm = predEquiv := Equiv.symm_symm predEquiv
      rw [hsymm_eq, hk] at hbwd
      rw [hbwd] at hnotRep
      exact (Finset.mem_sdiff.mp hnotRep).2
        (Finset.mem_image.mpr ⟨⟨orb ⟨v, hvC⟩, horb_mem⟩, Finset.mem_attach _ _, rfl⟩)
    dsimp only [K]
    rw [Finset.union_comm]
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
  obtain ⟨hPrune5, _⟩ := hPrune R₀ hR₀
  let D₀ : Finset V := T ∩ D.closedInOn F R₀
  let E : ℕ := ∑ v ∈ D₀, (w v - 1)
  let I_R₀ : Finset V := T ∩ D.inNbrsOnSet F R₀
  let I_R₀T : Finset V := T ∩ D.inNbrsOnSet F (R₀ ∩ T)
  let τ : ℕ := I_R₀.card
  let σ : ℕ := I_R₀T.card
  -- Step 6: Equation (9): `M.card ≤ (K' ∩ I_R₀).card + h`!
  let M : Finset V := H' \ D.closedInOn F R₀
  have hK'_cov : K' ⊆ D.closedInOn F R₀ := Finset.subset_union_left.trans hK_cov
  have hM_sub_V₂ : M ⊆ V₂ := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvH', hvNotB⟩
    rcases Finset.mem_union.mp hvH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · exact h2
      · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R hW))))
    · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_right _ h4)))
  have hEq9 : M.card ≤ (K' ∩ I_R₀).card + h := by
    let U_test : Finset V := (K' ∩ R₀) ∪ (M ∩ B)
    have hU_sub_H' : U_test ⊆ H' := by
      refine Finset.union_subset (Finset.inter_subset_left.trans ?_)
        (Finset.inter_subset_left.trans Finset.sdiff_subset)
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h4
      · rcases Finset.mem_union.mp h1 with hR | hW
        · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
        · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
      · exact Finset.mem_union_right _ h4
    have hU_acyc : H.IsAcyclic U_test := by
      refine isAcyclic_union_of_no_back_arcs H
        (H.isAcyclic_of_isIndep fun a ha b hb hadj =>
          hR₀.2.1 a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hadj.1)
        (hB_acyc.mono Finset.inter_subset_right) ?_
      intro b hb a ha hadj
      have hbM : b ∈ M := (Finset.mem_inter.mp hb).1
      have haR₀ : a ∈ R₀ := (Finset.mem_inter.mp ha).2
      have hbF : b ∈ F := (Finset.mem_filter.mp (hM_sub_V₂ hbM)).1
      exact (Finset.mem_sdiff.mp hbM).2 (D.mem_closedInOn.mpr ⟨hbF, Or.inr ⟨a, haR₀, hadj.1⟩⟩)
    have hU_disj : Disjoint (K' ∩ R₀) (M ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
        (D.mem_closedInOn.mpr ⟨hR₀.1 (Finset.mem_inter.mp h1).2, Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hU_le : (K' ∩ R₀).card + (M ∩ B).card ≤ K'.card := by
      rw [← Finset.card_union_of_disjoint hU_disj]
      exact hK'_max U_test hU_sub_H' hU_acyc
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
        ext v
        simp only [Finset.mem_union, Finset.mem_inter, I_R₀, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
        constructor
        · intro hvK'
          rcases (D.mem_closedInOn.mp (hK'_cov hvK')).2 with hvR₀ | ⟨r, hrR₀, hvr⟩
          · exact Or.inl ⟨hvK', hvR₀⟩
          · exact Or.inr ⟨hvK', hK'_T hvK', (Finset.mem_filter.mp (hK'_T hvK')).1, r, hrR₀, hvr⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint (K' ∩ R₀) (K' ∩ I_R₀) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2).2 with ⟨r, hr, hvr⟩
        exact hR₀.2.1 v (Finset.mem_inter.mp h1).2 r hr hvr
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hM_sdiff_le : (M \ B).card ≤ h := by
      have hsub : M \ B ⊆ V₂ \ (R ∪ B) := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvM, hvNotB⟩
        refine Finset.mem_sdiff.mpr ⟨hM_sub_V₂ hvM, fun hvRB => ?_⟩
        rcases Finset.mem_union.mp hvRB with hvR | hvB
        · exact (Finset.mem_sdiff.mp hvM).2
            (hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_left W hvR)))
        · exact hvNotB hvB
      exact Finset.card_le_card hsub
    have hM_split : (M \ B).card + (M ∩ B).card = M.card := Finset.card_sdiff_add_card_inter M B
    omega
  -- Step 7: Partition credit `6 * E + 5 * τ + σ` between `H'` and the `V₃`-cycle orbits `O ∈ orbits`!
  have hH'_disj_Cyc : Disjoint H' Cyc := Finset.disjoint_left.mpr fun v hvH' hvC => by
    rcases Finset.mem_union.mp hvH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (hCyc_sub_V₃ hvC)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hvC
    · have := (Finset.mem_filter.mp h4).2
      have := (Finset.mem_filter.mp (hCyc_sub_V₃ hvC)).2; omega
  have horbit_credit : ∀ O ∈ orbits,
      10 * O.card ≤ 6 * (∑ v ∈ O ∩ D₀, (w v - 1)) + 5 * (O ∩ I_R₀).card + (O ∩ I_R₀T).card := by
    intro O hO
    have hO_Cyc : O ⊆ Cyc := by
      rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v
    have hO_V₃ : O ⊆ V₃ := hO_Cyc.trans hCyc_sub_V₃
    have hO_T : O ⊆ T := fun v hv => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (hO_V₃ hv)).1, by have := (Finset.mem_filter.mp (hO_V₃ hv)).2; omega⟩
    have hEO : ∑ v ∈ O ∩ D₀, (w v - 1) = 2 * (O ∩ D₀).card := by
      have hterm : ∀ v ∈ O ∩ D₀, w v - 1 = 2 := fun v hv => by
        have := (Finset.mem_filter.mp (hO_V₃ (Finset.mem_inter.mp hv).1)).2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hO_card3 : 3 ≤ O.card := horbits_card3 O hO
    by_cases hfull : O ⊆ D₀
    · rw [Finset.inter_eq_left.mpr hfull] at hEO ⊢
      rw [hEO]
      omega
    · let x₀ := rep O hO
      have hx₀_O : x₀ ∈ O := hrep_mem O hO
      have hrest_D₀ : O.erase x₀ ⊆ D₀ := by
        intro v hv
        have hvO : v ∈ O := (Finset.mem_erase.mp hv).2
        have hvNotRep : v ∉ Reps := fun hr =>
          (Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp (by rw [← hReps_inter O hO]; exact Finset.mem_inter.mpr ⟨hvO, hr⟩))
        exact Finset.mem_inter.mpr ⟨hO_T hvO, hK_cov (Finset.mem_union_right K' (Finset.mem_sdiff.mpr ⟨hO_Cyc hvO, hvNotRep⟩))⟩
      have hx₀_notD₀ : x₀ ∉ D₀ := by
        intro hx₀D₀
        apply hfull
        intro v hv
        by_cases hvx : v = x₀
        · exact hvx ▸ hx₀D₀
        · exact hrest_D₀ (Finset.mem_erase.mpr ⟨hvx, hv⟩)
      have hOD₀_card : (O ∩ D₀).card = O.card - 1 := by
        have hEq : O ∩ D₀ = O.erase x₀ := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hvO, hvD₀⟩; exact ⟨fun h => hx₀_notD₀ (h ▸ hvD₀), hvO⟩
          · rintro ⟨hvx, hvO⟩; exact ⟨hvO, hrest_D₀ (Finset.mem_erase.mpr ⟨hvx, hvO⟩)⟩
        rw [hEq, Finset.card_erase_of_mem hx₀_O]
      let x₀' : {z // z ∈ Cyc} := ⟨x₀, hO_Cyc hx₀_O⟩
      let x₁' := succCyc x₀'
      let x₂' := succCyc x₁'
      have hx₁_O : x₁'.1 ∈ O := by
        rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
        exact horb_closed_succ v x₀' hx₀_O
      have hx₂_O : x₂'.1 ∈ O := by
        rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
        exact horb_closed_succ v x₁' hx₁_O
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
      by_cases hx₂R₀ : x₂'.1 ∈ R₀
      · have hx₁_IR₀T : x₁'.1 ∈ O ∩ I_R₀T := Finset.mem_inter.mpr ⟨hx₁_O, Finset.mem_inter.mpr
          ⟨hO_T hx₁_O, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₁_O)).1,
            x₂'.1, Finset.mem_inter.mpr ⟨hx₂R₀, hO_T hx₂_O⟩, (hsucc_adj x₁').1⟩⟩⟩
        have hτ1 : 1 ≤ (O ∩ I_R₀).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IR₀⟩
        have hσ1 : 1 ≤ (O ∩ I_R₀T).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IR₀T⟩
        rw [hEO, hOD₀_card]
        omega
      · have hx₂_IR₀ : x₂'.1 ∈ O ∩ I_R₀ := by
          rcases (D.mem_closedInOn.mp (Finset.mem_inter.mp hx₂_D₀).2).2 with h | ⟨r, hr, hxr⟩
          · exact False.elim (hx₂R₀ h)
          · exact Finset.mem_inter.mpr ⟨hx₂_O, Finset.mem_inter.mpr ⟨hO_T hx₂_O,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₂_O)).1, r, hr, hxr⟩⟩⟩
        have hτ2 : 2 ≤ (O ∩ I_R₀).card := by
          have hsub : ({x₁'.1, x₂'.1} : Finset V) ⊆ O ∩ I_R₀ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact hx₁_IR₀
            · rw [Finset.mem_singleton.mp hz1]; exact hx₂_IR₀
          calc 2 = ({x₁'.1, x₂'.1} : Finset V).card := (Finset.card_pair h12).symm
            _ ≤ (O ∩ I_R₀).card := Finset.card_le_card hsub
        rw [hEO, hOD₀_card]
        omega
  have hH'_credit : 5 * (∑ v ∈ H', (w v - 1)) ≤
      6 * (∑ v ∈ H' ∩ D₀, (w v - 1)) + 5 * (H' ∩ I_R₀).card := by
    have hdisj_V₂W : Disjoint V₂ W := Finset.disjoint_left.mpr fun z h2 hW => by
      have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; omega
    have hdisj_V₂V₄ : Disjoint V₂ V₄ := Finset.disjoint_left.mpr fun z h2 h4 => by
      have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
    have hdisj_WV₄ : Disjoint W V₄ := Finset.disjoint_left.mpr fun z hW h4 => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; have := (Finset.mem_filter.mp h4).2; omega
    have hw2_sub : ∀ v ∈ V₂, w v - 1 = 1 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hwW_sub : ∀ v ∈ W, w v - 1 = 2 := fun v hv => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; omega
    have hw4_sub : ∀ v ∈ V₄, w v - 1 = 3 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hL_H' : ∑ v ∈ H', (w v - 1) = V₂.card + 2 * W.card + 3 * V₄.card := by
      have hd2 : Disjoint (V₂ ∪ W) V₄ := Finset.disjoint_union_left.mpr ⟨hdisj_V₂V₄, hdisj_WV₄⟩
      rw [Finset.sum_union hd2, Finset.sum_union hdisj_V₂W]
      rw [Finset.sum_congr rfl hw2_sub, Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
      simp [mul_comm]
    have hE_H' : ∑ v ∈ H' ∩ D₀, (w v - 1) = (V₂.card - M.card) + 2 * W.card + 3 * V₄.card := by
      have hH'_T : H' ⊆ T := fun v hv => by
        have hvHv := hH'_sub_Hv hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvHv).1, by have := (Finset.mem_filter.mp hvHv).2; omega⟩
      have hEq : H' ∩ D₀ = (V₂ \ M) ∪ W ∪ V₄ := by
        ext v
        simp only [D₀, M, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvH', _, hvB⟩
          rcases Finset.mem_union.mp hvH' with h1 | h4
          · rcases Finset.mem_union.mp h1 with h2 | hW
            · exact Or.inl (Or.inl ⟨h2, fun h => h.2 hvB⟩)
            · exact Or.inl (Or.inr hW)
          · exact Or.inr h4
        · rintro ((⟨h2, hNotM⟩ | hW) | h4)
          · have hvH' : v ∈ H' := Finset.mem_union_left V₄ (Finset.mem_union_left W h2)
            have hvB : v ∈ D.closedInOn F R₀ := by by_contra hnb; exact hNotM ⟨hvH', hnb⟩
            exact ⟨hvH', hH'_T hvH', hvB⟩
          · have hvH' : v ∈ H' := Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
            exact ⟨hvH', hH'_T hvH', hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R hW))⟩
          · have hvH' : v ∈ H' := Finset.mem_union_right _ h4
            exact ⟨hvH', hH'_T hvH', hK'_cov (Finset.mem_union_right _ h4)⟩
      have hd1 : Disjoint (V₂ \ M) W := hdisj_V₂W.mono_left Finset.sdiff_subset
      have hd2 : Disjoint ((V₂ \ M) ∪ W) V₄ := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono_left Finset.sdiff_subset, hdisj_WV₄⟩
      rw [hEq, Finset.sum_union hd2, Finset.sum_union hd1]
      have hw2m : ∀ v ∈ V₂ \ M, w v - 1 = 1 := fun v hv => hw2_sub v (Finset.mem_sdiff.mp hv).1
      rw [Finset.sum_congr rfl hw2m, Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
      simp [Finset.card_sdiff_of_subset hM_sub_V₂, mul_comm]
    have hK'_sub_H' : K' ⊆ H' := fun v hv => by
      rcases Finset.mem_union.mp hv with h1 | h4
      · rcases Finset.mem_union.mp h1 with hR | hW
        · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
        · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
      · exact Finset.mem_union_right _ h4
    have hτ_H' : (K' ∩ I_R₀).card ≤ (H' ∩ I_R₀).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right hK'_sub_H')
    have hM_le_V₂ : M.card ≤ V₂.card := Finset.card_le_card hM_sub_V₂
    rw [hL_H', hE_H']
    omega
  have hHv_eq : Hv = H' ∪ Cyc := by
    ext v
    simp only [hHv_part, H', W, Finset.mem_union, Finset.mem_sdiff]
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
      have hvF : v ∈ F := (Finset.mem_filter.mp hvT).1
      have hw1 : 0 < w v := (Finset.mem_filter.mp hvT).2
      have hlt2 : ¬ 2 ≤ w v := fun h2 => hvNotHv (Finset.mem_filter.mpr ⟨hvF, h2⟩)
      omega
    rw [hL_Hv, hHv_eq, Finset.sum_union hH'_disj_Cyc]
    congr 1
    rw [← horbits_biUnion, Finset.sum_biUnion horbits_disj]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hO_Cyc : O ⊆ Cyc := by
      rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
      exact horb_sub_Cyc v
    have hO_V₃ : O ⊆ V₃ := hO_Cyc.trans hCyc_sub_V₃
    have hwO : ∀ v ∈ O, w v - 1 = 2 := fun v hv => by have := (Finset.mem_filter.mp (hO_V₃ hv)).2; omega
    simp only [id_eq]
    rw [Finset.sum_congr rfl hwO]
    simp [mul_comm]
  have hE_ge : (∑ v ∈ H' ∩ D₀, (w v - 1)) + ∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1) ≤ E := by
    have hdisj_OD₀ : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ D₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_HC : Disjoint (H' ∩ D₀) (orbits.biUnion (fun O => O ∩ D₀)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
      have hvC : v ∈ Cyc := by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩
      exact Finset.disjoint_left.mp hH'_disj_Cyc (Finset.mem_inter.mp h1).1 hvC
    rw [← Finset.sum_biUnion hdisj_OD₀, ← Finset.sum_union hdisj_HC]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hτ_ge : (H' ∩ I_R₀).card + ∑ O ∈ orbits, (O ∩ I_R₀).card ≤ τ := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ I_R₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_HC : Disjoint (H' ∩ I_R₀) (orbits.biUnion (fun O => O ∩ I_R₀)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
      have hvC : v ∈ Cyc := by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩
      exact Finset.disjoint_left.mp hH'_disj_Cyc (Finset.mem_inter.mp h1).1 hvC
    rw [← Finset.card_biUnion hdisj_O, ← Finset.card_union_of_disjoint hdisj_HC]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hσ_ge : ∑ O ∈ orbits, (O ∩ I_R₀T).card ≤ σ := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ I_R₀T) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisj_O]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  have horbits_sum : ∑ O ∈ orbits, 10 * O.card ≤
      6 * (∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1)) +
      5 * (∑ O ∈ orbits, (O ∩ I_R₀).card) +
      ∑ O ∈ orbits, (O ∩ I_R₀T).card := by
    calc ∑ O ∈ orbits, 10 * O.card
        ≤ ∑ O ∈ orbits, (6 * (∑ v ∈ O ∩ D₀, (w v - 1)) + 5 * (O ∩ I_R₀).card + (O ∩ I_R₀T).card) :=
            Finset.sum_le_sum horbit_credit
      _ = 6 * (∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1)) +
          5 * (∑ O ∈ orbits, (O ∩ I_R₀).card) +
          ∑ O ∈ orbits, (O ∩ I_R₀T).card := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h5L_le : 5 * L ≤ 6 * E + 5 * τ + σ := by
    have h5L_eq : 5 * L = 5 * (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, 10 * O.card := by
      rw [hL_eq, mul_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun O _ => by ring
    omega
  have hLy : L ≤ y := by
    change (5 + 1) * E + 5 * τ + σ ≤ 5 * y at hPrune5
    omega
  refine ⟨Q, hQ, ?_⟩
  change Fintype.card V + L = 2 * Q.card + y at hEq1
  omega

/-- **CROWN JEWEL #1 (`Astra #116 §3`, `DPCG` / `Coverage.q2` form):**
Every finite loopless sink-free digraph `D : DPCG.SimpleDigraph V` (digons allowed, unbounded `Δ⁺`!)
with `Δ⁻(D) ≤ 5` satisfies `2 * (dpcgToCov D).q2 ≤ Fintype.card V`. -/
theorem deltaIn_le_five_q2_le_half [DecidableEq V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 5) :
    2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
  have hΔ_hr : ∀ v : V, (dpcgToHR D).inDeg v ≤ 5 := by
    intro v
    have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
      ext u
      simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
    dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
    rw [heq]
    exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ :=
    deltaIn_le_five_es_qk_hr (dpcgToHR D) ((dpcgToHR_isSinkFree_iff D).mpr hsf) hΔ_hr
  have hq_le : (dpcgToCov D).q2 ≤ Q.card :=
    (dpcgToCov D).q2_le_of_isQuasiKernel ((hrToCov_isQuasiKernel_iff (dpcgToHR D) Q).mpr hQ)
  omega

end IndegreeFiveTheorem

/-! ## Section 4: Weighted Membership at Indegree Four (`Δ⁻(D) ≤ 4 ⇒ v_QK(D) ≤ 19/30`, `Astra #116 §4`) -/

section WeightedIndegreeFour

variable {V : Type*} [Fintype V]

/-- Undirected simple walk of exact length `k` inside `S` on the underlying graph of `D`. -/
private def WalkLen (D : HoleRotation.Digraph V) (S : Finset V) (k : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f k = v ∧ (∀ i ≤ k, f i ∈ S) ∧
    ∀ i < k, D.adj (f i) (f (i + 1)) ∨ D.adj (f (i + 1)) (f i)

/-- Undirected reachability inside `S` on the underlying graph of `D`. -/
private def ureach (D : HoleRotation.Digraph V) (S : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ (D.adj a b ∨ D.adj b a)) u v

omit [Fintype V] in
private lemma ureach_symm {D : HoleRotation.Digraph V} {S : Finset V} {u v : V}
    (h : ureach D S u v) : ureach D S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

omit [Fintype V] in
private lemma ureach_mono {D : HoleRotation.Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    {u v : V} (h : ureach D S₁ u v) : ureach D S₂ u v :=
  reflTransGen_mono (fun _ _ hs => ⟨hsub hs.1, hsub hs.2.1, hs.2.2⟩) h

omit [Fintype V] in
private lemma ureach_iff_exists_walkLen {D : HoleRotation.Digraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) : ureach D S u v ↔ ∃ k, WalkLen D S k u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun _ hi => by omega⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨k, f, hf0, hfk, hfS, hfstep⟩
      refine ⟨k + 1, fun i => if i ≤ k then f i else c, by simp [hf0], by simp, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases hik : i ≤ k
        · simp [hik, hfS i hik]
        · simp [hik, hbc.2.1]
      · by_cases hik : i < k
        · have h1 : i ≤ k := by omega
          have h2 : i + 1 ≤ k := by omega
          simp [h1, h2, hfstep i hik]
        · have hik' : i = k := by omega
          subst hik'
          simp [hfk, hbc.2.2]
  · rintro ⟨k, f, hf0, hfk, hfS, hfstep⟩
    have hpref : ∀ m ≤ k, ureach D S (f 0) (f m) := by
      intro m hm
      induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih =>
        exact Relation.ReflTransGen.tail (ih (by omega))
          ⟨hfS m (by omega), hfS (m + 1) hm, hfstep m (by omega)⟩
    rw [← hf0, ← hfk]
    exact hpref k le_rfl

omit [Fintype V] in
/-- Shortcut lemma: removing a subset `C ⊂ S` whose entire boundary in `S` is a single vertex `c ∈ S \ C`
preserves undirected reachability inside `S \ C`. -/
private lemma ureach_avoid_component {D : HoleRotation.Digraph V} {S C : Finset V} {c : V}
    (_hc : c ∈ S \ C)
    (hbdy : ∀ u ∈ C, ∀ v ∈ S, (D.adj u v ∨ D.adj v u) → v ∈ C ∨ v = c)
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hr : ureach D S x y) :
    ureach D (S \ C) x y := by
  obtain ⟨k, hw⟩ := (ureach_iff_exists_walkLen (Finset.mem_sdiff.mp hx).1).mp hr
  clear hr
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rcases hw with ⟨f, hf0, hfk, hfS, hfstep⟩
    cases k with
    | zero =>
      have : x = y := hf0.symm.trans hfk
      rw [this]; exact Relation.ReflTransGen.refl
    | succ k' =>
      by_cases hf1C : f 1 ∈ C
      · have hxc : x = c := by
          have hadj : D.adj (f 1) x ∨ D.adj x (f 1) := by
            rw [← hf0]; exact (hfstep 0 (by omega)).symm
          exact (hbdy (f 1) hf1C x (Finset.mem_sdiff.mp hx).1 hadj).resolve_left
            (Finset.mem_sdiff.mp hx).2
        have hex_out : ∃ j, 1 ≤ j ∧ j ≤ k' + 1 ∧ f j ∉ C :=
          ⟨k' + 1, by omega, le_rfl, hfk.symm ▸ (Finset.mem_sdiff.mp hy).2⟩
        let j := Nat.find hex_out
        rcases Nat.find_spec hex_out with ⟨hj1, hjk, hfjNotC⟩
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have hj1' : j = 1 := by omega
          exact hfjNotC (by change f j ∈ C; rw [hj1']; exact hf1C)
        have hprevC : f (j - 1) ∈ C := by
          by_contra hnot
          exact Nat.find_min hex_out (show j - 1 < j by omega) ⟨by omega, by omega, hnot⟩
        have hfjc : f j = c := by
          have hadj : D.adj (f (j - 1)) (f j) ∨ D.adj (f j) (f (j - 1)) := by
            simpa [show j - 1 + 1 = j by omega] using hfstep (j - 1) (by omega)
          exact (hbdy (f (j - 1)) hprevC (f j) (hfS j hjk) hadj).resolve_left hfjNotC
        have hrem : WalkLen D S (k' + 1 - j) x y := by
          refine ⟨fun i => f (j + i), by simp [hxc, hfjc], ?_, fun i hi => hfS (j + i) (by omega),
            fun i hi => by simpa [Nat.add_assoc] using hfstep (j + i) (by omega)⟩
          dsimp only; rw [show j + (k' + 1 - j) = k' + 1 by omega, hfk]
        exact ih (k' + 1 - j) (by omega) hx hrem
      · have hf1_SC : f 1 ∈ S \ C := Finset.mem_sdiff.mpr ⟨hfS 1 (by omega), hf1C⟩
        have hrem : WalkLen D S k' (f 1) y :=
          ⟨fun i => f (i + 1), rfl, hfk, fun i hi => hfS (i + 1) (by omega),
            fun i hi => hfstep (i + 1) (by omega)⟩
        have htail := ih k' (by omega) hf1_SC hrem
        exact Relation.ReflTransGen.head ⟨hx, hf1_SC, by rw [← hf0]; exact hfstep 0 (by omega)⟩ htail

omit [Fintype V] in
/-- **Unified Reverse-Distance Greedy Coloring Extension (Lovász's Brooks Engine):**
Extends any proper `Δ`-coloring `col0` on `A ⊆ S` (`x ∈ S \ A`) to all of `S` whenever `S \ A` is
connected to `x`, every `v ∈ (S \ A).erase x` has `totDegOn S v ≤ Δ`, and `x` either has degree
`< Δ` in `S` or has two distinct identically-colored neighbors in `A`. -/
private lemma greedy_extend_to_root (D : HoleRotation.Digraph V) {Δ : ℕ} (_hΔ : 1 ≤ Δ)
    (S : Finset V) {x : V} (hxS : x ∈ S) :
    ∀ (m : ℕ) (A : Finset V) (col0 : V → Fin Δ),
      A ⊆ S → x ∉ A → (S \ A).card = m →
      (∀ u ∈ A, ∀ v ∈ A, D.adj u v → col0 u ≠ col0 v) →
      (∀ v ∈ (S \ A).erase x, D.totDegOn S v ≤ Δ) →
      (∀ v ∈ S \ A, ureach D (S \ A) v x) →
      (D.totDegOn S x < Δ ∨
        (D.totDegOn S x ≤ Δ ∧ ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧
          y ∈ D.undirNbrsOn S x ∧ z ∈ D.undirNbrsOn S x ∧ col0 y = col0 z)) →
      ∃ col : V → Fin Δ,
        (∀ u ∈ A, col u = col0 u) ∧
        ∀ u ∈ S, ∀ v ∈ S, D.adj u v → col u ≠ col v := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A col0 hAS hxA hm hpropA hdeg hconn hxfree
    have hxSA : x ∈ S \ A := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
    have hm1 : 1 ≤ m := by rw [← hm]; exact Finset.card_pos.mpr ⟨x, hxSA⟩
    by_cases hm_eq1 : m = 1
    · have hSA_eq : S \ A = {x} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hxSA, fun v hv => by
          by_contra hne
          have h2 : 2 ≤ (S \ A).card := by
            have hsub : ({v, x} : Finset V) ⊆ S \ A := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
              · exact hv
              · rw [Finset.mem_singleton.mp hz1]; exact hxSA
            calc 2 = ({v, x} : Finset V).card := (Finset.card_pair hne).symm
              _ ≤ (S \ A).card := Finset.card_le_card hsub
          omega⟩
      have hused_lt : ((D.undirNbrsOn S x).image col0).card < (Finset.univ : Finset (Fin Δ)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        rcases hxfree with hlt | ⟨hle, y, _, z, _, hyz, hyN, hzN, hcol_yz⟩
        · exact Finset.card_image_le.trans_lt hlt
        · have himg : (D.undirNbrsOn S x).image col0 ⊆ ((D.undirNbrsOn S x).erase y).image col0 := by
            intro c hc
            rcases Finset.mem_image.mp hc with ⟨u, huN, rfl⟩
            by_cases huy : u = y
            · subst huy
              exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hyz.symm, hzN⟩, hcol_yz.symm⟩
            · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huy, huN⟩, rfl⟩
          have hpos : 1 ≤ (D.undirNbrsOn S x).card := Finset.card_pos.mpr ⟨y, hyN⟩
          have hle1 : ((D.undirNbrsOn S x).image col0).card ≤ (D.undirNbrsOn S x).card - 1 := by
            calc ((D.undirNbrsOn S x).image col0).card
                ≤ (((D.undirNbrsOn S x).erase y).image col0).card := Finset.card_le_card himg
              _ ≤ ((D.undirNbrsOn S x).erase y).card := Finset.card_image_le
              _ = (D.undirNbrsOn S x).card - 1 := Finset.card_erase_of_mem hyN
          unfold HoleRotation.Digraph.totDegOn at hle
          omega
      obtain ⟨cx, -, hcx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let col : V → Fin Δ := Function.update col0 x cx
      refine ⟨col, fun u huA => Function.update_of_ne (fun (h : u = x) => hxA (h ▸ huA)) _ _, fun u huS v hvS hadj => ?_⟩
      by_cases hux : u = x
      · subst hux
        have hvx : v ≠ u := fun h => D.loopless u (h ▸ hadj)
        simp only [col, Function.update_self, Function.update_of_ne hvx]
        intro heq; apply hcx_not
        exact Finset.mem_image.mpr ⟨v, D.mem_undirNbrsOn.mpr ⟨hvS, Or.inl hadj⟩, heq.symm⟩
      · by_cases hvx : v = x
        · subst hvx
          simp only [col, Function.update_self, Function.update_of_ne hux]
          intro heq; apply hcx_not
          exact Finset.mem_image.mpr ⟨u, D.mem_undirNbrsOn.mpr ⟨huS, Or.inr hadj⟩, heq⟩
        · have huA : u ∈ A := by
            by_contra hnot
            exact hux (Finset.mem_singleton.mp (hSA_eq ▸ Finset.mem_sdiff.mpr ⟨huS, hnot⟩))
          have hvA : v ∈ A := by
            by_contra hnot
            exact hvx (Finset.mem_singleton.mp (hSA_eq ▸ Finset.mem_sdiff.mpr ⟨hvS, hnot⟩))
          simp only [col, Function.update_of_ne hux, Function.update_of_ne hvx]
          exact hpropA u huA v hvA hadj
    · -- `m ≥ 2`: pick `w ∈ S \ A` maximizing graph distance to `x` inside `S \ A`!
      have hex_walk : ∀ v ∈ S \ A, ∃ k, WalkLen D (S \ A) k v x := fun v hv =>
        (ureach_iff_exists_walkLen hv).mp (hconn v hv)
      let dist (v : V) : ℕ := if hv : v ∈ S \ A then Nat.find (hex_walk v hv) else 0
      have hdist_spec : ∀ v (hv : v ∈ S \ A), WalkLen D (S \ A) (dist v) v x := fun v hv => by
        simp only [dist, hv, ↓reduceDIte]; exact Nat.find_spec (hex_walk v hv)
      have hdist_min : ∀ v (hv : v ∈ S \ A) (k : ℕ), WalkLen D (S \ A) k v x → dist v ≤ k :=
        fun v hv k hk => by simp only [dist, hv, ↓reduceDIte]; exact Nat.find_min' (hex_walk v hv) hk
      have hdist_x : dist x = 0 := Nat.eq_zero_of_le_zero
        (hdist_min x hxSA 0 ⟨fun _ => x, rfl, rfl, fun _ _ => hxSA, fun _ hi => by omega⟩)
      obtain ⟨w, hwSA, hw_max⟩ := Finset.exists_max_image (S \ A) dist ⟨x, hxSA⟩
      have hwx : w ≠ x := by
        intro heq
        have hex_other : ∃ v ∈ S \ A, v ≠ x := by
          by_contra hnone; push Not at hnone
          have hsub : S \ A ⊆ {x} := fun v hv => Finset.mem_singleton.mpr (hnone v hv)
          have := Finset.card_le_card hsub; simp at this; omega
        rcases hex_other with ⟨v, hvSA, hvx⟩
        have hdv_pos : 0 < dist v := by
          by_contra h0
          have hdv0 : dist v = 0 := by omega
          rcases hdist_spec v hvSA with ⟨f, hf0, hfk, _, _⟩
          rw [hdv0] at hfk
          exact hvx (hf0.symm.trans hfk)
        have hle := hw_max v hvSA
        rw [heq, hdist_x] at hle
        omega
      have hdw_pos : 0 < dist w := by
        by_contra h0
        have hdw0 : dist w = 0 := by omega
        rcases hdist_spec w hwSA with ⟨f, hf0, hfk, _, _⟩
        rw [hdw0] at hfk
        exact hwx (hf0.symm.trans hfk)
      -- First step `u₀` of a shortest walk from `w` to `x` lies in `S \ A` (hence `u₀ ∉ A`)!
      rcases hdist_spec w hwSA with ⟨fw, hfw0, _, hfwS, hfwstep⟩
      let u₀ := fw 1
      have hu₀_SA : u₀ ∈ S \ A := hfwS 1 (by omega)
      have hu₀_N : u₀ ∈ D.undirNbrsOn S w :=
        D.mem_undirNbrsOn.mpr ⟨(Finset.mem_sdiff.mp hu₀_SA).1, by rw [← hfw0]; exact hfwstep 0 hdw_pos⟩
      have hu₀_notA : u₀ ∉ A := (Finset.mem_sdiff.mp hu₀_SA).2
      have hsub_nbr : D.undirNbrsOn A w ⊆ (D.undirNbrsOn S w).erase u₀ := by
        intro u hu
        rcases D.mem_undirNbrsOn.mp hu with ⟨huA, hadj⟩
        exact Finset.mem_erase.mpr ⟨fun h => hu₀_notA (h ▸ huA), D.mem_undirNbrsOn.mpr ⟨hAS huA, hadj⟩⟩
      have hw_deg : D.totDegOn S w ≤ Δ := hdeg w (Finset.mem_erase.mpr ⟨hwx, hwSA⟩)
      have hused_lt : ((D.undirNbrsOn A w).image col0).card < (Finset.univ : Finset (Fin Δ)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have hpos : 1 ≤ (D.undirNbrsOn S w).card := Finset.card_pos.mpr ⟨u₀, hu₀_N⟩
        calc ((D.undirNbrsOn A w).image col0).card
            ≤ (D.undirNbrsOn A w).card := Finset.card_image_le
          _ ≤ ((D.undirNbrsOn S w).erase u₀).card := Finset.card_le_card hsub_nbr
          _ = (D.undirNbrsOn S w).card - 1 := Finset.card_erase_of_mem hu₀_N
          _ < Δ := by unfold HoleRotation.Digraph.totDegOn at hw_deg; omega
      obtain ⟨cw, -, hcw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let A' : Finset V := insert w A
      let col1 : V → Fin Δ := Function.update col0 w cw
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hwSA).1
      have hwNotA : w ∉ A := (Finset.mem_sdiff.mp hwSA).2
      have hA'S : A' ⊆ S := Finset.insert_subset hwS hAS
      have hxA' : x ∉ A' := fun h => by rcases Finset.mem_insert.mp h with h1 | h2; exact hwx h1.symm; exact hxA h2
      have hSA'_eq : S \ A' = (S \ A).erase w := by
        ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      have hSA'_card : (S \ A').card = m - 1 := by
        rw [hSA'_eq, Finset.card_erase_of_mem hwSA, hm]
      have hpropA' : ∀ u ∈ A', ∀ v ∈ A', D.adj u v → col1 u ≠ col1 v := by
        intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | huA <;> rcases Finset.mem_insert.mp hv with rfl | hvA
        · exact False.elim (D.loopless _ hadj)
        · have hvne : v ≠ u := fun h => hwNotA (h ▸ hvA)
          simp only [col1, Function.update_self, Function.update_of_ne hvne]
          intro heq; apply hcw_not
          exact Finset.mem_image.mpr ⟨v, D.mem_undirNbrsOn.mpr ⟨hvA, Or.inl hadj⟩, heq.symm⟩
        · have hune : u ≠ v := fun h => hwNotA (h ▸ huA)
          simp only [col1, Function.update_self, Function.update_of_ne hune]
          intro heq; apply hcw_not
          exact Finset.mem_image.mpr ⟨u, D.mem_undirNbrsOn.mpr ⟨huA, Or.inr hadj⟩, heq⟩
        · have hune : u ≠ w := fun h => hwNotA (h ▸ huA)
          have hvne : v ≠ w := fun h => hwNotA (h ▸ hvA)
          simp only [col1, Function.update_of_ne hune, Function.update_of_ne hvne]
          exact hpropA u huA v hvA hadj
      have hconn' : ∀ v ∈ S \ A', ureach D (S \ A') v x := by
        intro v hv
        rw [hSA'_eq] at hv ⊢
        rcases Finset.mem_erase.mp hv with ⟨hvw, hvSA⟩
        rcases hdist_spec v hvSA with ⟨fv, hfv0, hfvk, hfvS, hfvstep⟩
        have hfv_ne_w : ∀ i ≤ dist v, fv i ≠ w := by
          intro i hi hEq
          cases i with
          | zero => exact hvw (hfv0.symm.trans hEq)
          | succ i' =>
            have hrem : WalkLen D (S \ A) (dist v - (i' + 1)) w x := by
              refine ⟨fun j => fv (i' + 1 + j), by simp [hEq], ?_, fun j hj => hfvS _ (by omega),
                fun j hj => by simpa [Nat.add_assoc] using hfvstep (i' + 1 + j) (by omega)⟩
              dsimp only; rw [show i' + 1 + (dist v - (i' + 1)) = dist v by omega, hfvk]
            have hle1 : dist w ≤ dist v - (i' + 1) := hdist_min w hwSA _ hrem
            have hle2 : dist v ≤ dist w := hw_max v hvSA
            omega
        exact (ureach_iff_exists_walkLen (Finset.mem_erase.mpr ⟨hvw, hvSA⟩)).mpr
          ⟨dist v, fv, hfv0, hfvk, fun i hi => Finset.mem_erase.mpr ⟨hfv_ne_w i hi, hfvS i hi⟩, hfvstep⟩
      have hxfree' : D.totDegOn S x < Δ ∨
          (D.totDegOn S x ≤ Δ ∧ ∃ y ∈ A', ∃ z ∈ A', y ≠ z ∧
            y ∈ D.undirNbrsOn S x ∧ z ∈ D.undirNbrsOn S x ∧ col1 y = col1 z) := by
        rcases hxfree with hlt | ⟨hle, y, hyA, z, hzA, hyz, hyN, hzN, hcyz⟩
        · exact Or.inl hlt
        · right
          have hyne : y ≠ w := fun h => hwNotA (h ▸ hyA)
          have hzne : z ≠ w := fun h => hwNotA (h ▸ hzA)
          refine ⟨hle, y, Finset.mem_insert_of_mem hyA, z, Finset.mem_insert_of_mem hzA,
            hyz, hyN, hzN, ?_⟩
          simp only [col1, Function.update_of_ne hyne, Function.update_of_ne hzne, hcyz]
      have hdeg' : ∀ v ∈ (S \ A').erase x, D.totDegOn S v ≤ Δ := fun v hv =>
        hdeg v (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,
          (Finset.mem_erase.mp (hSA'_eq ▸ (Finset.mem_erase.mp hv).2)).2⟩)
      obtain ⟨col, hcol_A', hcol_prop⟩ :=
        ih (m - 1) (by omega) A' col1 hA'S hxA' hSA'_card hpropA' hdeg' hconn' hxfree'
      refine ⟨col, fun u huA => ?_, hcol_prop⟩
      rw [hcol_A' u (Finset.mem_insert_of_mem huA)]
      exact Function.update_of_ne (fun (h : u = w) => hwNotA (h ▸ huA)) _ _

omit [Fintype V] in
/-- **Brooks' Theorem (Regular Case `Δ ≥ 3`, `|T| > Δ + 1`, Lovász 1975):**
Every connected `Δ`-regular induced underlying graph `U(D[T])` with `Δ ≥ 3` and `|T| > Δ + 1`
admits a proper `Δ`-coloring into independent sets of `D`. -/
theorem brooks_regular_coloring (D : HoleRotation.Digraph V) {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (T : Finset V)
    (hconn : ∀ u ∈ T, ∀ v ∈ T, ureach D T u v)
    (hreg : ∀ v ∈ T, D.totDegOn T v = Δ)
    (hgt : Δ + 1 < T.card) :
    ∃ col : V → Fin Δ, ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v := by
  have hΔ1 : 1 ≤ Δ := by omega
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  -- Helper: if `S` is connected and `C ⊂ S.erase c` is nonempty edge-closed in `S.erase c`,
  -- then `c` has a neighbor in `C`.
  have hex_bdy_nbr : ∀ (S : Finset V) (c : V) (C : Finset V),
      (∀ u ∈ S, ∀ v ∈ S, ureach D S u v) →
      c ∈ S → C.Nonempty → C ⊆ S.erase c →
      (∀ u ∈ C, ∀ v ∈ S.erase c, (D.adj u v ∨ D.adj v u) → v ∈ C) →
      ∃ u ∈ C, D.adj u c ∨ D.adj c u := by
    intro S c C hSc hcS ⟨u₀, hu₀⟩ hCsub hCcl
    obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
      (ureach_iff_exists_walkLen (Finset.mem_erase.mp (hCsub hu₀)).2).mp
        (hSc u₀ (Finset.mem_erase.mp (hCsub hu₀)).2 c hcS)
    have hex_out : ∃ i ≤ k, f i ∉ C :=
      ⟨k, le_rfl, fun h => (Finset.mem_erase.mp (hCsub h)).1 hfk⟩
    let i := Nat.find hex_out
    rcases Nat.find_spec hex_out with ⟨hik, hfiNotC⟩
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      exact hfiNotC (by change f i ∈ C; rw [hi0, hf0]; exact hu₀)
    have hprevC : f (i - 1) ∈ C := by
      by_contra hnot
      exact Nat.find_min hex_out (show i - 1 < i by omega) ⟨by omega, hnot⟩
    have hadj : D.adj (f (i - 1)) (f i) ∨ D.adj (f i) (f (i - 1)) := by
      simpa [show i - 1 + 1 = i by omega] using hfstep (i - 1) (by omega)
    have hfi_eq : f i = c := by
      by_contra hne
      exact hfiNotC (hCcl (f (i - 1)) hprevC (f i) (Finset.mem_erase.mpr ⟨hne, hfS i hik⟩) hadj)
    exact ⟨f (i - 1), hprevC, hfi_eq ▸ hadj⟩
  -- Case 1: `T` has a cut vertex `x ∈ T`.
  by_cases hcut : ∃ x ∈ T, ¬ (∀ u ∈ T.erase x, ∀ v ∈ T.erase x, ureach D (T.erase x) u v)
  · rcases hcut with ⟨x, hxT, hnot_conn⟩
    push Not at hnot_conn
    rcases hnot_conn with ⟨u₀, hu₀, v₀, hv₀, huv_not⟩
    let C₁ : Finset V := (T.erase x).filter (fun w => ureach D (T.erase x) u₀ w)
    let C₂ : Finset V := (T.erase x) \ C₁
    have hu₀C₁ : u₀ ∈ C₁ := Finset.mem_filter.mpr ⟨hu₀, Relation.ReflTransGen.refl⟩
    have hv₀C₂ : v₀ ∈ C₂ := Finset.mem_sdiff.mpr ⟨hv₀, fun h => huv_not (Finset.mem_filter.mp h).2⟩
    have hC₁_sub : C₁ ⊆ T.erase x := Finset.filter_subset _ _
    have hC₂_sub : C₂ ⊆ T.erase x := Finset.sdiff_subset
    have hC₁_cl : ∀ u ∈ C₁, ∀ v ∈ T.erase x, (D.adj u v ∨ D.adj v u) → v ∈ C₁ := by
      intro u hu v hv hadj
      exact Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2
        ⟨hC₁_sub hu, hv, hadj⟩⟩
    have hC₂_cl : ∀ u ∈ C₂, ∀ v ∈ T.erase x, (D.adj u v ∨ D.adj v u) → v ∈ C₂ := by
      intro u hu v hv hadj
      refine Finset.mem_sdiff.mpr ⟨hv, fun hvC₁ => ?_⟩
      exact (Finset.mem_sdiff.mp hu).2 (hC₁_cl v hvC₁ u (hC₂_sub hu) hadj.symm)
    obtain ⟨w₁, hw₁C₁, hw₁x⟩ := hex_bdy_nbr T x C₁ hconn hxT ⟨u₀, hu₀C₁⟩ hC₁_sub hC₁_cl
    obtain ⟨w₂, hw₂C₂, hw₂x⟩ := hex_bdy_nbr T x C₂ hconn hxT ⟨v₀, hv₀C₂⟩ hC₂_sub hC₂_cl
    let S₁ : Finset V := insert x C₁
    let S₂ : Finset V := insert x C₂
    have hS₁_sub : S₁ ⊆ T := Finset.insert_subset hxT (hC₁_sub.trans (Finset.erase_subset x T))
    have hS₂_sub : S₂ ⊆ T := Finset.insert_subset hxT (hC₂_sub.trans (Finset.erase_subset x T))
    have hS₁_eq : S₁ = T \ C₂ := by
      ext z; simp only [S₁, C₂, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; simp [hxT]
      · constructor
        · rintro (rfl | hz1)
          · exact False.elim (hzx rfl)
          · exact ⟨(Finset.mem_erase.mp (hC₁_sub hz1)).2, fun h => h.2 hz1⟩
        · rintro ⟨hzT, hnot⟩
          right; by_contra hnot1; exact hnot ⟨⟨hzx, hzT⟩, hnot1⟩
    have hS₂_eq : S₂ = T \ C₁ := by
      have hx_notC₁ : x ∉ C₁ := fun h => (Finset.mem_erase.mp (hC₁_sub h)).1 rfl
      ext z; simp only [S₂, C₂, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; simp [hxT, hx_notC₁]
      · simp [hzx]
    have hS₁_conn : ∀ v ∈ S₁, ureach D S₁ v x := fun v hv => by
      rw [hS₁_eq] at hv ⊢
      refine ureach_avoid_component (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_erase.mp (hC₂_sub h)).1 rfl⟩)
        (fun u hu w hw hadj => by
          by_cases hwx : w = x
          · exact Or.inr hwx
          · exact Or.inl (hC₂_cl u hu w (Finset.mem_erase.mpr ⟨hwx, hw⟩) hadj))
        hv (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_erase.mp (hC₂_sub h)).1 rfl⟩)
        (hconn v (Finset.mem_sdiff.mp hv).1 x hxT)
    have hS₂_conn : ∀ v ∈ S₂, ureach D S₂ v x := fun v hv => by
      rw [hS₂_eq] at hv ⊢
      refine ureach_avoid_component (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_erase.mp (hC₁_sub h)).1 rfl⟩)
        (fun u hu w hw hadj => by
          by_cases hwx : w = x
          · exact Or.inr hwx
          · exact Or.inl (hC₁_cl u hu w (Finset.mem_erase.mpr ⟨hwx, hw⟩) hadj))
        hv (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_erase.mp (hC₁_sub h)).1 rfl⟩)
        (hconn v (Finset.mem_sdiff.mp hv).1 x hxT)
    have hS₁_xdeg : D.totDegOn S₁ x < Δ := by
      have hsub : D.undirNbrsOn S₁ x ⊆ (D.undirNbrsOn T x).erase w₂ := by
        intro z hz
        rcases D.mem_undirNbrsOn.mp hz with ⟨hz1, hadj⟩
        refine Finset.mem_erase.mpr ⟨fun h => ?_, D.mem_undirNbrsOn.mpr ⟨hS₁_sub hz1, hadj⟩⟩
        rw [hS₁_eq] at hz1; exact (Finset.mem_sdiff.mp hz1).2 (h ▸ hw₂C₂)
      have hw₂N : w₂ ∈ D.undirNbrsOn T x :=
        D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp (hC₂_sub hw₂C₂)).2, hw₂x.symm⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw₂N] at hcard
      have hxΔ := hreg x hxT; unfold HoleRotation.Digraph.totDegOn at hxΔ ⊢; omega
    have hS₂_xdeg : D.totDegOn S₂ x < Δ := by
      have hsub : D.undirNbrsOn S₂ x ⊆ (D.undirNbrsOn T x).erase w₁ := by
        intro z hz
        rcases D.mem_undirNbrsOn.mp hz with ⟨hz2, hadj⟩
        refine Finset.mem_erase.mpr ⟨fun h => ?_, D.mem_undirNbrsOn.mpr ⟨hS₂_sub hz2, hadj⟩⟩
        rw [hS₂_eq] at hz2; exact (Finset.mem_sdiff.mp hz2).2 (h ▸ hw₁C₁)
      have hw₁N : w₁ ∈ D.undirNbrsOn T x :=
        D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp (hC₁_sub hw₁C₁)).2, hw₁x.symm⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw₁N] at hcard
      have hxΔ := hreg x hxT; unfold HoleRotation.Digraph.totDegOn at hxΔ ⊢; omega
    obtain ⟨col₁, _, hcol₁⟩ := greedy_extend_to_root D hΔ1 S₁ (Finset.mem_insert_self x C₁)
      S₁.card ∅ (fun _ => ⟨0, by omega⟩) (Finset.empty_subset _) (Finset.notMem_empty x)
      (by simp) (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun v hv => by
        have hvT : v ∈ T := hS₁_sub (by simpa using (Finset.mem_erase.mp hv).2)
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hS₁_sub)).trans (hreg v hvT).le)
      (fun v hv => by simpa using hS₁_conn v (by simpa using hv)) (Or.inl hS₁_xdeg)
    obtain ⟨col₂, _, hcol₂⟩ := greedy_extend_to_root D hΔ1 S₂ (Finset.mem_insert_self x C₂)
      S₂.card ∅ (fun _ => ⟨0, by omega⟩) (Finset.empty_subset _) (Finset.notMem_empty x)
      (by simp) (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun v hv => by
        have hvT : v ∈ T := hS₂_sub (by simpa using (Finset.mem_erase.mp hv).2)
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hS₂_sub)).trans (hreg v hvT).le)
      (fun v hv => by simpa using hS₂_conn v (by simpa using hv)) (Or.inl hS₂_xdeg)
    let σ : Equiv.Perm (Fin Δ) := Equiv.swap (col₂ x) (col₁ x)
    let col : V → Fin Δ := fun v => if v ∈ S₁ then col₁ v else σ (col₂ v)
    refine ⟨col, fun u huT v hvT hadj => ?_⟩
    by_cases hu1 : u ∈ S₁ <;> by_cases hv1 : v ∈ S₁
    · simp only [col, hu1, hv1, ↓reduceIte]; exact hcol₁ u hu1 v hv1 hadj
    · have hux : u = x := by
        rcases Finset.mem_insert.mp hu1 with rfl | huC₁
        · rfl
        · exfalso
          have hvx : v ≠ x := fun h => hv1 (h ▸ Finset.mem_insert_self x C₁)
          exact hv1 (Finset.mem_insert_of_mem (hC₁_cl u huC₁ v (Finset.mem_erase.mpr ⟨hvx, hvT⟩) (Or.inl hadj)))
      subst hux
      have hv2 : v ∈ S₂ := by
        rw [hS₂_eq]; exact Finset.mem_sdiff.mpr ⟨hvT, fun h => hv1 (Finset.mem_insert_of_mem h)⟩
      simp only [col, hu1, hv1, ↓reduceIte]
      rw [show col₁ u = σ (col₂ u) by simp [σ]]
      exact fun heq => hcol₂ u (Finset.mem_insert_self u C₂) v hv2 hadj (σ.injective heq)
    · have hvx : v = x := by
        rcases Finset.mem_insert.mp hv1 with rfl | hvC₁
        · rfl
        · exfalso
          have hux : u ≠ x := fun h => hu1 (h ▸ Finset.mem_insert_self x C₁)
          exact hu1 (Finset.mem_insert_of_mem (hC₁_cl v hvC₁ u (Finset.mem_erase.mpr ⟨hux, huT⟩) (Or.inr hadj)))
      subst hvx
      have hu2 : u ∈ S₂ := by
        rw [hS₂_eq]; exact Finset.mem_sdiff.mpr ⟨huT, fun h => hu1 (Finset.mem_insert_of_mem h)⟩
      simp only [col, hu1, hv1, ↓reduceIte]
      rw [show col₁ v = σ (col₂ v) by simp [σ]]
      exact fun heq => hcol₂ u hu2 v (Finset.mem_insert_self v C₂) hadj (σ.injective heq)
    · have hu2 : u ∈ S₂ := by
        rw [hS₂_eq]; exact Finset.mem_sdiff.mpr ⟨huT, fun h => hu1 (Finset.mem_insert_of_mem h)⟩
      have hv2 : v ∈ S₂ := by
        rw [hS₂_eq]; exact Finset.mem_sdiff.mpr ⟨hvT, fun h => hv1 (Finset.mem_insert_of_mem h)⟩
      simp only [col, hu1, hv1, ↓reduceIte]
      exact fun heq => hcol₂ u hu2 v hv2 hadj (σ.injective heq)
  · -- Case 2: `T` is 2-connected! Find a cherry `(x, y, z)` with `T \ {y, z}` connected.
    push Not at hcut
    have hex_cherry : ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧
        y ∈ D.undirNbrsOn T x ∧ z ∈ D.undirNbrsOn T x ∧
        ¬ D.adj y z ∧ ¬ D.adj z y ∧
        ∀ v ∈ T \ {y, z}, ureach D (T \ {y, z}) v x := by
      obtain ⟨a, haT⟩ := hTne
      let T' : Finset V := T.erase a
      have hT'_conn : ∀ u ∈ T', ∀ v ∈ T', ureach D T' u v := hcut a haT
      let IsSep (c : V) (C : Finset V) : Prop :=
        c ∈ T' ∧ C.Nonempty ∧ C ⊂ T'.erase c ∧
          ∀ u ∈ C, ∀ v ∈ T'.erase c, (D.adj u v ∨ D.adj v u) → v ∈ C
      by_cases hsep : ∃ c : V, ∃ C : Finset V, IsSep c C
      · -- Subcase 2b: `T' = T.erase a` has a cut vertex!
        let sepPairs : Finset (V × Finset V) := (T' ×ˢ T'.powerset).filter (fun p => IsSep p.1 p.2)
        have hsep_ne : sepPairs.Nonempty := by
          rcases hsep with ⟨c, C, hC⟩
          exact ⟨(c, C), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hC.1, Finset.mem_powerset.mpr (hC.2.2.1.subset.trans (Finset.erase_subset c T'))⟩, hC⟩⟩
        obtain ⟨⟨c₁, C₁⟩, hC₁_mem, hC₁_min⟩ := Finset.exists_min_image sepPairs (fun p => p.2.card) hsep_ne
        have hC₁ : IsSep c₁ C₁ := (Finset.mem_filter.mp hC₁_mem).2
        have hC₁_notcut : ∀ y ∈ C₁, ∀ u ∈ T'.erase y, ∀ v ∈ T'.erase y, ureach D (T'.erase y) u v := by
          intro y hyC₁
          by_contra hnc; push Not at hnc
          have hyT' : y ∈ T' := (Finset.mem_erase.mp (hC₁.2.2.1.subset hyC₁)).2
          have hc₁_ne_y : c₁ ≠ y := (Finset.mem_erase.mp (hC₁.2.2.1.subset hyC₁)).1.symm
          have hc₁_Ty : c₁ ∈ T'.erase y := Finset.mem_erase.mpr ⟨hc₁_ne_y, hC₁.1⟩
          let D₀ : Finset V := (T'.erase y).filter (fun w => ureach D (T'.erase y) c₁ w)
          let D₁ : Finset V := (T'.erase y) \ D₀
          have hD₁_ne : D₁.Nonempty := by
            rcases hnc with ⟨u, hu, v, hv, huv⟩
            by_cases hu0 : u ∈ D₀
            · refine ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun hv0 => huv ?_⟩⟩
              exact (ureach_symm (Finset.mem_filter.mp hu0).2).trans (Finset.mem_filter.mp hv0).2
            · exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, hu0⟩⟩
          have hrest_in_D₀ : T' \ C₁ ⊆ D₀ := by
            intro w hw
            have hw_Ty : w ∈ T'.erase y :=
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hyC₁), (Finset.mem_sdiff.mp hw).1⟩
            refine Finset.mem_filter.mpr ⟨hw_Ty, ureach_mono (fun z hz =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hyC₁), (Finset.mem_sdiff.mp hz).1⟩) ?_⟩
            exact ureach_avoid_component (Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => (Finset.mem_erase.mp (hC₁.2.2.1.subset h)).1 rfl⟩)
              (fun u hu z hz hadj => by
                by_cases hzc : z = c₁
                · exact Or.inr hzc
                · exact Or.inl (hC₁.2.2.2 u hu z (Finset.mem_erase.mpr ⟨hzc, hz⟩) hadj))
              (Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => (Finset.mem_erase.mp (hC₁.2.2.1.subset h)).1 rfl⟩)
              hw (hT'_conn c₁ hC₁.1 w (Finset.mem_sdiff.mp hw).1)
          have hD₁_sub : D₁ ⊆ C₁.erase y := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwTy, hwNot0⟩
            refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwTy).1, ?_⟩
            by_contra hnotC₁
            exact hwNot0 (hrest_in_D₀ (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwTy).2, hnotC₁⟩))
          have hD₁_sep : IsSep y D₁ := by
            refine ⟨hyT', hD₁_ne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩, ?_⟩
            · have hc₁_D₁ : c₁ ∈ D₁ := hEq.symm ▸ hc₁_Ty
              exact (Finset.mem_sdiff.mp hc₁_D₁).2 (Finset.mem_filter.mpr ⟨hc₁_Ty, Relation.ReflTransGen.refl⟩)
            · intro u hu v hv hadj
              refine Finset.mem_sdiff.mpr ⟨hv, fun hv0 => (Finset.mem_sdiff.mp hu).2 ?_⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,
                Relation.ReflTransGen.tail (Finset.mem_filter.mp hv0).2 ⟨hv, (Finset.mem_sdiff.mp hu).1, hadj.symm⟩⟩
          have hD₁_mem : (y, D₁) ∈ sepPairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hyT', Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset y T'))⟩, hD₁_sep⟩
          have hle := hC₁_min (y, D₁) hD₁_mem
          have hlt : D₁.card < C₁.card := (Finset.card_le_card hD₁_sub).trans_lt (Finset.card_erase_lt_of_mem hyC₁)
          dsimp only at hle; omega
        -- Pick minimal `(c₂, C₂)` with `IsSep c₂ C₂`, `c₂ ∉ C₁`, `Disjoint C₁ C₂`.
        let sep2 : Finset (V × Finset V) :=
          sepPairs.filter (fun p => p.1 ∉ C₁ ∧ Disjoint C₁ p.2)
        have hsep2_ne : sep2.Nonempty := by
          let B₁ : Finset V := (T'.erase c₁) \ C₁
          have hB₁_ne : B₁.Nonempty := Finset.sdiff_nonempty.mpr fun h => hC₁.2.2.1.not_subset h
          have hB₁_sep : IsSep c₁ B₁ := by
            refine ⟨hC₁.1, hB₁_ne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩, ?_⟩
            · obtain ⟨u, hu⟩ := hC₁.2.1
              have huB₁ : u ∈ B₁ := hEq.symm ▸ hC₁.2.2.1.subset hu
              exact (Finset.mem_sdiff.mp huB₁).2 hu
            · intro u hu v hv hadj
              refine Finset.mem_sdiff.mpr ⟨hv, fun hvC₁ => ?_⟩
              exact (Finset.mem_sdiff.mp hu).2 (hC₁.2.2.2 v hvC₁ u (Finset.mem_sdiff.mp hu).1 hadj.symm)
          refine ⟨(c₁, B₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hC₁.1, Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset c₁ T'))⟩, hB₁_sep⟩,
            fun h => (Finset.mem_erase.mp (hC₁.2.2.1.subset h)).1 rfl, Finset.disjoint_sdiff⟩⟩
        obtain ⟨⟨c₂, C₂⟩, hC₂_mem, hC₂_min⟩ := Finset.exists_min_image sep2 (fun p => p.2.card) hsep2_ne
        have hC₂ : IsSep c₂ C₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hC₂_mem).1).2
        have hc₂_notC₁ : c₂ ∉ C₁ := (Finset.mem_filter.mp hC₂_mem).2.1
        have hdisj_C₁C₂ : Disjoint C₁ C₂ := (Finset.mem_filter.mp hC₂_mem).2.2
        have hc₁_notC₂ : c₁ ∉ C₂ := by
          intro hc₁C₂
          obtain ⟨u, huC₁, huc₁⟩ := hex_bdy_nbr T' c₁ C₁ hT'_conn hC₁.1 hC₁.2.1 hC₁.2.2.1.subset hC₁.2.2.2
          have hu_Tc₂ : u ∈ T'.erase c₂ := Finset.mem_erase.mpr
            ⟨fun h => hc₂_notC₁ (h ▸ huC₁), (Finset.mem_erase.mp (hC₁.2.2.1.subset huC₁)).2⟩
          exact Finset.disjoint_left.mp hdisj_C₁C₂ huC₁ (hC₂.2.2.2 c₁ hc₁C₂ u hu_Tc₂ huc₁.symm)
        have hC₂_notcut : ∀ z ∈ C₂, ∀ u ∈ T'.erase z, ∀ v ∈ T'.erase z, ureach D (T'.erase z) u v := by
          intro z hzC₂
          by_contra hnc; push Not at hnc
          have hzT' : z ∈ T' := (Finset.mem_erase.mp (hC₂.2.2.1.subset hzC₂)).2
          have hc₂_ne_z : c₂ ≠ z := (Finset.mem_erase.mp (hC₂.2.2.1.subset hzC₂)).1.symm
          have hc₂_Tz : c₂ ∈ T'.erase z := Finset.mem_erase.mpr ⟨hc₂_ne_z, hC₂.1⟩
          let D₀ : Finset V := (T'.erase z).filter (fun w => ureach D (T'.erase z) c₂ w)
          let D₁ : Finset V := (T'.erase z) \ D₀
          have hD₁_ne : D₁.Nonempty := by
            rcases hnc with ⟨u, hu, v, hv, huv⟩
            by_cases hu0 : u ∈ D₀
            · refine ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun hv0 => huv ?_⟩⟩
              exact (ureach_symm (Finset.mem_filter.mp hu0).2).trans (Finset.mem_filter.mp hv0).2
            · exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, hu0⟩⟩
          have hrest_in_D₀ : T' \ C₂ ⊆ D₀ := by
            intro w hw
            have hw_Tz : w ∈ T'.erase z :=
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hzC₂), (Finset.mem_sdiff.mp hw).1⟩
            refine Finset.mem_filter.mpr ⟨hw_Tz, ureach_mono (fun q hq =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hzC₂), (Finset.mem_sdiff.mp hq).1⟩) ?_⟩
            exact ureach_avoid_component (Finset.mem_sdiff.mpr ⟨hC₂.1, fun h => (Finset.mem_erase.mp (hC₂.2.2.1.subset h)).1 rfl⟩)
              (fun u hu q hq hadj => by
                by_cases hqc : q = c₂
                · exact Or.inr hqc
                · exact Or.inl (hC₂.2.2.2 u hu q (Finset.mem_erase.mpr ⟨hqc, hq⟩) hadj))
              (Finset.mem_sdiff.mpr ⟨hC₂.1, fun h => (Finset.mem_erase.mp (hC₂.2.2.1.subset h)).1 rfl⟩)
              hw (hT'_conn c₂ hC₂.1 w (Finset.mem_sdiff.mp hw).1)
          have hD₁_sub : D₁ ⊆ C₂.erase z := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwTz, hwNot0⟩
            refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwTz).1, ?_⟩
            by_contra hnotC₂
            exact hwNot0 (hrest_in_D₀ (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwTz).2, hnotC₂⟩))
          have hD₁_sep : IsSep z D₁ := by
            refine ⟨hzT', hD₁_ne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩, ?_⟩
            · have hc₂_D₁ : c₂ ∈ D₁ := hEq.symm ▸ hc₂_Tz
              exact (Finset.mem_sdiff.mp hc₂_D₁).2 (Finset.mem_filter.mpr ⟨hc₂_Tz, Relation.ReflTransGen.refl⟩)
            · intro u hu v hv hadj
              refine Finset.mem_sdiff.mpr ⟨hv, fun hv0 => (Finset.mem_sdiff.mp hu).2 ?_⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,
                Relation.ReflTransGen.tail (Finset.mem_filter.mp hv0).2 ⟨hv, (Finset.mem_sdiff.mp hu).1, hadj.symm⟩⟩
          have hD₁_mem : (z, D₁) ∈ sep2 := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hzT', Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset z T'))⟩, hD₁_sep⟩,
              Finset.disjoint_right.mp hdisj_C₁C₂ hzC₂,
              hdisj_C₁C₂.mono_right (hD₁_sub.trans (Finset.erase_subset z C₂))⟩
          have hle := hC₂_min (z, D₁) hD₁_mem
          have hlt : D₁.card < C₂.card := (Finset.card_le_card hD₁_sub).trans_lt (Finset.card_erase_lt_of_mem hzC₂)
          dsimp only at hle; omega
        -- Since `T` is 2-connected, `a` has neighbors `y ∈ C₁` and `z ∈ C₂`!
        have hex_a_nbr : ∀ c C, IsSep c C → ∃ y ∈ C, D.adj y a ∨ D.adj a y := by
          intro c C hC
          have hcT : c ∈ T := (Finset.mem_erase.mp hC.1).2
          have ha_Tc : a ∈ T.erase c := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hC.1).1.symm, haT⟩
          obtain ⟨u₀, hu₀⟩ := hC.2.1
          have hu₀_Tc : u₀ ∈ T.erase c :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hC.2.2.1.subset hu₀)).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp (hC.2.2.1.subset hu₀)).2).2⟩
          obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
            (ureach_iff_exists_walkLen hu₀_Tc).mp (hcut c hcT u₀ hu₀_Tc a ha_Tc)
          have hex_out : ∃ i ≤ k, f i ∉ C :=
            ⟨k, le_rfl, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hC.2.2.1.subset h)).2).1 hfk⟩
          let i := Nat.find hex_out
          rcases Nat.find_spec hex_out with ⟨hik, hfiNotC⟩
          have hi_pos : 0 < i := by
            by_contra h0; have hi0 : i = 0 := by omega
            exact hfiNotC (by change f i ∈ C; rw [hi0, hf0]; exact hu₀)
          have hprevC : f (i - 1) ∈ C := by
            by_contra hnot
            exact Nat.find_min hex_out (show i - 1 < i by omega) ⟨by omega, hnot⟩
          have hadj : D.adj (f (i - 1)) (f i) ∨ D.adj (f i) (f (i - 1)) := by
            simpa [show i - 1 + 1 = i by omega] using hfstep (i - 1) (by omega)
          have hfi_a : f i = a := by
            by_contra hnea
            have hfi_Tc : f i ∈ T'.erase c :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hfS i hik)).1,
                Finset.mem_erase.mpr ⟨hnea, (Finset.mem_erase.mp (hfS i hik)).2⟩⟩
            exact hfiNotC (hC.2.2.2 (f (i - 1)) hprevC (f i) hfi_Tc hadj)
          exact ⟨f (i - 1), hprevC, hfi_a ▸ hadj⟩
        obtain ⟨y, hyC₁, hya⟩ := hex_a_nbr c₁ C₁ hC₁
        obtain ⟨z, hzC₂, hza⟩ := hex_a_nbr c₂ C₂ hC₂
        have hyT' : y ∈ T' := (Finset.mem_erase.mp (hC₁.2.2.1.subset hyC₁)).2
        have hzT' : z ∈ T' := (Finset.mem_erase.mp (hC₂.2.2.1.subset hzC₂)).2
        have hyT : y ∈ T := (Finset.mem_erase.mp hyT').2
        have hzT : z ∈ T := (Finset.mem_erase.mp hzT').2
        have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hdisj_C₁C₂ hyC₁ (h ▸ hzC₂)
        have hno_yz : ¬ D.adj y z ∧ ¬ D.adj z y := by
          have hz_Tc₁ : z ∈ T'.erase c₁ := Finset.mem_erase.mpr ⟨fun h => hc₁_notC₂ (h ▸ hzC₂), hzT'⟩
          exact ⟨fun h => Finset.disjoint_left.mp hdisj_C₁C₂ (hC₁.2.2.2 y hyC₁ z hz_Tc₁ (Or.inl h)) hzC₂,
            fun h => Finset.disjoint_left.mp hdisj_C₁C₂ (hC₁.2.2.2 y hyC₁ z hz_Tc₁ (Or.inr h)) hzC₂⟩
        -- Prove `T \ {y, z}` is connected!
        let Srem : Finset V := T \ {y, z}
        let M : Finset V := T' \ (C₁ ∪ C₂)
        have hc₁M : c₁ ∈ M := Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact (Finset.mem_erase.mp (hC₁.2.2.1.subset h1)).1 rfl
          · exact hc₁_notC₂ h2⟩
        have hc₂M : c₂ ∈ M := Finset.mem_sdiff.mpr ⟨hC₂.1, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hc₂_notC₁ h1
          · exact (Finset.mem_erase.mp (hC₂.2.2.1.subset h2)).1 rfl⟩
        have hM_sub : M ⊆ Srem := fun v hv => by
          rcases Finset.mem_sdiff.mp hv with ⟨hvT', hvNot⟩
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hvT').2, fun h => ?_⟩
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact hvNot (Finset.mem_union_left C₂ hyC₁)
          · exact hvNot (Finset.mem_union_right C₁ (Finset.mem_singleton.mp h1 ▸ hzC₂))
        have hM_conn : ∀ u ∈ M, ∀ v ∈ M, ureach D M u v := by
          have hT1_conn : ∀ u ∈ T' \ C₁, ∀ v ∈ T' \ C₁, ureach D (T' \ C₁) u v := fun u hu v hv =>
            ureach_avoid_component (Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => (Finset.mem_erase.mp (hC₁.2.2.1.subset h)).1 rfl⟩)
              (fun p hp q hq hadj => by
                by_cases hqc : q = c₁; exact Or.inr hqc
                exact Or.inl (hC₁.2.2.2 p hp q (Finset.mem_erase.mpr ⟨hqc, hq⟩) hadj))
              hu hv (hT'_conn u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
          have hM_eq : M = (T' \ C₁) \ C₂ := by
            ext v; simp only [M, Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
          intro u hu v hv
          rw [hM_eq] at hu hv ⊢
          refine ureach_avoid_component
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hC₂.1, hc₂_notC₁⟩,
              fun h => (Finset.mem_erase.mp (hC₂.2.2.1.subset h)).1 rfl⟩)
            (fun p hp q hq hadj => by
              by_cases hqc : q = c₂; exact Or.inr hqc
              exact Or.inl (hC₂.2.2.2 p hp q (Finset.mem_erase.mpr ⟨hqc, (Finset.mem_sdiff.mp hq).1⟩) hadj))
            hu hv (hT1_conn u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
        have hreach_c1_in_Srem : ∀ v ∈ T' \ {y, z}, ureach D Srem v c₁ := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvT', hvNotYZ⟩
          have hvy : v ≠ y := fun h => hvNotYZ (by rw [h]; exact Finset.mem_insert_self y _)
          have hvz : v ≠ z := fun h => hvNotYZ (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
          by_cases hvC₁ : v ∈ C₁
          · have hsub1 : insert c₁ (C₁.erase y) ⊆ Srem := by
              intro q hq
              rcases Finset.mem_insert.mp hq with rfl | hq1
              · exact hM_sub hc₁M
              · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hC₁.2.2.1.subset (Finset.mem_erase.mp hq1).2)).2).2, fun h => ?_⟩
                rcases Finset.mem_insert.mp h with rfl | h1
                · exact (Finset.mem_erase.mp hq1).1 rfl
                · exact Finset.disjoint_left.mp hdisj_C₁C₂ (Finset.mem_erase.mp hq1).2 (Finset.mem_singleton.mp h1 ▸ hzC₂)
            have hc₁_Ty : c₁ ∈ T'.erase y := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp (hC₁.2.2.1.subset hyC₁)).1.symm, hC₁.1⟩
            have hv_Ty : v ∈ T'.erase y := Finset.mem_erase.mpr ⟨hvy, hvT'⟩
            obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
              (ureach_iff_exists_walkLen hv_Ty).mp (hC₁_notcut y hyC₁ v hv_Ty c₁ hc₁_Ty)
            have hex_c : ∃ i ≤ k, f i = c₁ := ⟨k, le_rfl, hfk⟩
            let i := Nat.find hex_c
            rcases Nat.find_spec hex_c with ⟨hik, hfic⟩
            have hall : ∀ j ≤ i, f j ∈ insert c₁ (C₁.erase y) := by
              intro j hj
              induction j with
              | zero => rw [hf0]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvy, hvC₁⟩)
              | succ j' ihj =>
                by_cases hEq : j' + 1 = i
                · rw [hEq, hfic]; exact Finset.mem_insert_self c₁ _
                · have hj'_ne : f j' ≠ c₁ := fun h => Nat.find_min hex_c (show j' < i by omega) ⟨by omega, h⟩
                  have hj'_C₁ : f j' ∈ C₁ := (Finset.mem_erase.mp ((Finset.mem_insert.mp (ihj (by omega))).resolve_left hj'_ne)).2
                  have hnext_ne : f (j' + 1) ≠ c₁ := fun h => Nat.find_min hex_c (show j' + 1 < i by omega) ⟨by omega, h⟩
                  have hnext_Tc₁ : f (j' + 1) ∈ T'.erase c₁ :=
                    Finset.mem_erase.mpr ⟨hnext_ne, (Finset.mem_erase.mp (hfS (j' + 1) (by omega))).2⟩
                  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                    ⟨(Finset.mem_erase.mp (hfS (j' + 1) (by omega))).1,
                      hC₁.2.2.2 (f j') hj'_C₁ (f (j' + 1)) hnext_Tc₁ (hfstep j' (by omega))⟩)
            have hreach_sub : ureach D (insert c₁ (C₁.erase y)) v c₁ :=
              (ureach_iff_exists_walkLen (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvy, hvC₁⟩))).mpr
                ⟨i, f, hf0, hfic, hall, fun j hj => hfstep j (by omega)⟩
            exact ureach_mono hsub1 hreach_sub
          · by_cases hvC₂ : v ∈ C₂
            · have hsub2 : insert c₂ (C₂.erase z) ⊆ Srem := by
                intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hq2
                · exact hM_sub hc₂M
                · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hC₂.2.2.1.subset (Finset.mem_erase.mp hq2).2)).2).2, fun h => ?_⟩
                  rcases Finset.mem_insert.mp h with rfl | h1
                  · exact Finset.disjoint_left.mp hdisj_C₁C₂ hyC₁ (Finset.mem_erase.mp hq2).2
                  · exact (Finset.mem_erase.mp hq2).1 (Finset.mem_singleton.mp h1)
              have hc₂_Tz : c₂ ∈ T'.erase z := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp (hC₂.2.2.1.subset hzC₂)).1.symm, hC₂.1⟩
              have hv_Tz : v ∈ T'.erase z := Finset.mem_erase.mpr ⟨hvz, hvT'⟩
              obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
                (ureach_iff_exists_walkLen hv_Tz).mp (hC₂_notcut z hzC₂ v hv_Tz c₂ hc₂_Tz)
              have hex_c : ∃ i ≤ k, f i = c₂ := ⟨k, le_rfl, hfk⟩
              let i := Nat.find hex_c
              rcases Nat.find_spec hex_c with ⟨hik, hfic⟩
              have hall : ∀ j ≤ i, f j ∈ insert c₂ (C₂.erase z) := by
                intro j hj
                induction j with
                | zero => rw [hf0]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvz, hvC₂⟩)
                | succ j' ihj =>
                  by_cases hEq : j' + 1 = i
                  · rw [hEq, hfic]; exact Finset.mem_insert_self c₂ _
                  · have hj'_ne : f j' ≠ c₂ := fun h => Nat.find_min hex_c (show j' < i by omega) ⟨by omega, h⟩
                    have hj'_C₂ : f j' ∈ C₂ := (Finset.mem_erase.mp ((Finset.mem_insert.mp (ihj (by omega))).resolve_left hj'_ne)).2
                    have hnext_ne : f (j' + 1) ≠ c₂ := fun h => Nat.find_min hex_c (show j' + 1 < i by omega) ⟨by omega, h⟩
                    have hnext_Tc₂ : f (j' + 1) ∈ T'.erase c₂ :=
                      Finset.mem_erase.mpr ⟨hnext_ne, (Finset.mem_erase.mp (hfS (j' + 1) (by omega))).2⟩
                    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                      ⟨(Finset.mem_erase.mp (hfS (j' + 1) (by omega))).1,
                        hC₂.2.2.2 (f j') hj'_C₂ (f (j' + 1)) hnext_Tc₂ (hfstep j' (by omega))⟩)
              have hreach_c2 : ureach D Srem v c₂ := ureach_mono hsub2
                ((ureach_iff_exists_walkLen (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvz, hvC₂⟩))).mpr
                  ⟨i, f, hf0, hfic, hall, fun j hj => hfstep j (by omega)⟩)
              exact hreach_c2.trans (ureach_mono hM_sub (hM_conn c₂ hc₂M c₁ hc₁M))
            · have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hvT', fun h => by
                rcases Finset.mem_union.mp h with h1 | h2; exact hvC₁ h1; exact hvC₂ h2⟩
              exact ureach_mono hM_sub (hM_conn v hvM c₁ hc₁M)
        -- Since `totDegOn T a = Δ ≥ 3`, `a` has a neighbor `w ∈ T' \ {y, z}`!
        have hex_w : ∃ w ∈ T' \ {y, z}, D.adj a w ∨ D.adj w a := by
          have hsub : D.undirNbrsOn T a \ {y, z} ⊆ T' \ {y, z} := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNot⟩
            rcases D.mem_undirNbrsOn.mp hwN with ⟨hwT, hadj⟩
            have hwa : w ≠ a := by rintro rfl; rcases hadj with h | h <;> exact D.loopless w h
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwa, hwT⟩, hwNot⟩
          have hpos : 0 < (D.undirNbrsOn T a \ {y, z}).card := by
            have h1 := Finset.card_sdiff_add_card_inter (D.undirNbrsOn T a) {y, z}
            have h2 : (D.undirNbrsOn T a ∩ {y, z}).card ≤ ({y, z} : Finset V).card :=
              Finset.card_le_card Finset.inter_subset_right
            have h3 : ({y, z} : Finset V).card = 2 := Finset.card_pair hyz
            have h4 : (D.undirNbrsOn T a).card = Δ := hreg a haT
            omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          exact ⟨w, hsub hw, (D.mem_undirNbrsOn.mp (Finset.mem_sdiff.mp hw).1).2⟩
        rcases hex_w with ⟨w, hw, haw⟩
        have haSrem : a ∈ Srem := Finset.mem_sdiff.mpr ⟨haT, fun h => by
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact (Finset.mem_erase.mp hyT').1 rfl
          · exact (Finset.mem_erase.mp hzT').1 (Finset.mem_singleton.mp h1).symm⟩
        have hwSrem : w ∈ Srem := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2, (Finset.mem_sdiff.mp hw).2⟩
        have hc1_a : ureach D Srem c₁ a :=
          (ureach_symm (hreach_c1_in_Srem w hw)).trans
            (Relation.ReflTransGen.single ⟨hwSrem, haSrem, haw.symm⟩)
        refine ⟨a, haT, y, hyT, z, hzT, hyz,
          D.mem_undirNbrsOn.mpr ⟨hyT, hya.symm⟩, D.mem_undirNbrsOn.mpr ⟨hzT, hza.symm⟩,
          hno_yz.1, hno_yz.2, fun v hv => ?_⟩
        by_cases hva : v = a
        · rw [hva]; exact Relation.ReflTransGen.refl
        · have hv' : v ∈ T' \ {y, z} := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hva, (Finset.mem_sdiff.mp hv).1⟩, (Finset.mem_sdiff.mp hv).2⟩
          exact (hreach_c1_in_Srem v hv').trans hc1_a
      · -- Subcase 2a: `T' = T.erase a` is 2-connected! Pick non-neighbor `b` of `a` at distance 2.
        have hT'_2conn : ∀ c ∈ T', ∀ u ∈ T'.erase c, ∀ v ∈ T'.erase c, ureach D (T'.erase c) u v := by
          intro c hcT'
          by_contra hnc; push Not at hnc
          rcases hnc with ⟨u, hu, v, hv, huv⟩
          let C : Finset V := (T'.erase c).filter (fun w => ureach D (T'.erase c) u w)
          apply hsep
          refine ⟨c, C, hcT', ⟨u, Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq => ?_⟩,
            fun p hp q hq hadj => Finset.mem_filter.mpr ⟨hq,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hp).2 ⟨Finset.filter_subset _ _ hp, hq, hadj⟩⟩⟩
          exact huv (Finset.mem_filter.mp (hEq.symm ▸ hv)).2
        let NonNbrs : Finset V := T' \ D.undirNbrsOn T a
        have hNN_ne : NonNbrs.Nonempty := by
          have hpos : 0 < NonNbrs.card := by
            have h1 : NonNbrs.card + (T' ∩ D.undirNbrsOn T a).card = T'.card :=
              Finset.card_sdiff_add_card_inter T' (D.undirNbrsOn T a)
            have h2 : (T' ∩ D.undirNbrsOn T a).card ≤ (D.undirNbrsOn T a).card :=
              Finset.card_le_card Finset.inter_subset_right
            have h3 : T'.card = T.card - 1 := Finset.card_erase_of_mem haT
            have h4 : (D.undirNbrsOn T a).card = Δ := hreg a haT
            omega
          exact Finset.card_pos.mp hpos
        obtain ⟨b₀, hb₀⟩ := hNN_ne
        have hb₀T : b₀ ∈ T := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb₀).1).2
        obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ := (ureach_iff_exists_walkLen haT).mp (hconn a haT b₀ hb₀T)
        have hex_nn : ∃ i ≤ k, f i ∈ NonNbrs := ⟨k, le_rfl, hfk.symm ▸ hb₀⟩
        let i := Nat.find hex_nn
        rcases Nat.find_spec hex_nn with ⟨hik, hfiNN⟩
        have hfiT' : f i ∈ T' := (Finset.mem_sdiff.mp hfiNN).1
        have hfi_ne_a : f i ≠ a := (Finset.mem_erase.mp hfiT').1
        have hfi_notN : f i ∉ D.undirNbrsOn T a := (Finset.mem_sdiff.mp hfiNN).2
        have hi2 : 2 ≤ i := by
          by_contra hlt
          have hcases : i = 0 ∨ i = 1 := by omega
          rcases hcases with hi0 | hi1
          · exact hfi_ne_a (by rw [hi0, hf0])
          · exact hfi_notN (D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2,
              by rw [hi1, ← hf0]; exact hfstep 0 (by omega)⟩)
        let x := f (i - 1)
        let b := f i
        have hxNotNN : x ∉ NonNbrs := fun h => Nat.find_min hex_nn (show i - 1 < i by omega) ⟨by omega, h⟩
        have hxT : x ∈ T := hfS (i - 1) (by omega)
        have hxb : D.adj x b ∨ D.adj b x := by
          simpa [x, b, show i - 1 + 1 = i by omega] using hfstep (i - 1) (by omega)
        have hxa_ne : x ≠ a := by
          intro h; rw [h] at hxb
          exact hfi_notN (D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2, hxb⟩)
        have hxN_a : x ∈ D.undirNbrsOn T a := by
          by_contra hnot
          exact hxNotNN (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxa_ne, hxT⟩, hnot⟩)
        have hx_ne_b : x ≠ b := by
          intro h; rw [h] at hxb; rcases hxb with h1 | h1 <;> exact D.loopless b h1
        have hrem_eq : T \ {a, b} = T'.erase b := by
          ext v; simp only [T', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]; tauto
        refine ⟨x, hxT, a, haT, b, (Finset.mem_erase.mp hfiT').2, hfi_ne_a.symm,
          D.mem_undirNbrsOn.mpr ⟨haT, (D.mem_undirNbrsOn.mp hxN_a).2.symm⟩,
          D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2, hxb⟩,
          fun h => hfi_notN (D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2, Or.inl h⟩),
          fun h => hfi_notN (D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2, Or.inr h⟩),
          fun v hv => ?_⟩
        rw [hrem_eq] at hv ⊢
        exact hT'_2conn b hfiT' v hv x (Finset.mem_erase.mpr ⟨hx_ne_b, Finset.mem_erase.mpr ⟨hxa_ne, hxT⟩⟩)
    -- Apply `greedy_extend_to_root` with cherry `(x, y, z)` and `A = {y, z}`!
    rcases hex_cherry with ⟨x, hxT, y, hyT, z, hzT, hyz, hyN, hzN, hnoyz, hnozy, hrem_conn⟩
    have hx_notA : x ∉ ({y, z} : Finset V) := by
      intro h; rcases Finset.mem_insert.mp h with rfl | h1
      · rcases (D.mem_undirNbrsOn.mp hyN).2 with h | h <;> exact D.loopless x h
      · rw [Finset.mem_singleton.mp h1] at hzN
        rcases (D.mem_undirNbrsOn.mp hzN).2 with h | h <;> exact D.loopless z h
    have hA_sub : ({y, z} : Finset V) ⊆ T := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | h1
      · exact hyT
      · rw [Finset.mem_singleton.mp h1]; exact hzT
    obtain ⟨col, _, hcol⟩ := greedy_extend_to_root D hΔ1 T hxT (T \ {y, z}).card {y, z}
      (fun _ => ⟨0, by omega⟩) hA_sub hx_notA rfl
      (fun u hu v hv hadj => by
        rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact False.elim (D.loopless _ hadj)
        · exact False.elim (hnoyz (Finset.mem_singleton.mp hv1 ▸ hadj))
        · exact False.elim (hnozy (Finset.mem_singleton.mp hu1 ▸ hadj))
        · rw [Finset.mem_singleton.mp hu1, Finset.mem_singleton.mp hv1] at hadj
          exact False.elim (D.loopless z hadj))
      (fun v hv => (hreg v (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).1).le)
      hrem_conn
      (Or.inr ⟨(hreg x hxT).le, y, Finset.mem_insert_self y _, z,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self z), hyz, hyN, hzN, rfl⟩)
    exact ⟨col, hcol⟩

/-- Predicate: `T` admits a probability distribution over its hereditarily kernel-perfect subsets
covering every vertex of `T` with marginal probability at least `p`. -/
private def HasKPCoverProb (D : HoleRotation.Digraph V) (T : Finset V) (p : ℝ) : Prop :=
  ∃ μ : Finset V → ℝ,
    HoleRotation.Digraph.IsProbDist (T.powerset.filter D.IsKernelPerfect) μ ∧
    ∀ v ∈ T, p ≤ ∑ K ∈ T.powerset.filter D.IsKernelPerfect, (if v ∈ K then μ K else 0)

omit [Fintype V] in
/-- Out-closed product closure of `HasKPCoverProb`: if `C ⊆ T` has no arcs into `T \ C`,
and both `C` and `T \ C` have `HasKPCoverProb` at floor `p`, then so does `T`. -/
private lemma hasKPCoverProb_of_outClosed (D : HoleRotation.Digraph V) {T C : Finset V} {p : ℝ}
    (hCT : C ⊆ T) (hno : ∀ u ∈ C, ∀ v ∈ T \ C, ¬ D.adj u v)
    (hC : HasKPCoverProb D C p) (hR : HasKPCoverProb D (T \ C) p) :
    HasKPCoverProb D T p := by
  let R : Finset V := T \ C
  let KP (S : Finset V) : Finset (Finset V) := S.powerset.filter D.IsKernelPerfect
  rcases hC with ⟨μ₁, hμ₁_prob, hμ₁_cov⟩
  rcases hR with ⟨μ₂, hμ₂_prob, hμ₂_cov⟩
  let μ : Finset V → ℝ := fun K => if K ∈ KP T then μ₁ (K ∩ C) * μ₂ (K ∩ R) else 0
  have hdisj_CR : Disjoint C R := Finset.disjoint_sdiff
  have hCR_eq : C ∪ R = T := Finset.union_sdiff_of_subset hCT
  have hpair_mem : ∀ K₁ ∈ KP C, ∀ K₂ ∈ KP R, K₁ ∪ K₂ ∈ KP T := by
    intro K₁ h1 K₂ h2
    rcases Finset.mem_filter.mp h1 with ⟨h1s, h1kp⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2s, h2kp⟩
    have h1C : K₁ ⊆ C := Finset.mem_powerset.mp h1s
    have h2R : K₂ ⊆ R := Finset.mem_powerset.mp h2s
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (h1C.trans hCT) (h2R.trans Finset.sdiff_subset)), ?_⟩
    exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D h1kp h2kp
      (fun u hu v hv => hno u (h1C hu) v (h2R hv))
  have hpair_inter1 : ∀ K₁ ∈ KP C, ∀ K₂ ∈ KP R, (K₁ ∪ K₂) ∩ C = K₁ := by
    intro K₁ h1 K₂ h2
    have h1C : K₁ ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    have h2R : K₂ ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxC⟩ => hx.resolve_right (fun hx2 => Finset.disjoint_left.mp hdisj_CR hxC (h2R hx2)),
      fun hx1 => ⟨Or.inl hx1, h1C hx1⟩⟩
  have hpair_inter2 : ∀ K₁ ∈ KP C, ∀ K₂ ∈ KP R, (K₁ ∪ K₂) ∩ R = K₂ := by
    intro K₁ h1 K₂ h2
    have h1C : K₁ ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    have h2R : K₂ ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxR⟩ => hx.resolve_left (fun hx1 => Finset.disjoint_left.mp hdisj_CR (h1C hx1) hxR),
      fun hx2 => ⟨Or.inr hx2, h2R hx2⟩⟩
  have hK_split : ∀ K ∈ KP T, (K ∩ C) ∪ (K ∩ R) = K := by
    intro K hK
    have hKT : K ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    rw [← Finset.inter_union_distrib_left, hCR_eq, Finset.inter_eq_left.mpr hKT]
  have hsum_eq : ∀ (P : Finset V → Prop),
      ∑ K ∈ KP T, (if P K then μ K else 0) =
      ∑ K₁ ∈ KP C, ∑ K₂ ∈ KP R, (if P (K₁ ∪ K₂) then μ₁ K₁ * μ₂ K₂ else 0) := by
    intro P
    let img : Finset (Finset V) := (KP C ×ˢ KP R).image (fun p => p.1 ∪ p.2)
    have himg_sub : img ⊆ KP T := by
      intro K hK; rcases Finset.mem_image.mp hK with ⟨⟨K₁, K₂⟩, h12, rfl⟩
      rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
      exact hpair_mem K₁ h1 K₂ h2
    have hzero_out : ∀ K ∈ KP T, K ∉ img → (if P K then μ K else 0) = 0 := by
      intro K hK hnot
      split_ifs with hP
      · simp only [μ, hK, ↓reduceIte]
        have hnotBoth : ¬ (K ∩ C ∈ KP C ∧ K ∩ R ∈ KP R) := by
          rintro ⟨h1, h2⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨(K ∩ C, K ∩ R), Finset.mem_product.mpr ⟨h1, h2⟩, hK_split K hK⟩
        by_cases h1 : K ∩ C ∈ KP C
        · have h2 : K ∩ R ∉ KP R := fun h2 => hnotBoth ⟨h1, h2⟩
          rw [hμ₂_prob.2.1 _ h2, mul_zero]
        · rw [hμ₁_prob.2.1 _ h1, zero_mul]
      · rfl
    rw [← Finset.sum_subset himg_sub hzero_out]
    have hinj : Set.InjOn (fun p : Finset V × Finset V => p.1 ∪ p.2) (↑(KP C ×ˢ KP R) : Set (Finset V × Finset V)) := by
      intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
      rcases Finset.mem_product.mp ha with ⟨ha1, ha2⟩
      rcases Finset.mem_product.mp hb with ⟨hb1, hb2⟩
      dsimp only at heq
      have h1 : a₁ = b₁ := by
        rw [← hpair_inter1 a₁ ha1 a₂ ha2, heq, hpair_inter1 b₁ hb1 b₂ hb2]
      have h2 : a₂ = b₂ := by
        rw [← hpair_inter2 a₁ ha1 a₂ ha2, heq, hpair_inter2 b₁ hb1 b₂ hb2]
      exact Prod.ext h1 h2
    rw [Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun K₁ h1 => Finset.sum_congr rfl fun K₂ h2 => ?_
    simp only [μ, hpair_mem K₁ h1 K₂ h2, ↓reduceIte, hpair_inter1 K₁ h1 K₂ h2, hpair_inter2 K₁ h1 K₂ h2]
  have hμ_prob : HoleRotation.Digraph.IsProbDist (KP T) μ := by
    refine ⟨fun K hK => ?_, fun K hK => by simp only [μ, hK, ↓reduceIte], ?_⟩
    · simp only [μ, hK, ↓reduceIte]
      have h1 : 0 ≤ μ₁ (K ∩ C) := by
        by_cases hm : K ∩ C ∈ KP C
        · exact hμ₁_prob.1 _ hm
        · rw [hμ₁_prob.2.1 _ hm]
      have h2 : 0 ≤ μ₂ (K ∩ R) := by
        by_cases hm : K ∩ R ∈ KP R
        · exact hμ₂_prob.1 _ hm
        · rw [hμ₂_prob.2.1 _ hm]
      exact mul_nonneg h1 h2
    · have h1 := hsum_eq (fun _ => True)
      simp only [↓reduceIte] at h1
      rw [h1]
      simp_rw [← Finset.mul_sum]
      change ∑ K₁ ∈ KP C, μ₁ K₁ * ∑ K₂ ∈ KP R, μ₂ K₂ = 1
      rw [hμ₂_prob.2.2]
      simp only [mul_one]
      exact hμ₁_prob.2.2
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  change p ≤ ∑ K ∈ KP T, (if v ∈ K then μ K else 0)
  rw [show (∑ K ∈ KP T, if v ∈ K then μ K else 0) =
      ∑ K₁ ∈ KP C, ∑ K₂ ∈ KP R, (if v ∈ K₁ ∪ K₂ then μ₁ K₁ * μ₂ K₂ else 0) from by
        convert hsum_eq (fun K => v ∈ K)]
  by_cases hvC : v ∈ C
  · have hstep : ∑ K₁ ∈ KP C, ∑ K₂ ∈ KP R, (if v ∈ K₁ ∪ K₂ then μ₁ K₁ * μ₂ K₂ else 0) =
        ∑ K₁ ∈ KP C, (if v ∈ K₁ then μ₁ K₁ else 0) := by
      refine Finset.sum_congr rfl fun K₁ h1 => ?_
      have hinner : ∀ K₂ ∈ KP R, (if v ∈ K₁ ∪ K₂ then μ₁ K₁ * μ₂ K₂ else 0) =
          (if v ∈ K₁ then μ₁ K₁ else 0) * μ₂ K₂ := fun K₂ h2 => by
        have hvNot2 : v ∉ K₂ := fun h => Finset.disjoint_left.mp hdisj_CR hvC
          (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 h)
        by_cases hv1 : v ∈ K₁ <;> simp [hv1, hvNot2]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hμ₂_prob.2.2, mul_one]
    rw [hstep]; exact hμ₁_cov v hvC
  · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvT, hvC⟩
    have hstep : ∑ K₁ ∈ KP C, ∑ K₂ ∈ KP R, (if v ∈ K₁ ∪ K₂ then μ₁ K₁ * μ₂ K₂ else 0) =
        ∑ K₂ ∈ KP R, (if v ∈ K₂ then μ₂ K₂ else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K₂ h2 => ?_
      have hinner : ∀ K₁ ∈ KP C, (if v ∈ K₁ ∪ K₂ then μ₁ K₁ * μ₂ K₂ else 0) =
          μ₁ K₁ * (if v ∈ K₂ then μ₂ K₂ else 0) := fun K₁ h1 => by
        have hvNot1 : v ∉ K₁ := fun h => hvC (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 h)
        by_cases hv2 : v ∈ K₂ <;> simp [hv2, hvNot1]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hμ₁_prob.2.2, one_mul]
    rw [hstep]; exact hμ₂_cov v hvR

/-- Recursive prefix of the 6-color 3-block zero-entering bipartite chain (`Astra #116 §4`). -/
private noncomputable def tb6Union (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) : ℕ → Finset V
  | 0 => ∅
  | r + 1 =>
    let prev := tb6Union D T col π r
    let cur := (T.filter (fun v => (π.symm (col v)).val / 2 = r)).filter
      (fun v => ∀ u ∈ prev, ¬ D.adj u v)
    prev ∪ cur

private noncomputable def tb6Set (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) : Finset V :=
  tb6Union D T col π 3

private lemma tb6Union_subset (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) : ∀ r, tb6Union D T col π r ⊆ T
  | 0 => Finset.empty_subset T
  | r + 1 => Finset.union_subset (tb6Union_subset D T col π r)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))

private lemma tb6Union_mono (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    tb6Union D T col π r₁ ⊆ tb6Union D T col π r₂ := by
  induction hr with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma tb6Union_block_lt (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    ∀ (r : ℕ) {v : V}, v ∈ tb6Union D T col π r → (π.symm (col v)).val / 2 < r
  | 0, _, hv => False.elim (Finset.notMem_empty _ hv)
  | r + 1, _, hv => by
    rcases Finset.mem_union.mp hv with hprev | hcur
    · exact Nat.lt_succ_of_lt (tb6Union_block_lt D T col π r hprev)
    · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hcur).1).2; omega

/-- 6-color 3-block pairing yields `HasKPCoverProb D T (11 / 30)` whenever `D.inDegOn T v ≤ 3`
and `T` admits a proper 6-coloring (`Astra #116 §4`). -/
private lemma hasKPCoverProb_of_six_coloring (D : HoleRotation.Digraph V) (T : Finset V)
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v) :
    HasKPCoverProb D T (11 / 30 : ℝ) := by
  have hcol_ind : ∀ c : Fin 6, D.IsIndep (T.filter (fun v => col v = c)) := by
    intro c u hu v hv hadj
    exact hproper u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hkp : ∀ π : Equiv.Perm (Fin 6), D.IsKernelPerfect (tb6Set D T col π) := by
    intro π
    have hblock_kp : ∀ r : ℕ, D.IsKernelPerfect (T.filter (fun v => (π.symm (col v)).val / 2 = r)) := by
      intro r
      by_cases hr : 2 * r + 1 < 6
      · let c₁ := π ⟨2 * r, by omega⟩
        let c₂ := π ⟨2 * r + 1, hr⟩
        have hsub : T.filter (fun v => (π.symm (col v)).val / 2 = r) ⊆
            T.filter (fun v => col v = c₁) ∪ T.filter (fun v => col v = c₂) := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvT, hdiv⟩
          have hcases : (π.symm (col v)).val = 2 * r ∨ (π.symm (col v)).val = 2 * r + 1 := by omega
          rcases hcases with h0 | h1
          · apply Finset.mem_union_left
            refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
            have : π.symm (col v) = ⟨2 * r, by omega⟩ := Fin.ext h0
            dsimp only [c₁]; rw [← this, Equiv.apply_symm_apply]
          · apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
            have : π.symm (col v) = ⟨2 * r + 1, hr⟩ := Fin.ext h1
            dsimp only [c₂]; rw [← this, Equiv.apply_symm_apply]
        have hkp_u := TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂)
        exact fun U hU => hkp_u U (hU.trans hsub)
      · have hemp : T.filter (fun v => (π.symm (col v)).val / 2 = r) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hdiv; have := (π.symm (col v)).isLt; omega
        rw [hemp]; intro U hU; rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    suffices ∀ r, D.IsKernelPerfect (tb6Union D T col π r) from this 3
    intro r
    induction r with
    | zero =>
      intro U hU; simp only [tb6Union] at hU; rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    | succ r ih =>
      exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D ih
        (fun U hU => hblock_kp r U (hU.trans (Finset.filter_subset _ _)))
        (fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu)
  have hcov_card : ∀ v ∈ T,
      264 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tb6Set D T col π)).card := by
    intro v hvT
    let c₀ : Fin 6 := col v
    let Cv : Finset (Fin 6) := (D.inNbrsOn T v).image col
    have hc₀_not_Cv : c₀ ∉ Cv := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
      rcases D.mem_inNbrsOn.mp hu with ⟨huT, huv⟩
      exact hproper u huT v hvT huv heq
    have hCv_le : Cv.card ≤ 3 := Finset.card_image_le.trans (hΔ v hvT)
    let Good : Finset (Fin 6) := (Finset.univ.erase c₀) \ Cv
    have hGood_ge2 : 2 ≤ Good.card := by
      have hCv_sub : Cv ⊆ Finset.univ.erase c₀ := fun c hc =>
        Finset.mem_erase.mpr ⟨fun h => hc₀_not_Cv (h ▸ hc), Finset.mem_univ c⟩
      rw [Finset.card_sdiff_of_subset hCv_sub, Finset.card_erase_of_mem (Finset.mem_univ c₀),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hc₀_not_Good : c₀ ∉ Good := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    let fib (p : Fin 6) : Finset (Equiv.Perm (Fin 6)) :=
      Finset.univ.filter (fun π => π p = c₀ ∧
        ∀ x ∈ Finset.univ.filter (fun z : Fin 6 => z.val < 2 * (p.val / 2)), π x ∈ Good)
    let P4 : Finset (Fin 6) := Finset.univ.filter (fun p : Fin 6 => p.val < 4)
    have hsub : P4.biUnion fib ⊆ Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tb6Set D T col π) := by
      intro π hπ
      rcases Finset.mem_biUnion.mp hπ with ⟨p, _, hπp⟩
      rcases (Finset.mem_filter.mp hπp).2 with ⟨hπ_eq, hGood⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_⟩
      let r := (π.symm (col v)).val / 2
      have hr_le : r + 1 ≤ 3 := by have := (π.symm (col v)).isLt; omega
      refine tb6Union_mono D T col π hr_le ?_
      change v ∈ tb6Union D T col π r ∪ _
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvT, rfl⟩, fun u hu hadj => ?_⟩
      have huT : u ∈ T := tb6Union_subset D T col π r hu
      have hlt : (π.symm (col u)).val / 2 < r := tb6Union_block_lt D T col π r hu
      have hp_eq : π.symm c₀ = p := by rw [← hπ_eq, Equiv.symm_apply_apply]
      have hlt' : (π.symm (col u)).val < 2 * (p.val / 2) := by
        have : r = p.val / 2 := by dsimp only [r, c₀]; rw [hp_eq]
        omega
      have hmemG := hGood (π.symm (col u)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
      rw [Equiv.apply_symm_apply] at hmemG
      exact (Finset.mem_sdiff.mp hmemG).2 (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huT, hadj⟩, rfl⟩)
    have hdisj : Set.PairwiseDisjoint (↑P4 : Set (Fin 6)) fib := fun p₁ _ p₂ _ hne =>
      Finset.disjoint_left.mpr fun π h1 h2 =>
        hne (π.injective ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
    have hfib_eval : ∀ p ∈ P4, (if p.val < 2 then 120 else 12) ≤ (fib p).card := by
      intro p hp
      let Bad : Finset (Fin 6) := Finset.univ.filter (fun z : Fin 6 => z.val < 2 * (p.val / 2))
      have hp_not_Bad : p ∉ Bad := by simp [Bad]; omega
      have hfc := TotalBipartite.card_perm_fix_mapsTo (p := p) (c₀ := c₀) (Bad := Bad) (Good := Good)
        hp_not_Bad hc₀_not_Good
      rw [Fintype.card_fin] at hfc
      have hfc' : (fib p).card = Good.card.descFactorial Bad.card * (6 - 1 - Bad.card).factorial := by
        convert hfc
      rw [hfc']
      have hp4 : p.val < 4 := (Finset.mem_filter.mp hp).2
      by_cases hp2 : p.val < 2
      · have hBad0 : Bad.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z _; omega
        simp only [hp2, ↓reduceIte, hBad0, Nat.descFactorial_zero, one_mul]; decide
      · have hBad2 : Bad.card = 2 := by
          have hEq : Bad = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext z; simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hEq, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simp only [hp2, ↓reduceIte, hBad2]
        have hdesc : 2 ≤ Good.card.descFactorial 2 := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_one]
          have h1 : 1 ≤ Good.card - 1 := by omega
          calc 2 = 1 * 2 := rfl
            _ ≤ (Good.card - 1) * Good.card := Nat.mul_le_mul h1 hGood_ge2
        have hfac : (6 - 1 - 2).factorial = 6 := by decide
        rw [hfac]; omega
    have hsum_P4 : ∑ p ∈ P4, (if p.val < 2 then 120 else 12) = 264 := by
      have hP4_eq : P4 = ({0, 1, 2, 3} : Finset (Fin 6)) := by
        ext z; fin_cases z <;> simp [P4]
      rw [hP4_eq]
      decide
    calc 264 = ∑ p ∈ P4, (if p.val < 2 then 120 else 12) := hsum_P4.symm
      _ ≤ ∑ p ∈ P4, (fib p).card := Finset.sum_le_sum hfib_eval
      _ = (P4.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tb6Set D T col π)).card :=
          Finset.card_le_card hsub
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let N : ℝ := ((6 : ℕ).factorial : ℝ)
  have hN_val : N = 720 := by dsimp only [N]; norm_num [Nat.factorial]
  have hN_pos : (0 : ℝ) < N := by rw [hN_val]; norm_num
  let μ : Finset V → ℝ := fun K =>
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tb6Set D T col π = K)).card : ℝ) / N
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), fun K hK => ?_, ?_⟩
    · have hemp : Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tb6Set D T col π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hEq
        exact hK (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hEq ▸ tb6Union_subset D T col π 3),
          hEq ▸ hkp π⟩)
      simp [μ, hemp]
    · have hpart : KP.biUnion (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tb6Set D T col π = K)) =
          Finset.univ := by
        ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨tb6Set D T col π, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (tb6Union_subset D T col π 3), hkp π⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑KP : Set (Finset V))
          (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tb6Set D T col π = K)) :=
        fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsum_c : ∑ K ∈ KP, (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tb6Set D T col π = K)).card =
          (6 : ℕ).factorial := by
        rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp only [μ, ← Finset.sum_div, ← Nat.cast_sum, hsum_c]
      exact div_self (ne_of_gt hN_pos)
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hpart : (KP.filter (fun K => v ∈ K)).biUnion
      (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tb6Set D T col π = K)) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tb6Set D T col π) := by
    ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨K, ⟨_, hvK⟩, rfl⟩; exact hvK
    · intro hv; exact ⟨tb6Set D T col π, ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (tb6Union_subset D T col π 3), hkp π⟩, hv⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(KP.filter (fun K => v ∈ K)) : Set (Finset V))
      (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tb6Set D T col π = K)) :=
    fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tb6Set D T col π)).card : ℝ) / N := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    have hc := (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hpart)
    rw [← Nat.cast_sum]; exact_mod_cast hc
  rw [hsum_v, hN_val]
  have h264 : (264 : ℝ) ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tb6Set D T col π)).card : ℝ) := by
    exact_mod_cast hcov_card v hvT
  linarith

omit [Fintype V] in
/-- Helper: a 3-vertex set `{x, y, z}` with topological order `x → y → z` (no back-arcs) is acyclic. -/
private lemma isAcyclic_triple_of_order (D : HoleRotation.Digraph V) {x y z : V}
    (hyx : ¬ D.adj y x) (hzx : ¬ D.adj z x) (hzy : ¬ D.adj z y) :
    D.IsAcyclic ({x, y, z} : Finset V) := by
  have h1 : D.IsAcyclic ({z} : Finset V) := fun w hw => by
    cases hw with
    | single h => rw [Finset.mem_singleton.mp h.1, Finset.mem_singleton.mp h.2.1] at h; exact D.loopless z h.2.2
    | tail _ h => rw [Finset.mem_singleton.mp h.1, Finset.mem_singleton.mp h.2.1] at h; exact D.loopless z h.2.2
  have h2 : D.IsAcyclic ({y, z} : Finset V) := D.isAcyclic_insert_of_no_in h1 fun u hu huy => by
    rcases Finset.mem_singleton.mp hu with rfl; exact hzy huy
  exact D.isAcyclic_insert_of_no_in h2 fun u hu hux => by
    rcases Finset.mem_insert.mp hu with rfl | h1'
    · exact hyx hux
    · exact hzx (Finset.mem_singleton.mp h1' ▸ hux)

omit [Fintype V] in
/-- Regular 7-vertex tournament transitive-triple uniform cover gives `9 / 21 = 3 / 7 ≥ 11 / 30`
(`Astra #116 §4`). -/
private lemma regular_seven_tournament_kp_cover (D : HoleRotation.Digraph V) (T : Finset V)
    (hcard7 : T.card = 7)
    (hori : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → ¬ D.adj v u)
    (hreg : ∀ v ∈ T, D.inDegOn T v = 3 ∧ D.outDegOn T v = 3 ∧ D.totDegOn T v = 6) :
    HasKPCoverProb D T (11 / 30 : ℝ) := by
  have htourn : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.adj u v ∨ D.adj v u := by
    intro u hu v hv huv
    have hsub : D.undirNbrsOn T u ⊆ T.erase u := fun w hw => by
      rcases D.mem_undirNbrsOn.mp hw with ⟨hwT, hadj⟩
      exact Finset.mem_erase.mpr ⟨by rintro rfl; rcases hadj with h | h <;> exact D.loopless w h, hwT⟩
    have hcard : (T.erase u).card ≤ (D.undirNbrsOn T u).card := by
      rw [Finset.card_erase_of_mem hu, hcard7]; exact (hreg u hu).2.2.ge
    have hEq := Finset.eq_of_subset_of_card_le hsub hcard
    exact (D.mem_undirNbrsOn.mp (hEq.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩)).2
  let Tri : Finset (Finset V) := (T.powersetCard 3).filter D.IsAcyclic
  have hTri_kp : ∀ S ∈ Tri, D.IsKernelPerfect S := by
    intro S hS U hU
    have hST : S ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    have hSacyc : D.IsAcyclic S := (Finset.mem_filter.mp hS).2
    have hUasym : D.asym.IsAcyclic U := by
      intro v hv
      have hlift : ∀ {a b}, Relation.TransGen (D.asym.stepIn U) a b → Relation.TransGen (D.stepIn S) a b := by
        intro a b hab
        induction hab with
        | single h => exact Relation.TransGen.single ⟨hU h.1, hU h.2.1, h.2.2.1⟩
        | tail _ h ih => exact Relation.TransGen.tail ih ⟨hU h.1, hU h.2.1, h.2.2.1⟩
      exact hSacyc v (hlift hv)
    exact D.exists_kernelOn_of_asym_isAcyclic U hUasym
  -- For every `v ∈ T`, count transitive triples containing `v`: exactly 9!
  have hdeg_tri : ∀ v ∈ T, (Tri.filter (fun S => v ∈ S)).card = 9 := by
    intro v hvT
    let I : Finset V := D.inNbrsOn T v
    let O : Finset V := D.outNbrsOn T v
    have hI3 : I.card = 3 := (hreg v hvT).1
    have hO3 : O.card = 3 := (hreg v hvT).2.1
    have hdisj_IO : Disjoint I O := Finset.disjoint_left.mpr fun u huI huO =>
      hori u (D.mem_inNbrsOn.mp huI).1 v hvT (D.mem_inNbrsOn.mp huI).2 (D.mem_outNbrsOn.mp huO).2
    have hv_notI : v ∉ I := fun h => D.loopless v (D.mem_inNbrsOn.mp h).2
    have hv_notO : v ∉ O := fun h => D.loopless v (D.mem_outNbrsOn.mp h).2
    have hT_eq : T.erase v = I ∪ O := by
      ext u; simp only [I, O, Finset.mem_erase, Finset.mem_union, D.mem_inNbrsOn, D.mem_outNbrsOn]
      constructor
      · rintro ⟨huv, huT⟩
        rcases htourn u huT v hvT huv with h | h
        · exact Or.inl ⟨huT, h⟩
        · exact Or.inr ⟨huT, h⟩
      · rintro (⟨huT, h⟩ | ⟨huT, h⟩)
        · exact ⟨fun h' => D.loopless v (h' ▸ h), huT⟩
        · exact ⟨fun h' => D.loopless v (h' ▸ h), huT⟩
    -- Acyclicity on 3-element subsets `{v, a, b}` with `a, b ∈ T.erase v`:
    have hacyc_pair : ∀ a ∈ T.erase v, ∀ b ∈ T.erase v, a ≠ b →
        (D.IsAcyclic ({v, a, b} : Finset V) ↔ ¬ ((D.adj a v ∧ D.adj v b ∧ D.adj b a) ∨
          (D.adj b v ∧ D.adj v a ∧ D.adj a b))) := by
      intro a ha b hb hab
      have haT : a ∈ T := (Finset.mem_erase.mp ha).2
      have hbT : b ∈ T := (Finset.mem_erase.mp hb).2
      have hav : a ≠ v := (Finset.mem_erase.mp ha).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
      constructor
      · intro hA hcyc
        rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have hvS : v ∈ ({v, a, b} : Finset V) := Finset.mem_insert_self _ _
          have haS : a ∈ ({v, a, b} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hbS : b ∈ ({v, a, b} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact hA a (Relation.TransGen.tail (Relation.TransGen.tail
            (Relation.TransGen.single ⟨haS, hvS, h1⟩) ⟨hvS, hbS, h2⟩) ⟨hbS, haS, h3⟩)
        · have hvS : v ∈ ({v, a, b} : Finset V) := Finset.mem_insert_self _ _
          have haS : a ∈ ({v, a, b} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hbS : b ∈ ({v, a, b} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact hA b (Relation.TransGen.tail (Relation.TransGen.tail
            (Relation.TransGen.single ⟨hbS, hvS, h1⟩) ⟨hvS, haS, h2⟩) ⟨haS, hbS, h3⟩)
      · intro hnot
        have hperm1 : ({v, a, b} : Finset V) = {a, b, v} := by
          rw [Finset.insert_comm v a {b}, Finset.pair_comm v b]
        have hperm2 : ({v, a, b} : Finset V) = {b, a, v} := by
          rw [hperm1, Finset.insert_comm a b {v}]
        have hperm3 : ({v, a, b} : Finset V) = {a, v, b} := Finset.insert_comm v a {b}
        have hperm4 : ({v, a, b} : Finset V) = {b, v, a} := by
          rw [Finset.pair_comm a b, Finset.insert_comm v b {a}]
        have hperm5 : ({v, a, b} : Finset V) = {v, b, a} := by rw [Finset.pair_comm a b]
        rcases Finset.mem_union.mp (hT_eq ▸ ha) with haI | haO <;>
        rcases Finset.mem_union.mp (hT_eq ▸ hb) with hbI | hbO <;>
        rcases htourn a haT b hbT hab with hab' | hba'
        · rw [hperm1]; exact isAcyclic_triple_of_order D (hori _ haT _ hbT hab')
            (hori _ haT _ hvT (D.mem_inNbrsOn.mp haI).2) (hori _ hbT _ hvT (D.mem_inNbrsOn.mp hbI).2)
        · rw [hperm2]; exact isAcyclic_triple_of_order D (hori _ hbT _ haT hba')
            (hori _ hbT _ hvT (D.mem_inNbrsOn.mp hbI).2) (hori _ haT _ hvT (D.mem_inNbrsOn.mp haI).2)
        · rw [hperm3]; exact isAcyclic_triple_of_order D
            (hori _ haT _ hvT (D.mem_inNbrsOn.mp haI).2) (hori _ haT _ hbT hab')
            (hori _ hvT _ hbT (D.mem_outNbrsOn.mp hbO).2)
        · exact False.elim (hnot (Or.inl ⟨(D.mem_inNbrsOn.mp haI).2, (D.mem_outNbrsOn.mp hbO).2, hba'⟩))
        · exact False.elim (hnot (Or.inr ⟨(D.mem_inNbrsOn.mp hbI).2, (D.mem_outNbrsOn.mp haO).2, hab'⟩))
        · rw [hperm4]; exact isAcyclic_triple_of_order D
            (hori _ hbT _ hvT (D.mem_inNbrsOn.mp hbI).2) (hori _ hbT _ haT hba')
            (hori _ hvT _ haT (D.mem_outNbrsOn.mp haO).2)
        · exact isAcyclic_triple_of_order D (hori _ hvT _ haT (D.mem_outNbrsOn.mp haO).2)
            (hori _ hvT _ hbT (D.mem_outNbrsOn.mp hbO).2) (hori _ haT _ hbT hab')
        · rw [hperm5]; exact isAcyclic_triple_of_order D (hori _ hvT _ hbT (D.mem_outNbrsOn.mp hbO).2)
            (hori _ hvT _ haT (D.mem_outNbrsOn.mp haO).2) (hori _ hbT _ haT hba')
    -- Count arcs from `I` to `O`: exactly `3`!
    let IOArcs : Finset (V × V) := (I ×ˢ O).filter (fun p => D.adj p.1 p.2)
    have hIO_card : IOArcs.card = 3 := by
      have hsum_out : ∑ a ∈ I, D.outDegOn T a = 9 := by
        have h3 : ∀ a ∈ I, D.outDegOn T a = 3 := fun a ha => (hreg a (D.mem_inNbrsOn.mp ha).1).2.1
        rw [Finset.sum_congr rfl h3, Finset.sum_const, hI3]; rfl
      have hsplit : ∀ a ∈ I, D.outDegOn T a = 1 + D.outDegOn I a + (O.filter (fun b => D.adj a b)).card := by
        intro a ha
        have haT : a ∈ T := (D.mem_inNbrsOn.mp ha).1
        have hav : D.adj a v := (D.mem_inNbrsOn.mp ha).2
        have hunion : D.outNbrsOn T a = insert v (D.outNbrsOn I a ∪ O.filter (fun b => D.adj a b)) := by
          ext b
          simp only [D.mem_outNbrsOn, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hbT, hab⟩
            by_cases hbv : b = v
            · exact Or.inl hbv
            · right
              rcases Finset.mem_union.mp (hT_eq ▸ Finset.mem_erase.mpr ⟨hbv, hbT⟩) with hbI | hbO
              · exact Or.inl ⟨hbI, hab⟩
              · exact Or.inr ⟨hbO, hab⟩
          · rintro (rfl | ⟨hbI, hab⟩ | ⟨hbO, hab⟩)
            · exact ⟨hvT, hav⟩
            · exact ⟨(D.mem_inNbrsOn.mp hbI).1, hab⟩
            · exact ⟨(D.mem_outNbrsOn.mp hbO).1, hab⟩
        have hv_not : v ∉ D.outNbrsOn I a ∪ O.filter (fun b => D.adj a b) := by
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact hv_notI (D.mem_outNbrsOn.mp h1).1
          · exact hv_notO (Finset.mem_filter.mp h2).1
        have hd : Disjoint (D.outNbrsOn I a) (O.filter (fun b => D.adj a b)) :=
          hdisj_IO.mono (Finset.filter_subset _ I) (Finset.filter_subset _ O)
        unfold HoleRotation.Digraph.outDegOn
        rw [hunion, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hd]
        omega
      have hI_arcs : ∑ a ∈ I, D.outDegOn I a = 3 := by
        have htot : ∀ a ∈ I, D.outDegOn I a + D.inDegOn I a = 2 := by
          intro a ha
          have haT : a ∈ T := (D.mem_inNbrsOn.mp ha).1
          have hdisj_a : Disjoint (D.outNbrsOn I a) (D.inNbrsOn I a) :=
            Finset.disjoint_left.mpr fun b h1 h2 =>
              hori a haT b (D.mem_inNbrsOn.mp (D.mem_outNbrsOn.mp h1).1).1
                (D.mem_outNbrsOn.mp h1).2 (D.mem_inNbrsOn.mp h2).2
          have hunion_a : D.outNbrsOn I a ∪ D.inNbrsOn I a = I.erase a := by
            ext b; simp only [Finset.mem_union, D.mem_outNbrsOn, D.mem_inNbrsOn, Finset.mem_erase]
            constructor
            · rintro (⟨hbI, h⟩ | ⟨hbI, h⟩)
              · exact ⟨fun h' => D.loopless a (h' ▸ h), hbI⟩
              · exact ⟨fun h' => D.loopless a (h' ▸ h), hbI⟩
            · rintro ⟨hba, hbI⟩
              rcases htourn a haT b (D.mem_inNbrsOn.mp hbI).1 hba.symm with h | h
              · exact Or.inl ⟨hbI, h⟩
              · exact Or.inr ⟨hbI, h⟩
          unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
          rw [← Finset.card_union_of_disjoint hdisj_a, hunion_a, Finset.card_erase_of_mem ha, hI3]
        have hsum2 : ∑ a ∈ I, (D.outDegOn I a + D.inDegOn I a) = 6 := by
          rw [Finset.sum_congr rfl htot, Finset.sum_const, hI3]; rfl
        rw [Finset.sum_add_distrib, ← D.sum_outDegOn_eq_sum_inDegOn I] at hsum2
        omega
      have hIO_sum : IOArcs.card = ∑ a ∈ I, (O.filter (fun b => D.adj a b)).card := by
        simp only [IOArcs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      rw [Finset.sum_congr rfl hsplit] at hsum_out
      simp only [Finset.sum_add_distrib, Finset.sum_const, hI3, smul_eq_mul, mul_one] at hsum_out
      omega
    -- Partition `Tri.filter (v ∈ ·)` into `II` (size 3), `OO` (size 3), and `IO` (size 3)!
    let SII : Finset (Finset V) := (I.powersetCard 2).image (insert v)
    let SOO : Finset (Finset V) := (O.powersetCard 2).image (insert v)
    let SIO : Finset (Finset V) := IOArcs.image (fun p => ({v, p.1, p.2} : Finset V))
    have hSII_card : SII.card = 3 := by
      have hinj : Set.InjOn (insert v) (↑(I.powersetCard 2) : Set (Finset V)) := fun P₁ h1 P₂ h2 hEq => by
        have h1' : v ∉ P₁ := fun h => hv_notI ((Finset.mem_powersetCard.mp h1).1 h)
        have h2' : v ∉ P₂ := fun h => hv_notI ((Finset.mem_powersetCard.mp h2).1 h)
        rw [← Finset.erase_insert h1', hEq, Finset.erase_insert h2']
      rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hI3]; decide
    have hSOO_card : SOO.card = 3 := by
      have hinj : Set.InjOn (insert v) (↑(O.powersetCard 2) : Set (Finset V)) := fun P₁ h1 P₂ h2 hEq => by
        have h1' : v ∉ P₁ := fun h => hv_notO ((Finset.mem_powersetCard.mp h1).1 h)
        have h2' : v ∉ P₂ := fun h => hv_notO ((Finset.mem_powersetCard.mp h2).1 h)
        rw [← Finset.erase_insert h1', hEq, Finset.erase_insert h2']
      rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hO3]; decide
    have hSIO_card : SIO.card = 3 := by
      have hinj : Set.InjOn (fun p : V × V => ({v, p.1, p.2} : Finset V)) (↑IOArcs : Set (V × V)) := by
        intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
        dsimp only at hEq
        have ha₁I : a₁ ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have hb₁O : b₁ ∈ O := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
        have ha₂I : a₂ ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        have hb₂O : b₂ ∈ O := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
        have ha_mem : a₁ ∈ ({v, a₂, b₂} : Finset V) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hb_mem : b₁ ∈ ({v, a₂, b₂} : Finset V) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have ha_eq : a₁ = a₂ := by
          rcases Finset.mem_insert.mp ha_mem with rfl | h'
          · exact False.elim (hv_notI ha₁I)
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj_IO ha₁I (Finset.mem_singleton.mp h'' ▸ hb₂O))
        have hb_eq : b₁ = b₂ := by
          rcases Finset.mem_insert.mp hb_mem with rfl | h'
          · exact False.elim (hv_notO hb₁O)
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · exact False.elim (Finset.disjoint_left.mp hdisj_IO ha₂I hb₁O)
            · exact Finset.mem_singleton.mp h''
        exact Prod.ext ha_eq hb_eq
      rw [Finset.card_image_of_injOn hinj, hIO_card]
    have hEq_part : Tri.filter (fun S => v ∈ S) = SII ∪ SOO ∪ SIO := by
      ext S
      simp only [Tri, SII, SOO, SIO, IOArcs, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.mem_union, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hST, hS3⟩, hSA⟩, hvS⟩
        have hEr2 : (S.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvS, hS3]
        obtain ⟨a, b, hab, hEr_eq⟩ := Finset.card_eq_two.mp hEr2
        have hS_eq : S = {v, a, b} := by rw [← Finset.insert_erase hvS, hEr_eq]
        have ha_er : a ∈ T.erase v := by
          have : a ∈ S.erase v := by rw [hEr_eq]; exact Finset.mem_insert_self a {b}
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp this).1, hST (Finset.mem_erase.mp this).2⟩
        have hb_er : b ∈ T.erase v := by
          have : b ∈ S.erase v := by rw [hEr_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp this).1, hST (Finset.mem_erase.mp this).2⟩
        rcases Finset.mem_union.mp (hT_eq ▸ ha_er) with haI | haO <;>
        rcases Finset.mem_union.mp (hT_eq ▸ hb_er) with hbI | hbO
        · left; left; refine ⟨{a, b}, ⟨?_, Finset.card_pair hab⟩, hS_eq.symm⟩
          intro q hq; rcases Finset.mem_insert.mp hq with rfl | h1
          · exact haI
          · rw [Finset.mem_singleton.mp h1]; exact hbI
        · right
          have hnot := (hacyc_pair a ha_er b hb_er hab).mp (hS_eq ▸ hSA)
          have hab_adj : D.adj a b := (htourn a (D.mem_inNbrsOn.mp haI).1 b (D.mem_outNbrsOn.mp hbO).1 hab).resolve_right
            fun hba => hnot (Or.inl ⟨(D.mem_inNbrsOn.mp haI).2, (D.mem_outNbrsOn.mp hbO).2, hba⟩)
          exact ⟨(a, b), ⟨⟨haI, hbO⟩, hab_adj⟩, hS_eq.symm⟩
        · right
          have hnot := (hacyc_pair a ha_er b hb_er hab).mp (hS_eq ▸ hSA)
          have hba_adj : D.adj b a := (htourn a (D.mem_outNbrsOn.mp haO).1 b (D.mem_inNbrsOn.mp hbI).1 hab).resolve_left
            fun hab' => hnot (Or.inr ⟨(D.mem_inNbrsOn.mp hbI).2, (D.mem_outNbrsOn.mp haO).2, hab'⟩)
          refine ⟨(b, a), ⟨⟨hbI, haO⟩, hba_adj⟩, ?_⟩
          rw [hS_eq]; ext q; simp; tauto
        · left; right; refine ⟨{a, b}, ⟨?_, Finset.card_pair hab⟩, hS_eq.symm⟩
          intro q hq; rcases Finset.mem_insert.mp hq with rfl | h1
          · exact haO
          · rw [Finset.mem_singleton.mp h1]; exact hbO
      · rintro ((⟨P, ⟨hPI, hP2⟩, rfl⟩ | ⟨P, ⟨hPO, hP2⟩, rfl⟩) | ⟨⟨a, b⟩, ⟨⟨haI, hbO⟩, hab⟩, rfl⟩)
        · obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hP2
          have haI : a ∈ I := hPI (Finset.mem_insert_self a _)
          have hbI : b ∈ I := hPI (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          have ha_er : a ∈ T.erase v := hT_eq.symm ▸ Finset.mem_union_left O haI
          have hb_er : b ∈ T.erase v := hT_eq.symm ▸ Finset.mem_union_left O hbI
          refine ⟨⟨⟨Finset.insert_subset hvT (hPI.trans (Finset.filter_subset _ T)), ?_⟩, ?_⟩, Finset.mem_insert_self v _⟩
          · rw [Finset.card_insert_of_notMem (fun h => hv_notI (hPI h)), Finset.card_pair hne]
          · exact (hacyc_pair a ha_er b hb_er hne).mpr fun h => by
              rcases h with ⟨_, hvb, _⟩ | ⟨_, hva, _⟩
              · exact hori b (D.mem_inNbrsOn.mp hbI).1 v hvT (D.mem_inNbrsOn.mp hbI).2 hvb
              · exact hori a (D.mem_inNbrsOn.mp haI).1 v hvT (D.mem_inNbrsOn.mp haI).2 hva
        · obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hP2
          have haO : a ∈ O := hPO (Finset.mem_insert_self a _)
          have hbO : b ∈ O := hPO (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          have ha_er : a ∈ T.erase v := hT_eq.symm ▸ Finset.mem_union_right I haO
          have hb_er : b ∈ T.erase v := hT_eq.symm ▸ Finset.mem_union_right I hbO
          refine ⟨⟨⟨Finset.insert_subset hvT (hPO.trans (Finset.filter_subset _ T)), ?_⟩, ?_⟩, Finset.mem_insert_self v _⟩
          · rw [Finset.card_insert_of_notMem (fun h => hv_notO (hPO h)), Finset.card_pair hne]
          · exact (hacyc_pair a ha_er b hb_er hne).mpr fun h => by
              rcases h with ⟨hav, _, _⟩ | ⟨hbv, _, _⟩
              · exact hori v hvT a (D.mem_outNbrsOn.mp haO).1 (D.mem_outNbrsOn.mp haO).2 hav
              · exact hori v hvT b (D.mem_outNbrsOn.mp hbO).1 (D.mem_outNbrsOn.mp hbO).2 hbv
        · have ha_er : a ∈ T.erase v := hT_eq.symm ▸ Finset.mem_union_left O haI
          have hb_er : b ∈ T.erase v := hT_eq.symm ▸ Finset.mem_union_right I hbO
          have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj_IO haI (h ▸ hbO)
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.mem_insert_self v _⟩
          · intro q hq; rcases Finset.mem_insert.mp hq with rfl | h1
            · exact hvT
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact (D.mem_inNbrsOn.mp haI).1
              · rw [Finset.mem_singleton.mp h2]; exact (D.mem_outNbrsOn.mp hbO).1
          · rw [Finset.card_insert_of_notMem, Finset.card_pair hab_ne]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hv_notI (h ▸ haI), fun h => hv_notO (h ▸ hbO)⟩
          · exact (hacyc_pair a ha_er b hb_er hab_ne).mpr fun h => by
              rcases h with ⟨_, _, hba⟩ | ⟨hbv, _, _⟩
              · exact hori a (D.mem_inNbrsOn.mp haI).1 b (D.mem_outNbrsOn.mp hbO).1 hab hba
              · exact hori v hvT b (D.mem_outNbrsOn.mp hbO).1 (D.mem_outNbrsOn.mp hbO).2 hbv
    have hd1 : Disjoint SII SOO := Finset.disjoint_left.mpr fun S h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨P₁, hP₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨P₂, hP₂, hEq⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hP₁).2]; omega)
      have haI : a ∈ I := (Finset.mem_powersetCard.mp hP₁).1 ha
      have ha_in : a ∈ insert v P₂ := hEq.symm ▸ Finset.mem_insert_of_mem ha
      rcases Finset.mem_insert.mp ha_in with rfl | haP₂
      · exact hv_notI haI
      · exact Finset.disjoint_left.mp hdisj_IO haI ((Finset.mem_powersetCard.mp hP₂).1 haP₂)
    have hd2 : Disjoint (SII ∪ SOO) SIO := Finset.disjoint_left.mpr fun S h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hIO, rfl⟩
      have haI : a ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hIO).1).1
      have hbO : b ∈ O := (Finset.mem_product.mp (Finset.mem_filter.mp hIO).1).2
      rcases Finset.mem_union.mp h1 with hII | hOO
      · rcases Finset.mem_image.mp hII with ⟨P, hP, hEq⟩
        have hb_in : b ∈ insert v P := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        rcases Finset.mem_insert.mp hb_in with rfl | hbP
        · exact hv_notO hbO
        · exact Finset.disjoint_left.mp hdisj_IO ((Finset.mem_powersetCard.mp hP).1 hbP) hbO
      · rcases Finset.mem_image.mp hOO with ⟨P, hP, hEq⟩
        have ha_in : a ∈ insert v P := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self a _)
        rcases Finset.mem_insert.mp ha_in with rfl | haP
        · exact hv_notI haI
        · exact Finset.disjoint_left.mp hdisj_IO haI ((Finset.mem_powersetCard.mp hP).1 haP)
    rw [hEq_part, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hSII_card, hSOO_card, hSIO_card]
  -- Double count to get `Tri.card = 21`!
  have hTri_card : Tri.card = 21 := by
    have h1 : ∑ S ∈ Tri, S.card = 3 * Tri.card := by
      have h3 : ∀ S ∈ Tri, S.card = 3 := fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ S ∈ Tri, S.card = ∑ v ∈ T, (Tri.filter (fun S => v ∈ S)).card := by
      have hsub : ∀ S ∈ Tri, S.card = ∑ v ∈ T, if v ∈ S then 1 else 0 := fun S hS => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp only [Finset.mem_filter]
        exact ⟨fun hv => ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1 hv, hv⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have h3 : ∑ v ∈ T, (Tri.filter (fun S => v ∈ S)).card = 63 := by
      rw [Finset.sum_congr rfl hdeg_tri, Finset.sum_const, hcard7]; rfl
    omega
  -- Uniform distribution on `Tri`!
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  have hTri_sub_KP : Tri ⊆ KP := fun S hS =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1,
      hTri_kp S hS⟩
  let μ : Finset V → ℝ := fun K => if K ∈ Tri then (1 / 21 : ℝ) else 0
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; split_ifs <;> norm_num,
      fun K hK => by
        have hnot : K ∉ Tri := fun h => hK (hTri_sub_KP h)
        simp only [μ, hnot, ↓reduceIte], ?_⟩
    rw [← Finset.sum_subset hTri_sub_KP (fun K _ hnot => by simp only [μ, hnot, ↓reduceIte])]
    have hc : ∀ K ∈ Tri, μ K = (1 / 21 : ℝ) := fun K hK => by simp only [μ, hK, ↓reduceIte]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hTri_card]; norm_num
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hsub_v : Tri.filter (fun S => v ∈ S) ⊆ KP := (Finset.filter_subset _ Tri).trans hTri_sub_KP
  have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) = (9 / 21 : ℝ) := by
    rw [← Finset.sum_subset hsub_v (fun K _ hnot => by
      by_cases hvK : v ∈ K
      · have hnotT : K ∉ Tri := fun h => hnot (Finset.mem_filter.mpr ⟨h, hvK⟩)
        simp only [hvK, ↓reduceIte, μ, hnotT]
      · simp only [hvK, ↓reduceIte])]
    have hc : ∀ K ∈ Tri.filter (fun S => v ∈ S), (if v ∈ K then μ K else 0) = (1 / 21 : ℝ) := fun K hK => by
      rcases Finset.mem_filter.mp hK with ⟨hKT, hvK⟩
      simp only [hvK, ↓reduceIte, μ, hKT]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hdeg_tri v hvT]; norm_num
  rw [hsum_v]; norm_num

/-- **Master SCC / Brooks / `QR_7` Hereditary-KP Distribution (`Astra #116 §4`):**
Every finite induced subdigraph `D[T]` (digons allowed!) with `Δ⁻(D[T]) ≤ 3` admits a probability
distribution over its hereditarily kernel-perfect subsets covering every vertex of `T` with
marginal probability at least `11 / 30`. -/
theorem inDegOn_le_three_kp_cover_11_30 (D : HoleRotation.Digraph V) (T : Finset V)
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3) :
    HasKPCoverProb D T (11 / 30 : ℝ) := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hTne : T.Nonempty
    · -- Check whether `D[T]` is strongly connected.
      by_cases hstrong : ∀ u ∈ T, ∀ v ∈ T, Relation.ReflTransGen (D.stepIn T) u v
      · -- Strongly connected! Check whether `T` is 5-degenerate or has a 6-core.
        by_cases hcore : ∃ W : Finset V, W ⊆ T ∧ W.Nonempty ∧ ∀ w ∈ W, 6 ≤ D.totDegOn W w
        · rcases hcore with ⟨W, hWT, hWne, hW6⟩
          -- Arc counting on `W` forces `inDegOn W = outDegOn W = 3`, `totDegOn W = 6`, oriented, no entering arcs!
          have hW_in_le : ∀ w ∈ W, D.inDegOn W w ≤ 3 := fun w hw =>
            (D.inDegOn_mono hWT w).trans (hΔ w (hWT hw))
          have hW_tot_le : ∀ w ∈ W, D.totDegOn W w ≤ D.outDegOn W w + D.inDegOn W w := fun w _ => by
            unfold HoleRotation.Digraph.totDegOn HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
            rw [D.undirNbrsOn_eq_union W w]
            exact Finset.card_union_le _ _
          have hsum_eq : ∑ w ∈ W, D.totDegOn W w = 6 * W.card ∧
              ∑ w ∈ W, D.inDegOn W w = 3 * W.card := by
            have h1 : 6 * W.card ≤ ∑ w ∈ W, D.totDegOn W w := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW6
            have h2 : ∑ w ∈ W, D.totDegOn W w ≤ ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) :=
              Finset.sum_le_sum hW_tot_le
            have h3 : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 2 * ∑ w ∈ W, D.inDegOn W w := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W]; ring
            have h4 : ∑ w ∈ W, D.inDegOn W w ≤ 3 * W.card := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW_in_le
            omega
          have hW_in3 : ∀ w ∈ W, D.inDegOn W w = 3 := fun w hw => by
            by_contra hne
            have hlt1 : D.inDegOn W w < 3 := by have := hW_in_le w hw; omega
            have hlt := Finset.sum_lt_sum (fun u hu => hW_in_le u hu) ⟨w, hw, hlt1⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_tot6 : ∀ w ∈ W, D.totDegOn W w = 6 := fun w hw => by
            by_contra hne
            have hgt1 : 6 < D.totDegOn W w := by have := hW6 w hw; omega
            have hlt := Finset.sum_lt_sum (fun u hu => hW6 u hu) ⟨w, hw, hgt1⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_no_in_ext : ∀ u ∈ T, ∀ w ∈ W, D.adj u w → u ∈ W := by
            intro u huT w hwW huw
            have hsub : D.inNbrsOn W w ⊆ D.inNbrsOn T w := Finset.filter_subset_filter _ hWT
            have hcard : (D.inNbrsOn T w).card ≤ (D.inNbrsOn W w).card := by
              change D.inDegOn T w ≤ D.inDegOn W w; rw [hW_in3 w hwW]; exact hΔ w (hWT hwW)
            have hEq := Finset.eq_of_subset_of_card_le hsub hcard
            exact (D.mem_inNbrsOn.mp (hEq.symm ▸ D.mem_inNbrsOn.mpr ⟨huT, huw⟩)).1
          have hWT_eq : W = T := by
            refine Finset.Subset.antisymm hWT fun u huT => ?_
            obtain ⟨w₀, hw₀⟩ := hWne
            have hreach := hstrong u huT w₀ (hWT hw₀)
            induction hreach using Relation.ReflTransGen.head_induction_on with
            | refl => exact hw₀
            | @head a b hab _ ih => exact hW_no_in_ext a hab.1 b (ih hab.2.1) hab.2.2
          subst hWT_eq
          have hT_out_le_eq : ∀ w ∈ W, D.outDegOn W w + D.inDegOn W w = 6 := by
            have hsum_oi : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 6 * W.card := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W, hsum_eq.2]; ring
            intro w hw
            have hge : 6 ≤ D.outDegOn W w + D.inDegOn W w := by have := hW_tot_le w hw; have := hW_tot6 w hw; omega
            by_contra hne
            have hgt : 6 < D.outDegOn W w + D.inDegOn W w := by omega
            have hlt : ∑ _u ∈ W, 6 < ∑ u ∈ W, (D.outDegOn W u + D.inDegOn W u) :=
              Finset.sum_lt_sum (fun u hu => by have := hW_tot_le u hu; have := hW_tot6 u hu; omega) ⟨w, hw, hgt⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hT_reg : ∀ w ∈ W, D.inDegOn W w = 3 ∧ D.outDegOn W w = 3 ∧ D.totDegOn W w = 6 := fun w hw => by
            have := hW_in3 w hw; have := hT_out_le_eq w hw; have := hW_tot6 w hw; exact ⟨by omega, by omega, by omega⟩
          have hT_ori : ∀ u ∈ W, ∀ v ∈ W, D.adj u v → ¬ D.adj v u := by
            intro u hu v hv huv hvu
            have hcard_u : (D.outNbrsOn W u ∪ D.inNbrsOn W u).card = 6 := by
              rw [← D.undirNbrsOn_eq_union W u]; exact hW_tot6 u hu
            have hcard_inter : 1 ≤ (D.outNbrsOn W u ∩ D.inNbrsOn W u).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
                ⟨D.mem_outNbrsOn.mpr ⟨hv, huv⟩, D.mem_inNbrsOn.mpr ⟨hv, hvu⟩⟩⟩
            have hiu := Finset.card_union_add_card_inter (D.outNbrsOn W u) (D.inNbrsOn W u)
            have := hT_out_le_eq u hu
            unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn at this
            omega
          have hW_ge7 : 7 ≤ W.card := by
            obtain ⟨w₀, hw₀⟩ := hWne
            have hsub : D.undirNbrsOn W w₀ ⊆ W.erase w₀ := fun u hu =>
              Finset.mem_erase.mpr ⟨by rintro rfl; rcases (D.mem_undirNbrsOn.mp hu).2 with h | h <;> exact D.loopless u h,
                (D.mem_undirNbrsOn.mp hu).1⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hw₀] at hle
            have h6 := hW_tot6 w₀ hw₀; unfold HoleRotation.Digraph.totDegOn at h6; omega
          by_cases h7 : W.card = 7
          · exact regular_seven_tournament_kp_cover D W h7 hT_ori hT_reg
          · have hconn_u : ∀ u ∈ W, ∀ v ∈ W, ureach D W u v := fun u hu v hv =>
              reflTransGen_mono (fun _ _ h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) (hstrong u hu v hv)
            obtain ⟨col, hcol⟩ := brooks_regular_coloring D (Δ := 6) (by omega) W hconn_u hW_tot6 (by omega)
            exact hasKPCoverProb_of_six_coloring D W hΔ hcol
        · -- `D[T]` is 5-degenerate ⇒ greedy proper 6-coloring!
          push Not at hcore
          have hex_6col : ∀ S : Finset V, S ⊆ T →
              ∃ col : V → Fin 6, ∀ u ∈ S, ∀ v ∈ S, D.adj u v → col u ≠ col v := by
            intro S
            induction hm : S.card using Nat.strong_induction_on generalizing S with
            | h m ihm =>
              intro hST
              by_cases hSne : S.Nonempty
              · obtain ⟨v₀, hv₀, hdeg5⟩ := hcore S hST hSne
                have hlt : (S.erase v₀).card < m := by rw [← hm]; exact Finset.card_erase_lt_of_mem hv₀
                obtain ⟨col', hcol'⟩ := ihm (S.erase v₀).card hlt (S.erase v₀) rfl
                  ((Finset.erase_subset v₀ S).trans hST)
                have hused_lt : ((D.undirNbrsOn S v₀).image col').card < (Finset.univ : Finset (Fin 6)).card := by
                  rw [Finset.card_univ, Fintype.card_fin]
                  calc ((D.undirNbrsOn S v₀).image col').card
                      ≤ D.totDegOn S v₀ := Finset.card_image_le
                    _ < 6 := hdeg5
                obtain ⟨c₀, -, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
                let col : V → Fin 6 := Function.update col' v₀ c₀
                refine ⟨col, fun u hu v hv hadj => ?_⟩
                by_cases hu0 : u = v₀
                · subst hu0
                  have hvne : v ≠ u := fun h => D.loopless u (h ▸ hadj)
                  simp only [col, Function.update_self, Function.update_of_ne hvne]
                  intro heq; apply hc₀_not
                  exact Finset.mem_image.mpr ⟨v, D.mem_undirNbrsOn.mpr ⟨hv, Or.inl hadj⟩, heq.symm⟩
                · by_cases hv0 : v = v₀
                  · subst hv0
                    simp only [col, Function.update_self, Function.update_of_ne hu0]
                    intro heq; apply hc₀_not
                    exact Finset.mem_image.mpr ⟨u, D.mem_undirNbrsOn.mpr ⟨hu, Or.inr hadj⟩, heq⟩
                  · simp only [col, Function.update_of_ne hu0, Function.update_of_ne hv0]
                    exact hcol' u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) hadj
              · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
                exact ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
          obtain ⟨col, hcol⟩ := hex_6col T Finset.Subset.rfl
          exact hasKPCoverProb_of_six_coloring D T hΔ hcol
      · -- Not strongly connected: split along a nonempty proper out-closed subset `C ⊂ T`!
        push Not at hstrong
        rcases hstrong with ⟨u₀, hu₀T, v₀, hv₀T, hno_uv⟩
        let C : Finset V := T.filter (fun w => Relation.ReflTransGen (D.stepIn T) u₀ w)
        have hCT : C ⊆ T := Finset.filter_subset _ T
        have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨hu₀T, Relation.ReflTransGen.refl⟩
        have hv₀NotC : v₀ ∉ C := fun h => hno_uv (Finset.mem_filter.mp h).2
        have hC_lt : C.card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCT, fun h => hv₀NotC (h.symm ▸ hv₀T)⟩)
        have hR_lt : (T \ C).card < n := by
          rw [Finset.card_sdiff_of_subset hCT, hn]
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨u₀, hu₀C⟩
          have hle : C.card ≤ T.card := Finset.card_le_card hCT
          omega
        have hno_CR : ∀ u ∈ C, ∀ v ∈ T \ C, ¬ D.adj u v := fun u hu v hv huv =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 ⟨hCT hu, (Finset.mem_sdiff.mp hv).1, huv⟩⟩)
        have hC_prob := ih C.card hC_lt C (fun v hv => (D.inDegOn_mono hCT v).trans (hΔ v (hCT hv))) rfl
        have hR_prob := ih (T \ C).card hR_lt (T \ C)
          (fun v hv => (D.inDegOn_mono Finset.sdiff_subset v).trans (hΔ v (Finset.sdiff_subset hv))) rfl
        exact hasKPCoverProb_of_outClosed D hCT hno_CR hC_prob hR_prob
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne; subst hTne
      let μ0 : Finset V → ℝ := fun K => if K = ∅ then 1 else 0
      have hEq : (∅ : Finset V).powerset.filter D.IsKernelPerfect = {∅} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
        refine ⟨fun h => h.1, fun h => ⟨h, fun U hU => ?_⟩⟩
        rw [h] at hU; rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h' => False.elim (Finset.notMem_empty _ h'), Finset.empty_subset _⟩
      refine ⟨μ0, ⟨fun K _ => by dsimp only [μ0]; split_ifs <;> norm_num,
        fun K hK => by
          have hne : K ≠ ∅ := fun h => hK (by rw [hEq, h]; exact Finset.mem_singleton_self _)
          simp [μ0, hne],
        by rw [hEq]; simp [μ0]⟩, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- **PRIORITY #2 (`Astra #116 §4`, `HoleRotation` distribution form):**
Every finite sink-free digraph `D` (digons allowed, unbounded `Δ⁺`!) with `Δ⁻(D) ≤ 4` admits a
probability distribution over classical 2-QKs assigning marginal load `≤ 19 / 30` to every vertex. -/
theorem deltaIn_le_four_vQK_dist_19_30 (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 4) :
    ∃ μ : Finset V → ℝ, HoleRotation.Digraph.IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 19 / 30 := by
  refine D.indep_support_principle (D.qkFinset 2) (D.qkFinset_nonempty le_rfl)
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) (by norm_num : (1 / 2 : ℝ) ≤ 19 / 30) (fun S hS => ?_)
  choose ex hex using hsf
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := Finset.disjoint_left.mpr fun s hs hT => by
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  have hT_inDeg : ∀ y ∈ T, D.inDegOn T y ≤ 3 := by
    intro y hyT
    rcases Finset.mem_image.mp hyT with ⟨s, hsS, rfl⟩
    have hsub : insert s (D.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with hus | huT
      · rw [hus]; exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex s⟩
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp huT).2⟩
    have hs_not : s ∉ D.inNbrsOn T (ex s) := fun h =>
      Finset.disjoint_left.mp hdisj_ST hsS (D.mem_inNbrsOn.mp h).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs_not] at hcard
    have hΔy := hΔ (ex s)
    unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn at hΔy
    unfold HoleRotation.Digraph.inNbrs at hcard
    unfold HoleRotation.Digraph.inDegOn; omega
  obtain ⟨ρ, hρ_prob, hρ_cov⟩ := inDegOn_le_three_kp_cover_11_30 D T hT_inDeg
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  have hex_Q : ∀ K : Finset V, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      (K ∈ KP → Disjoint Q (D.inNbrsSet K \ K)) := fun K => by
    by_cases hK : K ∈ KP
    · obtain ⟨Q, hQ, _, hdisj⟩ := D.target_lemma K (Finset.mem_filter.mp hK).2
      exact ⟨Q, hQ, fun _ => hdisj⟩
    · obtain ⟨Q, hQ, _⟩ := exists_min_qk D
      exact ⟨Q, hQ, fun h => False.elim (hK h)⟩
  choose Qof hQof_qk hQof_disj using hex_Q
  let ν : Finset V → ℝ := fun Q => ∑ K ∈ KP.filter (fun K => Qof K = Q), ρ K
  have hν_prob : HoleRotation.Digraph.IsProbDist (D.qkFinset 2) ν := by
    refine ⟨fun Q _ => Finset.sum_nonneg fun K hK => hρ_prob.1 K (Finset.filter_subset _ KP hK),
      fun Q hQ => ?_, ?_⟩
    · have hemp : KP.filter (fun K => Qof K = Q) = ∅ := by
        ext K; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hEq; exact hQ (D.mem_qkFinset.mpr (hEq ▸ hQof_qk K))
      simp [ν, hemp]
    · have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2) : Set (Finset V))
          (fun Q => KP.filter (fun K => Qof K = Q)) := fun Q₁ _ Q₂ _ hne =>
        Finset.disjoint_left.mpr fun K h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hpart : (D.qkFinset 2).biUnion (fun Q => KP.filter (fun K => Qof K = Q)) = KP := by
        ext K; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hK, _⟩ => hK, fun hK => ⟨Qof K, D.mem_qkFinset.mpr (hQof_qk K), hK, rfl⟩⟩
      rw [← Finset.sum_biUnion hdisj, hpart, hρ_prob.2.2]
  refine ⟨ν, hν_prob, fun s hsS => ?_⟩
  have hload_eq : ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then ν Q else 0) =
      ∑ K ∈ KP.filter (fun K => s ∈ Qof K), ρ K := by
    rw [← Finset.sum_filter]
    have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => s ∈ Q)) : Set (Finset V))
        (fun Q => KP.filter (fun K => Qof K = Q)) := fun Q₁ _ Q₂ _ hne =>
      Finset.disjoint_left.mpr fun K h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion (fun Q => KP.filter (fun K => Qof K = Q)) =
        KP.filter (fun K => s ∈ Qof K) := by
      ext K; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hsQ⟩, hK, hEq⟩ => ⟨hK, hEq.symm ▸ hsQ⟩,
        fun ⟨hK, hsQ⟩ => ⟨Qof K, ⟨D.mem_qkFinset.mpr (hQof_qk K), hsQ⟩, hK, rfl⟩⟩
    rw [← Finset.sum_biUnion hdisj, hpart]
  have hdisj_K : Disjoint (KP.filter (fun K => s ∈ Qof K)) (KP.filter (fun K => ex s ∈ K)) := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hK, hsQ⟩
    have hexK : ex s ∈ K := (Finset.mem_filter.mp h2).2
    have hKT : K ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    have hs_notK : s ∉ K := fun h => Finset.disjoint_left.mp hdisj_ST hsS (hKT h)
    have hs_diff : s ∈ D.inNbrsSet K \ K :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨ex s, hexK, hex s⟩⟩, hs_notK⟩
    exact Finset.disjoint_left.mp (hQof_disj K hK) hsQ hs_diff
  have hsum_le1 : (∑ K ∈ KP.filter (fun K => s ∈ Qof K), ρ K) +
      (∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K) ≤ 1 := by
    rw [← Finset.sum_union hdisj_K, ← hρ_prob.2.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.filter_subset _ KP) (Finset.filter_subset _ KP))
      (fun K hK _ => hρ_prob.1 K hK)
  have hcov_s : (11 / 30 : ℝ) ≤ ∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K := by
    rw [Finset.sum_filter]; exact hρ_cov (ex s) (Finset.mem_image_of_mem ex hsS)
  rw [hload_eq]; linarith

/-- **PRIORITY #2 (`Astra #116 §4`, `DPCG.vQK` form, strictly beating `23 / 35`!):**
Every finite nonempty sink-free digraph `D : DPCG.SimpleDigraph V` (digons allowed, unbounded `Δ⁺`!)
with `Δ⁻(D) ≤ 4` satisfies `DPCG.vQK D 2 ≤ 19 / 30 < 23 / 35`. -/
theorem deltaIn_le_four_vQK_le_19_30 [Nonempty V] [DecidableEq V]
    (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 4) :
    DPCG.vQK D 2 ≤ 19 / 30 ∧ (19 / 30 : ℝ) < 23 / 35 := by
  have hΔ_hr : ∀ v : V, (dpcgToHR D).inDeg v ≤ 4 := by
    intro v
    have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
      ext u; simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
    dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
    rw [heq]; exact hΔ v
  obtain ⟨μ, hprob, hload⟩ :=
    deltaIn_le_four_vQK_dist_19_30 (dpcgToHR D) ((dpcgToHR_isSinkFree_iff D).mpr hsf) hΔ_hr
  have hbij_sum : ∀ f : Finset V → ℝ,
      ∑ Q : DPCG.QKSet D 2, f Q.1 = ∑ Q ∈ (dpcgToHR D).qkFinset 2, f Q := by
    intro f
    have himg : (Finset.univ : Finset (DPCG.QKSet D 2)).image Subtype.val =
        (dpcgToHR D).qkFinset 2 := by
      ext Q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, HoleRotation.Digraph.mem_qkFinset,
        dpcgToHR_isQuasiKernel_iff]
      exact ⟨fun ⟨Q', hQ'⟩ => hQ' ▸ Q'.2, fun hQ => ⟨⟨Q, hQ⟩, rfl⟩⟩
    rw [← himg, Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
  let y : DPCG.Simplex (DPCG.QKSet D 2) :=
    { toFun := fun Q => μ Q.1
      nonneg := fun Q =>
        hprob.1 Q.1 ((HoleRotation.Digraph.mem_qkFinset).mpr
          ((dpcgToHR_isQuasiKernel_iff D 2 Q.1).mpr Q.2))
      sum_eq_one := by rw [hbij_sum μ]; exact hprob.2.2 }
  refine ⟨(DPCG.vDual_le_colMax (DPCG.qkMemMatrix D 2) y).trans ?_, by norm_num⟩
  rw [DPCG.colMax_le_iff]
  intro v
  have hcol : DPCG.matTVec (DPCG.qkMemMatrix D 2) y v =
      ∑ Q ∈ (dpcgToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0) := by
    unfold DPCG.matTVec DPCG.qkMemMatrix
    rw [← hbij_sum (fun Q => if v ∈ Q then μ Q else 0)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change (if v ∈ Q.1 then (1 : ℝ) else 0) * μ Q.1 = if v ∈ Q.1 then μ Q.1 else 0
    split_ifs <;> ring
  rw [hcol]; convert hload v

end WeightedIndegreeFour

/-! ## Section 5: Generalized All-`c` Strong-Prime Reduction (`0 < c ≤ 1/2`, `Astra #116 §5.1`) -/

section AllCStrongPrimeReduction

/-- Orientedness (asymmetry / digon-freeness) on `Coverage.Digraph`. -/
def CovIsOriented {V : Type*} (D : Coverage.Digraph V) : Prop :=
  ∀ u v : V, D.adj u v → ¬ D.adj v u

/-- Vertex type of the `2n + 6` Prime Extension `D*` (`Astra #116 §5.1`):
- `Sum.inl (Sum.inl v)` = old vertex `v ∈ V`,
- `Sum.inl (Sum.inr ())` = twin `p` of `x₀`,
- `Sum.inr (Sum.inl 0..3)` = gadget `{a, b, c, e}`,
- `Sum.inr (Sum.inr i)` = private predecessor `s_i` for `i ∈ V ⊕ Unit`. -/
abbrev PrimeExtV (V : Type*) := (V ⊕ Unit) ⊕ Fin 4 ⊕ (V ⊕ Unit)

private def primeCoreProj {V : Type*} (x₀ : V) : V ⊕ Unit → V
  | Sum.inl v => v
  | Sum.inr () => x₀

/-- The `2n + 6` Prime Extension digraph `D*` of `D` anchored at `x₀ ∈ V` (`Astra #116 §5.1`). -/
def primeExt {V : Type*} (D : Coverage.Digraph V) (x₀ : V) : Coverage.Digraph (PrimeExtV V) where
  adj x y := match x, y with
    | Sum.inl i, Sum.inl j => D.adj (primeCoreProj x₀ i) (primeCoreProj x₀ j)
    | Sum.inl i, Sum.inr (Sum.inl k) => i = Sum.inr () ∧ k = 0
    | Sum.inr (Sum.inl k₁), Sum.inr (Sum.inl k₂) =>
        (k₁ = 0 ∧ (k₂ = 1 ∨ k₂ = 2 ∨ k₂ = 3)) ∨ (k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 3)
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inr _) => k = 3
    | Sum.inr (Sum.inr i), Sum.inl j => i = j
    | _, _ => False
  loopless x := by
    cases x with
    | inl i => exact D.loopless (primeCoreProj x₀ i)
    | inr r =>
      cases r with
      | inl k => fin_cases k <;> simp
      | inr i => exact id

lemma primeExt_card {V : Type*} [Fintype V] :
    Fintype.card (PrimeExtV V) = 2 * Fintype.card V + 6 := by
  simp only [PrimeExtV, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

lemma primeExt_isOriented {V : Type*} (D : Coverage.Digraph V) (x₀ : V)
    (hori : CovIsOriented D) : CovIsOriented (primeExt D x₀) := by
  intro x y hxy hyx
  rcases x with i | (k₁ | i) <;> rcases y with j | (k₂ | j)
  · exact hori _ _ hxy hyx
  · exact hyx
  · exact hxy
  · exact hxy
  · fin_cases k₁ <;> fin_cases k₂ <;> simp [primeExt] at hxy hyx
  · exact hyx
  · exact hyx
  · exact hxy
  · exact hxy

lemma primeExt_isStronglyConnected {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (x₀ : V) (hcard2 : 2 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected) :
    (primeExt D x₀).IsStronglyConnected := by
  let D' := primeExt D x₀
  let p : PrimeExtV V := Sum.inl (Sum.inr ())
  let a : PrimeExtV V := Sum.inr (Sum.inl 0)
  let b : PrimeExtV V := Sum.inr (Sum.inl 1)
  let c : PrimeExtV V := Sum.inr (Sum.inl 2)
  let e : PrimeExtV V := Sum.inr (Sum.inl 3)
  -- Since `|V| ≥ 2` and `D` is strongly connected, `x₀` has a predecessor `y₂ ≠ x₀`.
  have hex_pred : ∃ y₂ : V, D.adj y₂ x₀ := by
    have hex_ne : ∃ z : V, z ≠ x₀ := by
      by_contra hnone; push Not at hnone
      have hsub : (Finset.univ : Finset V) ⊆ {x₀} := fun z _ => Finset.mem_singleton.mpr (hnone z)
      have := Finset.card_le_card hsub; rw [Finset.card_univ, Finset.card_singleton] at this; omega
    rcases hex_ne with ⟨z, hzx⟩
    have hr := hstrong z x₀
    cases hr with
    | refl => exact False.elim (hzx rfl)
    | tail _ hyx => exact ⟨_, hyx⟩
  rcases hex_pred with ⟨y₂, hy₂⟩
  -- Lift `D.Reaches u v` to `D'.Reaches (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v))`.
  have hlift : ∀ u v : V, D.Reaches u v →
      D'.Reaches (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ huv ih => exact Relation.ReflTransGen.tail ih huv
  -- First show `p` reaches EVERY vertex of `PrimeExtV V`!
  have hp_to_all : ∀ x : PrimeExtV V, D'.Reaches p x := by
    have hpa : D'.Reaches p a := Relation.ReflTransGen.single ⟨rfl, rfl⟩
    have hae : D'.Reaches a e := Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    have hpe : D'.Reaches p e := hpa.trans hae
    intro x
    rcases x with i | (k | i)
    · exact (hpe.trans (Relation.ReflTransGen.single (b := Sum.inr (Sum.inr i)) rfl)).trans
        (Relation.ReflTransGen.single rfl)
    · fin_cases k
      · exact hpa
      · exact hpa.trans (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩))
      · exact hpa.trans (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))
      · exact hpe
    · exact hpe.trans (Relation.ReflTransGen.single rfl)
  -- Next show EVERY vertex of `PrimeExtV V` reaches `p`!
  have hall_to_p : ∀ x : PrimeExtV V, D'.Reaches x p := by
    have hcore_to_p : ∀ i : V ⊕ Unit, D'.Reaches (Sum.inl i) p := by
      intro i
      cases i with
      | inr u => cases u; exact Relation.ReflTransGen.refl
      | inl v =>
        exact (hlift v y₂ (hstrong v y₂)).trans (Relation.ReflTransGen.single hy₂)
    have he_to_p : D'.Reaches e p :=
      (Relation.ReflTransGen.single (r := D'.adj) (a := e) (b := Sum.inr (Sum.inr (Sum.inr ()))) rfl).trans
        (Relation.ReflTransGen.single (r := D'.adj) (a := Sum.inr (Sum.inr (Sum.inr ()))) (b := p) rfl)
    intro x
    rcases x with i | (k | i)
    · exact hcore_to_p i
    · fin_cases k
      · exact (Relation.ReflTransGen.single (b := e) (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)).trans he_to_p
      · exact (Relation.ReflTransGen.single (b := c) (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans
          ((Relation.ReflTransGen.single (b := e) (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans he_to_p)
      · exact (Relation.ReflTransGen.single (b := e) (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans he_to_p
      · exact he_to_p
    · exact (Relation.ReflTransGen.single (r := D'.adj) (a := Sum.inr (Sum.inr i)) (b := Sum.inl i) rfl).trans
        (hcore_to_p i)
  intro u v
  exact (hall_to_p u).trans (hp_to_all v)

lemma primeExt_isPrime {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (x₀ : V) (hcard2 : 2 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected) :
    (primeExt D x₀).IsPrime := by
  let D' := primeExt D x₀
  have hstr' : D'.IsStronglyConnected := primeExt_isStronglyConnected D x₀ hcard2 hstrong
  intro M ⟨hMod, hM2, hMlt⟩
  -- Every proper nonempty module in a strongly connected digraph has an exterior predecessor `w_in ∉ M`.
  have hex_win : ∃ w : PrimeExtV V, w ∉ M ∧ ∀ x ∈ M, D'.adj w x := by
    obtain ⟨u, huM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    have hex_out : ∃ z : PrimeExtV V, z ∉ M := by
      by_contra hnone; push Not at hnone
      have hEq : M = Finset.univ := Finset.eq_univ_iff_forall.mpr hnone
      rw [hEq, Finset.card_univ] at hMlt; omega
    rcases hex_out with ⟨z, hzNotM⟩
    have hr := hstr' z u
    have hstep : ∀ a b : PrimeExtV V, D'.Reaches a b → a ∉ M → b ∈ M →
        ∃ w ∉ M, ∃ m ∈ M, D'.adj w m := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro ha hb; exact False.elim (ha hb)
      | @head x y hxy _ ih =>
        intro hx hb
        by_cases hy : y ∈ M
        · exact ⟨x, hx, y, hy, hxy⟩
        · exact ih hy hb
    obtain ⟨w, hwNotM, m, hmM, hwm⟩ := hstep z u hr hzNotM huM
    exact ⟨w, hwNotM, fun x hxM => (hMod m hmM x hxM w hwNotM).2.mp hwm⟩
  rcases hex_win with ⟨w_in, hw_in_notM, hw_in_all⟩
  -- Helper: any `x ∈ M` has a distinct companion `y ∈ M`.
  have hex_other : ∀ x ∈ M, ∃ y ∈ M, y ≠ x := fun x hx => by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
    by_cases hax : a = x
    · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
    · exact ⟨a, ha, hax⟩
  let a : PrimeExtV V := Sum.inr (Sum.inl 0)
  let b : PrimeExtV V := Sum.inr (Sum.inl 1)
  let c : PrimeExtV V := Sum.inr (Sum.inl 2)
  let e : PrimeExtV V := Sum.inr (Sum.inl 3)
  let p : PrimeExtV V := Sum.inl (Sum.inr ())
  -- 1. No `s_i` can belong to `M`.
  have hno_s : ∀ i : V ⊕ Unit, Sum.inr (Sum.inr i) ∉ M := by
    intro i hsiM
    have hwin_eq : w_in = e := by
      have h := hw_in_all (Sum.inr (Sum.inr i)) hsiM
      rcases w_in with j | (k | j)
      · exact False.elim h
      · dsimp only [D', primeExt] at h; subst h; rfl
      · exact False.elim h
    have hall_s : ∀ x ∈ M, ∃ j : V ⊕ Unit, x = Sum.inr (Sum.inr j) := by
      intro x hxM
      have h := hw_in_all x hxM; rw [hwin_eq] at h
      rcases x with j | (k | j)
      · exact False.elim h
      · fin_cases k <;> simp [D', primeExt, e] at h
      · exact ⟨j, rfl⟩
    obtain ⟨v, hvM, hvs⟩ := hex_other _ hsiM
    obtain ⟨j, rfl⟩ := hall_s v hvM
    have hij : i ≠ j := fun h => hvs (congrArg (fun t => Sum.inr (Sum.inr t)) h.symm)
    have hi_notM : Sum.inl i ∉ M := fun h => by rcases hall_s _ h with ⟨_, hc⟩; cases hc
    have hsj_i : D'.adj (Sum.inr (Sum.inr j)) (Sum.inl i) :=
      (hMod (Sum.inr (Sum.inr i)) hsiM (Sum.inr (Sum.inr j)) hvM (Sum.inl i) hi_notM).1.mp rfl
    exact hij hsj_i.symm
  -- 2. `e ∉ M`.
  have hno_e : e ∉ M := by
    intro heM
    obtain ⟨v, hvM, hve⟩ := hex_other e heM
    have hsp_notM : Sum.inr (Sum.inr (Sum.inr ())) ∉ M := hno_s (Sum.inr ())
    have hv_sp : D'.adj v (Sum.inr (Sum.inr (Sum.inr ()))) :=
      (hMod e heM v hvM _ hsp_notM).1.mp rfl
    rcases v with j | (k | j)
    · exact hv_sp
    · dsimp only [D', primeExt] at hv_sp; subst hv_sp; exact hve rfl
    · exact hv_sp
  -- 3. `a ∉ M`.
  have hno_a : a ∉ M := by
    intro haM
    have hwin_eq : w_in = p := by
      have h := hw_in_all a haM
      rcases w_in with j | (k | j)
      · dsimp only [D', primeExt, a] at h; rw [h.1]
      · fin_cases k <;> simp [D', primeExt, a] at h
      · exact False.elim h
    obtain ⟨v, hvM, hva⟩ := hex_other a haM
    have hpv : D'.adj p v := hwin_eq ▸ hw_in_all v hvM
    have hve : D'.adj v e := (hMod a haM v hvM e hno_e).1.mp (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    rcases v with j | (k | j)
    · simp [D', primeExt, e] at hve
    · dsimp only [D', primeExt, p] at hpv; rw [hpv.2] at hva; exact hva rfl
    · exact hpv
  -- 4. `b ∉ M`.
  have hno_b : b ∉ M := by
    intro hbM
    obtain ⟨v, hvM, hvb⟩ := hex_other b hbM
    have hav : D'.adj a v := (hMod b hbM v hvM a hno_a).2.mp (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hvc : v = c := by
      rcases v with j | (k | j)
      · exact False.elim hav
      · fin_cases k
        · exact False.elim (by simp [D', primeExt, a] at hav)
        · exact False.elim (hvb rfl)
        · rfl
        · exact False.elim (hno_e hvM)
      · exact False.elim (by simp [D', primeExt, a] at hav)
    have hbe : D'.adj b e := (hMod c (hvc ▸ hvM) b hbM e hno_e).1.mp (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp [D', primeExt, b, e] at hbe
  -- 5. `c ∉ M`.
  have hno_c : c ∉ M := by
    intro hcM
    obtain ⟨v, hvM, hvc⟩ := hex_other c hcM
    have hve : D'.adj v e := (hMod c hcM v hvM e hno_e).1.mp (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases v with j | (k | j)
    · simp [D', primeExt, e] at hve
    · fin_cases k
      · exact hno_a hvM
      · exact False.elim (by simp [D', primeExt, e] at hve)
      · exact hvc rfl
      · exact hno_e hvM
    · exact hve
  -- 6. Every element of `M` must lie in `Core`, distinguished by its private `s_i ∉ M`!
  obtain ⟨u, huM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  have hu_core : ∃ i : V ⊕ Unit, u = Sum.inl i := by
    rcases u with i | (k | i)
    · exact ⟨i, rfl⟩
    · fin_cases k
      · exact False.elim (hno_a huM)
      · exact False.elim (hno_b huM)
      · exact False.elim (hno_c huM)
      · exact False.elim (hno_e huM)
    · exact False.elim (hno_s i huM)
  rcases hu_core with ⟨i, rfl⟩
  obtain ⟨v, hvM, hvu⟩ := hex_other (Sum.inl i) huM
  have hsi_v : D'.adj (Sum.inr (Sum.inr i)) v :=
    (hMod (Sum.inl i) huM v hvM (Sum.inr (Sum.inr i)) (hno_s i)).2.mp rfl
  rcases v with j | (k | j)
  · dsimp only [D', primeExt] at hsi_v; exact hvu (congrArg Sum.inl hsi_v.symm)
  · exact hsi_v
  · exact hsi_v

/-- **Prime Extension Lemma (`Astra #116 §5.1`, eq. (P)):**
For EVERY strongly connected digraph `D` (`|V| ≥ 2`), `x₀ ∈ V`, nonnegative `f : V → ℝ`, and `λ ≥ 0`,
extending `f` by zero onto `primeExt D x₀` (`2n + 6` vertices, strongly connected, prime, and
oriented whenever `D` is oriented) preserves the exact maximum of `f(I(Q)) + λ * f(Q)` over QKs! -/
theorem prime_extension_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (x₀ : V) (hcard2 : 2 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected)
    (f : V → ℝ) (hf : ∀ v : V, 0 ≤ f v) (lam : ℝ) (hlam : 0 ≤ lam) :
    let D' := primeExt D x₀
    let f' : PrimeExtV V → ℝ := fun x => match x with
      | Sum.inl (Sum.inl v) => f v
      | _ => 0
    Fintype.card (PrimeExtV V) = 2 * Fintype.card V + 6 ∧
    D'.IsStronglyConnected ∧
    D'.IsPrime ∧
    (CovIsOriented D → CovIsOriented D') ∧
    (∀ Q' : Finset (PrimeExtV V), D'.IsQuasiKernel Q' →
      ∃ Q : Finset V, D.IsQuasiKernel Q ∧
        (∑ x ∈ D'.inN Q', f' x) + lam * (∑ x ∈ Q', f' x) ≤
        (∑ v ∈ D.inN Q, f v) + lam * (∑ v ∈ Q, f v)) ∧
    (∀ Q : Finset V, D.IsQuasiKernel Q →
      ∃ Q' : Finset (PrimeExtV V), D'.IsQuasiKernel Q' ∧
        (∑ v ∈ D.inN Q, f v) + lam * (∑ v ∈ Q, f v) =
        (∑ x ∈ D'.inN Q', f' x) + lam * (∑ x ∈ Q', f' x)) := by
  intro D' f'
  let a : PrimeExtV V := Sum.inr (Sum.inl 0)
  let b : PrimeExtV V := Sum.inr (Sum.inl 1)
  let c : PrimeExtV V := Sum.inr (Sum.inl 2)
  let e : PrimeExtV V := Sum.inr (Sum.inl 3)
  let p : PrimeExtV V := Sum.inl (Sum.inr ())
  -- Helper: rewriting sums of `f'` over any subset `S ⊆ PrimeExtV V` to sums of `f` over old vertices.
  have hsum_f' : ∀ S : Finset (PrimeExtV V),
      ∑ x ∈ S, f' x = ∑ v ∈ Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ S), f v := by
    intro S
    let oldS : Finset (PrimeExtV V) :=
      (Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ S)).image (fun v => Sum.inl (Sum.inl v))
    have hsub : oldS ⊆ S := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
    have hzero : ∀ x ∈ S, x ∉ oldS → f' x = 0 := by
      intro x hxS hxNot
      rcases x with (v | u) | (k | i)
      · exact False.elim (hxNot (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxS⟩, rfl⟩))
      · rfl
      · rfl
      · rfl
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image (fun u _ v _ h => Sum.inl_injective (Sum.inl_injective h))]
  refine ⟨primeExt_card, primeExt_isStronglyConnected D x₀ hcard2 hstrong,
    primeExt_isPrime D x₀ hcard2 hstrong, primeExt_isOriented D x₀, ?_, ?_⟩
  · -- Upper bound: project `Q'` to `Q` on `V` identifying `p` with `x₀`!
    intro Q' hQ'
    have ha_notQ' : a ∉ Q' := by
      intro haQ'
      have hb_notQ' : b ∉ Q' := fun hbQ' => hQ'.1 a haQ' b hbQ' (Or.inl ⟨rfl, Or.inl rfl⟩)
      have hc_notQ' : c ∉ Q' := fun hcQ' => hQ'.1 a haQ' c hcQ' (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      have he_notQ' : e ∉ Q' := fun heQ' => hQ'.1 a haQ' e heQ' (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
      have hb2 : b ∈ D'.closedIn (D'.closedIn Q') := by rw [hQ'.2]; exact Finset.mem_univ b
      have hb_out : ∀ y, D'.adj b y → y = c := fun y hby => by
        rcases y with j | (k | j)
        · exact False.elim hby
        · fin_cases k <;> simp [D', primeExt, b, c] at hby ⊢
        · simp [D', primeExt, b] at hby
      have hc_out : ∀ y, D'.adj c y → y = e := fun y hcy => by
        rcases y with j | (k | j)
        · exact False.elim hcy
        · fin_cases k <;> simp [D', primeExt, c, e] at hcy ⊢
        · simp [D', primeExt, c] at hcy
      rcases (D'.mem_closedIn).1 hb2 with h1 | ⟨y, hy, hby⟩
      · rcases (D'.mem_closedIn).1 h1 with hbq | ⟨y, hyq, hby⟩
        · exact hb_notQ' hbq
        · rw [hb_out y hby] at hyq; exact hc_notQ' hyq
      · rw [hb_out y hby] at hy
        rcases (D'.mem_closedIn).1 hy with hcq | ⟨z, hzq, hcz⟩
        · exact hc_notQ' hcq
        · rw [hc_out z hcz] at hzq; exact he_notQ' hzq
    let Q : Finset V := Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ Q' ∨ (v = x₀ ∧ p ∈ Q'))
    have hQ_ind : D.IsIndep Q := by
      intro u hu v hv huv
      rcases (Finset.mem_filter.mp hu).2 with hu' | ⟨rfl, hp'⟩ <;>
      rcases (Finset.mem_filter.mp hv).2 with hv' | ⟨rfl, hp''⟩
      · exact hQ'.1 _ hu' _ hv' huv
      · exact hQ'.1 _ hu' p hp'' huv
      · exact hQ'.1 p hp' _ hv' huv
      · exact D.loopless _ huv
    have hQ_qk : D.IsQuasiKernel Q := by
      refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
      have hv2 : Sum.inl (Sum.inl v) ∈ D'.closedIn (D'.closedIn Q') := by rw [hQ'.2]; exact Finset.mem_univ _
      have hold_out : ∀ (u : V) (y : PrimeExtV V), D'.adj (Sum.inl (Sum.inl u)) y →
          ∃ j : V ⊕ Unit, y = Sum.inl j ∧ D.adj u (primeCoreProj x₀ j) := by
        intro u y huy
        rcases y with j | (k | j)
        · exact ⟨j, rfl, huy⟩
        · exact False.elim (by cases huy.1)
        · exact False.elim huy
      have hcore_out : ∀ (i : V ⊕ Unit) (y : PrimeExtV V), y ∈ Q' → D'.adj (Sum.inl i) y →
          ∃ w ∈ Q, D.adj (primeCoreProj x₀ i) w := by
        intro i y hyQ' hiy
        rcases y with j | (k | j)
        · refine ⟨primeCoreProj x₀ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hiy⟩
          cases j with
          | inl w => exact Or.inl hyQ'
          | inr u => cases u; exact Or.inr ⟨rfl, hyQ'⟩
        · exfalso; dsimp only [D', primeExt] at hiy; rw [hiy.2] at hyQ'; exact ha_notQ' hyQ'
        · exact False.elim hiy
      have hcore_memQ : ∀ i : V ⊕ Unit, Sum.inl i ∈ Q' → primeCoreProj x₀ i ∈ Q := fun i hi => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases i with
        | inl w => exact Or.inl hi
        | inr u => cases u; exact Or.inr ⟨rfl, hi⟩
      rcases (D'.mem_closedIn).1 hv2 with h1 | ⟨y, hy, hvy⟩
      · rcases (D'.mem_closedIn).1 h1 with hvQ' | ⟨y, hyQ', hvy⟩
        · exact D.subset_closedIn _ (D.subset_closedIn _ (hcore_memQ (Sum.inl v) hvQ'))
        · obtain ⟨w, hwQ, hvw⟩ := hcore_out (Sum.inl v) y hyQ' hvy
          exact D.subset_closedIn _ ((D.mem_closedIn).2 (Or.inr ⟨w, hwQ, hvw⟩))
      · obtain ⟨j, rfl, hvj⟩ := hold_out v y hvy
        rcases (D'.mem_closedIn).1 hy with hjQ' | ⟨z, hzQ', hjz⟩
        · exact D.subset_closedIn _ ((D.mem_closedIn).2 (Or.inr ⟨primeCoreProj x₀ j, hcore_memQ j hjQ', hvj⟩))
        · obtain ⟨w, hwQ, hjw⟩ := hcore_out j z hzQ' hjz
          exact (D.mem_closedIn).2 (Or.inr ⟨primeCoreProj x₀ j,
            (D.mem_closedIn).2 (Or.inr ⟨w, hwQ, hjw⟩), hvj⟩)
    refine ⟨Q, hQ_qk, ?_⟩
    rw [hsum_f' (D'.inN Q'), hsum_f' Q']
    have hin_sub : Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ D'.inN Q') ⊆ D.inN Q := by
      intro v hv
      rcases (D'.mem_inN).1 (Finset.mem_filter.mp hv).2 with ⟨y, hyQ', hvy⟩
      rcases y with j | (k | j)
      · refine (D.mem_inN).2 ⟨primeCoreProj x₀ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvy⟩
        cases j with
        | inl w => exact Or.inl hyQ'
        | inr u => cases u; exact Or.inr ⟨rfl, hyQ'⟩
      · exact False.elim (by cases hvy.1)
      · exact False.elim hvy
    have hq_sub : Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ Q') ⊆ Q := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl (Finset.mem_filter.mp hv).2⟩
    have h1 : ∑ v ∈ Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ D'.inN Q'), f v ≤
        ∑ v ∈ D.inN Q, f v := Finset.sum_le_sum_of_subset_of_nonneg hin_sub fun v _ _ => hf v
    have h2 : ∑ v ∈ Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ Q'), f v ≤
        ∑ v ∈ Q, f v := Finset.sum_le_sum_of_subset_of_nonneg hq_sub fun v _ _ => hf v
    nlinarith
  · -- Lower bound: lift `Q` to `Q_core ∪ Q_ext` with exact agreement on old vertices!
    intro Q hQ
    let Q_core : Finset (PrimeExtV V) :=
      Finset.univ.filter (fun x => match x with
        | Sum.inl (Sum.inl v) => v ∈ Q
        | Sum.inl (Sum.inr ()) => x₀ ∈ Q
        | _ => False)
    let Ext : Finset (PrimeExtV V) :=
      Finset.univ.filter (fun x => match x with
        | Sum.inr (Sum.inl _) => True
        | Sum.inr (Sum.inr i) => Sum.inl i ∉ Q_core
        | _ => False)
    obtain ⟨Q_ext_sub, hQ_ext_qk⟩ := (D'.induce Ext).chvatal_lovasz_exists_qk
    let Q_ext : Finset (PrimeExtV V) := Q_ext_sub.image Subtype.val
    have hQ_ext_sub_Ext : Q_ext ⊆ Ext := fun x hx => by rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hQ_ext_ind : D'.IsIndep Q_ext := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
      exact hQ_ext_qk.1 u' hu' v' hv' huv
    have hQ_ext_abs : ∀ x (hx : x ∈ Ext), x ∈ D'.closedInOn Ext (D'.closedInOn Ext Q_ext) := by
      intro x hx
      have hmem : (⟨x, hx⟩ : {z // z ∈ Ext}) ∈ (D'.induce Ext).closedIn ((D'.induce Ext).closedIn Q_ext_sub) := by
        rw [hQ_ext_qk.2]; exact Finset.mem_univ _
      rcases ((D'.induce Ext).mem_closedIn).1 hmem with h1 | ⟨y, hy, hxy⟩
      · rcases ((D'.induce Ext).mem_closedIn).1 h1 with hxQ | ⟨y, hyQ, hxy⟩
        · exact (D'.mem_closedInOn).2 ⟨Or.inl ((D'.mem_closedInOn).2 ⟨Or.inl (Finset.mem_image_of_mem _ hxQ), hx⟩), hx⟩
        · exact (D'.mem_closedInOn).2 ⟨Or.inl ((D'.mem_closedInOn).2 ⟨Or.inr ⟨y.1, Finset.mem_image_of_mem _ hyQ, hxy⟩, hx⟩), hx⟩
      · rcases ((D'.induce Ext).mem_closedIn).1 hy with hyQ | ⟨z, hzQ, hyz⟩
        · exact (D'.mem_closedInOn).2 ⟨Or.inr ⟨y.1, (D'.mem_closedInOn).2 ⟨Or.inl (Finset.mem_image_of_mem _ hyQ), y.2⟩, hxy⟩, hx⟩
        · exact (D'.mem_closedInOn).2 ⟨Or.inr ⟨y.1, (D'.mem_closedInOn).2 ⟨Or.inr ⟨z.1, Finset.mem_image_of_mem _ hzQ, hyz⟩, y.2⟩, hxy⟩, hx⟩
    have ha_not_ext : a ∉ Q_ext := by
      intro haQ
      have hb_not : b ∉ Q_ext := fun hbQ => hQ_ext_ind a haQ b hbQ (Or.inl ⟨rfl, Or.inl rfl⟩)
      have hc_not : c ∉ Q_ext := fun hcQ => hQ_ext_ind a haQ c hcQ (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      have he_not : e ∉ Q_ext := fun heQ => hQ_ext_ind a haQ e heQ (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
      have hbExt : b ∈ Ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
      have hb_out : ∀ y, D'.adj b y → y = c := fun y hby => by
        rcases y with j | (k | j)
        · exact False.elim hby
        · fin_cases k <;> simp [D', primeExt, b, c] at hby ⊢
        · simp [D', primeExt, b] at hby
      have hc_out : ∀ y, D'.adj c y → y = e := fun y hcy => by
        rcases y with j | (k | j)
        · exact False.elim hcy
        · fin_cases k <;> simp [D', primeExt, c, e] at hcy ⊢
        · simp [D', primeExt, c] at hcy
      rcases ((D'.mem_closedInOn).1 (hQ_ext_abs b hbExt)).1 with h1 | ⟨y, hy, hby⟩
      · rcases ((D'.mem_closedInOn).1 h1).1 with hbq | ⟨y, hyq, hby⟩
        · exact hb_not hbq
        · rw [hb_out y hby] at hyq; exact hc_not hyq
      · rw [hb_out y hby] at hy
        rcases ((D'.mem_closedInOn).1 hy).1 with hcq | ⟨z, hzq, hcz⟩
        · exact hc_not hcq
        · rw [hc_out z hcz] at hzq; exact he_not hzq
    let Q' : Finset (PrimeExtV V) := Q_core ∪ Q_ext
    have hQ'_ind : D'.IsIndep Q' := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · rcases x with (u | ⟨⟩) | (k | i) <;> rcases y with (v | ⟨⟩) | (k' | j) <;>
          simp only [Q_core, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hy1
        · exact hQ.1 u hx1 v hy1 hxy
        · exact hQ.1 u hx1 x₀ hy1 hxy
        · exact hQ.1 x₀ hx1 v hy1 hxy
        · exact hQ.1 x₀ hx1 x₀ hy1 hxy
      · rcases x with i | (k | i)
        · have hyExt : y ∈ Ext := hQ_ext_sub_Ext hy2
          rcases y with j | (k | j)
          · exact (Finset.mem_filter.mp hyExt).2
          · dsimp only [D', primeExt] at hxy; rw [hxy.2] at hy2; exact ha_not_ext hy2
          · exact hxy
        · exact (Finset.mem_filter.mp hx1).2
        · exact (Finset.mem_filter.mp hx1).2
      · have hxExt : x ∈ Ext := hQ_ext_sub_Ext hx2
        rcases x with i | (k | i)
        · exact (Finset.mem_filter.mp hxExt).2
        · rcases y with j | (k' | j)
          · exact hxy
          · exact (Finset.mem_filter.mp hy1).2
          · exact (Finset.mem_filter.mp hy1).2
        · rcases y with j | (k' | j)
          · dsimp only [D', primeExt] at hxy; rw [← hxy] at hy1
            exact (Finset.mem_filter.mp hxExt).2 hy1
          · exact hxy
          · exact hxy
      · exact hQ_ext_ind x hx2 y hy2 hxy
    have hQ'_qk : D'.IsQuasiKernel Q' := by
      refine ⟨hQ'_ind, Finset.eq_univ_iff_forall.mpr fun x => ?_⟩
      rcases x with i | (k | i)
      · have hproj2 : primeCoreProj x₀ i ∈ D.closedIn (D.closedIn Q) := by rw [hQ.2]; exact Finset.mem_univ _
        have hlift_mem : ∀ w ∈ Q, Sum.inl (Sum.inl w) ∈ Q' := fun w hw =>
          Finset.mem_union_left Q_ext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        rcases (D.mem_closedIn).1 hproj2 with h1 | ⟨y, hy, hiy⟩
        · rcases (D.mem_closedIn).1 h1 with hiQ | ⟨y, hyQ, hiy⟩
          · have hiQ' : Sum.inl i ∈ Q' := Finset.mem_union_left Q_ext (by
              cases i with
              | inl v => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩
              | inr u => cases u; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩)
            exact D'.subset_closedIn _ (D'.subset_closedIn _ hiQ')
          · exact D'.subset_closedIn _ ((D'.mem_closedIn).2 (Or.inr ⟨Sum.inl (Sum.inl y), hlift_mem y hyQ, hiy⟩))
        · rcases (D.mem_closedIn).1 hy with hyQ | ⟨z, hzQ, hyz⟩
          · exact D'.subset_closedIn _ ((D'.mem_closedIn).2 (Or.inr ⟨Sum.inl (Sum.inl y), hlift_mem y hyQ, hiy⟩))
          · exact (D'.mem_closedIn).2 (Or.inr ⟨Sum.inl (Sum.inl y),
              (D'.mem_closedIn).2 (Or.inr ⟨Sum.inl (Sum.inl z), hlift_mem z hzQ, hyz⟩), hiy⟩)
      · have hkExt : Sum.inr (Sum.inl k) ∈ Ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
        have h2 := hQ_ext_abs _ hkExt
        exact D'.closedIn_mono (Finset.inter_subset_left.trans (D'.closedIn_mono Finset.subset_union_right))
          (Finset.inter_subset_left h2)
      · by_cases hiQ : Sum.inl i ∈ Q_core
        · exact D'.subset_closedIn _ ((D'.mem_closedIn).2 (Or.inr ⟨Sum.inl i, Finset.mem_union_left Q_ext hiQ, rfl⟩))
        · have hsExt : Sum.inr (Sum.inr i) ∈ Ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩
          have h2 := hQ_ext_abs _ hsExt
          exact D'.closedIn_mono (Finset.inter_subset_left.trans (D'.closedIn_mono Finset.subset_union_right))
            (Finset.inter_subset_left h2)
    refine ⟨Q', hQ'_qk, ?_⟩
    rw [hsum_f' (D'.inN Q'), hsum_f' Q']
    have hq_eq : Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ Q') = Q := by
      ext v; simp only [Q', Q_core, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro (hv | hv2)
        · exact hv
        · exact False.elim (Finset.mem_filter.mp (hQ_ext_sub_Ext hv2)).2
      · exact Or.inl
    have hin_eq : Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ D'.inN Q') = D.inN Q := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, D'.mem_inN, D.mem_inN]
      constructor
      · rintro ⟨y, hyQ', hvy⟩
        rcases y with j | (k | j)
        · refine ⟨primeCoreProj x₀ j, ?_, hvy⟩
          rcases Finset.mem_union.mp hyQ' with hy1 | hy2
          · cases j with
            | inl w => exact (Finset.mem_filter.mp hy1).2
            | inr u => cases u; exact (Finset.mem_filter.mp hy1).2
          · exact False.elim (Finset.mem_filter.mp (hQ_ext_sub_Ext hy2)).2
        · exact False.elim (by cases hvy.1)
        · exact False.elim hvy
      · rintro ⟨w, hwQ, hvw⟩
        exact ⟨Sum.inl (Sum.inl w), Finset.mem_union_left Q_ext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwQ⟩), hvw⟩
    rw [hq_eq, hin_eq]

private lemma comap_isPrime {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Coverage.Digraph W) (e : V ≃ W) : (D.comap e).IsPrime ↔ D.IsPrime := by
  constructor
  · intro hP M ⟨hMod, hM2, hMlt⟩
    let M' : Finset V := M.map e.symm.toEmbedding
    apply hP M'
    refine ⟨fun u hu v hv w hw => ?_, ?_, ?_⟩
    · have huM : e u ∈ M := by
        rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩; simpa using hx
      have hvM : e v ∈ M := by
        rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩; simpa using hx
      have hwM : e w ∉ M := fun h => hw (Finset.mem_map.mpr ⟨e w, h, by simp⟩)
      exact hMod (e u) huM (e v) hvM (e w) hwM
    · rwa [Finset.card_map]
    · rwa [Finset.card_map, Fintype.card_congr e]
  · intro hP M ⟨hMod, hM2, hMlt⟩
    let M' : Finset W := M.map e.toEmbedding
    apply hP M'
    refine ⟨fun u hu v hv w hw => ?_, ?_, ?_⟩
    · rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
      have hw' : e.symm w ∉ M := fun h => hw (Finset.mem_map.mpr ⟨e.symm w, h, by simp⟩)
      simpa [Coverage.Digraph.comap] using hMod u' hu' v' hv' (e.symm w) hw'
    · rwa [Finset.card_map]
    · rwa [Finset.card_map, ← Fintype.card_congr e]

/-- Localized trimming for arbitrary `c ≤ 1 / 2`: `D.HasCovGe c → (D.q2 : ℝ) ≤ (1 - c) * n`
on every finite sink-free digraph (`Astra #116 §5.1`). -/
theorem sinkFree_q2_le_one_sub_of_hasCovGe {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hSF : D.SinkFree) {c : ℝ} (hc_le : c ≤ 1 / 2)
    (hcov : D.HasCovGe c) :
    (D.q2 : ℝ) ≤ (1 - c) * (Fintype.card V : ℝ) := by
  obtain ⟨S, C, H, G, L, J, _, _, _, _, _, hJS, hH_ind, hcard_eq, htrim⟩ := D.localized_trimming
  choose t ht using hSF
  let f : V → ℝ := fun v => ((J.filter fun j => t j = v).card : ℝ)
  have hf : ∀ v : V, 0 ≤ f v := fun v => Nat.cast_nonneg _
  obtain ⟨Q, hQ, hQcov⟩ := hcov f hf
  obtain ⟨P, _, hP_qk, hP_bound⟩ := htrim Q hQ
  have hsum_f : ∑ v : V, f v = (J.card : ℝ) := by
    have h1 : ∀ v : V, f v = ∑ j ∈ J, if t j = v then (1 : ℝ) else 0 := fun v => by simp [f]
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    have h2 : ∀ j ∈ J, ∑ v : V, (if t j = v then (1 : ℝ) else 0) = 1 := fun j _ => by simp
    rw [Finset.sum_congr rfl h2]; simp
  have hsum_cl : ∑ v ∈ D.closedIn Q, f v = ((J.filter fun j => t j ∈ D.closedIn Q).card : ℝ) := by
    have h1 : ∀ v ∈ D.closedIn Q, f v = ∑ j ∈ J, if t j = v then (1 : ℝ) else 0 := fun v _ => by simp [f]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ j ∈ J, (∑ v ∈ D.closedIn Q, if t j = v then (1 : ℝ) else 0) =
        if t j ∈ D.closedIn Q then (1 : ℝ) else 0 := fun j _ => by by_cases h : t j ∈ D.closedIn Q <;> simp [h]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]; simp
  have hJ_sub : J.filter (fun j => t j ∈ D.closedIn Q) ⊆
      J.filter (fun j => ∃ x ∈ D.closedIn Q, D.adj j x) := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hjJ, htj⟩
    exact Finset.mem_filter.mpr ⟨hjJ, t j, htj, ht j⟩
  have hJ_hit : c * (J.card : ℝ) ≤ ((J.filter fun j => ∃ x ∈ D.closedIn Q, D.adj j x).card : ℝ) := by
    rw [hsum_f, hsum_cl] at hQcov
    exact hQcov.trans (by exact_mod_cast Finset.card_le_card hJ_sub)
  have hQH_le : 2 * ((Q ∩ H).card : ℝ) ≤ (H.card : ℝ) := by
    exact_mod_cast hH_ind (Q ∩ H) Finset.inter_subset_right (D.isIndep_subset hQ.1 Finset.inter_subset_left)
  have hP_r : (P.card : ℝ) + ((J.filter fun j => ∃ x ∈ D.closedIn Q, D.adj j x).card : ℝ) ≤
      ((Q ∩ H).card : ℝ) + (S.card : ℝ) := by
    have hnat : P.card + (J.filter fun j => ∃ x ∈ D.closedIn Q, D.adj j x).card ≤ (Q ∩ H).card + S.card := by
      omega
    exact_mod_cast hnat
  have hcard_r : (Fintype.card V : ℝ) + (J.card : ℝ) = (H.card : ℝ) + 2 * (S.card : ℝ) := by
    exact_mod_cast hcard_eq
  have hJ_le_V : (J.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    have : J.card ≤ Fintype.card V := by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ J)
    exact_mod_cast this
  have hP_le : (P.card : ℝ) ≤ (1 - c) * (Fintype.card V : ℝ) := by nlinarith
  have hq2_le : (D.q2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast D.q2_le_of_isQuasiKernel hP_qk
  exact hq2_le.trans hP_le

/-- Private-source augmentation preserving orientedness (`Astra #116 §5.1`). -/
private def addSourcesAllC {V : Type*} (D : Coverage.Digraph V) (mult : V → ℕ) :
    Coverage.Digraph (V ⊕ (Σ v : V, Fin (mult v))) where
  adj x y := match x, y with
    | Sum.inl u, Sum.inl v => D.adj u v
    | Sum.inr ⟨v, _⟩, Sum.inl u => u = v
    | _, Sum.inr _ => False
  loopless x := by cases x with | inl u => exact D.loopless u | inr _ => exact id

private lemma addSourcesAllC_isOriented {V : Type*} (D : Coverage.Digraph V) (mult : V → ℕ)
    (hori : CovIsOriented D) : CovIsOriented (addSourcesAllC D mult) := by
  intro x y hxy hyx
  cases x <;> cases y <;> first | exact hori _ _ hxy hyx | exact hxy | exact hyx

/-- Reverse private-source equivalence for arbitrary `0 < c ≤ 1` (supports both general and
oriented hypotheses via predicate `P_ori`!). -/
private theorem sinkFree_hasCovGe_of_forall_q2_all_c {c : ℝ} (hc_pos : 0 < c)
    (P_ori : Bool)
    (hES : ∀ (m : ℕ) (G : Coverage.Digraph (Fin m)), G.SinkFree →
      (P_ori = true → CovIsOriented G) → (G.q2 : ℝ) ≤ (1 - c) * (m : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V] (D : Coverage.Digraph V) (hSF : D.SinkFree)
    (hOri : P_ori = true → CovIsOriented D) :
    D.HasCovGe c := by
  intro f hf
  let qks : Finset (Finset V) := Finset.univ.filter D.IsQuasiKernel
  obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
  obtain ⟨Qmax, hQmax_mem, hQmax⟩ :=
    qks.exists_max_image (fun Q => ∑ v ∈ D.closedIn Q, f v) ⟨Q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ₀⟩⟩
  have hQmax_qk : D.IsQuasiKernel Qmax := (Finset.mem_filter.mp hQmax_mem).2
  refine ⟨Qmax, hQmax_qk, ?_⟩
  by_contra hlt; push Not at hlt
  set S_f : ℝ := ∑ v : V, f v
  set M : ℝ := ∑ v ∈ D.closedIn Qmax, f v
  have hε : 0 < c * S_f - M := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card V : ℝ) / (c * S_f - M))
  let mult : V → ℕ := fun v => Nat.floor ((K : ℝ) * f v)
  let Daug := addSourcesAllC D mult
  let N : ℕ := Fintype.card (V ⊕ (Σ v : V, Fin (mult v)))
  let e : Fin N ≃ V ⊕ (Σ v : V, Fin (mult v)) := (Fintype.equivFin _).symm
  have haug_sf : (Daug.comap e).SinkFree := (Daug.comap_sinkFree e).2 fun x => by
    cases x with
    | inl u => obtain ⟨v, huv⟩ := hSF u; exact ⟨Sum.inl v, huv⟩
    | inr s => exact ⟨Sum.inl s.1, rfl⟩
  have haug_ori : P_ori = true → CovIsOriented (Daug.comap e) := fun hp u v huv hvu =>
    addSourcesAllC_isOriented D mult (hOri hp) (e u) (e v) huv hvu
  have hq2_le : (Daug.q2 : ℝ) ≤ (1 - c) * (N : ℝ) := by
    rw [← Daug.comap_q2 e]; exact hES N (Daug.comap e) haug_sf haug_ori
  obtain ⟨Qaug, hQaug, hQaug_card⟩ := Daug.exists_isQuasiKernel_card_eq_q2
  have hQaug_le : (Qaug.card : ℝ) ≤ (1 - c) * (N : ℝ) := by rwa [← hQaug_card] at hq2_le
  let Q : Finset V := Finset.univ.filter fun v => Sum.inl v ∈ Qaug
  have hQ_ind : D.IsIndep Q := fun u hu v hv huv =>
    hQaug.1 (Sum.inl u) (Finset.mem_filter.mp hu).2 (Sum.inl v) (Finset.mem_filter.mp hv).2 huv
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
    have hu : Sum.inl u ∈ Daug.closedIn (Daug.closedIn Qaug) := by rw [hQaug.2]; exact Finset.mem_univ _
    rcases (Daug.mem_closedIn).1 hu with h1 | ⟨y, hy, huy⟩
    · rcases (Daug.mem_closedIn).1 h1 with huQ | ⟨y, hyQ, huy⟩
      · exact D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huQ⟩))
      · cases y with
        | inl v => exact D.subset_closedIn _ ((D.mem_closedIn).2 (Or.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyQ⟩, huy⟩))
        | inr s => exact huy.elim
    · cases y with
      | inl v =>
        rcases (Daug.mem_closedIn).1 hy with hvQ | ⟨z, hzQ, hvz⟩
        · exact D.subset_closedIn _ ((D.mem_closedIn).2 (Or.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvQ⟩, huy⟩))
        · cases z with
          | inl w => exact (D.mem_closedIn).2 (Or.inr ⟨v, (D.mem_closedIn).2 (Or.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzQ⟩, hvz⟩), huy⟩)
          | inr s => exact hvz.elim
      | inr s => exact huy.elim
  let missed : Finset (V ⊕ (Σ v : V, Fin (mult v))) :=
    ((Finset.univ \ D.closedIn Q).sigma fun v => (Finset.univ : Finset (Fin (mult v)))).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have hmissed_sub : missed ⊆ Qaug := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨⟨v, r⟩, hvr, rfl⟩
    have hv_not : v ∉ D.closedIn Q := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hvr).1).2
    have hmem2 : Sum.inr ⟨v, r⟩ ∈ Daug.closedIn (Daug.closedIn Qaug) := by rw [hQaug.2]; exact Finset.mem_univ _
    rcases (Daug.mem_closedIn).1 hmem2 with h1 | ⟨y, hy, hxy⟩
    · rcases (Daug.mem_closedIn).1 h1 with hQmem | ⟨y, hyQ, hxy⟩
      · exact hQmem
      · cases y with
        | inl u =>
          dsimp only [Daug, addSourcesAllC] at hxy; subst hxy
          exact (hv_not (D.subset_closedIn Q (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hyQ⟩))).elim
        | inr s => exact hxy.elim
    · cases y with
      | inl u =>
        dsimp only [Daug, addSourcesAllC] at hxy; subst hxy
        rcases (Daug.mem_closedIn).1 hy with huQ | ⟨z, hzQ, huz⟩
        · exact (hv_not (D.subset_closedIn Q (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huQ⟩))).elim
        · cases z with
          | inl w => exact (hv_not ((D.mem_closedIn).2 (Or.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzQ⟩, huz⟩))).elim
          | inr s => exact huz.elim
      | inr s => exact hxy.elim
  have hmissed_card : missed.card = ∑ v ∈ Finset.univ \ D.closedIn Q, mult v := by
    rw [Finset.card_map, Finset.card_sigma]; simp
  have hN_eq : N = Fintype.card V + ∑ v : V, mult v := by
    dsimp only [N]; rw [Fintype.card_sum, Fintype.card_sigma]; simp
  have hC_split : (∑ v : V, (mult v : ℝ)) =
      (∑ v ∈ D.closedIn Q, (mult v : ℝ)) + ∑ v ∈ Finset.univ \ D.closedIn Q, (mult v : ℝ) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hmiss_le_Qaug : (∑ v ∈ Finset.univ \ D.closedIn Q, (mult v : ℝ)) ≤ (Qaug.card : ℝ) := by
    have : ∑ v ∈ Finset.univ \ D.closedIn Q, mult v ≤ Qaug.card := by
      rw [← hmissed_card]; exact Finset.card_le_card hmissed_sub
    exact_mod_cast this
  have hN_r : (N : ℝ) = (Fintype.card V : ℝ) + ∑ v : V, (mult v : ℝ) := by exact_mod_cast hN_eq
  have hC_ge_real : (K : ℝ) * S_f - (Fintype.card V : ℝ) ≤ ∑ v : V, (mult v : ℝ) := by
    have h1 : ∀ v : V, (K : ℝ) * f v - 1 ≤ (mult v : ℝ) := fun v => by
      have := Nat.lt_floor_add_one ((K : ℝ) * f v); linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h1 v
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hQ_cl_le : ∑ v ∈ D.closedIn Q, (mult v : ℝ) ≤ (K : ℝ) * M := by
    have h1 : ∑ v ∈ D.closedIn Q, (mult v : ℝ) ≤ ∑ v ∈ D.closedIn Q, (K : ℝ) * f v :=
      Finset.sum_le_sum fun v _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hf v))
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hQmax Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_qk⟩)) (Nat.cast_nonneg K))
  have hK_bound : (K : ℝ) * (c * S_f - M) ≤ (Fintype.card V : ℝ) := by nlinarith
  have hK_gt : (Fintype.card V : ℝ) < (K : ℝ) * (c * S_f - M) := (div_lt_iff₀ hε).1 hK
  linarith

/-- Core unified all-`c` strong-prime equivalence parameterized by `P_ori : Bool`
(`false` = all finite loopless digraphs, `true` = finite oriented digraphs). -/
private theorem strong_prime_reduction_all_c_core {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2)
    (P_ori : Bool) :
    let SP := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)),
      (P_ori = true → CovIsOriented D) → D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe c
    let ALL := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)),
      (P_ori = true → CovIsOriented D) → D.HasHalfCovGe c
    let ES := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)),
      (P_ori = true → CovIsOriented D) → D.SinkFree → (D.q2 : ℝ) ≤ (1 - c) * (n : ℝ)
    (SP ↔ ALL) ∧ (ALL ↔ ES) := by
  intro SP ALL ES
  have hSP_to_ALL : SP → ALL := by
    intro hSP n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hOri
      by_cases h0 : n = 0
      · subst h0; intro f _
        exact ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => Fin.elim0 v⟩,
          by simp [Coverage.Digraph.halfWeight, Coverage.Digraph.inN]⟩
      · by_cases h1 : n = 1
        · subst h1; intro f hf
          refine ⟨Finset.univ, ⟨fun u _ v _ hadj => by
            have : u = v := Subsingleton.elim u v
            exact D.loopless u (this ▸ hadj),
            Finset.eq_univ_iff_forall.mpr fun v => D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_univ v))⟩, ?_⟩
          unfold Coverage.Digraph.halfWeight
          have hnn : 0 ≤ ∑ v ∈ D.inN Finset.univ, f v := Finset.sum_nonneg fun v _ => hf v
          have hSnn : 0 ≤ ∑ v : Fin 1, f v := Finset.sum_nonneg fun v _ => hf v
          nlinarith
        · by_cases hstrong : D.IsStronglyConnected
          · have h2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
            let x₀ : Fin n := ⟨0, by omega⟩
            intro f hf
            obtain ⟨hcard', hstr', hpr', hori', hup, _⟩ :=
              prime_extension_lemma D x₀ h2 hstrong f hf (1 / 2) (by norm_num)
            let D' := primeExt D x₀
            let e : Fin (2 * n + 6) ≃ PrimeExtV (Fin n) :=
              (Fintype.equivFinOfCardEq (by simpa [Fintype.card_fin] using hcard')).symm
            have hD'_half : D'.HasHalfCovGe c := by
              have hcom := hSP (2 * n + 6) (D'.comap e)
                (fun hp u v huv hvu => hori' (hOri hp) (e u) (e v) huv hvu)
                ((D'.comap_isStronglyConnected e).2 hstr')
                ((comap_isPrime D' e).2 hpr')
              exact (D'.comap_hasHalfCovGe e).1 hcom
            let f' : PrimeExtV (Fin n) → ℝ := fun x => match x with
              | Sum.inl (Sum.inl v) => f v
              | _ => 0
            have hf' : ∀ x, 0 ≤ f' x := fun x => by rcases x with (v | _) | (_ | _); exact hf v; all_goals norm_num
            obtain ⟨Q', hQ', hQ'cov⟩ := hD'_half f' hf'
            obtain ⟨Q, hQ, hle⟩ := hup Q' hQ'
            have hsum_f'_eq : ∑ x : PrimeExtV (Fin n), f' x = ∑ v : Fin n, f v := by
              let oldU : Finset (PrimeExtV (Fin n)) := Finset.univ.image (fun v : Fin n => Sum.inl (Sum.inl v))
              rw [← Finset.sum_subset (Finset.subset_univ oldU) (fun x _ hxNot => by
                rcases x with (v | _) | (_ | _)
                · exact False.elim (hxNot (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
                · rfl
                · rfl
                · rfl)]
              rw [Finset.sum_image (fun u _ v _ h => Sum.inl_injective (Sum.inl_injective h))]
            rw [hsum_f'_eq] at hQ'cov
            have hle' : D'.halfWeight f' Q' ≤ D.halfWeight f Q := by
              unfold Coverage.Digraph.halfWeight
              convert hle <;> (rename_i x _; rcases x with (_ | _) | (_ | _) <;> rfl)
            exact ⟨Q, hQ, hQ'cov.trans hle'⟩
          · obtain ⟨C, hCout, hCne, hClt⟩ := D.exists_proper_nonempty_outClosed_of_not_strong hstrong
            have hC_half : (D.induce C).HasHalfCovGe c := by
              let eC : Fin C.card ≃ {v : Fin n // v ∈ C} := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
              exact ((D.induce C).comap_hasHalfCovGe eC).1
                (ih C.card (by simpa using hClt) ((D.induce C).comap eC)
                  (fun hp u v huv hvu => hOri hp (eC u).1 (eC v).1 huv hvu))
            have hR_half : ∀ X : Finset (Fin n), X ⊆ Finset.univ \ C → (D.induce X).HasHalfCovGe c := by
              intro X hX
              have hXlt : X.card < n := by
                have hle := Finset.card_le_card hX
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin] at hle
                have hCpos : 0 < C.card := hCne.card_pos
                have hClt' : C.card < n := by simpa using hClt
                omega
              let eX : Fin X.card ≃ {v : Fin n // v ∈ X} := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
              exact ((D.induce X).comap_hasHalfCovGe eX).1
                (ih X.card hXlt ((D.induce X).comap eX)
                  (fun hp u v huv hvu => hOri hp (eX u).1 (eX v).1 huv hvu))
            exact D.outClosed_condensation_halfCov hCout (by linarith) hC_half hR_half
  have hALL_to_SP : ALL → SP := fun h n D hOri _ _ => h n D hOri
  have hALL_to_ES : ALL → ES := fun h n D hOri hSF => by
    simpa [Fintype.card_fin] using sinkFree_q2_le_one_sub_of_hasCovGe D hSF hc_le
      (D.hasCovGe_of_hasHalfCovGe (h n D hOri))
  have hES_to_ALL : ES → ALL := by
    intro hES n D hOri
    apply Coverage.Digraph.hasHalfCovGe_of_forall_blowup_cov D
    intro k hk
    let G := D.prodLex (Coverage.Digraph.rotTournament k)
    have hGSF : G.SinkFree := Coverage.Digraph.prodLex_sinkFree_of_right D
      (Coverage.Digraph.rotTournament_sinkFree hk)
    have hGOri : P_ori = true → CovIsOriented G := by
      intro hp ⟨u₁, x₁⟩ ⟨u₂, x₂⟩ h1 h2
      rcases h1 with hD1 | ⟨rfl, hT1⟩ <;> rcases h2 with hD2 | ⟨hEq, hT2⟩
      · exact hOri hp u₁ u₂ hD1 hD2
      · subst hEq; exact D.loopless _ hD1
      · exact D.loopless _ hD2
      · have hne : x₁ ≠ x₂ := fun h => (Coverage.Digraph.rotTournament k).loopless x₁ (h ▸ hT1)
        rcases Coverage.Digraph.rotTournament_isTournament k x₁ x₂ hne with ⟨_, hnot⟩ | ⟨_, hnot⟩
        · exact hnot hT2
        · exact hnot hT1
    exact sinkFree_hasCovGe_of_forall_q2_all_c hc_pos P_ori
      (fun m G' hSF' hO' => hES m G' hO' hSF') G hGSF hGOri
  exact ⟨⟨hSP_to_ALL, hALL_to_SP⟩, ⟨hALL_to_ES, hES_to_ALL⟩⟩

/-- **PRIORITY #3 (`Astra #116 §5.1`, All Finite Loopless Digraphs):**
For EVERY `0 < c ≤ 1 / 2`, the following three universal statements over all finite loopless
digraphs (digons allowed) are equivalent:
1. Every strongly connected prime digraph satisfies `HasHalfCovGe c` (`γ_cov^(1/2) ≥ c`);
2. Every finite digraph satisfies `HasHalfCovGe c`;
3. Every finite sink-free digraph satisfies `q₂(D) ≤ (1 - c) * n`. -/
theorem strong_prime_reduction_all_c {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2) :
    let SP := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)),
      D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe c
    let ALL := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)), D.HasHalfCovGe c
    let ES := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)), D.SinkFree → (D.q2 : ℝ) ≤ (1 - c) * (n : ℝ)
    (SP ↔ ALL) ∧ (ALL ↔ ES) := by
  have h := strong_prime_reduction_all_c_core hc_pos hc_le false
  simpa using h

/-- **PRIORITY #3 (`Astra #116 §5.1`, Oriented Digraph Class):**
For EVERY `0 < c ≤ 1 / 2`, the exact same three-way equivalence holds throughout the class of
finite oriented (digon-free) digraphs! -/
theorem strong_prime_reduction_all_c_oriented {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2) :
    let SP := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)),
      CovIsOriented D → D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe c
    let ALL := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)), CovIsOriented D → D.HasHalfCovGe c
    let ES := ∀ (n : ℕ) (D : Coverage.Digraph (Fin n)),
      CovIsOriented D → D.SinkFree → (D.q2 : ℝ) ≤ (1 - c) * (n : ℝ)
    (SP ↔ ALL) ∧ (ALL ↔ ES) := by
  have h := strong_prime_reduction_all_c_core hc_pos hc_le true
  simpa using h

end AllCStrongPrimeReduction

/-! ## Section 6: All-Degree Subcubic Savings `Ω(n / (d^{1/3} log(2d)))` (`Astra #116 §6`) -/

section AllDegreeSubcubicSavings

/-! ### Part 6.0: Elementary Real and Binomial Bounds -/

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 8 : ℝ))
    linarith
  have h2 : Real.exp (1 / 8 : ℝ) ≤ (8 / 7 : ℝ) := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : Real.exp 1 = (Real.exp (1 / 8 : ℝ)) ^ (8 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  calc (Real.exp (1 / 8 : ℝ)) ^ (8 : ℕ)
      ≤ (8 / 7 : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le h2 8
    _ ≤ 3 := by norm_num

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have h2 : Real.exp (1 / 4 : ℝ) ≤ (4 / 3 : ℝ) := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have heq : Real.exp (1 / 2 : ℝ) = (Real.exp (1 / 4 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    calc (Real.exp (1 / 4 : ℝ)) ^ (2 : ℕ)
        ≤ (4 / 3 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
      _ ≤ 2 := by norm_num
  have h4 := Real.log_le_log (Real.exp_pos _) h3
  rwa [Real.log_exp] at h4

private lemma log_le_mul_rpow {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 1 ≤ k) :
    Real.log y ≤ (k : ℝ) * y ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpow_pos : 0 < y ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hy _
  have hlog : Real.log (y ^ ((1 : ℝ) / (k : ℝ))) ≤ y ^ ((1 : ℝ) / (k : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hy] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hk_pos.le
  have hleft : (k : ℝ) * ((1 : ℝ) / (k : ℝ) * Real.log y) = Real.log y := by
    field_simp [hk_pos.ne']
  rw [hleft] at hmul
  nlinarith

private lemma sum_choose_le_choose_add :
    ∀ r u : ℕ, ∑ a ∈ Finset.range (u + 1), Nat.choose r a ≤ Nat.choose (r + u) u
  | 0, u => by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Finset.sum_range_succ, Nat.choose_zero_succ]
      simp only [zero_add, Nat.choose_self] at ih ⊢
      omega
  | r + 1, 0 => by simp
  | r + 1, u + 1 => by
    have hsplit : ∑ a ∈ Finset.range (u + 1 + 1), Nat.choose (r + 1) a =
        (∑ a ∈ Finset.range (u + 1), Nat.choose r a) +
        ∑ b ∈ Finset.range (u + 1 + 1), Nat.choose r b := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right]
      have hsub : ∑ a ∈ Finset.range (u + 1), Nat.choose (r + 1) (a + 1) =
          (∑ a ∈ Finset.range (u + 1), Nat.choose r a) +
          ∑ a ∈ Finset.range (u + 1), Nat.choose r (a + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Nat.choose_succ_succ r a
      rw [hsub, Finset.sum_range_succ' (fun b => Nat.choose r b) (u + 1), Nat.choose_zero_right]
      omega
    have ih1 := sum_choose_le_choose_add r u
    have ih2 := sum_choose_le_choose_add r (u + 1)
    rw [show r + (u + 1) = r + u + 1 by omega] at ih2
    have hmono : Nat.choose (r + u) u ≤ Nat.choose (r + u + 1) u :=
      Nat.choose_le_choose u (by omega)
    have hpas : Nat.choose (r + 1 + (u + 1)) (u + 1) =
        Nat.choose (r + u + 1) u + Nat.choose (r + u + 1) (u + 1) := by
      have : r + 1 + (u + 1) = (r + u + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    omega

private lemma card_powerset_le_choose_add {α : Type*} (S : Finset α) (u : ℕ) :
    (S.powerset.filter (fun A => A.card ≤ u)).card ≤ Nat.choose (S.card + u) u := by
  have hunion : S.powerset.filter (fun A => A.card ≤ u) =
      (Finset.range (u + 1)).biUnion (fun a => S.powersetCard a) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hAS, hle⟩
      exact ⟨A.card, by omega, hAS, rfl⟩
    · rintro ⟨a, ha, hAS, rfl⟩
      exact ⟨hAS, by omega⟩
  rw [hunion]
  calc ((Finset.range (u + 1)).biUnion (fun a => S.powersetCard a)).card
      ≤ ∑ a ∈ Finset.range (u + 1), (S.powersetCard a).card := Finset.card_biUnion_le
    _ = ∑ a ∈ Finset.range (u + 1), Nat.choose S.card a := by
        refine Finset.sum_congr rfl fun a _ => Finset.card_powersetCard a S
    _ ≤ Nat.choose (S.card + u) u := sum_choose_le_choose_add S.card u

private lemma choose_add_le_three_pow (n p : ℕ) (hp : 1 ≤ p) :
    (Nat.choose (n + p) p : ℝ) ≤ (3 * ((n : ℝ) / (p : ℝ) + 1)) ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 : (Nat.choose (n + p) p : ℝ) ≤ ((n + p : ℕ) : ℝ) ^ p / (p.factorial : ℝ) :=
    Nat.choose_le_pow_div p (n + p)
  have h2 : (p : ℝ) ^ p / (p.factorial : ℝ) ≤ Real.exp (p : ℝ) :=
    Real.pow_div_factorial_le_exp (p : ℝ) hp_pos.le p
  have hexp : Real.exp (p : ℝ) ≤ (3 : ℝ) ^ p := by
    have : Real.exp (p : ℝ) = (Real.exp 1) ^ p := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three p
  have hsplit : ((n + p : ℕ) : ℝ) ^ p / (p.factorial : ℝ) =
      (((n : ℝ) / (p : ℝ) + 1) ^ p) * ((p : ℝ) ^ p / (p.factorial : ℝ)) := by
    have hnp : ((n + p : ℕ) : ℝ) = ((n : ℝ) / (p : ℝ) + 1) * (p : ℝ) := by
      push_cast
      field_simp [hp_pos.ne']
    rw [hnp, mul_pow, mul_div_assoc]
  have hbase_nn : 0 ≤ (n : ℝ) / (p : ℝ) + 1 := by positivity
  calc (Nat.choose (n + p) p : ℝ)
      ≤ ((n + p : ℕ) : ℝ) ^ p / (p.factorial : ℝ) := h1
    _ = (((n : ℝ) / (p : ℝ) + 1) ^ p) * ((p : ℝ) ^ p / (p.factorial : ℝ)) := hsplit
    _ ≤ (((n : ℝ) / (p : ℝ) + 1) ^ p) * (3 : ℝ) ^ p := by
        exact mul_le_mul_of_nonneg_left (h2.trans hexp) (pow_nonneg hbase_nn p)
    _ = (3 * ((n : ℝ) / (p : ℝ) + 1)) ^ p := by
        rw [← mul_pow, mul_comm]

private lemma choose_add_le_pow (r u : ℕ) (hu : 1 ≤ u) :
    (Nat.choose (r + u) u : ℝ) ≤ (6 * max 1 ((r : ℝ) / (u : ℝ))) ^ u := by
  have h1 := choose_add_le_three_pow r u hu
  have h2 : 3 * ((r : ℝ) / (u : ℝ) + 1) ≤ 6 * max 1 ((r : ℝ) / (u : ℝ)) := by
    have ha : (r : ℝ) / (u : ℝ) ≤ max 1 ((r : ℝ) / (u : ℝ)) := le_max_right _ _
    have hb : (1 : ℝ) ≤ max 1 ((r : ℝ) / (u : ℝ)) := le_max_left _ _
    linarith
  have hnn : 0 ≤ 3 * ((r : ℝ) / (u : ℝ) + 1) := by positivity
  exact h1.trans (pow_le_pow_left₀ hnn h2 u)

private lemma half_le_max_one_floor (y : ℝ) :
    y / 2 ≤ ((max 1 (Nat.floor y) : ℕ) : ℝ) := by
  by_cases h2 : y < 2
  · have h1 : (1 : ℝ) ≤ ((max 1 (Nat.floor y) : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 (Nat.floor y)
    linarith
  · push Not at h2
    have hfl : y - 1 < (Nat.floor y : ℝ) := Nat.sub_one_lt_floor y
    have hmax : (Nat.floor y : ℝ) ≤ ((max 1 (Nat.floor y) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor y)
    linarith

/-- Explicit threshold constant `2 ^ 600` kept opaque to `linarith`/`norm_num`. -/
def subcubicConst : ℝ := (2 : ℝ) ^ (600 : ℕ)

private lemma subcubicConst_pos : 0 < subcubicConst := by
  unfold subcubicConst; positivity

private lemma two_pow_le_subcubicConst {m : ℕ} (hm : m ≤ 600) :
    (2 : ℝ) ^ m ≤ subcubicConst := by
  unfold subcubicConst
  exact pow_le_pow_right₀ (by norm_num) hm

private lemma card_le_of_fiber_bound {α β : Type*} (S : Finset α) (f : α → β) (T : Finset β)
    (C : ℕ) (hmap : ∀ a ∈ S, f a ∈ T)
    (hfib : ∀ b ∈ T, ∃ s : Finset α, (∀ a, a ∈ s ↔ a ∈ S ∧ f a = b) ∧ s.card ≤ C) :
    S.card ≤ T.card * C := by
  have hpart : S = T.biUnion (fun b => S.filter (fun a => f a = b)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro ha; exact ⟨f a, hmap a ha, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩; exact ha
  rw [hpart]
  calc (T.biUnion (fun b => S.filter (fun a => f a = b))).card
      ≤ ∑ b ∈ T, (S.filter (fun a => f a = b)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ T, C := by
        refine Finset.sum_le_sum fun b hb => ?_
        obtain ⟨s, hs, hsc⟩ := hfib b hb
        have heq : S.filter (fun a => f a = b) = s := by
          ext a; simp only [Finset.mem_filter, hs]
        rw [heq]; exact hsc
    _ = T.card * C := by rw [Finset.sum_const, smul_eq_mul]

private lemma eq_of_mod_eq_and_count_mod_eq {b q₀ n₁ n₂ : ℕ} (hb : 0 < b) (hq : q₀ < b)
    (hmod : n₁ % b = n₂ % b)
    (hcnt : ((Finset.range n₁).filter (fun k => k % b = q₀)).card =
            ((Finset.range n₂).filter (fun k => k % b = q₀)).card) :
    n₁ = n₂ := by
  suffices hle : ∀ a c : ℕ, a % b = c % b →
      ((Finset.range a).filter (fun k => k % b = q₀)).card =
      ((Finset.range c).filter (fun k => k % b = q₀)).card → a ≤ c → a = c by
    rcases le_total n₁ n₂ with h | h
    · exact hle n₁ n₂ hmod hcnt h
    · exact (hle n₂ n₁ hmod.symm hcnt.symm h).symm
  intro a c hac hcard hle
  by_contra hne
  have hlt : a < c := lt_of_le_of_ne hle hne
  have hstep : a + b ≤ c := by
    have ha_div := Nat.div_add_mod a b
    have hc_div := Nat.div_add_mod c b
    have hq_lt : a / b < c / b := by
      by_contra hge
      push Not at hge
      have : b * (c / b) ≤ b * (a / b) := Nat.mul_le_mul_left b hge
      omega
    have hq_step : b * (a / b) + b ≤ b * (c / b) := by
      calc b * (a / b) + b = b * (a / b + 1) := by ring
        _ ≤ b * (c / b) := Nat.mul_le_mul_left b hq_lt
    omega
  let r := (q₀ + b - a % b) % b
  have hr_lt : r < b := Nat.mod_lt _ hb
  let k := a + r
  have hk_lt : k < c := by omega
  have hk_mod : k % b = q₀ := by
    have ha_lt : a % b < b := Nat.mod_lt a hb
    have hsum : (a % b + (q₀ + b - a % b)) = q₀ + b := by omega
    calc (a + r) % b = (a % b + r % b) % b := Nat.add_mod a r b
      _ = ((a % b) % b + (q₀ + b - a % b) % b) % b := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = (a % b + (q₀ + b - a % b)) % b := by rw [← Nat.add_mod]
      _ = (q₀ + b) % b := by rw [hsum]
      _ = q₀ % b := Nat.add_mod_right q₀ b
      _ = q₀ := Nat.mod_eq_of_lt hq
  have hsub : (Finset.range a).filter (fun m => m % b = q₀) ⊂
      (Finset.range c).filter (fun m => m % b = q₀) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset_filter _ (Finset.range_mono hle), fun heq => ?_⟩
    have hk_mem : k ∈ (Finset.range c).filter (fun m => m % b = q₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_mod⟩
    rw [← heq, Finset.mem_filter, Finset.mem_range] at hk_mem
    omega
  have := Finset.card_lt_card hsub
  omega

/-! ### Part 6.1: Residuals, Lifting, Inclusion-Maximal QKs, and Source Peeling -/

variable {V : Type*} [Fintype V]

/-- `IsResidualOf D F₀ G` means `G` is obtained from `F₀` by zero or more deletions of
closed in-neighborhoods of independent sets. -/
inductive IsResidualOf (D : HoleRotation.Digraph V) (F₀ : Finset V) : Finset V → Prop
  | refl : IsResidualOf D F₀ F₀
  | step {F I : Finset V} : IsResidualOf D F₀ F → I ⊆ F → D.IsIndep I →
      IsResidualOf D F₀ (F \ D.closedInOn F I)

omit [Fintype V] in
private lemma IsResidualOf.subset {D : HoleRotation.Digraph V} {F₀ G : Finset V}
    (h : IsResidualOf D F₀ G) : G ⊆ F₀ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ _ _ ih => exact Finset.sdiff_subset.trans ih

omit [Fintype V] in
private lemma IsResidualOf.trans {D : HoleRotation.Digraph V} {F₀ F₁ F₂ : Finset V}
    (h₁ : IsResidualOf D F₀ F₁) (h₂ : IsResidualOf D F₁ F₂) : IsResidualOf D F₀ F₂ := by
  induction h₂ with
  | refl => exact h₁
  | step _ hI hInd ih => exact IsResidualOf.step ih hI hInd

omit [Fintype V] in
/-- One-step lifting of a 2-QK `R` across an independent-set deletion `F' = F \ B_F(I)`. -/
private lemma qk_lift_step (D : HoleRotation.Digraph V) {F I R : Finset V}
    (hIF : I ⊆ F) (hI : D.IsIndep I) (hR : D.IsQuasiKernelOn (F \ D.closedInOn F I) 2 R) :
    let R' := R ∪ (I \ D.inNbrsOnSet F R)
    D.IsQuasiKernelOn F 2 R' ∧ R ⊆ R' ∧ I ⊆ D.closedInOn F R' ∧
      R' ∩ (F \ D.closedInOn F I) = R := by
  intro R'
  rcases hR with ⟨hR_sub, hR_ind, hR_abs⟩
  have hRF : R ⊆ F := hR_sub.trans Finset.sdiff_subset
  have hR'_sub : R' ⊆ F := Finset.union_subset hRF (Finset.sdiff_subset.trans hIF)
  have hR'_ind : D.IsIndep R' := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huR | huI <;> rcases Finset.mem_union.mp hv with hvR | hvI
    · exact hR_ind u huR v hvR hadj
    · exact (Finset.mem_sdiff.mp (hR_sub huR)).2
        (D.mem_closedInOn.mpr ⟨hRF huR, Or.inr ⟨v, (Finset.mem_sdiff.mp hvI).1, hadj⟩⟩)
    · exact (Finset.mem_sdiff.mp huI).2
        (Finset.mem_filter.mpr ⟨hIF (Finset.mem_sdiff.mp huI).1, ⟨v, hvR, hadj⟩⟩)
    · exact hI u (Finset.mem_sdiff.mp huI).1 v (Finset.mem_sdiff.mp hvI).1 hadj
  have hI_cov : I ⊆ D.closedInOn F R' := by
    intro u huI
    by_cases huIn : u ∈ D.inNbrsOnSet F R
    · rcases (Finset.mem_filter.mp huIn).2 with ⟨r, hrR, hur⟩
      exact D.mem_closedInOn.mpr ⟨hIF huI, Or.inr ⟨r, Finset.mem_union_left _ hrR, hur⟩⟩
    · exact D.mem_closedInOn.mpr
        ⟨hIF huI, Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huI, huIn⟩))⟩
  have hR'_abs : F ⊆ D.iterClosedInOn F 2 R' := by
    intro v hvF
    by_cases hvB : v ∈ D.closedInOn F I
    · rcases (D.mem_closedInOn.mp hvB).2 with hvI | ⟨u, huI, hvu⟩
      · have hv1 : v ∈ D.iterClosedInOn F 1 R' := by
          rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
            Finset.inter_eq_right.mpr hR'_sub]
          exact hI_cov hvI
        exact D.iterClosedInOn_mono_step F (by omega : 1 ≤ 2) R' hv1
      · have hu1 : u ∈ D.iterClosedInOn F 1 R' := by
          rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
            Finset.inter_eq_right.mpr hR'_sub]
          exact hI_cov huI
        rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn]
        exact D.mem_closedInOn.mpr ⟨hvF, Or.inr ⟨u, hu1, hvu⟩⟩
    · have hvF' : v ∈ F \ D.closedInOn F I := Finset.mem_sdiff.mpr ⟨hvF, hvB⟩
      exact D.iterClosedInOn_mono Finset.sdiff_subset Finset.subset_union_left 2 (hR_abs hvF')
  have hinter : R' ∩ (F \ D.closedInOn F I) = R := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, R']
    constructor
    · rintro ⟨hvR | ⟨hvI, _⟩, hvF, hvNotB⟩
      · exact hvR
      · exact absurd (D.mem_closedInOn.mpr ⟨hvF, Or.inl hvI⟩) hvNotB
    · intro hvR
      have hv := Finset.mem_sdiff.mp (hR_sub hvR)
      exact ⟨Or.inl hvR, hv.1, hv.2⟩
  exact ⟨⟨hR'_sub, hR'_ind, hR'_abs⟩, Finset.subset_union_left, hI_cov, hinter⟩

omit [Fintype V] in
/-- Multi-step lifting of any 2-QK `R` of a residual `G` back to `F₀`, preserving `R* ∩ G = R`. -/
private lemma qk_lift_residual (D : HoleRotation.Digraph V) {F₀ G R : Finset V}
    (hres : IsResidualOf D F₀ G) (hR : D.IsQuasiKernelOn G 2 R) :
    ∃ R' : Finset V, D.IsQuasiKernelOn F₀ 2 R' ∧ R ⊆ R' ∧ R' ∩ G = R := by
  induction hres generalizing R with
  | refl =>
    exact ⟨R, hR, Finset.Subset.rfl, Finset.inter_eq_left.mpr hR.1⟩
  | @step F I hF hIF hI ih =>
    obtain ⟨h1, hsub1, _, hinter1⟩ := qk_lift_step D hIF hI hR
    obtain ⟨R'', hR'', hsub2, hinter2⟩ := ih h1
    refine ⟨R'', hR'', hsub1.trans hsub2, ?_⟩
    ext v
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hvR'', hvF'⟩
      have hvF : v ∈ F := Finset.sdiff_subset hvF'
      have hv1 : v ∈ R ∪ (I \ D.inNbrsOnSet F R) := by
        rw [← hinter2]; exact Finset.mem_inter.mpr ⟨hvR'', hvF⟩
      rw [← hinter1]; exact Finset.mem_inter.mpr ⟨hv1, hvF'⟩
    · intro hvR
      exact ⟨hsub2 (hsub1 hvR), hR.1 hvR⟩

/-- Inclusion-maximal 2-QK of `D[F]`. -/
def IsMaxQK (D : HoleRotation.Digraph V) (F Q : Finset V) : Prop :=
  D.IsQuasiKernelOn F 2 Q ∧ ∀ Q', D.IsQuasiKernelOn F 2 Q' → Q ⊆ Q' → Q' = Q

/-- Finset of all inclusion-maximal 2-QKs of `D[F]`. -/
noncomputable def maxQKFinset (D : HoleRotation.Digraph V) (F : Finset V) : Finset (Finset V) :=
  F.powerset.filter (fun Q => IsMaxQK D F Q)

omit [Fintype V] in
private lemma mem_maxQKFinset {D : HoleRotation.Digraph V} {F Q : Finset V} :
    Q ∈ maxQKFinset D F ↔ IsMaxQK D F Q := by
  simp only [maxQKFinset, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

omit [Fintype V] in
private lemma exists_maxQK_supset (D : HoleRotation.Digraph V) {F R : Finset V}
    (hR : D.IsQuasiKernelOn F 2 R) :
    ∃ Q : Finset V, IsMaxQK D F Q ∧ R ⊆ Q := by
  let S : Finset (Finset V) := F.powerset.filter (fun Q => D.IsQuasiKernelOn F 2 Q ∧ R ⊆ Q)
  have hSne : S.Nonempty := ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR.1, hR, Finset.Subset.rfl⟩⟩
  obtain ⟨Q, hQS, hQmax⟩ := S.exists_max_image Finset.card hSne
  rcases Finset.mem_filter.mp hQS with ⟨_, hQ_qk, hRQ⟩
  refine ⟨Q, ⟨hQ_qk, fun Q' hQ'_qk hQQ' => ?_⟩, hRQ⟩
  have hQ'S : Q' ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hQ'_qk.1, hQ'_qk, hRQ.trans hQQ'⟩
  have hle : Q'.card ≤ Q.card := hQmax Q' hQ'S
  exact Finset.eq_of_subset_of_card_le hQQ' hle |>.symm

omit [Fintype V] in
private lemma maxQKFinset_nonempty (D : HoleRotation.Digraph V) (F : Finset V) :
    (maxQKFinset D F).Nonempty := by
  obtain ⟨R, hR⟩ := D.exists_quasiKernelOn_two F
  obtain ⟨Q, hQ, _⟩ := exists_maxQK_supset D hR
  exact ⟨Q, mem_maxQKFinset.mpr hQ⟩

omit [Fintype V] in
private lemma qk_nonempty_of_nonempty {D : HoleRotation.Digraph V} {F Q : Finset V}
    (hF : F.Nonempty) (hQ : D.IsQuasiKernelOn F 2 Q) : Q.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  rcases hF with ⟨v, hv⟩
  have hv2 := hQ.2.2 hv
  have hempty : D.iterClosedInOn F 2 ∅ = ∅ := by
    simp [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.closedInOn,
      HoleRotation.Digraph.inNbrsOnSet]
  rw [hempty] at hv2
  exact Finset.notMem_empty v hv2

omit [Fintype V] in
/-- Every inclusion-maximal 2-QK of `D[F]` is a maximal independent set of `D[F]`. -/
private lemma isMaxQK_isMaxIndep {D : HoleRotation.Digraph V} {F Q : Finset V}
    (hQ : IsMaxQK D F Q) {v : V} (hvF : v ∈ F) (hvQ : v ∉ Q) :
    ∃ u ∈ Q, D.adj v u ∨ D.adj u v := by
  by_contra hno
  push Not at hno
  have hins : D.IsQuasiKernelOn F 2 (insert v Q) := by
    refine ⟨Finset.insert_subset hvF hQ.1.1, ?_, ?_⟩
    · intro x hx y hy hadj
      rcases Finset.mem_insert.mp hx with rfl | hxQ <;>
        rcases Finset.mem_insert.mp hy with rfl | hyQ
      · exact D.loopless _ hadj
      · exact (hno y hyQ).1 hadj
      · exact (hno x hxQ).2 hadj
      · exact hQ.1.2.1 x hxQ y hyQ hadj
    · exact hQ.1.2.2.trans (D.iterClosedInOn_mono Finset.Subset.rfl (Finset.subset_insert v Q) 2)
  have heq := hQ.2 (insert v Q) hins (Finset.subset_insert v Q)
  exact hvQ (heq ▸ Finset.mem_insert_self v Q)

omit [Fintype V] in
/-- Monotonicity of `M(F) = |maxQKFinset D F|` on passing to any residual `G` of `F₀`. -/
private lemma maxQK_card_mono_residual (D : HoleRotation.Digraph V) {F₀ G : Finset V}
    (hres : IsResidualOf D F₀ G) :
    (maxQKFinset D G).card ≤ (maxQKFinset D F₀).card := by
  have hex : ∀ R ∈ maxQKFinset D G, ∃ Q ∈ maxQKFinset D F₀, Q ∩ G = R := by
    intro R hR
    have hRmax : IsMaxQK D G R := mem_maxQKFinset.mp hR
    obtain ⟨R', hR'_qk, hRR', hR'_inter⟩ := qk_lift_residual D hres hRmax.1
    obtain ⟨Q, hQ_max, hR'Q⟩ := exists_maxQK_supset D hR'_qk
    refine ⟨Q, mem_maxQKFinset.mpr hQ_max, ?_⟩
    have hQG_qk : D.IsQuasiKernelOn G 2 (Q ∩ G) := by
      refine ⟨Finset.inter_subset_right, ?_, ?_⟩
      · intro u hu v hv hadj
        exact hQ_max.1.2.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hadj
      · have hRQG : R ⊆ Q ∩ G := by
          rw [← hR'_inter]
          exact Finset.inter_subset_inter_right hR'Q
        exact hRmax.1.2.2.trans (D.iterClosedInOn_mono Finset.Subset.rfl hRQG 2)
    have hRQG : R ⊆ Q ∩ G := by
      rw [← hR'_inter]
      exact Finset.inter_subset_inter_right hR'Q
    exact hRmax.2 (Q ∩ G) hQG_qk hRQG
  let f : Finset V → Finset V := fun R =>
    if h : R ∈ maxQKFinset D G then (hex R h).choose else ∅
  refine Finset.card_le_card_of_injOn f (fun R hR => ?_) (fun R₁ h₁ R₂ h₂ heq => ?_)
  · have hR' : R ∈ maxQKFinset D G := Finset.mem_coe.mp hR
    rw [Finset.mem_coe]
    dsimp only [f]; simp only [hR', ↓reduceDIte]
    exact (hex R hR').choose_spec.1
  · have h₁' : R₁ ∈ maxQKFinset D G := Finset.mem_coe.mp h₁
    have h₂' : R₂ ∈ maxQKFinset D G := Finset.mem_coe.mp h₂
    dsimp only [f] at heq
    simp only [h₁', h₂', ↓reduceDIte] at heq
    have h1 := (hex R₁ h₁').choose_spec.2
    have h2 := (hex R₂ h₂').choose_spec.2
    rw [← h1, ← h2, heq]

/-- Residual remaining after the first `k` deletions of a `t`-step sequence `Q`. -/
noncomputable def delStep (D : HoleRotation.Digraph V) (F : Finset V) {t : ℕ}
    (Q : Fin t → Finset V) : ∀ k : ℕ, k ≤ t → Finset V
  | 0, _ => F
  | k + 1, hk =>
      let Fk := delStep D F Q k (Nat.le_of_succ_le hk)
      Fk \ D.closedInOn Fk (Q ⟨k, hk⟩)

/-- A valid `t`-step sequence of nonempty inclusion-maximal QK deletions from `F`. -/
def IsMaxQKSeq (D : HoleRotation.Digraph V) (F : Finset V) (t : ℕ)
    (Q : Fin t → Finset V) : Prop :=
  ∀ i : Fin t, IsMaxQK D (delStep D F Q i.1 (Nat.le_of_lt i.2)) (Q i) ∧ (Q i).Nonempty

omit [Fintype V] in
private lemma delStep_isResidualOf_step (D : HoleRotation.Digraph V) (F : Finset V) {t : ℕ}
    {Q : Fin t → Finset V} (hQ : IsMaxQKSeq D F t Q) :
    ∀ k₁ k₂ (h1 : k₁ ≤ k₂) (h2 : k₂ ≤ t),
      IsResidualOf D (delStep D F Q k₁ (h1.trans h2)) (delStep D F Q k₂ h2) := by
  intro k₁ k₂ h1 h2
  induction h1 with
  | refl => exact IsResidualOf.refl
  | @step m h1m ih =>
    have hm_lt : m < t := h2
    have hres_m := ih (Nat.le_of_succ_le h2)
    have hQm := (hQ ⟨m, hm_lt⟩).1.1
    exact IsResidualOf.step hres_m hQm.1 hQm.2.1

omit [Fintype V] in
private lemma delStep_isResidualOf (D : HoleRotation.Digraph V) (F : Finset V) {t : ℕ}
    {Q : Fin t → Finset V} (hQ : IsMaxQKSeq D F t Q) (k : ℕ) (hk : k ≤ t) :
    IsResidualOf D F (delStep D F Q k hk) :=
  delStep_isResidualOf_step D F hQ 0 k (Nat.zero_le k) hk

omit [Fintype V] in
private lemma isMaxQKSeq_layer_relations {D : HoleRotation.Digraph V} {F : Finset V} {t : ℕ}
    {Q : Fin t → Finset V} (hQ : IsMaxQKSeq D F t Q) {i j : Fin t} (hij : i < j) :
    Disjoint (Q i) (Q j) ∧
    (∀ v ∈ Q j, ∀ u ∈ Q i, ¬ D.adj v u) ∧
    (∀ v ∈ Q j, ∃ u ∈ Q i, D.adj u v) := by
  have hi_le : i.1 + 1 ≤ j.1 := hij
  have hres_ij : IsResidualOf D (delStep D F Q (i.1 + 1) (hi_le.trans (Nat.le_of_lt j.2)))
      (delStep D F Q j.1 (Nat.le_of_lt j.2)) :=
    delStep_isResidualOf_step D F hQ (i.1 + 1) j.1 hi_le (Nat.le_of_lt j.2)
  have hQj_sub_succ : Q j ⊆ delStep D F Q (i.1 + 1) (hi_le.trans (Nat.le_of_lt j.2)) :=
    (hQ j).1.1.1.trans hres_ij.subset
  have hQi_max : IsMaxQK D (delStep D F Q i.1 (Nat.le_of_lt i.2)) (Q i) := (hQ i).1
  have hnotB : ∀ v ∈ Q j, v ∈ delStep D F Q i.1 (Nat.le_of_lt i.2) ∧
      v ∉ D.closedInOn (delStep D F Q i.1 (Nat.le_of_lt i.2)) (Q i) := by
    intro v hv
    have hv' := hQj_sub_succ hv
    exact Finset.mem_sdiff.mp hv'
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_right]
    intro v hvj hvi
    have ⟨hvFi, hvNot⟩ := hnotB v hvj
    exact hvNot (D.mem_closedInOn.mpr ⟨hvFi, Or.inl hvi⟩)
  · intro v hvj u hui hvu
    have ⟨hvFi, hvNot⟩ := hnotB v hvj
    exact hvNot (D.mem_closedInOn.mpr ⟨hvFi, Or.inr ⟨u, hui, hvu⟩⟩)
  · intro v hvj
    have ⟨hvFi, hvNot⟩ := hnotB v hvj
    have hvNotQi : v ∉ Q i := fun hvi => hvNot (D.mem_closedInOn.mpr ⟨hvFi, Or.inl hvi⟩)
    obtain ⟨u, hui, hvu | huv⟩ := isMaxQK_isMaxIndep hQi_max hvFi hvNotQi
    · exact absurd (D.mem_closedInOn.mpr ⟨hvFi, Or.inr ⟨u, hui, hvu⟩⟩) hvNot
    · exact ⟨u, hui, huv⟩

omit [Fintype V] in
/-- Backward lifting covers the entire union of all layers `Q i` in one maximal QK `K` of `F`. -/
private lemma isMaxQKSeq_union_covered {D : HoleRotation.Digraph V} {F : Finset V} {t : ℕ}
    {Q : Fin t → Finset V} (hQ : IsMaxQKSeq D F t Q) :
    ∃ K ∈ maxQKFinset D F, Finset.univ.biUnion Q ⊆ D.closedInOn F K := by
  have htail : ∀ k (hk : k ≤ t),
      ∃ R : Finset V, D.IsQuasiKernelOn (delStep D F Q k hk) 2 R ∧
        ∀ i : Fin t, k ≤ i.1 → Q i ⊆ D.closedInOn (delStep D F Q k hk) R := by
    intro k hk
    induction hd : t - k generalizing k with
    | zero =>
      obtain ⟨R, hR⟩ := D.exists_quasiKernelOn_two (delStep D F Q k hk)
      refine ⟨R, hR, fun i hik => ?_⟩
      omega
    | succ d ih =>
      have hk1 : k + 1 ≤ t := by omega
      obtain ⟨R₁, hR₁, hcov₁⟩ := ih (k + 1) hk1 (by omega)
      have hQk := (hQ ⟨k, hk1⟩).1.1
      obtain ⟨hR_qk, hR₁_sub, hQk_cov, _⟩ := qk_lift_step D hQk.1 hQk.2.1 hR₁
      refine ⟨_, hR_qk, fun i hik => ?_⟩
      by_cases heq : i.1 = k
      · have hi : i = ⟨k, hk1⟩ := Fin.ext heq
        rw [hi]
        exact hQk_cov
      · have hle : k + 1 ≤ i.1 := by omega
        exact (hcov₁ i hle).trans (D.closedInOn_mono Finset.sdiff_subset hR₁_sub)
  obtain ⟨R, hR, hcov⟩ := htail 0 (Nat.zero_le t)
  obtain ⟨K, hK, hRK⟩ := exists_maxQK_supset D hR
  refine ⟨K, mem_maxQKFinset.mpr hK, ?_⟩
  rw [Finset.biUnion_subset]
  intro i _
  exact (hcov i (Nat.zero_le _)).trans (D.closedInOn_mono Finset.Subset.rfl hRK)

/-- Source-peeling recovers the earliest layer of any nonempty subcollection of layers. -/
private lemma sourcePeel_eq {D : HoleRotation.Digraph V} {F : Finset V} {t : ℕ}
    {Q : Fin t → Finset V} (hQ : IsMaxQKSeq D F t Q) {S : Finset (Fin t)} (hS : S.Nonempty) :
    let U := S.biUnion Q
    U.filter (fun v => ∀ u ∈ U, ¬ D.adj u v) = Q (S.min' hS) := by
  intro U
  let i₀ := S.min' hS
  have hi₀S : i₀ ∈ S := Finset.min'_mem S hS
  ext v
  simp only [Finset.mem_filter, Finset.mem_biUnion, U]
  constructor
  · rintro ⟨⟨j, hjS, hvj⟩, hsrc⟩
    by_cases hji : j = i₀
    · dsimp only [i₀] at hji
      rw [← hji]; exact hvj
    · have hlt : i₀ < j := lt_of_le_of_ne (Finset.min'_le S j hjS) (Ne.symm hji)
      obtain ⟨u, hui₀, huv⟩ := (isMaxQKSeq_layer_relations hQ hlt).2.2 v hvj
      exact absurd huv (hsrc u ⟨i₀, hi₀S, hui₀⟩)
  · intro hvi₀
    refine ⟨⟨i₀, hi₀S, hvi₀⟩, ?_⟩
    rintro u ⟨j, hjS, huj⟩ huv
    by_cases hji : j = i₀
    · rw [hji] at huj
      exact (hQ i₀).1.1.2.1 u huj v hvi₀ huv
    · have hlt : i₀ < j := lt_of_le_of_ne (Finset.min'_le S j hjS) (Ne.symm hji)
      exact (isMaxQKSeq_layer_relations hQ hlt).2.1 u huj v hvi₀ huv

/-- Source-peeling injectivity: any subcollection `S` of layers is uniquely determined by
its union `S.biUnion Q`. -/
private lemma sourcePeel_inj {D : HoleRotation.Digraph V} {F : Finset V} {t : ℕ}
    {Q₁ Q₂ : Fin t → Finset V} (hQ₁ : IsMaxQKSeq D F t Q₁) (hQ₂ : IsMaxQKSeq D F t Q₂)
    (S : Finset (Fin t)) (heq : S.biUnion Q₁ = S.biUnion Q₂) :
    ∀ i ∈ S, Q₁ i = Q₂ i := by
  induction hn : S.card generalizing S with
  | zero =>
    intro i hi
    have := Finset.card_eq_zero.mp hn
    subst this; exact False.elim (Finset.notMem_empty i hi)
  | succ n ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let i₀ := S.min' hS
    have hi₀S : i₀ ∈ S := Finset.min'_mem S hS
    have hQ₀ : Q₁ i₀ = Q₂ i₀ := by
      have h1 : (S.biUnion Q₁).filter (fun v => ∀ u ∈ S.biUnion Q₁, ¬ D.adj u v) = Q₁ i₀ :=
        sourcePeel_eq hQ₁ hS
      have h2 : (S.biUnion Q₂).filter (fun v => ∀ u ∈ S.biUnion Q₂, ¬ D.adj u v) = Q₂ i₀ :=
        sourcePeel_eq hQ₂ hS
      rw [heq] at h1
      exact h1.symm.trans h2
    have hS' : (S.erase i₀).biUnion Q₁ = (S.erase i₀).biUnion Q₂ := by
      have hdisj₁ : Disjoint (Q₁ i₀) ((S.erase i₀).biUnion Q₁) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        have hlt : i₀ < j := lt_of_le_of_ne
          (Finset.min'_le S j (Finset.mem_of_mem_erase hj))
          (Ne.symm (Finset.ne_of_mem_erase hj))
        exact (isMaxQKSeq_layer_relations hQ₁ hlt).1
      have hdisj₂ : Disjoint (Q₂ i₀) ((S.erase i₀).biUnion Q₂) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        have hlt : i₀ < j := lt_of_le_of_ne
          (Finset.min'_le S j (Finset.mem_of_mem_erase hj))
          (Ne.symm (Finset.ne_of_mem_erase hj))
        exact (isMaxQKSeq_layer_relations hQ₂ hlt).1
      have h1 : S.biUnion Q₁ = Q₁ i₀ ∪ (S.erase i₀).biUnion Q₁ := by
        rw [← Finset.insert_erase hi₀S, Finset.biUnion_insert]
        simp [Finset.erase_insert_eq_erase]
      have h2 : S.biUnion Q₂ = Q₂ i₀ ∪ (S.erase i₀).biUnion Q₂ := by
        rw [← Finset.insert_erase hi₀S, Finset.biUnion_insert]
        simp [Finset.erase_insert_eq_erase]
      have hsub₁ : (S.erase i₀).biUnion Q₁ = (S.biUnion Q₁) \ Q₁ i₀ := by
        rw [h1, Finset.union_sdiff_cancel_left hdisj₁]
      have hsub₂ : (S.erase i₀).biUnion Q₂ = (S.biUnion Q₂) \ Q₂ i₀ := by
        rw [h2, Finset.union_sdiff_cancel_left hdisj₂]
      rw [hsub₁, hsub₂, heq, hQ₀]
    have hcard' : (S.erase i₀).card = n := by
      rw [Finset.card_erase_of_mem hi₀S, hn]; omega
    intro i hiS
    by_cases hii₀ : i = i₀
    · exact hii₀ ▸ hQ₀
    · exact ih (S.erase i₀) hS' hcard' i (Finset.mem_erase.mpr ⟨hii₀, hiS⟩)

/-- Canonical inclusion-maximal 2-QK of `D[F]` containing witness set `T` (if one exists). -/
noncomputable def canonQK (D : HoleRotation.Digraph V) (F T : Finset V) : Finset V :=
  if h : ∃ Q, IsMaxQK D F Q ∧ T ⊆ Q then h.choose else ∅

private lemma canonQK_spec {D : HoleRotation.Digraph V} {F T : Finset V}
    (h : ∃ Q, IsMaxQK D F Q ∧ T ⊆ Q) :
    IsMaxQK D F (canonQK D F T) ∧ T ⊆ canonQK D F T := by
  unfold canonQK
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- If two canonical `t`-step sequences have the same witness sets `T₁ = T₂`, they are equal. -/
private lemma eq_of_canon_witnesses {D : HoleRotation.Digraph V} {F : Finset V} {t : ℕ}
    {Q₁ Q₂ T₁ T₂ : Fin t → Finset V}
    (h1 : ∀ i : Fin t, Q₁ i = canonQK D (delStep D F Q₁ i.1 (Nat.le_of_lt i.2)) (T₁ i))
    (h2 : ∀ i : Fin t, Q₂ i = canonQK D (delStep D F Q₂ i.1 (Nat.le_of_lt i.2)) (T₂ i))
    (hT : T₁ = T₂) : Q₁ = Q₂ := by
  have hprefix : ∀ k (hk : k ≤ t),
      (∀ i : Fin t, i.1 < k → Q₁ i = Q₂ i) ∧
      delStep D F Q₁ k hk = delStep D F Q₂ k hk := by
    intro k hk
    induction k with
    | zero => exact ⟨fun i hi => by omega, rfl⟩
    | succ k ih =>
      obtain ⟨hprev, hstep⟩ := ih (Nat.le_of_succ_le hk)
      have hQk : Q₁ ⟨k, hk⟩ = Q₂ ⟨k, hk⟩ := by
        rw [h1 ⟨k, hk⟩, h2 ⟨k, hk⟩, hstep, hT]
      refine ⟨fun i hi => ?_, ?_⟩
      · by_cases hik : i.1 = k
        · have : i = ⟨k, hk⟩ := Fin.ext hik
          rw [this]; exact hQk
        · exact hprev i (by omega)
      · dsimp only [delStep]
        rw [hstep, hQk]
  funext i
  exact (hprefix t le_rfl).1 i i.2

/-- Total `M(F) * 2^r` bound on all `t`-step nonempty maximal-QK deletion sequences from `F`. -/
private lemma maxQKSeq_card_le_two_pow (D : HoleRotation.Digraph V) (F : Finset V) (r t : ℕ)
    (hr : ∀ Q, D.IsQuasiKernelOn F 2 Q → (D.closedInOn F Q).card ≤ r) :
    (Finset.univ.filter (IsMaxQKSeq D F t)).card ≤ (maxQKFinset D F).card * 2 ^ r := by
  let Seq := Finset.univ.filter (IsMaxQKSeq D F t)
  have hK : ∀ Q ∈ Seq, ∃ K ∈ maxQKFinset D F, Finset.univ.biUnion Q ⊆ D.closedInOn F K :=
    fun Q hQ => isMaxQKSeq_union_covered (Finset.mem_filter.mp hQ).2
  let pickK : (Fin t → Finset V) → Finset V := fun Q =>
    if h : Q ∈ Seq then (hK Q h).choose else ∅
  refine card_le_of_fiber_bound Seq pickK (maxQKFinset D F) (2 ^ r) ?_ ?_
  · intro Q hQ
    dsimp only [pickK]
    simp only [hQ, ↓reduceDIte]
    exact (hK Q hQ).choose_spec.1
  · intro K hK_mem
    let Fib := Seq.filter (fun Q => pickK Q = K)
    have hcardB : (D.closedInOn F K).card ≤ r := hr K (mem_maxQKFinset.mp hK_mem).1
    have hle_pow : Fib.card ≤ (D.closedInOn F K).powerset.card := by
      refine Finset.card_le_card_of_injOn (fun Q => Finset.univ.biUnion Q) ?_ ?_
      · intro Q hQ
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hQ) with ⟨hQSeq, hQpick⟩
        dsimp only [pickK] at hQpick
        simp only [hQSeq, ↓reduceDIte] at hQpick
        rw [Finset.mem_coe, Finset.mem_powerset, ← hQpick]
        exact (hK Q hQSeq).choose_spec.2
      · intro Q₁ h₁ Q₂ h₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).2
        funext i
        exact sourcePeel_inj h1 h2 Finset.univ heq i (Finset.mem_univ i)
    rw [Finset.card_powerset] at hle_pow
    exact ⟨Fib, fun _ => Finset.mem_filter,
      hle_pow.trans (Nat.pow_le_pow_right (by omega : 0 < 2) hcardB)⟩

/-! ### Part 6.2: Periodic Records (eq. 11), High-Indegree Records (eq. 12), and Counting Choices -/

/-- **Periodic Records Bound (`Astra #116 §6.1`, eq. (11)):**
Every family of `t`-step canonical maximal-QK deletion sequences from `F` with witness sizes `≤ j`
(`u = t * j ≥ 1`) has cardinality at most `M(F) * (6 * max 1 (r / u)) ^ (3 * u)`. -/
private lemma periodic_records_bound (D : HoleRotation.Digraph V) (F : Finset V)
    {r t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j)
    (hr : ∀ Q, D.IsQuasiKernelOn F 2 Q → (D.closedInOn F Q).card ≤ r)
    (S : Finset (Fin t → Finset V))
    (hS : ∀ Q ∈ S, IsMaxQKSeq D F t Q ∧
      ∃ T : Fin t → Finset V, ∀ i : Fin t,
        (T i).card ≤ j ∧ T i ⊆ Q i ∧
        Q i = canonQK D (delStep D F Q i.1 (Nat.le_of_lt i.2)) (T i)) :
    let u := t * j
    (S.card : ℝ) ≤ ((maxQKFinset D F).card : ℝ) *
      (6 * max 1 ((r : ℝ) / (u : ℝ))) ^ (3 * u) := by
  intro u
  have hu_pos : 1 ≤ u := Nat.mul_pos ht hj
  have hu_rpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  let Rstar : ℝ := max 1 ((r : ℝ) / (u : ℝ))
  have hRstar_ge1 : (1 : ℝ) ≤ Rstar := le_max_left _ _
  have hRstar_ge_div : (r : ℝ) / (u : ℝ) ≤ Rstar := le_max_right _ _
  let b : ℕ := Nat.ceil Rstar
  have hb_ge1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (by
    intro hb0
    have hle : Rstar ≤ (b : ℝ) := Nat.le_ceil Rstar
    rw [hb0] at hle
    norm_num at hle
    linarith)
  have hb_le_2R : (b : ℝ) ≤ 2 * Rstar := by
    have hlt : (b : ℝ) < Rstar + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hT_ex : ∀ Q ∈ S, ∃ T : Fin t → Finset V, ∀ i : Fin t,
      (T i).card ≤ j ∧ T i ⊆ Q i ∧
      Q i = canonQK D (delStep D F Q i.1 (Nat.le_of_lt i.2)) (T i) :=
    fun Q hQ => (hS Q hQ).2
  let wit : (Fin t → Finset V) → (Fin t → Finset V) := fun Q =>
    if h : Q ∈ S then (hT_ex Q h).choose else fun _ => ∅
  have hwit_spec : ∀ Q ∈ S, ∀ i : Fin t,
      (wit Q i).card ≤ j ∧ wit Q i ⊆ Q i ∧
      Q i = canonQK D (delStep D F Q i.1 (Nat.le_of_lt i.2)) (wit Q i) := by
    intro Q hQ
    dsimp only [wit]
    simp only [hQ, ↓reduceDIte]
    exact (hT_ex Q hQ).choose_spec
  have hK_ex : ∀ Q ∈ S, ∃ K ∈ maxQKFinset D F, Finset.univ.biUnion Q ⊆ D.closedInOn F K :=
    fun Q hQ => isMaxQKSeq_union_covered (hS Q hQ).1
  let pickK : (Fin t → Finset V) → Finset V := fun Q =>
    if h : Q ∈ S then (hK_ex Q h).choose else ∅
  have hU_card : ∀ Q ∈ S, (Finset.univ.biUnion (wit Q)).card ≤ u := by
    intro Q hQ
    calc (Finset.univ.biUnion (wit Q)).card
        ≤ ∑ i : Fin t, (wit Q i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, j := Finset.sum_le_sum fun i _ => (hwit_spec Q hQ i).1
      _ = t * j := by simp [Finset.sum_const]
  have hU_sub_K : ∀ Q ∈ S, Finset.univ.biUnion (wit Q) ⊆ D.closedInOn F (pickK Q) := by
    intro Q hQ
    have h1 : Finset.univ.biUnion (wit Q) ⊆ Finset.univ.biUnion Q :=
      Finset.biUnion_mono fun i _ => (hwit_spec Q hQ i).2.1
    dsimp only [pickK]
    simp only [hQ, ↓reduceDIte]
    exact h1.trans (hK_ex Q hQ).choose_spec.2
  have hwit_disj : ∀ Q ∈ S, ∀ i₁ i₂ : Fin t, i₁ ≠ i₂ → Disjoint (wit Q i₁) (wit Q i₂) := by
    intro Q hQ i₁ i₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (isMaxQKSeq_layer_relations (hS Q hQ).1 hlt).1.mono
        (hwit_spec Q hQ i₁).2.1 (hwit_spec Q hQ i₂).2.1
    · exact (isMaxQKSeq_layer_relations (hS Q hQ).1 hgt).1.symm.mono
        (hwit_spec Q hQ i₁).2.1 (hwit_spec Q hQ i₂).2.1
  have hidx_fn : ∀ Q ∈ S, ∃ idx : V → Fin t,
      ∀ i : Fin t, wit Q i = (Finset.univ.biUnion (wit Q)).filter (fun v => idx v = i) := by
    intro Q hQ
    let idx : V → Fin t := fun v =>
      if h : ∃ i : Fin t, v ∈ wit Q i then h.choose else ⟨0, ht⟩
    refine ⟨idx, fun i => ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hvi
      have hex : ∃ i' : Fin t, v ∈ wit Q i' := ⟨i, hvi⟩
      refine ⟨hex, ?_⟩
      dsimp only [idx]
      simp only [hex, ↓reduceDIte]
      by_contra hne
      exact Finset.disjoint_left.mp (hwit_disj Q hQ _ _ hne) hex.choose_spec hvi
    · rintro ⟨hex, hidx⟩
      dsimp only [idx] at hidx
      simp only [hex, ↓reduceDIte] at hidx
      exact hidx ▸ hex.choose_spec
  by_cases hbt : t < b
  · -- Branch 1 (`b > t`): encode `(K, U, idx : U → Fin t)`.
    have hK_bound : S.card ≤ (maxQKFinset D F).card * (Nat.choose (r + u) u * t ^ u) := by
      refine card_le_of_fiber_bound S pickK (maxQKFinset D F) (Nat.choose (r + u) u * t ^ u) ?_ ?_
      · intro Q hQ
        dsimp only [pickK]; simp only [hQ, ↓reduceDIte]
        exact (hK_ex Q hQ).choose_spec.1
      · intro K hK_mem
        let FibK := S.filter (fun Q => pickK Q = K)
        let BK := D.closedInOn F K
        have hBK_le : BK.card ≤ r := hr K (mem_maxQKFinset.mp hK_mem).1
        let Uset := BK.powerset.filter (fun U => U.card ≤ u)
        have hUset_le : Uset.card ≤ Nat.choose (r + u) u := by
          exact (card_powerset_le_choose_add BK u).trans
            (Nat.choose_le_choose u (Nat.add_le_add_right hBK_le u))
        have hFibK_le : FibK.card ≤ Uset.card * t ^ u := by
          refine card_le_of_fiber_bound FibK (fun Q => Finset.univ.biUnion (wit Q)) Uset (t ^ u) ?_ ?_
          · intro Q hQ
            rcases Finset.mem_filter.mp hQ with ⟨hQS, hQK⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hU_card Q hQS⟩
            dsimp only [BK]; rw [← hQK]; exact hU_sub_K Q hQS
          · intro U hU_mem
            let FibU := FibK.filter (fun Q => Finset.univ.biUnion (wit Q) = U)
            have hU_le : U.card ≤ u := (Finset.mem_filter.mp hU_mem).2
            let enc : (Fin t → Finset V) → ({v : V // v ∈ U} → Fin t) := fun Q v =>
              if h : Q ∈ S then (hidx_fn Q h).choose v.1 else ⟨0, ht⟩
            have hinj : Set.InjOn enc ↑FibU := by
              intro Q₁ h₁ Q₂ h₂ heq
              rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨h₁K, h₁U⟩
              rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨h₂K, h₂U⟩
              have h₁S := (Finset.mem_filter.mp h₁K).1
              have h₂S := (Finset.mem_filter.mp h₂K).1
              let idx₁ := (hidx_fn Q₁ h₁S).choose
              have hidx₁ := (hidx_fn Q₁ h₁S).choose_spec
              let idx₂ := (hidx_fn Q₂ h₂S).choose
              have hidx₂ := (hidx_fn Q₂ h₂S).choose_spec
              have hmem₁ : ∀ v, v ∈ Finset.univ.biUnion (wit Q₁) ↔ v ∈ U := fun v => by rw [h₁U]
              have hmem₂ : ∀ v, v ∈ Finset.univ.biUnion (wit Q₂) ↔ v ∈ U := fun v => by rw [h₂U]
              have hT_eq : wit Q₁ = wit Q₂ := by
                funext i
                rw [hidx₁ i, hidx₂ i]
                ext v
                simp only [Finset.mem_filter, hmem₁, hmem₂]
                refine and_congr_right fun hvU => ?_
                have hfe := congr_fun heq ⟨v, hvU⟩
                dsimp only [enc] at hfe
                simp only [h₁S, h₂S, ↓reduceDIte] at hfe
                exact iff_of_eq (congr_arg (· = i) hfe)
              exact eq_of_canon_witnesses (fun i => (hwit_spec Q₁ h₁S i).2.2)
                (fun i => (hwit_spec Q₂ h₂S i).2.2) hT_eq
            have hcard_le : FibU.card ≤ Fintype.card ({v : V // v ∈ U} → Fin t) :=
              Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hcard_le
            exact ⟨FibU, fun _ => Finset.mem_filter, hcard_le.trans (Nat.pow_le_pow_right ht hU_le)⟩
        exact ⟨FibK, fun _ => Finset.mem_filter, hFibK_le.trans (Nat.mul_le_mul_right _ hUset_le)⟩
    have hK_real : (S.card : ℝ) ≤
        ((maxQKFinset D F).card : ℝ) * ((Nat.choose (r + u) u : ℝ) * (t : ℝ) ^ u) := by
      exact_mod_cast hK_bound
    have hch : (Nat.choose (r + u) u : ℝ) ≤ (6 * Rstar) ^ u := choose_add_le_pow r u hu_pos
    have ht_le : (t : ℝ) ^ u ≤ (6 * Rstar) ^ u := by
      refine pow_le_pow_left₀ (by positivity) ?_ u
      have : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbt.le
      linarith
    have h6_ge1 : (1 : ℝ) ≤ (6 * Rstar) ^ u := one_le_pow₀ (by linarith)
    calc (S.card : ℝ)
        ≤ ((maxQKFinset D F).card : ℝ) * ((Nat.choose (r + u) u : ℝ) * (t : ℝ) ^ u) := hK_real
      _ ≤ ((maxQKFinset D F).card : ℝ) * ((6 * Rstar) ^ u * (6 * Rstar) ^ u) := by
          gcongr
      _ ≤ ((maxQKFinset D F).card : ℝ) * ((6 * Rstar) ^ u * (6 * Rstar) ^ u * (6 * Rstar) ^ u) := by
          have hnn : 0 ≤ ((maxQKFinset D F).card : ℝ) * ((6 * Rstar) ^ u * (6 * Rstar) ^ u) := by
            positivity
          nlinarith
      _ = ((maxQKFinset D F).card : ℝ) * (6 * Rstar) ^ (3 * u) := by
          rw [show 3 * u = u + u + u by omega, pow_add, pow_add]
  · -- Branch 2 (`b ≤ t`): record `(K, q₀, L_{q₀}, U, rem : U → Fin b)`.
    push Not at hbt
    have hb_le_u : b ≤ u := hbt.trans (Nat.le_mul_of_pos_right t hj)
    have hq₀_ex : ∀ Q ∈ S, ∃ q₀ : Fin b,
        ((Finset.univ.filter (fun i : Fin t => i.1 % b = q₀.1)).biUnion Q).card ≤ u := by
      intro Q hQ
      let L : Fin b → Finset V := fun q =>
        (Finset.univ.filter (fun i : Fin t => i.1 % b = q.1)).biUnion Q
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin b)) : Set (Fin b)) L := by
        intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun, L]
        rw [Finset.disjoint_biUnion_left]
        intro i₁ hi₁
        rw [Finset.disjoint_biUnion_right]
        intro i₂ hi₂
        have hi_ne : i₁ ≠ i₂ := by
          intro heq
          subst heq
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          exact hne (Fin.ext (h1.symm.trans h2))
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · exact (isMaxQKSeq_layer_relations (hS Q hQ).1 hlt).1
        · exact (isMaxQKSeq_layer_relations (hS Q hQ).1 hgt).1.symm
      have hsum_le : ∑ q : Fin b, (L q).card ≤ r := by
        rw [← Finset.card_biUnion hdisj]
        have hsub : (Finset.univ.biUnion L) ⊆ D.closedInOn F (pickK Q) := by
          rw [Finset.biUnion_subset]
          intro q _
          rw [Finset.biUnion_subset]
          intro i _
          have : Q i ⊆ Finset.univ.biUnion Q := Finset.subset_biUnion_of_mem Q (Finset.mem_univ i)
          dsimp only [pickK]; simp only [hQ, ↓reduceDIte]
          exact this.trans (hK_ex Q hQ).choose_spec.2
        have hK_mem : pickK Q ∈ maxQKFinset D F := by
          dsimp only [pickK]; simp only [hQ, ↓reduceDIte]
          exact (hK_ex Q hQ).choose_spec.1
        exact (Finset.card_le_card hsub).trans (hr _ (mem_maxQKFinset.mp hK_mem).1)
      by_contra hno
      push Not at hno
      have hgt : ∑ q : Fin b, (L q).card ≥ b * (u + 1) := by
        calc b * (u + 1) = ∑ _q : Fin b, (u + 1) := by simp [Finset.sum_const]
          _ ≤ ∑ q : Fin b, (L q).card := Finset.sum_le_sum fun q _ => hno q
      have hbu_ge : (r : ℝ) ≤ (b : ℝ) * (u : ℝ) := by
        have h1 : (r : ℝ) / (u : ℝ) ≤ (b : ℝ) := hRstar_ge_div.trans (Nat.le_ceil Rstar)
        exact (div_le_iff₀ hu_rpos).mp h1
      have hbu_nat : r ≤ b * u := by exact_mod_cast hbu_ge
      have : b * u + b ≤ r := by nlinarith
      omega
    let pickQ0 : (Fin t → Finset V) → Fin b := fun Q =>
      if h : Q ∈ S then (hq₀_ex Q h).choose else ⟨0, hb_ge1⟩
    let layerSet : (Fin t → Finset V) → Finset V := fun Q =>
      (Finset.univ.filter (fun i : Fin t => i.1 % b = (pickQ0 Q).1)).biUnion Q
    have hK_bound : S.card ≤ (maxQKFinset D F).card *
        (b * (Nat.choose (r + u) u * (Nat.choose (r + u) u * b ^ u))) := by
      refine card_le_of_fiber_bound S pickK (maxQKFinset D F) _ ?_ ?_
      · intro Q hQ
        dsimp only [pickK]; simp only [hQ, ↓reduceDIte]
        exact (hK_ex Q hQ).choose_spec.1
      · intro K hK_mem
        let FibK := S.filter (fun Q => pickK Q = K)
        let BK := D.closedInOn F K
        have hBK_le : BK.card ≤ r := hr K (mem_maxQKFinset.mp hK_mem).1
        let Uset := BK.powerset.filter (fun A => A.card ≤ u)
        have hUset_le : Uset.card ≤ Nat.choose (r + u) u :=
          (card_powerset_le_choose_add BK u).trans
            (Nat.choose_le_choose u (Nat.add_le_add_right hBK_le u))
        have hFibK : FibK.card ≤ (Finset.univ : Finset (Fin b)).card *
            (Nat.choose (r + u) u * (Nat.choose (r + u) u * b ^ u)) := by
          refine card_le_of_fiber_bound FibK pickQ0 Finset.univ _ (fun _ _ => Finset.mem_univ _) ?_
          intro q₀ _
          let FibQ0 := FibK.filter (fun Q => pickQ0 Q = q₀)
          have hFibQ0 : FibQ0.card ≤ Uset.card * (Nat.choose (r + u) u * b ^ u) := by
            refine card_le_of_fiber_bound FibQ0 layerSet Uset _ ?_ ?_
            · intro Q hQ
              rcases Finset.mem_filter.mp hQ with ⟨hQK, _⟩
              rcases Finset.mem_filter.mp hQK with ⟨hQS, hKeq⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
              · dsimp only [BK]
                rw [← hKeq]
                dsimp only [layerSet, pickK]; simp only [hQS, ↓reduceDIte]
                exact (Finset.biUnion_subset.mpr fun i _ =>
                  Finset.subset_biUnion_of_mem Q (Finset.mem_univ i)).trans
                  (hK_ex Q hQS).choose_spec.2
              · dsimp only [layerSet, pickQ0]; simp only [hQS, ↓reduceDIte]
                exact (hq₀_ex Q hQS).choose_spec
            · intro L₀ _
              let FibL := FibQ0.filter (fun Q => layerSet Q = L₀)
              have hFibL : FibL.card ≤ Uset.card * b ^ u := by
                refine card_le_of_fiber_bound FibL (fun Q => Finset.univ.biUnion (wit Q)) Uset _ ?_ ?_
                · intro Q hQ
                  have hQS := (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hQ).1).1).1
                  have hKeq := (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hQ).1).1).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hU_card Q hQS⟩
                  dsimp only [BK]; rw [← hKeq]; exact hU_sub_K Q hQS
                · intro U hU_mem
                  let FibU := FibL.filter (fun Q => Finset.univ.biUnion (wit Q) = U)
                  have hU_le : U.card ≤ u := (Finset.mem_filter.mp hU_mem).2
                  let enc : (Fin t → Finset V) → ({v : V // v ∈ U} → Fin b) := fun Q v =>
                    if h : Q ∈ S then ⟨((hidx_fn Q h).choose v.1).1 % b, Nat.mod_lt _ hb_ge1⟩
                    else ⟨0, hb_ge1⟩
                  have hinj : Set.InjOn enc ↑FibU := by
                    intro Q₁ h₁ Q₂ h₂ heq
                    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨h₁L, h₁U⟩
                    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨h₂L, h₂U⟩
                    rcases Finset.mem_filter.mp h₁L with ⟨h₁q, h₁L0⟩
                    rcases Finset.mem_filter.mp h₂L with ⟨h₂q, h₂L0⟩
                    rcases Finset.mem_filter.mp h₁q with ⟨h₁K, h₁q0⟩
                    rcases Finset.mem_filter.mp h₂q with ⟨h₂K, h₂q0⟩
                    have h₁S := (Finset.mem_filter.mp h₁K).1
                    have h₂S := (Finset.mem_filter.mp h₂K).1
                    let idx₁ := (hidx_fn Q₁ h₁S).choose
                    have hidx₁ := (hidx_fn Q₁ h₁S).choose_spec
                    let idx₂ := (hidx_fn Q₂ h₂S).choose
                    have hidx₂ := (hidx_fn Q₂ h₂S).choose_spec
                    let Sq := Finset.univ.filter (fun i : Fin t => i.1 % b = q₀.1)
                    have hL_eq : Sq.biUnion Q₁ = Sq.biUnion Q₂ := by
                      have h1 : Sq.biUnion Q₁ = layerSet Q₁ := by
                        dsimp only [layerSet, Sq]; rw [h₁q0]
                      have h2 : Sq.biUnion Q₂ = layerSet Q₂ := by
                        dsimp only [layerSet, Sq]; rw [h₂q0]
                      rw [h1, h2, h₁L0, h₂L0]
                    have hSq_eq : ∀ i ∈ Sq, Q₁ i = Q₂ i :=
                      sourcePeel_inj (hS Q₁ h₁S).1 (hS Q₂ h₂S).1 Sq hL_eq
                    have hmem₁ : ∀ v, v ∈ Finset.univ.biUnion (wit Q₁) ↔ v ∈ U := fun v => by rw [h₁U]
                    have hmem₂ : ∀ v, v ∈ Finset.univ.biUnion (wit Q₂) ↔ v ∈ U := fun v => by rw [h₂U]
                    have hidx_eq : ∀ v ∈ U, idx₁ v = idx₂ v := by
                      intro v hvU
                      let i₁ := idx₁ v
                      let i₂ := idx₂ v
                      have hv1 : v ∈ Q₁ i₁ := by
                        have hmem : v ∈ wit Q₁ i₁ := by
                          rw [hidx₁ i₁]
                          exact Finset.mem_filter.mpr ⟨(hmem₁ v).mpr hvU, rfl⟩
                        exact (hwit_spec Q₁ h₁S i₁).2.1 hmem
                      have hv2 : v ∈ Q₂ i₂ := by
                        have hmem : v ∈ wit Q₂ i₂ := by
                          rw [hidx₂ i₂]
                          exact Finset.mem_filter.mpr ⟨(hmem₂ v).mpr hvU, rfl⟩
                        exact (hwit_spec Q₂ h₂S i₂).2.1 hmem
                      have hmod : i₁.1 % b = i₂.1 % b := by
                        have hfe := congr_arg Fin.val (congr_fun heq ⟨v, hvU⟩)
                        dsimp only [enc] at hfe
                        simp only [h₁S, h₂S, ↓reduceDIte] at hfe
                        exact hfe
                      have hhits : ∀ (Q : Fin t → Finset V) (hQS : Q ∈ S) (i₀ : Fin t)
                          (hv : v ∈ Q i₀),
                          Sq.filter (fun i => ∃ u ∈ Q i, D.adj u v) =
                          Sq.filter (fun i => i.1 < i₀.1) := by
                        intro Q hQS i₀ hv
                        ext i
                        simp only [Finset.mem_filter]
                        refine and_congr_right fun _ => ?_
                        constructor
                        · rintro ⟨u, hui, huv⟩
                          by_contra hge
                          push Not at hge
                          by_cases heqi : i = i₀
                          · subst heqi; exact ((hS Q hQS).1 i).1.1.2.1 u hui v hv huv
                          · have hlt : i₀ < i := lt_of_le_of_ne hge (Ne.symm heqi)
                            exact (isMaxQKSeq_layer_relations (hS Q hQS).1 hlt).2.1 u hui v hv huv
                        · intro hlt
                          exact (isMaxQKSeq_layer_relations (hS Q hQS).1 hlt).2.2 v hv
                      have hhit_eq : Sq.filter (fun i => i.1 < i₁.1) =
                          Sq.filter (fun i => i.1 < i₂.1) := by
                        rw [← hhits Q₁ h₁S i₁ hv1, ← hhits Q₂ h₂S i₂ hv2]
                        ext i
                        simp only [Finset.mem_filter]
                        refine ⟨fun ⟨hi, h⟩ => ⟨hi, hSq_eq i hi ▸ h⟩,
                          fun ⟨hi, h⟩ => ⟨hi, (hSq_eq i hi).symm ▸ h⟩⟩
                      have hcard_range : ∀ i₀ : Fin t,
                          (Sq.filter (fun i => i.1 < i₀.1)).card =
                          ((Finset.range i₀.1).filter (fun k => k % b = q₀.1)).card := by
                        intro i₀
                        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
                        · intro i hi
                          rcases Finset.mem_filter.mp hi with ⟨hiSq, hilt⟩
                          exact Finset.mem_filter.mpr
                            ⟨Finset.mem_range.mpr hilt, (Finset.mem_filter.mp hiSq).2⟩
                        · intro a _ c _ h; exact Fin.ext h
                        · intro k hk
                          rcases Finset.mem_filter.mp hk with ⟨hkr, hkmod⟩
                          have hkt : k < t := lt_trans (Finset.mem_range.mp hkr) i₀.2
                          exact ⟨⟨k, hkt⟩, Finset.mem_filter.mpr
                            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkmod⟩,
                              Finset.mem_range.mp hkr⟩, rfl⟩
                      have hcnt : ((Finset.range i₁.1).filter (fun k => k % b = q₀.1)).card =
                          ((Finset.range i₂.1).filter (fun k => k % b = q₀.1)).card := by
                        rw [← hcard_range i₁, ← hcard_range i₂, hhit_eq]
                      exact Fin.ext (eq_of_mod_eq_and_count_mod_eq hb_ge1 q₀.2 hmod hcnt)
                    have hT_eq : wit Q₁ = wit Q₂ := by
                      funext i
                      rw [hidx₁ i, hidx₂ i]
                      ext v
                      simp only [Finset.mem_filter, hmem₁, hmem₂]
                      exact and_congr_right fun hvU => iff_of_eq (congr_arg (· = i) (hidx_eq v hvU))
                    exact eq_of_canon_witnesses (fun i => (hwit_spec Q₁ h₁S i).2.2)
                      (fun i => (hwit_spec Q₂ h₂S i).2.2) hT_eq
                  have hcard_le : FibU.card ≤ Fintype.card ({v : V // v ∈ U} → Fin b) :=
                    Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
                  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hcard_le
                  exact ⟨FibU, fun _ => Finset.mem_filter, hcard_le.trans (Nat.pow_le_pow_right hb_ge1 hU_le)⟩
              exact ⟨FibL, fun _ => Finset.mem_filter, hFibL.trans (Nat.mul_le_mul_right _ hUset_le)⟩
          exact ⟨FibQ0, fun _ => Finset.mem_filter, hFibQ0.trans (Nat.mul_le_mul_right _ hUset_le)⟩
        exact ⟨FibK, fun _ => Finset.mem_filter, by simpa [Fintype.card_fin] using hFibK⟩
    have hK_real : (S.card : ℝ) ≤ ((maxQKFinset D F).card : ℝ) *
        ((b : ℝ) * ((Nat.choose (r + u) u : ℝ) *
          ((Nat.choose (r + u) u : ℝ) * (b : ℝ) ^ u))) := by
      exact_mod_cast hK_bound
    have hb_le_pow : (b : ℝ) ≤ (2 : ℝ) ^ u := by
      have : b ≤ 2 ^ u := hb_le_u.trans (Nat.lt_two_pow_self.le)
      exact_mod_cast this
    have hch : (Nat.choose (r + u) u : ℝ) ≤ (6 * Rstar) ^ u := choose_add_le_pow r u hu_pos
    have hb_pow : (b : ℝ) ^ u ≤ (2 * Rstar) ^ u :=
      pow_le_pow_left₀ (by positivity) hb_le_2R u
    have hprod : (2 : ℝ) ^ u * ((6 * Rstar) ^ u * ((6 * Rstar) ^ u * (2 * Rstar) ^ u)) ≤
        (6 * Rstar) ^ (3 * u) := by
      have hl : (2 : ℝ) ^ u * ((6 * Rstar) ^ u * ((6 * Rstar) ^ u * (2 * Rstar) ^ u)) =
          (144 * Rstar ^ 3) ^ u := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        congr 1; ring
      have hr' : (6 * Rstar) ^ (3 * u) = (216 * Rstar ^ 3) ^ u := by
        rw [pow_mul]
        congr 1; ring
      rw [hl, hr']
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ Rstar by linarith) 3]) u
    calc (S.card : ℝ)
        ≤ ((maxQKFinset D F).card : ℝ) *
            ((b : ℝ) * ((Nat.choose (r + u) u : ℝ) *
              ((Nat.choose (r + u) u : ℝ) * (b : ℝ) ^ u))) := hK_real
      _ ≤ ((maxQKFinset D F).card : ℝ) *
            ((2 : ℝ) ^ u * ((6 * Rstar) ^ u * ((6 * Rstar) ^ u * (2 * Rstar) ^ u))) := by
          gcongr
      _ ≤ ((maxQKFinset D F).card : ℝ) * (6 * Rstar) ^ (3 * u) := by
          gcongr

/-- Probabilistic sampling lemma for one high-indegree layer (`Astra #116 §6.1`). -/
private lemma exists_good_sample_layer (D : HoleRotation.Digraph V) {F Q T : Finset V}
    {r s p : ℕ} {x : ℝ}
    (_hx : 0 < x) (hr : 1 ≤ r)
    (hQF : Q ⊆ F) (hTQ : T ⊆ Q) (hB_le : (D.closedInOn F Q).card ≤ r)
    (hdeg : ∀ v ∈ T, s ≤ D.inDegOn F v)
    (hexp : Real.exp (- ((p : ℝ) * (s : ℝ)) / (r : ℝ)) ≤ 1 / (2 * x)) :
    ∃ A : Finset V, A ⊆ D.closedInOn F Q ∧ A.card ≤ p ∧
      ((T.filter (fun v => ∀ w ∈ A, ¬ D.adj w v)).card : ℝ) ≤ (T.card : ℝ) / (2 * x) := by
  by_cases hT : T = ∅
  · subst hT
    exact ⟨∅, Finset.empty_subset _, Nat.zero_le p, by simp⟩
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    let B := D.closedInOn F Q
    have hBne : B.Nonempty := by
      rcases hTne with ⟨v, hvT⟩
      exact ⟨v, D.mem_closedInOn.mpr ⟨hQF (hTQ hvT), Or.inl (hTQ hvT)⟩⟩
    have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
    have hBrpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos
    have hrrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    let Ω := (Finset.univ : Finset (Fin p → {w : V // w ∈ B}))
    have hΩcard : Ω.card = B.card ^ p := by
      simp [Ω, Fintype.card_coe, Fintype.card_fin]
    have hΩpos : 0 < Ω.card := by rw [hΩcard]; exact Nat.pow_pos hBpos
    have hΩne : Ω.Nonempty := Finset.card_pos.mp hΩpos
    let miss : V → (Fin p → {w : V // w ∈ B}) → Prop :=
      fun v φ => ∀ k : Fin p, ¬ D.adj (φ k).1 v
    have hmiss_v : ∀ v ∈ T,
        ((Ω.filter (miss v)).card : ℝ) ≤ ((Ω.card : ℝ) / (2 * x)) := by
      intro v hvT
      let B_miss : Finset {w : V // w ∈ B} :=
        Finset.univ.filter (fun w : {w : V // w ∈ B} => ¬ D.adj w.1 v)
      have hsub_in : D.inNbrsOn F v ⊆ B := by
        intro u hu
        rcases D.mem_inNbrsOn.mp hu with ⟨huF, huv⟩
        exact D.mem_closedInOn.mpr ⟨huF, Or.inr ⟨v, hTQ hvT, huv⟩⟩
      have hBmiss_card : B_miss.card = B.card - D.inDegOn F v := by
        have hcomp : B_miss.card + (Finset.univ.filter (fun w : {w : V // w ∈ B} => D.adj w.1 v)).card =
            B.card := by
          have hd : Disjoint B_miss (Finset.univ.filter (fun w : {w : V // w ∈ B} => D.adj w.1 v)) :=
            Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [← Finset.card_union_of_disjoint hd]
          have hun : B_miss ∪ Finset.univ.filter (fun w : {w : V // w ∈ B} => D.adj w.1 v) =
              Finset.univ := by
            ext w; simp only [B_miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          rw [hun, Finset.card_univ, Fintype.card_coe]
        have hhit_eq : (Finset.univ.filter (fun w : {w : V // w ∈ B} => D.adj w.1 v)).card =
            D.inDegOn F v := by
          unfold HoleRotation.Digraph.inDegOn
          refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
          · intro w hw
            have hadj := (Finset.mem_filter.mp hw).2
            exact D.mem_inNbrsOn.mpr ⟨(D.mem_closedInOn.mp w.2).1, hadj⟩
          · intro w₁ _ w₂ _ h; exact Subtype.ext h
          · intro u hu
            exact ⟨⟨u, hsub_in hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp hu).2⟩, rfl⟩
        omega
      have hfib_eq : (Ω.filter (miss v)).card = B_miss.card ^ p := by
        have hpi : Ω.filter (miss v) = Fintype.piFinset (fun _ : Fin p => B_miss) := by
          ext φ
          simp [Ω, Fintype.mem_piFinset, miss, B_miss]
        rw [hpi, Fintype.card_piFinset]
        simp [Finset.prod_const]
      have hdeg_le_B : D.inDegOn F v ≤ B.card := Finset.card_le_card hsub_in
      have hratio : ((B.card - D.inDegOn F v : ℕ) : ℝ) / (B.card : ℝ) ≤
          1 - (s : ℝ) / (r : ℝ) := by
        rw [Nat.cast_sub hdeg_le_B, sub_div, div_self hBrpos.ne']
        have h1 : (s : ℝ) / (r : ℝ) ≤ (s : ℝ) / (B.card : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hBrpos (by exact_mod_cast hB_le)
        have h2 : (s : ℝ) / (B.card : ℝ) ≤ (D.inDegOn F v : ℝ) / (B.card : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hdeg v hvT) hBrpos.le
        linarith
      have hbase_nn : 0 ≤ ((B.card - D.inDegOn F v : ℕ) : ℝ) / (B.card : ℝ) := by positivity
      have hexp1 : 1 - (s : ℝ) / (r : ℝ) ≤ Real.exp (- (s : ℝ) / (r : ℝ)) := by
        have h := Real.add_one_le_exp (- ((s : ℝ) / (r : ℝ)))
        have hnd : - (s : ℝ) / (r : ℝ) = - ((s : ℝ) / (r : ℝ)) := neg_div (r : ℝ) (s : ℝ)
        rw [hnd]
        linarith
      have hpow_le : (((B.card - D.inDegOn F v : ℕ) : ℝ) / (B.card : ℝ)) ^ p ≤ 1 / (2 * x) := by
        calc (((B.card - D.inDegOn F v : ℕ) : ℝ) / (B.card : ℝ)) ^ p
            ≤ (Real.exp (- (s : ℝ) / (r : ℝ))) ^ p :=
                pow_le_pow_left₀ hbase_nn (hratio.trans hexp1) p
          _ = Real.exp ((p : ℝ) * (- (s : ℝ) / (r : ℝ))) := (Real.exp_nat_mul _ p).symm
          _ = Real.exp (- ((p : ℝ) * (s : ℝ)) / (r : ℝ)) := by congr 1; ring
          _ ≤ 1 / (2 * x) := hexp
      rw [hfib_eq, hBmiss_card, hΩcard, Nat.cast_pow, Nat.cast_pow]
      have hBpow_pos : (0 : ℝ) < (B.card : ℝ) ^ p := pow_pos hBrpos p
      have hmul := mul_le_mul_of_nonneg_right hpow_le hBpow_pos.le
      rw [div_pow, div_mul_cancel₀ _ hBpow_pos.ne'] at hmul
      linarith [show (1 / (2 * x)) * (B.card : ℝ) ^ p = (B.card : ℝ) ^ p / (2 * x) by ring]
    have hsum_le : ∑ φ ∈ Ω, ((T.filter (fun v => miss v φ)).card : ℝ) ≤
        ((Ω.card : ℝ) * ((T.card : ℝ) / (2 * x))) := by
      have hswap : ∑ φ ∈ Ω, ((T.filter (fun v => miss v φ)).card : ℝ) =
          ∑ v ∈ T, ((Ω.filter (miss v)).card : ℝ) := by
        simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ v ∈ T, ((Ω.filter (miss v)).card : ℝ)
          ≤ ∑ _v ∈ T, ((Ω.card : ℝ) / (2 * x)) := Finset.sum_le_sum hmiss_v
        _ = (T.card : ℝ) * ((Ω.card : ℝ) / (2 * x)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Ω.card : ℝ) * ((T.card : ℝ) / (2 * x)) := by ring
    obtain ⟨φ, _, hφ_min⟩ :=
      Ω.exists_min_image (fun φ => ((T.filter (fun v => miss v φ)).card : ℝ)) hΩne
    have hφ_le : ((T.filter (fun v => miss v φ)).card : ℝ) ≤ (T.card : ℝ) / (2 * x) := by
      have hlow : (Ω.card : ℝ) * ((T.filter (fun v => miss v φ)).card : ℝ) ≤
          ∑ φ' ∈ Ω, ((T.filter (fun v => miss v φ')).card : ℝ) := by
        calc (Ω.card : ℝ) * ((T.filter (fun v => miss v φ)).card : ℝ)
            = ∑ _φ' ∈ Ω, ((T.filter (fun v => miss v φ)).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ φ' ∈ Ω, ((T.filter (fun v => miss v φ')).card : ℝ) :=
                Finset.sum_le_sum fun φ' hφ' => hφ_min φ' hφ'
      have hΩrpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩpos
      nlinarith
    let A : Finset V := Finset.univ.image (fun k : Fin p => (φ k).1)
    refine ⟨A, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      exact (φ k).2
    · calc A.card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
        _ = p := Fintype.card_fin p
    · have hfilt_eq : T.filter (fun v => ∀ w ∈ A, ¬ D.adj w v) = T.filter (fun v => miss v φ) := by
        ext v
        simp only [Finset.mem_filter, A, Finset.mem_image, Finset.mem_univ, true_and, miss]
        constructor
        · rintro ⟨hv, h⟩; exact ⟨hv, fun k => h (φ k).1 ⟨k, rfl⟩⟩
        · rintro ⟨hv, h⟩; exact ⟨hv, by rintro w ⟨k, rfl⟩; exact h k⟩
      rw [hfilt_eq]
      exact hφ_le

/-- **High-Indegree Records Bound (`Astra #116 §6.1`, eq. (12)):**
If every witness `v ∈ T_i` has at least `s` predecessors in its current residual `F_i`,
and `Real.exp (-(p * s) / r) ≤ 1 / (2 * x)`, then the number of canonical `t`-step sequences is
bounded by eq. (12) with explicit constant `C = 6`. -/
private lemma high_indeg_records_bound (D : HoleRotation.Digraph V) (F : Finset V)
    {r t j s p : ℕ} {x : ℝ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hr : 1 ≤ r) (hx : 1 ≤ x)
    (hrF : ∀ Q, D.IsQuasiKernelOn F 2 Q → (D.closedInOn F Q).card ≤ r)
    (hexp : Real.exp (- ((p : ℝ) * (s : ℝ)) / (r : ℝ)) ≤ 1 / (2 * x))
    (S : Finset (Fin t → Finset V))
    (hS : ∀ Q ∈ S, IsMaxQKSeq D F t Q ∧
      ∃ T : Fin t → Finset V, ∀ i : Fin t,
        (T i).card ≤ j ∧ T i ⊆ Q i ∧
        Q i = canonQK D (delStep D F Q i.1 (Nat.le_of_lt i.2)) (T i) ∧
        (∀ v ∈ T i, s ≤ D.inDegOn (delStep D F Q i.1 (Nat.le_of_lt i.2)) v)) :
    let u := t * j
    (S.card : ℝ) ≤ ((maxQKFinset D F).card : ℝ) *
      (6 * max 1 ((r : ℝ) / (u : ℝ))) ^ u *
      ((Nat.choose (Fintype.card V + p) p : ℝ) ^ t) *
      (2 : ℝ) ^ u *
      (t : ℝ) ^ ((u : ℝ) / (2 * x)) := by
  intro u
  have hu_pos : 1 ≤ u := Nat.mul_pos ht hj
  have hx_pos : (0 : ℝ) < x := by linarith
  let Rstar : ℝ := max 1 ((r : ℝ) / (u : ℝ))
  let emax : ℕ := Nat.floor ((u : ℝ) / (2 * x))
  have hT_ex : ∀ Q ∈ S, ∃ T : Fin t → Finset V, ∀ i : Fin t,
      (T i).card ≤ j ∧ T i ⊆ Q i ∧
      Q i = canonQK D (delStep D F Q i.1 (Nat.le_of_lt i.2)) (T i) ∧
      (∀ v ∈ T i, s ≤ D.inDegOn (delStep D F Q i.1 (Nat.le_of_lt i.2)) v) :=
    fun Q hQ => (hS Q hQ).2
  let wit : (Fin t → Finset V) → (Fin t → Finset V) := fun Q =>
    if h : Q ∈ S then (hT_ex Q h).choose else fun _ => ∅
  have hwit_spec : ∀ Q ∈ S, ∀ i : Fin t,
      (wit Q i).card ≤ j ∧ wit Q i ⊆ Q i ∧
      Q i = canonQK D (delStep D F Q i.1 (Nat.le_of_lt i.2)) (wit Q i) ∧
      (∀ v ∈ wit Q i, s ≤ D.inDegOn (delStep D F Q i.1 (Nat.le_of_lt i.2)) v) := by
    intro Q hQ
    dsimp only [wit]; simp only [hQ, ↓reduceDIte]
    exact (hT_ex Q hQ).choose_spec
  have hK_ex : ∀ Q ∈ S, ∃ K ∈ maxQKFinset D F, Finset.univ.biUnion Q ⊆ D.closedInOn F K :=
    fun Q hQ => isMaxQKSeq_union_covered (hS Q hQ).1
  let pickK : (Fin t → Finset V) → Finset V := fun Q =>
    if h : Q ∈ S then (hK_ex Q h).choose else ∅
  have hU_card : ∀ Q ∈ S, (Finset.univ.biUnion (wit Q)).card ≤ u := by
    intro Q hQ
    calc (Finset.univ.biUnion (wit Q)).card
        ≤ ∑ i : Fin t, (wit Q i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, j := Finset.sum_le_sum fun i _ => (hwit_spec Q hQ i).1
      _ = t * j := by simp [Finset.sum_const]
  have hU_sub_K : ∀ Q ∈ S, Finset.univ.biUnion (wit Q) ⊆ D.closedInOn F (pickK Q) := by
    intro Q hQ
    have h1 : Finset.univ.biUnion (wit Q) ⊆ Finset.univ.biUnion Q :=
      Finset.biUnion_mono fun i _ => (hwit_spec Q hQ i).2.1
    dsimp only [pickK]; simp only [hQ, ↓reduceDIte]
    exact h1.trans (hK_ex Q hQ).choose_spec.2
  have hsamp_ex : ∀ Q ∈ S, ∃ A : Fin t → Finset V, ∀ i : Fin t,
      A i ⊆ D.closedInOn (delStep D F Q i.1 (Nat.le_of_lt i.2)) (Q i) ∧
      (A i).card ≤ p ∧
      (((wit Q i).filter (fun v => ∀ w ∈ A i, ¬ D.adj w v)).card : ℝ) ≤
        ((wit Q i).card : ℝ) / (2 * x) := by
    intro Q hQ
    have hlayer : ∀ i : Fin t, ∃ A : Finset V,
        A ⊆ D.closedInOn (delStep D F Q i.1 (Nat.le_of_lt i.2)) (Q i) ∧
        A.card ≤ p ∧
        (((wit Q i).filter (fun v => ∀ w ∈ A, ¬ D.adj w v)).card : ℝ) ≤
          ((wit Q i).card : ℝ) / (2 * x) := by
      intro i
      let Fi := delStep D F Q i.1 (Nat.le_of_lt i.2)
      have hres_i : IsResidualOf D F Fi := delStep_isResidualOf D F (hS Q hQ).1 i.1 (Nat.le_of_lt i.2)
      have hQi_qk : D.IsQuasiKernelOn Fi 2 (Q i) := ((hS Q hQ).1 i).1.1
      obtain ⟨Qlift, hQlift, hQsub, _⟩ := qk_lift_residual D hres_i hQi_qk
      have hBi_le : (D.closedInOn Fi (Q i)).card ≤ r :=
        (Finset.card_le_card (D.closedInOn_mono hres_i.subset hQsub)).trans (hrF Qlift hQlift)
      exact exists_good_sample_layer D hx_pos hr hQi_qk.1 (hwit_spec Q hQ i).2.1 hBi_le
        (hwit_spec Q hQ i).2.2.2 hexp
    choose A hA using hlayer
    exact ⟨A, hA⟩
  let samp : (Fin t → Finset V) → (Fin t → Finset V) := fun Q =>
    if h : Q ∈ S then (hsamp_ex Q h).choose else fun _ => ∅
  have hsamp_spec : ∀ Q ∈ S, ∀ i : Fin t,
      samp Q i ⊆ D.closedInOn (delStep D F Q i.1 (Nat.le_of_lt i.2)) (Q i) ∧
      (samp Q i).card ≤ p ∧
      (((wit Q i).filter (fun v => ∀ w ∈ samp Q i, ¬ D.adj w v)).card : ℝ) ≤
        ((wit Q i).card : ℝ) / (2 * x) := by
    intro Q hQ
    dsimp only [samp]; simp only [hQ, ↓reduceDIte]
    exact (hsamp_ex Q hQ).choose_spec
  let excSet : (Fin t → Finset V) → Finset V := fun Q =>
    Finset.univ.biUnion (fun i : Fin t =>
      (wit Q i).filter (fun v => ∀ w ∈ samp Q i, ¬ D.adj w v))
  have hexc_sub : ∀ Q ∈ S, excSet Q ⊆ Finset.univ.biUnion (wit Q) := by
    intro Q _
    exact Finset.biUnion_mono fun i _ => Finset.filter_subset _ _
  have hexc_card : ∀ Q ∈ S, (excSet Q).card ≤ emax := by
    intro Q hQ
    have hreal : ((excSet Q).card : ℝ) ≤ (u : ℝ) / (2 * x) := by
      have h1 : (excSet Q).card ≤ ∑ i : Fin t,
          ((wit Q i).filter (fun v => ∀ w ∈ samp Q i, ¬ D.adj w v)).card :=
        Finset.card_biUnion_le
      have h1r : ((excSet Q).card : ℝ) ≤ ∑ i : Fin t,
          (((wit Q i).filter (fun v => ∀ w ∈ samp Q i, ¬ D.adj w v)).card : ℝ) := by
        exact_mod_cast h1
      calc ((excSet Q).card : ℝ)
          ≤ ∑ i : Fin t, (((wit Q i).filter (fun v => ∀ w ∈ samp Q i, ¬ D.adj w v)).card : ℝ) := h1r
        _ ≤ ∑ i : Fin t, ((wit Q i).card : ℝ) / (2 * x) :=
            Finset.sum_le_sum fun i _ => (hsamp_spec Q hQ i).2.2
        _ ≤ ∑ _i : Fin t, ((j : ℝ) / (2 * x)) :=
            Finset.sum_le_sum fun i _ =>
              div_le_div_of_nonneg_right (by exact_mod_cast (hwit_spec Q hQ i).1) (by positivity)
        _ = (t : ℝ) * ((j : ℝ) / (2 * x)) := by rw [Finset.sum_const, nsmul_eq_mul]; simp
        _ = (u : ℝ) / (2 * x) := by dsimp only [u]; push_cast; ring
    exact Nat.le_floor hreal
  have hwit_disj : ∀ Q ∈ S, ∀ i₁ i₂ : Fin t, i₁ ≠ i₂ → Disjoint (wit Q i₁) (wit Q i₂) := by
    intro Q hQ i₁ i₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (isMaxQKSeq_layer_relations (hS Q hQ).1 hlt).1.mono
        (hwit_spec Q hQ i₁).2.1 (hwit_spec Q hQ i₂).2.1
    · exact (isMaxQKSeq_layer_relations (hS Q hQ).1 hgt).1.symm.mono
        (hwit_spec Q hQ i₁).2.1 (hwit_spec Q hQ i₂).2.1
  have hidx_fn : ∀ Q ∈ S, ∃ idx : V → Fin t,
      ∀ i : Fin t, wit Q i = (Finset.univ.biUnion (wit Q)).filter (fun v => idx v = i) := by
    intro Q hQ
    let idx : V → Fin t := fun v =>
      if h : ∃ i : Fin t, v ∈ wit Q i then h.choose else ⟨0, ht⟩
    refine ⟨idx, fun i => ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hvi
      have hex : ∃ i' : Fin t, v ∈ wit Q i' := ⟨i, hvi⟩
      refine ⟨hex, ?_⟩
      dsimp only [idx]; simp only [hex, ↓reduceDIte]
      by_contra hne
      exact Finset.disjoint_left.mp (hwit_disj Q hQ _ _ hne) hex.choose_spec hvi
    · rintro ⟨hex, hidx⟩
      dsimp only [idx] at hidx; simp only [hex, ↓reduceDIte] at hidx
      exact hidx ▸ hex.choose_spec
  let Pset : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter (fun A => A.card ≤ p)
  have hPset_le : Pset.card ≤ Nat.choose (Fintype.card V + p) p := by
    simpa [Pset] using card_powerset_le_choose_add (Finset.univ : Finset V) p
  let Aset : Finset (Fin t → Finset V) := Fintype.piFinset (fun _ : Fin t => Pset)
  have hAset_le : Aset.card ≤ (Nat.choose (Fintype.card V + p) p) ^ t := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left hPset_le t
  have hK_bound : S.card ≤ (maxQKFinset D F).card *
      (Nat.choose (r + u) u * ((Nat.choose (Fintype.card V + p) p) ^ t * (2 ^ u * t ^ emax))) := by
    refine card_le_of_fiber_bound S pickK (maxQKFinset D F) _ ?_ ?_
    · intro Q hQ
      dsimp only [pickK]; simp only [hQ, ↓reduceDIte]
      exact (hK_ex Q hQ).choose_spec.1
    · intro K hK_mem
      let FibK := S.filter (fun Q => pickK Q = K)
      let BK := D.closedInOn F K
      have hBK_le : BK.card ≤ r := hrF K (mem_maxQKFinset.mp hK_mem).1
      let Uset := BK.powerset.filter (fun U => U.card ≤ u)
      have hUset_le : Uset.card ≤ Nat.choose (r + u) u :=
        (card_powerset_le_choose_add BK u).trans
          (Nat.choose_le_choose u (Nat.add_le_add_right hBK_le u))
      have hFibK : FibK.card ≤ Uset.card *
          ((Nat.choose (Fintype.card V + p) p) ^ t * (2 ^ u * t ^ emax)) := by
        refine card_le_of_fiber_bound FibK (fun Q => Finset.univ.biUnion (wit Q)) Uset _ ?_ ?_
        · intro Q hQ
          rcases Finset.mem_filter.mp hQ with ⟨hQS, hQK⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hU_card Q hQS⟩
          dsimp only [BK]; rw [← hQK]; exact hU_sub_K Q hQS
        · intro U hU_mem
          let FibU := FibK.filter (fun Q => Finset.univ.biUnion (wit Q) = U)
          have hU_le : U.card ≤ u := (Finset.mem_filter.mp hU_mem).2
          have hFibU : FibU.card ≤ Aset.card * (2 ^ u * t ^ emax) := by
            refine card_le_of_fiber_bound FibU samp Aset _ ?_ ?_
            · intro Q hQ
              have hQS := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
              rw [Fintype.mem_piFinset]
              intro i
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (hsamp_spec Q hQS i).2.1⟩
            · intro A _
              let FibA := FibU.filter (fun Q => samp Q = A)
              let Eset := U.powerset.filter (fun E => E.card ≤ emax)
              have hEset_le : Eset.card ≤ 2 ^ u := by
                calc Eset.card ≤ U.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
                  _ = 2 ^ U.card := Finset.card_powerset U
                  _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega : 0 < 2) hU_le
              have hFibA : FibA.card ≤ Eset.card * t ^ emax := by
                refine card_le_of_fiber_bound FibA excSet Eset _ ?_ ?_
                · intro Q hQ
                  have hQU := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2
                  have hQS := (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hQ).1).1).1
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_powerset.mpr (hQU ▸ hexc_sub Q hQS), hexc_card Q hQS⟩
                · intro E hE_mem
                  let FibE := FibA.filter (fun Q => excSet Q = E)
                  have hE_le : E.card ≤ emax := (Finset.mem_filter.mp hE_mem).2
                  let enc : (Fin t → Finset V) → ({v : V // v ∈ E} → Fin t) := fun Q v =>
                    if h : Q ∈ S then (hidx_fn Q h).choose v.1 else ⟨0, ht⟩
                  have hinj : Set.InjOn enc ↑FibE := by
                    intro Q₁ h₁ Q₂ h₂ heq
                    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨h₁A, h₁E⟩
                    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨h₂A, h₂E⟩
                    rcases Finset.mem_filter.mp h₁A with ⟨h₁U, h₁Aeq⟩
                    rcases Finset.mem_filter.mp h₂A with ⟨h₂U, h₂Aeq⟩
                    rcases Finset.mem_filter.mp h₁U with ⟨h₁K, h₁Ueq⟩
                    rcases Finset.mem_filter.mp h₂U with ⟨h₂K, h₂Ueq⟩
                    have h₁S := (Finset.mem_filter.mp h₁K).1
                    have h₂S := (Finset.mem_filter.mp h₂K).1
                    let idx₁ := (hidx_fn Q₁ h₁S).choose
                    have hidx₁ := (hidx_fn Q₁ h₁S).choose_spec
                    let idx₂ := (hidx_fn Q₂ h₂S).choose
                    have hidx₂ := (hidx_fn Q₂ h₂S).choose_spec
                    have hidx_eq : ∀ v ∈ U, idx₁ v = idx₂ v := by
                      intro v hvU
                      by_cases hvE : v ∈ E
                      · have hfe := congr_fun heq ⟨v, hvE⟩
                        dsimp only [enc] at hfe
                        simp only [h₁S, h₂S, ↓reduceDIte] at hfe
                        exact hfe
                      · let i₁ := idx₁ v
                        let i₂ := idx₂ v
                        have hlast : ∀ (Q : Fin t → Finset V) (hQS : Q ∈ S)
                            (hAeq : samp Q = A) (hEeq : excSet Q = E) (hUeq : Finset.univ.biUnion (wit Q) = U)
                            (idxQ : V → Fin t) (hidxQ : ∀ i, wit Q i = (Finset.univ.biUnion (wit Q)).filter (fun w => idxQ w = i))
                            (i₀ : Fin t), idxQ v = i₀ →
                            (∃ w ∈ A i₀, D.adj w v) ∧
                            (∀ k : Fin t, i₀ < k → ∀ w ∈ A k, ¬ D.adj w v) := by
                          intro Q hQS hAeq hEeq hUeq idxQ hidxQ i₀ hi₀
                          have hvi : v ∈ wit Q i₀ := by
                            rw [hidxQ i₀, hUeq]
                            exact Finset.mem_filter.mpr ⟨hvU, hi₀⟩
                          refine ⟨?_, ?_⟩
                          · by_contra hno
                            push Not at hno
                            have hvExc : v ∈ excSet Q :=
                              Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
                                Finset.mem_filter.mpr ⟨hvi, hAeq.symm ▸ hno⟩⟩
                            exact hvE (hEeq ▸ hvExc)
                          · intro k hk w hwA hwv
                            have hw_in_Bk : w ∈ D.closedInOn (delStep D F Q k.1 (Nat.le_of_lt k.2)) (Q k) :=
                              (hsamp_spec Q hQS k).1 (hAeq.symm ▸ hwA)
                            have hw_Fk : w ∈ delStep D F Q k.1 (Nat.le_of_lt k.2) :=
                              (D.mem_closedInOn.mp hw_in_Bk).1
                            have hi_le : i₀.1 + 1 ≤ k.1 := hk
                            have hres_ik := delStep_isResidualOf_step D F (hS Q hQS).1
                              (i₀.1 + 1) k.1 hi_le (Nat.le_of_lt k.2)
                            have hw_succ : w ∈ delStep D F Q (i₀.1 + 1) (hi_le.trans (Nat.le_of_lt k.2)) :=
                              hres_ik.subset hw_Fk
                            have hw_sdiff := Finset.mem_sdiff.mp hw_succ
                            exact hw_sdiff.2 (D.mem_closedInOn.mpr
                              ⟨hw_sdiff.1, Or.inr ⟨v, (hwit_spec Q hQS i₀).2.1 hvi, hwv⟩⟩)
                        obtain ⟨h1_hit, h1_no⟩ := hlast Q₁ h₁S h₁Aeq h₁E h₁Ueq idx₁ hidx₁ i₁ rfl
                        obtain ⟨h2_hit, h2_no⟩ := hlast Q₂ h₂S h₂Aeq h₂E h₂Ueq idx₂ hidx₂ i₂ rfl
                        by_contra hne
                        rcases lt_or_gt_of_ne hne with hlt | hgt
                        · rcases h2_hit with ⟨w, hwA, hwv⟩
                          exact h1_no i₂ hlt w hwA hwv
                        · rcases h1_hit with ⟨w, hwA, hwv⟩
                          exact h2_no i₁ hgt w hwA hwv
                    have hmem₁ : ∀ v, v ∈ Finset.univ.biUnion (wit Q₁) ↔ v ∈ U := fun v => by rw [h₁Ueq]
                    have hmem₂ : ∀ v, v ∈ Finset.univ.biUnion (wit Q₂) ↔ v ∈ U := fun v => by rw [h₂Ueq]
                    have hT_eq : wit Q₁ = wit Q₂ := by
                      funext i
                      rw [hidx₁ i, hidx₂ i]
                      ext v
                      simp only [Finset.mem_filter, hmem₁, hmem₂]
                      exact and_congr_right fun hvU => iff_of_eq (congr_arg (· = i) (hidx_eq v hvU))
                    exact eq_of_canon_witnesses (fun i => (hwit_spec Q₁ h₁S i).2.2.1)
                      (fun i => (hwit_spec Q₂ h₂S i).2.2.1) hT_eq
                  have hcard_le : FibE.card ≤ Fintype.card ({v : V // v ∈ E} → Fin t) :=
                    Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
                  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hcard_le
                  exact ⟨FibE, fun _ => Finset.mem_filter, hcard_le.trans (Nat.pow_le_pow_right ht hE_le)⟩
              exact ⟨FibA, fun _ => Finset.mem_filter, hFibA.trans (Nat.mul_le_mul_right _ hEset_le)⟩
          exact ⟨FibU, fun _ => Finset.mem_filter, hFibU.trans (Nat.mul_le_mul_right _ hAset_le)⟩
      exact ⟨FibK, fun _ => Finset.mem_filter, hFibK.trans (Nat.mul_le_mul_right _ hUset_le)⟩
  have hK_real : (S.card : ℝ) ≤ ((maxQKFinset D F).card : ℝ) *
      ((Nat.choose (r + u) u : ℝ) *
        (((Nat.choose (Fintype.card V + p) p : ℝ) ^ t) * ((2 : ℝ) ^ u * (t : ℝ) ^ emax))) := by
    exact_mod_cast hK_bound
  have hch : (Nat.choose (r + u) u : ℝ) ≤ (6 * Rstar) ^ u := choose_add_le_pow r u hu_pos
  have htemax : (t : ℝ) ^ emax ≤ (t : ℝ) ^ ((u : ℝ) / (2 * x)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) (Nat.floor_le (by positivity))
  calc (S.card : ℝ)
      ≤ ((maxQKFinset D F).card : ℝ) *
          ((Nat.choose (r + u) u : ℝ) *
            (((Nat.choose (Fintype.card V + p) p : ℝ) ^ t) * ((2 : ℝ) ^ u * (t : ℝ) ^ emax))) := hK_real
    _ ≤ ((maxQKFinset D F).card : ℝ) *
          ((6 * Rstar) ^ u *
            (((Nat.choose (Fintype.card V + p) p : ℝ) ^ t) *
              ((2 : ℝ) ^ u * (t : ℝ) ^ ((u : ℝ) / (2 * x))))) := by
        gcongr
    _ = ((maxQKFinset D F).card : ℝ) * (6 * Rstar) ^ u *
          ((Nat.choose (Fintype.card V + p) p : ℝ) ^ t) * (2 : ℝ) ^ u *
          (t : ℝ) ^ ((u : ℝ) / (2 * x)) := by ring

/-- **Counting Choices (`Astra #116 §6.1` / Wang–Chen Lemma 3.2):**
Given a marked set `W₀` of size `w ≥ 1`, an auxiliary residual `G` of `F` containing at least `w/4`
marks and at most `w * a` induced arcs (`a ≥ 1`), and at most `b > 0` marks in any `B_F(Q)`,
for `1 ≤ j ≤ max 1 ⌊w / (512 a)⌋` there are at least `(w / (16 b))^j` distinct canonical maximal QKs
of `F` whose witness set of size `≤ j` lies inside `G`. -/
private lemma counting_choices_lemma (D : HoleRotation.Digraph V) {F G W₀ : Finset V}
    (hres : IsResidualOf D F G) (hW₀ : W₀.Nonempty)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) {j : ℕ} (hj : 1 ≤ j)
    (hWG : (W₀.card : ℝ) / 4 ≤ ((W₀ ∩ G).card : ℝ))
    (harcs : (∑ v ∈ W₀ ∩ G, D.inDegOn (W₀ ∩ G) v : ℝ) ≤ (W₀.card : ℝ) * a)
    (hmarkQ : ∀ Q ∈ maxQKFinset D F, ((W₀ ∩ D.closedInOn F Q).card : ℝ) ≤ b)
    (hj_le : j = 1 ∨ (j : ℝ) ≤ (W₀.card : ℝ) / (512 * a)) :
    let Choices := (maxQKFinset D F).filter (fun Q =>
      ∃ T : Finset V, T ⊆ G ∧ T.card ≤ j ∧ T ⊆ Q ∧ Q = canonQK D F T)
    ((W₀.card : ℝ) / (16 * b)) ^ j ≤ (Choices.card : ℝ) := by
  intro Choices
  let w : ℕ := W₀.card
  have hw_pos : 0 < w := Finset.card_pos.mpr hW₀
  have hwr_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  let WG : Finset V := W₀ ∩ G
  have htot_sum : (∑ v ∈ WG, D.totDegOn WG v : ℝ) ≤ 2 * (w : ℝ) * a := by
    have hnat : ∑ v ∈ WG, D.totDegOn WG v ≤ 2 * ∑ v ∈ WG, D.inDegOn WG v := by
      have h1 : ∑ v ∈ WG, D.totDegOn WG v ≤ ∑ v ∈ WG, (D.outDegOn WG v + D.inDegOn WG v) := by
        refine Finset.sum_le_sum fun v _ => ?_
        unfold HoleRotation.Digraph.totDegOn HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
        rw [D.undirNbrsOn_eq_union WG v]
        exact Finset.card_union_le _ _
      rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn WG] at h1
      omega
    have hreal : (∑ v ∈ WG, D.totDegOn WG v : ℝ) ≤ 2 * (∑ v ∈ WG, D.inDegOn WG v : ℝ) := by
      exact_mod_cast hnat
    linarith
  let Wlow : Finset V := WG.filter (fun v => (D.totDegOn WG v : ℝ) ≤ 16 * a)
  have hWlow_card : (w : ℝ) / 8 ≤ (Wlow.card : ℝ) := by
    let Whigh : Finset V := WG \ Wlow
    have hhigh_le : (Whigh.card : ℝ) ≤ (w : ℝ) / 8 := by
      have h1 : (Whigh.card : ℝ) * (16 * a) ≤ ∑ v ∈ Whigh, (D.totDegOn WG v : ℝ) := by
        calc (Whigh.card : ℝ) * (16 * a)
            = ∑ _v ∈ Whigh, (16 * a) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ Whigh, (D.totDegOn WG v : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hv' := Finset.mem_sdiff.mp hv
              have hnot : ¬ (D.totDegOn WG v : ℝ) ≤ 16 * a := fun h =>
                hv'.2 (Finset.mem_filter.mpr ⟨hv'.1, h⟩)
              linarith
      have h2 : ∑ v ∈ Whigh, (D.totDegOn WG v : ℝ) ≤ ∑ v ∈ WG, (D.totDegOn WG v : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
      have ha_pos : (0 : ℝ) < a := by linarith
      nlinarith
    have hsplit : Wlow.card + Whigh.card = WG.card := by
      have hsub : Wlow ⊆ WG := Finset.filter_subset _ WG
      have h := Finset.card_sdiff_add_card_eq_card hsub
      dsimp only [Whigh]
      omega
    have hsplit_r : (Wlow.card : ℝ) + (Whigh.card : ℝ) = (WG.card : ℝ) := by exact_mod_cast hsplit
    linarith
  let IndTuples : ∀ m : ℕ, Finset (Fin m → V) := fun m =>
    Finset.univ.filter (fun σ =>
      (∀ i : Fin m, σ i ∈ Wlow) ∧
      (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → σ i₁ ≠ σ i₂ ∧ ¬ D.adj (σ i₁) (σ i₂)))
  have htuples_ge : ∀ m : ℕ, m ≤ j → ((w : ℝ) / 16) ^ m ≤ ((IndTuples m).card : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      have h1 : (IndTuples 0).card = 1 := by
        have : IndTuples 0 = Finset.univ := by
          ext σ; simp [IndTuples]
        rw [this, Finset.card_univ, Fintype.card_unique]
      rw [h1]; norm_num
    | succ m ih =>
      have ihm := ih (Nat.le_of_succ_le hm)
      let extSet : (Fin m → V) → Finset V := fun τ =>
        Wlow.filter (fun v => ∀ i : Fin m, v ≠ τ i ∧ ¬ D.adj v (τ i) ∧ ¬ D.adj (τ i) v)
      have hext_card : ∀ τ ∈ IndTuples m, (w : ℝ) / 16 ≤ ((extSet τ).card : ℝ) := by
        intro τ hτ
        have hτW : ∀ i : Fin m, τ i ∈ Wlow := (Finset.mem_filter.mp hτ).2.1
        let Bad : Finset V :=
          Finset.univ.biUnion (fun i : Fin m => insert (τ i) (D.undirNbrsOn WG (τ i)))
        have hsub : Wlow \ Bad ⊆ extSet τ := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvNotB⟩
          refine Finset.mem_filter.mpr ⟨hvW, fun i => ?_⟩
          have hvWG : v ∈ WG := (Finset.mem_filter.mp hvW).1
          have hnoti : v ∉ insert (τ i) (D.undirNbrsOn WG (τ i)) := fun h =>
            hvNotB (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
          refine ⟨fun heq => hnoti (Finset.mem_insert.mpr (Or.inl heq)),
            fun hadj => hnoti (Finset.mem_insert.mpr
              (Or.inr (D.mem_undirNbrsOn.mpr ⟨hvWG, Or.inr hadj⟩))),
            fun hadj => hnoti (Finset.mem_insert.mpr
              (Or.inr (D.mem_undirNbrsOn.mpr ⟨hvWG, Or.inl hadj⟩)))⟩
        have hBad_card : (Bad.card : ℝ) ≤ (m : ℝ) * (17 * a) := by
          have h1 : Bad.card ≤ ∑ i : Fin m, (insert (τ i) (D.undirNbrsOn WG (τ i))).card :=
            Finset.card_biUnion_le
          have h1r : (Bad.card : ℝ) ≤ ∑ i : Fin m,
              ((insert (τ i) (D.undirNbrsOn WG (τ i))).card : ℝ) := by exact_mod_cast h1
          calc (Bad.card : ℝ)
              ≤ ∑ i : Fin m, ((insert (τ i) (D.undirNbrsOn WG (τ i))).card : ℝ) := h1r
            _ ≤ ∑ _i : Fin m, (17 * a) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hci : (insert (τ i) (D.undirNbrsOn WG (τ i))).card ≤
                    D.totDegOn WG (τ i) + 1 := Finset.card_insert_le _ _
                have hcr : ((insert (τ i) (D.undirNbrsOn WG (τ i))).card : ℝ) ≤
                    (D.totDegOn WG (τ i) : ℝ) + 1 := by exact_mod_cast hci
                have hlow : (D.totDegOn WG (τ i) : ℝ) ≤ 16 * a := (Finset.mem_filter.mp (hτW i)).2
                linarith
            _ = (m : ℝ) * (17 * a) := by rw [Finset.sum_const, nsmul_eq_mul]; simp
        have hdiff : (Wlow.card : ℝ) - (Bad.card : ℝ) ≤ ((Wlow \ Bad).card : ℝ) := by
          have h := Finset.card_sdiff_add_card_inter Wlow Bad
          have hi : (Wlow ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
          have hr1 : ((Wlow \ Bad).card : ℝ) + ((Wlow ∩ Bad).card : ℝ) = (Wlow.card : ℝ) := by
            exact_mod_cast h
          have hr2 : ((Wlow ∩ Bad).card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast hi
          linarith
        have hm_bound : (m : ℝ) * (17 * a) ≤ (w : ℝ) / 16 := by
          rcases hj_le with rfl | hle
          · have hm0 : m = 0 := by omega
            subst hm0; simp; positivity
          · have hmlt : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show m ≤ j by omega)
            have h1 : (m : ℝ) * (17 * a) ≤ ((w : ℝ) / (512 * a)) * (17 * a) := by
              have : (m : ℝ) ≤ (w : ℝ) / (512 * a) := hmlt.trans hle
              exact mul_le_mul_of_nonneg_right this (by positivity)
            have h2 : ((w : ℝ) / (512 * a)) * (17 * a) = (17 / 512) * (w : ℝ) := by
              have ha0 : a ≠ 0 := by linarith
              field_simp [ha0]
            linarith
        have hsub_r : ((Wlow \ Bad).card : ℝ) ≤ ((extSet τ).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith
      let pairSet := (IndTuples m).sigma extSet
      have hpair_le : pairSet.card ≤ (IndTuples (m + 1)).card := by
        let mkSnoc : Sigma (fun _ : Fin m → V => V) → (Fin (m + 1) → V) :=
          fun p => Fin.snoc p.1 p.2
        refine Finset.card_le_card_of_injOn mkSnoc ?_ ?_
        · intro p hp
          rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp) with ⟨hτ, hv⟩
          rcases Finset.mem_filter.mp hτ with ⟨_, hτW, hτInd⟩
          rcases Finset.mem_filter.mp hv with ⟨hvW, hvExt⟩
          rw [Finset.mem_coe]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ (fun j' => ?_) i
            · simpa [mkSnoc] using hvW
            · simpa [mkSnoc] using hτW j'
          · intro i₁ i₂
            refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
            · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
              · intro hne; exact absurd rfl hne
              · intro _; simpa [mkSnoc] using ⟨(hvExt j₂).1, (hvExt j₂).2.1⟩
            · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
              · intro _; simpa [mkSnoc] using ⟨(hvExt j₁).1.symm, (hvExt j₁).2.2⟩
              · intro hne
                have hjne : j₁ ≠ j₂ := fun h => hne (congr_arg Fin.castSucc h)
                simpa [mkSnoc] using hτInd j₁ j₂ hjne
        · intro p₁ _ p₂ _ heq
          have h2 : p₁.2 = p₂.2 := by
            have := congr_fun heq (Fin.last m)
            simpa [mkSnoc] using this
          have h1 : p₁.1 = p₂.1 := by
            funext i
            have := congr_fun heq i.castSucc
            simpa [mkSnoc] using this
          rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
          dsimp only at h1 h2
          subst h1; subst h2; rfl
      have hpair_card : (pairSet.card : ℝ) = ∑ τ ∈ IndTuples m, ((extSet τ).card : ℝ) := by
        rw [Finset.card_sigma, Nat.cast_sum]
      calc ((w : ℝ) / 16) ^ (m + 1)
          = ((w : ℝ) / 16) ^ m * ((w : ℝ) / 16) := pow_succ _ m
        _ ≤ ((IndTuples m).card : ℝ) * ((w : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right ihm (by positivity)
        _ = ∑ _τ ∈ IndTuples m, ((w : ℝ) / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ τ ∈ IndTuples m, ((extSet τ).card : ℝ) := Finset.sum_le_sum hext_card
        _ = (pairSet.card : ℝ) := hpair_card.symm
        _ ≤ ((IndTuples (m + 1)).card : ℝ) := by exact_mod_cast hpair_le
  have hInd_ge := htuples_ge j le_rfl
  have hmap_ex : ∀ σ ∈ IndTuples j, ∃ Q ∈ Choices,
      ∀ k : Fin j, σ k ∈ W₀ ∩ D.closedInOn F Q := by
    intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨_, hσW, hσInd⟩
    let S : Finset V := Finset.univ.image σ
    have hSG : S ⊆ G := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      exact (Finset.mem_inter.mp (Finset.mem_filter.mp (hσW k)).1).2
    have hS_ind : D.IsIndep S := by
      intro u hu v hv hadj
      rcases Finset.mem_image.mp hu with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨k₂, _, rfl⟩
      by_cases h12 : k₁ = k₂
      · subst h12; exact D.loopless _ hadj
      · exact (hσInd k₁ k₂ h12).2 hadj
    have hS_acyc : D.asym.IsAcyclic S :=
      HoleRotation.Digraph.isAcyclic_of_isIndep fun u hu v hv h => hS_ind u hu v hv h.1
    obtain ⟨QG, hQG_qk, hS_covG⟩ := target_lemma_on_asym_acyclic D G S hSG hS_acyc
    have hwit_k : ∀ k : Fin j, ∃ q ∈ QG, σ k = q ∨ D.adj (σ k) q := by
      intro k
      have hk := hS_covG (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      rcases (D.mem_closedInOn.mp hk).2 with hq | ⟨q, hq, hadj⟩
      · exact ⟨σ k, hq, Or.inl rfl⟩
      · exact ⟨q, hq, Or.inr hadj⟩
    choose ψ hψ_mem hψ_cov using hwit_k
    let T : Finset V := Finset.univ.image ψ
    have hTG : T ⊆ G := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
      exact hQG_qk.1 (hψ_mem k)
    have hT_card : T.card ≤ j :=
      (Finset.card_image_le).trans (by simp)
    obtain ⟨Qlift, hQlift, hQG_sub, _⟩ := qk_lift_residual D hres hQG_qk
    obtain ⟨Qmax, hQmax, hQlift_sub⟩ := exists_maxQK_supset D hQlift
    have hT_sub_max : T ⊆ Qmax := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
      exact hQlift_sub (hQG_sub (hψ_mem k))
    have hex_canon : ∃ Q', IsMaxQK D F Q' ∧ T ⊆ Q' := ⟨Qmax, hQmax, hT_sub_max⟩
    let Q := canonQK D F T
    obtain ⟨hQ_max, hTQ⟩ := canonQK_spec hex_canon
    refine ⟨Q, Finset.mem_filter.mpr ⟨mem_maxQKFinset.mpr hQ_max, ⟨T, hTG, hT_card, hTQ, rfl⟩⟩, ?_⟩
    intro k
    have hkW₀ : σ k ∈ W₀ := (Finset.mem_inter.mp (Finset.mem_filter.mp (hσW k)).1).1
    have hkF : σ k ∈ F := hres.subset (hSG (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
    have hψT : ψ k ∈ T := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    refine Finset.mem_inter.mpr ⟨hkW₀, D.mem_closedInOn.mpr ⟨hkF, ?_⟩⟩
    rcases hψ_cov k with heq | hadj
    · exact Or.inl (heq ▸ hTQ hψT)
    · exact Or.inr ⟨ψ k, hTQ hψT, hadj⟩
  let pickQ : (Fin j → V) → Finset V := fun σ =>
    if h : σ ∈ IndTuples j then (hmap_ex σ h).choose else ∅
  have hpart : IndTuples j = Choices.biUnion (fun Q => (IndTuples j).filter (fun σ => pickQ σ = Q)) := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hσ
      refine ⟨pickQ σ, ?_, hσ, rfl⟩
      dsimp only [pickQ]; simp only [hσ, ↓reduceDIte]
      exact (hmap_ex σ hσ).choose_spec.1
    · rintro ⟨_, _, hσ, _⟩; exact hσ
  have hfib_le : ∀ Q ∈ Choices,
      (((IndTuples j).filter (fun σ => pickQ σ = Q)).card : ℝ) ≤ b ^ j := by
    intro Q hQ
    let M := W₀ ∩ D.closedInOn F Q
    have hsub_pi : (IndTuples j).filter (fun σ => pickQ σ = Q) ⊆
        Fintype.piFinset (fun _ : Fin j => M) := by
      intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσI, hσQ⟩
      rw [Fintype.mem_piFinset]
      intro k
      have h1 := (hmap_ex σ hσI).choose_spec.2 k
      have h2 : pickQ σ = (hmap_ex σ hσI).choose := by
        dsimp only [pickQ]; simp only [hσI, ↓reduceDIte]
      dsimp only [M]
      rw [← hσQ, h2]
      exact h1
    have hcard_nat : ((IndTuples j).filter (fun σ => pickQ σ = Q)).card ≤ M.card ^ j := by
      have hle := Finset.card_le_card hsub_pi
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hM_le : (M.card : ℝ) ≤ b := hmarkQ Q (Finset.mem_filter.mp hQ).1
    have hcard_r : (((IndTuples j).filter (fun σ => pickQ σ = Q)).card : ℝ) ≤ (M.card : ℝ) ^ j := by
      exact_mod_cast hcard_nat
    exact hcard_r.trans (pow_le_pow_left₀ (Nat.cast_nonneg M.card) hM_le j)
  have hsum : ((IndTuples j).card : ℝ) ≤ (Choices.card : ℝ) * b ^ j := by
    have h1 : (IndTuples j).card ≤ ∑ Q ∈ Choices,
        ((IndTuples j).filter (fun σ => pickQ σ = Q)).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion_le
    have h1r : ((IndTuples j).card : ℝ) ≤ ∑ Q ∈ Choices,
        (((IndTuples j).filter (fun σ => pickQ σ = Q)).card : ℝ) := by
      exact_mod_cast h1
    calc ((IndTuples j).card : ℝ)
        ≤ ∑ Q ∈ Choices, (((IndTuples j).filter (fun σ => pickQ σ = Q)).card : ℝ) := h1r
      _ ≤ ∑ _Q ∈ Choices, b ^ j := Finset.sum_le_sum hfib_le
      _ = (Choices.card : ℝ) * b ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpow : ((w : ℝ) / (16 * b)) ^ j * b ^ j = ((w : ℝ) / 16) ^ j := by
    rw [← mul_pow]
    congr 1
    field_simp [hb.ne']
  have hbpow_pos : (0 : ℝ) < b ^ j := pow_pos hb j
  nlinarith

/-- General tree-counting lower bound for `t`-step maximal-QK deletion sequences:
if every reachable residual at depth `k < t` satisfying invariant `P k` has a finset `C` of at
least `B` valid nonempty maximal-QK choices leading to `P (k + 1)`, then there exists a finset
`ValidSeq` of at least `B ^ t` valid `t`-step sequences. -/
private lemma seq_tree_card_ge (D : HoleRotation.Digraph V) (F : Finset V) (t : ℕ)
    (P : ℕ → Finset V → Prop) (ValidStep : Finset V → Finset V → Prop) (B : ℝ) (hB : 0 ≤ B)
    (hP0 : P 0 F)
    (hstep : ∀ k < t, ∀ Fk : Finset V, P k Fk →
      ∃ C : Finset (Finset V),
        (∀ Q ∈ C, Q ∈ maxQKFinset D Fk ∧ Q.Nonempty ∧ ValidStep Fk Q ∧
          P (k + 1) (Fk \ D.closedInOn Fk Q)) ∧ B ≤ (C.card : ℝ)) :
    ∃ ValidSeq : Finset (Fin t → Finset V),
      (∀ Q ∈ ValidSeq, IsMaxQKSeq D F t Q ∧
        (∀ k (hk : k ≤ t), P k (delStep D F Q k hk)) ∧
        (∀ i : Fin t, ValidStep (delStep D F Q i.1 (Nat.le_of_lt i.2)) (Q i))) ∧
      B ^ t ≤ (ValidSeq.card : ℝ) := by
  induction t with
  | zero =>
    refine ⟨Finset.univ, fun Q _ => ⟨fun i => Fin.elim0 i, fun k hk => ?_, fun i => Fin.elim0 i⟩, ?_⟩
    · have hk0 : k = 0 := by omega
      subst hk0; exact hP0
    · rw [Finset.card_univ, Fintype.card_unique]; norm_num
  | succ t ih =>
    obtain ⟨PrevSeq, hPrevSpec, hPrevCard⟩ := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    let extChoice : (Fin t → Finset V) → Finset (Finset V) := fun Q =>
      if h : Q ∈ PrevSeq then
        (hstep t (Nat.lt_succ_self t) (delStep D F Q t le_rfl) ((hPrevSpec Q h).2.1 t le_rfl)).choose
      else ∅
    have hext_spec : ∀ Q ∈ PrevSeq, ∀ R ∈ extChoice Q,
        R ∈ maxQKFinset D (delStep D F Q t le_rfl) ∧ R.Nonempty ∧
        ValidStep (delStep D F Q t le_rfl) R ∧
        P (t + 1) (delStep D F Q t le_rfl \ D.closedInOn (delStep D F Q t le_rfl) R) := by
      intro Q hQ R hR
      dsimp only [extChoice] at hR; simp only [hQ, ↓reduceDIte] at hR
      exact (hstep t (Nat.lt_succ_self t) (delStep D F Q t le_rfl)
        ((hPrevSpec Q hQ).2.1 t le_rfl)).choose_spec.1 R hR
    have hext_card : ∀ Q ∈ PrevSeq, B ≤ ((extChoice Q).card : ℝ) := by
      intro Q hQ
      dsimp only [extChoice]; simp only [hQ, ↓reduceDIte]
      exact (hstep t (Nat.lt_succ_self t) (delStep D F Q t le_rfl)
        ((hPrevSpec Q hQ).2.1 t le_rfl)).choose_spec.2
    have hdelStep_snoc : ∀ (Q : Fin t → Finset V) (R : Finset V) (k : ℕ) (hk : k ≤ t),
        delStep D F (Fin.snoc Q R) k (Nat.le_succ_of_le hk) = delStep D F Q k hk := by
      intro Q R k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        dsimp only [delStep]
        rw [ihk (Nat.le_of_succ_le hk)]
        have hsnoc : Fin.snoc (α := fun _ => Finset V) Q R ⟨k, Nat.lt_succ_of_lt hk⟩ = Q ⟨k, hk⟩ := by
          simpa using Fin.snoc_castSucc (α := fun _ => Finset V) R Q ⟨k, hk⟩
        rw [hsnoc]
    let pairSet := PrevSeq.sigma extChoice
    let mkSnoc : Sigma (fun _ : Fin t → Finset V => Finset V) → (Fin (t + 1) → Finset V) :=
      fun p => Fin.snoc p.1 p.2
    let ValidSeq := pairSet.image mkSnoc
    refine ⟨ValidSeq, ?_, ?_⟩
    · intro Q' hQ'
      rcases Finset.mem_image.mp hQ' with ⟨⟨Q, R⟩, hσ, rfl⟩
      rcases Finset.mem_sigma.mp hσ with ⟨hQprev, hRext⟩
      obtain ⟨hQseq, hQP, hQval⟩ := hPrevSpec Q hQprev
      obtain ⟨hRmax, hRne, hRval, hRP⟩ := hext_spec Q hQprev R hRext
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · dsimp only [mkSnoc]
          have hstep_eq : delStep D F (Fin.snoc Q R) (Fin.last t).1 (Nat.le_of_lt (Fin.last t).2) =
              delStep D F Q t le_rfl := hdelStep_snoc Q R t le_rfl
          rw [Fin.snoc_last, hstep_eq]
          exact ⟨mem_maxQKFinset.mp hRmax, hRne⟩
        · dsimp only [mkSnoc]
          have hstep_eq : delStep D F (Fin.snoc Q R) j.castSucc.1 (Nat.le_of_lt j.castSucc.2) =
              delStep D F Q j.1 (Nat.le_of_lt j.2) := hdelStep_snoc Q R j.1 (Nat.le_of_lt j.2)
          rw [Fin.snoc_castSucc, hstep_eq]
          exact hQseq j
      · intro k hk
        by_cases hkt : k ≤ t
        · dsimp only [mkSnoc]
          rw [hdelStep_snoc Q R k hkt]
          exact hQP k hkt
        · have hk_eq : k = t + 1 := by omega
          subst hk_eq
          dsimp only [mkSnoc, delStep]
          rw [hdelStep_snoc Q R t le_rfl]
          have : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) = Fin.last t := rfl
          rw [this, Fin.snoc_last]
          exact hRP
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · dsimp only [mkSnoc]
          have hstep_eq : delStep D F (Fin.snoc Q R) (Fin.last t).1 (Nat.le_of_lt (Fin.last t).2) =
              delStep D F Q t le_rfl := hdelStep_snoc Q R t le_rfl
          rw [Fin.snoc_last, hstep_eq]
          exact hRval
        · dsimp only [mkSnoc]
          have hstep_eq : delStep D F (Fin.snoc Q R) j.castSucc.1 (Nat.le_of_lt j.castSucc.2) =
              delStep D F Q j.1 (Nat.le_of_lt j.2) := hdelStep_snoc Q R j.1 (Nat.le_of_lt j.2)
          rw [Fin.snoc_castSucc, hstep_eq]
          exact hQval j
    · have hpair_eq : ValidSeq.card = pairSet.card := by
        refine Finset.card_image_of_injOn fun p₁ _ p₂ _ heq => ?_
        have h2 : p₁.2 = p₂.2 := by
          have := congr_fun heq (Fin.last t)
          simpa [mkSnoc] using this
        have h1 : p₁.1 = p₂.1 := by
          funext i
          have := congr_fun heq i.castSucc
          simpa [mkSnoc] using this
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        dsimp only at h1 h2
        subst h1; subst h2; rfl
      have hpair_card : (pairSet.card : ℝ) = ∑ Q ∈ PrevSeq, ((extChoice Q).card : ℝ) := by
        rw [Finset.card_sigma, Nat.cast_sum]
      calc B ^ (t + 1)
          = B ^ t * B := pow_succ B t
        _ ≤ (PrevSeq.card : ℝ) * B := mul_le_mul_of_nonneg_right hPrevCard hB
        _ = ∑ _Q ∈ PrevSeq, B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ Q ∈ PrevSeq, ((extChoice Q).card : ℝ) := Finset.sum_le_sum hext_card
        _ = (pairSet.card : ℝ) := hpair_card.symm
        _ = (ValidSeq.card : ℝ) := by rw [hpair_eq]

/-! ### Part 6.3: Two-Pass `M(H)` Reduction, Marked Efficiency (eq. 13), Low-Degree Clearing & Eq. (10) -/

/-- One pass of `M(F)` reduction (`Astra #116 §6.2` / Wang–Chen Lemma 4.1):
after at most `t` deletions of size `≤ r`, reach a residual `H` of `F` with `M(H)^t ≤ M(F) * 2^r`. -/
private lemma reduce_maxQK_pass (D : HoleRotation.Digraph V) (F : Finset V)
    {r t : ℕ} (ht : 1 ≤ t)
    (hr : ∀ Q, D.IsQuasiKernelOn F 2 Q → (D.closedInOn F Q).card ≤ r)
    (hF_big : t * r < F.card) :
    ∃ H : Finset V, IsResidualOf D F H ∧ F.card ≤ H.card + t * r ∧
      (maxQKFinset D H).card ^ t ≤ (maxQKFinset D F).card * 2 ^ r := by
  let Reach : Finset (Finset V) := F.powerset.filter (fun F' =>
    ∃ k < t, IsResidualOf D F F' ∧ F.card ≤ F'.card + k * r)
  have hF_mem : F ∈ Reach :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ⟨0, ht, IsResidualOf.refl, by simp⟩⟩
  obtain ⟨H, hH_mem, hH_min⟩ := Reach.exists_min_image (fun F' => (maxQKFinset D F').card) ⟨F, hF_mem⟩
  rcases Finset.mem_filter.mp hH_mem with ⟨_, kH, hkH_lt, hH_res, hH_card⟩
  have hH_le : F.card ≤ H.card + t * r := by
    have : kH * r ≤ t * r := Nat.mul_le_mul_right r hkH_lt.le
    omega
  let m : ℕ := (maxQKFinset D H).card
  let P : ℕ → Finset V → Prop := fun k Fk => IsResidualOf D F Fk ∧ F.card ≤ Fk.card + k * r
  have htree := seq_tree_card_ge D F t P (fun _ _ => True) (m : ℝ) (Nat.cast_nonneg m)
    ⟨IsResidualOf.refl, by simp⟩ ?_
  · obtain ⟨ValidSeq, hValidSpec, hValidCard⟩ := htree
    have hsub : ValidSeq ⊆ Finset.univ.filter (IsMaxQKSeq D F t) := by
      intro Q hQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hValidSpec Q hQ).1⟩
    have hupper : ValidSeq.card ≤ (maxQKFinset D F).card * 2 ^ r :=
      (Finset.card_le_card hsub).trans (maxQKSeq_card_le_two_pow D F r t hr)
    have hreal : (m : ℝ) ^ t ≤ ((maxQKFinset D F).card : ℝ) * (2 : ℝ) ^ r :=
      hValidCard.trans (by exact_mod_cast hupper)
    have hnat : m ^ t ≤ (maxQKFinset D F).card * 2 ^ r := by exact_mod_cast hreal
    exact ⟨H, hH_res, hH_le, hnat⟩
  · intro k hk Fk ⟨hFk_res, hFk_card⟩
    have hFk_reach : Fk ∈ Reach :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFk_res.subset, ⟨k, hk, hFk_res, hFk_card⟩⟩
    have hm_le : m ≤ (maxQKFinset D Fk).card := hH_min Fk hFk_reach
    have hFk_ne : Fk.Nonempty := by
      refine Finset.card_pos.mp ?_
      have : k * r ≤ t * r := Nat.mul_le_mul_right r hk.le
      omega
    refine ⟨maxQKFinset D Fk, fun Q hQ => ?_, by exact_mod_cast hm_le⟩
    have hQmax := mem_maxQKFinset.mp hQ
    have hQne : Q.Nonempty := qk_nonempty_of_nonempty hFk_ne hQmax.1
    obtain ⟨Qlift, hQlift, hQsub, _⟩ := qk_lift_residual D hFk_res hQmax.1
    have hBQ_le : (D.closedInOn Fk Q).card ≤ r :=
      (Finset.card_le_card (D.closedInOn_mono hFk_res.subset hQsub)).trans (hr Qlift hQlift)
    have hcard_sdiff : Fk.card = (Fk \ D.closedInOn Fk Q).card + (D.closedInOn Fk Q).card :=
      (Finset.card_sdiff_add_card_eq_card (D.closedInOn_subset Fk Q)).symm
    refine ⟨hQ, hQne, trivial, IsResidualOf.step hFk_res hQmax.1.1 hQmax.1.2.1, ?_⟩
    have : (k + 1) * r = k * r + r := by ring
    omega

/-- Two-pass `M(H)` reduction (`Astra #116 §6.2`): produces a residual `H` of order `≥ 3N/4`
with `Real.log (M(H)) ≤ 288 * r / x`. -/
private lemma exists_low_maxQK_residual (D : HoleRotation.Digraph V)
    {r : ℕ} (hr_pos : 1 ≤ r)
    (hr : ∀ Q, D.IsQuasiKernel 2 Q → (D.closedIn Q).card ≤ r)
    (hx16 : (16 : ℝ) ≤ (Fintype.card V : ℝ) / (r : ℝ)) :
    ∃ H : Finset V, IsResidualOf D Finset.univ H ∧
      3 * Fintype.card V ≤ 4 * H.card ∧
      Real.log ((maxQKFinset D H).card : ℝ) ≤
        288 * (r : ℝ) / ((Fintype.card V : ℝ) / (r : ℝ)) := by
  let N := Fintype.card V
  let x : ℝ := (N : ℝ) / (r : ℝ)
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hx_pos : (0 : ℝ) < x := by linarith
  have hN_eq : (N : ℝ) = x * (r : ℝ) := by dsimp only [x]; field_simp [hrr.ne']
  let t : ℕ := Nat.floor (x / 8)
  have ht_ge1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
    intro ht0
    have hlt : x / 8 < (t : ℝ) + 1 := Nat.lt_floor_add_one (x / 8)
    rw [ht0] at hlt
    norm_num at hlt; linarith)
  have ht_ge : x / 16 ≤ (t : ℝ) := by
    have hlt : x / 8 - 1 < (t : ℝ) := Nat.sub_one_lt_floor (x / 8)
    linarith
  have ht_le : (t : ℝ) ≤ x / 8 := Nat.floor_le (by positivity)
  have htr_le : 8 * (t * r) ≤ N := by
    have h1 : (8 * (t * r : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      rw [hN_eq]
      nlinarith
    exact_mod_cast h1
  have hN_pos : 0 < N := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    have : (16 : ℝ) ≤ (N : ℝ) := by rw [hN_eq]; nlinarith
    exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have htr_lt_N : t * r < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; change t * r < N; omega
  have hr_univ : ∀ Q, D.IsQuasiKernelOn Finset.univ 2 Q → (D.closedInOn Finset.univ Q).card ≤ r :=
    fun Q hQ => hr Q hQ
  obtain ⟨H₁, hH₁_res, hH₁_card, hH₁_M⟩ := reduce_maxQK_pass D Finset.univ ht_ge1 hr_univ htr_lt_N
  rw [Finset.card_univ] at hH₁_card
  have hM_univ : (maxQKFinset D Finset.univ).card ≤ 2 ^ N := by
    calc (maxQKFinset D Finset.univ).card
        ≤ (Finset.univ : Finset V).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ N := by rw [Finset.card_powerset, Finset.card_univ]
  have hr_H₁ : ∀ Q, D.IsQuasiKernelOn H₁ 2 Q → (D.closedInOn H₁ Q).card ≤ r := by
    intro Q hQ
    obtain ⟨Qlift, hQlift, hQsub, _⟩ := qk_lift_residual D hH₁_res hQ
    exact (Finset.card_le_card (D.closedInOn_mono hH₁_res.subset hQsub)).trans (hr Qlift hQlift)
  have htr_lt_H₁ : t * r < H₁.card := by omega
  obtain ⟨H, hH_res₁, hH_card₁, hH_M⟩ := reduce_maxQK_pass D H₁ ht_ge1 hr_H₁ htr_lt_H₁
  have hH_res : IsResidualOf D Finset.univ H := hH₁_res.trans hH_res₁
  have hH_34 : 3 * N ≤ 4 * H.card := by omega
  have hMH_pow : (maxQKFinset D H).card ^ (t * t) ≤ 2 ^ (N + r + r * t) := by
    calc (maxQKFinset D H).card ^ (t * t)
        = ((maxQKFinset D H).card ^ t) ^ t := by rw [pow_mul]
      _ ≤ ((maxQKFinset D H₁).card * 2 ^ r) ^ t := Nat.pow_le_pow_left hH_M t
      _ = (maxQKFinset D H₁).card ^ t * (2 ^ r) ^ t := mul_pow _ _ _
      _ ≤ ((maxQKFinset D Finset.univ).card * 2 ^ r) * 2 ^ (r * t) := by
          rw [← pow_mul]
          exact Nat.mul_le_mul_right _ hH₁_M
      _ ≤ (2 ^ N * 2 ^ r) * 2 ^ (r * t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM_univ)
      _ = 2 ^ (N + r + r * t) := by rw [← pow_add, ← pow_add]
  have hMH_pos : (0 : ℝ) < ((maxQKFinset D H).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (maxQKFinset_nonempty D H)
  have hlog_ineq : ((t * t : ℕ) : ℝ) * Real.log ((maxQKFinset D H).card : ℝ) ≤
      ((N + r + r * t : ℕ) : ℝ) * Real.log 2 := by
    have hpow_r : ((maxQKFinset D H).card : ℝ) ^ (t * t) ≤ (2 : ℝ) ^ (N + r + r * t) := by
      exact_mod_cast hMH_pow
    have hlog := Real.log_le_log (pow_pos hMH_pos _) hpow_r
    rw [Real.log_pow, Real.log_pow] at hlog
    exact hlog
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hnum_le : ((N + r + r * t : ℕ) : ℝ) ≤ (288 * (r : ℝ) / x) * ((t * t : ℕ) : ℝ) := by
    push_cast
    rw [hN_eq]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    have h1 : x * (r : ℝ) ≤ (256 * (r : ℝ) / x) * ((t : ℝ) * (t : ℝ)) := by
      have ht2 : x ^ 2 / 256 ≤ (t : ℝ) * (t : ℝ) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left ht2 (show (0 : ℝ) ≤ 256 * (r : ℝ) / x by positivity)
      have heq : (256 * (r : ℝ) / x) * (x ^ 2 / 256) = x * (r : ℝ) := by
        field_simp [hx_pos.ne']
      linarith
    have h2 : (r : ℝ) ≤ (16 * (r : ℝ) / x) * ((t : ℝ) * (t : ℝ)) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge1
      have hxt : x / 16 ≤ (t : ℝ) * (t : ℝ) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hxt (show (0 : ℝ) ≤ 16 * (r : ℝ) / x by positivity)
      have heq : (16 * (r : ℝ) / x) * (x / 16) = (r : ℝ) := by field_simp [hx_pos.ne']
      linarith
    have h3 : (r : ℝ) * (t : ℝ) ≤ (16 * (r : ℝ) / x) * ((t : ℝ) * (t : ℝ)) := by
      have hxt : (x / 16) * (t : ℝ) ≤ (t : ℝ) * (t : ℝ) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hxt (show (0 : ℝ) ≤ 16 * (r : ℝ) / x by positivity)
      have heq : (16 * (r : ℝ) / x) * ((x / 16) * (t : ℝ)) = (r : ℝ) * (t : ℝ) := by
        field_simp [hx_pos.ne']
      linarith
    have hsum_eq : 256 * (r : ℝ) / x * ((t : ℝ) * (t : ℝ)) +
        16 * (r : ℝ) / x * ((t : ℝ) * (t : ℝ)) +
        16 * (r : ℝ) / x * ((t : ℝ) * (t : ℝ)) =
        288 * (r : ℝ) / x * ((t : ℝ) * (t : ℝ)) := by ring
    linarith
  have htt_pos : (0 : ℝ) < ((t * t : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ht_ge1 ht_ge1
  have hlog_final : Real.log ((maxQKFinset D H).card : ℝ) ≤ 288 * (r : ℝ) / x := by
    have h1 : ((t * t : ℕ) : ℝ) * Real.log ((maxQKFinset D H).card : ℝ) ≤
        ((N + r + r * t : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog2_le1 (show (0 : ℝ) ≤ ((N + r + r * t : ℕ) : ℝ) by positivity)
      linarith
    have h2 : ((t * t : ℕ) : ℝ) * Real.log ((maxQKFinset D H).card : ℝ) ≤
        ((t * t : ℕ) : ℝ) * (288 * (r : ℝ) / x) := by linarith
    exact le_of_mul_le_mul_left h2 htt_pos
  exact ⟨H, hH_res, hH_34, hlog_final⟩

/-- Explicit efficiency multiplier `Φ_eff(x, s')` in Astra #116 eq. (13). -/
noncomputable def phiEff (x : ℝ) (s' : ℕ) : ℝ :=
  10368 * (1 + (s' : ℝ) ^ ((3 : ℝ) / 7) + Real.sqrt ((s' : ℝ) / x))

/-- Pure real-algebraic core of Astra #116 eq. (13), factored out for fast elaboration. -/
private lemma marked_efficiency_algebra {r s' uz : ℕ} {x z M : ℝ}
    (hr : 1 ≤ r) (hs' : 1 ≤ s') (huz : 1 ≤ uz) (hx : 1 ≤ x) (hz : 32 ≤ z) (hM : 0 < M)
    (hMF : Real.log M ≤ 288 * (r : ℝ) / x)
    (huz_ge : (r : ℝ) * z ^ 2 / (16384 * (s' : ℝ)) ≤ (uz : ℝ))
    (hcmp : (z / 16) ^ uz ≤ M * (6 * max 1 ((r : ℝ) / (uz : ℝ))) ^ (3 * uz)) :
    z ≤ phiEff x s' := by
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs'r : (0 : ℝ) < (s' : ℝ) := by exact_mod_cast hs'
  have hx_pos : (0 : ℝ) < x := by linarith
  have huz_rpos : (0 : ℝ) < (uz : ℝ) := by exact_mod_cast huz
  have hphi_ge : ∀ c₁ c₂ c₃ : ℝ, c₁ ≤ 10368 → c₂ ≤ 10368 → c₃ ≤ 10368 →
      (z ≤ c₁ ∨ z ≤ c₂ * (s' : ℝ) ^ ((3 : ℝ) / 7) ∨ z ≤ c₃ * Real.sqrt ((s' : ℝ) / x)) →
      z ≤ phiEff x s' := by
    intro c₁ c₂ c₃ h1 h2 h3 hdisj
    have hp1 : 0 ≤ (s' : ℝ) ^ ((3 : ℝ) / 7) := Real.rpow_nonneg hs'r.le _
    have hp2 : 0 ≤ Real.sqrt ((s' : ℝ) / x) := Real.sqrt_nonneg _
    unfold phiEff
    rcases hdisj with hz' | hz' | hz' <;> nlinarith
  by_cases hMbig : (uz : ℝ) ≤ Real.log M
  · have h1 : (r : ℝ) * z ^ 2 / (16384 * (s' : ℝ)) ≤ 288 * (r : ℝ) / x :=
      huz_ge.trans (hMbig.trans hMF)
    have h2 : z ^ 2 ≤ (2200 : ℝ) ^ 2 * ((s' : ℝ) / x) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 16384 * (s' : ℝ) / (r : ℝ) by positivity)
      have hl : ((r : ℝ) * z ^ 2 / (16384 * (s' : ℝ))) * (16384 * (s' : ℝ) / (r : ℝ)) = z ^ 2 := by
        field_simp [hrr.ne', hs'r.ne']
      have hr' : (288 * (r : ℝ) / x) * (16384 * (s' : ℝ) / (r : ℝ)) =
          4718592 * ((s' : ℝ) / x) := by
        field_simp [hrr.ne', hx_pos.ne']; ring
      rw [hl, hr'] at hmul
      nlinarith [show (0 : ℝ) ≤ (s' : ℝ) / x by positivity]
    have h3 : z ≤ 2200 * Real.sqrt ((s' : ℝ) / x) := by
      have hsq : z ^ 2 ≤ (2200 * Real.sqrt ((s' : ℝ) / x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact h2
      nlinarith [Real.sqrt_nonneg ((s' : ℝ) / x)]
    exact hphi_ge 0 0 2200 (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr h3))
  · push Not at hMbig
    have hMF_le : M ≤ (3 : ℝ) ^ uz := by
      calc M = Real.exp (Real.log M) := (Real.exp_log hM).symm
        _ ≤ Real.exp (uz : ℝ) := Real.exp_le_exp.mpr hMbig.le
        _ = (Real.exp 1) ^ uz := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (3 : ℝ) ^ uz := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three uz
    let Rstar : ℝ := max 1 ((r : ℝ) / (uz : ℝ))
    have hpow_le : (z / 16) ^ uz ≤ (648 * Rstar ^ 3) ^ uz := by
      calc (z / 16) ^ uz
          ≤ M * (6 * Rstar) ^ (3 * uz) := hcmp
        _ ≤ (3 : ℝ) ^ uz * (6 * Rstar) ^ (3 * uz) :=
            mul_le_mul_of_nonneg_right hMF_le (by positivity)
        _ = (3 : ℝ) ^ uz * ((6 * Rstar) ^ 3) ^ uz := by rw [pow_mul]
        _ = (3 * (6 * Rstar) ^ 3) ^ uz := (mul_pow _ _ _).symm
        _ = (648 * Rstar ^ 3) ^ uz := by congr 1; ring
    have hroot : z / 16 ≤ 648 * Rstar ^ 3 :=
      le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le
    have hz_le : z ≤ 10368 * Rstar ^ 3 := by linarith
    by_cases hru : (r : ℝ) / (uz : ℝ) ≤ 1
    · have hR1 : Rstar = 1 := max_eq_left hru
      rw [hR1] at hz_le; norm_num at hz_le
      exact hphi_ge 10368 0 0 le_rfl (by norm_num) (by norm_num) (Or.inl hz_le)
    · push Not at hru
      have hR_eq : Rstar = (r : ℝ) / (uz : ℝ) := max_eq_right hru.le
      have hru_le : (r : ℝ) / (uz : ℝ) ≤ 16384 * (s' : ℝ) / z ^ 2 := by
        rw [div_le_div_iff₀ huz_rpos (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right huz_ge (show (0 : ℝ) ≤ 16384 * (s' : ℝ) by positivity)
        have hl : ((r : ℝ) * z ^ 2 / (16384 * (s' : ℝ))) * (16384 * (s' : ℝ)) = (r : ℝ) * z ^ 2 := by
          field_simp [hs'r.ne']
        rw [hl] at hmul; linarith
      have hz7 : z ^ 7 ≤ (256 * (s' : ℝ) ^ ((3 : ℝ) / 7)) ^ 7 := by
        have h1 : z ≤ 10368 * (16384 * (s' : ℝ) / z ^ 2) ^ 3 := by
          rw [hR_eq] at hz_le
          exact hz_le.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hru_le 3) (by norm_num))
        have hz6_pos : (0 : ℝ) < z ^ 6 := by positivity
        have h2 := mul_le_mul_of_nonneg_right h1 hz6_pos.le
        have hl : z * z ^ 6 = z ^ 7 := by ring
        have hr' : 10368 * (16384 * (s' : ℝ) / z ^ 2) ^ 3 * z ^ 6 =
            (10368 * 16384 ^ 3) * (s' : ℝ) ^ 3 := by
          have hz0 : z ≠ 0 := by linarith
          field_simp [hz0]
        rw [hl, hr'] at h2
        have hpow7 : (256 * (s' : ℝ) ^ ((3 : ℝ) / 7)) ^ 7 = 256 ^ 7 * (s' : ℝ) ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast ((s' : ℝ) ^ ((3 : ℝ) / 7)) 7,
            ← Real.rpow_mul hs'r.le]
          norm_num
        rw [hpow7]
        have hc : (10368 * 16384 ^ 3 : ℝ) ≤ 256 ^ 7 := by norm_num
        have hs3 : 0 ≤ (s' : ℝ) ^ 3 := by positivity
        nlinarith
      have hz_s : z ≤ 256 * (s' : ℝ) ^ ((3 : ℝ) / 7) :=
        le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hz7
      exact hphi_ge 0 256 0 (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl hz_s))

/-- **Marked Efficiency Lemma (`Astra #116 §6.2`, eq. (13)):**
In any residual `F` with `log M(F) ≤ 288 * r / x`, for any nonempty marked set `W ⊆ F`
whose closed in-neighborhoods in `F` have size `≤ s'`, there is an independent deletion `I ⊆ F`
(either a marked singleton or a maximal QK) deleting `Δ ≥ 1` marks at vertex cost
`|B_F(I)| ≤ r * phiEff x s' * (Δ / |W|)`. -/
private lemma marked_efficiency_bound (D : HoleRotation.Digraph V) (F W : Finset V)
    {r s' : ℕ} {x : ℝ} (hr : 1 ≤ r) (hs' : 1 ≤ s') (hx : 1 ≤ x)
    (hrF : ∀ Q, D.IsQuasiKernelOn F 2 Q → (D.closedInOn F Q).card ≤ r)
    (hMF : Real.log ((maxQKFinset D F).card : ℝ) ≤ 288 * (r : ℝ) / x)
    (hWF : W ⊆ F) (hWne : W.Nonempty)
    (hWdeg : ∀ v ∈ W, (D.closedInOn F {v}).card ≤ s') :
    ∃ I : Finset V, I ⊆ F ∧ D.IsIndep I ∧ (W ∩ D.closedInOn F I).Nonempty ∧
      ((D.closedInOn F I).card : ℝ) ≤
        (r : ℝ) * phiEff x s' * (((W ∩ D.closedInOn F I).card : ℝ) / (W.card : ℝ)) := by
  have hFne : F.Nonempty := hWne.mono hWF
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs'r : (0 : ℝ) < (s' : ℝ) := by exact_mod_cast hs'
  have hw_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hWne
  let Allowed : Finset (Finset V) := W.image (fun v => ({v} : Finset V)) ∪ maxQKFinset D F
  have hAllowed_ne : Allowed.Nonempty := by
    rcases hWne with ⟨v, hv⟩
    exact ⟨{v}, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)⟩
  have hAllowed_spec : ∀ I ∈ Allowed, I ⊆ F ∧ D.IsIndep I ∧ (D.closedInOn F I).Nonempty := by
    intro I hI
    rcases Finset.mem_union.mp hI with hsing | hqk
    · rcases Finset.mem_image.mp hsing with ⟨v, hvW, rfl⟩
      refine ⟨Finset.singleton_subset_iff.mpr (hWF hvW), ?_, ⟨v, D.mem_closedInOn.mpr ⟨hWF hvW, Or.inl (Finset.mem_singleton_self v)⟩⟩⟩
      intro u hu w hw hadj
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw] at hadj
      exact D.loopless _ hadj
    · have hQ := mem_maxQKFinset.mp hqk
      have hQne := qk_nonempty_of_nonempty hFne hQ.1
      rcases hQne with ⟨q, hq⟩
      exact ⟨hQ.1.1, hQ.1.2.1, ⟨q, D.mem_closedInOn.mpr ⟨hQ.1.1 hq, Or.inl hq⟩⟩⟩
  let eff : Finset V → ℝ := fun I =>
    ((W ∩ D.closedInOn F I).card : ℝ) / ((D.closedInOn F I).card : ℝ)
  obtain ⟨Istar, hIstar_mem, hIstar_max⟩ := Allowed.exists_max_image eff hAllowed_ne
  obtain ⟨hIstar_F, hIstar_ind, hIstar_Bne⟩ := hAllowed_spec Istar hIstar_mem
  let η : ℝ := eff Istar
  have hη_ge : 1 / (s' : ℝ) ≤ η := by
    rcases hWne with ⟨v, hvW⟩
    have hv_mem : ({v} : Finset V) ∈ Allowed :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvW, rfl⟩)
    have h1 : eff {v} ≤ η := hIstar_max {v} hv_mem
    have hnum : (1 : ℝ) ≤ ((W ∩ D.closedInOn F {v}).card : ℝ) := by
      have hv_in : v ∈ W ∩ D.closedInOn F {v} :=
        Finset.mem_inter.mpr ⟨hvW, D.mem_closedInOn.mpr ⟨hWF hvW, Or.inl (Finset.mem_singleton_self v)⟩⟩
      exact_mod_cast Finset.one_le_card.mpr ⟨v, hv_in⟩
    have hB_pos : (0 : ℝ) < ((D.closedInOn F {v}).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨v, D.mem_closedInOn.mpr ⟨hWF hvW, Or.inl (Finset.mem_singleton_self v)⟩⟩
    have hden : ((D.closedInOn F {v}).card : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hWdeg v hvW
    have h2 : 1 / (s' : ℝ) ≤ eff {v} := by
      dsimp only [eff]
      calc 1 / (s' : ℝ) ≤ 1 / ((D.closedInOn F {v}).card : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hB_pos hden
        _ ≤ ((W ∩ D.closedInOn F {v}).card : ℝ) / ((D.closedInOn F {v}).card : ℝ) :=
            div_le_div_of_nonneg_right hnum hB_pos.le
    linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_ge
  have hIstar_Bpos : (0 : ℝ) < ((D.closedInOn F Istar).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hIstar_Bne
  have hIstar_Δne : (W ∩ D.closedInOn F Istar).Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < ((W ∩ D.closedInOn F Istar).card : ℝ) := by
      have heq : ((W ∩ D.closedInOn F Istar).card : ℝ) = η * ((D.closedInOn F Istar).card : ℝ) := by
        dsimp only [η, eff]; field_simp [hIstar_Bpos.ne']
      nlinarith
    exact_mod_cast this
  let a : ℝ := (s' : ℝ) * η
  let b : ℝ := (r : ℝ) * η
  have ha_ge1 : 1 ≤ a := by
    dsimp only [a]
    have h := mul_le_mul_of_nonneg_left hη_ge hs'r.le
    rw [mul_one_div_cancel hs'r.ne'] at h
    exact h
  have hb_pos : 0 < b := mul_pos hrr hη_pos
  let z : ℝ := (W.card : ℝ) / b
  have hz_le_phi : z ≤ phiEff x s' := by
    by_cases hz32 : z < 32
    · unfold phiEff
      have hp1 : 0 ≤ (s' : ℝ) ^ ((3 : ℝ) / 7) := Real.rpow_nonneg hs'r.le _
      have hp2 : 0 ≤ Real.sqrt ((s' : ℝ) / x) := Real.sqrt_nonneg _
      nlinarith
    · push Not at hz32
      let tz : ℕ := Nat.floor (z / 8)
      have htz_ge1 : 1 ≤ tz := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hlt : z / 8 < (tz : ℝ) + 1 := Nat.lt_floor_add_one (z / 8)
        rw [h0] at hlt; norm_num at hlt; linarith)
      have htz_ge : z / 16 ≤ (tz : ℝ) := by
        have hlt : z / 8 - 1 < (tz : ℝ) := Nat.sub_one_lt_floor (z / 8)
        linarith
      have htz_le : (tz : ℝ) ≤ z / 8 := Nat.floor_le (by positivity)
      let jz : ℕ := max 1 (Nat.floor ((W.card : ℝ) / (512 * a)))
      have hjz_ge1 : 1 ≤ jz := le_max_left _ _
      have hjz_or : jz = 1 ∨ (jz : ℝ) ≤ (W.card : ℝ) / (512 * a) := by
        by_cases h1 : Nat.floor ((W.card : ℝ) / (512 * a)) ≤ 1
        · left; dsimp only [jz]; omega
        · right
          have hmax : jz = Nat.floor ((W.card : ℝ) / (512 * a)) := by dsimp only [jz]; omega
          rw [hmax]
          exact Nat.floor_le (by positivity)
      let uz : ℕ := tz * jz
      have huz_ge1 : 1 ≤ uz := Nat.mul_pos htz_ge1 hjz_ge1
      have harcs_W : (∑ v ∈ W, D.inDegOn W v : ℝ) ≤ (W.card : ℝ) * a := by
        calc (∑ v ∈ W, D.inDegOn W v : ℝ)
            = ∑ v ∈ W, (D.inDegOn W v : ℝ) := rfl
          _ ≤ ∑ _v ∈ W, a := by
              refine Finset.sum_le_sum fun v hvW => ?_
              have hsub : D.inNbrsOn W v ⊆ W ∩ D.closedInOn F {v} := by
                intro u hu
                rcases D.mem_inNbrsOn.mp hu with ⟨huW, huv⟩
                exact Finset.mem_inter.mpr
                  ⟨huW, D.mem_closedInOn.mpr ⟨hWF huW, Or.inr ⟨v, Finset.mem_singleton_self v, huv⟩⟩⟩
              have hv_mem : ({v} : Finset V) ∈ Allowed :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvW, rfl⟩)
              have hleη : eff {v} ≤ η := hIstar_max {v} hv_mem
              have hBv_pos : (0 : ℝ) < ((D.closedInOn F {v}).card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr
                  ⟨v, D.mem_closedInOn.mpr ⟨hWF hvW, Or.inl (Finset.mem_singleton_self v)⟩⟩
              have hnum_le : ((W ∩ D.closedInOn F {v}).card : ℝ) ≤ η * ((D.closedInOn F {v}).card : ℝ) := by
                dsimp only [eff] at hleη
                exact (div_le_iff₀ hBv_pos).mp hleη
              have hdeg_le : (D.inDegOn W v : ℝ) ≤ ((W ∩ D.closedInOn F {v}).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
              have hBv_le : ((D.closedInOn F {v}).card : ℝ) ≤ (s' : ℝ) := by
                exact_mod_cast hWdeg v hvW
              dsimp only [a]
              nlinarith
          _ = (W.card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmark_res : ∀ Fk : Finset V, IsResidualOf D F Fk →
          ∀ Q ∈ maxQKFinset D Fk, ((W ∩ D.closedInOn Fk Q).card : ℝ) ≤ b := by
        intro Fk hFk_res Q hQ
        obtain ⟨Qlift, hQlift, hQsub, _⟩ := qk_lift_residual D hFk_res (mem_maxQKFinset.mp hQ).1
        obtain ⟨Qmax, hQmax, hQlift_sub⟩ := exists_maxQK_supset D hQlift
        have hQmax_mem : Qmax ∈ Allowed := Finset.mem_union_right _ (mem_maxQKFinset.mpr hQmax)
        have hleη : eff Qmax ≤ η := hIstar_max Qmax hQmax_mem
        have hBQmax_pos : (0 : ℝ) < ((D.closedInOn F Qmax).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (hAllowed_spec Qmax hQmax_mem).2.2
        have hnum_le : ((W ∩ D.closedInOn F Qmax).card : ℝ) ≤ η * ((D.closedInOn F Qmax).card : ℝ) := by
          dsimp only [eff] at hleη
          exact (div_le_iff₀ hBQmax_pos).mp hleη
        have hsub : W ∩ D.closedInOn Fk Q ⊆ W ∩ D.closedInOn F Qmax :=
          Finset.inter_subset_inter_left (D.closedInOn_mono hFk_res.subset (hQsub.trans hQlift_sub))
        have h1 : ((W ∩ D.closedInOn Fk Q).card : ℝ) ≤ ((W ∩ D.closedInOn F Qmax).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have h2 : ((D.closedInOn F Qmax).card : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hrF Qmax hQmax.1
        dsimp only [b]; nlinarith
      let P : ℕ → Finset V → Prop := fun k Fk =>
        IsResidualOf D F Fk ∧ (W.card : ℝ) - (k : ℝ) * b ≤ ((W ∩ Fk).card : ℝ)
      let ValidStep : Finset V → Finset V → Prop := fun Fk Q =>
        ∃ T : Finset V, T.card ≤ jz ∧ T ⊆ Q ∧ Q = canonQK D Fk T
      have hP0 : P 0 F := ⟨IsResidualOf.refl, by rw [Finset.inter_eq_left.mpr hWF]; simp⟩
      have htree := seq_tree_card_ge D F tz P ValidStep ((z / 16) ^ jz) (by positivity) hP0 ?_
      · obtain ⟨ValidSeq, hValidSpec, hValidCard⟩ := htree
        have hper := periodic_records_bound D F htz_ge1 hjz_ge1 hrF ValidSeq (fun Q hQ => by
          obtain ⟨hQseq, _, hQval⟩ := hValidSpec Q hQ
          refine ⟨hQseq, ?_⟩
          choose T hT using hQval
          exact ⟨T, hT⟩)
        have hlow : (z / 16) ^ uz ≤ (ValidSeq.card : ℝ) := by
          dsimp only [uz]; rw [mul_comm, pow_mul]; exact hValidCard
        have hcmp : (z / 16) ^ uz ≤ ((maxQKFinset D F).card : ℝ) *
            (6 * max 1 ((r : ℝ) / (uz : ℝ))) ^ (3 * uz) := hlow.trans hper
        have huz_ge : (r : ℝ) * z ^ 2 / (16384 * (s' : ℝ)) ≤ (uz : ℝ) := by
          have hjz_ge : (W.card : ℝ) / (1024 * a) ≤ (jz : ℝ) := by
            have := half_le_max_one_floor ((W.card : ℝ) / (512 * a))
            have heq : (W.card : ℝ) / (512 * a) / 2 = (W.card : ℝ) / (1024 * a) := by ring
            rw [heq] at this
            exact this
          have hwa : (W.card : ℝ) / (1024 * a) = z * (r : ℝ) / (1024 * (s' : ℝ)) := by
            dsimp only [z, a, b]
            field_simp [hη_pos.ne', hrr.ne', hs'r.ne']
          rw [hwa] at hjz_ge
          have hmul : (z / 16) * (z * (r : ℝ) / (1024 * (s' : ℝ))) ≤ (tz : ℝ) * (jz : ℝ) :=
            mul_le_mul htz_ge hjz_ge (by positivity) (by positivity)
          have heq : (z / 16) * (z * (r : ℝ) / (1024 * (s' : ℝ))) =
              (r : ℝ) * z ^ 2 / (16384 * (s' : ℝ)) := by ring
          have huz_eq : (uz : ℝ) = (tz : ℝ) * (jz : ℝ) := by exact_mod_cast rfl
          linarith
        have hMpos : (0 : ℝ) < ((maxQKFinset D F).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (maxQKFinset_nonempty D F)
        exact marked_efficiency_algebra hr hs' huz_ge1 hx hz32 hMpos hMF huz_ge hcmp
      · intro k hk Fk ⟨hFk_res, hFk_marks⟩
        have hWG : (W.card : ℝ) / 4 ≤ ((W ∩ Fk).card : ℝ) := by
          have hk_le : (k : ℝ) ≤ z / 8 := le_trans (by exact_mod_cast hk.le) htz_le
          have hkb : (k : ℝ) * b ≤ (W.card : ℝ) / 8 := by
            calc (k : ℝ) * b ≤ (z / 8) * b := mul_le_mul_of_nonneg_right hk_le hb_pos.le
              _ = (W.card : ℝ) / 8 := by dsimp only [z]; field_simp [hb_pos.ne']
          linarith
        have hFk_ne : Fk.Nonempty := by
          have hpos : (0 : ℝ) < ((W ∩ Fk).card : ℝ) := by linarith
          have hne : (W ∩ Fk).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
          exact hne.mono Finset.inter_subset_right
        have harcs_Fk : (∑ v ∈ W ∩ Fk, D.inDegOn (W ∩ Fk) v : ℝ) ≤ (W.card : ℝ) * a := by
          have hnat : ∑ v ∈ W ∩ Fk, D.inDegOn (W ∩ Fk) v ≤ ∑ v ∈ W, D.inDegOn W v := by
            calc ∑ v ∈ W ∩ Fk, D.inDegOn (W ∩ Fk) v
                ≤ ∑ v ∈ W ∩ Fk, D.inDegOn W v :=
                    Finset.sum_le_sum fun v _ => D.inDegOn_mono Finset.inter_subset_left v
              _ ≤ ∑ v ∈ W, D.inDegOn W v :=
                    Finset.sum_le_sum_of_subset Finset.inter_subset_left
          exact (by exact_mod_cast hnat : (∑ v ∈ W ∩ Fk, D.inDegOn (W ∩ Fk) v : ℝ) ≤
            (∑ v ∈ W, D.inDegOn W v : ℝ)).trans harcs_W
        have hcc := counting_choices_lemma D (IsResidualOf.refl : IsResidualOf D Fk Fk) hWne
          ha_ge1 hb_pos hjz_ge1 hWG harcs_Fk (hmark_res Fk hFk_res) hjz_or
        have hzb : (W.card : ℝ) / (16 * b) = z / 16 := by dsimp only [z]; ring
        rw [hzb] at hcc
        refine ⟨(maxQKFinset D Fk).filter (fun Q =>
            ∃ T : Finset V, T ⊆ Fk ∧ T.card ≤ jz ∧ T ⊆ Q ∧ Q = canonQK D Fk T), ?_, hcc⟩
        intro Q hQ
        rcases Finset.mem_filter.mp hQ with ⟨hQmax, T, _, hTcard, hTQ, hQcan⟩
        have hQm := mem_maxQKFinset.mp hQmax
        refine ⟨hQmax, qk_nonempty_of_nonempty hFk_ne hQm.1,
          ⟨T, hTcard, hTQ, hQcan⟩, IsResidualOf.step hFk_res hQm.1.1 hQm.1.2.1, ?_⟩
        have hdel : ((W ∩ D.closedInOn Fk Q).card : ℝ) ≤ b := hmark_res Fk hFk_res Q hQmax
        have hsplit : (W ∩ (Fk \ D.closedInOn Fk Q)).card + (W ∩ D.closedInOn Fk Q).card =
            (W ∩ Fk).card := by
          have hd : Disjoint (W ∩ (Fk \ D.closedInOn Fk Q)) (W ∩ D.closedInOn Fk Q) :=
            Finset.disjoint_left.mpr fun v h1 h2 =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext v
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro (⟨hW, hF, _⟩ | ⟨hW, hB⟩)
            · exact ⟨hW, hF⟩
            · exact ⟨hW, D.closedInOn_subset Fk Q hB⟩
          · rintro ⟨hW, hF⟩
            by_cases hB : v ∈ D.closedInOn Fk Q
            · exact Or.inr ⟨hW, hB⟩
            · exact Or.inl ⟨hW, hF, hB⟩
        have hsplit_r : ((W ∩ (Fk \ D.closedInOn Fk Q)).card : ℝ) +
            ((W ∩ D.closedInOn Fk Q).card : ℝ) = ((W ∩ Fk).card : ℝ) := by exact_mod_cast hsplit
        rw [Nat.cast_add, Nat.cast_one]
        linarith
  refine ⟨Istar, hIstar_F, hIstar_ind, hIstar_Δne, ?_⟩
  have heq : ((W ∩ D.closedInOn F Istar).card : ℝ) = η * ((D.closedInOn F Istar).card : ℝ) := by
    dsimp only [η, eff]; field_simp [hIstar_Bpos.ne']
  have h1 : (W.card : ℝ) ≤ phiEff x s' * b := (div_le_iff₀ hb_pos).mp hz_le_phi
  have h2 : (W.card : ℝ) * ((D.closedInOn F Istar).card : ℝ) ≤
      (r : ℝ) * phiEff x s' * ((W ∩ D.closedInOn F Istar).card : ℝ) := by
    rw [heq]; dsimp only [b] at h1; nlinarith
  have h3 := (le_div_iff₀ hw_pos).mpr (by linarith :
    ((D.closedInOn F Istar).card : ℝ) * (W.card : ℝ) ≤
      (r : ℝ) * phiEff x s' * ((W ∩ D.closedInOn F Istar).card : ℝ))
  have h4 : (r : ℝ) * phiEff x s' * ((W ∩ D.closedInOn F Istar).card : ℝ) / (W.card : ℝ) =
      (r : ℝ) * phiEff x s' * (((W ∩ D.closedInOn F Istar).card : ℝ) / (W.card : ℝ)) := by ring
  linarith

/-- Low-degree clearing (`Astra #116 §6.2`): clears all vertices of `F` with `D.inDegOn F v ≤ s`
at total deleted-vertex cost `≤ r * phiEff x (s + 1) * (1 + 2 * log (s + 1)) + N / (s + 1)`. -/
private lemma clear_low_deg_marks (D : HoleRotation.Digraph V) (F : Finset V)
    {r s : ℕ} {x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x)
    (hrF : ∀ Q, D.IsQuasiKernelOn F 2 Q → (D.closedInOn F Q).card ≤ r)
    (hMF : Real.log ((maxQKFinset D F).card : ℝ) ≤ 288 * (r : ℝ) / x) :
    let s' := s + 1
    ∃ G : Finset V, IsResidualOf D F G ∧
      (∀ v ∈ G, s < D.inDegOn F v) ∧
      ((F \ G).card : ℝ) ≤
        (r : ℝ) * phiEff x s' * (1 + 2 * Real.log (s' : ℝ)) +
          (Fintype.card V : ℝ) / (s' : ℝ) := by
  intro s'
  have hs'_ge1 : 1 ≤ s' := Nat.succ_le_succ (Nat.zero_le s)
  have hs'_rpos : (0 : ℝ) < (s' : ℝ) := by exact_mod_cast hs'_ge1
  let N := Fintype.card V
  let Winit : Finset V := F.filter (fun v => D.inDegOn F v ≤ s)
  have hWinit_deg : ∀ v ∈ Winit, (D.closedInOn F {v}).card ≤ s' := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvF, hdeg⟩
    have hcard : (D.closedInOn F {v}).card = 1 + D.inDegOn F v := by
      have hun : D.closedInOn F {v} = insert v (D.inNbrsOn F v) := by
        ext u
        simp only [D.mem_closedInOn, Finset.mem_singleton, Finset.mem_insert, D.mem_inNbrsOn]
        constructor
        · rintro ⟨huF, rfl | ⟨w, rfl, huw⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huF, huw⟩
        · rintro (rfl | ⟨huF, huv⟩)
          · exact ⟨hvF, Or.inl rfl⟩
          · exact ⟨huF, Or.inr ⟨v, rfl, huv⟩⟩
      have hv_not : v ∉ D.inNbrsOn F v := fun h => D.loopless v (D.mem_inNbrsOn.mp h).2
      rw [hun, Finset.card_insert_of_notMem hv_not]
      unfold HoleRotation.Digraph.inDegOn; omega
    omega
  -- Helper: singleton clearing of any subset of marks in `F'`.
  have hsing_clear : ∀ (m : ℕ) (F' : Finset V), IsResidualOf D F F' →
      (Winit ∩ F').card = m →
      ∃ G : Finset V, IsResidualOf D F' G ∧ Winit ∩ G = ∅ ∧
        (F' \ G).card ≤ m * s' := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro F' hF'_res hm
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨F', IsResidualOf.refl, Finset.card_eq_zero.mp hm, by simp⟩
      · have hne : (Winit ∩ F').Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨v, hv⟩
        rcases Finset.mem_inter.mp hv with ⟨hvW, hvF'⟩
        have hsing_ind : D.IsIndep ({v} : Finset V) := by
          intro a ha b hb hadj
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hadj
          exact D.loopless _ hadj
        let B := D.closedInOn F' {v}
        let F'' := F' \ B
        have hstep : IsResidualOf D F' F'' :=
          IsResidualOf.step IsResidualOf.refl (Finset.singleton_subset_iff.mpr hvF') hsing_ind
        have hvB : v ∈ B := D.mem_closedInOn.mpr ⟨hvF', Or.inl (Finset.mem_singleton_self v)⟩
        have hB_le : B.card ≤ s' :=
          (Finset.card_le_card (D.closedInOn_mono hF'_res.subset Finset.Subset.rfl)).trans
            (hWinit_deg v hvW)
        have hlt : (Winit ∩ F'').card < m := by
          rw [← hm]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_inter_left Finset.sdiff_subset, fun heq => ?_⟩)
          have : v ∈ Winit ∩ F'' := heq ▸ hv
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp this).2).2 hvB
        obtain ⟨G, hG_res, hG_empty, hG_cost⟩ :=
          ih (Winit ∩ F'').card hlt F'' (hF'_res.trans hstep) rfl
        refine ⟨G, hstep.trans hG_res, hG_empty, ?_⟩
        have hsub : F' \ G ⊆ B ∪ (F'' \ G) := by
          intro u hu
          rcases Finset.mem_sdiff.mp hu with ⟨huF', huNotG⟩
          by_cases huB : u ∈ B
          · exact Finset.mem_union_left _ huB
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huF', huB⟩, huNotG⟩)
        have hcard : (F' \ G).card ≤ B.card + (F'' \ G).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hmul : (Winit ∩ F'').card * s' + s' ≤ m * s' := by
          have : ((Winit ∩ F'').card + 1) * s' ≤ m * s' := Nat.mul_le_mul_right s' hlt
          linarith
        omega
  by_cases hN0 : N = 0
  · have hF0 : F = ∅ := by
      have : F.card ≤ N := by simpa [N] using Finset.card_le_univ F
      exact Finset.card_eq_zero.mp (by omega)
    subst hF0
    exact ⟨∅, IsResidualOf.refl, fun _ h => False.elim (Finset.notMem_empty _ h), by
      have hphi : 0 ≤ phiEff x s' := by
        unfold phiEff
        have := Real.rpow_nonneg hs'_rpos.le ((3 : ℝ) / 7)
        have := Real.sqrt_nonneg ((s' : ℝ) / x)
        positivity
      have hlog : 0 ≤ Real.log (s' : ℝ) := Real.log_nonneg (by exact_mod_cast hs'_ge1)
      simp; positivity⟩
  · have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    let Tthresh : ℝ := (N : ℝ) / ((s' : ℝ) ^ 2)
    have hT_pos : 0 < Tthresh := by positivity
    let hcost : ℕ → ℝ := fun m =>
      if (m : ℝ) ≤ Tthresh then 0 else 1 + Real.log ((m : ℝ) / Tthresh)
    have hphi_nn : 0 ≤ phiEff x s' := by
      unfold phiEff
      have := Real.rpow_nonneg hs'_rpos.le ((3 : ℝ) / 7)
      have := Real.sqrt_nonneg ((s' : ℝ) / x)
      positivity
    have hind : ∀ (m : ℕ) (F' : Finset V), IsResidualOf D F F' →
        (Winit ∩ F').card = m →
        ∃ G : Finset V, IsResidualOf D F' G ∧ Winit ∩ G = ∅ ∧
          ((F' \ G).card : ℝ) ≤ (r : ℝ) * phiEff x s' * hcost m + (N : ℝ) / (s' : ℝ) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro F' hF'_res hm
        by_cases hmT : (m : ℝ) ≤ Tthresh
        · obtain ⟨G, hG_res, hG_empty, hG_cost⟩ := hsing_clear m F' hF'_res hm
          refine ⟨G, hG_res, hG_empty, ?_⟩
          have hc0 : hcost m = 0 := by dsimp only [hcost]; simp only [hmT, ↓reduceIte]
          rw [hc0, mul_zero, zero_add]
          have h1 : ((F' \ G).card : ℝ) ≤ (m : ℝ) * (s' : ℝ) := by exact_mod_cast hG_cost
          have h2 : (m : ℝ) * (s' : ℝ) ≤ Tthresh * (s' : ℝ) :=
            mul_le_mul_of_nonneg_right hmT hs'_rpos.le
          have h3 : Tthresh * (s' : ℝ) = (N : ℝ) / (s' : ℝ) := by
            dsimp only [Tthresh]; field_simp [hs'_rpos.ne']
          linarith
        · push Not at hmT
          have hm_pos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            subst hm0; simp at hmT; linarith
          have hW'_ne : (Winit ∩ F').Nonempty := Finset.card_pos.mp (by omega)
          have hrF' : ∀ Q, D.IsQuasiKernelOn F' 2 Q → (D.closedInOn F' Q).card ≤ r := by
            intro Q hQ
            obtain ⟨Qlift, hQlift, hQsub, _⟩ := qk_lift_residual D hF'_res hQ
            exact (Finset.card_le_card (D.closedInOn_mono hF'_res.subset hQsub)).trans (hrF Qlift hQlift)
          have hMF' : Real.log ((maxQKFinset D F').card : ℝ) ≤ 288 * (r : ℝ) / x := by
            have hmono := maxQK_card_mono_residual D hF'_res
            have hpos : (0 : ℝ) < ((maxQKFinset D F').card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr (maxQKFinset_nonempty D F')
            exact (Real.log_le_log hpos (by exact_mod_cast hmono)).trans hMF
          have hW'_deg : ∀ v ∈ Winit ∩ F', (D.closedInOn F' {v}).card ≤ s' := by
            intro v hv
            exact (Finset.card_le_card (D.closedInOn_mono hF'_res.subset Finset.Subset.rfl)).trans
              (hWinit_deg v (Finset.mem_inter.mp hv).1)
          obtain ⟨I, hIF', hIind, hΔne, hBcost⟩ :=
            marked_efficiency_bound D F' (Winit ∩ F') hr hs'_ge1 hx hrF' hMF'
              Finset.inter_subset_right hW'_ne hW'_deg
          let B := D.closedInOn F' I
          let F'' := F' \ B
          have hstep : IsResidualOf D F' F'' := IsResidualOf.step IsResidualOf.refl hIF' hIind
          let Δ : ℕ := ((Winit ∩ F') ∩ B).card
          have hΔ_pos : 0 < Δ := Finset.card_pos.mpr hΔne
          have hm'_eq : (Winit ∩ F'').card + Δ = m := by
            rw [← hm]
            have hd : Disjoint (Winit ∩ F'') ((Winit ∩ F') ∩ B) :=
              Finset.disjoint_left.mpr fun v h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
            rw [← Finset.card_union_of_disjoint hd]
            congr 1; ext v
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, F'']
            constructor
            · rintro (⟨hW, hF', _⟩ | ⟨⟨hW, hF'⟩, _⟩) <;> exact ⟨hW, hF'⟩
            · rintro ⟨hW, hF'⟩
              by_cases hvB : v ∈ B
              · exact Or.inr ⟨⟨hW, hF'⟩, hvB⟩
              · exact Or.inl ⟨hW, hF', hvB⟩
          let m' := (Winit ∩ F'').card
          have hm'_lt : m' < m := by omega
          obtain ⟨G, hG_res, hG_empty, hG_cost⟩ :=
            ih m' hm'_lt F'' (hF'_res.trans hstep) rfl
          refine ⟨G, hstep.trans hG_res, hG_empty, ?_⟩
          have hsub : F' \ G ⊆ B ∪ (F'' \ G) := by
            intro u hu
            rcases Finset.mem_sdiff.mp hu with ⟨huF', huNotG⟩
            by_cases huB : u ∈ B
            · exact Finset.mem_union_left _ huB
            · exact Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huF', huB⟩, huNotG⟩)
          have hcard_r : ((F' \ G).card : ℝ) ≤ (B.card : ℝ) + ((F'' \ G).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hpot : ((Δ : ℝ) / (m : ℝ)) + hcost m' ≤ hcost m := by
            have hcm : hcost m = 1 + Real.log ((m : ℝ) / Tthresh) := by
              dsimp only [hcost]; simp only [show ¬ ((m : ℝ) ≤ Tthresh) by linarith, ↓reduceIte]
            rw [hcm]
            by_cases hm'T : (m' : ℝ) ≤ Tthresh
            · have hcm' : hcost m' = 0 := by dsimp only [hcost]; simp only [hm'T, ↓reduceIte]
              rw [hcm', add_zero]
              have hΔle : (Δ : ℝ) / (m : ℝ) ≤ 1 := by
                rw [div_le_one (by exact_mod_cast hm_pos)]
                exact_mod_cast (show Δ ≤ m by omega)
              have hlog_nn : 0 ≤ Real.log ((m : ℝ) / Tthresh) :=
                Real.log_nonneg ((one_le_div hT_pos).mpr hmT.le)
              linarith
            · push Not at hm'T
              have hcm' : hcost m' = 1 + Real.log ((m' : ℝ) / Tthresh) := by
                dsimp only [hcost]; simp only [show ¬ ((m' : ℝ) ≤ Tthresh) by linarith, ↓reduceIte]
              rw [hcm']
              have hm'_rpos : (0 : ℝ) < (m' : ℝ) := lt_trans hT_pos hm'T
              have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
              have hlog_step : Real.log ((m' : ℝ) / (m : ℝ)) ≤ (m' : ℝ) / (m : ℝ) - 1 :=
                Real.log_le_sub_one_of_pos (div_pos hm'_rpos hm_rpos)
              have hdiff : (m' : ℝ) / (m : ℝ) - 1 = - ((Δ : ℝ) / (m : ℝ)) := by
                have hsum : (m' : ℝ) + (Δ : ℝ) = (m : ℝ) := by exact_mod_cast hm'_eq
                field_simp [hm_rpos.ne']; linarith
              rw [hdiff] at hlog_step
              have hlog_eq : Real.log ((m' : ℝ) / Tthresh) - Real.log ((m : ℝ) / Tthresh) =
                  Real.log ((m' : ℝ) / (m : ℝ)) := by
                rw [← Real.log_div (div_pos hm'_rpos hT_pos).ne' (div_pos hm_rpos hT_pos).ne']
                congr 1; field_simp [hT_pos.ne', hm_rpos.ne']
              linarith
          have hrphi_nn : 0 ≤ (r : ℝ) * phiEff x s' := by positivity
          rw [hm] at hBcost
          nlinarith
    obtain ⟨G, hG_res, hG_empty, hG_cost⟩ := hind (Winit ∩ F).card F IsResidualOf.refl rfl
    refine ⟨G, hG_res, fun v hvG => ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hvW : v ∈ Winit := Finset.mem_filter.mpr ⟨hG_res.subset hvG, hle⟩
      have : v ∈ Winit ∩ G := Finset.mem_inter.mpr ⟨hvW, hvG⟩
      rw [hG_empty] at this
      exact Finset.notMem_empty v this
    · have hcost_le : hcost (Winit ∩ F).card ≤ 1 + 2 * Real.log (s' : ℝ) := by
        dsimp only [hcost]
        split_ifs with hle
        · have := Real.log_nonneg (show (1 : ℝ) ≤ (s' : ℝ) by exact_mod_cast hs'_ge1)
          linarith
        · push Not at hle
          have hm_le_N : ((Winit ∩ F).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Finset.card_le_univ (Winit ∩ F)
          have hdiv : ((Winit ∩ F).card : ℝ) / Tthresh ≤ (s' : ℝ) ^ 2 := by
            dsimp only [Tthresh]
            rw [div_div_eq_mul_div, div_le_iff₀ hN_rpos]
            nlinarith
          have hpos : 0 < ((Winit ∩ F).card : ℝ) / Tthresh := by
            exact div_pos (lt_trans hT_pos hle) hT_pos
          have hlog := Real.log_le_log hpos hdiv
          rw [Real.log_pow] at hlog
          push_cast at hlog
          linarith
      have hrphi_nn : 0 ≤ (r : ℝ) * phiEff x s' := by positivity
      nlinarith

/-- Helper: if `subcubicConst ≤ x`, `0 ≤ α`, and `(m : ℝ) ≤ 600 * α`, then `(2 : ℝ) ^ m ≤ x ^ α`. -/
private lemma two_pow_le_rpow_of_ge_subcubicConst {x α : ℝ} {m : ℕ}
    (hx : subcubicConst ≤ x) (hα : 0 ≤ α) (hm : (m : ℝ) ≤ 600 * α) :
    (2 : ℝ) ^ m ≤ x ^ α := by
  have h1 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
  have h2 : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (600 * α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
  have h3 : (2 : ℝ) ^ (600 * α) = subcubicConst ^ α := by
    unfold subcubicConst
    rw [← Real.rpow_natCast 2 600, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4 : subcubicConst ^ α ≤ x ^ α :=
    Real.rpow_le_rpow subcubicConst_pos.le hx hα
  linarith

/-- Analytic bound (`Astra #116 §6.2`): for `x ≥ subcubicConst` and `s = ⌈x^2 * (log (2x))^3⌉`,
the total vertex cost of low-degree clearing is at most `N / 8`. -/
private lemma clearing_cost_le_eighth {r N : ℕ} {x : ℝ}
    (hr : 1 ≤ r) (hx : subcubicConst ≤ x) (hN : (N : ℝ) = x * (r : ℝ)) :
    let s := Nat.ceil (x ^ 2 * (Real.log (2 * x)) ^ 3)
    let s' := s + 1
    (r : ℝ) * phiEff x s' * (1 + 2 * Real.log (s' : ℝ)) + (N : ℝ) / (s' : ℝ) ≤ (N : ℝ) / 8 := by
  intro s s'
  have hx_ge4 : (4 : ℝ) ≤ x :=
    ((by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)).trans (two_pow_le_subcubicConst (by omega))).trans hx
  have hx_pos : 0 < x := by linarith
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hN_pos : 0 < (N : ℝ) := by rw [hN]; positivity
  have hlog2x_ge1 : (1 : ℝ) ≤ Real.log (2 * x) := by
    have h3 : Real.exp 1 ≤ 2 * x := exp_one_le_three.trans (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogx_bound : Real.log x ≤ 50 * x ^ ((1 : ℝ) / 50) := by
    have := log_le_mul_rpow hx_pos (by omega : 1 ≤ 50)
    norm_num at this
    exact this
  have hlog2x_le : Real.log (2 * x) ≤ 100 * x ^ ((1 : ℝ) / 50) := by
    have h2x_le : 2 * x ≤ x ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by positivity) h2x_le
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hs'_ge_x2 : x ^ 2 ≤ (s' : ℝ) := by
    have h1 : x ^ 2 ≤ x ^ 2 * (Real.log (2 * x)) ^ 3 := by
      have : (1 : ℝ) ≤ (Real.log (2 * x)) ^ 3 := one_le_pow₀ hlog2x_ge1
      nlinarith
    have h2 : x ^ 2 * (Real.log (2 * x)) ^ 3 ≤ (s : ℝ) := Nat.le_ceil _
    have h3 : (s : ℝ) ≤ (s' : ℝ) := by exact_mod_cast Nat.le_succ s
    linarith
  have hs'_le_base : (s' : ℝ) ≤ 2 * x ^ 2 * (Real.log (2 * x)) ^ 3 := by
    have hlt : (s : ℝ) < x ^ 2 * (Real.log (2 * x)) ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge4 : (4 : ℝ) ≤ x ^ 2 * (Real.log (2 * x)) ^ 3 := by
      have : (1 : ℝ) ≤ (Real.log (2 * x)) ^ 3 := one_le_pow₀ hlog2x_ge1
      nlinarith
    have hs'_eq : (s' : ℝ) = (s : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hs'_le_rpow : (s' : ℝ) ≤ 2000000 * x ^ ((103 : ℝ) / 50) := by
    have hcub : (Real.log (2 * x)) ^ 3 ≤ 1000000 * x ^ ((3 : ℝ) / 50) := by
      calc (Real.log (2 * x)) ^ 3
          ≤ (100 * x ^ ((1 : ℝ) / 50)) ^ 3 := pow_le_pow_left₀ (by linarith) hlog2x_le 3
        _ = 1000000 * (x ^ ((1 : ℝ) / 50)) ^ (3 : ℕ) := by rw [mul_pow]; norm_num
        _ = 1000000 * x ^ ((3 : ℝ) / 50) := by
            rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 50)) 3, ← Real.rpow_mul hx_pos.le]
            norm_num
    have hmul : 2 * x ^ 2 * (Real.log (2 * x)) ^ 3 ≤ 2 * x ^ 2 * (1000000 * x ^ ((3 : ℝ) / 50)) :=
      mul_le_mul_of_nonneg_left hcub (by positivity)
    have hexp : x ^ 2 * x ^ ((3 : ℝ) / 50) = x ^ ((103 : ℝ) / 50) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]
      norm_num
    linarith
  have hs'_rpow37 : (s' : ℝ) ^ ((3 : ℝ) / 7) ≤ 1000 * x ^ ((309 : ℝ) / 350) := by
    have h1 := Real.rpow_le_rpow (by positivity) hs'_le_rpow (by norm_num : (0 : ℝ) ≤ 3 / 7)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx_pos.le _),
      ← Real.rpow_mul hx_pos.le] at h1
    have hc : (2000000 : ℝ) ^ ((3 : ℝ) / 7) ≤ 1000 := by
      have hp7 : ((2000000 : ℝ) ^ ((3 : ℝ) / 7)) ^ (7 : ℕ) ≤ (1000 : ℝ) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast ((2000000 : ℝ) ^ ((3 : ℝ) / 7)) 7, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hp7
    have hexp : ((103 : ℝ) / 50) * ((3 : ℝ) / 7) = (309 : ℝ) / 350 := by norm_num
    rw [hexp] at h1
    nlinarith [Real.rpow_nonneg hx_pos.le ((309 : ℝ) / 350)]
  have hsqrt_le : Real.sqrt ((s' : ℝ) / x) ≤ 2000 * x ^ ((309 : ℝ) / 350) := by
    have hdiv : (s' : ℝ) / x ≤ 2000000 * x ^ ((53 : ℝ) / 50) := by
      have h1 := div_le_div_of_nonneg_right hs'_le_rpow hx_pos.le
      have h2 : 2000000 * x ^ ((103 : ℝ) / 50) / x = 2000000 * x ^ ((53 : ℝ) / 50) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hx_pos.ne']
        norm_num
      linarith
    have hmono : x ^ ((53 : ℝ) / 50) ≤ x ^ ((618 : ℝ) / 350) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq : (s' : ℝ) / x ≤ (2000 * x ^ ((309 : ℝ) / 350)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((309 : ℝ) / 350)) 2, ← Real.rpow_mul hx_pos.le]
      have hexp : ((309 : ℝ) / 350) * (2 : ℕ) = (618 : ℝ) / 350 := by norm_num
      rw [hexp]
      have hnn : 0 ≤ x ^ ((618 : ℝ) / 350) := Real.rpow_nonneg hx_pos.le _
      nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hphi_le : phiEff x s' ≤ 40000000 * x ^ ((309 : ℝ) / 350) := by
    have h1_le : (1 : ℝ) ≤ x ^ ((309 : ℝ) / 350) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    unfold phiEff
    linarith
  have hs'_le_x3 : (s' : ℝ) ≤ x ^ (3 : ℕ) := by
    have h2m : (2000000 : ℝ) ≤ x ^ ((47 : ℝ) / 50) := by
      have h21 : (2000000 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by norm_num
      exact h21.trans (two_pow_le_rpow_of_ge_subcubicConst hx (by norm_num) (by norm_num))
    have hmul : 2000000 * x ^ ((103 : ℝ) / 50) ≤ x ^ ((47 : ℝ) / 50) * x ^ ((103 : ℝ) / 50) :=
      mul_le_mul_of_nonneg_right h2m (Real.rpow_nonneg hx_pos.le _)
    have hsum : x ^ ((47 : ℝ) / 50) * x ^ ((103 : ℝ) / 50) = x ^ (3 : ℕ) := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    linarith
  have hlog_s' : 1 + 2 * Real.log (s' : ℝ) ≤ 301 * x ^ ((1 : ℝ) / 50) := by
    have hs'_pos : (0 : ℝ) < (s' : ℝ) := by linarith [show (0 : ℝ) < x ^ 2 by positivity]
    have h1 := Real.log_le_log hs'_pos hs'_le_x3
    rw [Real.log_pow] at h1
    push_cast at h1
    have h1_le : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 50) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hterm1 : (r : ℝ) * phiEff x s' * (1 + 2 * Real.log (s' : ℝ)) ≤ (N : ℝ) / 16 := by
    have hphi_nn : 0 ≤ phiEff x s' := by
      unfold phiEff
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ (s' : ℝ) by positivity) ((3 : ℝ) / 7)
      have := Real.sqrt_nonneg ((s' : ℝ) / x)
      positivity
    have hlog_nn : 0 ≤ 1 + 2 * Real.log (s' : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (s' : ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s))
      linarith
    have hprod : phiEff x s' * (1 + 2 * Real.log (s' : ℝ)) ≤
        (40000000 * 301) * x ^ ((316 : ℝ) / 350) := by
      calc phiEff x s' * (1 + 2 * Real.log (s' : ℝ))
          ≤ (40000000 * x ^ ((309 : ℝ) / 350)) * (301 * x ^ ((1 : ℝ) / 50)) :=
              mul_le_mul hphi_le hlog_s' hlog_nn (by positivity)
        _ = (40000000 * 301) * (x ^ ((309 : ℝ) / 350) * x ^ ((1 : ℝ) / 50)) := by ring
        _ = (40000000 * 301) * x ^ ((316 : ℝ) / 350) := by
              rw [← Real.rpow_add hx_pos]; norm_num
    have hdiv : (40000000 * 301 : ℝ) * x ^ ((316 : ℝ) / 350) ≤ x / 16 := by
      have hc : (16 * 40000000 * 301 : ℝ) ≤ (2 : ℝ) ^ (38 : ℕ) := by norm_num
      have hpow : (2 : ℝ) ^ (38 : ℕ) ≤ x ^ ((34 : ℝ) / 350) :=
        two_pow_le_rpow_of_ge_subcubicConst hx (by norm_num) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right (hc.trans hpow)
        (Real.rpow_nonneg hx_pos.le ((316 : ℝ) / 350))
      have hsum : x ^ ((34 : ℝ) / 350) * x ^ ((316 : ℝ) / 350) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [hsum] at hmul
      linarith
    have hmain : phiEff x s' * (1 + 2 * Real.log (s' : ℝ)) ≤ x / 16 := hprod.trans hdiv
    rw [hN]
    nlinarith
  have hterm2 : (N : ℝ) / (s' : ℝ) ≤ (N : ℝ) / 16 := by
    have h16 : (16 : ℝ) ≤ (s' : ℝ) := by nlinarith
    exact div_le_div_of_nonneg_left hN_pos.le (by norm_num) h16
  linarith

/-- Factor 3 bound (`C(N + p, p)^t ≤ 3^u`) for Astra #116 §6.3, factored out for fast elaboration. -/
private lemma subcubic_factor3_bound {N r d t j s p : ℕ} {x : ℝ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hx_big : subcubicConst < x)
    (hd_big : (2 : ℝ) ^ (34 : ℕ) * (d : ℝ) < x ^ 3)
    (hN_eq : (N : ℝ) = x * (r : ℝ))
    (hj_ge : (N : ℝ) / (1024 * (d : ℝ)) ≤ (j : ℝ))
    (hs_ge : x ^ 2 * (Real.log (2 * x)) ^ 3 ≤ (s : ℝ))
    (hs_lt_add : (s : ℝ) < x ^ 2 * (Real.log (2 * x)) ^ 3 + 1)
    (hp_ge : (r : ℝ) / (s : ℝ) * Real.log (2 * x) ≤ (p : ℝ))
    (hp_le : (p : ℝ) ≤ 2 * ((r : ℝ) / (s : ℝ) * Real.log (2 * x))) :
    ((Nat.choose (N + p) p : ℝ) ^ t) ≤ (3 : ℝ) ^ (t * j) := by
  let K : ℝ := (2 : ℝ) ^ (34 : ℕ)
  have hrr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hx_ge16 : (16 : ℝ) ≤ x :=
    ((by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)).trans (two_pow_le_subcubicConst (by omega))).trans hx_big.le
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlog2x_ge1 : (1 : ℝ) ≤ Real.log (2 * x) := by
    have h3 : Real.exp 1 ≤ 2 * x := exp_one_le_three.trans (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hch := choose_add_le_three_pow N p hp
  have hNp : (N : ℝ) / (p : ℝ) ≤ x * (s : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    rw [div_le_iff₀ hp_pos, hN_eq]
    have h1 : (r : ℝ) / (s : ℝ) ≤ (p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog2x_ge1 (div_nonneg hrr_pos.le hs_rpos.le)
      linarith
    have h2 : (r : ℝ) ≤ (p : ℝ) * (s : ℝ) := (div_le_iff₀ hs_rpos).mp h1
    nlinarith
  have hs_le_2x5 : (s : ℝ) ≤ 2 * x ^ 5 := by
    have hlogx : Real.log x ≤ 50 * x ^ ((1 : ℝ) / 50) := by
      have := log_le_mul_rpow hx_pos (by omega : 1 ≤ 50); norm_num at this; exact this
    have hlog2x : Real.log (2 * x) ≤ x := by
      have h2x_le : 2 * x ≤ x ^ 2 := by nlinarith
      have h1 := Real.log_le_log (mul_pos (by norm_num) hx_pos) h2x_le
      rw [Real.log_pow] at h1; push_cast at h1
      have h100 : (100 : ℝ) ≤ x ^ ((49 : ℝ) / 50) := by
        have hc : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
        exact hc.trans (two_pow_le_rpow_of_ge_subcubicConst hx_big.le (by norm_num) (by norm_num))
      have hmul := mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 50))
      have hsum : x ^ ((49 : ℝ) / 50) * x ^ ((1 : ℝ) / 50) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      linarith
    have hcub : (Real.log (2 * x)) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) hlog2x 3
    have hx5 : (1 : ℝ) ≤ x ^ 5 := one_le_pow₀ (by linarith)
    have hmul : x ^ 2 * (Real.log (2 * x)) ^ 3 ≤ x ^ 5 := by
      have h1 : x ^ 2 * (Real.log (2 * x)) ^ 3 ≤ x ^ 2 * x ^ 3 :=
        mul_le_mul_of_nonneg_left hcub (pow_nonneg hx_pos.le 2)
      have h2 : x ^ 2 * x ^ 3 = x ^ 5 := by ring
      linarith
    linarith
  have hbase : 3 * ((N : ℝ) / (p : ℝ) + 1) ≤ (2 * x) ^ (6 : ℕ) := by
    have hxs : x * (s : ℝ) ≤ 2 * x ^ 6 := by
      have h1 := mul_le_mul_of_nonneg_left hs_le_2x5 hx_pos.le
      have h2 : x * (2 * x ^ 5) = 2 * x ^ 6 := by ring
      linarith
    have h2 : (1 : ℝ) ≤ x ^ 6 := one_le_pow₀ (by linarith)
    have h3 : (2 * x) ^ (6 : ℕ) = 64 * x ^ 6 := by ring
    linarith
  have hch_le : (Nat.choose (N + p) p : ℝ) ≤ (2 * x) ^ (6 * p) := by
    calc (Nat.choose (N + p) p : ℝ)
        ≤ (3 * ((N : ℝ) / (p : ℝ) + 1)) ^ p := hch
      _ ≤ ((2 * x) ^ (6 : ℕ)) ^ p :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (by positivity)) hbase p
      _ = (2 * x) ^ (6 * p) := by rw [← pow_mul]
  have h6p_le_j : 6 * (p : ℝ) * Real.log (2 * x) ≤ (j : ℝ) := by
    have h1 : 6 * (p : ℝ) * Real.log (2 * x) ≤
        12 * (r : ℝ) * (Real.log (2 * x)) ^ 2 / (s : ℝ) := by
      have := mul_le_mul_of_nonneg_right hp_le (show (0 : ℝ) ≤ 6 * Real.log (2 * x) by linarith)
      have heq : 2 * ((r : ℝ) / (s : ℝ) * Real.log (2 * x)) * (6 * Real.log (2 * x)) =
          12 * (r : ℝ) * (Real.log (2 * x)) ^ 2 / (s : ℝ) := by ring
      linarith
    have h2 : 12 * (r : ℝ) * (Real.log (2 * x)) ^ 2 / (s : ℝ) ≤
        12 * (r : ℝ) / (x ^ 2 * Real.log (2 * x)) := by
      rw [div_le_div_iff₀ hs_rpos (mul_pos (pow_pos hx_pos 2) (by linarith))]
      have hmul := mul_le_mul_of_nonneg_left hs_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hrr_pos.le)
      have hl : 12 * (r : ℝ) * (Real.log (2 * x)) ^ 2 * (x ^ 2 * Real.log (2 * x)) =
          12 * (r : ℝ) * (x ^ 2 * (Real.log (2 * x)) ^ 3) := by ring
      linarith
    have h3 : 12 * (r : ℝ) / (x ^ 2 * Real.log (2 * x)) ≤ (N : ℝ) / (1024 * (d : ℝ)) := by
      rw [hN_eq, div_le_div_iff₀ (mul_pos (pow_pos hx_pos 2) (by linarith))
        (mul_pos (by norm_num) hd_rpos)]
      have hd_K : 12288 * (d : ℝ) ≤ x ^ 3 := by
        have : (12288 : ℝ) ≤ K := by dsimp only [K]; norm_num
        nlinarith
      have hmul1 : 12 * (r : ℝ) * (1024 * (d : ℝ)) ≤ (r : ℝ) * x ^ 3 := by nlinarith
      have hmul2 : (r : ℝ) * x ^ 3 ≤ x * (r : ℝ) * (x ^ 2 * Real.log (2 * x)) := by
        have h := mul_le_mul_of_nonneg_left hlog2x_ge1 (mul_nonneg hrr_pos.le (pow_nonneg hx_pos.le 3))
        have heq : (r : ℝ) * x ^ 3 * Real.log (2 * x) = x * (r : ℝ) * (x ^ 2 * Real.log (2 * x)) := by
          ring
        linarith
      linarith
    exact (h1.trans h2).trans (h3.trans hj_ge)
  have hch_exp : (Nat.choose (N + p) p : ℝ) ≤ (Real.exp 1) ^ j := by
    have hpos : (0 : ℝ) < (2 * x) ^ (6 * p) := pow_pos (mul_pos (by norm_num) hx_pos) _
    have hlog : Real.log ((2 * x) ^ (6 * p)) ≤ (j : ℝ) := by
      rw [Real.log_pow]; push_cast; linarith
    calc (Nat.choose (N + p) p : ℝ)
        ≤ (2 * x) ^ (6 * p) := hch_le
      _ = Real.exp (Real.log ((2 * x) ^ (6 * p))) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (j : ℝ) := Real.exp_le_exp.mpr hlog
      _ = (Real.exp 1) ^ j := by rw [← Real.exp_nat_mul, mul_one]
  calc ((Nat.choose (N + p) p : ℝ) ^ t)
      ≤ ((Real.exp 1) ^ j) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hch_exp t
    _ = (Real.exp 1) ^ (t * j) := by rw [← pow_mul, mul_comm]
    _ ≤ (3 : ℝ) ^ (t * j) := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three (t * j)

/-- Pure real-algebraic contradiction in Astra #116 §6.3, factored out for fast elaboration. -/
private lemma subcubic_factors_contradiction {N r d t j s p : ℕ} {x M : ℝ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (ht : 1 ≤ t) (hj : 1 ≤ j) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hx_big : subcubicConst < x)
    (hd_big : (2 : ℝ) ^ (34 : ℕ) * (d : ℝ) < x ^ 3)
    (hN_eq : (N : ℝ) = x * (r : ℝ))
    (hM_pos : 0 < M) (hM_log : Real.log M ≤ 288 * (r : ℝ) / x)
    (ht_ge : x / 16 ≤ (t : ℝ)) (ht_le : (t : ℝ) ≤ x / 8)
    (hj_ge : (N : ℝ) / (1024 * (d : ℝ)) ≤ (j : ℝ))
    (hs_ge : x ^ 2 * (Real.log (2 * x)) ^ 3 ≤ (s : ℝ))
    (hs_lt_add : (s : ℝ) < x ^ 2 * (Real.log (2 * x)) ^ 3 + 1)
    (hp_ge : (r : ℝ) / (s : ℝ) * Real.log (2 * x) ≤ (p : ℝ))
    (hp_le : (p : ℝ) ≤ 2 * ((r : ℝ) / (s : ℝ) * Real.log (2 * x)))
    (hcmp : let u := t * j
      (x / 16) ^ u ≤ M * (6 * max 1 ((r : ℝ) / (u : ℝ))) ^ u *
        ((Nat.choose (N + p) p : ℝ) ^ t) * (2 : ℝ) ^ u * (t : ℝ) ^ ((u : ℝ) / (2 * x))) :
    False := by
  let K : ℝ := (2 : ℝ) ^ (34 : ℕ)
  let u : ℕ := t * j
  have hK_pos : (0 : ℝ) < K := by positivity
  have hrr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu_ge1 : 1 ≤ u := Nat.mul_pos ht hj
  have hu_rpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_ge1
  have hx_ge16 : (16 : ℝ) ≤ x :=
    ((by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)).trans (two_pow_le_subcubicConst (by omega))).trans hx_big.le
  have hx_pos : (0 : ℝ) < x := by linarith
  have hu_ge : (r : ℝ) * x ^ 2 / (16384 * (d : ℝ)) ≤ (u : ℝ) := by
    have hmul : (x / 16) * ((N : ℝ) / (1024 * (d : ℝ))) ≤ (t : ℝ) * (j : ℝ) :=
      mul_le_mul ht_ge hj_ge (by positivity) (by positivity)
    have hl : (x / 16) * ((N : ℝ) / (1024 * (d : ℝ))) = (r : ℝ) * x ^ 2 / (16384 * (d : ℝ)) := by
      rw [hN_eq]; ring
    have hu_eq : (u : ℝ) = (t : ℝ) * (j : ℝ) := by exact_mod_cast rfl
    linarith
  have hF1 : M ≤ (243 : ℝ) ^ u := by
    have hru : 288 * (r : ℝ) / x ≤ 5 * (u : ℝ) := by
      have h1 : (K / 16384) * ((r : ℝ) / x) ≤ (r : ℝ) * x ^ 2 / (16384 * (d : ℝ)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have : K * (d : ℝ) ≤ x ^ 3 := hd_big.le
        have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 16384 * (r : ℝ) by positivity)
        linarith
      have h2 : (288 : ℝ) ≤ 5 * (K / 16384) := by dsimp only [K]; norm_num
      have hrx_nn : 0 ≤ (r : ℝ) / x := div_nonneg hrr_pos.le hx_pos.le
      have hmul2 := mul_le_mul_of_nonneg_right h2 hrx_nn
      have hl : 288 * ((r : ℝ) / x) = 288 * (r : ℝ) / x := by ring
      have hr' : 5 * (K / 16384) * ((r : ℝ) / x) = 5 * ((K / 16384) * ((r : ℝ) / x)) := by ring
      linarith
    calc M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
      _ ≤ Real.exp (5 * (u : ℝ)) := Real.exp_le_exp.mpr (hM_log.trans hru)
      _ = Real.exp ((u : ℝ) * 5) := by ring_nf
      _ = (Real.exp 5) ^ u := Real.exp_nat_mul 5 u
      _ ≤ (243 : ℝ) ^ u := by
          refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ u
          have : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three 5).trans (by norm_num)
  have hF2 : (6 * max 1 ((r : ℝ) / (u : ℝ))) ^ u ≤ ((6 * 16384 / K) * x) ^ u := by
    refine pow_le_pow_left₀ (by positivity) ?_ u
    have h1 : (1 : ℝ) ≤ (16384 / K) * x := by
      have hx20 : (2 : ℝ) ^ (20 : ℕ) ≤ x :=
        (two_pow_le_subcubicConst (by omega)).trans hx_big.le
      have h20 : (1 : ℝ) ≤ (16384 / K) * (2 : ℝ) ^ (20 : ℕ) := by dsimp only [K]; norm_num
      nlinarith [show (0 : ℝ) ≤ 16384 / K by positivity]
    have h2 : (r : ℝ) / (u : ℝ) ≤ (16384 / K) * x := by
      have hru_d : (r : ℝ) / (u : ℝ) ≤ 16384 * (d : ℝ) / x ^ 2 := by
        rw [div_le_div_iff₀ hu_rpos (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hu_ge (show (0 : ℝ) ≤ 16384 * (d : ℝ) by positivity)
        have hl : ((r : ℝ) * x ^ 2 / (16384 * (d : ℝ))) * (16384 * (d : ℝ)) = (r : ℝ) * x ^ 2 := by
          field_simp [hd_rpos.ne']
        rw [hl] at hmul; linarith
      have hd_le : 16384 * (d : ℝ) / x ^ 2 ≤ (16384 / K) * x := by
        rw [div_le_iff₀ (by positivity)]
        have h1' : K * (d : ℝ) ≤ x ^ 3 := hd_big.le
        have hmul := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ 16384 / K by positivity)
        have hl : (16384 / K) * (K * (d : ℝ)) = 16384 * (d : ℝ) := by field_simp [hK_pos.ne']
        have hr' : (16384 / K) * x ^ 3 = (16384 / K) * x * x ^ 2 := by ring
        linarith
      exact hru_d.trans hd_le
    have hmax : max 1 ((r : ℝ) / (u : ℝ)) ≤ (16384 / K) * x := max_le h1 h2
    linarith
  have hF3 : ((Nat.choose (N + p) p : ℝ) ^ t) ≤ (3 : ℝ) ^ u :=
    subcubic_factor3_bound hr hd hs hp hx_big hd_big hN_eq hj_ge hs_ge hs_lt_add hp_ge hp_le
  have hF5 : (t : ℝ) ^ ((u : ℝ) / (2 * x)) ≤ (3 : ℝ) ^ u := by
    have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hlog_t : Real.log (t : ℝ) ≤ 2 * x := by
      have h1 : Real.log (t : ℝ) ≤ (t : ℝ) - 1 := Real.log_le_sub_one_of_pos ht_rpos
      linarith
    have hexp_le : ((u : ℝ) / (2 * x)) * Real.log (t : ℝ) ≤ (u : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_t
        (div_nonneg hu_rpos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx_pos.le))
      have h2 : (u : ℝ) / (2 * x) * (2 * x) = (u : ℝ) := by field_simp [hx_pos.ne']
      linarith
    calc (t : ℝ) ^ ((u : ℝ) / (2 * x))
        = Real.exp (Real.log ((t : ℝ) ^ ((u : ℝ) / (2 * x)))) :=
            (Real.exp_log (Real.rpow_pos_of_pos ht_rpos _)).symm
      _ = Real.exp (((u : ℝ) / (2 * x)) * Real.log (t : ℝ)) := by rw [Real.log_rpow ht_rpos]
      _ ≤ Real.exp (u : ℝ) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp 1) ^ u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (3 : ℝ) ^ u := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three u
  have hcomb : (x / 16) ^ u ≤ ((243 * (6 * 16384 / K) * 3 * 2 * 3) * x) ^ u := by
    calc (x / 16) ^ u
        ≤ M * (6 * max 1 ((r : ℝ) / (u : ℝ))) ^ u *
            ((Nat.choose (N + p) p : ℝ) ^ t) * (2 : ℝ) ^ u *
            (t : ℝ) ^ ((u : ℝ) / (2 * x)) := hcmp
      _ ≤ (243 : ℝ) ^ u * ((6 * 16384 / K) * x) ^ u * (3 : ℝ) ^ u * (2 : ℝ) ^ u * (3 : ℝ) ^ u := by
          gcongr
      _ = ((243 * (6 * 16384 / K) * 3 * 2 * 3) * x) ^ u := by
          rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
          congr 1; ring
  have hroot : x / 16 ≤ (243 * (6 * 16384 / K) * 3 * 2 * 3) * x :=
    le_of_pow_le_pow_left₀ (by omega) (by positivity) hcomb
  have hconst : (243 * (6 * 16384 / K) * 3 * 2 * 3 : ℝ) < 1 / 16 := by
    dsimp only [K]; norm_num
  nlinarith

/-- **Subcubic Closed-Neighborhood Coverage (`Astra #116 §6`, Theorem 6 / eq. (10)):**
Every nonempty finite loopless digraph `D` (digons and sinks allowed) of order `N` with at most
`N * d` arcs (`d ≥ 1`) has a 2-QK `Q` satisfying `N ≤ 2^600 * |B(Q)| * d^{1/3}`, i.e.,
`|B(Q)| ≥ 2^{-600} * N * d^{-1/3}`. -/
theorem subcubic_closedIn_coverage (D : HoleRotation.Digraph V) [Nonempty V] {d : ℕ} (hd : 1 ≤ d)
    (harcs : ∑ v : V, D.inDeg v ≤ Fintype.card V * d) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      (1 / (2 : ℝ) ^ (600 : ℕ)) * (Fintype.card V : ℝ) ≤
        ((D.closedIn Q).card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 3) := by
  change ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      (1 / subcubicConst) * (Fintype.card V : ℝ) ≤
        ((D.closedIn Q).card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 3)
  let N := Fintype.card V
  have hN_pos : 0 < N := Fintype.card_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let QKs : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter (D.IsQuasiKernel 2)
  have hQKs_ne : QKs.Nonempty := by
    obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
    exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ Q), hQ⟩⟩
  obtain ⟨Qmax, hQmax_mem, hQmax_max⟩ := QKs.exists_max_image (fun Q => (D.closedIn Q).card) hQKs_ne
  have hQmax_qk : D.IsQuasiKernel 2 Qmax := (Finset.mem_filter.mp hQmax_mem).2
  let r : ℕ := (D.closedIn Qmax).card
  have hr_max : ∀ Q, D.IsQuasiKernel 2 Q → (D.closedIn Q).card ≤ r := fun Q hQ =>
    hQmax_max Q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ Q), hQ⟩)
  have hr_pos : 1 ≤ r := by
    have hne : Qmax.Nonempty := qk_nonempty_of_nonempty Finset.univ_nonempty hQmax_qk
    rcases hne with ⟨q, hq⟩
    exact Finset.one_le_card.mpr ⟨q, D.mem_closedIn.mpr (Or.inl hq)⟩
  have hrr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  let x : ℝ := (N : ℝ) / (r : ℝ)
  have hN_eq : (N : ℝ) = x * (r : ℝ) := by dsimp only [x]; field_simp [hrr_pos.ne']
  have hgoal_of_x : x ≤ subcubicConst * (d : ℝ) ^ ((1 : ℝ) / 3) →
      ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
        (1 / subcubicConst) * (N : ℝ) ≤ ((D.closedIn Q).card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 3) := by
    intro hx_le
    refine ⟨Qmax, hQmax_qk, ?_⟩
    change (1 / subcubicConst) * (N : ℝ) ≤ (r : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 3)
    have hmul := mul_le_mul_of_nonneg_right hx_le hrr_pos.le
    rw [← hN_eq] at hmul
    have h2pos : 0 < subcubicConst := subcubicConst_pos
    have hdiv := div_le_div_of_nonneg_right hmul h2pos.le
    have hl : (N : ℝ) / subcubicConst = (1 / subcubicConst) * (N : ℝ) := by ring
    have hr' : subcubicConst * (d : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) / subcubicConst =
        (r : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 3) := by field_simp [h2pos.ne']
    linarith
  by_cases hx_small : x ≤ subcubicConst
  · apply hgoal_of_x
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
    nlinarith [subcubicConst_pos]
  by_cases hd_big : x ^ 3 ≤ (2 : ℝ) ^ (34 : ℕ) * (d : ℝ)
  · apply hgoal_of_x
    have h3 : x ^ 3 ≤ (subcubicConst * (d : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hd_rpos.le]
      have hexp : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
      rw [hexp, Real.rpow_one]
      have hpow : (2 : ℝ) ^ (34 : ℕ) ≤ subcubicConst ^ (3 : ℕ) := by
        have h1 : (2 : ℝ) ^ (34 : ℕ) ≤ subcubicConst := two_pow_le_subcubicConst (by omega)
        have h2 : (1 : ℝ) ≤ subcubicConst :=
          (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (0 : ℕ)).trans (two_pow_le_subcubicConst (by omega))
        calc (2 : ℝ) ^ (34 : ℕ) ≤ subcubicConst := h1
          _ = subcubicConst ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ subcubicConst ^ (3 : ℕ) := pow_le_pow_right₀ h2 (by omega)
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num)
      (mul_nonneg subcubicConst_pos.le (Real.rpow_nonneg hd_rpos.le _)) h3
  push Not at hx_small hd_big
  exfalso
  have hx32 : (32 : ℝ) ≤ x :=
    ((by norm_num : (32 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ)).trans (two_pow_le_subcubicConst (by omega))).trans hx_small.le
  have hx16 : (16 : ℝ) ≤ x := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  obtain ⟨H, hH_res, hH_34, hH_M⟩ := exists_low_maxQK_residual D hr_pos hr_max hx16
  have hrH : ∀ Q, D.IsQuasiKernelOn H 2 Q → (D.closedInOn H Q).card ≤ r := by
    intro Q hQ
    obtain ⟨Qlift, hQlift, hQsub, _⟩ := qk_lift_residual D hH_res hQ
    exact (Finset.card_le_card (D.closedInOn_mono hH_res.subset hQsub)).trans (hr_max Qlift hQlift)
  let t : ℕ := Nat.floor (x / 8)
  have ht_ge1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have hlt : x / 8 < (t : ℝ) + 1 := Nat.lt_floor_add_one (x / 8)
    rw [h0] at hlt; norm_num at hlt; linarith)
  have ht_ge : x / 16 ≤ (t : ℝ) := by have : x / 8 - 1 < (t : ℝ) := Nat.sub_one_lt_floor (x / 8); linarith
  have ht_le : (t : ℝ) ≤ x / 8 := Nat.floor_le (div_nonneg hx_pos.le (by norm_num))
  let j : ℕ := max 1 (Nat.floor ((N : ℝ) / (512 * (d : ℝ))))
  have hj_ge1 : 1 ≤ j := le_max_left _ _
  have hj_or : j = 1 ∨ (j : ℝ) ≤ (N : ℝ) / (512 * (d : ℝ)) := by
    by_cases h1 : Nat.floor ((N : ℝ) / (512 * (d : ℝ))) ≤ 1
    · left; dsimp only [j]; omega
    · right
      have hmax : j = Nat.floor ((N : ℝ) / (512 * (d : ℝ))) := by dsimp only [j]; omega
      rw [hmax]; exact Nat.floor_le (by positivity)
  let s : ℕ := Nat.ceil (x ^ 2 * (Real.log (2 * x)) ^ 3)
  have hlog2x_ge1 : (1 : ℝ) ≤ Real.log (2 * x) := by
    have h3 : Real.exp 1 ≤ 2 * x := exp_one_le_three.trans (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hs_ge1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by
    intro hs0
    have hle : x ^ 2 * (Real.log (2 * x)) ^ 3 ≤ (s : ℝ) := Nat.le_ceil _
    rw [hs0] at hle; norm_num at hle
    have : (1 : ℝ) ≤ x ^ 2 * (Real.log (2 * x)) ^ 3 := by
      have h1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ (Real.log (2 * x)) ^ 3 := one_le_pow₀ hlog2x_ge1
      nlinarith
    linarith)
  have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_ge1
  have hstep_choices : ∀ Fk : Finset V, IsResidualOf D H Fk → 5 * N ≤ 8 * Fk.card →
      let Choices := (maxQKFinset D Fk).filter (fun Q =>
        ∃ T : Finset V, T.card ≤ j ∧ T ⊆ Q ∧ Q = canonQK D Fk T ∧
          ∀ v ∈ T, s < D.inDegOn Fk v)
      ((x / 16) ^ j : ℝ) ≤ (Choices.card : ℝ) := by
    intro Fk hFk_res hFk_big Choices
    have hrFk : ∀ Q, D.IsQuasiKernelOn Fk 2 Q → (D.closedInOn Fk Q).card ≤ r := by
      intro Q hQ
      obtain ⟨Qlift, hQlift, hQsub, _⟩ := qk_lift_residual D hFk_res hQ
      exact (Finset.card_le_card (D.closedInOn_mono hFk_res.subset hQsub)).trans (hrH Qlift hQlift)
    have hMFk : Real.log ((maxQKFinset D Fk).card : ℝ) ≤ 288 * (r : ℝ) / x := by
      have hpos : (0 : ℝ) < ((maxQKFinset D Fk).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (maxQKFinset_nonempty D Fk)
      exact (Real.log_le_log hpos (by exact_mod_cast maxQK_card_mono_residual D hFk_res)).trans hH_M
    obtain ⟨G, hG_res, hG_deg, hG_cost⟩ := clear_low_deg_marks D Fk hr_pos (by linarith) hrFk hMFk
    have hcost_eighth := clearing_cost_le_eighth hr_pos hx_small.le hN_eq
    have hG_ge : (N : ℝ) / 4 ≤ (((Finset.univ : Finset V) ∩ G).card : ℝ) := by
      rw [Finset.univ_inter]
      have hsplit : Fk.card = (Fk \ G).card + G.card :=
        (Finset.card_sdiff_add_card_eq_card hG_res.subset).symm
      have hsplit_r : (Fk.card : ℝ) = ((Fk \ G).card : ℝ) + (G.card : ℝ) := by exact_mod_cast hsplit
      have hFk_r : 5 * (N : ℝ) ≤ 8 * (Fk.card : ℝ) := by exact_mod_cast hFk_big
      have hdel_le : ((Fk \ G).card : ℝ) ≤ (N : ℝ) / 8 := hG_cost.trans hcost_eighth
      linarith
    have harcs_G : (∑ v ∈ (Finset.univ : Finset V) ∩ G,
        D.inDegOn ((Finset.univ : Finset V) ∩ G) v : ℝ) ≤
        ((Finset.univ : Finset V).card : ℝ) * (d : ℝ) := by
      rw [Finset.univ_inter, Finset.card_univ]
      have hnat : ∑ v ∈ G, D.inDegOn G v ≤ Fintype.card V * d := by
        calc ∑ v ∈ G, D.inDegOn G v
            ≤ ∑ v ∈ G, D.inDeg v :=
                Finset.sum_le_sum fun v _ => D.inDegOn_mono (Finset.subset_univ G) v
          _ ≤ ∑ v : V, D.inDeg v := Finset.sum_le_sum_of_subset (Finset.subset_univ G)
          _ ≤ Fintype.card V * d := harcs
      exact_mod_cast hnat
    have hmarkQ : ∀ Q ∈ maxQKFinset D Fk,
        (((Finset.univ : Finset V) ∩ D.closedInOn Fk Q).card : ℝ) ≤ (r : ℝ) := by
      intro Q hQ
      rw [Finset.univ_inter]
      exact_mod_cast hrFk Q (mem_maxQKFinset.mp hQ).1
    have hj_or' : j = 1 ∨ (j : ℝ) ≤ ((Finset.univ : Finset V).card : ℝ) / (512 * (d : ℝ)) := by
      rw [Finset.card_univ]; exact hj_or
    have hcc := counting_choices_lemma D hG_res Finset.univ_nonempty
      (by exact_mod_cast hd) hrr_pos hj_ge1 hG_ge harcs_G hmarkQ hj_or'
    rw [Finset.card_univ] at hcc
    have hsub : (maxQKFinset D Fk).filter (fun Q =>
        ∃ T : Finset V, T ⊆ G ∧ T.card ≤ j ∧ T ⊆ Q ∧ Q = canonQK D Fk T) ⊆ Choices := by
      intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQmax, T, hTG, hTcard, hTQ, hQcan⟩
      exact Finset.mem_filter.mpr ⟨hQmax, ⟨T, hTcard, hTQ, hQcan, fun v hvT => hG_deg v (hTG hvT)⟩⟩
    have hsub_r : (((maxQKFinset D Fk).filter (fun Q =>
        ∃ T : Finset V, T ⊆ G ∧ T.card ≤ j ∧ T ⊆ Q ∧ Q = canonQK D Fk T)).card : ℝ) ≤
        (Choices.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hxr : (N : ℝ) / (16 * (r : ℝ)) = x / 16 := by dsimp only [x]; ring
    rw [hxr] at hcc
    exact hcc.trans hsub_r
  have hs_lt_r : s < r := by
    have hH_58 : 5 * N ≤ 8 * H.card := by omega
    have hch := hstep_choices H IsResidualOf.refl hH_58
    let C₀ := (maxQKFinset D H).filter (fun Q =>
      ∃ T : Finset V, T.card ≤ j ∧ T ⊆ Q ∧ Q = canonQK D H T ∧
        ∀ v ∈ T, s < D.inDegOn H v)
    have hC_gt1 : 1 < C₀.card := by
      have h1 : (1 : ℝ) < (x / 16) ^ j := by
        have h2j : (2 : ℝ) ≤ (x / 16) ^ j := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj_ge1
            _ ≤ (x / 16) ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) j
        linarith
      exact_mod_cast (lt_of_lt_of_le h1 hch)
    obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hne⟩ := Finset.one_lt_card.mp hC_gt1
    rcases Finset.mem_filter.mp hQ₁ with ⟨hQ₁m, T₁, _, hT₁Q, hQ₁c, hT₁deg⟩
    rcases Finset.mem_filter.mp hQ₂ with ⟨hQ₂m, T₂, _, hT₂Q, hQ₂c, hT₂deg⟩
    have hex_ne : ∃ Q ∈ maxQKFinset D H, ∃ T : Finset V, T.Nonempty ∧ T ⊆ Q ∧
        ∀ v ∈ T, s < D.inDegOn H v := by
      by_cases h1 : T₁.Nonempty
      · exact ⟨Q₁, hQ₁m, T₁, h1, hT₁Q, hT₁deg⟩
      · have hT₁0 : T₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
        by_cases h2 : T₂.Nonempty
        · exact ⟨Q₂, hQ₂m, T₂, h2, hT₂Q, hT₂deg⟩
        · have hT₂0 : T₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
          exact absurd (by rw [hQ₁c, hQ₂c, hT₁0, hT₂0]) hne
    rcases hex_ne with ⟨Q, hQm, T, ⟨v, hvT⟩, hTQ, hTdeg⟩
    have hsub : D.inNbrsOn H v ⊆ D.closedInOn H Q := by
      intro w hw
      rcases D.mem_inNbrsOn.mp hw with ⟨hwH, hwv⟩
      exact D.mem_closedInOn.mpr ⟨hwH, Or.inr ⟨v, hTQ hvT, hwv⟩⟩
    have hle1 : D.inDegOn H v ≤ (D.closedInOn H Q).card := Finset.card_le_card hsub
    have hle2 : (D.closedInOn H Q).card ≤ r := hrH Q (mem_maxQKFinset.mp hQm).1
    have hgt : s < D.inDegOn H v := hTdeg v hvT
    omega
  let P : ℕ → Finset V → Prop := fun k Fk =>
    IsResidualOf D H Fk ∧ H.card ≤ Fk.card + k * r
  let ValidStep : Finset V → Finset V → Prop := fun Fk Q =>
    ∃ T : Finset V, T.card ≤ j ∧ T ⊆ Q ∧ Q = canonQK D Fk T ∧ ∀ v ∈ T, s ≤ D.inDegOn Fk v
  have htr_le : 8 * (t * r) ≤ N := by
    have h1 : (8 * (t * r : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; rw [hN_eq]; nlinarith
    exact_mod_cast h1
  obtain ⟨ValidSeq, hValidSpec, hValidCard⟩ := seq_tree_card_ge D H t P ValidStep ((x / 16) ^ j)
    (pow_nonneg (div_nonneg hx_pos.le (by norm_num)) j) ⟨IsResidualOf.refl, by simp⟩ (fun k hk Fk ⟨hFk_res, hFk_card⟩ => by
      have hFk_58 : 5 * N ≤ 8 * Fk.card := by
        have : k * r ≤ t * r := Nat.mul_le_mul_right r hk.le
        omega
      have hFk_ne : Fk.Nonempty := Finset.card_pos.mp (by omega)
      have hch := hstep_choices Fk hFk_res hFk_58
      refine ⟨(maxQKFinset D Fk).filter (fun Q =>
        ∃ T : Finset V, T.card ≤ j ∧ T ⊆ Q ∧ Q = canonQK D Fk T ∧
          ∀ v ∈ T, s < D.inDegOn Fk v), ?_, hch⟩
      intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQm, T, hTcard, hTQ, hQcan, hTdeg⟩
      have hQmax := mem_maxQKFinset.mp hQm
      obtain ⟨Qlift, hQlift, hQsub, _⟩ := qk_lift_residual D hFk_res hQmax.1
      have hBQ_le : (D.closedInOn Fk Q).card ≤ r :=
        (Finset.card_le_card (D.closedInOn_mono hFk_res.subset hQsub)).trans (hrH Qlift hQlift)
      have hsplit : Fk.card = (Fk \ D.closedInOn Fk Q).card + (D.closedInOn Fk Q).card :=
        (Finset.card_sdiff_add_card_eq_card (D.closedInOn_subset Fk Q)).symm
      refine ⟨hQm, qk_nonempty_of_nonempty hFk_ne hQmax.1,
        ⟨T, hTcard, hTQ, hQcan, fun v hv => (hTdeg v hv).le⟩,
        IsResidualOf.step hFk_res hQmax.1.1 hQmax.1.2.1, ?_⟩
      have : (k + 1) * r = k * r + r := by ring
      omega)
  let p : ℕ := Nat.ceil ((r : ℝ) / (s : ℝ) * Real.log (2 * x))
  have hp_ge_real : (r : ℝ) / (s : ℝ) * Real.log (2 * x) ≤ (p : ℝ) := Nat.le_ceil _
  have hp_ge1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by
    intro hp0
    rw [hp0] at hp_ge_real; norm_num at hp_ge_real
    have h1 : (1 : ℝ) ≤ (r : ℝ) / (s : ℝ) := by
      rw [one_le_div hs_rpos]; exact_mod_cast hs_lt_r.le
    nlinarith)
  have hp_le : (p : ℝ) ≤ 2 * ((r : ℝ) / (s : ℝ) * Real.log (2 * x)) := by
    have hlt : (p : ℝ) < (r : ℝ) / (s : ℝ) * Real.log (2 * x) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (div_nonneg hrr_pos.le hs_rpos.le) (by linarith))
    have hge1 : (1 : ℝ) ≤ (r : ℝ) / (s : ℝ) * Real.log (2 * x) := by
      have h1 : (1 : ℝ) ≤ (r : ℝ) / (s : ℝ) := by
        rw [one_le_div hs_rpos]; exact_mod_cast hs_lt_r.le
      nlinarith
    linarith
  have hexp_p : Real.exp (- ((p : ℝ) * (s : ℝ)) / (r : ℝ)) ≤ 1 / (2 * x) := by
    have hps : Real.log (2 * x) ≤ ((p : ℝ) * (s : ℝ)) / (r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hp_ge_real (div_nonneg hs_rpos.le hrr_pos.le)
      have hl : ((r : ℝ) / (s : ℝ) * Real.log (2 * x)) * ((s : ℝ) / (r : ℝ)) = Real.log (2 * x) := by
        field_simp [hs_rpos.ne', hrr_pos.ne']
      have hr' : (p : ℝ) * ((s : ℝ) / (r : ℝ)) = ((p : ℝ) * (s : ℝ)) / (r : ℝ) := by ring
      linarith
    have hneg : - ((p : ℝ) * (s : ℝ)) / (r : ℝ) ≤ - Real.log (2 * x) := by
      rw [neg_div]; linarith
    calc Real.exp (- ((p : ℝ) * (s : ℝ)) / (r : ℝ))
        ≤ Real.exp (- Real.log (2 * x)) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log (2 * x)))⁻¹ := Real.exp_neg _
      _ = 1 / (2 * x) := by rw [Real.exp_log (mul_pos (by norm_num) hx_pos), one_div]
  have hhigh := high_indeg_records_bound D H ht_ge1 hj_ge1 hr_pos (by linarith) hrH hexp_p ValidSeq
    (fun Q hQ => by
      obtain ⟨hQseq, _, hQval⟩ := hValidSpec Q hQ
      refine ⟨hQseq, ?_⟩
      choose T hT using hQval
      exact ⟨T, hT⟩)
  have hlow : (x / 16) ^ (t * j) ≤ (ValidSeq.card : ℝ) := by
    rw [mul_comm, pow_mul]; exact hValidCard
  have hj_ge : (N : ℝ) / (1024 * (d : ℝ)) ≤ (j : ℝ) := by
    have := half_le_max_one_floor ((N : ℝ) / (512 * (d : ℝ)))
    have heq : (N : ℝ) / (512 * (d : ℝ)) / 2 = (N : ℝ) / (1024 * (d : ℝ)) := by ring
    rw [heq] at this; exact this
  have hM_pos : (0 : ℝ) < ((maxQKFinset D H).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (maxQKFinset_nonempty D H)
  exact subcubic_factors_contradiction hr_pos hd ht_ge1 hj_ge1 hs_ge1 hp_ge1
    hx_small hd_big hN_eq hM_pos hH_M ht_ge ht_le hj_ge
    (Nat.le_ceil _) (Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg hx_pos.le 2) (pow_nonneg (by linarith) 3)))
    hp_ge_real hp_le (hlow.trans hhigh)

/-! ### Part 6.4: Induced Coverage, Geometric Decay, and All-Degree Subcubic Savings -/

omit [Fintype V] in
/-- Induced-subset version of eq. (10): any nonempty subset `S` with at most `|S| * d` internal
arcs has a 2-QK `R` of `D[S]` covering at least `2^{-600} * |S| * d^{-1/3}` vertices of `S`. -/
private lemma subcubic_closedIn_coverage_on (D : HoleRotation.Digraph V) (S : Finset V)
    (hS : S.Nonempty) {d : ℕ} (hd : 1 ≤ d)
    (harcs : ∑ v ∈ S, D.inDegOn S v ≤ S.card * d) :
    ∃ R : Finset V, D.IsQuasiKernelOn S 2 R ∧
      (1 / subcubicConst) * (S.card : ℝ) ≤
        ((D.closedInOn S R).card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 3) := by
  let Dsub : HoleRotation.Digraph {v : V // v ∈ S} := D.induce (· ∈ S)
  have : Nonempty {v : V // v ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hcard_eq : Fintype.card {v : V // v ∈ S} = S.card := Fintype.card_coe S
  have hdeg_eq : ∀ u : {v : V // v ∈ S}, Dsub.inDeg u = D.inDegOn S u.1 := by
    intro u
    unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      exact D.mem_inNbrsOn.mpr ⟨w.2, (Dsub.mem_inNbrsOn.mp hw).2⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro x hx
      rcases D.mem_inNbrsOn.mp hx with ⟨hxS, hxu⟩
      exact ⟨⟨x, hxS⟩, Dsub.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hxu⟩, rfl⟩
  have harcs_sub : ∑ u : {v : V // v ∈ S}, Dsub.inDeg u ≤ Fintype.card {v : V // v ∈ S} * d := by
    rw [hcard_eq]
    have hsum : ∑ u : {v : V // v ∈ S}, Dsub.inDeg u = ∑ v ∈ S, D.inDegOn S v := by
      calc ∑ u : {v : V // v ∈ S}, Dsub.inDeg u
          = ∑ u : {v : V // v ∈ S}, D.inDegOn S u.1 := Finset.sum_congr rfl fun u _ => hdeg_eq u
        _ = ∑ v ∈ S, D.inDegOn S v := Finset.sum_coe_sort S (fun v => D.inDegOn S v)
    rw [hsum]; exact harcs
  obtain ⟨Qsub, hQsub_qk, hQsub_cov⟩ := subcubic_closedIn_coverage Dsub hd harcs_sub
  let R : Finset V := Qsub.image Subtype.val
  have hRS : R ⊆ S := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hR_ind : D.IsIndep R := by
    intro a ha b hb hadj
    rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
    exact hQsub_qk.2.1 u hu w hw hadj
  have hmem_closed : ∀ u : {v : V // v ∈ S},
      u ∈ Dsub.closedIn Qsub ↔ u.1 ∈ D.closedInOn S R := by
    intro u
    simp only [Dsub.mem_closedIn, D.mem_closedInOn, u.2, true_and, R, Finset.mem_image]
    constructor
    · rintro (hu | ⟨w, hw, huw⟩)
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨w.1, ⟨w, hw, rfl⟩, huw⟩
    · rintro (⟨w, hw, heq⟩ | ⟨x, ⟨w, hw, rfl⟩, hux⟩)
      · exact Or.inl (Subtype.ext heq ▸ hw)
      · exact Or.inr ⟨w, hw, hux⟩
  have hR_abs : S ⊆ D.iterClosedInOn S 2 R := by
    intro v hvS
    have hv2 := hQsub_qk.2.2 (Finset.mem_univ ⟨v, hvS⟩)
    rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, Dsub.mem_closedInOn] at hv2
    rcases hv2.2 with hv1 | ⟨w, hw1, hvw⟩
    · have hv1' : ⟨v, hvS⟩ ∈ Dsub.closedIn Qsub := by
        simpa [HoleRotation.Digraph.iterClosedIn_one] using
          (show ⟨v, hvS⟩ ∈ Dsub.iterClosedIn 1 Qsub from hv1)
      have hvR1 : v ∈ D.iterClosedInOn S 1 R := by
        rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
          Finset.inter_eq_right.mpr hRS]
        exact (hmem_closed ⟨v, hvS⟩).mp hv1'
      exact D.iterClosedInOn_mono_step S (by omega : 1 ≤ 2) R hvR1
    · have hw1' : w ∈ Dsub.closedIn Qsub := by
        simpa [HoleRotation.Digraph.iterClosedIn_one] using
          (show w ∈ Dsub.iterClosedIn 1 Qsub from hw1)
      have hwR1 : w.1 ∈ D.iterClosedInOn S 1 R := by
        rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
          Finset.inter_eq_right.mpr hRS]
        exact (hmem_closed w).mp hw1'
      rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn]
      exact D.mem_closedInOn.mpr ⟨hvS, Or.inr ⟨w.1, hwR1, hvw⟩⟩
  have hB_card : (D.closedInOn S R).card = (Dsub.closedIn Qsub).card := by
    symm
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu; exact (hmem_closed u).mp hu
    · intro a _ b _ h; exact Subtype.ext h
    · intro x hx
      have hxS : x ∈ S := (D.mem_closedInOn.mp hx).1
      exact ⟨⟨x, hxS⟩, (hmem_closed ⟨x, hxS⟩).mpr hx, rfl⟩
  rw [hcard_eq, ← hB_card] at hQsub_cov
  exact ⟨R, ⟨hRS, hR_ind, hR_abs⟩, hQsub_cov⟩

/-- **PRIORITY #4 (`Astra #116 §6.4`, `HoleRotation.Digraph` form):**
For every finite sink-free digraph `D` (digons allowed, unbounded `Δ⁺`!) with `Δ⁻(D) ≤ d`
(`d ≥ 1`), there exists a 2-QK `Q` achieving superlinear-in-`1/d` savings:
`(n - |Q|) ≥ 2^{-601} * n / (d^{1/3} * log(2d))`. -/
theorem all_degree_es_qk_subcubic_savings_hr (D : HoleRotation.Digraph V) {d : ℕ} (hd : 1 ≤ d)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      (1 / (2 : ℝ) ^ (601 : ℕ)) * (Fintype.card V : ℝ) ≤
        ((Fintype.card V - Q.card : ℕ) : ℝ) *
          ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ))) := by
  let N := Fintype.card V
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd13_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hlog2d_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (d : ℝ)) := by
    have h2le : (2 : ℝ) ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact half_le_log_two.trans (Real.log_le_log (by norm_num) h2le)
  have hfactor_pos : (0 : ℝ) < (d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ)) := by positivity
  obtain ⟨Q, hQ, hQ_min⟩ := exists_min_qk D
  obtain ⟨P, w, hPQ, hP_le_A, hw_F, hEq1, hDegBound, hPrune⟩ :=
    min_qk_pruning_engine D hsf hΔ hQ hQ_min
  let A : Finset V := D.inNbrsSet Q
  have hP_le_A' : P.card ≤ A.card := hP_le_A
  let F : Finset V := Finset.univ \ D.closedIn Q
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  have hQ_disj_A : Disjoint Q A := by
    rw [Finset.disjoint_left]
    intro v hvQ hvA
    rcases (Finset.mem_filter.mp hvA).2 with ⟨q, hqQ, hvq⟩
    exact hQ.2.1 v hvQ q hqQ hvq
  have hclosed_eq : D.closedIn Q = Q ∪ A := by
    ext v
    simp only [D.mem_closedIn, Finset.mem_union, A, HoleRotation.Digraph.inNbrsSet,
      HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hN_part : N = Q.card + A.card + F.card := by
    have h1 : F.card + (D.closedIn Q).card = N := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (D.closedIn Q))
      rw [Finset.card_univ] at this
      exact this
    rw [hclosed_eq, Finset.card_union_of_disjoint hQ_disj_A] at h1
    omega
  have hF_split : F.card = T.card + Z.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => 0 < w v) F)
    dsimp only [Z, T] at this ⊢; omega
  have hsum_w_T : ∑ v ∈ T, w v = L + T.card := by
    have h1 : L + ∑ _v ∈ T, 1 = ∑ v ∈ T, w v := by
      dsimp only [L]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hvT => ?_
      have : 1 ≤ w v := (Finset.mem_filter.mp hvT).2
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_w_F : ∑ v ∈ F, w v = Q.card - P.card := by
    have h1 : ∑ v ∈ F, w v = ∑ v ∈ T, w v := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ F) fun v hvF hvT => ?_
      by_contra hne
      exact hvT (Finset.mem_filter.mpr ⟨hvF, Nat.pos_of_ne_zero hne⟩)
    rw [h1, hsum_w_T]
    have hQP : P.card ≤ Q.card := Finset.card_le_card hPQ
    change N + L = 2 * Q.card + (Z.card + (A.card - P.card)) at hEq1
    omega
  have hw_le_d : ∀ v ∈ F, w v ≤ d := by
    intro v hvF
    by_cases h2 : 2 ≤ w v
    · have := hDegBound v hvF h2; omega
    · omega
  have hC₀_pos : 0 < subcubicConst := subcubicConst_pos
  let denom : ℝ := subcubicConst * (d : ℝ) ^ ((1 : ℝ) / 3)
  have hdenom_pos : 0 < denom := by positivity
  let k : ℕ := Nat.ceil (denom * Real.log (2 * (d : ℝ)))
  have hdecay : ∀ m : ℕ, ∃ S : Finset V, IsResidualOf D F S ∧
      (S.card : ℝ) ≤ (F.card : ℝ) * Real.exp (- (m : ℝ) / denom) ∧
      ∑ v ∈ F \ S, w v ≤ m * F.card := by
    intro m
    induction m with
    | zero =>
      exact ⟨F, IsResidualOf.refl, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨S, hS_res, hS_card, hS_wt⟩ := ih
      by_cases hSne : S.Nonempty
      · have harcs_S : ∑ v ∈ S, D.inDegOn S v ≤ S.card * d := by
          calc ∑ v ∈ S, D.inDegOn S v
              ≤ ∑ v ∈ S, D.inDeg v :=
                  Finset.sum_le_sum fun v _ => D.inDegOn_mono (Finset.subset_univ S) v
            _ ≤ ∑ _v ∈ S, d := Finset.sum_le_sum fun v _ => hΔ v
            _ = S.card * d := by rw [Finset.sum_const, smul_eq_mul]
        obtain ⟨R, hR_qk, hR_cov⟩ := subcubic_closedIn_coverage_on D S hSne hd harcs_S
        let B := D.closedInOn S R
        let S' := S \ B
        have hstep : IsResidualOf D F S' := IsResidualOf.step hS_res hR_qk.1 hR_qk.2.1
        have hB_ge : (S.card : ℝ) / denom ≤ (B.card : ℝ) := by
          rw [div_le_iff₀ hdenom_pos]
          have h1 := mul_le_mul_of_nonneg_left hR_cov hC₀_pos.le
          have hl : subcubicConst * ((1 / subcubicConst) * (S.card : ℝ)) = (S.card : ℝ) := by
            field_simp [hC₀_pos.ne']
          have hr' : subcubicConst * ((B.card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 3)) = (B.card : ℝ) * denom := by
            dsimp only [denom]; ring
          linarith
        have hS'_card : (S'.card : ℝ) ≤ (F.card : ℝ) * Real.exp (- ((m + 1 : ℕ) : ℝ) / denom) := by
          have hsplit : S.card = S'.card + B.card :=
            (Finset.card_sdiff_add_card_eq_card (D.closedInOn_subset S R)).symm
          have hsplit_r : (S.card : ℝ) = (S'.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hsplit
          have hexp1 : 1 - 1 / denom ≤ Real.exp (- 1 / denom) := by
            have := Real.add_one_le_exp (- (1 / denom))
            rw [neg_div]; linarith
          calc (S'.card : ℝ)
              = (S.card : ℝ) - (B.card : ℝ) := by linarith
            _ ≤ (S.card : ℝ) - (S.card : ℝ) / denom := by linarith
            _ = (S.card : ℝ) * (1 - 1 / denom) := by ring
            _ ≤ (S.card : ℝ) * Real.exp (- 1 / denom) :=
                mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg S.card)
            _ ≤ ((F.card : ℝ) * Real.exp (- (m : ℝ) / denom)) * Real.exp (- 1 / denom) :=
                mul_le_mul_of_nonneg_right hS_card (Real.exp_pos _).le
            _ = (F.card : ℝ) * (Real.exp (- (m : ℝ) / denom) * Real.exp (- 1 / denom)) := by ring
            _ = (F.card : ℝ) * Real.exp (- ((m + 1 : ℕ) : ℝ) / denom) := by
                rw [← Real.exp_add]; congr 2; push_cast; ring
        obtain ⟨Rlift, hRlift, hRsub, _⟩ := qk_lift_residual D hS_res hR_qk
        have hB_wt : ∑ v ∈ B, w v ≤ F.card := by
          have hB_sub : B ⊆ D.closedInOn F Rlift := D.closedInOn_mono hS_res.subset hRsub
          have hsum_le : ∑ v ∈ B, w v ≤ ∑ v ∈ T ∩ D.closedInOn F Rlift, w v := by
            calc ∑ v ∈ B, w v
                = ∑ v ∈ B.filter (fun v => 0 < w v), w v := by
                    symm
                    refine Finset.sum_subset (Finset.filter_subset _ B) fun v _ hv => ?_
                    by_contra hne
                    exact hv (Finset.mem_filter.mpr ⟨by assumption, Nat.pos_of_ne_zero hne⟩)
              _ ≤ ∑ v ∈ T ∩ D.closedInOn F Rlift, w v := by
                    refine Finset.sum_le_sum_of_subset fun v hv => ?_
                    rcases Finset.mem_filter.mp hv with ⟨hvB, hwpos⟩
                    exact Finset.mem_inter.mpr
                      ⟨Finset.mem_filter.mpr ⟨hw_F v hwpos, hwpos⟩, hB_sub hvB⟩
          have h6 : ∑ v ∈ T ∩ D.closedInOn F Rlift, w v ≤ Rlift.card := (hPrune Rlift hRlift).2
          have hR_le_F : Rlift.card ≤ F.card := Finset.card_le_card hRlift.1
          omega
        have hS'_wt : ∑ v ∈ F \ S', w v ≤ (m + 1) * F.card := by
          have hsub : F \ S' ⊆ (F \ S) ∪ B := by
            intro v hv
            rcases Finset.mem_sdiff.mp hv with ⟨hvF, hvNotS'⟩
            by_cases hvS : v ∈ S
            · by_cases hvB : v ∈ B
              · exact Finset.mem_union_right _ hvB
              · exact absurd (Finset.mem_sdiff.mpr ⟨hvS, hvB⟩) hvNotS'
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvF, hvS⟩)
          have h1 : ∑ v ∈ F \ S', w v ≤ ∑ v ∈ (F \ S) ∪ B, w v :=
            Finset.sum_le_sum_of_subset hsub
          have h2 : ∑ v ∈ (F \ S) ∪ B, w v ≤ (∑ v ∈ F \ S, w v) + ∑ v ∈ B, w v := by
            have := Finset.sum_union_inter (s₁ := F \ S) (s₂ := B) (f := w)
            omega
          have : (m + 1) * F.card = m * F.card + F.card := by ring
          omega
        exact ⟨S', hstep, hS'_card, hS'_wt⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        refine ⟨∅, hS_res, by simp; positivity, ?_⟩
        calc ∑ v ∈ F \ ∅, w v ≤ m * F.card := hS_wt
          _ ≤ (m + 1) * F.card := Nat.mul_le_mul_right F.card (Nat.le_succ m)
  obtain ⟨Sk, hSk_res, hSk_card, hSk_wt⟩ := hdecay k
  have hSk_le_Fd : (Sk.card : ℝ) ≤ (F.card : ℝ) / (d : ℝ) := by
    have hk_ge : denom * Real.log (2 * (d : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
    have hneg : - (k : ℝ) / denom ≤ - Real.log (2 * (d : ℝ)) := by
      have h1 : Real.log (2 * (d : ℝ)) ≤ (k : ℝ) / denom := (le_div_iff₀ hdenom_pos).mpr (by linarith)
      rw [neg_div]; linarith
    have hexp_le : Real.exp (- (k : ℝ) / denom) ≤ 1 / (d : ℝ) := by
      calc Real.exp (- (k : ℝ) / denom)
          ≤ Real.exp (- Real.log (2 * (d : ℝ))) := Real.exp_le_exp.mpr hneg
        _ = (2 * (d : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ ≤ (d : ℝ)⁻¹ := inv_anti₀ hd_rpos (by linarith)
        _ = 1 / (d : ℝ) := (one_div _).symm
    calc (Sk.card : ℝ)
        ≤ (F.card : ℝ) * Real.exp (- (k : ℝ) / denom) := hSk_card
      _ ≤ (F.card : ℝ) * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg F.card)
      _ = (F.card : ℝ) / (d : ℝ) := by ring
  have hSk_wt_rem : (∑ v ∈ Sk, w v : ℝ) ≤ (F.card : ℝ) := by
    have hnat : ∑ v ∈ Sk, w v ≤ Sk.card * d := by
      calc ∑ v ∈ Sk, w v
          ≤ ∑ _v ∈ Sk, d := Finset.sum_le_sum fun v hv => hw_le_d v (hSk_res.subset hv)
        _ = Sk.card * d := by rw [Finset.sum_const, smul_eq_mul]
    have hreal : (∑ v ∈ Sk, w v : ℝ) ≤ (Sk.card : ℝ) * (d : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hSk_le_Fd hd_rpos.le
    rw [div_mul_cancel₀ _ hd_rpos.ne'] at hmul
    linarith
  have hQP_le : ((Q.card - P.card : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * (F.card : ℝ) := by
    have hsplit : ∑ v ∈ F, w v = (∑ v ∈ F \ Sk, w v) + ∑ v ∈ Sk, w v := by
      have hd' : Disjoint (F \ Sk) Sk := Finset.sdiff_disjoint
      rw [← Finset.sum_union hd', Finset.sdiff_union_of_subset hSk_res.subset]
    rw [hsum_w_F] at hsplit
    have hsplit_r : ((Q.card - P.card : ℕ) : ℝ) =
        (∑ v ∈ F \ Sk, w v : ℝ) + (∑ v ∈ Sk, w v : ℝ) := by exact_mod_cast hsplit
    have hwt_r : (∑ v ∈ F \ Sk, w v : ℝ) ≤ (k : ℝ) * (F.card : ℝ) := by exact_mod_cast hSk_wt
    linarith
  have hN_le_k2 : (N : ℝ) ≤ ((k : ℝ) + 2) * ((N - Q.card : ℕ) : ℝ) := by
    have hNsub : N - Q.card = A.card + F.card := by omega
    have hQP : P.card ≤ Q.card := Finset.card_le_card hPQ
    have hN_nat : N ≤ (Q.card - P.card) + 2 * A.card + F.card := by omega
    have hN_r : (N : ℝ) ≤ ((Q.card - P.card : ℕ) : ℝ) + 2 * (A.card : ℝ) + (F.card : ℝ) := by
      exact_mod_cast hN_nat
    rw [hNsub]
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) F.card]
  have hk2_le : (k : ℝ) + 2 ≤ (2 * subcubicConst) * ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ))) := by
    have hk_lt : (k : ℝ) < denom * Real.log (2 * (d : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hdenom_pos.le (show (0 : ℝ) ≤ Real.log (2 * (d : ℝ)) by linarith))
    have hbig : (3 : ℝ) ≤ denom * Real.log (2 * (d : ℝ)) := by
      have hc3 : (6 : ℝ) ≤ subcubicConst :=
        (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ)).trans (two_pow_le_subcubicConst (by omega))
      have h1 : (6 : ℝ) ≤ denom := by dsimp only [denom]; nlinarith
      nlinarith
    have h2eq : (2 * subcubicConst) * ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ))) =
        2 * (denom * Real.log (2 * (d : ℝ))) := by
      dsimp only [denom]; ring
    linarith
  have hN_final : (N : ℝ) ≤ ((2 * subcubicConst) * ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ)))) *
      ((N - Q.card : ℕ) : ℝ) :=
    hN_le_k2.trans (mul_le_mul_of_nonneg_right hk2_le (Nat.cast_nonneg _))
  have h601_pos : 0 < 2 * subcubicConst := mul_pos (by norm_num) hC₀_pos
  have hdiv := div_le_div_of_nonneg_right hN_final h601_pos.le
  have hl : (N : ℝ) / (2 * subcubicConst) = (1 / (2 * subcubicConst)) * (N : ℝ) := by ring
  have hr' : (2 * subcubicConst) * ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ))) *
      ((N - Q.card : ℕ) : ℝ) / (2 * subcubicConst) =
      ((N - Q.card : ℕ) : ℝ) * ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ))) := by
    field_simp [h601_pos.ne']
  have hfinal_sub : (1 / (2 * subcubicConst)) * (N : ℝ) ≤
      ((N - Q.card : ℕ) : ℝ) * ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ))) := by
    linarith
  have h601_eq : (2 : ℝ) ^ (601 : ℕ) = 2 * subcubicConst := by
    unfold subcubicConst
    rw [show (601 : ℕ) = 1 + 600 by rfl, pow_add, pow_one]
  refine ⟨Q, hQ, ?_⟩
  rw [h601_eq]
  exact hfinal_sub

/-- **PRIORITY #4 (`Astra #116 §6.4`, `DPCG` / `Coverage.q2` form):**
Every finite loopless sink-free digraph `D : DPCG.SimpleDigraph V` (digons allowed, unbounded `Δ⁺`!)
with `Δ⁻(D) ≤ d` (`d ≥ 1`) satisfies the superlinear-in-`1/d` Erdős–Székely savings bound
`(n - q₂(D)) ≥ 2^{-601} * n / (d^{1/3} * log(2d))`. -/
theorem all_degree_es_qk_subcubic_savings [DecidableEq V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] {d : ℕ} (hd : 1 ≤ d)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ d) :
    (1 / (2 : ℝ) ^ (601 : ℕ)) * (Fintype.card V : ℝ) ≤
      ((Fintype.card V - (dpcgToCov D).q2 : ℕ) : ℝ) *
        ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ))) := by
  have hΔ_hr : ∀ v : V, (dpcgToHR D).inDeg v ≤ d := by
    intro v
    have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
      ext u
      simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
    dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
    rw [heq]; exact hΔ v
  obtain ⟨Q, hQ, hbound⟩ :=
    all_degree_es_qk_subcubic_savings_hr (dpcgToHR D) hd
      ((dpcgToHR_isSinkFree_iff D).mpr hsf) hΔ_hr
  have hq_le : (dpcgToCov D).q2 ≤ Q.card :=
    (dpcgToCov D).q2_le_of_isQuasiKernel ((hrToCov_isQuasiKernel_iff (dpcgToHR D) Q).mpr hQ)
  have hsub_le : Fintype.card V - Q.card ≤ Fintype.card V - (dpcgToCov D).q2 :=
    Nat.sub_le_sub_left hq_le (Fintype.card V)
  have hlog2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) := by
    have : (1 : ℝ) ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact Real.log_nonneg this
  have hfac_nn : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) hlog2d_nn
  exact hbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsub_le) hfac_nn)

end AllDegreeSubcubicSavings

end DATG.Targets.ES.IndegreeFive
