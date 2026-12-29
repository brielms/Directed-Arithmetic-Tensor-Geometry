/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.DPCG
import DATG.Core.Bridges
import DATG.Core.PlanarDuality
import DATG.Targets.ES.TotalBipartite
import DATG.Targets.ES.IndegreeFive
import DATG.Targets.ES.RenormalizationClosures

/-!
# DATG.Targets.ES.BrooksAndPlanar — All-`d` Brooks Even-Color Pairing, Planar Digon Closures & Bipartite Lex Amplification

Formalizes Carbon #3 Attacks 2 and 3 for the Erdős–Székely quasi-kernel conjecture (`ES-QK`),
allowing arbitrary digons and using zero Four-Color Theorem assumptions:

1. **Theorem 2.1 (`brooks_even_color_pairing_kp_bound`, `deltaIn_le_five_vQK_le_five_sevenths`,
   `deltaIn_le_six_vQK_le_241_315`):**
   Degree-sensitive Brooks even-color pairing + regular `(2r + 1)`-tournament transitive-triple
   kernel-perfect cover `kappaBrooksDeg r d` for every `r ≥ 3`, yielding unconditional
   `Δ⁻(D) ≤ d ⇒ v_QK(D) ≤ 1 - kappaBrooks (d - 1)` for all `d ≥ 4`, and in particular
   `Δ⁻(D) ≤ 5 ⇒ v_QK(D) ≤ 5 / 7` and `Δ⁻(D) ≤ 6 ⇒ v_QK(D) ≤ 241 / 315`.
2. **Theorem 2.2 (`deltaIn_le_four_fiveColorable_vQK_le_three_fifths`):**
   Every sink-free loopless digraph with `Δ⁻(D) ≤ 4` and either `Δ⁺(D) ≤ 2` or `MAD(U(D)) < 5`
   satisfies `v_QK(D) ≤ 3 / 5 < 19 / 30`.
3. **Theorem 3.1 (`chromatic_heaviest_pair_halfCov_ge`):**
   For every properly `k`-colorable loopless digraph (`k ≥ 1`, sinks & digons allowed),
   `γ_cov^(1/2)(D) ≥ alphaHalfCov k`, with exact closed forms `alphaHalfCov (2m) = (1 - 2^{-m}) / m`
   and `alphaHalfCov (2m + 1) = (2 - 3 * 2^{-(m + 1)}) / (2m + 1)`, exporting `alphaHalfCov 3 = 5 / 12`
   and `alphaHalfCov 5 = 13 / 40`.
4. **Theorem 3.2 (`planar_digons_es_qk_three_fifths`, `triangleFree_planar_digons_es_qk_half`,
   `bounded_mad_digons_es_qk`):**
   - Every finite planar digraph with arbitrary digons (zero 4CT, via
     `PlanarDuality.CombMap.planar_five_colorable`): `γ_cov ≥ 2 / 5`, `γ_cov^(1/2) ≥ 13 / 40`,
     and when sink-free, `v_QK ≤ 3 / 5` and `5 * q₂ ≤ 3 * |V|`.
   - Every finite triangle-free planar digraph with arbitrary digons (zero 4CT/Grötzsch, via
     `PlanarDuality.CombMap.triangleFree_planar_three_degenerate`): `γ_cov ≥ 1 / 2`,
     `γ_cov^(1/2) ≥ 3 / 8`, and when sink-free, `v_QK ≤ 1 / 2` and `2 * q₂ ≤ |V|`.
   - General `MAD(U(D)) < k` (`k ≥ 2`) arbitrary-digons corollary.
5. **Theorem 3.3 (`sinkFree_bipartite_lex_es_qk_half`):**
   For any finite sink-free bipartite base digraph `B` and arbitrary nonempty loopless fibers `H_i`,
   `∀ λ ∈ [0, 1], γ_cov^(λ)(B[H]) ≥ 1 / 2 + (1 / 2) * min_i γ_ind^(λ)(H_i) ≥ 1 / 2`,
   `v_QK(B[H]) ≤ 1 / 2`, and `2 * q₂(B[H]) ≤ |V(B[H])|`.
-/

namespace DATG.Targets.ES.BrooksAndPlanar

open DATG.Core
open DATG.Core.Bridges
open scoped BigOperators Classical

/-! ## Section 1: Degree-Sensitive Kernel-Perfect Cover Distributions & Minimax Exit Bridge -/

section KPCoverPrimitives

variable {V : Type*} [Fintype V]

/-- Predicate: `T` has a probability distribution over its hereditarily kernel-perfect subsets
covering each vertex `v ∈ T` with marginal probability at least `p v`. -/
def HasKPCoverProbFn (D : HoleRotation.Digraph V) (T : Finset V) (p : V → ℝ) : Prop :=
  ∃ μ : Finset V → ℝ,
    HoleRotation.Digraph.IsProbDist (T.powerset.filter D.IsKernelPerfect) μ ∧
    ∀ v ∈ T, p v ≤ ∑ K ∈ T.powerset.filter D.IsKernelPerfect, (if v ∈ K then μ K else 0)

/-- Constant-floor specialization of `HasKPCoverProbFn`. -/
def HasKPCoverProb (D : HoleRotation.Digraph V) (T : Finset V) (c : ℝ) : Prop :=
  HasKPCoverProbFn D T (fun _ => c)

omit [Fintype V] in
lemma hasKPCoverProbFn_mono {D : HoleRotation.Digraph V} {T : Finset V} {p q : V → ℝ}
    (h : HasKPCoverProbFn D T q) (hle : ∀ v ∈ T, p v ≤ q v) :
    HasKPCoverProbFn D T p := by
  rcases h with ⟨μ, hprob, hcov⟩
  exact ⟨μ, hprob, fun v hv => (hle v hv).trans (hcov v hv)⟩

omit [Fintype V] in
/-- Out-closed product closure of `HasKPCoverProbFn`: if `C ⊆ T` has no arcs into `T \ C`,
and `C` and `T \ C` have kernel-perfect cover distributions with floors `p₁` and `p₂`, then
`T` has a kernel-perfect cover distribution with floor `p` whenever `p v ≤ p₁ v` on `C` and
`p v ≤ p₂ v` on `T \ C`. -/
theorem hasKPCoverProbFn_of_outClosed (D : HoleRotation.Digraph V) {T C : Finset V}
    {p p₁ p₂ : V → ℝ} (hCT : C ⊆ T) (hno : ∀ u ∈ C, ∀ v ∈ T \ C, ¬ D.adj u v)
    (hC : HasKPCoverProbFn D C p₁) (hR : HasKPCoverProbFn D (T \ C) p₂)
    (hleC : ∀ v ∈ C, p v ≤ p₁ v) (hleR : ∀ v ∈ T \ C, p v ≤ p₂ v) :
    HasKPCoverProbFn D T p := by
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
    let img : Finset (Finset V) := (KP C ×ˢ KP R).image (fun q => q.1 ∪ q.2)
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
          exact Finset.mem_image.mpr ⟨(K ∩ C, K ∩ R), Finset.mem_product.mpr ⟨h1, h2⟩, hK_split K hK⟩
        by_cases h1 : K ∩ C ∈ KP C
        · have h2 : K ∩ R ∉ KP R := fun h => hnotBoth ⟨h1, h⟩
          rw [hμ₂_prob.2.1 _ h2, mul_zero]
        · rw [hμ₁_prob.2.1 _ h1, zero_mul]
      · rfl
    rw [← Finset.sum_subset himg_sub hzero_out]
    have hinj : Set.InjOn (fun q : Finset V × Finset V => q.1 ∪ q.2) ↑(KP C ×ˢ KP R) := by
      intro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 hEq
      dsimp only at hEq
      rcases Finset.mem_product.mp h1 with ⟨hA₁, hB₁⟩
      rcases Finset.mem_product.mp h2 with ⟨hA₂, hB₂⟩
      have hA : A₁ = A₂ := by
        rw [← hpair_inter1 A₁ hA₁ B₁ hB₁, hEq, hpair_inter1 A₂ hA₂ B₂ hB₂]
      have hB : B₁ = B₂ := by
        rw [← hpair_inter2 A₁ hA₁ B₁ hB₁, hEq, hpair_inter2 A₂ hA₂ B₂ hB₂]
      exact Prod.ext hA hB
    rw [Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun K₁ h1 => Finset.sum_congr rfl fun K₂ h2 => ?_
    have hmem : K₁ ∪ K₂ ∈ KP T := hpair_mem K₁ h1 K₂ h2
    simp only [μ, hmem, ↓reduceIte, hpair_inter1 K₁ h1 K₂ h2, hpair_inter2 K₁ h1 K₂ h2]
  have hμ_prob : HoleRotation.Digraph.IsProbDist (KP T) μ := by
    refine ⟨fun K hK => ?_, fun K hK => by simp [μ, hK], ?_⟩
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
      have hfac : ∑ K₁ ∈ KP C, ∑ K₂ ∈ KP R, μ₁ K₁ * μ₂ K₂ =
          (∑ K₁ ∈ KP C, μ₁ K₁) * (∑ K₂ ∈ KP R, μ₂ K₂) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun K₁ _ => (Finset.mul_sum _ _ _).symm
      rw [hfac, hμ₁_prob.2.2, hμ₂_prob.2.2, mul_one]
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hsum_v : ∑ K ∈ KP T, (if v ∈ K then μ K else 0) =
      ∑ K₁ ∈ KP C, ∑ K₂ ∈ KP R, (if v ∈ K₁ ∪ K₂ then μ₁ K₁ * μ₂ K₂ else 0) :=
    (Finset.sum_congr rfl fun K _ => by by_cases h : v ∈ K <;> simp [h]).trans
      ((hsum_eq (fun K => v ∈ K)).trans
        (Finset.sum_congr rfl fun K₁ _ => Finset.sum_congr rfl fun K₂ _ => by by_cases h : v ∈ K₁ ∪ K₂ <;> simp [h]))
  change p v ≤ ∑ K ∈ KP T, (if v ∈ K then μ K else 0)
  rw [hsum_v]
  by_cases hvC : v ∈ C
  · have hiff : ∀ K₁ ∈ KP C, ∀ K₂ ∈ KP R, (v ∈ K₁ ∪ K₂ ↔ v ∈ K₁) := fun K₁ _ K₂ h2 => by
      have h2R : K₂ ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      have hnot : v ∉ K₂ := fun h => Finset.disjoint_left.mp hdisj_CR hvC (h2R h)
      simp [Finset.mem_union, hnot]
    have hrew : ∑ K₁ ∈ KP C, ∑ K₂ ∈ KP R, (if v ∈ K₁ ∪ K₂ then μ₁ K₁ * μ₂ K₂ else 0) =
        (∑ K₁ ∈ KP C, if v ∈ K₁ then μ₁ K₁ else 0) * (∑ K₂ ∈ KP R, μ₂ K₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun K₁ h1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K₂ h2 => ?_
      by_cases hv1 : v ∈ K₁ <;> simp [hiff K₁ h1 K₂ h2, hv1]
    rw [hrew, hμ₂_prob.2.2, mul_one]
    exact (hleC v hvC).trans (hμ₁_cov v hvC)
  · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvT, hvC⟩
    have hiff : ∀ K₁ ∈ KP C, ∀ K₂ ∈ KP R, (v ∈ K₁ ∪ K₂ ↔ v ∈ K₂) := fun K₁ h1 K₂ _ => by
      have h1C : K₁ ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      have hnot : v ∉ K₁ := fun h => hvC (h1C h)
      simp [Finset.mem_union, hnot]
    have hrew : ∑ K₁ ∈ KP C, ∑ K₂ ∈ KP R, (if v ∈ K₁ ∪ K₂ then μ₁ K₁ * μ₂ K₂ else 0) =
        (∑ K₁ ∈ KP C, μ₁ K₁) * (∑ K₂ ∈ KP R, if v ∈ K₂ then μ₂ K₂ else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun K₁ h1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K₂ h2 => ?_
      by_cases hv2 : v ∈ K₂ <;> simp [hiff K₁ h1 K₂ h2, hv2]
    rw [hrew, hμ₁_prob.2.2, one_mul]
    exact (hleR v hvR).trans (hμ₂_cov v hvR)

/-- Predicate: `D` has a probability distribution over its classical 2-QKs assigning marginal load
`≤ θ` to every vertex (using classical decidability uniformly across representations). -/
def HasQKLoadLe (D : HoleRotation.Digraph V) (θ : ℝ) : Prop :=
  ∃ μ : Finset V → ℝ, HoleRotation.Digraph.IsProbDist (D.qkFinset 2) μ ∧
    ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ θ

/-- **Exit-Set KP-Cover to `v_QK` Distribution Bridge:**
If `D` is sink-free and for every independent set `S` and choice of exit target set `T = ex(S)`
(disjoint from `S`) `T` has a kernel-perfect cover distribution at floor `κ` (with `κ ≤ 1 / 2`),
then `D` has a probability distribution over classical 2-QKs assigning marginal load `≤ 1 - κ` to
every vertex. -/
theorem kp_cover_exit_vQK_dist (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    {κ : ℝ} (hκ : κ ≤ 1 / 2)
    (hcover : ∀ S : Finset V, D.IsIndep S → ∀ ex : V → V,
      (∀ v, D.adj v (ex v)) → HasKPCoverProb D (S.image ex) κ) :
    HasQKLoadLe D (1 - κ) := by
  refine D.indep_support_principle (D.qkFinset 2) (D.qkFinset_nonempty le_rfl)
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) (by linarith) (fun S hS => ?_)
  choose ex hex using hsf
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := Finset.disjoint_left.mpr fun s hs hT => by
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  obtain ⟨ρ, hρ_prob, hρ_cov⟩ := hcover S hS ex hex
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  have hex_Q : ∀ K : Finset V, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      (K ∈ KP → Disjoint Q (D.inNbrsSet K \ K)) := fun K => by
    by_cases hK : K ∈ KP
    · obtain ⟨Q, hQ, _, hdisj⟩ := D.target_lemma K (Finset.mem_filter.mp hK).2
      exact ⟨Q, hQ, fun _ => hdisj⟩
    · obtain ⟨Q, hQ, _⟩ := IndegreeFive.exists_min_qk D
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
    have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion
        (fun Q => KP.filter (fun K => Qof K = Q)) = KP.filter (fun K => s ∈ Qof K) := by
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
  have hcov_s : κ ≤ ∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K := by
    rw [Finset.sum_filter]; exact hρ_cov (ex s) (Finset.mem_image_of_mem ex hsS)
  rw [hload_eq]; linarith

/-- Bridge from a `HoleRotation` 2-QK probability distribution with marginal load `≤ θ` to
`DPCG.vQK D 2 ≤ θ`. -/
theorem dpcg_vQK_le_of_hr_probDist [Nonempty V] [DecidableEq V]
    (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)] {θ : ℝ}
    (hdist : HasQKLoadLe (dpcgToHR D) θ) :
    DPCG.vQK D 2 ≤ θ := by
  rcases hdist with ⟨μ, hprob, hload⟩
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
  refine (DPCG.vDual_le_colMax (DPCG.qkMemMatrix D 2) y).trans ?_
  rw [DPCG.colMax_le_iff]
  intro v
  have hcol : DPCG.matTVec (DPCG.qkMemMatrix D 2) y v =
      ∑ Q ∈ (dpcgToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0) := by
    unfold DPCG.matTVec DPCG.qkMemMatrix
    rw [← hbij_sum (fun Q => if v ∈ Q then μ Q else 0)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change (if v ∈ Q.1 then (1 : ℝ) else 0) * μ Q.1 = if v ∈ Q.1 then μ Q.1 else 0
    split_ifs <;> ring
  rw [hcol]
  refine le_trans (le_of_eq ?_) (hload v)
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hv : v ∈ Q <;> simp [hv]

/-- Averaging a 2-QK probability distribution with marginal load `≤ θ` yields `(D.q2 : ℝ) ≤ θ * |V|`. -/
theorem q2_le_of_hr_probDist [DecidableEq V] (D : Coverage.Digraph V) {θ : ℝ}
    (hdist : HasQKLoadLe (covToHR D) θ) :
    (D.q2 : ℝ) ≤ θ * (Fintype.card V : ℝ) := by
  rcases hdist with ⟨μ, hprob, hload⟩
  have havg : ∑ Q ∈ (covToHR D).qkFinset 2, μ Q * (Q.card : ℝ) ≤ θ * (Fintype.card V : ℝ) := by
    have hswap : ∑ Q ∈ (covToHR D).qkFinset 2, μ Q * (Q.card : ℝ) =
        ∑ v : V, ∑ Q ∈ (covToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0) := by
      have hcard : ∀ Q : Finset V, μ Q * (Q.card : ℝ) =
          ∑ v : V, (if v ∈ Q then μ Q else 0) := fun Q => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun Q _ => hcard Q, Finset.sum_comm]
    rw [hswap]
    calc ∑ v : V, ∑ Q ∈ (covToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0)
        ≤ ∑ _v : V, θ := Finset.sum_le_sum fun v _ => by
          refine le_trans (le_of_eq ?_) (hload v)
          exact Finset.sum_congr rfl fun Q _ => by by_cases hv : v ∈ Q <;> simp [hv]
      _ = θ * (Fintype.card V : ℝ) := by simp [mul_comm]
  have hne : ((covToHR D).qkFinset 2).Nonempty := (covToHR D).qkFinset_nonempty le_rfl
  obtain ⟨Q₀, hQ₀, hmin⟩ := ((covToHR D).qkFinset 2).exists_min_image (fun Q => (Q.card : ℝ)) hne
  have hlow : (Q₀.card : ℝ) ≤ ∑ Q ∈ (covToHR D).qkFinset 2, μ Q * (Q.card : ℝ) := by
    calc (Q₀.card : ℝ) = (∑ Q ∈ (covToHR D).qkFinset 2, μ Q) * (Q₀.card : ℝ) := by
          rw [hprob.2.2, one_mul]
      _ = ∑ Q ∈ (covToHR D).qkFinset 2, μ Q * (Q₀.card : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ Q ∈ (covToHR D).qkFinset 2, μ Q * (Q.card : ℝ) :=
          Finset.sum_le_sum fun Q hQ => mul_le_mul_of_nonneg_left (hmin Q hQ) (hprob.1 Q hQ)
  have hQ₀_qk : D.IsQuasiKernel Q₀ :=
    (hrToCov_isQuasiKernel_iff (covToHR D) Q₀).mpr ((HoleRotation.Digraph.mem_qkFinset).mp hQ₀)
  have hq2_le : (D.q2 : ℝ) ≤ (Q₀.card : ℝ) := by exact_mod_cast D.q2_le_of_isQuasiKernel hQ₀_qk
  exact hq2_le.trans (hlow.trans havg)

end KPCoverPrimitives

/-! ## Section 2: Theorem 2.1 — All-`d` Brooks Even-Color Pairing & Regular `(2r+1)`-Tournament KP Cover -/

section BrooksEvenColorPairing

variable {V : Type*} [Fintype V]

/-- Degree-sensitive Brooks even-color pairing KP-coverage floor at half-color parameter `r`
and vertex in-degree `d`:
`κ_Brooks(r, d) = (1 / r) * ∑_{j = 0}^{r - 1} C(2r - 1 - d, 2j) / C(2r - 1, 2j)`. -/
noncomputable def kappaBrooksDeg (r d : ℕ) : ℝ :=
  (1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
    ((Nat.choose (2 * r - 1 - d) (2 * j) : ℝ) / (Nat.choose (2 * r - 1) (2 * j) : ℝ))

/-- Uniform worst-case Brooks even-color pairing KP-coverage constant `κ_Brooks(r) = κ_Brooks(r, r)`. -/
noncomputable def kappaBrooks (r : ℕ) : ℝ := kappaBrooksDeg r r

lemma kappaBrooksDeg_anti (r : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    kappaBrooksDeg r d₂ ≤ kappaBrooksDeg r d₁ := by
  unfold kappaBrooksDeg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.choose_le_choose (2 * j) (by omega)

lemma kappaBrooksDeg_three_three : kappaBrooksDeg 3 3 = 11 / 30 := by
  unfold kappaBrooksDeg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

lemma kappaBrooksDeg_three_two : kappaBrooksDeg 3 2 = 13 / 30 := by
  unfold kappaBrooksDeg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

lemma kappaBrooksDeg_three_one : kappaBrooksDeg 3 1 = 3 / 5 := by
  unfold kappaBrooksDeg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

lemma kappaBrooksDeg_three_zero : kappaBrooksDeg 3 0 = 1 := by
  unfold kappaBrooksDeg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

lemma kappaBrooks_three : kappaBrooks 3 = 11 / 30 := kappaBrooksDeg_three_three

lemma kappaBrooks_four : kappaBrooks 4 = 2 / 7 := by
  unfold kappaBrooks kappaBrooksDeg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

lemma kappaBrooks_five : kappaBrooks 5 = 74 / 315 := by
  unfold kappaBrooks kappaBrooksDeg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [Nat.choose]

private lemma choose_ratio_le_half_pow {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ 2 * r - 1) :
    (Nat.choose (r - 1) k : ℝ) / (Nat.choose (2 * r - 1) k : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ 2 * r - 1 := by omega
    have hden_pos : (0 : ℝ) < (Nat.choose (2 * r - 1) (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos hk
    have hdenk_pos : (0 : ℝ) < (Nat.choose (2 * r - 1) k : ℝ) := by
      exact_mod_cast Nat.choose_pos hk_le
    by_cases hgt : r - 1 < k + 1
    · rw [Nat.choose_eq_zero_of_lt hgt]; simp
    · push Not at hgt
      have hnum_rec : ((Nat.choose (r - 1) (k + 1) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          (Nat.choose (r - 1) k : ℝ) * ((r - 1 - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (r - 1) k
      have hden_rec : ((Nat.choose (2 * r - 1) (k + 1) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          (Nat.choose (2 * r - 1) k : ℝ) * ((2 * r - 1 - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (2 * r - 1) k
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac_le : ((r - 1 - k : ℕ) : ℝ) / ((2 * r - 1 - k : ℕ) : ℝ) ≤ 1 / 2 := by
        have hpos : (0 : ℝ) < ((2 * r - 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r - 1 - k)
        rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        have hnat : 2 * (r - 1 - k) ≤ 2 * r - 1 - k := by omega
        have hcast : ((2 * (r - 1 - k) : ℕ) : ℝ) ≤ ((2 * r - 1 - k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast; linarith
      have hstep : (Nat.choose (r - 1) (k + 1) : ℝ) / (Nat.choose (2 * r - 1) (k + 1) : ℝ) =
          ((Nat.choose (r - 1) k : ℝ) / (Nat.choose (2 * r - 1) k : ℝ)) *
          (((r - 1 - k : ℕ) : ℝ) / ((2 * r - 1 - k : ℕ) : ℝ)) := by
        have h2rk_ne : ((2 * r - 1 - k : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : 2 * r - 1 - k ≠ 0)
        field_simp [hden_pos.ne', hdenk_pos.ne', h2rk_ne]
        nlinarith
      rw [hstep, pow_succ]
      exact mul_le_mul (ih hk_le) hfac_le (by positivity) (by positivity)

/-- All-`r` dominance: for every `r ≥ 3`, `kappaBrooks r < 3 / (2 * r + 1)` and `kappaBrooks r ≤ 1 / 2`. -/
theorem kappaBrooks_lt_three_div {r : ℕ} (hr : 3 ≤ r) :
    kappaBrooks r < 3 / (2 * (r : ℝ) + 1) := by
  by_cases hr3 : r = 3
  · subst hr3; rw [kappaBrooks_three]; norm_num
  · have hr4 : 4 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hsum_le : ∑ j ∈ Finset.range r,
        ((Nat.choose (2 * r - 1 - r) (2 * j) : ℝ) / (Nat.choose (2 * r - 1) (2 * j) : ℝ)) < 4 / 3 := by
      have hterm : ∀ j ∈ Finset.range r,
          (Nat.choose (2 * r - 1 - r) (2 * j) : ℝ) / (Nat.choose (2 * r - 1) (2 * j) : ℝ) ≤
            (1 / 4 : ℝ) ^ j := by
        intro j hj
        have hjlt : j < r := Finset.mem_range.mp hj
        have hsub : 2 * r - 1 - r = r - 1 := by omega
        rw [hsub]
        have h1 := choose_ratio_le_half_pow (r := r) (k := 2 * j) (by omega) (by omega)
        have hpow : ((1 / 2 : ℝ) ^ (2 * j)) = (1 / 4 : ℝ) ^ j := by
          rw [pow_mul]; norm_num
        linarith
      have hgeo : ∑ j ∈ Finset.range r, (1 / 4 : ℝ) ^ j = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ r) := by
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        ring
      have hpos_pow : (0 : ℝ) < (1 / 4 : ℝ) ^ r := by positivity
      calc ∑ j ∈ Finset.range r,
            ((Nat.choose (2 * r - 1 - r) (2 * j) : ℝ) / (Nat.choose (2 * r - 1) (2 * j) : ℝ))
          ≤ ∑ j ∈ Finset.range r, (1 / 4 : ℝ) ^ j := Finset.sum_le_sum hterm
        _ = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ r) := hgeo
        _ < 4 / 3 := by linarith
    have h1 : kappaBrooks r < (1 / (r : ℝ)) * (4 / 3) := by
      unfold kappaBrooks kappaBrooksDeg
      exact mul_lt_mul_of_pos_left hsum_le (by positivity)
    have h2 : (1 / (r : ℝ)) * (4 / 3) ≤ 3 / (2 * (r : ℝ) + 1) := by
      have hden_pos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
      have hrew : (1 / (r : ℝ)) * (4 / 3) = 4 / (3 * (r : ℝ)) := by ring
      rw [hrew, div_le_div_iff₀ (by positivity) hden_pos]
      have hr4' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      linarith
    exact lt_of_lt_of_le h1 h2

theorem kappaBrooks_le_half {r : ℕ} (hr : 3 ≤ r) : kappaBrooks r ≤ 1 / 2 := by
  have h1 := kappaBrooks_lt_three_div hr
  have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2 : 3 / (2 * (r : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Greedy `r`-block union of `2r` colors paired as `(π(2b), π(2b+1))` (`b = 0, ..., r - 1`). -/
noncomputable def tbEvenUnion (D : HoleRotation.Digraph V) (T : Finset V) {r : ℕ}
    (col : V → Fin (2 * r)) (π : Equiv.Perm (Fin (2 * r))) : ℕ → Finset V
  | 0 => ∅
  | b + 1 =>
    let prev := tbEvenUnion D T col π b
    prev ∪ (T.filter (fun v => (π.symm (col v)).val / 2 = b)).filter
      (fun v => ∀ u ∈ prev, ¬ D.adj u v)

/-- Full `2r`-color even-paired kernel-perfect set `tbEvenSet D T col π`. -/
noncomputable def tbEvenSet (D : HoleRotation.Digraph V) (T : Finset V) {r : ℕ}
    (col : V → Fin (2 * r)) (π : Equiv.Perm (Fin (2 * r))) : Finset V :=
  tbEvenUnion D T col π r

private lemma tbEvenUnion_subset (D : HoleRotation.Digraph V) (T : Finset V) {r : ℕ}
    (col : V → Fin (2 * r)) (π : Equiv.Perm (Fin (2 * r))) :
    ∀ b, tbEvenUnion D T col π b ⊆ T
  | 0 => Finset.empty_subset _
  | b + 1 => Finset.union_subset (tbEvenUnion_subset D T col π b)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))

private lemma tbEvenUnion_mono (D : HoleRotation.Digraph V) (T : Finset V) {r : ℕ}
    (col : V → Fin (2 * r)) (π : Equiv.Perm (Fin (2 * r))) {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    tbEvenUnion D T col π b₁ ⊆ tbEvenUnion D T col π b₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma tbEvenUnion_block_lt (D : HoleRotation.Digraph V) (T : Finset V) {r : ℕ}
    (col : V → Fin (2 * r)) (π : Equiv.Perm (Fin (2 * r))) :
    ∀ (b : ℕ) {v : V}, v ∈ tbEvenUnion D T col π b → (π.symm (col v)).val / 2 < b
  | 0, _, hv => False.elim (Finset.notMem_empty _ hv)
  | b + 1, _, hv => by
    rcases Finset.mem_union.mp hv with hprev | hcur
    · exact Nat.lt_succ_of_lt (tbEvenUnion_block_lt D T col π b hprev)
    · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hcur).1).2; omega

omit [Fintype V] in
private lemma descFactorial_mono_left {n₁ n₂ k : ℕ} (h : n₁ ≤ n₂) :
    n₁.descFactorial k ≤ n₂.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- **Even-Color Pairing Kernel-Perfect Cover (All `r ≥ 1`, Degree-Sensitive):**
If `T` has a proper `2r`-coloring (arbitrary digons allowed), then uniform random permutations
`π ∈ S_{2r}` yield `HasKPCoverProbFn D T (fun v => kappaBrooksDeg r (D.inDegOn T v))`. -/
theorem hasKPCoverProbFn_of_even_coloring (D : HoleRotation.Digraph V) (T : Finset V)
    {r : ℕ} (hr : 1 ≤ r)
    {col : V → Fin (2 * r)} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v) :
    HasKPCoverProbFn D T (fun v => kappaBrooksDeg r (D.inDegOn T v)) := by
  have hcol_ind : ∀ c : Fin (2 * r), D.IsIndep (T.filter (fun v => col v = c)) := by
    intro c u hu v hv hadj
    exact hproper u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hkp : ∀ π : Equiv.Perm (Fin (2 * r)), D.IsKernelPerfect (tbEvenSet D T col π) := by
    intro π
    have hblock_kp : ∀ b : ℕ, D.IsKernelPerfect (T.filter (fun v => (π.symm (col v)).val / 2 = b)) := by
      intro b
      by_cases hb : 2 * b + 1 < 2 * r
      · let c₁ := π ⟨2 * b, by omega⟩
        let c₂ := π ⟨2 * b + 1, hb⟩
        have hsub : T.filter (fun v => (π.symm (col v)).val / 2 = b) ⊆
            T.filter (fun v => col v = c₁) ∪ T.filter (fun v => col v = c₂) := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvT, hdiv⟩
          have hcases : (π.symm (col v)).val = 2 * b ∨ (π.symm (col v)).val = 2 * b + 1 := by omega
          rcases hcases with h0 | h1
          · apply Finset.mem_union_left
            refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
            have : π.symm (col v) = ⟨2 * b, by omega⟩ := Fin.ext h0
            dsimp only [c₁]; rw [← this, Equiv.apply_symm_apply]
          · apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
            have : π.symm (col v) = ⟨2 * b + 1, hb⟩ := Fin.ext h1
            dsimp only [c₂]; rw [← this, Equiv.apply_symm_apply]
        have hkp_u := TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂)
        exact fun U hU => hkp_u U (hU.trans hsub)
      · have hemp : T.filter (fun v => (π.symm (col v)).val / 2 = b) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hdiv; have := (π.symm (col v)).isLt; omega
        rw [hemp]; intro U hU; rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    suffices ∀ b, D.IsKernelPerfect (tbEvenUnion D T col π b) from this r
    intro b
    induction b with
    | zero =>
      intro U hU; simp only [tbEvenUnion] at hU; rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    | succ b ih =>
      exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D ih
        (fun U hU => hblock_kp b U (hU.trans (Finset.filter_subset _ _)))
        (fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu)
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let N : ℝ := ((2 * r).factorial : ℝ)
  have hN_pos : (0 : ℝ) < N := by dsimp only [N]; exact_mod_cast Nat.factorial_pos (2 * r)
  let μ : Finset V → ℝ := fun K =>
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => tbEvenSet D T col π = K)).card : ℝ) / N
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), fun K hK => ?_, ?_⟩
    · have hemp : Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => tbEvenSet D T col π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hEq
        exact hK (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hEq ▸ tbEvenUnion_subset D T col π r),
          hEq ▸ hkp π⟩)
      simp [μ, hemp]
    · have hpart : KP.biUnion (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) =>
          tbEvenSet D T col π = K)) = Finset.univ := by
        ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨tbEvenSet D T col π, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (tbEvenUnion_subset D T col π r), hkp π⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑KP : Set (Finset V))
          (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => tbEvenSet D T col π = K)) :=
        fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsum_c : ∑ K ∈ KP, (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) =>
          tbEvenSet D T col π = K)).card = (2 * r).factorial := by
        rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp only [μ, ← Finset.sum_div, ← Nat.cast_sum, hsum_c]
      exact div_self (ne_of_gt hN_pos)
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hpart : (KP.filter (fun K => v ∈ K)).biUnion
      (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => tbEvenSet D T col π = K)) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => v ∈ tbEvenSet D T col π) := by
    ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨K, ⟨_, hvK⟩, rfl⟩; exact hvK
    · intro hv; exact ⟨tbEvenSet D T col π, ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (tbEvenUnion_subset D T col π r), hkp π⟩, hv⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(KP.filter (fun K => v ∈ K)) : Set (Finset V))
      (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => tbEvenSet D T col π = K)) :=
    fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => v ∈ tbEvenSet D T col π)).card : ℝ) / N := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    have hc := (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hpart)
    rw [← Nat.cast_sum]; exact_mod_cast hc
  rw [hsum_v]
  let d := D.inDegOn T v
  let c₀ : Fin (2 * r) := col v
  let Cv : Finset (Fin (2 * r)) := (D.inNbrsOn T v).image col
  have hc₀_not_Cv : c₀ ∉ Cv := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
    rcases D.mem_inNbrsOn.mp hu with ⟨huT, huv⟩
    exact hproper u huT v hvT huv heq
  have hCv_le : Cv.card ≤ d := Finset.card_image_le
  let Good : Finset (Fin (2 * r)) := (Finset.univ.erase c₀) \ Cv
  have hGood_ge : 2 * r - 1 - d ≤ Good.card := by
    have hCv_sub : Cv ⊆ Finset.univ.erase c₀ := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => hc₀_not_Cv (h ▸ hc), Finset.mem_univ c⟩
    rw [Finset.card_sdiff_of_subset hCv_sub, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hc₀_not_Good : c₀ ∉ Good := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  let fib (p : Fin (2 * r)) : Finset (Equiv.Perm (Fin (2 * r))) :=
    Finset.univ.filter (fun π => π p = c₀ ∧
      ∀ x ∈ Finset.univ.filter (fun z : Fin (2 * r) => z.val < 2 * (p.val / 2)), π x ∈ Good)
  have hsub : (Finset.univ : Finset (Fin (2 * r))).biUnion fib ⊆
      Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => v ∈ tbEvenSet D T col π) := by
    intro π hπ
    rcases Finset.mem_biUnion.mp hπ with ⟨p, _, hπp⟩
    rcases (Finset.mem_filter.mp hπp).2 with ⟨hπ_eq, hGood⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_⟩
    let b := (π.symm (col v)).val / 2
    have hb_le : b + 1 ≤ r := by have := (π.symm (col v)).isLt; omega
    refine tbEvenUnion_mono D T col π hb_le ?_
    change v ∈ tbEvenUnion D T col π b ∪ _
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvT, rfl⟩, fun u hu hadj => ?_⟩
    have huT : u ∈ T := tbEvenUnion_subset D T col π b hu
    have hlt : (π.symm (col u)).val / 2 < b := tbEvenUnion_block_lt D T col π b hu
    have hp_eq : π.symm c₀ = p := by rw [← hπ_eq, Equiv.symm_apply_apply]
    have hlt' : (π.symm (col u)).val < 2 * (p.val / 2) := by
      have : b = p.val / 2 := by dsimp only [b, c₀]; rw [hp_eq]
      omega
    have hmemG := hGood (π.symm (col u)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
    rw [Equiv.apply_symm_apply] at hmemG
    exact (Finset.mem_sdiff.mp hmemG).2 (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huT, hadj⟩, rfl⟩)
  have hdisj_fib : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 * r))) : Set (Fin (2 * r))) fib :=
    fun p₁ _ p₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
      hne (π.injective ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
  have hfib_eval : ∀ p : Fin (2 * r),
      (2 * r - 1 - d).descFactorial (2 * (p.val / 2)) * (2 * r - 1 - 2 * (p.val / 2)).factorial ≤
        (fib p).card := by
    intro p
    let Bad : Finset (Fin (2 * r)) := Finset.univ.filter (fun z : Fin (2 * r) => z.val < 2 * (p.val / 2))
    have hp_not_Bad : p ∉ Bad := by simp [Bad]; omega
    have hBad_card : Bad.card = 2 * (p.val / 2) := by
      have hle : 2 * (p.val / 2) ≤ 2 * r := by omega
      have hbij : Bad.card = (Finset.range (2 * (p.val / 2))).card := by
        refine Finset.card_bij (fun z _ => z.val) (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
          (fun a _ b _ h => Fin.ext h) (fun m hm => ?_)
        have hmlt : m < 2 * (p.val / 2) := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hfc := TotalBipartite.card_perm_fix_mapsTo (p := p) (c₀ := c₀) (Bad := Bad) (Good := Good)
      hp_not_Bad hc₀_not_Good
    rw [Fintype.card_fin, hBad_card] at hfc
    have hfc' : (fib p).card = Good.card.descFactorial (2 * (p.val / 2)) *
        (2 * r - 1 - 2 * (p.val / 2)).factorial := by
      convert hfc
    rw [hfc']
    exact Nat.mul_le_mul_right _ (descFactorial_mono_left hGood_ge)
  have hterm_eq : ∀ j ∈ Finset.range r,
      (((2 * r - 1 - d).descFactorial (2 * j) * (2 * r - 1 - 2 * j).factorial : ℕ) : ℝ) / N =
        (1 / (2 * (r : ℝ))) *
          ((Nat.choose (2 * r - 1 - d) (2 * j) : ℝ) / (Nat.choose (2 * r - 1) (2 * j) : ℝ)) := by
    intro j hj
    have hjlt : j < r := Finset.mem_range.mp hj
    have h2j_le : 2 * j ≤ 2 * r - 1 := by omega
    have hfac_split : (2 * r).factorial = 2 * r * (2 * r - 1).factorial := by
      have hpos : 0 < 2 * r := by omega
      conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, Nat.factorial_succ]
      have : 2 * r - 1 + 1 = 2 * r := by omega
      rw [this]
    have hdesc : (2 * r - 1 - d).descFactorial (2 * j) =
        (2 * j).factorial * Nat.choose (2 * r - 1 - d) (2 * j) :=
      Nat.descFactorial_eq_factorial_mul_choose _ _
    have hch_mul : Nat.choose (2 * r - 1) (2 * j) * (2 * j).factorial * (2 * r - 1 - 2 * j).factorial =
        (2 * r - 1).factorial :=
      Nat.choose_mul_factorial_mul_factorial h2j_le
    have hN_eq : N = (2 * (r : ℝ)) * ((Nat.choose (2 * r - 1) (2 * j) : ℝ) *
        ((2 * j).factorial : ℝ) * ((2 * r - 1 - 2 * j).factorial : ℝ)) := by
      dsimp only [N]
      rw [hfac_split, ← hch_mul]
      push_cast; ring
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hch_ne : (Nat.choose (2 * r - 1) (2 * j) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos h2j_le).ne'
    have hfj_ne : ((2 * j).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfrem_ne : ((2 * r - 1 - 2 * j).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [hdesc, hN_eq]
    push_cast
    field_simp [hr_ne, hch_ne, hfj_ne, hfrem_ne]
  have hsum_pair : ∑ p : Fin (2 * r),
      (((2 * r - 1 - d).descFactorial (2 * (p.val / 2)) * (2 * r - 1 - 2 * (p.val / 2)).factorial : ℕ) : ℝ) / N =
      kappaBrooksDeg r d := by
    let g : ℕ → ℝ := fun j =>
      (((2 * r - 1 - d).descFactorial (2 * j) * (2 * r - 1 - 2 * j).factorial : ℕ) : ℝ) / N
    have hfib_sum : ∑ p : Fin (2 * r), g (p.val / 2) = 2 * ∑ j ∈ Finset.range r, g j := by
      have hmap : ∀ p : Fin (2 * r), p.val / 2 ∈ Finset.range r := fun p =>
        Finset.mem_range.mpr (by have := p.isLt; omega)
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range r) (g := fun p : Fin (2 * r) => p.val / 2)
        (fun p _ => hmap p)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < r := Finset.mem_range.mp hj
      have hfilt : (Finset.univ.filter (fun p : Fin (2 * r) => p.val / 2 = j)) =
          {⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      have hne : (⟨2 * j, by omega⟩ : Fin (2 * r)) ≠ ⟨2 * j + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hfilt, Finset.sum_pair hne]
      have h1 : (2 * j) / 2 = j := by omega
      have h2 : (2 * j + 1) / 2 = j := by omega
      simp only [h1, h2]
      ring
    change ∑ p : Fin (2 * r), g (p.val / 2) = kappaBrooksDeg r d
    rw [hfib_sum]
    have hcongr : ∑ j ∈ Finset.range r, g j = ∑ j ∈ Finset.range r,
        (1 / (2 * (r : ℝ))) *
          ((Nat.choose (2 * r - 1 - d) (2 * j) : ℝ) / (Nat.choose (2 * r - 1) (2 * j) : ℝ)) :=
      Finset.sum_congr rfl hterm_eq
    rw [hcongr, ← Finset.mul_sum]
    unfold kappaBrooksDeg
    ring
  have hcard_le : ∑ p : Fin (2 * r),
      ((2 * r - 1 - d).descFactorial (2 * (p.val / 2)) * (2 * r - 1 - 2 * (p.val / 2)).factorial) ≤
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => v ∈ tbEvenSet D T col π)).card := by
    calc ∑ p : Fin (2 * r),
          ((2 * r - 1 - d).descFactorial (2 * (p.val / 2)) * (2 * r - 1 - 2 * (p.val / 2)).factorial)
        ≤ ∑ p : Fin (2 * r), (fib p).card := Finset.sum_le_sum fun p _ => hfib_eval p
      _ = ((Finset.univ : Finset (Fin (2 * r))).biUnion fib).card := (Finset.card_biUnion hdisj_fib).symm
      _ ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * r)) => v ∈ tbEvenSet D T col π)).card :=
          Finset.card_le_card hsub
  change kappaBrooksDeg r d ≤ _
  rw [← hsum_pair, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  rw [← Nat.cast_sum]
  exact_mod_cast hcard_le

omit [Fintype V] in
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
/-- **Regular `(2r + 1)`-Tournament Transitive-Triple Uniform KP Cover (`r ≥ 2`):**
Every regular `(2r + 1)`-vertex tournament has exact uniform transitive-triple coverage `3 / (2r + 1)`. -/
theorem regular_odd_tournament_kp_cover (D : HoleRotation.Digraph V) {r : ℕ} (hr : 2 ≤ r)
    (T : Finset V) (hcard : T.card = 2 * r + 1)
    (hori : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → ¬ D.adj v u)
    (hreg : ∀ v ∈ T, D.inDegOn T v = r ∧ D.outDegOn T v = r ∧ D.totDegOn T v = 2 * r) :
    HasKPCoverProb D T (3 / (2 * (r : ℝ) + 1)) := by
  have htourn : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.adj u v ∨ D.adj v u := by
    intro u hu v hv huv
    have hsub : D.undirNbrsOn T u ⊆ T.erase u := fun w hw => by
      rcases D.mem_undirNbrsOn.mp hw with ⟨hwT, hadj⟩
      exact Finset.mem_erase.mpr ⟨by rintro rfl; rcases hadj with h | h <;> exact D.loopless w h, hwT⟩
    have hcard_le : (T.erase u).card ≤ (D.undirNbrsOn T u).card := by
      rw [Finset.card_erase_of_mem hu, hcard]; exact (hreg u hu).2.2.ge
    have hEq := Finset.eq_of_subset_of_card_le hsub hcard_le
    exact (D.mem_undirNbrsOn.mp (hEq.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩)).2
  let Tri : Finset (Finset V) := (T.powersetCard 3).filter D.IsAcyclic
  have hTri_kp : ∀ S ∈ Tri, D.IsKernelPerfect S := by
    intro S hS U hU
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
  have hdeg_tri : ∀ v ∈ T, (Tri.filter (fun S => v ∈ S)).card = 3 * r.choose 2 := by
    intro v hvT
    let I : Finset V := D.inNbrsOn T v
    let O : Finset V := D.outNbrsOn T v
    have hIr : I.card = r := (hreg v hvT).1
    have hOr : O.card = r := (hreg v hvT).2.1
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
        rcases htourn a haT v hvT hav with hav' | hva' <;>
        rcases htourn b hbT v hvT hbv with hbv' | hvb' <;>
        rcases htourn a haT b hbT hab with hab' | hba'
        · rw [hperm1]; exact isAcyclic_triple_of_order D (hori a haT b hbT hab') (hori a haT v hvT hav') (hori b hbT v hvT hbv')
        · rw [hperm2]; exact isAcyclic_triple_of_order D (hori b hbT a haT hba') (hori b hbT v hvT hbv') (hori a haT v hvT hav')
        · rw [hperm3]; exact isAcyclic_triple_of_order D (hori a haT v hvT hav') (hori a haT b hbT hab') (hori v hvT b hbT hvb')
        · exact False.elim (hnot (Or.inl ⟨hav', hvb', hba'⟩))
        · exact False.elim (hnot (Or.inr ⟨hbv', hva', hab'⟩))
        · rw [hperm4]; exact isAcyclic_triple_of_order D (hori b hbT v hvT hbv') (hori b hbT a haT hba') (hori v hvT a haT hva')
        · exact isAcyclic_triple_of_order D (hori v hvT a haT hva') (hori v hvT b hbT hvb') (hori a haT b hbT hab')
        · rw [hperm5]; exact isAcyclic_triple_of_order D (hori v hvT b hbT hvb') (hori v hvT a haT hva') (hori b hbT a haT hba')
    let IOArcs : Finset (V × V) := (I ×ˢ O).filter (fun p => D.adj p.1 p.2)
    have hIO_card : IOArcs.card = r.choose 2 := by
      have hsum_out : ∑ x ∈ I, D.outDegOn T x = r * r := by
        have hc : ∀ x ∈ I, D.outDegOn T x = r := fun x hx => (hreg x (D.mem_inNbrsOn.mp hx).1).2.1
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hIr, smul_eq_mul]
      have hsplit_x : ∀ x ∈ I, D.outDegOn T x = 1 + D.outDegOn I x + (O.filter (fun y => D.adj x y)).card := by
        intro x hxI
        have hxT : x ∈ T := (D.mem_inNbrsOn.mp hxI).1
        have hxv : D.adj x v := (D.mem_inNbrsOn.mp hxI).2
        have hU : D.outNbrsOn T x = insert v (D.outNbrsOn I x ∪ O.filter (fun y => D.adj x y)) := by
          ext y
          simp only [D.mem_outNbrsOn, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hyT, hxy⟩
            by_cases hyv : y = v
            · exact Or.inl hyv
            · right
              have hyEr : y ∈ T.erase v := Finset.mem_erase.mpr ⟨hyv, hyT⟩
              rcases Finset.mem_union.mp (hT_eq ▸ hyEr) with hyI | hyO
              · exact Or.inl ⟨hyI, hxy⟩
              · exact Or.inr ⟨hyO, hxy⟩
          · rintro (rfl | ⟨hyI, hxy⟩ | ⟨hyO, hxy⟩)
            · exact ⟨hvT, hxv⟩
            · exact ⟨(D.mem_inNbrsOn.mp hyI).1, hxy⟩
            · exact ⟨(D.mem_outNbrsOn.mp hyO).1, hxy⟩
        have hv_not : v ∉ D.outNbrsOn I x ∪ O.filter (fun y => D.adj x y) := by
          simp only [Finset.mem_union, D.mem_outNbrsOn, Finset.mem_filter, not_or]
          exact ⟨fun h => hv_notI h.1, fun h => hv_notO h.1⟩
        have hdisj_x : Disjoint (D.outNbrsOn I x) (O.filter (fun y => D.adj x y)) :=
          Finset.disjoint_left.mpr fun y h1 h2 =>
            Finset.disjoint_left.mp hdisj_IO (D.mem_outNbrsOn.mp h1).1 (Finset.mem_filter.mp h2).1
        unfold HoleRotation.Digraph.outDegOn
        rw [hU, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj_x]; omega
      have hsum_I : ∑ x ∈ I, D.outDegOn I x = r.choose 2 := by
        have h2 : 2 * ∑ x ∈ I, D.outDegOn I x = r * (r - 1) := by
          have htot : ∀ x ∈ I, D.outDegOn I x + D.inDegOn I x = r - 1 := by
            intro x hxI
            have hxT : x ∈ T := (D.mem_inNbrsOn.mp hxI).1
            have hdisj : Disjoint (D.outNbrsOn I x) (D.inNbrsOn I x) := Finset.disjoint_left.mpr fun y h1 h2 =>
              hori x hxT y (D.mem_inNbrsOn.mp (D.mem_outNbrsOn.mp h1).1).1
                (D.mem_outNbrsOn.mp h1).2 (D.mem_inNbrsOn.mp h2).2
            have hunion : D.outNbrsOn I x ∪ D.inNbrsOn I x = I.erase x := by
              ext y; simp only [Finset.mem_union, D.mem_outNbrsOn, D.mem_inNbrsOn, Finset.mem_erase]
              constructor
              · rintro (⟨hyI, hxy⟩ | ⟨hyI, hyx⟩)
                · exact ⟨fun h => D.loopless x (h ▸ hxy), hyI⟩
                · exact ⟨fun h => D.loopless x (h ▸ hyx), hyI⟩
              · rintro ⟨hyx, hyI⟩
                rcases htourn x hxT y (D.mem_inNbrsOn.mp hyI).1 hyx.symm with h | h
                · exact Or.inl ⟨hyI, h⟩
                · exact Or.inr ⟨hyI, h⟩
            unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hxI, hIr]
          have hsum_oi : ∑ x ∈ I, (D.outDegOn I x + D.inDegOn I x) = r * (r - 1) := by
            rw [Finset.sum_congr rfl htot, Finset.sum_const, hIr, smul_eq_mul]
          rw [Finset.sum_add_distrib, ← D.sum_outDegOn_eq_sum_inDegOn I] at hsum_oi
          omega
        have hch2 : 2 * r.choose 2 = r * (r - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
        omega
      have hsum_IO : ∑ x ∈ I, (O.filter (fun y => D.adj x y)).card = IOArcs.card := by
        have h1 : ∀ x ∈ I, (O.filter (fun y => D.adj x y)).card = ∑ y ∈ O, if D.adj x y then 1 else 0 :=
          fun x _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
        dsimp only [IOArcs]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hsum_split : ∑ x ∈ I, D.outDegOn T x =
          r + ∑ x ∈ I, D.outDegOn I x + ∑ x ∈ I, (O.filter (fun y => D.adj x y)).card := by
        rw [Finset.sum_congr rfl hsplit_x, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, hIr, smul_eq_mul, mul_one]
      rw [hsum_out, hsum_I, hsum_IO] at hsum_split
      have hch2 : 2 * r.choose 2 = r * (r - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
      have hrr : r * r = r + r * (r - 1) := by
        cases r with
        | zero => simp
        | succ m => simp [Nat.mul_succ, Nat.succ_mul]; omega
      omega
    let SII : Finset (Finset V) := (I.powersetCard 2).image (insert v)
    let SOO : Finset (Finset V) := (O.powersetCard 2).image (insert v)
    let SIO : Finset (Finset V) := IOArcs.image (fun p => {v, p.1, p.2})
    have hSII_card : SII.card = r.choose 2 := by
      have hinj : Set.InjOn (insert v) (I.powersetCard 2 : Set (Finset V)) := by
        intro A hA B hB hEq
        have hA' : A ∈ I.powersetCard 2 := hA
        have hB' : B ∈ I.powersetCard 2 := hB
        have hvA : v ∉ A := fun h => hv_notI ((Finset.mem_powersetCard.mp hA').1 h)
        have hvB : v ∉ B := fun h => hv_notI ((Finset.mem_powersetCard.mp hB').1 h)
        have := congrArg (fun S => S.erase v) hEq
        rwa [Finset.erase_insert hvA, Finset.erase_insert hvB] at this
      rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hIr]
    have hSOO_card : SOO.card = r.choose 2 := by
      have hinj : Set.InjOn (insert v) (O.powersetCard 2 : Set (Finset V)) := by
        intro A hA B hB hEq
        have hA' : A ∈ O.powersetCard 2 := hA
        have hB' : B ∈ O.powersetCard 2 := hB
        have hvA : v ∉ A := fun h => hv_notO ((Finset.mem_powersetCard.mp hA').1 h)
        have hvB : v ∉ B := fun h => hv_notO ((Finset.mem_powersetCard.mp hB').1 h)
        have := congrArg (fun S => S.erase v) hEq
        rwa [Finset.erase_insert hvA, Finset.erase_insert hvB] at this
      rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hOr]
    have hSIO_card : SIO.card = r.choose 2 := by
      have hinj : Set.InjOn (fun p : V × V => ({v, p.1, p.2} : Finset V)) ↑IOArcs := by
        intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
        dsimp only at hEq
        have ha₁I : a₁ ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have hb₁O : b₁ ∈ O := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
        have ha₂I : a₂ ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        have hb₂O : b₂ ∈ O := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
        have ha_mem : a₁ ∈ ({v, a₂, b₂} : Finset V) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ {b₁})
        have ha_eq : a₁ = a₂ := by
          rcases Finset.mem_insert.mp ha_mem with rfl | h'
          · exact False.elim (hv_notI ha₁I)
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj_IO ha₁I (Finset.mem_singleton.mp h'' ▸ hb₂O))
        have hb_mem : b₁ ∈ ({v, a₂, b₂} : Finset V) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁))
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
    omega
  have hTri_card : Tri.card = (2 * r + 1) * r.choose 2 := by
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
    have h3 : ∑ v ∈ T, (Tri.filter (fun S => v ∈ S)).card = 3 * ((2 * r + 1) * r.choose 2) := by
      rw [Finset.sum_congr rfl hdeg_tri, Finset.sum_const, hcard, smul_eq_mul]; ring
    omega
  have hch_pos : 0 < r.choose 2 := Nat.choose_pos hr
  have hTri_pos : (0 : ℝ) < (Tri.card : ℝ) := by
    rw [hTri_card]; exact_mod_cast Nat.mul_pos (by omega) hch_pos
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  have hTri_sub_KP : Tri ⊆ KP := fun S hS =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1,
      hTri_kp S hS⟩
  let μ : Finset V → ℝ := fun K => if K ∈ Tri then (1 : ℝ) / (Tri.card : ℝ) else 0
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; split_ifs <;> positivity,
      fun K hK => by
        have hnot : K ∉ Tri := fun h => hK (hTri_sub_KP h)
        simp only [μ, hnot, ↓reduceIte], ?_⟩
    rw [← Finset.sum_subset hTri_sub_KP (fun K _ hnot => by simp only [μ, hnot, ↓reduceIte])]
    have hc : ∀ K ∈ Tri, μ K = (1 : ℝ) / (Tri.card : ℝ) := fun K hK => by simp only [μ, hK, ↓reduceIte]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    field_simp [hTri_pos.ne']
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hsub_v : Tri.filter (fun S => v ∈ S) ⊆ KP := (Finset.filter_subset _ Tri).trans hTri_sub_KP
  have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) =
      ((3 * r.choose 2 : ℕ) : ℝ) / (Tri.card : ℝ) := by
    rw [← Finset.sum_subset hsub_v (fun K _ hnot => by
      by_cases hvK : v ∈ K
      · have hnotT : K ∉ Tri := fun h => hnot (Finset.mem_filter.mpr ⟨h, hvK⟩)
        simp only [hvK, ↓reduceIte, μ, hnotT]
      · simp only [hvK, ↓reduceIte])]
    have hc : ∀ K ∈ Tri.filter (fun S => v ∈ S), (if v ∈ K then μ K else 0) = (1 : ℝ) / (Tri.card : ℝ) :=
      fun K hK => by
        rcases Finset.mem_filter.mp hK with ⟨hKT, hvK⟩
        simp only [hvK, ↓reduceIte, μ, hKT]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hdeg_tri v hvT, nsmul_eq_mul, mul_one_div]
  rw [hsum_v, hTri_card]
  have hch_ne : (r.choose 2 : ℝ) ≠ 0 := by exact_mod_cast hch_pos.ne'
  have hden_ne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hch_ne, hden_ne]
  exact le_rfl

omit [Fintype V] in
/-- Greedy proper `k`-coloring of a `(k - 1)`-degenerate subset `T`. -/
theorem exists_proper_coloring_of_degen (D : HoleRotation.Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (T : Finset V) (hdegen : ∀ S : Finset V, S ⊆ T → S.Nonempty → ∃ v ∈ S, D.totDegOn S v < k) :
    ∃ col : V → Fin k, ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v := by
  have haux : ∀ S : Finset V, S ⊆ T →
      ∃ col : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, D.adj u v → col u ≠ col v := by
    intro S
    induction hm : S.card using Nat.strong_induction_on generalizing S with
    | h m ihm =>
      intro hST
      by_cases hSne : S.Nonempty
      · obtain ⟨v₀, hv₀, hdeg⟩ := hdegen S hST hSne
        have hlt : (S.erase v₀).card < m := by rw [← hm]; exact Finset.card_erase_lt_of_mem hv₀
        obtain ⟨col', hcol'⟩ := ihm (S.erase v₀).card hlt (S.erase v₀) rfl
          ((Finset.erase_subset v₀ S).trans hST)
        have hused_lt : ((D.undirNbrsOn S v₀).image col').card < (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          calc ((D.undirNbrsOn S v₀).image col').card
              ≤ D.totDegOn S v₀ := Finset.card_image_le
            _ < k := hdeg
        obtain ⟨c₀, -, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        let col : V → Fin k := Function.update col' v₀ c₀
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
        exact ⟨fun _ => ⟨0, by omega⟩, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  exact haux T Finset.Subset.rfl

/-- **Theorem 2.1 (Core Degree-Sensitive Brooks Even-Color Pairing KP-Cover Bound, All `r ≥ 3`):**
Every finite induced subdigraph `D[T]` (arbitrary digons allowed) with `Δ⁻(D[T]) ≤ r` (`r ≥ 3`)
has a probability distribution over its hereditarily kernel-perfect subsets covering every vertex
`v ∈ T` with marginal probability at least `kappaBrooksDeg r (D.inDegOn T v)`. -/
theorem brooks_even_color_pairing_kp_bound (D : HoleRotation.Digraph V) {r : ℕ} (hr : 3 ≤ r)
    (T : Finset V) (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ r) :
    HasKPCoverProbFn D T (fun v => kappaBrooksDeg r (D.inDegOn T v)) := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hTne : T.Nonempty
    · by_cases hstrong : ∀ u ∈ T, ∀ v ∈ T, Relation.ReflTransGen (D.stepIn T) u v
      · by_cases hcore : ∃ W : Finset V, W ⊆ T ∧ W.Nonempty ∧ ∀ w ∈ W, 2 * r ≤ D.totDegOn W w
        · rcases hcore with ⟨W, hWT, hWne, hW2r⟩
          have hW_in_le : ∀ w ∈ W, D.inDegOn W w ≤ r := fun w hw =>
            (D.inDegOn_mono hWT w).trans (hΔ w (hWT hw))
          have hW_tot_le : ∀ w ∈ W, D.totDegOn W w ≤ D.outDegOn W w + D.inDegOn W w := fun w _ => by
            unfold HoleRotation.Digraph.totDegOn HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
            rw [D.undirNbrsOn_eq_union W w]
            exact Finset.card_union_le _ _
          have hsum_eq : ∑ w ∈ W, D.totDegOn W w = (2 * r) * W.card ∧
              ∑ w ∈ W, D.inDegOn W w = r * W.card := by
            have h1 : (2 * r) * W.card ≤ ∑ w ∈ W, D.totDegOn W w := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW2r
            have h2 : ∑ w ∈ W, D.totDegOn W w ≤ ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) :=
              Finset.sum_le_sum hW_tot_le
            have h3 : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 2 * ∑ w ∈ W, D.inDegOn W w := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W]; ring
            have h4 : ∑ w ∈ W, D.inDegOn W w ≤ r * W.card := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW_in_le
            have hmul : (2 * r) * W.card = 2 * (r * W.card) := by ring
            omega
          have hW_inr : ∀ w ∈ W, D.inDegOn W w = r := fun w hw => by
            by_contra hne
            have hlt1 : D.inDegOn W w < r := by have := hW_in_le w hw; omega
            have hlt := Finset.sum_lt_sum (fun u hu => hW_in_le u hu) ⟨w, hw, hlt1⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_tot2r : ∀ w ∈ W, D.totDegOn W w = 2 * r := fun w hw => by
            by_contra hne
            have hgt1 : 2 * r < D.totDegOn W w := by have := hW2r w hw; omega
            have hlt := Finset.sum_lt_sum (fun u hu => hW2r u hu) ⟨w, hw, hgt1⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_no_in_ext : ∀ u ∈ T, ∀ w ∈ W, D.adj u w → u ∈ W := by
            intro u huT w hwW huw
            have hsub : D.inNbrsOn W w ⊆ D.inNbrsOn T w := Finset.filter_subset_filter _ hWT
            have hcard : (D.inNbrsOn T w).card ≤ (D.inNbrsOn W w).card := by
              change D.inDegOn T w ≤ D.inDegOn W w; rw [hW_inr w hwW]; exact hΔ w (hWT hwW)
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
          have hT_out_le_eq : ∀ w ∈ W, D.outDegOn W w + D.inDegOn W w = 2 * r := by
            have hsum_oi : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = (2 * r) * W.card := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W, hsum_eq.2]; ring
            intro w hw
            have hge : 2 * r ≤ D.outDegOn W w + D.inDegOn W w := by
              have := hW_tot_le w hw; have := hW_tot2r w hw; omega
            by_contra hne
            have hgt : 2 * r < D.outDegOn W w + D.inDegOn W w := by omega
            have hlt : ∑ _u ∈ W, 2 * r < ∑ u ∈ W, (D.outDegOn W u + D.inDegOn W u) :=
              Finset.sum_lt_sum (fun u hu => by have := hW_tot_le u hu; have := hW_tot2r u hu; omega)
                ⟨w, hw, hgt⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hT_reg : ∀ w ∈ W, D.inDegOn W w = r ∧ D.outDegOn W w = r ∧ D.totDegOn W w = 2 * r :=
            fun w hw => by
              have := hW_inr w hw; have := hT_out_le_eq w hw; have := hW_tot2r w hw
              exact ⟨by omega, by omega, by omega⟩
          have hT_ori : ∀ u ∈ W, ∀ v ∈ W, D.adj u v → ¬ D.adj v u := by
            intro u hu v hv huv hvu
            have hcard_u : (D.outNbrsOn W u ∪ D.inNbrsOn W u).card = 2 * r := by
              rw [← D.undirNbrsOn_eq_union W u]; exact hW_tot2r u hu
            have hcard_inter : 1 ≤ (D.outNbrsOn W u ∩ D.inNbrsOn W u).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
                ⟨D.mem_outNbrsOn.mpr ⟨hv, huv⟩, D.mem_inNbrsOn.mpr ⟨hv, hvu⟩⟩⟩
            have hiu := Finset.card_union_add_card_inter (D.outNbrsOn W u) (D.inNbrsOn W u)
            have := hT_out_le_eq u hu
            unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn at this
            omega
          have hW_ge : 2 * r + 1 ≤ W.card := by
            obtain ⟨w₀, hw₀⟩ := hWne
            have hsub : D.undirNbrsOn W w₀ ⊆ W.erase w₀ := fun u hu =>
              Finset.mem_erase.mpr ⟨by rintro rfl; rcases (D.mem_undirNbrsOn.mp hu).2 with h | h <;> exact D.loopless u h,
                (D.mem_undirNbrsOn.mp hu).1⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hw₀] at hle
            have h2r := hW_tot2r w₀ hw₀; unfold HoleRotation.Digraph.totDegOn at h2r; omega
          by_cases hcard_eq : W.card = 2 * r + 1
          · have ht := regular_odd_tournament_kp_cover D (by omega) W hcard_eq hT_ori hT_reg
            exact hasKPCoverProbFn_mono ht fun w hw => by
              rw [hW_inr w hw]
              exact (kappaBrooks_lt_three_div hr).le
          · have hconn_u : ∀ u ∈ W, ∀ v ∈ W, D.undirReach W u v := fun u hu v hv =>
              Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) u v (hstrong u hu v hv)
            obtain ⟨col, hcol⟩ := IndegreeFive.brooks_regular_coloring D (Δ := 2 * r) (by omega)
              W hconn_u hW_tot2r (by omega)
            exact hasKPCoverProbFn_of_even_coloring D W (by omega) hcol
        · push Not at hcore
          obtain ⟨col, hcol⟩ := exists_proper_coloring_of_degen D (k := 2 * r) (by omega) T hcore
          exact hasKPCoverProbFn_of_even_coloring D T (by omega) hcol
      · push Not at hstrong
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
        exact hasKPCoverProbFn_of_outClosed D hCT hno_CR hC_prob hR_prob
          (fun v _ => kappaBrooksDeg_anti r (D.inDegOn_mono hCT v))
          (fun v _ => kappaBrooksDeg_anti r (D.inDegOn_mono Finset.sdiff_subset v))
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

/-- Uniform constant-floor corollary of `brooks_even_color_pairing_kp_bound`. -/
theorem brooks_even_color_pairing_kp_cover (D : HoleRotation.Digraph V) {r : ℕ} (hr : 3 ≤ r)
    (T : Finset V) (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ r) :
    HasKPCoverProb D T (kappaBrooks r) :=
  hasKPCoverProbFn_mono (brooks_even_color_pairing_kp_bound D hr T hΔ)
    (fun v hv => kappaBrooksDeg_anti r (hΔ v hv))

/-- **Theorem 2.1 (All-`d` Unconditional `v_QK` Distribution Form, `d ≥ 4`, Arbitrary Digons):**
Every finite sink-free loopless digraph with `Δ⁻(D) ≤ d` (`d ≥ 4`) has a 2-QK probability
distribution assigning marginal load `≤ 1 - kappaBrooks (d - 1)` to every vertex. -/
theorem deltaIn_le_d_vQK_dist_brooks (D : HoleRotation.Digraph V) {d : ℕ} (hd : 4 ≤ d)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d) :
    HasQKLoadLe D (1 - kappaBrooks (d - 1)) := by
  refine kp_cover_exit_vQK_dist D hsf (kappaBrooks_le_half (by omega)) (fun S hS ex hex => ?_)
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := Finset.disjoint_left.mpr fun s hs hT => by
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  have hT_inDeg : ∀ y ∈ T, D.inDegOn T y ≤ d - 1 := by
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
  exact brooks_even_color_pairing_kp_cover D (by omega) T hT_inDeg

/-- **Theorem 2.1 (All-`d` Unconditional `DPCG.vQK` Bound, `d ≥ 4`, Arbitrary Digons):** -/
theorem deltaIn_le_d_vQK_brooks [Nonempty V] [DecidableEq V]
    (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    {d : ℕ} (hd : 4 ≤ d) (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ d) :
    DPCG.vQK D 2 ≤ 1 - kappaBrooks (d - 1) := by
  have hΔ_hr : ∀ v : V, (dpcgToHR D).inDeg v ≤ d := by
    intro v
    have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
      ext u; simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
    dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
    rw [heq]; exact hΔ v
  exact dpcg_vQK_le_of_hr_probDist D
    (deltaIn_le_d_vQK_dist_brooks (dpcgToHR D) hd ((dpcgToHR_isSinkFree_iff D).mpr hsf) hΔ_hr)

/-- **Theorem 2.1 (`Δ⁻(D) ≤ 5` Unconditional `v_QK ≤ 5 / 7`, Improving `11 / 15` and `229 / 315`!):** -/
theorem deltaIn_le_five_vQK_le_five_sevenths [Nonempty V] [DecidableEq V]
    (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 5) :
    DPCG.vQK D 2 ≤ 5 / 7 ∧ (5 / 7 : ℝ) < 229 / 315 := by
  have h := deltaIn_le_d_vQK_brooks D (d := 5) (by omega) hsf hΔ
  rw [show (5 - 1 : ℕ) = 4 by rfl, kappaBrooks_four] at h
  exact ⟨by linarith, by norm_num⟩

/-- **Theorem 2.1 (`Δ⁻(D) ≤ 6` Unconditional `v_QK ≤ 241 / 315`, Improving `7 / 9` and `1075 / 1386`!):** -/
theorem deltaIn_le_six_vQK_le_241_315 [Nonempty V] [DecidableEq V]
    (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 6) :
    DPCG.vQK D 2 ≤ 241 / 315 ∧ (241 / 315 : ℝ) < 1075 / 1386 := by
  have h := deltaIn_le_d_vQK_brooks D (d := 6) (by omega) hsf hΔ
  rw [show (6 - 1 : ℕ) = 5 by rfl, kappaBrooks_five] at h
  exact ⟨by linarith, by norm_num⟩

end BrooksEvenColorPairing

/-! ## Section 3: Theorem 2.2 — Proper `k`-Coloring `v_QK` Closure, `MAD < k`, and `Δ⁻ ≤ 4` Subclasses -/

section ProperColoringAndMAD

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Predicate `MAD(U(D)) < k`: every nonempty vertex subset `S` has strict underlying average
degree less than `k` (`∑_{v ∈ S} totDegOn S v < k * |S|`, counting digons once as undirected edges). -/
def HasMADLt (D : HoleRotation.Digraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∑ v ∈ S, D.totDegOn S v < k * S.card

/-- `MAD(U(D)) < k` (`k ≥ 1`) implies `(k - 1)`-degeneracy and hence proper `k`-colorability. -/
theorem exists_proper_coloring_of_mad_lt (D : HoleRotation.Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (hmad : HasMADLt D k) :
    ∃ col : V → Fin k, ∀ u v : V, D.adj u v → col u ≠ col v := by
  have hdegen : ∀ S : Finset V, S ⊆ Finset.univ → S.Nonempty → ∃ v ∈ S, D.totDegOn S v < k := by
    intro S _ hSne
    by_contra hno; push Not at hno
    have hge : k * S.card ≤ ∑ v ∈ S, D.totDegOn S v := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hno
    have hlt := hmad S hSne
    omega
  obtain ⟨col, hcol⟩ := exists_proper_coloring_of_degen D hk Finset.univ hdegen
  exact ⟨col, fun u v huv => hcol u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

/-- Every digraph with `Δ⁺(D) ≤ 2` (arbitrary digons allowed) satisfies `MAD(U(D)) < 5`. -/
lemma mad_lt_five_of_outDeg_le_two (D : HoleRotation.Digraph V)
    (hΔout : ∀ v : V, D.outDeg v ≤ 2) : HasMADLt D 5 := by
  intro S hSne
  have htot_le : ∑ v ∈ S, D.totDegOn S v ≤ ∑ v ∈ S, (D.outDegOn S v + D.inDegOn S v) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold HoleRotation.Digraph.totDegOn HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
    rw [D.undirNbrsOn_eq_union S v]
    exact Finset.card_union_le _ _
  have hsum_oi : ∑ v ∈ S, (D.outDegOn S v + D.inDegOn S v) = 2 * ∑ v ∈ S, D.outDegOn S v := by
    rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn S]; ring
  have hout_le : ∑ v ∈ S, D.outDegOn S v ≤ 2 * S.card := by
    calc ∑ v ∈ S, D.outDegOn S v
        ≤ ∑ v ∈ S, D.outDeg v :=
            Finset.sum_le_sum fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
      _ ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v _ => hΔout v
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  omega

/-- Uniform 2-color bipartite pairs over a proper `k`-coloring (`k ≥ 2`) give a kernel-perfect
cover distribution on any subset `T` with marginal probability `2 / k` at every vertex. -/
theorem proper_coloring_kp_cover (D : HoleRotation.Digraph V) {k : ℕ} (hk : 2 ≤ k)
    (T : Finset V) (col : V → Fin k)
    (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v) :
    HasKPCoverProb D T (2 / (k : ℝ)) := by
  let pairs : Finset (Fin k × Fin k) := (Finset.univ : Finset (Fin k)).offDiag
  have hpairs_card : pairs.card = k * (k - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases k with
    | zero => omega
    | succ m => simp [Nat.mul_succ]
  have hpairs_pos : (0 : ℝ) < (pairs.card : ℝ) := by
    rw [hpairs_card]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  let pairSet (q : Fin k × Fin k) : Finset V :=
    T.filter (fun v => col v = q.1) ∪ T.filter (fun v => col v = q.2)
  have hcol_ind : ∀ c : Fin k, D.IsIndep (T.filter (fun v => col v = c)) := by
    intro c u hu v hv hadj
    exact hproper u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hpair_kp : ∀ q ∈ pairs, D.IsKernelPerfect (pairSet q) := fun q _ =>
    TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind q.1) (hcol_ind q.2)
  have hpair_sub : ∀ q ∈ pairs, pairSet q ⊆ T := fun q _ =>
    Finset.union_subset (Finset.filter_subset _ T) (Finset.filter_subset _ T)
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let μ : Finset V → ℝ := fun K =>
    ((pairs.filter (fun q => pairSet q = K)).card : ℝ) / (pairs.card : ℝ)
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => div_nonneg (Nat.cast_nonneg _) hpairs_pos.le, fun K hK => ?_, ?_⟩
    · have hemp : pairs.filter (fun q => pairSet q = K) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hq hEq
        exact hK (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hEq ▸ hpair_sub q hq), hEq ▸ hpair_kp q hq⟩)
      simp [μ, hemp]
    · have hpart : KP.biUnion (fun K => pairs.filter (fun q => pairSet q = K)) = pairs := by
        ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨pairSet q,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hpair_sub q hq), hpair_kp q hq⟩, hq, rfl⟩⟩
      have hdisj : Set.PairwiseDisjoint (↑KP : Set (Finset V))
          (fun K => pairs.filter (fun q => pairSet q = K)) :=
        fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun q h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsum : ∑ K ∈ KP, (pairs.filter (fun q => pairSet q = K)).card = pairs.card := by
        rw [← Finset.card_biUnion hdisj, hpart]
      simp only [μ, ← Finset.sum_div, ← Nat.cast_sum, hsum]
      exact div_self hpairs_pos.ne'
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hpart_v : (KP.filter (fun K => v ∈ K)).biUnion (fun K => pairs.filter (fun q => pairSet q = K)) =
      pairs.filter (fun q => v ∈ pairSet q) := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨K, ⟨_, hvK⟩, hq, rfl⟩; exact ⟨hq, hvK⟩
    · rintro ⟨hq, hvq⟩
      exact ⟨pairSet q, ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hpair_sub q hq), hpair_kp q hq⟩, hvq⟩,
        hq, rfl⟩
  have hdisj_v : Set.PairwiseDisjoint (↑(KP.filter (fun K => v ∈ K)) : Set (Finset V))
      (fun K => pairs.filter (fun q => pairSet q = K)) :=
    fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun q h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) =
      ((pairs.filter (fun q => v ∈ pairSet q)).card : ℝ) / (pairs.card : ℝ) := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    have hc := (Finset.card_biUnion hdisj_v).symm.trans (congrArg Finset.card hpart_v)
    rw [← Nat.cast_sum]; exact_mod_cast hc
  rw [hsum_v]
  let c₀ : Fin k := col v
  let A₁ : Finset (Fin k × Fin k) := (Finset.univ.erase c₀).image (fun c => (c₀, c))
  let A₂ : Finset (Fin k × Fin k) := (Finset.univ.erase c₀).image (fun c => (c, c₀))
  have hA₁_sub : A₁ ⊆ pairs.filter (fun q => v ∈ pairSet q) := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      (Finset.ne_of_mem_erase hc).symm⟩, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, rfl⟩)⟩
  have hA₂_sub : A₂ ⊆ pairs.filter (fun q => v ∈ pairSet q) := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      Finset.ne_of_mem_erase hc⟩, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, rfl⟩)⟩
  have hdisj_A : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun q h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨c₂, hc₂, hEq⟩
    exact Finset.ne_of_mem_erase hc₂ (Prod.mk.inj hEq).1
  have hA₁_card : A₁.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
  have hA₂_card : A₂.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
  have hcnt : 2 * (k - 1) ≤ (pairs.filter (fun q => v ∈ pairSet q)).card := by
    calc 2 * (k - 1) = (A₁ ∪ A₂).card := by rw [Finset.card_union_of_disjoint hdisj_A, hA₁_card, hA₂_card]; omega
      _ ≤ (pairs.filter (fun q => v ∈ pairSet q)).card := Finset.card_le_card (Finset.union_subset hA₁_sub hA₂_sub)
  have hcnt_r : (2 * ((k - 1 : ℕ) : ℝ)) ≤ ((pairs.filter (fun q => v ∈ pairSet q)).card : ℝ) := by
    exact_mod_cast hcnt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hpair_r : (pairs.card : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by rw [hpairs_card, Nat.cast_mul]
  rw [hpair_r, div_le_div_iff₀ hk_pos (mul_pos hk_pos hk1_pos)]
  nlinarith

/-- Every sink-free properly `k`-colorable digraph (`k ≥ 2`, arbitrary digons allowed) has a
2-QK probability distribution with marginal load `≤ max (1 / 2) (1 - 2 / k)`. -/
theorem proper_coloring_vQK_dist (D : HoleRotation.Digraph V) {k : ℕ} (hk : 2 ≤ k)
    (hsf : D.IsSinkFree) (col : V → Fin k)
    (hproper : ∀ u v : V, D.adj u v → col u ≠ col v) :
    HasQKLoadLe D (max (1 / 2 : ℝ) (1 - 2 / (k : ℝ))) := by
  let κ : ℝ := min (1 / 2 : ℝ) (2 / (k : ℝ))
  have hκ_le : κ ≤ 1 / 2 := min_le_left _ _
  have h1sub : 1 - κ = max (1 / 2 : ℝ) (1 - 2 / (k : ℝ)) := by
    dsimp only [κ]
    by_cases h : (1 / 2 : ℝ) ≤ 2 / (k : ℝ)
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
  rw [← h1sub]
  refine kp_cover_exit_vQK_dist D hsf hκ_le (fun S _ ex _ => ?_)
  exact hasKPCoverProbFn_mono
    (proper_coloring_kp_cover D hk (S.image ex) col (fun u _ v _ hadj => hproper u v hadj))
    (fun _ _ => min_le_right _ _)

/-- **Theorem 2.2 (`Δ⁻(D) ≤ 4` Five-Colorable Exit Closure Below `19 / 30`):**
For every finite nonempty sink-free loopless digraph `D` (arbitrary digons allowed) with
`Δ⁻(D) ≤ 4` and either `Δ⁺(D) ≤ 2` or `MAD(U(D)) < 5`, `DPCG.vQK D 2 ≤ 3 / 5 < 19 / 30`. -/
theorem deltaIn_le_four_fiveColorable_vQK_le_three_fifths [Nonempty V] [DecidableEq V]
    (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (_hΔin : ∀ v : V, (D.inN v).card ≤ 4)
    (hsub : (∀ v : V, (D.outN v).card ≤ 2) ∨ HasMADLt (dpcgToHR D) 5) :
    DPCG.vQK D 2 ≤ 3 / 5 ∧ (3 / 5 : ℝ) < 19 / 30 := by
  have hmad : HasMADLt (dpcgToHR D) 5 := by
    rcases hsub with hout | hmad
    · refine mad_lt_five_of_outDeg_le_two (dpcgToHR D) fun v => ?_
      have heq : (dpcgToHR D).outNbrsOn Finset.univ v = D.outN v := by
        ext u; simp [HoleRotation.Digraph.mem_outNbrsOn, DPCG.SimpleDigraph.mem_outN, dpcgToHR]
      dsimp only [HoleRotation.Digraph.outDeg, HoleRotation.Digraph.outDegOn]
      rw [heq]; exact hout v
    · exact hmad
  obtain ⟨col, hcol⟩ := exists_proper_coloring_of_mad_lt (dpcgToHR D) (by omega) hmad
  have hdist := proper_coloring_vQK_dist (dpcgToHR D) (by omega : 2 ≤ 5)
    ((dpcgToHR_isSinkFree_iff D).mpr hsf) col hcol
  have hv := dpcg_vQK_le_of_hr_probDist D hdist
  have hmax : max (1 / 2 : ℝ) (1 - 2 / ((5 : ℕ) : ℝ)) = 3 / 5 := by norm_num
  rw [hmax] at hv
  exact ⟨hv, by norm_num⟩

end ProperColoringAndMAD

/-! ## Section 4: Theorem 3.1 — Chromatic Heaviest-Pair Half-Credit Peeling Theorem -/

section ChromaticHalfCov

/-- Chromatic half-credit peeling constant `α_k` defined recursively by
`α_1 = α_2 = 1 / 2`, `α_k = (2 + (k - 2) * α_{k - 2}) / (2 * k)` for `k ≥ 3`. -/
noncomputable def alphaHalfCov : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1 / 2
  | n + 3 => (2 + ((n + 1 : ℕ) : ℝ) * alphaHalfCov (n + 1)) / (2 * ((n + 3 : ℕ) : ℝ))

@[simp] lemma alphaHalfCov_one : alphaHalfCov 1 = 1 / 2 := rfl
@[simp] lemma alphaHalfCov_two : alphaHalfCov 2 = 1 / 2 := rfl

lemma alphaHalfCov_three : alphaHalfCov 3 = 5 / 12 := by
  change (2 + ((1 : ℕ) : ℝ) * (1 / 2)) / (2 * ((3 : ℕ) : ℝ)) = 5 / 12
  norm_num

lemma alphaHalfCov_four : alphaHalfCov 4 = 3 / 8 := by
  change (2 + ((2 : ℕ) : ℝ) * (1 / 2)) / (2 * ((4 : ℕ) : ℝ)) = 3 / 8
  norm_num

lemma alphaHalfCov_five : alphaHalfCov 5 = 13 / 40 := by
  have h3 : alphaHalfCov 3 = 5 / 12 := alphaHalfCov_three
  change (2 + ((3 : ℕ) : ℝ) * alphaHalfCov 3) / (2 * ((5 : ℕ) : ℝ)) = 13 / 40
  rw [h3]; norm_num

/-- Exact closed form for even chromatic number `2 * m` (`m ≥ 1`): `(1 - 2^{-m}) / m`. -/
theorem alphaHalfCov_even {m : ℕ} (hm : 1 ≤ m) :
    alphaHalfCov (2 * m) = (1 - (2 : ℝ)⁻¹ ^ m) / (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, mul_one, alphaHalfCov_two, pow_one, Nat.cast_one, div_one]
      norm_num
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hprev := ih hk
      have heq : 2 * (k + 1 + 1) = (2 * k + 1) + 3 := by omega
      have hsub : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [heq]
      change (2 + ((2 * k + 1 + 1 : ℕ) : ℝ) * alphaHalfCov (2 * k + 1 + 1)) /
          (2 * ((2 * k + 1 + 3 : ℕ) : ℝ)) = _
      rw [← hsub, hprev]
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2_ne : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2k_cast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have h2k3_cast : ((2 * k + 1 + 3 : ℕ) : ℝ) = 2 * ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2k_cast, h2k3_cast, pow_succ]
      field_simp [hk_ne, hk2_ne]
      ring

/-- Exact closed form for odd chromatic number `2 * m + 1` (`m ≥ 0`):
`(2 - 3 * 2^{-(m + 1)}) / (2 * m + 1)`. -/
theorem alphaHalfCov_odd (m : ℕ) :
    alphaHalfCov (2 * m + 1) = (2 - 3 * (2 : ℝ)⁻¹ ^ (m + 1)) / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, alphaHalfCov_one, pow_one, Nat.cast_zero]
    norm_num
  | succ k ih =>
    have heq : 2 * (k + 1) + 1 = (2 * k) + 3 := by omega
    rw [heq]
    change (2 + ((2 * k + 1 : ℕ) : ℝ) * alphaHalfCov (2 * k + 1)) /
        (2 * ((2 * k + 3 : ℕ) : ℝ)) = _
    rw [ih]
    have h1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2_ne : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hc1 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    have hc2 : ((2 * k + 3 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hc1, hc2, pow_succ]
    field_simp [h1_ne, h2_ne]
    ring

lemma alphaHalfCov_le_half (k : ℕ) : alphaHalfCov k ≤ 1 / 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [alphaHalfCov]
    | 1 => simp [alphaHalfCov]
    | 2 => simp [alphaHalfCov]
    | n + 3 =>
      have hprev := ih (n + 1) (by omega)
      change (2 + ((n + 1 : ℕ) : ℝ) * alphaHalfCov (n + 1)) / (2 * ((n + 3 : ℕ) : ℝ)) ≤ 1 / 2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hn : ((n + 3 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
      have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- **Theorem 3.1 (Chromatic Heaviest-Pair Half-Credit Peeling Theorem):**
Every finite loopless properly `k`-colorable digraph `D` (`k ≥ 1`, arbitrary digons and sinks
allowed) satisfies `D.HasHalfCovGe (alphaHalfCov k)`. -/
theorem chromatic_heaviest_pair_halfCov_ge.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Coverage.Digraph V)
      (col : V → Fin k), (∀ u v : V, D.adj u v → col u ≠ col v) →
      D.HasHalfCovGe (alphaHalfCov k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ D col hproper
    match k with
    | 0 => omega
    | 1 =>
      intro f hf
      have hind : D.IsIndep Finset.univ := fun u _ v _ hadj =>
        hproper u v hadj (Subsingleton.elim (col u) (col v))
      have hqk : D.IsQuasiKernel Finset.univ :=
        ⟨hind, Finset.eq_univ_iff_forall.mpr fun v => D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_univ v))⟩
      refine ⟨Finset.univ, hqk, ?_⟩
      simp only [alphaHalfCov_one, Coverage.Digraph.halfWeight]
      have hnn : 0 ≤ ∑ v ∈ D.inN Finset.univ, f v := Finset.sum_nonneg fun v _ => hf v
      linarith
    | 2 =>
      intro f hf
      let C₀ : Finset V := Finset.univ.filter (fun v => col v = ⟨0, by omega⟩)
      let C₁ : Finset V := Finset.univ.filter (fun v => col v = ⟨1, by omega⟩)
      have hC₀ : D.IsIndep C₀ := fun u hu v hv hadj =>
        hproper u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      have hC₁ : D.IsIndep C₁ := fun u hu v hv hadj =>
        hproper u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      have huniv : C₀ ∪ C₁ = Finset.univ := by
        ext v; simp only [C₀, C₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        match h : col v with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr rfl
      have hKP : D.IsKP Finset.univ := huniv ▸ D.isKP_of_bipartite hC₀ hC₁
      obtain ⟨K, _, hKind, hKcov⟩ := hKP Finset.univ Finset.Subset.rfl
      have hK_cl : D.closedIn K = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v => hKcov (Finset.mem_univ v)
      have hK_qk : D.IsQuasiKernel K :=
        ⟨hKind, Finset.eq_univ_iff_forall.mpr fun v => D.subset_closedIn _ (hK_cl ▸ Finset.mem_univ v)⟩
      refine ⟨K, hK_qk, ?_⟩
      have hsplit : ∑ v : V, f v = (∑ v ∈ K, f v) + ∑ v ∈ D.inN K, f v := by
        rw [← D.sum_closedIn_of_isIndep hKind, hK_cl]
      have hnn : 0 ≤ ∑ v ∈ D.inN K, f v := Finset.sum_nonneg fun v _ => hf v
      simp only [alphaHalfCov_two, Coverage.Digraph.halfWeight]
      linarith
    | m + 3 =>
      intro f hf
      let part : Fin (m + 3) → Finset V := fun i => Finset.univ.filter fun v => col v = i
      have hpart_ind : ∀ i : Fin (m + 3), D.IsIndep (part i) := fun i u hu v hv hadj =>
        hproper u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      let a : Fin (m + 3) → ℝ := fun i => ∑ v ∈ part i, f v
      let S : ℝ := ∑ v : V, f v
      have hsum_a : ∑ i : Fin (m + 3), a i = S := by
        have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := col) (f := f) (fun _ _ => Finset.mem_univ _)
        simpa [a, part, S] using this
      let pairs : Finset (Fin (m + 3) × Fin (m + 3)) := (Finset.univ : Finset (Fin (m + 3))).offDiag
      have hpairs_ne : pairs.Nonempty :=
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            fun h => by have := congrArg Fin.val h; simp at this⟩⟩
      have hpairs_card : pairs.card = (m + 3) * (m + 2) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        have h : (m + 3) * (m + 3) - (m + 3) = (m + 3) * (m + 2) := by
          have : (m + 3) * (m + 3) = (m + 3) * (m + 2) + (m + 3) := by ring
          omega
        exact h
      have hsum_pairs : ∑ q ∈ pairs, (a q.1 + a q.2) = 2 * ((m + 2 : ℕ) : ℝ) * S := by
        have hfilt : pairs = (Finset.univ ×ˢ Finset.univ).filter fun q : Fin (m + 3) × Fin (m + 3) => q.1 ≠ q.2 := by
          ext ⟨i, j⟩; simp [pairs]
        rw [hfilt, Finset.sum_filter, Finset.sum_product]
        have hinner : ∀ i : Fin (m + 3), (∑ j : Fin (m + 3), if i ≠ j then a i + a j else 0) =
            ((m + 2 : ℕ) : ℝ) * a i + (S - a i) := by
          intro i
          have hadd : (∑ j : Fin (m + 3), (a i + a j)) =
              (∑ j : Fin (m + 3), if i ≠ j then a i + a j else 0) + (a i + a i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
            exact Finset.sum_congr rfl fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hsum_a] at hadd
          have hc : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hc] at hadd; linarith
        rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum_a]
        have hc : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hc]; ring
      obtain ⟨q₀, hq₀, hmax⟩ := pairs.exists_max_image (fun q => a q.1 + a q.2) hpairs_ne
      have hne0 : q₀.1 ≠ q₀.2 := (Finset.mem_offDiag.mp hq₀).2.2
      have hge_pair : (2 / ((m + 3 : ℕ) : ℝ)) * S ≤ a q₀.1 + a q₀.2 := by
        have hle_sum : ∑ q ∈ pairs, (a q.1 + a q.2) ≤ (pairs.card : ℝ) * (a q₀.1 + a q₀.2) := by
          calc ∑ q ∈ pairs, (a q.1 + a q.2)
              ≤ ∑ _q ∈ pairs, (a q₀.1 + a q₀.2) := Finset.sum_le_sum fun q hq => hmax q hq
            _ = (pairs.card : ℝ) * (a q₀.1 + a q₀.2) := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_pairs, hpairs_card, Nat.cast_mul] at hle_sum
        have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
        have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hm3_pos]
        nlinarith
      let i₁ : Fin (m + 3) := min q₀.1 q₀.2
      let i₂ : Fin (m + 3) := max q₀.1 q₀.2
      have hi12 : i₁ < i₂ := by
        dsimp only [i₁, i₂]
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hgt
      have hdisj_T1 : Disjoint (part i₁) (part i₂) := Finset.disjoint_left.mpr fun v h1 h2 =>
        hi12.ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      let T₁ : Finset V := part i₁ ∪ part i₂
      have hT₁_sum : ∑ v ∈ T₁, f v = a q₀.1 + a q₀.2 := by
        rw [Finset.sum_union hdisj_T1]
        dsimp only [a, i₁, i₂]
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le, add_comm]
      have hKP₁ : D.IsKP T₁ := D.isKP_of_bipartite (hpart_ind i₁) (hpart_ind i₂)
      obtain ⟨Q₁, hQ₁, hT₁_sub, _⟩ := D.target_lemma hKP₁
      let W : Finset V := Finset.univ \ D.closedIn Q₁
      let DW : Coverage.Digraph {v : V // v ∈ W} := D.induce W
      have hW_ne_col : ∀ w : {v : V // v ∈ W}, col w.1 ≠ i₁ ∧ col w.1 ≠ i₂ := by
        intro w
        have hnot : w.1 ∉ T₁ := fun h => (Finset.mem_sdiff.mp w.2).2 (hT₁_sub h)
        exact ⟨fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
          fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩
      let colW : {v : V // v ∈ W} → Fin (m + 1) := fun w =>
        if h1 : (col w.1).val < i₁.val then ⟨(col w.1).val, by have := i₂.isLt; have := hi12; omega⟩
        else if h2 : (col w.1).val < i₂.val then ⟨(col w.1).val - 1, by have := i₂.isLt; omega⟩
        else ⟨(col w.1).val - 2, by have := (col w.1).isLt; omega⟩
      have hcolW_proper : ∀ u v : {v : V // v ∈ W}, DW.adj u v → colW u ≠ colW v := by
        intro u v huv heq
        have hne_col : (col u.1).val ≠ (col v.1).val := fun h => hproper u.1 v.1 huv (Fin.ext h)
        have hu1 : (col u.1).val ≠ i₁.val := fun h => (hW_ne_col u).1 (Fin.ext h)
        have hu2 : (col u.1).val ≠ i₂.val := fun h => (hW_ne_col u).2 (Fin.ext h)
        have hv1 : (col v.1).val ≠ i₁.val := fun h => (hW_ne_col v).1 (Fin.ext h)
        have hv2 : (col v.1).val ≠ i₂.val := fun h => (hW_ne_col v).2 (Fin.ext h)
        have hval := congrArg Fin.val heq
        simp only [colW] at hval
        have hi12v : i₁.val < i₂.val := hi12
        split_ifs at hval <;> simp only [] at hval <;> omega
      have hIH := ih (m + 1) (by omega) (by omega) DW colW hcolW_proper (fun w => f w.1) (fun w => hf w.1)
      obtain ⟨Qsub, hQsub_qk, hQsub_hw⟩ := hIH
      let Q' : Finset V := Qsub.map ⟨Subtype.val, Subtype.val_injective⟩
      have hQ'_on : D.IsQuasiKernelOn W Q' := (D.isQuasiKernel_induce_iff).mp hQsub_qk
      have hQ'_in_eq : ∑ v ∈ D.inN Q' ∩ W, f v = ∑ w ∈ DW.inN Qsub, f w.1 := by
        have himg : (DW.inN Qsub).image Subtype.val = D.inN Q' ∩ W := by
          ext v; simp only [Finset.mem_image, Finset.mem_inter, Coverage.Digraph.mem_inN, Q', DW,
            Coverage.Digraph.induce, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨w, ⟨q, hq, hwq⟩, rfl⟩
            exact ⟨⟨q.1, ⟨q, hq, rfl⟩, hwq⟩, w.2⟩
          · rintro ⟨⟨x, ⟨q, hq, rfl⟩, hvq⟩, hvW⟩
            exact ⟨⟨v, hvW⟩, ⟨q, hq, hvq⟩, rfl⟩
        rw [← himg, Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      have hQ'_self_eq : ∑ v ∈ Q', f v = ∑ w ∈ Qsub, f w.1 := by
        simp [Q']
      have hW_sum_eq : ∑ w : {v : V // v ∈ W}, f w.1 = ∑ v ∈ W, f v :=
        Finset.sum_coe_sort W f
      obtain ⟨hQt_qk, _, _, hQt_hw⟩ := D.complementary_kernel_lift hQ₁.1 hQ'_on
      have hQt_bound : alphaHalfCov (m + 1) * (∑ v ∈ W, f v) + (1 / 2 : ℝ) * (∑ v ∈ Q₁, f v) ≤
          D.halfWeight f (Q' ∪ (Q₁ \ D.inN Q')) := by
        have h1 := hQt_hw f hf
        rw [hQ'_in_eq, hQ'_self_eq] at h1
        rw [hW_sum_eq] at hQsub_hw
        unfold Coverage.Digraph.halfWeight at hQsub_hw
        linarith
      have hQ₁_hw : D.halfWeight f Q₁ = S - (∑ v ∈ W, f v) - (1 / 2 : ℝ) * (∑ v ∈ Q₁, f v) := by
        have hpartW : (∑ v ∈ D.closedIn Q₁, f v) + (∑ v ∈ W, f v) = S := by
          have hdisjW : Disjoint (D.closedIn Q₁) W := Finset.disjoint_sdiff
          rw [← Finset.sum_union hdisjW, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hcl : ∑ v ∈ D.closedIn Q₁, f v = (∑ v ∈ Q₁, f v) + ∑ v ∈ D.inN Q₁, f v :=
          D.sum_closedIn_of_isIndep hQ₁.1 f
        unfold Coverage.Digraph.halfWeight
        linarith
      have hW_le : ∑ v ∈ W, f v ≤ (((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * S := by
        have hpartW : (∑ v ∈ D.closedIn Q₁, f v) + (∑ v ∈ W, f v) = S := by
          have hdisjW : Disjoint (D.closedIn Q₁) W := Finset.disjoint_sdiff
          rw [← Finset.sum_union hdisjW, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hT₁_le : ∑ v ∈ T₁, f v ≤ ∑ v ∈ D.closedIn Q₁, f v :=
          Finset.sum_le_sum_of_subset_of_nonneg hT₁_sub fun v _ _ => hf v
        have hm3_ne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm1_cast : ((m + 1 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) - 2 := by push_cast; ring
        have hfrac : (((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * S = S - (2 / ((m + 3 : ℕ) : ℝ)) * S := by
          rw [hm1_cast]; field_simp [hm3_ne]
        linarith
      have hsum_two : 2 * alphaHalfCov (m + 3) * S ≤
          D.halfWeight f Q₁ + D.halfWeight f (Q' ∪ (Q₁ \ D.inN Q')) := by
        have h1m_nn : 0 ≤ 1 - alphaHalfCov (m + 1) := by linarith [alphaHalfCov_le_half (m + 1)]
        have hcomb : S - (1 - alphaHalfCov (m + 1)) * (∑ v ∈ W, f v) ≤
            D.halfWeight f Q₁ + D.halfWeight f (Q' ∪ (Q₁ \ D.inN Q')) := by linarith
        have hstep := mul_le_mul_of_nonneg_left hW_le h1m_nn
        have hm3_ne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        have hident : 2 * alphaHalfCov (m + 3) * S =
            S - (1 - alphaHalfCov (m + 1)) * ((((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * S) := by
          change 2 * ((2 + ((m + 1 : ℕ) : ℝ) * alphaHalfCov (m + 1)) / (2 * ((m + 3 : ℕ) : ℝ))) * S = _
          have hm1_cast : ((m + 1 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) - 2 := by push_cast; ring
          rw [hm1_cast]; field_simp [hm3_ne]; ring
        linarith
      by_cases h1 : alphaHalfCov (m + 3) * S ≤ D.halfWeight f Q₁
      · exact ⟨Q₁, hQ₁, h1⟩
      · exact ⟨Q' ∪ (Q₁ \ D.inN Q'), hQt_qk, by linarith⟩

/-- Explicit `k = 3` export: every properly `3`-colorable digraph satisfies `HasHalfCovGe D (5 / 12)`. -/
theorem three_colorable_hasHalfCovGe_five_twelfths {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (col : V → Fin 3)
    (hproper : ∀ u v : V, D.adj u v → col u ≠ col v) :
    D.HasHalfCovGe (5 / 12 : ℝ) := by
  rw [← alphaHalfCov_three]
  exact chromatic_heaviest_pair_halfCov_ge (by omega) D col hproper

/-- Explicit `k = 5` export: every properly `5`-colorable digraph satisfies `HasHalfCovGe D (13 / 40)`. -/
theorem five_colorable_hasHalfCovGe_thirteen_fortieths {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (col : V → Fin 5)
    (hproper : ∀ u v : V, D.adj u v → col u ≠ col v) :
    D.HasHalfCovGe (13 / 40 : ℝ) := by
  rw [← alphaHalfCov_five]
  exact chromatic_heaviest_pair_halfCov_ge (by omega) D col hproper

end ChromaticHalfCov

/-! ## Section 5: Theorem 3.2 — Unconditional All-Planar, Triangle-Free Planar & Bounded-`MAD` Closures (Digons Allowed, Zero 4CT!) -/

section PlanarAndBoundedMAD

/-- **Theorem 3.2(a) — All Planar Digraphs with Arbitrary Digons (Zero 4CT!):**
For any finite simple planar combinatorial map `M` (`PlanarDuality.CombMap`) and any loopless
digraph `G` on `M.Vertex` (arbitrary digons allowed!) whose arcs lie on edges of `M.toSimpleGraph`,
unconditionally (via `PlanarDuality.CombMap.planar_five_colorable`):
- `G.HasCovGe (2 / 5)` and `2 / 5 ≤ G.gammaCov`,
- `G.HasHalfCovGe (13 / 40)` and `13 / 40 ≤ G.gammaHalfCov`,
- whenever `G` is sink-free: `5 * G.q2 ≤ 3 * Fintype.card M.Vertex`, and (when `M.Vertex` is
  nonempty) `DPCG.vQK (covToDPCG G) 2 ≤ 3 / 5`. -/
theorem planar_digons_es_qk_three_fifths {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) :
    G.HasCovGe (2 / 5 : ℝ) ∧
    (2 / 5 : ℝ) ≤ G.gammaCov ∧
    G.HasHalfCovGe (13 / 40 : ℝ) ∧
    (13 / 40 : ℝ) ≤ G.gammaHalfCov ∧
    (G.SinkFree → 5 * G.q2 ≤ 3 * Fintype.card M.Vertex) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      G.SinkFree → DPCG.vQK (covToDPCG G) 2 ≤ 3 / 5) := by
  obtain ⟨col, hcol_dart⟩ := M.planar_five_colorable hP hS
  have hproper : ∀ u v : M.Vertex, G.adj u v → col u ≠ col v := by
    intro u v huv
    obtain ⟨_, d, rfl, rfl⟩ := hsub u v huv
    exact hcol_dart d
  have hcov : G.HasCovGe (2 / 5 : ℝ) := by
    have h := RenormalizationClosures.chromatic_hasCovGe G (by omega : 2 ≤ 5) col hproper
    norm_num at h; exact h
  have hhalf : G.HasHalfCovGe (13 / 40 : ℝ) :=
    five_colorable_hasHalfCovGe_thirteen_fortieths G col hproper
  have hgammaCov : (2 / 5 : ℝ) ≤ G.gammaCov := by
    by_cases hE : IsEmpty M.Vertex
    · rw [Coverage.Digraph.gammaCov_of_isEmpty]; norm_num
    · have : Nonempty M.Vertex := not_isEmpty_iff.mp hE
      exact (G.hasCovGe_iff_le_gammaCov _).mp hcov
  have hgammaHalf : (13 / 40 : ℝ) ≤ G.gammaHalfCov := by
    by_cases hE : IsEmpty M.Vertex
    · rw [Coverage.Digraph.gammaHalfCov_of_isEmpty]; norm_num
    · have : Nonempty M.Vertex := not_isEmpty_iff.mp hE
      exact (G.hasHalfCovGe_iff_le_gammaHalfCov _).mp hhalf
  have hdist_of_sf : G.SinkFree → HasQKLoadLe (covToHR G) (3 / 5) := by
    intro hsf
    have h := proper_coloring_vQK_dist (covToHR G) (by omega : 2 ≤ 5) hsf col hproper
    have hmax : max (1 / 2 : ℝ) (1 - 2 / ((5 : ℕ) : ℝ)) = 3 / 5 := by norm_num
    simpa only [hmax] using h
  refine ⟨hcov, hgammaCov, hhalf, hgammaHalf, ?_, ?_⟩
  · intro hsf
    have hq := q2_le_of_hr_probDist G (hdist_of_sf hsf)
    have hq5 : (5 * G.q2 : ℝ) ≤ (3 * Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hq5
  · intro _ _ _ _ hsf
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) (hdist_of_sf hsf)

/-- **Theorem 3.2(b) — Triangle-Free Planar Digraphs with Arbitrary Digons (Zero 4CT/Grötzsch!):**
For any finite planar combinatorial map `M` (`PlanarDuality.CombMap`) whose underlying simple graph
is triangle-free and any loopless digraph `G` on `M.Vertex` (arbitrary digons allowed!) supported on
`M.toSimpleGraph`, unconditionally (via `PlanarDuality.CombMap.triangleFree_planar_three_degenerate`):
- `G.HasCovGe (1 / 2)` and `1 / 2 ≤ G.gammaCov`,
- `G.HasHalfCovGe (3 / 8)` and `3 / 8 ≤ G.gammaHalfCov`,
- whenever `G` is sink-free: `2 * G.q2 ≤ Fintype.card M.Vertex`, and (when `M.Vertex` is
  nonempty) `DPCG.vQK (covToDPCG G) 2 ≤ 1 / 2`. -/
theorem triangleFree_planar_digons_es_qk_half {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (htf : ∀ u v w : M.Vertex,
      M.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj v w → ¬ M.toSimpleGraph.Adj u w)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) :
    G.HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ G.gammaCov ∧
    G.HasHalfCovGe (3 / 8 : ℝ) ∧
    (3 / 8 : ℝ) ≤ G.gammaHalfCov ∧
    (G.SinkFree → 2 * G.q2 ≤ Fintype.card M.Vertex) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      G.SinkFree → DPCG.vQK (covToDPCG G) 2 ≤ 1 / 2) := by
  have hdegen : ∀ S : Finset M.Vertex, S ⊆ Finset.univ → S.Nonempty →
      ∃ v ∈ S, (covToHR G).totDegOn S v < 4 := by
    intro S _ hSne
    obtain ⟨v, hvS, hdeg3⟩ := M.triangleFree_planar_three_degenerate hP htf S hSne
    refine ⟨v, hvS, ?_⟩
    have hsub_nbr : (covToHR G).undirNbrsOn S v ⊆ S.filter (M.toSimpleGraph.Adj v) := by
      intro u hu
      rcases (covToHR G).mem_undirNbrsOn.mp hu with ⟨huS, hvu | huv⟩
      · exact Finset.mem_filter.mpr ⟨huS, hsub v u hvu⟩
      · exact Finset.mem_filter.mpr ⟨huS, (hsub u v huv).symm⟩
    have hle := Finset.card_le_card hsub_nbr
    unfold HoleRotation.Digraph.totDegOn
    omega
  obtain ⟨col, hcol⟩ := exists_proper_coloring_of_degen (covToHR G) (k := 4) (by omega) Finset.univ hdegen
  have hproper : ∀ u v : M.Vertex, G.adj u v → col u ≠ col v :=
    fun u v huv => hcol u (Finset.mem_univ u) v (Finset.mem_univ v) huv
  have hcov : G.HasCovGe (1 / 2 : ℝ) := RenormalizationClosures.four_colorable_hasCovGe_half G col hproper
  have hhalf : G.HasHalfCovGe (3 / 8 : ℝ) :=
    RenormalizationClosures.four_colorable_hasHalfCovGe_three_eighths G col hproper
  have hgammaCov : (1 / 2 : ℝ) ≤ G.gammaCov := by
    by_cases hE : IsEmpty M.Vertex
    · rw [Coverage.Digraph.gammaCov_of_isEmpty]; norm_num
    · have : Nonempty M.Vertex := not_isEmpty_iff.mp hE
      exact (G.hasCovGe_iff_le_gammaCov _).mp hcov
  have hgammaHalf : (3 / 8 : ℝ) ≤ G.gammaHalfCov := by
    by_cases hE : IsEmpty M.Vertex
    · rw [Coverage.Digraph.gammaHalfCov_of_isEmpty]; norm_num
    · have : Nonempty M.Vertex := not_isEmpty_iff.mp hE
      exact (G.hasHalfCovGe_iff_le_gammaHalfCov _).mp hhalf
  have hdist_of_sf : G.SinkFree → HasQKLoadLe (covToHR G) (1 / 2) := by
    intro hsf
    have h := proper_coloring_vQK_dist (covToHR G) (by omega : 2 ≤ 4) hsf col hproper
    have hmax : max (1 / 2 : ℝ) (1 - 2 / ((4 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    simpa only [hmax] using h
  refine ⟨hcov, hgammaCov, hhalf, hgammaHalf, ?_, ?_⟩
  · intro hsf
    have hq := q2_le_of_hr_probDist G (hdist_of_sf hsf)
    have hq2 : (2 * G.q2 : ℝ) ≤ (Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hq2
  · intro _ _ _ _ hsf
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) (hdist_of_sf hsf)

/-- **Theorem 3.2(c) — General `MAD(U(D)) < k` (`k ≥ 2`) Arbitrary-Digons Closure:**
Every finite loopless digraph `D` (arbitrary digons allowed) satisfying `HasMADLt (covToHR D) k`
(`k ≥ 2`) satisfies:
- `D.HasCovGe (2 / k)` and `2 / k ≤ D.gammaCov`,
- `D.HasHalfCovGe (alphaHalfCov k)` and `alphaHalfCov k ≤ D.gammaHalfCov`,
- whenever `D` is sink-free: `(D.q2 : ℝ) ≤ max (1 / 2) (1 - 2 / k) * |V|`, and (when `V` is
  nonempty) `DPCG.vQK (covToDPCG D) 2 ≤ max (1 / 2) (1 - 2 / k)`. -/
theorem bounded_mad_digons_es_qk {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) {k : ℕ} (hk : 2 ≤ k)
    (hmad : HasMADLt (covToHR D) k) :
    D.HasCovGe (2 / (k : ℝ)) ∧
    (2 / (k : ℝ)) ≤ D.gammaCov ∧
    D.HasHalfCovGe (alphaHalfCov k) ∧
    alphaHalfCov k ≤ D.gammaHalfCov ∧
    (D.SinkFree → (D.q2 : ℝ) ≤ max (1 / 2 : ℝ) (1 - 2 / (k : ℝ)) * (Fintype.card V : ℝ)) ∧
    (∀ [Nonempty V] [DecidableRel (covToDPCG D).adj]
      [Fintype (DPCG.QKSet (covToDPCG D) 2)] [Nonempty (DPCG.QKSet (covToDPCG D) 2)],
      D.SinkFree → DPCG.vQK (covToDPCG D) 2 ≤ max (1 / 2 : ℝ) (1 - 2 / (k : ℝ))) := by
  obtain ⟨col, hcol⟩ := exists_proper_coloring_of_mad_lt (covToHR D) (by omega) hmad
  have hcov : D.HasCovGe (2 / (k : ℝ)) := RenormalizationClosures.chromatic_hasCovGe D hk col hcol
  have hhalf : D.HasHalfCovGe (alphaHalfCov k) :=
    chromatic_heaviest_pair_halfCov_ge (by omega) D col hcol
  have hgammaCov : (2 / (k : ℝ)) ≤ D.gammaCov := by
    by_cases hE : IsEmpty V
    · rw [Coverage.Digraph.gammaCov_of_isEmpty]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_le_one (by positivity)]; exact hk2
    · have : Nonempty V := not_isEmpty_iff.mp hE
      exact (D.hasCovGe_iff_le_gammaCov _).mp hcov
  have hgammaHalf : alphaHalfCov k ≤ D.gammaHalfCov := by
    by_cases hE : IsEmpty V
    · rw [Coverage.Digraph.gammaHalfCov_of_isEmpty]
      linarith [alphaHalfCov_le_half k]
    · have : Nonempty V := not_isEmpty_iff.mp hE
      exact (D.hasHalfCovGe_iff_le_gammaHalfCov _).mp hhalf
  refine ⟨hcov, hgammaCov, hhalf, hgammaHalf, ?_, ?_⟩
  · intro hsf
    exact q2_le_of_hr_probDist D (proper_coloring_vQK_dist (covToHR D) hk hsf col hcol)
  · intro _ _ _ _ hsf
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG D)
      (proper_coloring_vQK_dist (covToHR D) hk hsf col hcol)

end PlanarAndBoundedMAD

/-! ## Section 6: Theorem 3.3 — Coupled-Polytope Amplification & Sink-Free Bipartite Lex Closure -/

section SinkFreeBipartiteLex

open DATG.Core.Coverage
open DATG.Core.Coverage.Digraph

/-- Real-valued independent-set bypass affine coverage invariant `γ_ind^(λ)(H)`
(conventionally `1` on the empty digraph). -/
noncomputable def gammaIndAffineCov {W : Type*} [Fintype W] [DecidableEq W]
    (H : Coverage.Digraph W) (lam : ℝ) : ℝ :=
  if IsEmpty W then 1 else sSup {θ : ℝ | H.HasIndAffineCovGe lam θ}

lemma gammaIndAffineCov_nonneg {W : Type*} [Fintype W] [DecidableEq W]
    (H : Coverage.Digraph W) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    0 ≤ gammaIndAffineCov H lam := by
  by_cases hE : IsEmpty W
  · simp [gammaIndAffineCov, hE]
  · have : Nonempty W := not_isEmpty_iff.mp hE
    simp only [gammaIndAffineCov, hE, ↓reduceIte]
    have h0 : H.HasIndAffineCovGe lam 0 := by
      intro f hf
      let w₀ : W := Classical.arbitrary W
      refine ⟨{w₀}, ⟨Finset.singleton_nonempty w₀, H.isIndep_singleton w₀⟩, ?_⟩
      rw [zero_mul, Coverage.Digraph.affineWeight]
      have h1 : 0 ≤ ∑ v ∈ H.inN {w₀}, f v := Finset.sum_nonneg fun v _ => hf v
      have h2 : 0 ≤ ∑ v ∈ ({w₀} : Finset W), f v := Finset.sum_nonneg fun v _ => hf v
      nlinarith
    have hbdd : BddAbove {θ : ℝ | H.HasIndAffineCovGe lam θ} := by
      refine ⟨1, fun θ hθ => ?_⟩
      obtain ⟨S, hS, hcov⟩ := hθ (fun _ => 1) (fun _ => zero_le_one)
      have hcard_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
      have hle : H.affineWeight lam (fun _ => 1) S ≤ ∑ _v : W, (1 : ℝ) :=
        (H.affineWeight_le_closedIn hS.2 hlam1 fun _ => zero_le_one).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one)
      have hsum1 : ∑ _v : W, (1 : ℝ) = (Fintype.card W : ℝ) := by simp
      rw [hsum1] at hcov hle
      nlinarith
    exact le_csSup hbdd h0

/-- Minimax primal attainment for `gammaIndAffineCov`: on every nonempty finite loopless digraph
`H` and every `λ ∈ [0, 1]`, there exists a probability law `σ : ProbLaw H.IndepSub` whose affine
marginal at every vertex `u : W` is at least `gammaIndAffineCov H lam`. -/
theorem exists_optimal_indep_probLaw {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Coverage.Digraph W) {lam : ℝ} (hlam0 : 0 ≤ lam) :
    ∃ σ : ProbLaw H.IndepSub, ∀ u : W,
      gammaIndAffineCov H lam ≤ affineMarginal H lam σ u := by
  let M : W → H.IndepSub → ℝ := fun u S => H.affineIndicator lam S.1 u
  obtain ⟨x, hx⟩ := DPCG.exists_rowMin_eq_vPrimal M
  have hv_ge : gammaIndAffineCov H lam ≤ DPCG.vPrimal M := by
    rw [DPCG.vonNeumann_minimax M]
    obtain ⟨y, hy⟩ := DPCG.exists_colMax_eq_vDual M
    rw [← hy]
    simp only [gammaIndAffineCov, not_isEmpty_of_nonempty, ↓reduceIte]
    have hne : {θ : ℝ | H.HasIndAffineCovGe lam θ}.Nonempty := by
      refine ⟨0, fun f hf => ?_⟩
      let w₀ : W := Classical.arbitrary W
      refine ⟨{w₀}, ⟨Finset.singleton_nonempty w₀, H.isIndep_singleton w₀⟩, ?_⟩
      rw [zero_mul, Coverage.Digraph.affineWeight]
      have h1 : 0 ≤ ∑ v ∈ H.inN {w₀}, f v := Finset.sum_nonneg fun v _ => hf v
      have h2 : 0 ≤ ∑ v ∈ ({w₀} : Finset W), f v := Finset.sum_nonneg fun v _ => hf v
      nlinarith
    refine csSup_le hne fun θ hθ => ?_
    obtain ⟨S, hS, hcov⟩ := hθ y y.nonneg
    rw [y.sum_eq_one, mul_one, H.affineWeight_eq_sum_indicator] at hcov
    let S' : H.IndepSub := ⟨S, hS⟩
    have hmat : DPCG.matTVec M y S' = ∑ v : W, y v * H.affineIndicator lam S v := by
      unfold DPCG.matTVec M
      exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    exact hcov.trans (hmat.symm.le.trans (DPCG.le_colMax M y S'))
  let σ : ProbLaw H.IndepSub := ⟨x.toFun, x.nonneg, x.sum_eq_one⟩
  refine ⟨σ, fun u => ?_⟩
  have hrow : DPCG.vPrimal M ≤ DPCG.matVec M x u := hx ▸ DPCG.rowMin_le M x u
  have heq : DPCG.matVec M x u = affineMarginal H lam σ u := by
    unfold DPCG.matVec M affineMarginal
    exact Finset.sum_congr rfl fun S _ => mul_comm _ _
  exact hv_ge.trans (hrow.trans heq.le)

/-- **Theorem 3.3 (Coupled-Polytope Sink-Free Bipartite Lex Amplification & Exact `ES-QK` Closure):**
For ANY finite nonempty sink-free bipartite base digraph `B` (properly `2`-colored by `col : ι → Fin 2`)
and ARBITRARY nonempty finite loopless fibers `H i`:
1. For EVERY `λ ∈ [0, 1]`,
   `1 / 2 ≤ 1 / 2 + (1 / 2) * min_i γ_ind^(λ)(H_i) ≤ (B.lex H).gammaAffineCov lam`.
2. `DPCG.vQK (covToDPCG (B.lex H)) 2 ≤ 1 / 2`.
3. `2 * (B.lex H).q2 ≤ Fintype.card (Σ i, α i)`. -/
theorem sinkFree_bipartite_lex_es_qk_half
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (B : Coverage.Digraph ι) (hsf : B.SinkFree)
    (col : ι → Fin 2) (hproper : ∀ i j : ι, B.adj i j → col i ≠ col j)
    (H : ∀ i, Coverage.Digraph (α i)) :
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty (fun i => gammaIndAffineCov (H i) lam) ∧
      (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty (fun i => gammaIndAffineCov (H i) lam) ≤
        (B.lex H).gammaAffineCov lam) ∧
    (∀ [Nonempty (Σ i, α i)] [DecidableRel (covToDPCG (B.lex H)).adj]
      [Fintype (DPCG.QKSet (covToDPCG (B.lex H)) 2)]
      [Nonempty (DPCG.QKSet (covToDPCG (B.lex H)) 2)],
      DPCG.vQK (covToDPCG (B.lex H)) 2 ≤ 1 / 2) ∧
    2 * (B.lex H).q2 ≤ Fintype.card (Σ i, α i) := by
  let X : Finset ι := Finset.univ.filter (fun i => col i = 0)
  let Y : Finset ι := Finset.univ.filter (fun i => col i = 1)
  have hX_ind : B.IsIndep X := fun u hu v hv hadj =>
    hproper u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hY_ind : B.IsIndep Y := fun u hu v hv hadj =>
    hproper u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hXY_disj : Disjoint X Y := Finset.disjoint_left.mpr fun i hX hY => by
    have h0 := (Finset.mem_filter.mp hX).2
    have h1 := (Finset.mem_filter.mp hY).2
    rw [h0] at h1; exact Fin.zero_ne_one h1
  have hXY_part : ∀ i : ι, i ∈ X ∨ i ∈ Y := fun i => by
    match h : col i with
    | ⟨0, _⟩ => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    | ⟨1, _⟩ => exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have hX_inN : B.inN X = Y := by
    ext i; constructor
    · intro hi
      have hnotX : i ∉ X := Finset.disjoint_right.mp (B.disjoint_inN_of_isIndep hX_ind) hi
      exact (hXY_part i).resolve_left hnotX
    · intro hiY
      obtain ⟨j, hij⟩ := hsf i
      have hjX : j ∈ X := (hXY_part j).resolve_right fun hjY => hY_ind i hiY j hjY hij
      exact (B.mem_inN).mpr ⟨j, hjX, hij⟩
  have hY_inN : B.inN Y = X := by
    ext i; constructor
    · intro hi
      have hnotY : i ∉ Y := Finset.disjoint_right.mp (B.disjoint_inN_of_isIndep hY_ind) hi
      exact (hXY_part i).resolve_right hnotY
    · intro hiX
      obtain ⟨j, hij⟩ := hsf i
      have hjY : j ∈ Y := (hXY_part j).resolve_left fun hjX => hX_ind i hiX j hjX hij
      exact (B.mem_inN).mpr ⟨j, hjY, hij⟩
  have hX_qk : B.IsQuasiKernel X := by
    refine ⟨hX_ind, Finset.eq_univ_iff_forall.mpr fun i => ?_⟩
    apply B.subset_closedIn
    rcases hXY_part i with hiX | hiY
    · exact B.subset_closedIn X hiX
    · exact B.inN_subset_closedIn X (hX_inN ▸ hiY)
  have hY_qk : B.IsQuasiKernel Y := by
    refine ⟨hY_ind, Finset.eq_univ_iff_forall.mpr fun i => ?_⟩
    apply B.subset_closedIn
    rcases hXY_part i with hiX | hiY
    · exact B.inN_subset_closedIn Y (hY_inN ▸ hiX)
    · exact B.subset_closedIn Y hiY
  have hX_byp : B.qkBypassSet X = X := by
    ext i; rw [B.mem_qkBypassSet]
    refine ⟨fun h => h.1, fun hiX => ⟨hiX, ?_⟩⟩
    obtain ⟨k, hik⟩ := hsf i
    have hkY : k ∈ Y := (hXY_part k).resolve_left fun hkX => hX_ind i hiX k hkX hik
    obtain ⟨j, hkj⟩ := hsf k
    have hjX : j ∈ X := (hXY_part j).resolve_right fun hjY => hY_ind k hkY j hjY hkj
    exact ⟨k, hik, j, hjX, hkj⟩
  have hY_byp : B.qkBypassSet Y = Y := by
    ext i; rw [B.mem_qkBypassSet]
    refine ⟨fun h => h.1, fun hiY => ⟨hiY, ?_⟩⟩
    obtain ⟨k, hik⟩ := hsf i
    have hkX : k ∈ X := (hXY_part k).resolve_right fun hkY => hY_ind i hiY k hkY hik
    obtain ⟨j, hkj⟩ := hsf k
    have hjY : j ∈ Y := (hXY_part j).resolve_left fun hjX => hX_ind k hkX j hjX hkj
    exact ⟨k, hik, j, hjY, hkj⟩
  let AX : B.QKSub := ⟨X, hX_qk⟩
  let AY : B.QKSub := ⟨Y, hY_qk⟩
  have hAXY_ne : AX ≠ AY := by
    intro hEq
    have hXY_eq : X = Y := congrArg Subtype.val hEq
    let i₀ : ι := Classical.arbitrary ι
    rcases hXY_part i₀ with hiX | hiY
    · exact Finset.disjoint_left.mp hXY_disj hiX (hXY_eq ▸ hiX)
    · exact Finset.disjoint_left.mp hXY_disj (hXY_eq.symm ▸ hiY) hiY
  let μ : ProbLaw B.QKSub :=
    { toFun := fun A => if A = AX then 1 / 2 else if A = AY then 1 / 2 else 0
      nonneg := fun A => by split_ifs <;> norm_num
      sum_eq_one := by
        have hsub : ({AX, AY} : Finset B.QKSub) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun A _ hnot => by
          have h1 : A ≠ AX := fun h => hnot (by simp [h])
          have h2 : A ≠ AY := fun h => hnot (by simp [h])
          simp [h1, h2]),
          Finset.sum_pair hAXY_ne]
        simp [hAXY_ne.symm]; norm_num }
  have hμ_in : ∀ i : ι, baseInProb B μ i = 1 / 2 := by
    intro i; unfold baseInProb
    have hsub : ({AX, AY} : Finset B.QKSub) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun A _ hnot => by
      have h1 : A ≠ AX := fun h => hnot (by simp [h])
      have h2 : A ≠ AY := fun h => hnot (by simp [h])
      simp [μ, h1, h2]), Finset.sum_pair hAXY_ne]
    rcases hXY_part i with hiX | hiY
    · have hnotY : i ∉ Y := Finset.disjoint_left.mp hXY_disj hiX
      simp [AX, AY, μ, hAXY_ne.symm, hX_inN, hY_inN, hiX, hnotY]
    · have hnotX : i ∉ X := Finset.disjoint_right.mp hXY_disj hiY
      simp [AX, AY, μ, hX_inN, hY_inN, hnotX, hiY]
  have hμ_strict : ∀ i : ι, baseStrictProb B μ i = 0 := by
    intro i; unfold baseStrictProb
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases h1 : A = AX
    · subst h1; simp [AX, hX_byp]
    · by_cases h2 : A = AY
      · subst h2; simp [AY, hY_byp]
      · simp [μ, h1, h2]
  have hμ_byp : ∀ i : ι, baseBypassProb B μ i = 1 / 2 := by
    intro i; unfold baseBypassProb
    have hsub : ({AX, AY} : Finset B.QKSub) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun A _ hnot => by
      have h1 : A ≠ AX := fun h => hnot (by simp [h])
      have h2 : A ≠ AY := fun h => hnot (by simp [h])
      simp [μ, h1, h2]), Finset.sum_pair hAXY_ne]
    rcases hXY_part i with hiX | hiY
    · have hnotY : i ∉ Y := Finset.disjoint_left.mp hXY_disj hiX
      simp [AX, AY, μ, hX_byp, hY_byp, hiX, hnotY]
    · have hnotX : i ∉ X := Finset.disjoint_right.mp hXY_disj hiY
      simp [AX, AY, μ, hAXY_ne.symm, hX_byp, hY_byp, hnotX, hiY]
  have hmain : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty (fun i => gammaIndAffineCov (H i) lam) ∧
      (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty (fun i => gammaIndAffineCov (H i) lam) ≤
        (B.lex H).gammaAffineCov lam := by
    intro lam hlam0 hlam1
    have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => gammaIndAffineCov (H i) lam) :=
      (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ => gammaIndAffineCov_nonneg (H i) hlam0 hlam1
    refine ⟨by linarith, ?_⟩
    choose σ hσ using fun i => exists_optimal_indep_probLaw (H i) hlam0
    let π : ∀ i, ProbLaw (H i).QKSub := fun _ => ProbLaw.uniform
    have hatt := (lex_gammaAffineCov_coupled_polytope_attained B H hlam0 hlam1).2 μ π σ
    refine le_trans ?_ hatt
    rw [Finset.le_inf'_iff]
    intro ⟨i, u⟩ _
    rw [hμ_in i, hμ_strict i, hμ_byp i, zero_mul, add_zero]
    have hle1 : Finset.univ.inf' Finset.univ_nonempty (fun j => gammaIndAffineCov (H j) lam) ≤
        gammaIndAffineCov (H i) lam := Finset.inf'_le _ (Finset.mem_univ i)
    have hle2 : gammaIndAffineCov (H i) lam ≤ affineMarginal (H i) lam (σ i) u := hσ i u
    linarith
  have : Nonempty (Σ i, α i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  have hcov0 : (B.lex H).HasAffineCovGe 0 (1 / 2 : ℝ) := by
    have h0 := hmain 0 le_rfl zero_le_one
    exact ((B.lex H).hasAffineCovGe_iff_le_gammaAffineCov le_rfl zero_le_one (1 / 2)).mpr (h0.1.trans h0.2)
  refine ⟨hmain, ?_, ?_⟩
  · intro _ _ _ _
    obtain ⟨ν, hν⟩ := ((B.lex H).hasAffineCovGe_iff_exists_probLaw 0 (1 / 2)).mp hcov0
    let eQK : (B.lex H).QKSub ≃ DPCG.QKSet (covToDPCG (B.lex H)) 2 :=
      Equiv.subtypeEquivRight fun Q => dpcgToCov_isQuasiKernel_iff (covToDPCG (B.lex H)) Q
    let y : DPCG.Simplex (DPCG.QKSet (covToDPCG (B.lex H)) 2) :=
      { toFun := fun Q => ν (eQK.symm Q)
        nonneg := fun Q => ν.nonneg _
        sum_eq_one := by rw [Fintype.sum_equiv eQK.symm _ _ (fun _ => rfl)]; exact ν.sum_eq_one }
    refine (DPCG.vDual_le_colMax (DPCG.qkMemMatrix (covToDPCG (B.lex H)) 2) y).trans ?_
    rw [DPCG.colMax_le_iff]
    intro x
    have hcol : DPCG.matTVec (DPCG.qkMemMatrix (covToDPCG (B.lex H)) 2) y x =
        ∑ Q : (B.lex H).QKSub, ν Q * (if x ∈ Q.1 then (1 : ℝ) else 0) := by
      unfold DPCG.matTVec DPCG.qkMemMatrix
      exact Fintype.sum_equiv eQK.symm
        (fun r : DPCG.QKSet (covToDPCG (B.lex H)) 2 => (if x ∈ r.1 then (1 : ℝ) else 0) * y r)
        (fun Q : (B.lex H).QKSub => ν Q * (if x ∈ Q.1 then (1 : ℝ) else 0))
        (fun r => by
          change (if x ∈ r.1 then (1 : ℝ) else 0) * ν (eQK.symm r) =
            ν (eQK.symm r) * (if x ∈ r.1 then (1 : ℝ) else 0)
          ring)
    rw [hcol]
    have hsum_le1 : (∑ Q : (B.lex H).QKSub, ν Q * (if x ∈ Q.1 then (1 : ℝ) else 0)) +
        (∑ Q : (B.lex H).QKSub, ν Q * (B.lex H).affineIndicator 0 Q.1 x) ≤ 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ Q : (B.lex H).QKSub,
            (ν Q * (if x ∈ Q.1 then (1 : ℝ) else 0) + ν Q * (B.lex H).affineIndicator 0 Q.1 x)
          ≤ ∑ Q : (B.lex H).QKSub, ν Q := by
            refine Finset.sum_le_sum fun Q _ => ?_
            have hdisj : Disjoint Q.1 ((B.lex H).inN Q.1) := (B.lex H).disjoint_inN_of_isIndep Q.2.1
            have hpt : (if x ∈ Q.1 then (1 : ℝ) else 0) + (B.lex H).affineIndicator 0 Q.1 x ≤ 1 := by
              unfold Coverage.Digraph.affineIndicator
              by_cases hxQ : x ∈ Q.1
              · have hxN : x ∉ (B.lex H).inN Q.1 := Finset.disjoint_left.mp hdisj hxQ
                simp [hxQ, hxN]
              · by_cases hxN : x ∈ (B.lex H).inN Q.1 <;> simp [hxQ, hxN]
            have hnn := ν.nonneg Q
            nlinarith
        _ = 1 := ν.sum_eq_one
    linarith [hν x]
  · obtain ⟨Q, hQ, hQcov⟩ := hcov0 (fun _ => 1) (fun _ => zero_le_one)
    have hsum_all : ∑ _x : Σ i, α i, (1 : ℝ) = (Fintype.card (Σ i, α i) : ℝ) := by simp
    have haff0 : (B.lex H).affineWeight 0 (fun _ => 1) Q = (((B.lex H).inN Q).card : ℝ) := by
      simp [Coverage.Digraph.affineWeight]
    rw [hsum_all, haff0] at hQcov
    have hdisj : Disjoint Q ((B.lex H).inN Q) := (B.lex H).disjoint_inN_of_isIndep hQ.1
    have hcard_le : Q.card + ((B.lex H).inN Q).card ≤ Fintype.card (Σ i, α i) := by
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    have hcard_r : (Q.card : ℝ) + (((B.lex H).inN Q).card : ℝ) ≤ (Fintype.card (Σ i, α i) : ℝ) := by
      exact_mod_cast hcard_le
    have hq2_le : ((B.lex H).q2 : ℝ) ≤ (Q.card : ℝ) := by
      exact_mod_cast (B.lex H).q2_le_of_isQuasiKernel hQ
    have h2q : (2 * (B.lex H).q2 : ℝ) ≤ (Fintype.card (Σ i, α i) : ℝ) := by linarith
    exact_mod_cast h2q

end SinkFreeBipartiteLex

end DATG.Targets.ES.BrooksAndPlanar
