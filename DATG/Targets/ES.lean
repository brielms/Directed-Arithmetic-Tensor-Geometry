/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.Bridges
import DATG.Core.GaloisResidual
import DATG.Targets.ES.RenormalizationClosures
import DATG.Targets.NL

/-!
# DATG.Targets.ES — Erdős–Székely Small Quasi-Kernel Target Pillar

Target pillar uniting all kernel-verified `ES-QK` closures across `DPCG`, `HoleRotation`,
`Coverage`, `Bridges`, `GaloisResidual`, and `Targets.NL`:

1. **Higher-Horizon & Low-Indegree Slot-Burning Closures:**
   Unconditional all-`t ≥ 3` Erdős–Székely (`q_t ≤ n/2`, `v_QK ≤ 1/2`, full coverage),
   exact `Δ⁻ ≤ 4 ⇒ q₂ ≤ n/2`, exact `Δ⁻ ≤ 3 ⇒ v_QK ≤ 1/2`, general `r`-slot-burning bounds,
   and the `NL ⇒ ES-QK` fractional dichromatic bridges.
2. **Cross-Engine Unified `ES-QK` Theorems:**
   `sinkFree_q2_le_half_of_dpcg_gammaCov`, `vecChiF_le_two_implies_es_qk_unified`,
   `four_colorable_dpcg_gammaCov_ge_half`, `deltaIn_le_four_q2_le_half`,
   `deltaIn_le_three_dpcg_vQK_le_half`, and `one_apex_deg_le_four_unified_es_qk`.
3. **Exact `ES-QK` vs. SNC Sign-Inversion Equivalence:**
   `halfWeight_ge_half_iff_boundary_contraction` (`h_f(Q) ≥ (1/2) f(V) ↔ b_{D.op, f}(Q^+) ≤ b_{D.op, f}(Q)`).
-/

namespace DATG.Core.HoleRotation.Digraph

open scoped BigOperators Classical

variable {V : Type*}

/-! ## Section 6: Flagship `ES-QK` & `NL => ES-QK` Corollaries (`Astra #114` & `Neon #8 Thm 2.3`) -/

/-- **Unconditional Higher-Horizon Independent-Set Avoidance (`Neon #8 Thm 2.3(a1)`)**:
For every `t ≥ 3`, every finite sink-free digraph `D` (arbitrary degrees, digons allowed),
and every independent set `S`, there exists a `t`-QK `Q` completely disjoint from `S`. -/
theorem exists_qk_ge_three_disjoint_indep [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t)
    (hsf : D.IsSinkFree) (S : Finset V) (hS : D.IsIndep S) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧ Disjoint Q S := by
  let T : Finset V := D.outNbrsSet S
  have hdisj_ST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨s', hs', hadj⟩
    exact hS s' hs' s hs hadj
  have hS_in_IT : S ⊆ D.inNbrsSet T := by
    intro s hs
    obtain ⟨u, hsu⟩ := hsf s
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨s, hs, hsu⟩⟩, hsu⟩⟩
  obtain ⟨R, hR_sub, hR_ind, hR_abs⟩ := D.exists_quasiKernelOn_two (Finset.univ \ D.closedIn T)
  obtain ⟨K, hK_sub, hK_ind, hK_abs⟩ := D.exists_quasiKernelOn_two (T \ D.inNbrsSet R)
  have hK_T : K ⊆ T := hK_sub.trans Finset.sdiff_subset
  let Q : Finset V := K ∪ R
  have hQ_ind : D.IsIndep Q := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huK | huR <;> rcases Finset.mem_union.mp hv with hvK | hvR
    · exact hK_ind u huK v hvK hadj
    · exact (Finset.mem_sdiff.mp (hK_sub huK)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨v, hvR, hadj⟩⟩)
    · exact (Finset.mem_sdiff.mp (hR_sub huR)).2
        (D.mem_closedIn.mpr (Or.inr ⟨v, hK_T hvK, hadj⟩))
    · exact hR_ind u huR v hvR hadj
  have hQ_disj : Disjoint Q S := by
    rw [Finset.disjoint_left]
    intro u huQ huS
    rcases Finset.mem_union.mp huQ with huK | huR
    · exact Finset.disjoint_left.mp hdisj_ST huS (hK_T huK)
    · have huIT := hS_in_IT huS
      rcases (Finset.mem_filter.mp huIT).2 with ⟨x, hxT, hux⟩
      exact (Finset.mem_sdiff.mp (hR_sub huR)).2 (D.mem_closedIn.mpr (Or.inr ⟨x, hxT, hux⟩))
  have hT_B2 : T ⊆ D.iterClosedIn 2 Q := by
    intro x hxT
    by_cases hxIR : x ∈ D.inNbrsSet R
    · rcases (Finset.mem_filter.mp hxIR).2 with ⟨r, hrR, hxr⟩
      have hx1 : x ∈ D.iterClosedIn 1 Q := by
        rw [D.iterClosedIn_one, D.mem_closedIn]
        exact Or.inr ⟨r, Finset.mem_union_right K hrR, hxr⟩
      exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q hx1
    · exact D.iterClosedInOn_mono (Finset.subset_univ _) Finset.subset_union_left 2
        (hK_abs (Finset.mem_sdiff.mpr ⟨hxT, hxIR⟩))
  have hQ_qk3 : D.IsQuasiKernel 3 Q := by
    refine ⟨Finset.subset_univ _, hQ_ind, fun v _ => ?_⟩
    by_cases hvB : v ∈ D.closedIn T
    · rcases D.mem_closedIn.mp hvB with hvT | ⟨x, hxT, hvx⟩
      · exact D.iterClosedIn_mono_step (by omega : 2 ≤ 3) Q (hT_B2 hvT)
      · change v ∈ D.iterClosedIn 3 Q
        rw [show (3 : ℕ) = 2 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
        exact Or.inr ⟨x, hT_B2 hxT, hvx⟩
    · have hv2 : v ∈ D.iterClosedIn 2 Q :=
        D.iterClosedInOn_mono (Finset.subset_univ _) Finset.subset_union_right 2
          (hR_abs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩))
      exact D.iterClosedIn_mono_step (by omega : 2 ≤ 3) Q hv2
  exact ⟨Q, D.isQuasiKernel_mono_step ht hQ_qk3, hQ_disj⟩

/-- **Unconditional Higher-Horizon `ES-QK` Cardinality Bound with Deficiency Slack (`Neon #8 (2.2)`)**:
For every `t ≥ 3` and every finite sink-free digraph `D` (digons allowed),
`2 * q_t(D) + def(D) ≤ n`. -/
theorem higher_horizon_es_qk_card_def [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t)
    (hsf : D.IsSinkFree) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧
      ∀ S : Finset V, D.IsIndep S →
        2 * Q.card + (S.card - (D.undirNbrsSet S).card) ≤ Fintype.card V := by
  obtain ⟨S, hS⟩ := D.exists_deficiency_max
  let C := D.undirNbrsSet S
  let H := Finset.univ \ (S ∪ C)
  have hprops := D.deficiency_max_props hS
  obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
  -- Choose minimal `Y ⊆ Q ∩ S` preserving `I((Q \ S) ∪ Y) = I(Q)`.
  let cand : Finset (Finset V) :=
    (Q ∩ S).powerset.filter (fun Y => D.inNbrsSet ((Q \ S) ∪ Y) = D.inNbrsSet Q)
  have hcand_ne : cand.Nonempty := by
    refine ⟨Q ∩ S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩⟩
    congr 1; exact Finset.sdiff_union_inter Q S
  obtain ⟨Y, hY_mem, hY_min⟩ := Finset.exists_min_image cand Finset.card hcand_ne
  have hY_sub : Y ⊆ Q ∩ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hY_mem).1
  let R : Finset V := (Q \ S) ∪ Y
  have hI_eq : D.inNbrsSet R = D.inNbrsSet Q := (Finset.mem_filter.mp hY_mem).2
  have hRQ : R ⊆ Q := Finset.union_subset Finset.sdiff_subset (hY_sub.trans Finset.inter_subset_left)
  -- Private predecessor `p(y) ∈ C \ Q` for each `y ∈ Y`.
  have hex_priv : ∀ y ∈ Y, ∃ c ∈ C, D.adj c y ∧ c ∉ D.inNbrsSet (R.erase y) := by
    intro y hyY
    have hy_not_QS : y ∉ Q \ S := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (hY_sub hyY)).2
    have hEq_er : R.erase y = (Q \ S) ∪ Y.erase y := by
      ext z; simp only [R, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hzy, h1 | h2⟩; exact Or.inl h1; exact Or.inr ⟨hzy, h2⟩
      · rintro (h1 | ⟨hzy, h2⟩)
        · exact ⟨fun h => hy_not_QS (h ▸ h1), Or.inl h1⟩
        · exact ⟨hzy, Or.inr h2⟩
    have hnot_eq : D.inNbrsSet (R.erase y) ≠ D.inNbrsSet R := by
      intro heq
      rw [hEq_er, hI_eq] at heq
      have hmem : Y.erase y ∈ cand := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset y Y).trans hY_sub), heq⟩
      exact absurd (hY_min (Y.erase y) hmem) (by have := Finset.card_erase_lt_of_mem hyY; omega)
    have hsub : D.inNbrsSet (R.erase y) ⊆ D.inNbrsSet R := fun u hu => by
      rcases (Finset.mem_filter.mp hu).2 with ⟨z, hz, huz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨z, Finset.erase_subset y R hz, huz⟩⟩
    have hex_c : ∃ c ∈ D.inNbrsSet R, c ∉ D.inNbrsSet (R.erase y) := by
      by_contra hnone; push Not at hnone
      exact hnot_eq (Finset.Subset.antisymm hsub hnone)
    rcases hex_c with ⟨c, hcIR, hcNotEr⟩
    rcases (Finset.mem_filter.mp hcIR).2 with ⟨z, hzR, hcz⟩
    have hzy : z = y := by
      by_contra hne
      exact hcNotEr (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨z, Finset.mem_erase.mpr ⟨hne, hzR⟩, hcz⟩⟩)
    subst hzy
    have hyS : z ∈ S := (Finset.mem_inter.mp (hY_sub hyY)).2
    have hcNotS : c ∉ S := fun hcS => hS.1 c hcS z hyS hcz
    exact ⟨c, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcNotS⟩, ⟨z, hyS, Or.inr hcz⟩⟩, hcz, hcNotEr⟩
  choose p hpC hp_adj hp_priv using hex_priv
  have hp_inj : Set.InjOn (fun y : {y // y ∈ Y} => p y.1 y.2) Y.attach := by
    intro y1 _ y2 _ heq
    dsimp only at heq
    by_contra hne
    have hne_val : y2.1 ≠ y1.1 := fun h => hne (Subtype.ext h.symm)
    exact hp_priv y1.1 y1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨y2.1, Finset.mem_erase.mpr ⟨hne_val, Finset.mem_union_right _ y2.2⟩,
        heq ▸ hp_adj y2.1 y2.2⟩⟩)
  have hdisj_QC : Disjoint (Q ∩ C) (Y.attach.image (fun y => p y.1 y.2)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc2 with ⟨⟨y, hyY⟩, _, rfl⟩
    exact hQ.2.1 _ (Finset.mem_inter.mp hc1).1 y (Finset.mem_inter.mp (hY_sub hyY)).1 (hp_adj y hyY)
  have hCY_le : (Q ∩ C).card + Y.card ≤ C.card := by
    have hU : (Q ∩ C) ∪ Y.attach.image (fun y => p y.1 y.2) ⊆ C :=
      Finset.union_subset Finset.inter_subset_right
        (fun c hc => by rcases Finset.mem_image.mp hc with ⟨⟨y, hyY⟩, _, rfl⟩; exact hpC y hyY)
    have h1 := Finset.card_le_card hU
    rw [Finset.card_union_of_disjoint hdisj_QC, Finset.card_image_of_injOn hp_inj, Finset.card_attach] at h1
    exact h1
  have hR_le : R.card ≤ (Q ∩ H).card + C.card := by
    have hsub : R ⊆ (Q ∩ H) ∪ (Q ∩ C) ∪ Y := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvQS | hvY
      · rcases Finset.mem_sdiff.mp hvQS with ⟨hvQ, hvNotS⟩
        by_cases hvC : v ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvQ, hvC⟩))
        · have hvH : v ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hvNotS h1
            · exact hvC h2⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvQ, hvH⟩))
      · exact Finset.mem_union_right _ hvY
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((Q ∩ H) ∪ (Q ∩ C)) Y
    have h3 := Finset.card_union_le (Q ∩ H) (Q ∩ C)
    omega
  -- `R` is already a 3-QK with zero add-backs!
  have hR_qk3 : D.IsQuasiKernel 3 R := by
    refine ⟨Finset.subset_univ _, fun u hu v hv => hQ.2.1 u (hRQ hu) v (hRQ hv), fun v _ => ?_⟩
    have hVQ : ∀ w, w ∉ Q → w ∈ D.iterClosedIn 2 R := fun w hw =>
      D.iterClosedIn_sdiff_subset hI_eq 2 (by omega)
        (Finset.mem_sdiff.mpr ⟨hQ.2.2 (Finset.mem_univ w), hw⟩)
    by_cases hvQ : v ∈ Q
    · obtain ⟨w, hvw⟩ := hsf v
      have hwNotQ : w ∉ Q := fun hwQ => hQ.2.1 v hvQ w hwQ hvw
      change v ∈ D.iterClosedIn 3 R
      rw [show (3 : ℕ) = 2 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
      exact Or.inr ⟨w, hVQ w hwNotQ, hvw⟩
    · exact D.iterClosedIn_mono_step (by omega : 2 ≤ 3) R (hVQ v hvQ)
  refine ⟨R, D.isQuasiKernel_mono_step ht hR_qk3, fun S' hS' => ?_⟩
  have hQH_half : 2 * (Q ∩ H).card ≤ H.card :=
    hprops.2.2.2 (Q ∩ H) Finset.inter_subset_right
      (fun u hu v hv => hQ.2.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
  have hdef_le : (S'.card : ℤ) - ((D.undirNbrsSet S').card : ℤ) ≤ (S.card : ℤ) - (C.card : ℤ) :=
    hS.2 S' hS'
  have hpart : H.card + C.card + S.card = Fintype.card V := hprops.2.2.1
  have hC_le_S : C.card ≤ S.card := hprops.2.1
  omega

/-- **Unconditional Higher-Horizon `ES-QK` Half-Cardinality (`Neon #8 Thm 2.3(a1)`)**:
For every `t ≥ 3` and every finite sink-free digraph `D`, `q_t(D) ≤ n / 2`. -/
theorem higher_horizon_es_qk_card [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t)
    (hsf : D.IsSinkFree) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧ 2 * Q.card ≤ Fintype.card V := by
  obtain ⟨Q, hQ, hdef⟩ := D.higher_horizon_es_qk_card_def ht hsf
  have h0 := hdef ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
  exact ⟨Q, hQ, by omega⟩

/-- **Unconditional Higher-Horizon Weighted `ES-QK` (`v_{QK, t}(D) ≤ 1/2`, `∀ t ≥ 3`)**:
For every `t ≥ 3` and every finite sink-free digraph `D`, there is a probability distribution
over `t`-QKs assigning marginal load `≤ 1/2` to every vertex. -/
theorem higher_horizon_es_qk_weighted [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t)
    (hsf : D.IsSinkFree) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset t) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset t, (if v ∈ Q then μ Q else 0) ≤ 1 / 2 := by
  refine D.indep_support_principle (D.qkFinset t) (D.qkFinset_nonempty (by omega))
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) le_rfl (fun S hS => ?_)
  obtain ⟨Q0, hQ0, hdisj⟩ := D.exists_qk_ge_three_disjoint_indep ht hsf S hS
  have hQ0_mem : Q0 ∈ D.qkFinset t := D.mem_qkFinset.mpr hQ0
  refine ⟨fun Q => if Q = Q0 then 1 else 0, ⟨fun Q _ => by dsimp only; split_ifs <;> norm_num,
    fun Q hQ => by simp [show Q ≠ Q0 from fun h => hQ (h ▸ hQ0_mem)],
    by rw [Finset.sum_ite_eq' (D.qkFinset t) Q0 (fun _ => (1 : ℝ))]; simp [hQ0_mem]⟩,
    fun s hs => ?_⟩
  have hsNotQ0 : s ∉ Q0 := Finset.disjoint_right.mp hdisj hs
  have hzero : ∑ Q ∈ D.qkFinset t, (if s ∈ Q then (if Q = Q0 then (1 : ℝ) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    by_cases hQQ0 : Q = Q0
    · subst hQQ0; simp [hsNotQ0]
    · simp [hQQ0]
  rw [hzero]
  norm_num

/-- **Unconditional Higher-Horizon Full Coverage (`γ_{cov, t}(D) = 1`, `∀ t ≥ 3`)**:
Every `2`-QK of `D` is a `t`-QK covering all of `V` within `t - 1` steps. -/
theorem higher_horizon_es_qk_full_coverage [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧ D.iterClosedIn (t - 1) Q = Finset.univ := by
  obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
  refine ⟨Q, D.isQuasiKernel_mono_step (by omega) hQ, ?_⟩
  exact Finset.Subset.antisymm (Finset.subset_univ _)
    (hQ.2.2.trans (D.iterClosedIn_mono_step (by omega : 2 ≤ t - 1) Q))

/-- **All-`Δ⁻` `2`-Slot-Burning Cardinality Bound (`Neon #8 Thm 2.3(a2) (2.3)`)**:
For every finite sink-free digraph `D` (digons allowed, unbounded outdegree) with
`Δ⁻(D) ≤ Δ` (`Δ ≥ 4`), setting `k := Δ - 2 ≥ 2`, there exists a classical 2-QK `P` with
`k (k + 3) |P| ≤ (k² + k - 1) n`. -/
theorem two_slot_burning_es_qk_card [Fintype V] (D : Digraph V) {Δ : ℕ} (hΔ4 : 4 ≤ Δ)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ Δ) :
    let k := Δ - 2
    ∃ P : Finset V, D.IsQuasiKernel 2 P ∧
      k * (k + 3) * P.card ≤ (k ^ 2 + k - 1) * Fintype.card V := by
  intro k
  have hk2 : 2 ≤ k := by omega
  obtain ⟨S, hS⟩ := D.exists_deficiency_max
  let C := D.undirNbrsSet S
  let H := Finset.univ \ (S ∪ C)
  have hprops := D.deficiency_max_props hS
  obtain ⟨m, hm_inj, hm_adj, hm_two⟩ := D.exists_optimized_matching hS
  let G := C.filter (fun c => D.adj (m c) c)
  let J := S \ C.image m
  have hC_img_sub : C.image m ⊆ S := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨c, hcC, rfl⟩; exact (hm_adj c hcC).1
  have hS_eq : S.card = C.card + J.card := by
    have h1 : J.card = S.card - (C.image m).card := Finset.card_sdiff_of_subset hC_img_sub
    have h2 : (C.image m).card = C.card := Finset.card_image_of_injOn hm_inj
    have h3 : C.card ≤ S.card := hprops.2.1
    omega
  -- Every `c ∈ T := O(J)` burns 2 incoming slots in `S` (`j → c` and `m c → c`), leaving `≤ k` inside `T`.
  let T : Finset V := D.outNbrsSet J
  have hT_sub_C : T ⊆ C := by
    intro c hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨j, hjJ, hjc⟩
    exact (hm_two j hjJ c hjc).1
  have hT_inDeg : ∀ c ∈ T, D.asym.inDegOn T c ≤ k := by
    intro c hcT
    rcases (Finset.mem_filter.mp hcT).2 with ⟨j, hjJ, hjc⟩
    obtain ⟨hcC, hmcS, hmc_ne_j, hmc_c⟩ := hm_two j hjJ c hjc
    have hjS : j ∈ S := (Finset.mem_sdiff.mp hjJ).1
    have hsub : D.asym.inNbrsOn T c ∪ {j, m c} ⊆ D.inNbrs c := by
      intro u hu
      rcases Finset.mem_union.mp hu with huT | hu2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.asym.mem_inNbrsOn.mp huT).2.1⟩
      · rcases Finset.mem_insert.mp hu2 with rfl | hu1
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hjc⟩
        · rw [Finset.mem_singleton.mp hu1]
          exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hmc_c⟩
    have hdisj : Disjoint (D.asym.inNbrsOn T c) {j, m c} := by
      rw [Finset.disjoint_left]
      intro u huT hu2
      have huC : u ∈ C := hT_sub_C (D.asym.mem_inNbrsOn.mp huT).1
      rcases Finset.mem_insert.mp hu2 with rfl | hu1
      · exact Finset.disjoint_left.mp hprops.1 hjS huC
      · rw [Finset.mem_singleton.mp hu1] at huC
        exact Finset.disjoint_left.mp hprops.1 hmcS huC
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hmc_ne_j.symm] at hcard
    have hΔc : (D.inNbrs c).card ≤ Δ := hΔ c
    unfold inDegOn
    omega
  -- Partition `T` into `k` kernel-perfect sets via Theorem 2.1!
  obtain ⟨col, hkp⟩ := D.kp_partition_of_inDegOn_le T k hk2 hT_inDeg
  let Jpart (i : Fin k) : Finset V :=
    J.filter (fun j => ∃ c ∈ T.filter (fun u => col u = i), D.adj j c)
  have hJ_cover : J.card ≤ ∑ i : Fin k, (Jpart i).card := by
    calc J.card ≤ (Finset.univ.biUnion Jpart).card := by
          refine Finset.card_le_card fun j hjJ => ?_
          obtain ⟨c, hjc⟩ := hsf j
          have hcT : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨j, hjJ, hjc⟩⟩
          exact Finset.mem_biUnion.mpr ⟨col c, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hjJ, ⟨c, Finset.mem_filter.mpr ⟨hcT, rfl⟩, hjc⟩⟩⟩
      _ ≤ ∑ i : Fin k, (Jpart i).card := Finset.card_biUnion_le
  -- Pigeonhole: some color class `i0` serves at least `|J| / k` demands (`k * |Jpart i0| ≥ |J|`).
  have hex_i0 : ∃ i0 : Fin k, J.card ≤ k * (Jpart i0).card := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ i : Fin k, k * (Jpart i).card < ∑ _i : Fin k, J.card := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i _ => hnone i)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    have : k * J.card ≤ k * ∑ i : Fin k, (Jpart i).card := Nat.mul_le_mul_left k hJ_cover
    omega
  rcases hex_i0 with ⟨i0, hi0⟩
  -- Apply Target Lemma to the kernel-perfect part `T_i0`, then Localized Trimming!
  obtain ⟨Q, hQ, hTi0_cov, _⟩ := D.target_lemma (T.filter (fun u => col u = i0)) (hkp i0)
  obtain ⟨P, _, hP_qk, htrim⟩ := D.localized_trimming hS hm_inj hm_adj (t := 2) le_rfl hQ
  have hJpart_sub : Jpart i0 ⊆ J ∩ D.inNbrsSet (D.iterClosedIn 1 Q) := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨c, hcT, hjc⟩
    refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨c, ?_, hjc⟩⟩⟩
    rw [D.iterClosedIn_one]
    exact hTi0_cov hcT
  have hJhit_ge : (Jpart i0).card ≤ (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card :=
    Finset.card_le_card hJpart_sub
  have hQH_half : 2 * (Q ∩ H).card ≤ H.card :=
    hprops.2.2.2 (Q ∩ H) Finset.inter_subset_right
      (fun u hu v hv => hQ.2.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
  -- Double-count arcs from `J` into `C`: each `c ∈ C` with a `J`-arc has `m c ∉ J` as one slot,
  -- leaving `≤ Δ - 1 = k + 1` incoming slots from `J`, hence `|J| ≤ (k + 1) |C|`.
  have hJ_le_kC : J.card ≤ (k + 1) * C.card := by
    have hsum_out : J.card ≤ ∑ j ∈ J, (C.filter (fun c => D.adj j c)).card := by
      calc J.card = ∑ _j ∈ J, 1 := by simp
        _ ≤ ∑ j ∈ J, (C.filter (fun c => D.adj j c)).card := by
            refine Finset.sum_le_sum fun j hjJ => ?_
            obtain ⟨c, hjc⟩ := hsf j
            exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨(hm_two j hjJ c hjc).1, hjc⟩⟩
    have hswap : ∑ j ∈ J, (C.filter (fun c => D.adj j c)).card =
        ∑ c ∈ C, (J.filter (fun j => D.adj j c)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    have hsum_in : ∑ c ∈ C, (J.filter (fun j => D.adj j c)).card ≤ ∑ _c ∈ C, (k + 1) := by
      refine Finset.sum_le_sum fun c hcC => ?_
      by_cases hne : (J.filter (fun j => D.adj j c)).Nonempty
      · rcases hne with ⟨j0, hj0⟩
        have hmc_c : D.adj (m c) c :=
          (hm_two j0 (Finset.mem_filter.mp hj0).1 c (Finset.mem_filter.mp hj0).2).2.2.2
        have hmc_notJ : m c ∉ J := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem m hcC)
        have hsub : insert (m c) (J.filter (fun j => D.adj j c)) ⊆ D.inNbrs c := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huJ
          · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hmc_c⟩
          · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huJ).2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun h => hmc_notJ (Finset.mem_filter.mp h).1)] at hcard
        have hΔc : (D.inNbrs c).card ≤ Δ := hΔ c
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty]; omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_in
    omega
  -- Exact algebraic finish via `n = H + 2C + J`!
  refine ⟨P, hP_qk, ?_⟩
  have hP_2k : 2 * k * P.card ≤ k * H.card + 2 * k * C.card + (2 * k - 2) * J.card := by
    have htrim' : P.card + (Jpart i0).card ≤ (Q ∩ H).card + S.card := by
      change P.card + (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card + _ + _ ≤
        (Q ∩ H).card + S.card at htrim
      omega
    have h1 : 2 * k * P.card + 2 * k * (Jpart i0).card ≤
        2 * k * (Q ∩ H).card + 2 * k * S.card := by nlinarith
    have h2 : 2 * k * (Q ∩ H).card ≤ k * H.card := by nlinarith
    have h3 : 2 * J.card ≤ 2 * k * (Jpart i0).card := by nlinarith
    have h4 : 2 * k * S.card = 2 * k * C.card + 2 * k * J.card := by rw [hS_eq]; ring
    have h5 : (2 * k - 2) * J.card + 2 * J.card = 2 * k * J.card := by
      have : 2 * k - 2 + 2 = 2 * k := by omega
      calc (2 * k - 2) * J.card + 2 * J.card = (2 * k - 2 + 2) * J.card := by ring
        _ = 2 * k * J.card := by rw [this]
    omega
  have hn_eq : Fintype.card V = H.card + 2 * C.card + J.card := by
    have hpart : H.card + C.card + S.card = Fintype.card V := hprops.2.2.1
    omega
  -- Clean exact integer factorization:
  -- `2k((k² + k - 1)n) - k(k + 3)(kH + 2kC + (2k - 2)J) = k(k - 2)((k + 1)H + 2((k + 1)C - J)) ≥ 0`.
  let kz : ℤ := k
  let hz : ℤ := H.card
  let cz : ℤ := C.card
  let jz : ℤ := J.card
  let pz : ℤ := P.card
  let nz : ℤ := Fintype.card V
  have h1z : 2 * kz * pz ≤ kz * hz + 2 * kz * cz + (2 * kz - 2) * jz := by
    have hcast : ((2 * k * P.card : ℕ) : ℤ) ≤
        ((k * H.card + 2 * k * C.card + (2 * k - 2) * J.card : ℕ) : ℤ) := by
      exact_mod_cast hP_2k
    have hsub2 : ((2 * k - 2 : ℕ) : ℤ) = 2 * kz - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; rfl
    push_cast [hsub2] at hcast
    simpa only [kz, hz, cz, jz, pz] using hcast
  have h2z : jz ≤ (kz + 1) * cz := by
    have := (Int.ofNat_le.mpr hJ_le_kC)
    push_cast at this
    simpa only [kz, cz, jz] using this
  have h3z : nz = hz + 2 * cz + jz := by
    have := congrArg (Nat.cast (R := ℤ)) hn_eq
    push_cast at this
    simpa only [nz, hz, cz, jz] using this
  have hkz2 : (2 : ℤ) ≤ kz := Int.ofNat_le.mpr hk2
  have hhz0 : (0 : ℤ) ≤ hz := Nat.cast_nonneg _
  have hnonneg : 0 ≤ kz * (kz - 2) * ((kz + 1) * hz + 2 * ((kz + 1) * cz - jz)) :=
    mul_nonneg (mul_nonneg (by omega) (by omega))
      (add_nonneg (mul_nonneg (by omega) hhz0) (by linarith))
  have hmul_z : 2 * kz * (kz * (kz + 3) * pz) ≤ 2 * kz * ((kz ^ 2 + kz - 1) * nz) := by
    have hstep : kz * (kz + 3) * (2 * kz * pz) ≤
        kz * (kz + 3) * (kz * hz + 2 * kz * cz + (2 * kz - 2) * jz) :=
      mul_le_mul_of_nonneg_left h1z (mul_nonneg (by omega) (by omega))
    have hfac : 2 * kz * ((kz ^ 2 + kz - 1) * nz) -
        kz * (kz + 3) * (kz * hz + 2 * kz * cz + (2 * kz - 2) * jz) =
        kz * (kz - 2) * ((kz + 1) * hz + 2 * ((kz + 1) * cz - jz)) := by
      rw [h3z]; ring
    have heq_lhs : 2 * kz * (kz * (kz + 3) * pz) = kz * (kz + 3) * (2 * kz * pz) := by ring
    linarith
  have hgoal_z : kz * (kz + 3) * pz ≤ (kz ^ 2 + kz - 1) * nz :=
    le_of_mul_le_mul_left hmul_z (by omega : (0 : ℤ) < 2 * kz)
  refine Int.ofNat_le.mp ?_
  have hk_sq : 1 ≤ k ^ 2 + k := by nlinarith
  have hsub1 : ((k ^ 2 + k - 1 : ℕ) : ℤ) = kz ^ 2 + kz - 1 := by
    rw [Nat.cast_sub hk_sq]; push_cast; rfl
  push_cast [hsub1]
  simpa only [kz, pz, nz] using hgoal_z

/-- **`Astra #114` Headline #1 (`deltaIn_le_four_es_qk`)**:
Every finite sink-free digraph `D` (digons allowed, unbounded outdegree!) with `Δ⁻(D) ≤ 4`
admits a classical 2-step quasi-kernel `Q` of size `|Q| ≤ n / 2`. -/
theorem deltaIn_le_four_es_qk [Fintype V] (D : Digraph V) (hsf : D.IsSinkFree)
    (hΔ : ∀ v : V, D.inDeg v ≤ 4) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
  obtain ⟨Q, hQ, hcard⟩ := D.two_slot_burning_es_qk_card (Δ := 4) le_rfl hsf hΔ
  exact ⟨Q, hQ, by omega⟩

/-- **All-`Δ⁻` `1`-Slot-Burning Weighted Membership Bound (`Neon #8 Thm 2.3(a2) (2.4)`)**:
For every finite sink-free digraph `D` (digons allowed, unbounded outdegree) with
`Δ⁻(D) ≤ Δ` (`Δ ≥ 3`), there exists a probability distribution over classical 2-QKs
assigning marginal load `≤ 1 - 1 / (Δ - 1)` to every vertex. -/
theorem one_slot_burning_es_qk_weighted [Fintype V] (D : Digraph V) {Δ : ℕ} (hΔ3 : 3 ≤ Δ)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ Δ) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 - 1 / ((Δ : ℝ) - 1) := by
  let k : ℕ := Δ - 1
  have hk2 : 2 ≤ k := by omega
  have hk_cast : (k : ℝ) = (Δ : ℝ) - 1 := by
    have : 1 ≤ Δ := by omega
    simp only [k, Nat.cast_sub this, Nat.cast_one]
  have hc_ge : (1 : ℝ) / 2 ≤ 1 - 1 / ((Δ : ℝ) - 1) := by
    rw [← hk_cast]
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hdiv : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_r
    linarith
  refine D.indep_support_principle (D.qkFinset 2) (D.qkFinset_nonempty le_rfl)
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) hc_ge (fun S hS => ?_)
  -- Pick one out-neighbor per `s ∈ S`; its image `T` burns 1 incoming slot in `S`, leaving `≤ k = Δ - 1`!
  choose ex hex using hsf
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs hT
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  have hT_inDeg : ∀ y ∈ T, D.asym.inDegOn T y ≤ k := by
    intro y hyT
    rcases Finset.mem_image.mp hyT with ⟨s, hsS, rfl⟩
    have hsub : insert s (D.asym.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with hus | huT
      · rw [hus]; exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex s⟩
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.asym.mem_inNbrsOn.mp huT).2.1⟩
    have hs_not : s ∉ D.asym.inNbrsOn T (ex s) := fun h =>
      Finset.disjoint_left.mp hdisj_ST hsS (D.asym.mem_inNbrsOn.mp h).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs_not] at hcard
    have hΔy : (D.inNbrs (ex s)).card ≤ Δ := hΔ (ex s)
    unfold inDegOn
    omega
  obtain ⟨col, hkp⟩ := D.kp_partition_of_inDegOn_le T k hk2 hT_inDeg
  have hex_Q : ∀ i : Fin k, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      Disjoint Q (D.inNbrsSet (T.filter (fun u => col u = i)) \ T.filter (fun u => col u = i)) := by
    intro i
    obtain ⟨Q, hQ, _, hdisj⟩ := D.target_lemma (T.filter (fun u => col u = i)) (hkp i)
    exact ⟨Q, hQ, hdisj⟩
  choose Qk hQk_qk hQk_disj using hex_Q
  -- Push uniform law on `Fin k` forward along `i ↦ Qk i`.
  let μ : Finset V → ℝ := fun Q =>
    ((Finset.univ.filter (fun i : Fin k => Qk i = Q)).card : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hμ_prob : IsProbDist (D.qkFinset 2) μ := by
    refine ⟨fun Q _ => by positivity, fun Q hQ => ?_, ?_⟩
    · have hemp : Finset.univ.filter (fun i : Fin k => Qk i = Q) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro heq; exact hQ (D.mem_qkFinset.mpr (heq ▸ hQk_qk i))
      simp [μ, hemp]
    · have hsum_cards : ∑ Q ∈ D.qkFinset 2, (Finset.univ.filter (fun i : Fin k => Qk i = Q)).card =
          k := by
        have hpart : (D.qkFinset 2).biUnion (fun Q => Finset.univ.filter (fun i : Fin k => Qk i = Q)) =
            Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨Qk i, D.mem_qkFinset.mpr (hQk_qk i), rfl⟩
        have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2))
            (fun Q => Finset.univ.filter (fun i : Fin k => Qk i = Q)) := by
          intro Q1 _ Q2 _ hne
          exact Finset.disjoint_left.mpr fun i h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_fin]
      calc ∑ Q ∈ D.qkFinset 2, μ Q
          = (∑ Q ∈ D.qkFinset 2, ((Finset.univ.filter (fun i : Fin k => Qk i = Q)).card : ℝ)) /
              (k : ℝ) := by rw [← Finset.sum_div]
        _ = ((∑ Q ∈ D.qkFinset 2, (Finset.univ.filter (fun i : Fin k => Qk i = Q)).card : ℕ) : ℝ) /
              (k : ℝ) := by rw [← Nat.cast_sum]
        _ = (k : ℝ) / (k : ℝ) := by rw [hsum_cards]
        _ = 1 := div_self (ne_of_gt hk_pos)
  refine ⟨μ, hμ_prob, fun s hsS => ?_⟩
  -- For `i0 = col (ex s)`, `s ∉ Qk i0`, so `s` appears in at most `k - 1` of the `k` QKs!
  have hs_not_Qi0 : s ∉ Qk (col (ex s)) := by
    have hmem_T : ex s ∈ T.filter (fun u => col u = col (ex s)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ex hsS, rfl⟩
    have hs_in_diff : s ∈ D.inNbrsSet (T.filter (fun u => col u = col (ex s))) \
        T.filter (fun u => col u = col (ex s)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨ex s, hmem_T, hex s⟩⟩,
        fun h => Finset.disjoint_left.mp hdisj_ST hsS (Finset.mem_filter.mp h).1⟩
    exact Finset.disjoint_right.mp (hQk_disj (col (ex s))) hs_in_diff
  have hload_eq : ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then μ Q else 0) =
      ((Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card : ℝ) / (k : ℝ) := by
    have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion
        (fun Q => Finset.univ.filter (fun i : Fin k => Qk i = Q)) =
        Finset.univ.filter (fun i : Fin k => s ∈ Qk i) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨Q, ⟨_, hsQ⟩, rfl⟩; exact hsQ
      · intro hsQ; exact ⟨Qk i, ⟨D.mem_qkFinset.mpr (hQk_qk i), hsQ⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => s ∈ Q)))
        (fun Q => Finset.univ.filter (fun i : Fin k => Qk i = Q)) := by
      intro Q1 _ Q2 _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    have hcard := (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hpart)
    rw [← Nat.cast_sum]
    exact_mod_cast hcard
  have hcard_le : (Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card ≤ k - 1 := by
    have hsub : Finset.univ.filter (fun i : Fin k => s ∈ Qk i) ⊆ Finset.univ.erase (col (ex s)) := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨fun h => hs_not_Qi0 (h ▸ (Finset.mem_filter.mp hi).2),
        Finset.mem_univ i⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  rw [hload_eq, ← hk_cast]
  have hcast : ((Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card : ℝ) ≤ (k : ℝ) - 1 := by
    have h1 : 1 ≤ k := by omega
    have h2 : ((Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rwa [Nat.cast_sub h1, Nat.cast_one] at h2
  calc ((Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card : ℝ) / (k : ℝ)
      ≤ ((k : ℝ) - 1) / (k : ℝ) := div_le_div_of_nonneg_right hcast (le_of_lt hk_pos)
    _ = 1 - 1 / (k : ℝ) := by rw [sub_div, div_self (ne_of_gt hk_pos)]

/-- **`Astra #114` Headline #2 (`deltaIn_le_three_es_qk_weighted`)**:
Every finite sink-free digraph `D` (digons allowed, unbounded outdegree!) with `Δ⁻(D) ≤ 3`
satisfies weighted `v_QK(D) ≤ 1/2`. -/
theorem deltaIn_le_three_es_qk_weighted [Fintype V] (D : Digraph V) (hsf : D.IsSinkFree)
    (hΔ : ∀ v : V, D.inDeg v ≤ 3) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 / 2 := by
  obtain ⟨μ, hprob, hload⟩ := D.one_slot_burning_es_qk_weighted (Δ := 3) le_rfl hsf hΔ
  refine ⟨μ, hprob, fun v => ?_⟩
  have hv := hload v
  norm_num at hv
  exact hv


/-- **`NL => ES-QK` Coverage Distribution Bridge (`Neon #8 Thm 2.3(b)`)**:
If `D.asym` has a fractional acyclic cover of weight `≤ θ`, then there exists a probability
distribution `μ` over classical 2-QKs covering every vertex in `B(Q)` with probability `≥ 1/θ`
(so `γ_{cov, 2}(D) ≥ 1 / vec_chi_f(D_asym)`). -/
theorem nl_to_es_qk_coverage_dist [Fintype V] (D : Digraph V) {θ : ℝ}
    (hcov : D.asym.HasFracAcyclicCover θ) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, 1 / θ ≤ ∑ Q ∈ D.qkFinset 2, (if v ∈ D.closedIn Q then μ Q else 0) := by
  by_cases hV : Nonempty V
  · rcases hcov with ⟨hθ, x, hx_nonneg, hx_acyc, hx_sum, hx_cov⟩
    rcases hV with ⟨v0⟩
    have hS_pos : 0 < ∑ U : Finset V, x U := by
      have h1 : (1 : ℝ) ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v0 ∈ U), x U := hx_cov v0
      have h2 : ∑ U ∈ Finset.univ.filter (fun U : Finset V => v0 ∈ U), x U ≤
          ∑ U : Finset V, x U :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun U _ _ => hx_nonneg U)
      linarith
    have hex_Q : ∀ U : Finset V, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
        (0 < x U → U ⊆ D.closedIn Q) := by
      intro U
      by_cases hpos : 0 < x U
      · obtain ⟨Q, hQ, hUcov, _⟩ := D.target_lemma U (D.Richardson_asym_dag_kp U (hx_acyc U hpos))
        exact ⟨Q, hQ, fun _ => hUcov⟩
      · obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
        exact ⟨Q, hQ, fun h => False.elim (hpos h)⟩
    choose Qof hQof_qk hQof_cov using hex_Q
    let tot : ℝ := ∑ U : Finset V, x U
    let μ : Finset V → ℝ := fun Q =>
      (∑ U ∈ Finset.univ.filter (fun U : Finset V => Qof U = Q), x U) / tot
    have hμ_prob : IsProbDist (D.qkFinset 2) μ := by
      refine ⟨fun Q _ => div_nonneg (Finset.sum_nonneg fun U _ => hx_nonneg U) (le_of_lt hS_pos),
        fun Q hQ => ?_, ?_⟩
      · have hemp : Finset.univ.filter (fun U : Finset V => Qof U = Q) = ∅ := by
          ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro heq; exact hQ (D.mem_qkFinset.mpr (heq ▸ hQof_qk U))
        simp [μ, hemp]
      · have hpart : (D.qkFinset 2).biUnion
            (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) = Finset.univ := by
          ext U
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨Qof U, D.mem_qkFinset.mpr (hQof_qk U), rfl⟩
        have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2))
            (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) := by
          intro Q1 _ Q2 _ hne
          exact Finset.disjoint_left.mpr fun U h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.sum_div, ← Finset.sum_biUnion hdisj, hpart]
        exact div_self (ne_of_gt hS_pos)
    refine ⟨μ, hμ_prob, fun v => ?_⟩
    have hcov_eq : ∑ Q ∈ D.qkFinset 2, (if v ∈ D.closedIn Q then μ Q else 0) =
        (∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)), x U) / tot := by
      have hpart : ((D.qkFinset 2).filter (fun Q => v ∈ D.closedIn Q)).biUnion
          (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) =
          Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)) := by
        ext U
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨Q, ⟨_, hvQ⟩, rfl⟩; exact hvQ
        · intro hvQ; exact ⟨Qof U, ⟨D.mem_qkFinset.mpr (hQof_qk U), hvQ⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => v ∈ D.closedIn Q)))
          (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) := by
        intro Q1 _ Q2 _ hne
        exact Finset.disjoint_left.mpr fun U h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_biUnion hdisj, hpart]
    rw [hcov_eq]
    have hnum_ge : (1 : ℝ) ≤
        ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)), x U := by
      have hsub : Finset.univ.filter (fun U : Finset V => v ∈ U ∧ 0 < x U) ⊆
          Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)) := by
        intro U hU
        rcases (Finset.mem_filter.mp hU).2 with ⟨hvU, hxpos⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, hQof_cov U hxpos hvU⟩
      have heq_pos : ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U =
          ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U ∧ 0 < x U), x U := by
        symm
        refine Finset.sum_subset (fun U hU => Finset.mem_filter.mpr
          ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2.1⟩) (fun U hU hnot => ?_)
        have hvU := (Finset.mem_filter.mp hU).2
        have hle0 : x U ≤ 0 := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hvU, lt_of_not_ge hgt⟩)
        exact le_antisymm hle0 (hx_nonneg U)
      calc (1 : ℝ) ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U := hx_cov v
        _ = ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U ∧ 0 < x U), x U := heq_pos
        _ ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)), x U :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => hx_nonneg U)
    calc 1 / θ ≤ 1 / tot := one_div_le_one_div_of_le hS_pos hx_sum
      _ ≤ (∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)), x U) / tot :=
          div_le_div_of_nonneg_right hnum_ge (le_of_lt hS_pos)
  · obtain ⟨Q0, hQ0⟩ := D.exists_quasiKernelOn_two Finset.univ
    have hQ0_mem : Q0 ∈ D.qkFinset 2 := D.mem_qkFinset.mpr hQ0
    refine ⟨fun Q => if Q = Q0 then 1 else 0,
      ⟨fun _ _ => by dsimp only; split_ifs <;> norm_num,
        fun Q hQ => by simp [show Q ≠ Q0 from fun h => hQ (h ▸ hQ0_mem)],
        by rw [Finset.sum_ite_eq' (D.qkFinset 2) Q0 (fun _ => (1 : ℝ))]; simp [hQ0_mem]⟩,
      fun v => False.elim (hV ⟨v⟩)⟩

/-- **`NL => ES-QK` Weighted Coverage Bridge (`Neon #8 Thm 2.3(b)`)**:
If `D.asym` admits a fractional acyclic cover of total weight `≤ θ`, then for EVERY
nonnegative vertex weight `f ≥ 0`, there exists a classical 2-QK `Q` with
`∑ v, f v ≤ θ * ∑ v ∈ B(Q), f v`. -/
theorem nl_to_es_qk_coverage_bridge [Fintype V] (D : Digraph V) {θ : ℝ}
    (hcov : D.asym.HasFracAcyclicCover θ) (f : V → ℝ) (hf : ∀ v : V, 0 ≤ f v) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ ∑ v : V, f v ≤ θ * ∑ v ∈ D.closedIn Q, f v := by
  obtain ⟨μ, hμ_prob, hμ_cov⟩ := D.nl_to_es_qk_coverage_dist hcov
  have hθ : 0 < θ := hcov.1
  have havg : ∑ v : V, f v ≤
      ∑ Q ∈ D.qkFinset 2, μ Q * (θ * ∑ v ∈ D.closedIn Q, f v) := by
    have h1 : ∑ v : V, f v = ∑ v : V, f v * (θ * (1 / θ)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_one_div_cancel (ne_of_gt hθ), mul_one]
    rw [h1]
    calc ∑ v : V, f v * (θ * (1 / θ))
        ≤ ∑ v : V, f v * (θ * ∑ Q ∈ D.qkFinset 2, (if v ∈ D.closedIn Q then μ Q else 0)) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hμ_cov v) (le_of_lt hθ)) (hf v)
      _ = ∑ v : V, ∑ Q ∈ D.qkFinset 2,
            (if v ∈ D.closedIn Q then μ Q * (θ * f v) else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> ring
      _ = ∑ Q ∈ D.qkFinset 2, ∑ v : V,
            (if v ∈ D.closedIn Q then μ Q * (θ * f v) else 0) := Finset.sum_comm
      _ = ∑ Q ∈ D.qkFinset 2, μ Q * (θ * ∑ v ∈ D.closedIn Q, f v) := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [← Finset.sum_filter, show Finset.univ.filter (fun v => v ∈ D.closedIn Q) =
            D.closedIn Q by ext v; simp, Finset.mul_sum, Finset.mul_sum]
  by_contra hnone
  push Not at hnone
  have hlt : ∑ Q ∈ D.qkFinset 2, μ Q * (θ * ∑ v ∈ D.closedIn Q, f v) <
      ∑ Q ∈ D.qkFinset 2, μ Q * (∑ v : V, f v) := by
    have hex_pos : ∃ Q ∈ D.qkFinset 2, 0 < μ Q := by
      by_contra hzero
      push Not at hzero
      have h0 : ∑ Q ∈ D.qkFinset 2, μ Q = 0 :=
        Finset.sum_eq_zero fun Q hQ => le_antisymm (hzero Q hQ) (hμ_prob.1 Q hQ)
      linarith [hμ_prob.2.2]
    rcases hex_pos with ⟨Q0, hQ0, hμ0⟩
    refine Finset.sum_lt_sum (fun Q hQ => ?_) ⟨Q0, hQ0, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hnone Q (D.mem_qkFinset.mp hQ))) (hμ_prob.1 Q hQ)
    · exact mul_lt_mul_of_pos_left (hnone Q0 (D.mem_qkFinset.mp hQ0)) hμ0
  rw [← Finset.sum_mul, hμ_prob.2.2, one_mul] at hlt
  linarith

/-- **`NL => ES-QK` Weighted Membership Bridge (`Neon #8 Thm 2.3(b)`)**:
If `D` is sink-free and `D.asym` has a fractional acyclic cover of weight `≤ θ`, then
`v_{QK, 2}(D) ≤ max (1/2) (1 - 1/θ)`. -/
theorem nl_to_es_qk_membership_bridge [Fintype V] (D : Digraph V) (hsf : D.IsSinkFree)
    {θ : ℝ} (hcov : D.asym.HasFracAcyclicCover θ) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ max (1 / 2) (1 - 1 / θ) := by
  refine D.indep_support_principle (D.qkFinset 2) (D.qkFinset_nonempty le_rfl)
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) (le_max_left _ _) (fun S hS => ?_)
  by_cases hV : Nonempty V
  · rcases hcov with ⟨hθ, x, hx_nonneg, hx_acyc, hx_sum, hx_cov⟩
    rcases hV with ⟨v0⟩
    have hS_pos : 0 < ∑ U : Finset V, x U := by
      have h1 := hx_cov v0
      have h2 : ∑ U ∈ Finset.univ.filter (fun U : Finset V => v0 ∈ U), x U ≤
          ∑ U : Finset V, x U :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun U _ _ => hx_nonneg U)
      linarith
    choose ex hex using hsf
    let T : Finset V := S.image ex
    have hdisj_ST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro s hs hT
      rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
      exact hS s' hs' s hs (heq ▸ hex s')
    have hex_Q : ∀ U : Finset V, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
        (0 < x U → Disjoint Q (D.inNbrsSet (U ∩ T) \ (U ∩ T))) := by
      intro U
      by_cases hpos : 0 < x U
      · obtain ⟨Q, hQ, _, hdisj⟩ :=
          D.target_lemma (U ∩ T) (D.Richardson_asym_dag_kp (U ∩ T)
            ((hx_acyc U hpos).mono Finset.inter_subset_left))
        exact ⟨Q, hQ, fun _ => hdisj⟩
      · obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
        exact ⟨Q, hQ, fun h => False.elim (hpos h)⟩
    choose Qof hQof_qk hQof_disj using hex_Q
    let tot : ℝ := ∑ U : Finset V, x U
    let ν : Finset V → ℝ := fun Q =>
      (∑ U ∈ Finset.univ.filter (fun U : Finset V => Qof U = Q), x U) / tot
    have hν_prob : IsProbDist (D.qkFinset 2) ν := by
      refine ⟨fun Q _ => div_nonneg (Finset.sum_nonneg fun U _ => hx_nonneg U) (le_of_lt hS_pos),
        fun Q hQ => ?_, ?_⟩
      · have hemp : Finset.univ.filter (fun U : Finset V => Qof U = Q) = ∅ := by
          ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro heq; exact hQ (D.mem_qkFinset.mpr (heq ▸ hQof_qk U))
        simp [ν, hemp]
      · have hpart : (D.qkFinset 2).biUnion
            (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) = Finset.univ := by
          ext U
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨Qof U, D.mem_qkFinset.mpr (hQof_qk U), rfl⟩
        have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2))
            (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) := by
          intro Q1 _ Q2 _ hne
          exact Finset.disjoint_left.mpr fun U h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.sum_div, ← Finset.sum_biUnion hdisj, hpart]
        exact div_self (ne_of_gt hS_pos)
    refine ⟨ν, hν_prob, fun s hsS => ?_⟩
    have hload_eq : ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then ν Q else 0) =
        (∑ U ∈ Finset.univ.filter (fun U : Finset V => s ∈ Qof U), x U) / tot := by
      have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion
          (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) =
          Finset.univ.filter (fun U : Finset V => s ∈ Qof U) := by
        ext U
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨Q, ⟨_, hsQ⟩, rfl⟩; exact hsQ
        · intro hsQ; exact ⟨Qof U, ⟨D.mem_qkFinset.mpr (hQof_qk U), hsQ⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => s ∈ Q)))
          (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) := by
        intro Q1 _ Q2 _ hne
        exact Finset.disjoint_left.mpr fun U h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_biUnion hdisj, hpart]
    -- Every `U` with `ex s ∈ U` and `0 < x U` avoids `s` (`s ∉ Qof U`).
    have hdisj_omit : Disjoint (Finset.univ.filter (fun U : Finset V => s ∈ Qof U))
        (Finset.univ.filter (fun U : Finset V => ex s ∈ U ∧ 0 < x U)) := by
      rw [Finset.disjoint_left]
      intro U h1 h2
      have hsQ : s ∈ Qof U := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp h2).2 with ⟨hexU, hxpos⟩
      have hex_UT : ex s ∈ U ∩ T := Finset.mem_inter.mpr ⟨hexU, Finset.mem_image_of_mem ex hsS⟩
      have hs_in : s ∈ D.inNbrsSet (U ∩ T) \ (U ∩ T) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨ex s, hex_UT, hex s⟩⟩,
          fun h => Finset.disjoint_left.mp hdisj_ST hsS (Finset.mem_inter.mp h).2⟩
      exact Finset.disjoint_left.mp (hQof_disj U hxpos) hsQ hs_in
    have hsum_le : ∑ U ∈ Finset.univ.filter (fun U : Finset V => s ∈ Qof U), x U +
        ∑ U ∈ Finset.univ.filter (fun U : Finset V => ex s ∈ U ∧ 0 < x U), x U ≤ tot := by
      rw [← Finset.sum_union hdisj_omit]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun U _ _ => hx_nonneg U)
    have homit_ge : (1 : ℝ) ≤
        ∑ U ∈ Finset.univ.filter (fun U : Finset V => ex s ∈ U ∧ 0 < x U), x U := by
      have heq : ∑ U ∈ Finset.univ.filter (fun U : Finset V => ex s ∈ U), x U =
          ∑ U ∈ Finset.univ.filter (fun U : Finset V => ex s ∈ U ∧ 0 < x U), x U := by
        symm
        refine Finset.sum_subset (fun U hU => Finset.mem_filter.mpr
          ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2.1⟩) (fun U hU hnot => ?_)
        have hle0 : x U ≤ 0 := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2, lt_of_not_ge hgt⟩)
        exact le_antisymm hle0 (hx_nonneg U)
      rw [← heq]; exact hx_cov (ex s)
    rw [hload_eq]
    have h1 : (∑ U ∈ Finset.univ.filter (fun U : Finset V => s ∈ Qof U), x U) / tot ≤
        (tot - 1) / tot := div_le_div_of_nonneg_right (by linarith) (le_of_lt hS_pos)
    have h2 : (tot - 1) / tot = 1 - 1 / tot := by rw [sub_div, div_self (ne_of_gt hS_pos)]
    have h3 : 1 / θ ≤ 1 / tot := one_div_le_one_div_of_le hS_pos hx_sum
    have h4 : 1 - 1 / tot ≤ 1 - 1 / θ := by linarith
    exact (h1.trans (by rw [h2]; exact h4)).trans (le_max_right _ _)
  · obtain ⟨Q0, hQ0⟩ := D.exists_quasiKernelOn_two Finset.univ
    have hQ0_mem : Q0 ∈ D.qkFinset 2 := D.mem_qkFinset.mpr hQ0
    refine ⟨fun Q => if Q = Q0 then 1 else 0,
      ⟨fun _ _ => by dsimp only; split_ifs <;> norm_num,
        fun Q hQ => by simp [show Q ≠ Q0 from fun h => hQ (h ▸ hQ0_mem)],
        by rw [Finset.sum_ite_eq' (D.qkFinset 2) Q0 (fun _ => (1 : ℝ))]; simp [hQ0_mem]⟩,
      fun s => False.elim (hV ⟨s⟩)⟩

/-- **Flagship `NL => ES-QK` Unification (`Neon #8 Thm 2.3(b)`)**:
Whenever `vec_chi_f(D_asym) ≤ 2` (in particular whenever Neumann-Lara's `vec_chi(D) ≤ 2` holds!),
ALL THREE Erdős–Székely half-bounds hold simultaneously on `D`:
1. Cardinality: `∃ Q ∈ QK₂(D), 2 |Q| ≤ n`,
2. Weighted membership: `v_{QK, 2}(D) ≤ 1/2`,
3. Weighted coverage: `∀ f ≥ 0, ∃ Q ∈ QK₂(D), f(V) ≤ 2 f(B(Q))`. -/
theorem nl_le_two_implies_es_qk [Fintype V] (D : Digraph V) (hsf : D.IsSinkFree)
    {θ : ℝ} (hcov : D.asym.HasFracAcyclicCover θ) (hθ2 : θ ≤ 2) :
    (∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V) ∧
    (∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 / 2) ∧
    (∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
      ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ ∑ v : V, f v ≤ 2 * ∑ v ∈ D.closedIn Q, f v) := by
  -- (3) Weighted coverage with factor 2:
  have hpart3 : ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
      ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ ∑ v : V, f v ≤ 2 * ∑ v ∈ D.closedIn Q, f v := by
    intro f hf
    obtain ⟨Q, hQ, hle⟩ := D.nl_to_es_qk_coverage_bridge hcov f hf
    have hsum_nonneg : 0 ≤ ∑ v ∈ D.closedIn Q, f v := Finset.sum_nonneg fun v _ => hf v
    exact ⟨Q, hQ, hle.trans (mul_le_mul_of_nonneg_right hθ2 hsum_nonneg)⟩
  -- (2) Weighted membership ≤ 1/2:
  have hpart2 : ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 / 2 := by
    obtain ⟨μ, hprob, hload⟩ := D.nl_to_es_qk_membership_bridge hsf hcov
    have hmax_eq : max ((1 : ℝ) / 2) (1 - 1 / θ) = 1 / 2 := by
      refine max_eq_left ?_
      have hdiv : (1 : ℝ) / 2 ≤ 1 / θ := one_div_le_one_div_of_le hcov.1 hθ2
      linarith
    exact ⟨μ, hprob, fun v => hmax_eq ▸ hload v⟩
  -- (1) Cardinality `q₂ ≤ n / 2` via `hpart3` + `localized_trimming`:
  have hpart1 : ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
    obtain ⟨S, hS⟩ := D.exists_deficiency_max
    let C := D.undirNbrsSet S
    let H := Finset.univ \ (S ∪ C)
    have hprops := D.deficiency_max_props hS
    obtain ⟨m, hm_inj, hm_adj, _⟩ := D.exists_optimized_matching hS
    let J := S \ C.image m
    have hC_img_sub : C.image m ⊆ S := fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨c, hcC, rfl⟩; exact (hm_adj c hcC).1
    have hS_eq : S.card = C.card + J.card := by
      have h1 : J.card = S.card - (C.image m).card := Finset.card_sdiff_of_subset hC_img_sub
      have h2 : (C.image m).card = C.card := Finset.card_image_of_injOn hm_inj
      have h3 : C.card ≤ S.card := hprops.2.1
      omega
    choose ex hex using hsf
    let f : V → ℝ := fun v => ((J.filter (fun j => ex j = v)).card : ℝ)
    obtain ⟨Q, hQ, hQcov⟩ := hpart3 f (fun _ => Nat.cast_nonneg _)
    have hsum_f : ∑ v : V, f v = (J.card : ℝ) := by
      have hpart : (Finset.univ : Finset V).biUnion (fun v => J.filter (fun j => ex j = v)) = J := by
        ext j; simp
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset V))
          (fun v => J.filter (fun j => ex j = v)) := by
        intro v1 _ v2 _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      dsimp only [f]
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hpart)
    have hsum_BQ : ∑ v ∈ D.closedIn Q, f v ≤
        ((J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (↑(D.closedIn Q))
          (fun v => J.filter (fun j => ex j = v)) := by
        intro v1 _ v2 _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsub : (D.closedIn Q).biUnion (fun v => J.filter (fun j => ex j = v)) ⊆
          J ∩ D.inNbrsSet (D.iterClosedIn 1 Q) := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨v, hvB, hjv⟩
        refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hjv).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨v, ?_, ?_⟩⟩⟩
        · rw [D.iterClosedIn_one]; exact hvB
        · rw [← (Finset.mem_filter.mp hjv).2]; exact hex j
      dsimp only [f]
      have hnat : ∑ v ∈ D.closedIn Q, (J.filter (fun j => ex j = v)).card ≤
          (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card := by
        rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    have hJ_le : J.card ≤ 2 * (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card := by
      have hr : (J.card : ℝ) ≤ 2 * ((J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card : ℝ) := by
        linarith
      exact_mod_cast hr
    obtain ⟨P, _, hP_qk, htrim⟩ := D.localized_trimming hS hm_inj hm_adj (t := 2) le_rfl hQ
    have htrim' : P.card + (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card ≤
        (Q ∩ H).card + S.card := by
      change P.card + (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card + _ + _ ≤
        (Q ∩ H).card + S.card at htrim
      omega
    have hQH_half : 2 * (Q ∩ H).card ≤ H.card :=
      hprops.2.2.2 (Q ∩ H) Finset.inter_subset_right
        (fun u hu v hv => hQ.2.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
    have hpart_n : H.card + C.card + S.card = Fintype.card V := hprops.2.2.1
    exact ⟨P, hP_qk, by omega⟩
  exact ⟨hpart1, hpart2, hpart3⟩


end DATG.Core.HoleRotation.Digraph

namespace DATG.Targets.ES

open DATG.Core
open DATG.Core.Bridges
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open scoped BigOperators Classical

section CrossEngineES

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Cross-Engine Theorem 3 (`DPCG` → `Coverage`)**:
On any nonempty sink-free digraph, the primal minimax floor `1 / 2 ≤ DPCG.gammaCov D 2`
forces the Erdős–Székely small quasi-kernel bound `2 * q₂(D) ≤ |V|`. -/
theorem sinkFree_q2_le_half_of_dpcg_gammaCov [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hγ : (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2) :
    2 * (dpcgToCov D).q2 ≤ Fintype.card V :=
  (dpcgToCov D).sinkFree_q2_le_half_of_hasCovGe_half
    ((dpcgToCov_sinkFree_iff D).mpr hsf)
    ((hasCovGe_iff_le_dpcg_gammaCov D (1 / 2)).mpr hγ)

/-- Helper transferring a `HoleRotation.Digraph.IsProbDist` over `qkFinset 2` into `DPCG.vQK D 2 ≤ c`. -/
private lemma dpcg_vQK_le_of_hr_probDist [Nonempty V] (D : DPCG.SimpleDigraph V)
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)] {c : ℝ}
    {μ : Finset V → ℝ}
    (hprob : HoleRotation.Digraph.IsProbDist ((dpcgToHR D).qkFinset 2) μ)
    (hload : ∀ v : V,
      ∑ Q ∈ (dpcgToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ c) :
    DPCG.vQK D 2 ≤ c := by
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
      sum_eq_one := by
        rw [hbij_sum μ]
        exact hprob.2.2 }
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
  exact hload v

/-- **Cross-Engine Theorem 4 (Triple-Engine `NL ⇒ ES-QK` Unification: `DPCG` × `HoleRotation` × `Coverage`)**:
On any nonempty finite sink-free digraph `D : DPCG.SimpleDigraph V`, the fractional dichromatic
bound `DPCG.vecChiF D ≤ 2` simultaneously implies ALL FOUR cross-engine Erdős–Székely bounds:
1. `(dpcgToCov D).HasCovGe (1 / 2)` (`Coverage`),
2. `1 / 2 ≤ DPCG.gammaCov D 2` (`DPCG`),
3. `DPCG.vQK D 2 ≤ 1 / 2` (`DPCG`),
4. `2 * (dpcgToCov D).q2 ≤ Fintype.card V` (`Coverage`). -/
theorem vecChiF_le_two_implies_es_qk_unified [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.AcyclicSet D)]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hchi : DPCG.vecChiF D ≤ 2) :
    (dpcgToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2 ∧
    DPCG.vQK D 2 ≤ (1 / 2 : ℝ) ∧
    2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
  have hcov_asym : (dpcgToHR D).asym.HasFracAcyclicCover 2 :=
    dpcgToHR_asym_hasFracAcyclicCover_of_vecChiF_le D hchi
  obtain ⟨⟨Q, hQ_hr, hQ_card⟩, ⟨μ, hprob, hload⟩, hcov_hr⟩ :=
    (dpcgToHR D).nl_le_two_implies_es_qk ((dpcgToHR_isSinkFree_iff D).mpr hsf) hcov_asym le_rfl
  have hHasCov : (dpcgToCov D).HasCovGe (1 / 2 : ℝ) := by
    intro f hf
    obtain ⟨Q', hQ', hle⟩ := hcov_hr f hf
    refine ⟨Q', (hrToCov_isQuasiKernel_iff (dpcgToHR D) Q').mpr hQ', ?_⟩
    have hcl : (dpcgToCov D).closedIn Q' = (dpcgToHR D).closedIn Q' :=
      hrToCov_closedIn_eq (dpcgToHR D) Q'
    rw [hcl]
    linarith
  have hGamma : (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2 :=
    (hasCovGe_iff_le_dpcg_gammaCov D (1 / 2)).mp hHasCov
  have hVQK : DPCG.vQK D 2 ≤ (1 / 2 : ℝ) :=
    dpcg_vQK_le_of_hr_probDist D hprob (fun v => by
      convert hload v using 2 with Q _
      split_ifs <;> rfl)
  have hQ2 : 2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
    have hq_le : (dpcgToCov D).q2 ≤ Q.card :=
      (dpcgToCov D).q2_le_of_isQuasiKernel ((hrToCov_isQuasiKernel_iff (dpcgToHR D) Q).mpr hQ_hr)
    omega
  exact ⟨hHasCov, hGamma, hVQK, hQ2⟩

/-- **Cross-Engine Theorem 5 (`Coverage` → `DPCG`)**:
Every properly 4-colorable nonempty finite digraph achieves primal minimax coverage
`1 / 2 ≤ DPCG.gammaCov D 2` (hence admits a probability distribution over `QK₂(D)` covering
every vertex with probability `≥ 1 / 2`). -/
theorem four_colorable_dpcg_gammaCov_ge_half [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (c : V → Fin 4) (hc : ∀ u v : V, D.adj u v → c u ≠ c v) :
    (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2 :=
  (hasCovGe_iff_le_dpcg_gammaCov D (1 / 2)).mp
    (DATG.Targets.ES.RenormalizationClosures.four_colorable_hasCovGe_half (dpcgToCov D) c hc)

/-- **Cross-Engine Theorem 6 (`HoleRotation` → `Coverage` & `DPCG`)**:
Transferring the `Astra #114` slot-burning headlines (`Δ⁻ ≤ 4 ⇒ 2 q₂ ≤ n` and `Δ⁻ ≤ 3 ⇒ v_QK ≤ 1/2`)
directly into `Coverage.q2` and `DPCG.vQK`. -/
theorem deltaIn_le_four_q2_le_half (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 4) :
    2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
  have hΔ_hr : ∀ v : V, (dpcgToHR D).inDeg v ≤ 4 := by
    intro v
    have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
      ext u
      simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
    dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
    rw [heq]
    exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ :=
    (dpcgToHR D).deltaIn_le_four_es_qk ((dpcgToHR_isSinkFree_iff D).mpr hsf) hΔ_hr
  have hq_le : (dpcgToCov D).q2 ≤ Q.card :=
    (dpcgToCov D).q2_le_of_isQuasiKernel ((hrToCov_isQuasiKernel_iff (dpcgToHR D) Q).mpr hQ)
  omega

theorem deltaIn_le_three_dpcg_vQK_le_half [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 3) :
    DPCG.vQK D 2 ≤ (1 / 2 : ℝ) := by
  have hΔ_hr : ∀ v : V, (dpcgToHR D).inDeg v ≤ 3 := by
    intro v
    have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
      ext u
      simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
    dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
    rw [heq]
    exact hΔ v
  obtain ⟨μ, hprob, hload⟩ :=
    (dpcgToHR D).deltaIn_le_three_es_qk_weighted ((dpcgToHR_isSinkFree_iff D).mpr hsf) hΔ_hr
  exact dpcg_vQK_le_of_hr_probDist D hprob (fun v => by
    convert hload v using 2 with Q _
    split_ifs <;> rfl)

/-- **Cross-Engine Theorem 7 (`HoleRotation` `1`-Apex Degree-`≤ 4` → `DPCG` × `Coverage`)**:
Every nonempty sink-free oriented graph having at most one vertex of undirected degree `≥ 5`
satisfies `DPCG.vecChiF D ≤ 2` and therefore all four unified `ES-QK` bounds across `Coverage`
and `DPCG`. -/
theorem one_apex_deg_le_four_unified_es_qk [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.AcyclicSet D)]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hOr : ∀ u v : V, D.adj u v → ¬ D.adj v u)
    (hsf : D.IsSinkFree)
    (hapex : ∃ v₀ : V, ∀ v : V, v ≠ v₀ → (dpcgToHR D).totDeg v ≤ 4) :
    DPCG.vecChiF D ≤ 2 ∧
    (dpcgToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2 ∧
    DPCG.vQK D 2 ≤ (1 / 2 : ℝ) ∧
    2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
  obtain ⟨c, hc⟩ := (dpcgToHR D).one_apex_deg_le_four_dichromatic_le_two hOr hapex
  have hfrac : (dpcgToHR D).HasFracAcyclicCover 2 := by
    simpa using HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring (by omega) hc
  have hchi : DPCG.vecChiF D ≤ 2 :=
    (dpcgToHR_hasFracAcyclicCover_iff_vecChiF_le D (by norm_num)).mp hfrac
  exact ⟨hchi, vecChiF_le_two_implies_es_qk_unified D hsf hchi⟩


end CrossEngineES

section SignInversionBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Exact Sign-Inversion Bridge to `ES-QK` (`DATG.Core.Coverage.halfWeight`) -/

/-- **Exact `ES-QK` vs. SNC Sign-Inversion Equivalence:**
For ANY finite loopless digraph `D`, ANY quasi-kernel `Q` of `D`, and ANY weight `f : V → ℝ`,
the `ES-QK` half-credit bound `h_f(Q) ≥ (1/2) f(V)` is algebraically EQUIVALENT to the
**contraction** inequality `b_{D.op, f}(Q^+) ≤ b_{D.op, f}(Q)` in `D.op` — the exact opposite
direction of weighted SNC's local **expansion** `b_{D.op, f}({v}^+) ≥ b_{D.op, f}({v})`. -/
theorem halfWeight_ge_half_iff_boundary_contraction {D : Digraph V} {Q : Finset V}
    (hQ : D.IsQuasiKernel Q) (f : V → ℝ) :
    (1 / 2 : ℝ) * (∑ v : V, f v) ≤ D.halfWeight f Q ↔
      ∑ y ∈ outBoundary D.op (closedOut D.op Q), f y ≤ ∑ y ∈ outBoundary D.op Q, f y := by
  have hcl_eq : ∀ X : Finset V, closedOut D.op X = D.closedIn X := fun X => by
    ext u
    simp [closedOut, Digraph.closedIn, Digraph.mem_outN, Digraph.mem_inN, Digraph.op]
  have hb1 : outBoundary D.op Q = D.inN Q := by
    ext u
    simp only [mem_outBoundary, Digraph.mem_inN, Digraph.op]
    constructor
    · rintro ⟨_, x, hx, hux⟩
      exact ⟨x, hx, hux⟩
    · rintro ⟨x, hx, hux⟩
      exact ⟨fun huQ => hQ.1 u huQ x hx hux, ⟨x, hx, hux⟩⟩
  have hb2 : outBoundary D.op (closedOut D.op Q) = Finset.univ \ D.closedIn Q := by
    rw [outBoundary, hcl_eq, hcl_eq, hQ.2]
  have hdisj_Q_in : Disjoint Q (D.inN Q) := D.disjoint_inN_of_isIndep hQ.1
  have hsum_cl : ∑ v ∈ D.closedIn Q, f v = (∑ v ∈ Q, f v) + ∑ v ∈ D.inN Q, f v :=
    D.sum_closedIn_of_isIndep hQ.1 f
  have hsum_univ : ∑ v : V, f v =
      (∑ v ∈ D.closedIn Q, f v) + ∑ v ∈ Finset.univ \ D.closedIn Q, f v := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [Digraph.halfWeight, hb1, hb2, hsum_univ, hsum_cl]
  constructor <;> intro h <;> linarith


end SignInversionBridge

section DirectExports

/-- Re-export: Exact `Δ⁻ ≤ 4 ⇒ q₂ ≤ n / 2` (unbounded `Δ⁺`, digons allowed). -/
theorem deltaIn_le_four_es_qk {V : Type*} [DecidableEq V] [Fintype V]
    (D : DATG.Core.HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hdeg : ∀ v, D.inDeg v ≤ 4) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V :=
  D.deltaIn_le_four_es_qk hsf hdeg

/-- Re-export: Unconditional all-`t ≥ 3` small quasi-kernel resolution (`q_t ≤ n / 2`). -/
theorem higher_horizon_es_qk_card {V : Type*} [DecidableEq V] [Fintype V]
    (D : DATG.Core.HoleRotation.Digraph V) {t : ℕ} (ht : 3 ≤ t) (hsf : D.IsSinkFree) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧ 2 * Q.card ≤ Fintype.card V :=
  D.higher_horizon_es_qk_card ht hsf

/-- Re-export: Quadruple Universal Strong-Prime Equivalence of Erdős–Székely (delegated to
`DATG.Targets.ES.RenormalizationClosures.quadruple_universal_strong_prime_equivalence`). -/
theorem quadruple_universal_strong_prime_equivalence :
    (∀ {n : ℕ} (D : DATG.Core.Coverage.Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n) ↔
    (∀ {n : ℕ} (D : DATG.Core.Coverage.Digraph (Fin n)),
      D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe (1 / 2)) := by
  have hq := DATG.Targets.ES.RenormalizationClosures.quadruple_universal_strong_prime_equivalence
  have hiff := hq.1.trans (hq.2.1.trans hq.2.2)
  exact ⟨fun h n D hsc hp => hiff.mp (fun _ G hsf => h G hsf) n D hsc hp,
    fun h n D hsf => hiff.mpr (fun _ G hsc hp => h G hsc hp) n D hsf⟩

/-- Re-export: Full four-way universal strong-prime equivalence of Erdős–Székely. -/
theorem quadruple_universal_strong_prime_equivalence_full :
    let SF_Q2 := ∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n
    let COV_SC := ∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)),
      D.IsStronglyConnected → D.HasCovGe (1 / 2 : ℝ)
    let HS_ALL := ∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)), D.HasHalfCovGe (1 / 2 : ℝ)
    let HS_SP := ∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)),
      D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe (1 / 2 : ℝ)
    (SF_Q2 ↔ COV_SC) ∧ (COV_SC ↔ HS_ALL) ∧ (HS_ALL ↔ HS_SP) :=
  DATG.Targets.ES.RenormalizationClosures.quadruple_universal_strong_prime_equivalence

/-- Target pillar readiness sentinel for `DATG.Targets.ES`. -/
theorem es_skeleton_ready : True := trivial

end DirectExports

end DATG.Targets.ES
