/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.Bridges

/-!
# DATG.Core.DigonComplementDuality — Digon-Complement Kernel-Perfection Duality & Exact Half Bound

Sovereign Core Engine `#75` establishing exact duality between kernel-perfection in
digon-complement digraphs and induced acyclicity, together with the constructive `Δ⁻_asym ≤ 2`
exact kernel-perfect 2-partition (arbitrary unbounded digons) and the sharp minimal 4-vertex
obstruction:

1. **Digon-Complement Construction & Exact Kernel-Perfection Duality (`Section 1`):**
   - `digonComplement H` (`H̄^digon`): retains all arcs of `H` and inserts a symmetric digon
     `u ↔ v` between every non-adjacent pair of distinct vertices `u ≠ v`.
   - `digonComplement_asym_adj_iff` and `digonComplement_semicomplete`.
   - `isKernelPerfect_digonComplement_iff_isAcyclic`: for every finite oriented graph `H` and
     subset `S`, `(digonComplement H).IsKernelPerfect S ↔ H.IsAcyclic S`.
2. **Fractional Kernel-Perfect Cover Invariant `γ_KP` & Exact Reciprocal Identity (`Section 2`):**
   - `HasFracKPCover`, `gammaKP`, bridge `hrIsAcyclic_iff_covIsAcyclicSet`, and coverage transfer
     `hasCovGe_of_hasFracKPCover` / `gammaKP_le_gammaCov`.
   - `gammaKP_digonComplement_eq_inv_vecChiF`: exact reciprocal identity
     `gammaKP (digonComplement H) = 1 / (hrToCov H).vecChiF` on every nonempty oriented graph `H`.
3. **Constructive Exact Kernel-Perfect Half for All `Δ⁻_asym(D) ≤ 2` (`Section 3`):**
   - `two_dicoloring_of_asymInDeg_le_two`: degree-sum `d⁺ ≤ 1` peeling fused with `Δ ≤ 4`
     2-dicoloring (`HoleRotation.Digraph.asym_coloringOn_of_totDegOn_le`).
   - `kp_two_partition_of_asymInDeg_le_two`: constructive 2-partition `V = V₁ ⊔ V₂` into
     kernel-perfect induced subdigraphs for arbitrary unbounded digons.
   - `hasFracKPCover_half_of_asymInDeg_le_two`, `half_le_gammaKP_of_asymInDeg_le_two`, and
     `half_le_gammaCov_of_asymInDeg_le_two`.
4. **Minimal 4-Vertex Witness `D₄^diag = digonComplement dirC4` (`Section 4`):**
   - `dirC4`: directed 4-cycle (`Δ⁻ = 1`, bipartite, oriented).
   - `digonComplement_C4_no_kernel`: `digonComplement dirC4` has `Δ⁻_asym = 1` and bipartite
     asymmetric part yet admits **zero** kernels (`¬ ∃ K, (digonComplement dirC4).IsKernel K`).
   - `isKernelPerfect_of_asym_bipartite_card_le_three`: minimality certificate proving every
     digraph on `≤ 3` vertices with bipartite asymmetric part is kernel-perfect.
-/

namespace DATG.Core.DigonComplementDuality

open scoped BigOperators Classical
open DATG.Core.HoleRotation
open DATG.Core.Bridges

/-! ## Section 1: Digon-Complement & Kernel-Perfection ↔ Acyclicity Duality -/

section DigonComplement

variable {V : Type*}

/-- The digon-complement `H̄^digon` of a loopless digraph `H`: keeps all arcs of `H`, and adds
a symmetric digon `u ↔ v` between every pair of distinct vertices non-adjacent in `H`. -/
def digonComplement (H : Digraph V) : Digraph V where
  adj u v := u ≠ v ∧ (H.adj u v ∨ ¬ H.adj v u)
  loopless _ h := h.1 rfl

lemma digonComplement_adj_of_adj {H : Digraph V} {u v : V} (h : H.adj u v) :
    (digonComplement H).adj u v :=
  ⟨fun heq => H.loopless u (heq ▸ h), Or.inl h⟩

lemma digonComplement_semicomplete (H : Digraph V) {u v : V} (hne : u ≠ v) :
    (digonComplement H).adj u v ∨ (digonComplement H).adj v u := by
  by_cases hvu : H.adj v u
  · exact Or.inr ⟨hne.symm, Or.inl hvu⟩
  · exact Or.inl ⟨hne, Or.inr hvu⟩

lemma digonComplement_asym_adj_iff {H : Digraph V} (hOr : H.IsOriented) (u v : V) :
    (digonComplement H).asym.adj u v ↔ H.adj u v := by
  constructor
  · rintro ⟨⟨hne, huv | hnvu⟩, hrev⟩
    · exact huv
    · by_contra hnuv
      exact hrev ⟨hne.symm, Or.inr hnuv⟩
  · intro huv
    have hne : u ≠ v := fun h => H.loopless u (h ▸ huv)
    refine ⟨⟨hne, Or.inl huv⟩, ?_⟩
    rintro ⟨_, hvu | hnuv⟩
    · exact hOr u v huv hvu
    · exact hnuv huv

private lemma transGen_head {r : V → V → Prop} {a b : V} (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h with
  | single hab => exact Or.inl hab
  | tail _ hbc ih =>
    rcases ih with hab | ⟨c, hac, hcb⟩
    · exact Or.inr ⟨_, hab, Relation.TransGen.single hbc⟩
    · exact Or.inr ⟨c, hac, hcb.tail hbc⟩

/-- **Core Theorem — Digon-Complement Kernel-Perfection Duality
(`isKernelPerfect_digonComplement_iff_isAcyclic`):**
For every finite loopless oriented graph `H` and every vertex subset `S : Finset V`,
`S` is kernel-perfect in `digonComplement H` if and only if `S` is acyclic in `H`. -/
theorem isKernelPerfect_digonComplement_iff_isAcyclic [DecidableEq V]
    (H : Digraph V) (hOr : H.IsOriented) (S : Finset V) :
    (digonComplement H).IsKernelPerfect S ↔ H.IsAcyclic S := by
  constructor
  · intro hKP
    by_contra hnotA
    unfold Digraph.IsAcyclic at hnotA
    push Not at hnotA
    obtain ⟨v₀, hcyc⟩ := hnotA
    have hv₀S : v₀ ∈ S := by
      obtain ⟨_, hstep⟩ := Digraph.transGen_first_step hcyc
      exact hstep.1
    -- Strong component of `v₀` on the closed walk inside `S`: nonempty and sink-free in `H`!
    let U : Finset V := S.filter fun u =>
      Relation.TransGen (H.stepIn S) v₀ u ∧ Relation.TransGen (H.stepIn S) u v₀
    have hv₀U : v₀ ∈ U := Finset.mem_filter.mpr ⟨hv₀S, hcyc, hcyc⟩
    have hU_sub : U ⊆ S := Finset.filter_subset _ S
    have hU_sinkfree : ∀ u ∈ U, ∃ w ∈ U, H.adj u w := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hv0u, huv0⟩
      rcases transGen_head huv0 with hstep | ⟨w, hstep, hwv0⟩
      · exact ⟨v₀, hv₀U, hstep.2.2⟩
      · have hwS : w ∈ S := hstep.2.1
        have hv0w : Relation.TransGen (H.stepIn S) v₀ w := hv0u.tail hstep
        exact ⟨w, Finset.mem_filter.mpr ⟨hwS, hv0w, hwv0⟩, hstep.2.2⟩
    obtain ⟨K, hKU, hKind, hKabs⟩ := hKP U hU_sub
    have hKne : K.Nonempty := by
      have hv₀_abs := hKabs hv₀U
      rcases (digonComplement H).mem_closedInOn.mp hv₀_abs with ⟨_, hvK | ⟨k, hkK, _⟩⟩
      · exact ⟨v₀, hvK⟩
      · exact ⟨k, hkK⟩
    obtain ⟨u, huK⟩ := hKne
    obtain ⟨w, hwU, huw⟩ := hU_sinkfree u (hKU huK)
    have hw_abs := hKabs hwU
    rcases (digonComplement H).mem_closedInOn.mp hw_abs with ⟨_, hwK | ⟨k, hkK, hwk⟩⟩
    · exact hKind u huK w hwK (digonComplement_adj_of_adj huw)
    · have hku : k = u := by
        by_contra hne
        rcases digonComplement_semicomplete H hne with huk | hku'
        · exact hKind k hkK u huK huk
        · exact hKind u huK k hkK hku'
      rw [hku] at hwk
      rcases hwk with ⟨_, hwu | hnuw⟩
      · exact hOr u w huw hwu
      · exact hnuw huw
  · intro hA
    apply (digonComplement H).Richardson_asym_dag_kp S
    exact Digraph.isAcyclic_of_sub
      (fun u v h => (digonComplement_asym_adj_iff hOr u v).mp h) hA

end DigonComplement

/-! ## Section 2: Fractional Kernel-Perfect Cover `γ_KP` & Exact `1 / χ⃗_f` Identity -/

section FractionalKP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fractional kernel-perfect cover floor `γ_KP(D) ≥ γ`: there exists a probability distribution
`p : Finset V → ℝ` supported on kernel-perfect subsets of `D` covering every vertex with total
weight at least `γ`. -/
def HasFracKPCover (D : Digraph V) (γ : ℝ) : Prop :=
  ∃ p : Finset V → ℝ,
    (∀ S : Finset V, 0 ≤ p S) ∧
    (∑ S : Finset V, p S = 1) ∧
    (∀ S : Finset V, 0 < p S → D.IsKernelPerfect S) ∧
    (∀ v : V, γ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), p S)

/-- Fractional kernel-perfect cover invariant `γ_KP(D)` (conventionally `1` on empty digraphs). -/
noncomputable def gammaKP (D : Digraph V) : ℝ :=
  if IsEmpty V then 1 else sSup {γ : ℝ | HasFracKPCover D γ}

lemma hasFracKPCover_mono {D : Digraph V} {γ₁ γ₂ : ℝ} (h : HasFracKPCover D γ₂) (hle : γ₁ ≤ γ₂) :
    HasFracKPCover D γ₁ := by
  rcases h with ⟨p, hnn, hsum, hkp, hcov⟩
  exact ⟨p, hnn, hsum, hkp, fun v => hle.trans (hcov v)⟩

lemma hasFracKPCover_le_one [Nonempty V] {D : Digraph V} {γ : ℝ} (h : HasFracKPCover D γ) :
    γ ≤ 1 := by
  rcases h with ⟨p, hnn, hsum, _, hcov⟩
  let v₀ : V := Classical.arbitrary V
  calc γ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v₀ ∈ S), p S := hcov v₀
    _ ≤ ∑ S : Finset V, p S := Finset.sum_le_univ_sum_of_nonneg hnn
    _ = 1 := hsum

lemma hasFracKPCover_inv_card [Nonempty V] (D : Digraph V) :
    HasFracKPCover D (1 / (Fintype.card V : ℝ)) := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  let p : Finset V → ℝ := fun S =>
    if ∃ v : V, S = {v} then 1 / (Fintype.card V : ℝ) else 0
  have hS_sing : ∀ v : V, D.IsKernelPerfect {v} := fun v =>
    D.Richardson_asym_dag_kp {v} (D.asym.isAcyclic_of_isIndep (fun a ha b hb hadj => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hadj
      exact D.asym.loopless v hadj))
  refine ⟨p, fun S => by dsimp only [p]; split_ifs <;> positivity, ?_, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun S : Finset V => ∃ v : V, S = {v}) =
        Finset.univ.image (fun v : V => ({v} : Finset V)) := by
      ext S; simp [eq_comm]
    rw [show (∑ S : Finset V, p S) = ∑ S ∈ Finset.univ.filter (fun S : Finset V => ∃ v : V, S = {v}),
          (1 / (Fintype.card V : ℝ)) by
        rw [Finset.sum_filter]]
    rw [hfilt, Finset.sum_const, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
      Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
  · intro S hposS
    dsimp only [p] at hposS
    split_ifs at hposS with h
    · rcases h with ⟨v, rfl⟩
      exact hS_sing v
    · linarith
  · intro v
    have hmem : ({v} : Finset V) ∈ Finset.univ.filter (fun S : Finset V => v ∈ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self v⟩
    have hpv : p {v} = 1 / (Fintype.card V : ℝ) := by simp [p]
    calc 1 / (Fintype.card V : ℝ) = p {v} := hpv.symm
      _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), p S :=
          Finset.single_le_sum (fun S _ => by dsimp only [p]; split_ifs <;> positivity) hmem

lemma hasFracKPCover_bddAbove [Nonempty V] (D : Digraph V) :
    BddAbove {γ : ℝ | HasFracKPCover D γ} :=
  ⟨1, fun _ h => hasFracKPCover_le_one h⟩

lemma hasFracKPCover_nonempty [Nonempty V] (D : Digraph V) :
    {γ : ℝ | HasFracKPCover D γ}.Nonempty :=
  ⟨1 / (Fintype.card V : ℝ), hasFracKPCover_inv_card D⟩

lemma le_gammaKP_of_hasFracKPCover [Nonempty V] {D : Digraph V} {γ : ℝ}
    (h : HasFracKPCover D γ) : γ ≤ gammaKP D := by
  have hne : ¬ IsEmpty V := not_isEmpty_iff.mpr inferInstance
  simp only [gammaKP, hne, ↓reduceIte]
  exact le_csSup (hasFracKPCover_bddAbove D) h

omit [Fintype V] [DecidableEq V] in
/-- Exact bridge: `HoleRotation.Digraph.IsAcyclic` coincides with `Coverage.Digraph.IsAcyclicSet`
under `Bridges.hrToCov`. -/
lemma hrIsAcyclic_iff_covIsAcyclicSet (H : Digraph V) (S : Finset V) :
    (hrToCov H).IsAcyclicSet S ↔ H.IsAcyclic S := by
  constructor
  · intro hA v htr
    have hvS : v ∈ S := (Digraph.transGen_first_step htr).choose_spec.1
    exact hA v hvS htr
  · intro hA v _ htr
    exact hA v htr

/-- Exact bridge: `HoleRotation.Digraph.IsKernelPerfect` coincides with `Coverage.Digraph.IsKP`
under `Bridges.hrToCov`. -/
lemma hrIsKernelPerfect_iff_covIsKP (D : Digraph V) (T : Finset V) :
    (hrToCov D).IsKP T ↔ D.IsKernelPerfect T := by
  have hkern : ∀ U K : Finset V, (hrToCov D).IsKernelOn U K ↔ D.IsKernelOn U K := by
    intro U K
    constructor
    · rintro ⟨hKU, hKind, hKcov⟩
      refine ⟨hKU, hKind, fun u hu => ?_⟩
      rcases (hrToCov D).mem_closedIn.mp (hKcov hu) with huK | ⟨k, hkK, huk⟩
      · exact D.mem_closedInOn.mpr ⟨hu, Or.inl huK⟩
      · exact D.mem_closedInOn.mpr ⟨hu, Or.inr ⟨k, hkK, huk⟩⟩
    · rintro ⟨hKU, hKind, hKcov⟩
      refine ⟨hKU, hKind, fun u hu => ?_⟩
      rcases D.mem_closedInOn.mp (hKcov hu) with ⟨_, huK | ⟨k, hkK, huk⟩⟩
      · exact (hrToCov D).mem_closedIn.mpr (Or.inl huK)
      · exact (hrToCov D).mem_closedIn.mpr (Or.inr ⟨k, hkK, huk⟩)
  constructor
  · intro h U hU; obtain ⟨K, hK⟩ := h U hU; exact ⟨K, (hkern U K).mp hK⟩
  · intro h U hU; obtain ⟨K, hK⟩ := h U hU; exact ⟨K, (hkern U K).mpr hK⟩

/-- **Exact Reciprocal Identity (`gammaKP_digonComplement_eq_inv_vecChiF`):**
For every finite nonempty oriented graph `H`, the fractional kernel-perfect cover invariant of
`digonComplement H` equals the exact reciprocal of the fractional dichromatic number of `H`:
`gammaKP (digonComplement H) = 1 / (hrToCov H).vecChiF`. -/
theorem gammaKP_digonComplement_eq_inv_vecChiF [Nonempty V]
    (H : Digraph V) (hOr : H.IsOriented) :
    gammaKP (digonComplement H) = 1 / (hrToCov H).vecChiF := by
  have hne : ¬ IsEmpty V := not_isEmpty_iff.mpr inferInstance
  have hχ_pos : 0 < (hrToCov H).vecChiF := (hrToCov H).vecChiF_pos
  simp only [gammaKP, hne, ↓reduceIte]
  apply le_antisymm
  · refine csSup_le (hasFracKPCover_nonempty (digonComplement H)) ?_
    intro γ hγ
    by_cases hγ_pos : 0 < γ
    · rcases hγ with ⟨p, hp_nn, hp_sum, hp_kp, hp_cov⟩
      have hfrac : (hrToCov H).HasFracAcyclicCover (1 / γ) := by
        refine ⟨fun S => p S / γ, fun S => div_nonneg (hp_nn S) hγ_pos.le, ?_, ?_, ?_⟩
        · intro S hpos
          have hpS : 0 < p S := (div_pos_iff_of_pos_right hγ_pos).mp hpos
          exact (hrIsAcyclic_iff_covIsAcyclicSet H S).mpr
            ((isKernelPerfect_digonComplement_iff_isAcyclic H hOr S).mp (hp_kp S hpS))
        · rw [← Finset.sum_div, hp_sum]
        · intro v
          rw [← Finset.sum_div, one_le_div hγ_pos]
          exact hp_cov v
      have hle : (hrToCov H).vecChiF ≤ 1 / γ :=
        ((hrToCov H).hasFracAcyclicCover_iff_vecChiF_le (1 / γ)).mp hfrac
      rw [le_div_iff₀ hχ_pos]
      have hle' := (le_div_iff₀ hγ_pos).mp hle
      linarith
    · have hγ_le : γ ≤ 0 := le_of_not_gt hγ_pos
      have hinv_pos : 0 < 1 / (hrToCov H).vecChiF := one_div_pos.mpr hχ_pos
      linarith
  · obtain ⟨z, hz_nn, _, hz_ac, hz_sum, hz_cov⟩ :=
      (hrToCov H).exists_optimal_weightedFracAcyclicCover (p := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    have hsum_eq : ∑ S : Finset V, z S = (hrToCov H).vecChiF := hz_sum
    have hkp_cov : HasFracKPCover (digonComplement H) (1 / (hrToCov H).vecChiF) := by
      refine ⟨fun S => z S / (hrToCov H).vecChiF,
        fun S => div_nonneg (hz_nn S) hχ_pos.le,
        by rw [← Finset.sum_div, hsum_eq, div_self hχ_pos.ne'], ?_, ?_⟩
      · intro S hpos
        have hzS : 0 < z S := (div_pos_iff_of_pos_right hχ_pos).mp hpos
        exact (isKernelPerfect_digonComplement_iff_isAcyclic H hOr S).mpr
          ((hrIsAcyclic_iff_covIsAcyclicSet H S).mp (hz_ac S hzS))
      · intro v
        rw [← Finset.sum_div, div_le_div_iff_of_pos_right hχ_pos]
        exact hz_cov v
    exact le_csSup (hasFracKPCover_bddAbove (digonComplement H)) hkp_cov

/-- **Coverage Transfer from Fractional Kernel-Perfect Cover:**
If `HasFracKPCover D γ`, then `(hrToCov D).HasCovGe γ` (via the Target Lemma). -/
theorem hasCovGe_of_hasFracKPCover (D : Digraph V) {γ : ℝ} (h : HasFracKPCover D γ) :
    (hrToCov D).HasCovGe γ := by
  rcases h with ⟨p, hp_nn, hp_sum, hp_kp, hp_cov⟩
  intro f hf
  let qks : Finset (Finset V) := Finset.univ.filter (hrToCov D).IsQuasiKernel
  obtain ⟨Q₀, hQ₀⟩ := (hrToCov D).chvatal_lovasz_exists_qk
  obtain ⟨Qmax, hQmax_mem, hQmax⟩ :=
    qks.exists_max_image (fun Q => ∑ v ∈ (hrToCov D).closedIn Q, f v)
      ⟨Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀⟩⟩
  have hQmax_qk : (hrToCov D).IsQuasiKernel Qmax := (Finset.mem_filter.1 hQmax_mem).2
  refine ⟨Qmax, hQmax_qk, ?_⟩
  have hsum_le : γ * ∑ v : V, f v ≤ ∑ S : Finset V, p S * (∑ v ∈ S, f v) := by
    calc γ * ∑ v : V, f v
        = ∑ v : V, f v * γ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ v : V, f v * (∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), p S) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hp_cov v) (hf v)
      _ = ∑ v : V, ∑ S : Finset V, if v ∈ S then p S * f v else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      _ = ∑ S : Finset V, ∑ v : V, if v ∈ S then p S * f v else 0 := Finset.sum_comm
      _ = ∑ S : Finset V, p S * (∑ v ∈ S, f v) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hterm : ∀ S : Finset V, p S * (∑ v ∈ S, f v) ≤ p S * (∑ v ∈ (hrToCov D).closedIn Qmax, f v) := by
    intro S
    by_cases hpos : 0 < p S
    · have hKP : (hrToCov D).IsKP S := (hrIsKernelPerfect_iff_covIsKP D S).mpr (hp_kp S hpos)
      obtain ⟨Q, hQ, hSQ, _⟩ := (hrToCov D).target_lemma hKP
      have h1 : ∑ v ∈ S, f v ≤ ∑ v ∈ (hrToCov D).closedIn Q, f v :=
        Finset.sum_le_sum_of_subset_of_nonneg hSQ fun v _ _ => hf v
      have h2 : ∑ v ∈ (hrToCov D).closedIn Q, f v ≤ ∑ v ∈ (hrToCov D).closedIn Qmax, f v :=
        hQmax Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩)
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hpos.le
    · have hp0 : p S = 0 := le_antisymm (le_of_not_gt hpos) (hp_nn S)
      simp [hp0]
  calc γ * ∑ v : V, f v
      ≤ ∑ S : Finset V, p S * (∑ v ∈ S, f v) := hsum_le
    _ ≤ ∑ S : Finset V, p S * (∑ v ∈ (hrToCov D).closedIn Qmax, f v) := Finset.sum_le_sum fun S _ => hterm S
    _ = (∑ S : Finset V, p S) * (∑ v ∈ (hrToCov D).closedIn Qmax, f v) := (Finset.sum_mul _ _ _).symm
    _ = ∑ v ∈ (hrToCov D).closedIn Qmax, f v := by rw [hp_sum, one_mul]

/-- Universal lower bound `γ_KP(D) ≤ γ_cov(D)` on every finite loopless digraph. -/
theorem gammaKP_le_gammaCov [Nonempty V] (D : Digraph V) :
    gammaKP D ≤ (hrToCov D).gammaCov := by
  have hne : ¬ IsEmpty V := not_isEmpty_iff.mpr inferInstance
  simp only [gammaKP, hne, ↓reduceIte]
  refine csSup_le (hasFracKPCover_nonempty D) fun γ hγ => ?_
  exact ((hrToCov D).hasCovGe_iff_le_gammaCov γ).mp (hasCovGe_of_hasFracKPCover D hγ)

end FractionalKP

/-! ## Section 3: Constructive Exact Kernel-Perfect Half for All `Δ⁻_asym(D) ≤ 2` (Unbounded Digons) -/

section AsymInDegTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Constructive 2-Dicoloring for `Δ⁻_asym(D) ≤ 2` via Degree-Sum Peeling + `Δ ≤ 4` Coloring:**
Every finite loopless digraph `D` (with arbitrary unbounded digons) satisfying `Δ⁻(D.asym) ≤ 2`
admits an acyclic 2-coloring of `D.asym`. -/
theorem two_dicoloring_of_asymInDeg_le_two (D : Digraph V)
    (hΔ : ∀ v : V, D.asym.inDeg v ≤ 2) :
    ∃ c : V → Fin 2, D.asym.IsAcyclicColoring 2 c := by
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      (∀ v ∈ S, D.asym.inDegOn S v ≤ 2) →
      ∃ c : V → Fin 2, D.asym.IsAcyclicColoringOn S 2 c by
    exact hS (Fintype.card V) Finset.univ Finset.card_univ (fun v _ => hΔ v)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hIn
    by_cases hpeel : ∃ v ∈ S, D.asym.outDegOn S v ≤ 1
    · -- Peeling step: delete `v` with `d⁺_S(v) ≤ 1`, recursively 2-dicolor `S \ {v}`,
      -- and insert `v` into a color class containing zero out-neighbors of `v`!
      obtain ⟨v, hvS, hvOut⟩ := hpeel
      let S' : Finset V := S.erase v
      have hS'_lt : S'.card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hvS
      have hIn' : ∀ u ∈ S', D.asym.inDegOn S' u ≤ 2 := fun u hu =>
        (D.asym.inDegOn_mono (Finset.erase_subset v S) u).trans (hIn u (Finset.mem_of_mem_erase hu))
      obtain ⟨c', hc'⟩ := ih S'.card hS'_lt S' rfl hIn'
      let used : Finset (Fin 2) := (D.asym.outNbrsOn S' v).image c'
      have hused_lt : used.card < (Finset.univ : Finset (Fin 2)).card := by
        have h1 : used.card ≤ (D.asym.outNbrsOn S' v).card := Finset.card_image_le
        have h2 : (D.asym.outNbrsOn S' v).card ≤ D.asym.outDegOn S v :=
          D.asym.outDegOn_mono (Finset.erase_subset v S) v
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let c : V → Fin 2 := Function.update c' v col
      refine ⟨c, fun i => ?_⟩
      by_cases hi : i = col
      · subst hi
        have heq : S.filter (fun u => c u = i) = insert v (S'.filter fun u => c' u = i) := by
          ext u
          simp only [c, S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases huv : u = v
          · subst huv; simp [hvS]
          · simp [huv, Function.update_of_ne]
        rw [heq]
        have hA := D.asym.isAcyclic_insert_of_no_out (hc' i) fun u hu hadj => by
          rcases Finset.mem_filter.mp hu with ⟨huS', hcu⟩
          apply hcol_not
          exact Finset.mem_image.mpr ⟨u, D.asym.mem_outNbrsOn.mpr ⟨huS', hadj⟩, hcu⟩
        convert hA
      · have heq : S.filter (fun u => c u = i) = S'.filter (fun u => c' u = i) := by
          ext u
          simp only [c, S', Finset.mem_filter, Finset.mem_erase]
          by_cases huv : u = v
          · subst huv; simp [Ne.symm hi]
          · simp [huv, Function.update_of_ne]
        rw [heq]
        exact hc' i
    · -- Degree-sum saturation: `∀ v ∈ S, d⁺_S(v) ≥ 2` and `∑ d⁺ = ∑ d⁻ ≤ 2|S|` forces
      -- `d⁺_S(v) = 2` for every `v ∈ S`, hence `totDegOn S v ≤ 4`, closed by `Δ ≤ 4` 2-dicoloring!
      push Not at hpeel
      have hge2 : ∀ v ∈ S, 2 ≤ D.asym.outDegOn S v := fun v hv => hpeel v hv
      have hsum_le : ∑ v ∈ S, D.asym.outDegOn S v ≤ ∑ _v ∈ S, 2 := by
        rw [D.asym.sum_outDegOn_eq_sum_inDegOn S]
        exact Finset.sum_le_sum fun v hv => hIn v hv
      have hout_eq2 : ∀ v ∈ S, D.asym.outDegOn S v = 2 := by
        intro v hv
        by_contra hne
        have hgt : 2 < D.asym.outDegOn S v := lt_of_le_of_ne (hge2 v hv) (Ne.symm hne)
        have hsum_lt : ∑ _u ∈ S, 2 < ∑ u ∈ S, D.asym.outDegOn S u :=
          Finset.sum_lt_sum (fun u hu => hge2 u hu) ⟨v, hv, hgt⟩
        omega
      have htot4 : ∀ v ∈ S, D.asym.totDegOn S v ≤ 2 * 2 := by
        intro v hv
        rw [D.asym.totDegOn_eq_add_of_oriented D.asym_isOriented S v, hout_eq2 v hv]
        have := hIn v hv
        omega
      exact D.asym_coloringOn_of_totDegOn_le S 2 (by decide) htot4

/-- **Constructive Kernel-Perfect 2-Partition for All `Δ⁻_asym(D) ≤ 2` (Unbounded Digons):**
Every finite loopless digraph `D` with `Δ⁻(D.asym) ≤ 2` (and arbitrary unbounded digons!)
partitions into two disjoint kernel-perfect induced subdigraphs `V₁ ⊔ V₂ = Finset.univ`. -/
theorem kp_two_partition_of_asymInDeg_le_two (D : Digraph V)
    (hΔ : ∀ v : V, D.asym.inDeg v ≤ 2) :
    ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
      D.IsKernelPerfect V₁ ∧ D.IsKernelPerfect V₂ := by
  obtain ⟨c, hc⟩ := two_dicoloring_of_asymInDeg_le_two D hΔ
  let V₁ : Finset V := Finset.univ.filter fun v => c v = 0
  let V₂ : Finset V := Finset.univ.filter fun v => c v = 1
  refine ⟨V₁, V₂, ?_, ?_, D.Richardson_asym_dag_kp V₁ (hc 0), D.Richardson_asym_dag_kp V₂ (hc 1)⟩
  · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  · ext v
    simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize c v = x; fin_cases x <;> simp

/-- **Exact Fractional Kernel-Perfect Half (`HasFracKPCover D (1 / 2)`) for `Δ⁻_asym(D) ≤ 2`:**
Every finite loopless digraph `D` (arbitrary unbounded digons) with `Δ⁻(D.asym) ≤ 2` admits a
fractional kernel-perfect cover of floor `1 / 2`. -/
theorem hasFracKPCover_half_of_asymInDeg_le_two (D : Digraph V)
    (hΔ : ∀ v : V, D.asym.inDeg v ≤ 2) :
    HasFracKPCover D (1 / 2 : ℝ) := by
  obtain ⟨V₁, V₂, _, hunion, hkp1, hkp2⟩ := kp_two_partition_of_asymInDeg_le_two D hΔ
  let p : Finset V → ℝ := fun S =>
    (if S = V₁ then (1 / 2 : ℝ) else 0) + (if S = V₂ then (1 / 2 : ℝ) else 0)
  refine ⟨p, fun S => by dsimp only [p]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · simp only [p, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  · intro S hpos
    dsimp only [p] at hpos
    by_cases h1 : S = V₁
    · rwa [h1]
    · by_cases h2 : S = V₂
      · rwa [h2]
      · simp [h1, h2] at hpos
  · intro v
    have hv : v ∈ V₁ ∪ V₂ := hunion ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · have hmem : V₁ ∈ Finset.univ.filter (fun S : Finset V => v ∈ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩
      have hge : (1 / 2 : ℝ) ≤ p V₁ := by
        simp only [p, ite_true]; split_ifs <;> norm_num
      exact hge.trans (Finset.single_le_sum (fun S _ => by dsimp only [p]; split_ifs <;> norm_num) hmem)
    · have hmem : V₂ ∈ Finset.univ.filter (fun S : Finset V => v ∈ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩
      have hge : (1 / 2 : ℝ) ≤ p V₂ := by
        simp only [p, ite_true]; split_ifs <;> norm_num
      exact hge.trans (Finset.single_le_sum (fun S _ => by dsimp only [p]; split_ifs <;> norm_num) hmem)

/-- **`1 / 2 ≤ gammaKP D` for ALL `Δ⁻_asym(D) ≤ 2` (Unbounded Digons):** -/
theorem half_le_gammaKP_of_asymInDeg_le_two [Nonempty V] (D : Digraph V)
    (hΔ : ∀ v : V, D.asym.inDeg v ≤ 2) :
    (1 / 2 : ℝ) ≤ gammaKP D :=
  le_gammaKP_of_hasFracKPCover (hasFracKPCover_half_of_asymInDeg_le_two D hΔ)

/-- **`1 / 2 ≤ γ_cov(D)` for ALL `Δ⁻_asym(D) ≤ 2` (Unbounded Digons):** -/
theorem half_le_gammaCov_of_asymInDeg_le_two [Nonempty V] (D : Digraph V)
    (hΔ : ∀ v : V, D.asym.inDeg v ≤ 2) :
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov :=
  (half_le_gammaKP_of_asymInDeg_le_two D hΔ).trans (gammaKP_le_gammaCov D)

end AsymInDegTwo

/-! ## Section 4: Minimal 4-Vertex Witness `D₄^diag = digonComplement dirC4` -/

section MinimalCounterexample

/-- The directed 4-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
def dirC4 : Digraph (Fin 4) where
  adj i j := j = i + 1
  loopless i h := by fin_cases i <;> simp at h

lemma dirC4_isOriented : dirC4.IsOriented := by
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;> simp [dirC4] at h1 h2

lemma dirC4_inDeg_eq_one (v : Fin 4) : dirC4.inDeg v = 1 := by
  have hfilt : dirC4.inNbrs v = {v - 1} := by
    ext u
    rw [Digraph.inNbrs, Digraph.mem_inNbrsOn, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, dirC4]
    fin_cases v <;> fin_cases u <;> decide
  change (dirC4.inNbrs v).card = 1
  rw [hfilt, Finset.card_singleton]

lemma dirC4_isBipartite :
    ∃ col : Fin 4 → Bool, ∀ u v : Fin 4, dirC4.adj u v → col u ≠ col v := by
  refine ⟨fun i => decide (i.1 % 2 = 0), fun u v huv => ?_⟩
  fin_cases u <;> fin_cases v <;> simp [dirC4] at huv ⊢

lemma digonComplement_dirC4_asym_inDeg (v : Fin 4) :
    (digonComplement dirC4).asym.inDeg v = 1 := by
  have hfilt : (digonComplement dirC4).asym.inNbrs v = dirC4.inNbrs v := by
    ext u
    simp only [Digraph.inNbrs, Digraph.inNbrsOn, Finset.mem_filter, Finset.mem_univ, true_and]
    exact digonComplement_asym_adj_iff dirC4_isOriented u v
  change ((digonComplement dirC4).asym.inNbrs v).card = 1
  rw [hfilt]
  exact dirC4_inDeg_eq_one v

/-- **Minimal 4-Vertex Obstruction (`digonComplement_C4_no_kernel`):**
`D₄^diag = digonComplement dirC4` has `Δ⁻_asym = 1` and bipartite asymmetric part `dirC4`,
yet admits **zero** kernels! (Refuting the conjecture that bipartite `D.asym` + arbitrary
digons implies kernel-perfection.) -/
theorem digonComplement_C4_no_kernel :
    ¬ ∃ K : Finset (Fin 4), (digonComplement dirC4).IsKernel K := by
  rintro ⟨K, _, hKind, hKabs⟩
  have hKne : K.Nonempty := by
    have h0 := hKabs (Finset.mem_univ (0 : Fin 4))
    rcases (digonComplement dirC4).mem_closedInOn.mp h0 with ⟨_, h0K | ⟨k, hkK, _⟩⟩
    · exact ⟨0, h0K⟩
    · exact ⟨k, hkK⟩
  obtain ⟨u, huK⟩ := hKne
  let w : Fin 4 := u + 1
  have huw : dirC4.adj u w := rfl
  have hw_abs := hKabs (Finset.mem_univ w)
  rcases (digonComplement dirC4).mem_closedInOn.mp hw_abs with ⟨_, hwK | ⟨k, hkK, hwk⟩⟩
  · exact hKind u huK w hwK (digonComplement_adj_of_adj huw)
  · have hku : k = u := by
      by_contra hne
      rcases digonComplement_semicomplete dirC4 hne with huk | hku'
      · exact hKind k hkK u huK huk
      · exact hKind u huK k hkK hku'
    rw [hku] at hwk
    rcases hwk with ⟨_, hwu | hnuw⟩
    · exact dirC4_isOriented u w huw hwu
    · exact hnuw huw

/-- Corollary: `digonComplement dirC4` is not kernel-perfect. -/
theorem digonComplement_C4_not_isKernelPerfect :
    ¬ (digonComplement dirC4).IsKernelPerfect Finset.univ := by
  intro hKP
  obtain ⟨K, hK⟩ := hKP Finset.univ (Finset.Subset.refl _)
  exact digonComplement_C4_no_kernel ⟨K, hK⟩

/-- **Sharp Minimality at 4 Vertices:**
Every finite loopless digraph `D` on at most `3` vertices whose asymmetric part `D.asym` is
bipartite has an acyclic asymmetric part and is therefore **kernel-perfect** (even with arbitrary
digons!). Thus `4` vertices is the exact minimum order of a counterexample. -/
theorem isKernelPerfect_of_asym_bipartite_card_le_three
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hcard : Fintype.card V ≤ 3)
    (hbip : ∃ col : V → Bool, ∀ u v : V, D.asym.adj u v → col u ≠ col v) :
    D.IsKernelPerfect Finset.univ := by
  obtain ⟨col, hcol⟩ := hbip
  apply D.Richardson_asym_dag_kp Finset.univ
  intro v hcyc
  -- Any closed walk in a bipartite oriented graph has length ≥ 4 and visits ≥ 4 vertices
  -- (or shorter walk contradicts bipartite parity / no digons).
  have hwalk : ∀ (k : ℕ) (f : ℕ → V), 0 < k → f k = f 0 →
      (∀ i < k, D.asym.adj (f i) (f (i + 1))) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro f hk hfk hstep
      have hpar : ∀ m ≤ k, col (f m) = if m % 2 = 0 then col (f 0) else !col (f 0) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          have hprev := ihm (by omega)
          have hne := hcol (f m) (f (m + 1)) (hstep m (by omega))
          cases hc0 : col (f 0) <;> cases hcm : col (f m) <;> cases hcm1 : col (f (m + 1)) <;>
            simp [hc0, hcm, hcm1] at hprev hne ⊢ <;> omega
      have hkeven : k % 2 = 0 := by
        have hkpar := hpar k le_rfl
        rw [hfk] at hkpar
        by_contra hodd
        simp [hodd] at hkpar
      have hk_ne_2 : k ≠ 2 := by
        intro hk2
        have h01 := hstep 0 (by omega)
        have h12 := hstep 1 (by omega)
        rw [show (1 + 1 : ℕ) = k by omega, hfk] at h12
        exact D.asym_isOriented (f 0) (f 1) h01 h12
      have hk4 : 4 ≤ k := by omega
      -- Among `f 0, f 1, f 2, f 3`, since `|V| ≤ 3`, two vertices must coincide!
      have hdup : ∃ i j : Fin 4, i < j ∧ f i.1 = f j.1 := by
        by_contra hnodup
        push Not at hnodup
        have hinj : Function.Injective (fun i : Fin 4 => f i.1) := by
          intro i j heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hnodup i j hlt heq
          · exact hnodup j i hgt heq.symm
        have hle := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at hle
        omega
      obtain ⟨i, j, hij, heq⟩ := hdup
      have hdiff_pos : 0 < j.1 - i.1 := by omega
      have hdiff_lt : j.1 - i.1 < k := by omega
      exact ih (j.1 - i.1) hdiff_lt (fun t => f (i.1 + t)) hdiff_pos
        (by rw [show i.1 + (j.1 - i.1) = j.1 by omega, Nat.add_zero]; exact heq.symm)
        (fun t ht => by
          simpa [Nat.add_assoc] using hstep (i.1 + t) (by omega))
  obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := (Digraph.transGen_iff_exists_walk).mp hcyc
  exact hwalk k f hk (hfk.trans hf0.symm) (fun i hi => (hstep i hi).2.2)

end MinimalCounterexample

end DATG.Core.DigonComplementDuality
