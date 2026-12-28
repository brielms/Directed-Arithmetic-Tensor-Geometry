/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CutFlow
import DATG.Core.TotalUnimodularity
import DATG.Core.LucchesiYounger

/-!
# DATG.Targets.Woodall — Woodall's Dicut–Dijoin Packing Conjecture Target Pillar

Target pillar instantiating `DATG.Core.CutFlow` and `DATG.Core.TotalUnimodularity` for
Woodall's Conjecture (`ν_dj(D, w) = τ_dc(D, w)`):

1. `stSeriesParallel_woodall` — Exact weighted Woodall for ALL `st`-series–parallel multigraphs.
2. `woodall_k2_via_robbins` & `woodall_k2_eq` — Unconditional Woodall `k = 2` via Robbins's theorem.
3. `woodall_of_min_rho_le_one`, `woodall_of_rho_zero`, `woodall_of_nonDivCount_le_three`,
   `woodall_biregular_bipartite`, & `woodall_k_regular_bipartite` — Modular-peeling closures.
4. `star_dominated_bipartite_woodall` — Gupta cover-index bipartite closure.
5. `single_source_woodall` & `single_sink_woodall` — Edmonds arborescence `r = 1` closures.
6. `woodall_crossFree_dicut_minimax` — Cross-free dicut exact integral minimax from `TotalUnimodularity`.
-/

namespace DATG.Targets.Woodall

open DATG.Core.CutFlow
open scoped BigOperators

section SeriesParallelWoodall

/-- Woodall equality and `st`-structure predicate on an `STModel`. -/
def STModel.SatisfiesWoodall (M : STModel) : Prop :=
  letI := M.instFintypeV; letI := M.instDecEqV
  letI := M.instFintypeA; letI := M.instDecEqA
  IsSTDigraph M.D M.s M.t ∧ nuDJ M.D M.w = tauDC M.D M.w

/-- **Neon #6 Theorem 1.2(2) — Exact Woodall Closure for ALL `st`-Series–Parallel Multigraphs:**
Every capacitated two-terminal `st`-series–parallel multigraph satisfies `ν_dj = τ_dc`. -/
theorem stSeriesParallel_woodall (T : STSeriesParallel) : STModel.SatisfiesWoodall T.eval := by
  induction T with
  | arc c =>
    dsimp only [STSeriesParallel.eval, STModel.SatisfiesWoodall]
    have ⟨ht, hn⟩ := singleArcDigraph_tau_nu c
    exact ⟨singleArcDigraph_isST, hn.trans ht.symm⟩
  | series T₁ T₂ ih₁ ih₂ =>
    change (let M₁ := T₁.eval; let M₂ := T₂.eval;
      letI := M₁.instFintypeV; letI := M₁.instDecEqV
      letI := M₁.instFintypeA; letI := M₁.instDecEqA
      letI := M₂.instFintypeV; letI := M₂.instDecEqV
      letI := M₂.instFintypeA; letI := M₂.instDecEqA
      IsSTDigraph (seriesDigraph M₁.D M₂.D M₁.t M₂.s) (Sum.inl M₁.s)
        (wedgeInr M₁.t M₂.s M₂.t) ∧
      nuDJ (seriesDigraph M₁.D M₂.D M₁.t M₂.s) (Sum.elim M₁.w M₂.w) =
        tauDC (seriesDigraph M₁.D M₂.D M₁.t M₂.s) (Sum.elim M₁.w M₂.w))
    intro M₁ M₂
    let _ := M₁.instFintypeV; let _ := M₁.instDecEqV
    let _ := M₁.instFintypeA; let _ := M₁.instDecEqA
    let _ := M₂.instFintypeV; let _ := M₂.instDecEqV
    let _ := M₂.instFintypeA; let _ := M₂.instDecEqA
    rcases ih₁ with ⟨hST₁, hW₁⟩
    rcases ih₂ with ⟨hST₂, hW₂⟩
    have hST := seriesDigraph_isST hST₁ hST₂
    have ⟨_, htau, hnu⟩ := wedge_min_laws M₁.D M₁.w M₁.t M₂.D M₂.w M₂.s hST₁.2.1 hST₂.2.1
    exact ⟨hST, by rw [hnu, htau, hW₁, hW₂]⟩
  | parallel T₁ T₂ ih₁ ih₂ =>
    change (let M₁ := T₁.eval; let M₂ := T₂.eval;
      letI := M₁.instFintypeV; letI := M₁.instDecEqV
      letI := M₁.instFintypeA; letI := M₁.instDecEqA
      letI := M₂.instFintypeV; letI := M₂.instDecEqV
      letI := M₂.instFintypeA; letI := M₂.instDecEqA
      IsSTDigraph (parallelDigraph M₁.D M₁.s M₁.t M₁.hst M₂.D M₂.s M₂.t M₂.hst)
        (Sum.inl M₁.s) (Sum.inl M₁.t) ∧
      nuDJ (parallelDigraph M₁.D M₁.s M₁.t M₁.hst M₂.D M₂.s M₂.t M₂.hst) (Sum.elim M₁.w M₂.w) =
        tauDC (parallelDigraph M₁.D M₁.s M₁.t M₁.hst M₂.D M₂.s M₂.t M₂.hst) (Sum.elim M₁.w M₂.w))
    intro M₁ M₂
    let _ := M₁.instFintypeV; let _ := M₁.instDecEqV
    let _ := M₁.instFintypeA; let _ := M₁.instDecEqA
    let _ := M₂.instFintypeV; let _ := M₂.instDecEqV
    let _ := M₂.instFintypeA; let _ := M₂.instDecEqA
    rcases ih₁ with ⟨hST₁, hW₁⟩
    rcases ih₂ with ⟨hST₂, hW₂⟩
    have ⟨hST, htau, hnu⟩ := parallel_add_laws M₁.D M₁.w M₁.s M₁.t M₂.D M₂.w M₂.s M₂.t hST₁ hST₂
    exact ⟨hST, by rw [hnu, htau, hW₁, hW₂]⟩


end SeriesParallelWoodall

section RobbinsWoodall

/-- **Woodall's `k = 2` Theorem (Unconditional via Robbins's Strong Orientation):**
Every unweighted digraph with minimum dicut size `≥ 2` packs at least `2` disjoint dijoins. -/
theorem woodall_k2_via_robbins {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} (hD : HasDicut D) (htau : 2 ≤ tauDC D (fun _ => 1)) :
    2 ≤ nuDJ D (fun _ => 1) := by
  have h2ec := twoEdgeConnected_of_tauDC_ge_two htau
  rcases robbins_strong_orientation (Fintype.card V) D rfl h2ec with ⟨ori, hori⟩
  exact (le_nuDJ_iff hD).mpr (strongOrientation_implies_two_dijoins hori)

/-- Exact Woodall equality at `τ_dc = 2`. -/
theorem woodall_k2_eq {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} (hD : HasDicut D) (htau : tauDC D (fun _ => 1) = 2) :
    nuDJ D (fun _ => 1) = 2 :=
  le_antisymm (htau ▸ weak_duality (fun _ => 1) hD) (woodall_k2_via_robbins hD htau.ge)


end RobbinsWoodall

section ModularPeelingWoodall

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- **Neon #6 Theorem 2.3(2) — Reversal-Symmetric `min(ρ, ρ^rev) ≤ 1` Weighted Closure.** -/
theorem woodall_of_min_rho_le_one {D : MultiDigraph V A} {w : A → ℕ} {k : ℕ}
    (hD : HasDicut D) (hk : 1 ≤ k) (htau : k ≤ tauDC D w)
    (hrho : min (rho k D w) (rho k D.rev w) ≤ 1) :
    k ≤ nuDJ D w := by
  rcases le_total (rho k D w) (rho k D.rev w) with hle | hle
  · rw [min_eq_left hle] at hrho
    exact (le_nuDJ_iff hD).mpr
      (dijoin_packing_of_rho_le_one D k w hk (fun U hU => le_trans htau (tauDC_le hU)) hrho)
  · rw [min_eq_right hle] at hrho
    rw [← nuDJ_rev D w, le_nuDJ_iff ((hasDicut_rev_iff D).mpr hD)]
    have htau_rev : k ≤ tauDC D.rev w := (tauDC_rev D w).symm ▸ htau
    exact dijoin_packing_of_rho_le_one D.rev k w hk
      (fun U hU => le_trans htau_rev (tauDC_le hU)) hrho

/-- **Zero-Remainder Equitable Packing (`ρ = 0`):**
If every vertex divergence is divisible by `k ≤ τ_dc(D, w)`, then `k ≤ ν_dj(D, w)`. -/
theorem woodall_of_rho_zero {D : MultiDigraph V A} {w : A → ℕ} {k : ℕ}
    (hD : HasDicut D) (hk : 1 ≤ k) (htau : k ≤ tauDC D w) (hrho : rho k D w = 0) :
    k ≤ nuDJ D w :=
  woodall_of_min_rho_le_one hD hk htau (by omega)

/-- **Neon #6 Theorem 2.3(3a) — `N_{≠0} ≤ 3` Weighted Woodall Closure:**
If at most `3` vertices have divergence non-divisible by `k ≤ τ_dc(D, w)`, then `k ≤ ν_dj(D, w)`. -/
theorem woodall_of_nonDivCount_le_three {D : MultiDigraph V A} {w : A → ℕ} {k : ℕ}
    (hD : HasDicut D) (hk : 1 ≤ k) (htau : k ≤ tauDC D w) (hN : nonDivCount k D w ≤ 3) :
    k ≤ nuDJ D w := by
  have hmin := min_rho_le_half_nonDivCount hk D w
  exact woodall_of_min_rho_le_one hD hk htau (by omega)

/-- **Neon #6 Theorem 2.3(3b) — `(k, m*k)`-Biregular (and `k`-Regular) Bipartite Closure:**
Every weakly connected bipartite source–sink multigraph where every source has outdegree `k ≥ 1`
and every sink has indegree `m * k` satisfies exact Woodall equality `ν_dj = τ_dc = k`. -/
theorem woodall_biregular_bipartite {S T : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype T] [DecidableEq T] [Nonempty T]
    {D : MultiDigraph (S ⊕ T) A} (hB : IsBipartiteSourceSink D) (hW : WeaklyConnected D)
    {k m : ℕ} (hk : 1 ≤ k)
    (hdegS : ∀ s : S, (outArcs D {Sum.inl s}).card = k)
    (hdegT : ∀ t : T, (inArcs D {Sum.inr t}).card = m * k) :
    tauDC D (fun _ => 1) = k ∧ nuDJ D (fun _ => 1) = k := by
  have hS_in0 : ∀ s : S, inArcs D {Sum.inl s} = ∅ := by
    intro s; rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rcases hB a with ⟨_, ⟨t, ht⟩⟩
    rw [mem_inArcs, ht, Finset.mem_singleton] at ha
    simp at ha
  have hT_out0 : ∀ t : T, outArcs D {Sum.inr t} = ∅ := by
    intro t; rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rcases hB a with ⟨⟨s, hs⟩, _⟩
    rw [mem_outArcs, hs, Finset.mem_singleton] at ha
    simp at ha
  have hdiv_zero : ∀ v : S ⊕ T, capDiv D (fun _ => 1) v % (k : ℤ) = 0 := by
    intro v
    rcases v with s | t
    · have h : capDiv D (fun _ => 1) (Sum.inl s) = (k : ℤ) := by
        simp [capDiv, div, hS_in0 s, hdegS s]
      simp [h]
    · have h : capDiv D (fun _ => 1) (Sum.inr t) = -((m * k : ℕ) : ℤ) := by
        simp [capDiv, div, hT_out0 t, hdegT t]
      rw [h]
      push_cast
      exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr (dvd_mul_left _ _))
  have hrho0 : rho k D (fun _ => 1) = 0 := by
    have hrem0 : remSum k D (fun _ => 1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hdiv_zero v]
    simp [rho, hrem0]
  let s₀ : S := Classical.arbitrary S
  have hU₀ : IsDicutShore D {Sum.inl s₀} := by
    refine ⟨Finset.singleton_nonempty _, ?_, hS_in0 s₀⟩
    intro hEq
    have : Sum.inr (Classical.arbitrary T) ∈ ({Sum.inl s₀} : Finset (S ⊕ T)) :=
      hEq ▸ Finset.mem_univ _
    simp at this
  have hD : HasDicut D := ⟨{Sum.inl s₀}, hU₀⟩
  have htau : tauDC D (fun _ => 1) = k := by
    refine le_antisymm ?_ (le_tauDC hD fun U hU => ?_)
    · calc tauDC D (fun _ => 1)
          ≤ cutCap D (fun _ => 1) {Sum.inl s₀} := tauDC_le hU₀
        _ = k := by simp [cutCap, hdegS s₀]
    · have hne : (dicut D U).Nonempty := dicut_nonempty_of_weaklyConnected hW hU
      have hpos : 0 < cutCap D (fun _ => 1) U := by
        simp only [cutCap, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_pos.mpr hne
      have hdvd : (k : ℤ) ∣ ((cutCap D (fun _ => 1) U : ℕ) : ℤ) := by
        have hsum : ∑ v ∈ U, capDiv D (fun _ => 1) v = ((cutCap D (fun _ => 1) U : ℕ) : ℤ) := by
          rw [show (∑ v ∈ U, capDiv D (fun _ => 1) v) = ∑ a ∈ dicut D U, ((1 : ℕ) : ℤ) from
            sum_div_dicutShore D (fun _ => (1 : ℤ)) hU.2.2]
          simp [cutCap]
        rw [← hsum]
        exact Finset.dvd_sum fun v _ => Int.dvd_of_emod_eq_zero (hdiv_zero v)
      exact Nat.le_of_dvd hpos (Int.ofNat_dvd.mp hdvd)
  have hnu : nuDJ D (fun _ => 1) = k :=
    le_antisymm (htau ▸ weak_duality (fun _ => 1) hD)
      (woodall_of_rho_zero hD hk htau.ge hrho0)
  exact ⟨htau, hnu⟩

/-- **Special Case (`m = 1`): `k`-Regular Bipartite Source–Sink Closure.** -/
theorem woodall_k_regular_bipartite {S T : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype T] [DecidableEq T] [Nonempty T]
    {D : MultiDigraph (S ⊕ T) A} (hB : IsBipartiteSourceSink D) (hW : WeaklyConnected D)
    {k : ℕ} (hk : 1 ≤ k)
    (hdegS : ∀ s : S, (outArcs D {Sum.inl s}).card = k)
    (hdegT : ∀ t : T, (inArcs D {Sum.inr t}).card = k) :
    tauDC D (fun _ => 1) = k ∧ nuDJ D (fun _ => 1) = k :=
  woodall_biregular_bipartite (m := 1) hB hW hk hdegS (fun t => by simpa using hdegT t)


end ModularPeelingWoodall

section GuptaWoodall

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Neon #6 Theorem 2.2(3b) — Star-Dominated Bipartite Weighted Woodall Closure:**
If every dicut of a bipartite source–sink digraph `D` contains a source star `δ⁺(s)` or a sink
star `δ⁻(t)`, then exact weighted Woodall `ν_dj(D, w) = τ_dc(D, w)` holds for all `w : A → ℕ`. -/
theorem star_dominated_bipartite_woodall {S T : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype T] [DecidableEq T] [Nonempty T]
    {D : MultiDigraph (S ⊕ T) A} (hB : IsBipartiteSourceSink D) (w : A → ℕ)
    (hstar : ∀ U : Finset (S ⊕ T), IsDicutShore D U →
      (∃ s : S, outArcs D {Sum.inl s} ⊆ dicut D U) ∨
      (∃ t : T, inArcs D {Sum.inr t} ⊆ dicut D U)) :
    nuDJ D w = tauDC D w := by
  have hS_in0 : ∀ s : S, inArcs D {Sum.inl s} = ∅ := by
    intro s; rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rcases hB a with ⟨_, ⟨t, ht⟩⟩
    rw [mem_inArcs, ht, Finset.mem_singleton] at ha; simp at ha
  have hT_out0 : ∀ t : T, outArcs D {Sum.inr t} = ∅ := by
    intro t; rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rcases hB a with ⟨⟨s, hs⟩, _⟩
    rw [mem_outArcs, hs, Finset.mem_singleton] at ha; simp at ha
  have hS_shore : ∀ s : S, IsDicutShore D {Sum.inl s} := fun s => by
    refine ⟨Finset.singleton_nonempty _, ?_, hS_in0 s⟩
    intro hEq
    have : Sum.inr (Classical.arbitrary T) ∈ ({Sum.inl s} : Finset (S ⊕ T)) :=
      hEq ▸ Finset.mem_univ _
    simp at this
  have hT_shore : ∀ t : T, IsDicutShore D ({Sum.inr t}ᶜ) := fun t => by
    refine ⟨⟨Sum.inl (Classical.arbitrary S), by simp⟩, ?_, ?_⟩
    · intro hEq
      have : Sum.inr t ∈ ({Sum.inr t}ᶜ : Finset (S ⊕ T)) := hEq ▸ Finset.mem_univ _
      simp at this
    · rw [inArcs_eq_outArcs_compl, compl_compl]
      exact hT_out0 t
  have hD : HasDicut D := ⟨{Sum.inl (Classical.arbitrary S)}, hS_shore _⟩
  refine le_antisymm (weak_duality w hD) ((le_nuDJ_iff hD).mpr ?_)
  have hdegS : ∀ s : S, tauDC D w ≤ ∑ a ∈ outArcs D {Sum.inl s}, w a := fun s =>
    tauDC_le (hS_shore s)
  have hdegT : ∀ t : T, tauDC D w ≤ ∑ a ∈ inArcs D {Sum.inr t}, w a := fun t => by
    have h := tauDC_le (w := w) (hT_shore t)
    simpa [cutCap, dicut, outArcs_eq_inArcs_compl] using h
  rcases gupta_bipartite_cover_packing D hB (tauDC D w) w hdegS hdegT with ⟨J, hJ, hcap⟩
  refine ⟨J, fun i U hU => ?_, hcap⟩
  rcases hstar U hU with ⟨s, hs⟩ | ⟨t, ht⟩
  · exact ((hJ i).1 s).mono (Finset.inter_subset_inter_left hs)
  · exact ((hJ i).2 t).mono (Finset.inter_subset_inter_left ht)


end GuptaWoodall

section EdmondsWoodall

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- **Single-Source Weighted Woodall (`r = 1` Degeneration of `Neon #6 Thm 3.1`):**
If every dicut shore contains a distinguished source `s₀`, then `ν_dj(D, w) = τ_dc(D, w)`. -/
theorem single_source_woodall {D : MultiDigraph V A} (w : A → ℕ) (s₀ : V)
    (hD : HasDicut D) (hsrc : ∀ U : Finset V, IsDicutShore D U → s₀ ∈ U) :
    nuDJ D w = tauDC D w := by
  refine le_antisymm (weak_duality w hD) ((le_nuDJ_iff hD).mpr ?_)
  exact dual_aux_edmonds_packing D w w (fun _ => 0) s₀ (tauDC D w)
    (fun a => by simp)
    (fun U hU _ => tauDC_le hU)
    (fun U hU hnot => (hnot (hsrc U hU)).elim)

/-- **Single-Sink Weighted Woodall (`r = 1` Dual Degeneration):**
If every dicut shore omits a distinguished sink `t₀`, then `ν_dj(D, w) = τ_dc(D, w)`. -/
theorem single_sink_woodall {D : MultiDigraph V A} (w : A → ℕ) (t₀ : V)
    (hD : HasDicut D) (hsink : ∀ U : Finset V, IsDicutShore D U → t₀ ∉ U) :
    nuDJ D w = tauDC D w := by
  refine le_antisymm (weak_duality w hD) ((le_nuDJ_iff hD).mpr ?_)
  exact dual_aux_edmonds_packing D w (fun _ => 0) w t₀ (tauDC D w)
    (fun a => by simp)
    (fun U hU hmem => (hsink U hU hmem).elim)
    (fun U hU _ => tauDC_le hU)


end EdmondsWoodall

/-- All-`k` Non-Tight Cross-Free Weighted Woodall Closure (tight dicuts may cross arbitrarily):
when `HasDicut D` and `{U ∈ dicutShores D | tauDC D w < cutCap D w U}` is cross-free,
exact weighted Woodall holds (`nuDJ D w = tauDC D w`). -/
theorem woodall_eq_of_crossFree_nontight {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (w : A → ℕ) (hD : HasDicut D)
    (hcf : DATG.Core.TotalUnimodularity.IsCrossFree
      ((DATG.Core.LucchesiYounger.dicutShores D).filter fun U => tauDC D w < cutCap D w U)) :
    nuDJ D w = tauDC D w :=
  le_antisymm (weak_duality w hD)
    (le_nuDJ_of_hasDijoinPacking hD
      (DATG.Core.LucchesiYounger.hasDijoinPacking_of_crossFree_nontight D (tauDC D w) w
        (fun _ hU => tauDC_le hU) hcf))

/-- Target pillar readiness sentinel for `DATG.Targets.Woodall`. -/
theorem woodall_skeleton_ready : True := trivial

end DATG.Targets.Woodall
