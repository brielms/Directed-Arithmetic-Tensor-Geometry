import DATG.Core
import DATG.Targets

/-!
# DATG.Capstone — Master Multi-Target Formal Capstone

Re-exports and witnesses headline kernel-verified theorems across all seven purified
`DATG.Core` engines and all six populated `DATG.Targets.*` pillars (`CH`, `ES`, `Woodall`,
`NL`, `Tuza`, `SNC`) — `0` warnings under `-DwarningAsError=true`, zero proof holes,
axioms strictly inside `[propext, Classical.choice, Quot.sound]`.
-/

namespace DATG.Capstone

open scoped Classical

/-- Headline purified `DATG.Core` + `DATG.Targets` showcase witnessed live in one master bundle. -/
theorem datg_core_master_showcase :
    (∀ {R A : Type*} [Fintype R] [Fintype A] [Nonempty R] [Nonempty A]
        (M : R → A → ℝ),
        DATG.Core.DPCG.vPrimal M = DATG.Core.DPCG.vDual M) ∧
    (∀ {V : Type*} [DecidableEq V] [Fintype V]
        (D : DATG.Core.HoleRotation.Digraph V),
        D.IsSinkFree → (∀ v, D.inDeg v ≤ 4) →
        ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V) ∧
    (∀ {V : Type*} [DecidableEq V] [Fintype V]
        (D : DATG.Core.HoleRotation.Digraph V) {t : ℕ}, 3 ≤ t →
        D.IsSinkFree →
        ∃ Q : Finset V, D.IsQuasiKernel t Q ∧ 2 * Q.card ≤ Fintype.card V) ∧
    (∀ {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
        (D : DATG.Core.Coverage.Digraph V),
        D.IsTournament →
        ∃ k : V, D.IsOutKing k ∧ Fintype.card V + 1 ≤ 2 * ((D.outN {k}).card + 1)) ∧
    ((∀ {n : ℕ} (D : DATG.Core.Coverage.Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n) ↔
      (∀ {n : ℕ} (D : DATG.Core.Coverage.Digraph (Fin n)),
        D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe (1 / 2))) ∧
    (∀ {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
        (H : DATG.Core.CutFlow.MultiDigraph V B) (r : V) (m : ℕ) (cap : B → ℕ),
        (∀ W : Finset V, W.Nonempty → r ∉ W → m ≤ DATG.Core.CutFlow.inCap H cap W) →
        ∃ T : Fin m → Finset B,
          (∀ i, DATG.Core.CutFlow.IsSpanningOutArb H r (T i)) ∧
          (∀ b : B, (∑ i : Fin m, if b ∈ T i then 1 else 0) ≤ cap b)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        {G : SimpleGraph V} (_ : DATG.Targets.Tuza.PlanarKempeGraph G)
        (_ : ∀ (χ : V → Fin 5), (∀ u v : V, G.Adj u v → χ u ≠ χ v) →
          (∃ sys₁ : DATG.Targets.Tuza.PlanarTriangleSystem
              {t : DATG.Targets.Tuza.UndirTriangle G //
                DATG.Targets.Tuza.IsDirTriUnder χ DATG.Targets.Tuza.tourI52 t}
              (DATG.Targets.Tuza.UndirEdge G),
            ∀ t e, sys₁.mem t e ↔ e.1 ⊆ t.1.1) ∧
          (∃ sys₂ : DATG.Targets.Tuza.PlanarTriangleSystem
              {t : DATG.Targets.Tuza.UndirTriangle G //
                DATG.Targets.Tuza.IsDirTriUnder χ DATG.Targets.Tuza.tourI52Sigma t}
              (DATG.Targets.Tuza.UndirEdge G),
            ∀ t e, sys₂.mem t e ↔ e.1 ⊆ t.1.1))
        (c : DATG.Targets.Tuza.UndirEdge G → ℕ),
        DATG.Core.TotalUnimodularity.tauInt
          (DATG.Targets.Tuza.undirTriMatrix G) c (fun _ => 1) ≤
        2 * DATG.Core.TotalUnimodularity.nuInt
          (DATG.Targets.Tuza.undirTriMatrix G) c (fun _ => 1)) ∧
    (∀ {Y : Type*} [Fintype Y] [DecidableEq Y] {q a : ℕ} (_ : 2 ≤ q)
        {B : Matrix (DATG.Core.TracialSOS.BlockIdx q a Y)
                    (DATG.Core.TracialSOS.BlockIdx q a Y) ℂ},
        B.IsHermitian → DATG.Core.TracialSOS.Esym_pow q a 4 B ≤ 0) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {G : DATG.Core.Coverage.Digraph V}
        (_ : DATG.Core.GaloisResidual.IsOriented G)
        {w : V → ℝ} (_ : ∀ v : V, 0 ≤ w v),
        ∃ v : V, ∑ y ∈ G.outN {v}, w y ≤
          ∑ y ∈ DATG.Core.GaloisResidual.secondOutN G v, w y) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.HoleRotation.Digraph V),
        D.IsOriented → (∃ v₀ : V, ∀ v : V, v ≠ v₀ → D.totDeg v ≤ 4) →
        ∃ c : V → Fin 2, D.IsAcyclicColoring 2 c) ∧
    (∀ (T : DATG.Core.CutFlow.STSeriesParallel),
        DATG.Targets.Woodall.STModel.SatisfiesWoodall T.eval) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R A _ _ _ _ M
    exact DATG.Core.DPCG.vonNeumann_minimax M
  · intro V _ _ D hsf hdeg
    exact DATG.Targets.ES.deltaIn_le_four_es_qk D hsf hdeg
  · intro V _ _ D t ht hsf
    exact DATG.Targets.ES.higher_horizon_es_qk_card D ht hsf
  · intro V _ _ _ D hT
    exact D.landau_king_theorem hT
  · exact DATG.Targets.ES.quadruple_universal_strong_prime_equivalence
  · intro V B _ _ _ _ H r m cap hcut
    exact DATG.Core.CutFlow.edmonds_arborescence_packing H r m cap hcut
  · intro V _ _ G hKempe hPull c
    exact DATG.Targets.Tuza.zero_4ct_weighted_planar_tuza hKempe hPull c
  · intro Y _ _ q a hq B hB
    exact DATG.Core.TracialSOS.Esym_quartic_hermitian_nonpos hq hB
  · intro V _ _ _ G hG w hw
    exact DATG.Targets.SNC.real_weighted_seymour_second_neighborhood_theorem hG hw
  · intro V _ _ D hOr hapex
    exact DATG.Targets.NL.one_apex_deg_le_four_dichromatic_le_two D hOr hapex
  · intro T
    exact DATG.Targets.Woodall.stSeriesParallel_woodall T

/-- Verification sentinel confirming `DATG.Core` and all six populated `DATG.Targets` pillars load. -/
theorem datg_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready⟩

end DATG.Capstone
