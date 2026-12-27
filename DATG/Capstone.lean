import DATG.Core
import DATG.Targets

/-!
# DATG.Capstone — Master Multi-Target Formal Capstone

Re-exports and witnesses headline kernel-verified theorems across all fifteen purified
`DATG.Core` engines and all six populated `DATG.Targets.*` pillars (`CH`, `ES`, `Woodall`,
`NL`, `Tuza`, `SNC`) — `0` warnings under `-DwarningAsError=true`, zero proof holes,
axioms strictly inside `[propext, Classical.choice, Quot.sound]`.
-/

namespace DATG.Capstone

open scoped Classical Pointwise Matrix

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
    (∀ {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
        (D : DATG.Core.CutFlow.MultiDigraph V A) (w : A → ℕ),
        (∀ U : Finset V, DATG.Core.CutFlow.IsDicutShore D U →
          (DATG.Core.CutFlow.dicut D U).Nonempty) →
        DATG.Core.LucchesiYounger.tauDJ D w = DATG.Core.LucchesiYounger.nuDC D w) ∧
    (∀ {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
        (D : DATG.Core.Coverage.Digraph V),
        (DATG.Core.CombinatorialNullstellensatz.evenEulerian D).card ≠
          (DATG.Core.CombinatorialNullstellensatz.oddEulerian D).card →
        ∀ (L : V → Finset α),
        (∀ v : V, DATG.Core.CombinatorialNullstellensatz.outDeg D v + 1 ≤ (L v).card) →
        ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧
          DATG.Core.CombinatorialNullstellensatz.IsProperColoring D c) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (D : DATG.Core.Coverage.Digraph V) (r : ℕ), 1 ≤ r →
        (∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v) →
        DATG.Core.CyclePacking.nuCycStar D =
          DATG.Core.CyclePacking.tauFvsStar D ∧
        ((r + 1 : ℝ) / 2) ≤ DATG.Core.CyclePacking.nuCycStar D) ∧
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
    (∀ {Y : Type*} [Fintype Y] [DecidableEq Y] {q a : ℕ} (_ : 2 ≤ q)
        {B : Matrix (DATG.Core.TracialSOS.BlockIdx q a Y)
                    (DATG.Core.TracialSOS.BlockIdx q a Y) ℂ},
        B.IsHermitian → DATG.Core.TracialSOSSextic.IsZeroBlockDiag B →
        DATG.Core.TracialSOS.Esym_pow q a 6 B ≤ 0) ∧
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
        DATG.Targets.Woodall.STModel.SatisfiesWoodall T.eval) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.DPCG.SimpleDigraph V) {d : ℕ}, 5 ≤ d →
        D.IsSinkFree → (∀ v : V, (D.inN v).card ≤ d) →
        (d + 7) * (DATG.Core.Bridges.dpcgToCov D).q2 ≤ (d + 3) * Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.Coverage.Digraph V) {r : ℕ} (color : V → Fin r),
        (∀ u v : V, D.adj u v → color u ≠ color v) →
        (∀ u v : V, color u ≠ color v → D.adj u v ∨ D.adj v u) →
        D.HasHalfCovGe (1 / 2 : ℝ)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.DPCG.SimpleDigraph V),
        D.IsSinkFree → (∀ v : V, (D.inN v).card ≤ 5) →
        2 * (DATG.Core.Bridges.dpcgToCov D).q2 ≤ Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
        (D : DATG.Core.DPCG.SimpleDigraph V)
        [Fintype (DATG.Core.DPCG.QKSet D 2)] [Nonempty (DATG.Core.DPCG.QKSet D 2)],
        D.IsSinkFree → (∀ v : V, (D.inN v).card ≤ 4) →
        DATG.Core.DPCG.vQK D 2 ≤ 19 / 30 ∧ (19 / 30 : ℝ) < 23 / 35) ∧
    (∀ {c : ℝ}, 0 < c → c ≤ 1 / 2 →
        ((∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)),
            D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe c) ↔
          (∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)), D.HasHalfCovGe c)) ∧
        ((∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)), D.HasHalfCovGe c) ↔
          (∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)),
            D.SinkFree → (D.q2 : ℝ) ≤ (1 - c) * (n : ℝ)))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.DPCG.SimpleDigraph V) {d : ℕ}, 1 ≤ d →
        D.IsSinkFree → (∀ v : V, (D.inN v).card ≤ d) →
        (1 / (2 : ℝ) ^ (601 : ℕ)) * (Fintype.card V : ℝ) ≤
          ((Fintype.card V - (DATG.Core.Bridges.dpcgToCov D).q2 : ℕ) : ℝ) *
            ((d : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (d : ℝ)))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : DATG.Core.Coverage.Digraph V),
        (∀ A B : Finset V,
          DATG.Core.AdditiveStructure.IsKAtom G 1 A →
          DATG.Core.AdditiveStructure.IsKAtom G 1 B → A ≠ B → Disjoint A B) ∨
        (∀ A B : Finset V,
          DATG.Core.AdditiveStructure.IsKAtom G.op 1 A →
          DATG.Core.AdditiveStructure.IsKAtom G.op 1 B → A ≠ B → Disjoint A B)) ∧
    (∀ {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ] (S : Finset Γ),
        DATG.Core.AdditiveStructure.HasKSeparable
          (DATG.Core.AdditiveStructure.cayleyDigraph Γ S) 1 →
        ∃ (H : Finset Γ) (H_sub : Subgroup Γ),
          DATG.Core.AdditiveStructure.IsKAtom
            (DATG.Core.AdditiveStructure.cayleyDigraph Γ S) 1 H ∧
          (1 : Γ) ∈ H ∧ (H : Set Γ) = (H_sub : Set Γ)) ∧
    (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G},
        A.Nonempty → ∀ (B : Finset G) (m n : ℕ),
        ((m • B - n • B).card : ℝ) ≤
          (((A + B).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ)) ∧
    (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G},
        A.Nonempty → B.Nonempty →
        (A + DATG.Core.AdditiveStructure.stabFinset (A + B)).card +
          (B + DATG.Core.AdditiveStructure.stabFinset (A + B)).card ≤
        (A + B).card + (DATG.Core.AdditiveStructure.stabFinset (A + B)).card) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {G : DATG.Core.Coverage.Digraph V} {q d : ℕ},
        DATG.Core.AdditiveStructure.IsVertexTransitive G → 2 ≤ q → 1 ≤ d →
        (∀ v : V, (G.outN {v}).card = d) → DATG.Core.GaloisResidual.QFree G q →
        q * d + 1 ≤ Fintype.card V) ∧
    (∀ {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ] (S : Finset Γ) {q : ℕ},
        2 ≤ q → (1 : Γ) ∉ S → S.Nonempty →
        DATG.Core.GaloisResidual.QFree (DATG.Core.AdditiveStructure.cayleyDigraph Γ S) q →
        q * S.card + 1 ≤ Fintype.card Γ) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ},
        DATG.Core.SpectralPerron.IsIrreducible A →
        (∃ (v u : V → ℝ),
          (∀ i, 0 < v i) ∧ (∑ i : V, v i = 1) ∧
          (∀ i, 0 < u i) ∧ (∑ i : V, u i = 1) ∧
          0 < DATG.Core.SpectralPerron.perronRoot A ∧
          A *ᵥ v = DATG.Core.SpectralPerron.perronRoot A • v ∧
          Aᵀ *ᵥ u = DATG.Core.SpectralPerron.perronRoot A • u) ∧
        (sSup {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = DATG.Core.SpectralPerron.cwLower A x} =
          DATG.Core.SpectralPerron.perronRoot A ∧
         sInf {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = DATG.Core.SpectralPerron.cwUpper A x} =
          DATG.Core.SpectralPerron.perronRoot A ∧
         sSup {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧
            r = DATG.Core.SpectralPerron.cwVal A x} =
          DATG.Core.SpectralPerron.perronRoot A)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ},
        DATG.Core.SpectralPerron.IsDoublyStochastic P →
        ∃ (S : Finset (Equiv.Perm V)) (c : Equiv.Perm V → ℝ),
          (∀ σ ∈ S, 0 < c σ) ∧ ∑ σ ∈ S, c σ = 1 ∧
          P = ∑ σ ∈ S, c σ • DATG.Core.SpectralPerron.permMatrix σ) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ},
        DATG.Core.SpectralPerron.HasTotalSupport A →
        (∃ d₁ d₂ : V → ℝ, (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧
          DATG.Core.SpectralPerron.IsDoublyStochastic
            (DATG.Core.SpectralPerron.diagScale d₁ d₂ A)) ∧
        (∀ d₁ d₂ d₁' d₂' : V → ℝ,
          (∀ i, 0 < d₁ i) → (∀ j, 0 < d₂ j) → (∀ i, 0 < d₁' i) → (∀ j, 0 < d₂' j) →
          DATG.Core.SpectralPerron.IsDoublyStochastic
            (DATG.Core.SpectralPerron.diagScale d₁ d₂ A) →
          DATG.Core.SpectralPerron.IsDoublyStochastic
            (DATG.Core.SpectralPerron.diagScale d₁' d₂' A) →
          DATG.Core.SpectralPerron.diagScale d₁ d₂ A =
            DATG.Core.SpectralPerron.diagScale d₁' d₂' A)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
        2 ≤ Fintype.card V →
        (D.IsStronglyConnected ↔
          DATG.Core.SpectralPerron.IsIrreducible
            (DATG.Core.SpectralPerron.adjMatrix D))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.Coverage.Digraph V) (w : V → V → ℝ),
        (∃ c : List V, DATG.Core.CyclePacking.IsDirectedCycle D c) →
        (∃ c : List V, DATG.Core.CyclePacking.IsDirectedCycle D c ∧
          DATG.Core.CyclePacking.cycleMean w c =
            DATG.Core.CyclePacking.minCycleMean D w) ∧
        (∀ c : List V, DATG.Core.CyclePacking.IsDirectedCycle D c →
          DATG.Core.CyclePacking.minCycleMean D w ≤
            DATG.Core.CyclePacking.cycleMean w c) ∧
        DATG.Core.CyclePacking.HasTropicalPotential D w
          (DATG.Core.CyclePacking.minCycleMean D w) ∧
        sSup { μ : ℝ | DATG.Core.CyclePacking.HasTropicalPotential D w μ } =
          DATG.Core.CyclePacking.minCycleMean D w) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.Coverage.Digraph V),
        ∃ PF : Finset (List V), ∃ S : Finset V,
          DATG.Core.CyclePacking.IsPathPartition D PF ∧ D.IsIndep S ∧
          PF.card = S.card ∧ PF.card ≤ DATG.Core.CyclePacking.indepNum D ∧
          (∀ p ∈ PF, ∃ v ∈ p, v ∈ S)) ∧
    (∀ {V : Type*} [Fintype V] [Nonempty V]
        (D : DATG.Core.Coverage.Digraph V) (r : ℕ), 1 ≤ r →
        (∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v) →
        ∀ {z : V → ℝ},
          DATG.Core.CyclePacking.IsFeasibleCyclePrice D z → (∀ v : V, z v ≤ 1) →
          (1 / 2000 : ℝ) * (∑ i : V, z i * (1 - z i)) ≤ (∑ i : V, z i) - (r : ℝ)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {q r : ℕ},
        2 ≤ q → 1 ≤ r → DATG.Targets.CH.QFree D q →
        (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        (r : ℝ) ≤ (2 / ((q : ℝ) + 1) - ((q : ℝ) - 1) / (1000 * ((q : ℝ) + 1) ^ 2)) *
          (Fintype.card V : ℝ)) ∧
    (∀ {E : Type*} [Fintype E] [DecidableEq E]
        (M₁ M₂ : DATG.Core.MatroidIntersection.FinMatroid E),
        ∃ I A : Finset E, M₁.Indep I ∧ M₂.Indep I ∧
          I.card = M₁.rank A + M₂.rank (Finset.univ \ A)) ∧
    (∀ {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
        (M : ι → DATG.Core.MatroidIntersection.FinMatroid E) (S : Finset E),
        (DATG.Core.MatroidIntersection.matroidUnion M).rank S =
          S.powerset.inf' ⟨∅, Finset.empty_mem_powerset S⟩ fun A =>
            (S \ A).card + ∑ i : ι, (M i).rank A) ∧
    (∀ {E : Type*} [Fintype E] [DecidableEq E]
        (M : DATG.Core.MatroidIntersection.FinMatroid E) (k : ℕ),
        (∃ f : Fin k → Finset E, (∀ i, M.Indep (f i)) ∧ Finset.univ = Finset.univ.biUnion f) ↔
          ∀ A : Finset E, A.card ≤ k * M.rank A) ∧
    (∀ {E : Type*} [Fintype E] [DecidableEq E]
        (M : DATG.Core.MatroidIntersection.FinMatroid E) (k : ℕ),
        (∃ B : Fin k → Finset E,
            (∀ i, M.IsBasis (B i) Finset.univ) ∧ Pairwise (fun i j => Disjoint (B i) (B j))) ↔
          ∀ A : Finset E, k * (M.rank Finset.univ - M.rank A) ≤ (Finset.univ \ A).card) ∧
    (∀ {E : Type*} [Fintype E] [DecidableEq E]
        (f : DATG.Core.MatroidIntersection.Polymatroid E) (c : E → ℝ),
        ∃ x : E → ℕ, DATG.Core.MatroidIntersection.InIntPolytope f x ∧
          ∀ y : E → ℝ, DATG.Core.MatroidIntersection.InPolytope f y →
            ∑ e : E, c e * y e ≤ ∑ e : E, c e * (x e : ℝ)) ∧
    (∀ {E : Type*} [Fintype E] [DecidableEq E]
        (f₁ f₂ : DATG.Core.MatroidIntersection.Polymatroid E),
        ∃ x : E → ℕ,
          DATG.Core.MatroidIntersection.InIntPolytope f₁ x ∧
          DATG.Core.MatroidIntersection.InIntPolytope f₂ x ∧
          ∃ A : Finset E, ∑ e : E, x e = f₁.rank A + f₂.rank (Finset.univ \ A)) ∧
    (∀ {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
        {μ : DATG.Core.EntropicLLL.ProbSpace Ω} {G : DATG.Core.EntropicLLL.DepGraph I}
        {A : I → Finset Ω} {p x : I → ℝ},
        DATG.Core.EntropicLLL.IsLopsidedDep μ G A p →
        (∀ i, 0 ≤ x i) → (∀ i, x i < 1) →
        (∀ i, p i ≤ x i * ∏ j ∈ G.depNbrs i, (1 - x j)) →
        0 < ∏ i : I, (1 - x i) ∧
        ∏ i : I, (1 - x i) ≤ DATG.Core.EntropicLLL.prob μ (DATG.Core.EntropicLLL.avoidAll A Finset.univ) ∧
        ∃ ω : Ω, 0 < μ ω ∧ ∀ i : I, ω ∉ A i) ∧
    (∀ {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
        {μ : DATG.Core.EntropicLLL.ProbSpace Ω} {G : DATG.Core.EntropicLLL.DepGraph I}
        {A : I → Finset Ω} {p : I → ℝ},
        (∀ i, 0 ≤ p i) → DATG.Core.EntropicLLL.IsLopsidedDep μ G A p →
        (∀ S : Finset I, 0 < DATG.Core.EntropicLLL.indepPoly G p S) →
        (∀ S : Finset I, DATG.Core.EntropicLLL.indepPoly G p S ≤
          DATG.Core.EntropicLLL.prob μ (DATG.Core.EntropicLLL.avoidAll A S)) ∧
        0 < DATG.Core.EntropicLLL.prob μ (DATG.Core.EntropicLLL.avoidAll A Finset.univ) ∧
        ∃ ω : Ω, 0 < μ ω ∧ ∀ i : I, ω ∉ A i) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I]
        {G : DATG.Core.EntropicLLL.DepGraph I} {p : I → ℝ},
        (∀ i, 0 ≤ p i) → (∃ S : Finset I, DATG.Core.EntropicLLL.indepPoly G p S ≤ 0) →
        ∃ (μ : DATG.Core.EntropicLLL.ProbSpace (Finset I)) (A : I → Finset (Finset I)),
          (∀ i : I, DATG.Core.EntropicLLL.prob μ (A i) ≤ p i) ∧
          DATG.Core.EntropicLLL.IsMutuallyIndepOfDep μ G A ∧
          DATG.Core.EntropicLLL.IsLopsidedDep μ G A p ∧
          (∀ i j : I, G.dep i j → Disjoint (A i) (A j)) ∧
          DATG.Core.EntropicLLL.prob μ (DATG.Core.EntropicLLL.avoidAll A Finset.univ) = 0) ∧
    (∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
        {α : ι → Type*} [∀ i, Fintype (α i)]
        (μ : DATG.Core.EntropicLLL.ProbSpace Ω) (X : (i : ι) → Ω → α i)
        (ℱ : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℝ),
        (∀ S ∈ ℱ, 0 ≤ w S) → (∀ i : ι, k ≤ ∑ S ∈ ℱ, if i ∈ S then w S else 0) →
        k * DATG.Core.EntropicLLL.tupleEntropy μ X Finset.univ ≤
          ∑ S ∈ ℱ, w S * DATG.Core.EntropicLLL.tupleEntropy μ X S) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
        {α : ι → Type*} [∀ i, DecidableEq (α i)]
        (𝒜 : Finset ((i : ι) → α i)), 𝒜.Nonempty →
        ∀ (ℱ : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℝ),
        (∀ S ∈ ℱ, 0 ≤ w S) → (∀ i : ι, k ≤ ∑ S ∈ ℱ, if i ∈ S then w S else 0) →
        ((𝒜.card : ℝ) ^ k) ≤
          ∏ S ∈ ℱ, ((𝒜.image (fun x (i : S) => x i.1)).card : ℝ) ^ (w S)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
        {α : ι → Type*} [∀ i, DecidableEq (α i)],
        2 ≤ Fintype.card ι → ∀ (𝒜 : Finset ((i : ι) → α i)),
        ((𝒜.card : ℝ) ^ (Fintype.card ι - 1)) ≤
          ∏ i : ι, ((𝒜.image (fun x (j : {j : ι // j ≠ i}) => x j.1)).card : ℝ)) ∧
    (∀ {V : Type*} [Fintype V] [Nonempty V]
        (D : DATG.Core.Coverage.Digraph V) (r : ℕ), 1 ≤ r →
        (∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v) →
        ∀ {z : V → ℝ}, DATG.Core.CyclePacking.IsFeasibleCyclePrice D z →
        (∀ v : V, z v ≤ 1) →
        (1 / 100 : ℝ) * (∑ i : V, z i * (1 - z i)) ≤ (∑ i : V, z i) - (r : ℝ)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {q r : ℕ},
        4 ≤ q → 1 ≤ r → DATG.Targets.CH.QFree D q →
        (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        (r : ℝ) ≤ (2 / ((q : ℝ) + 1) -
          2 * ((6 * (q : ℝ) - 19) / (25 * (q : ℝ))) * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) *
          (Fintype.card V : ℝ)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {q r : ℕ},
        2 ≤ q → DATG.Targets.CH.QFree D q →
        (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        25 * q * r ≤ 38 * Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {r : ℕ},
        DATG.Targets.CH.QFree D 3 →
        (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        (r : ℝ) ≤ ((3 - Real.sqrt 5) / 2) * (Fintype.card V : ℝ)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        {G : DATG.Core.Coverage.Digraph V} {q : ℕ}, 2 ≤ q →
        DATG.Core.GaloisResidual.QFree G q →
        ∀ (w : V → ℕ) (v : V), 1 ≤ (G.inN {v}).card →
        w v + (∑ y ∈ G.outN {v}, w y) + (∑ y ∈ G.inN {v}, w y) +
            (q - 2) * DATG.Core.AdditiveStructure.weightedKappa G w 1 ≤
          ∑ u : V, w u) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        {G : DATG.Core.Coverage.Digraph V} {q : ℕ}, 2 ≤ q →
        ∀ (w : V → ℕ),
        (∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
          ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q X \
              DATG.Core.GaloisResidual.closedOut G X, w y <
            (q - 1) * DATG.Core.GaloisResidual.weightedExpansion G w X) →
        ∀ (ℱ : Finset (Finset V)) (α : Finset V → ℝ) (k : ℝ),
        (∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ) →
        (∀ S ∈ ℱ, 0 ≤ α S) → (∃ S₀ ∈ ℱ, 0 < α S₀) →
        (∀ v : V, k ≤ ∑ S ∈ ℱ, if v ∈ S then α S else 0) →
        k * (∑ v : V, w v : ℝ) + ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y : ℝ)) <
          (q : ℝ) * (∑ S ∈ ℱ, α S *
            (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y : ℝ))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {f : Finset V → ℝ},
        f ∅ = 0 →
        ((∀ A B : Finset V, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) ↔
          ConvexOn ℝ Set.univ (DATG.Core.DiscreteConvexity.lovaszExtFn f))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (f : DATG.Core.DiscreteConvexity.SubmodularFn V),
        (∃ S : Finset V, f.val S = DATG.Core.DiscreteConvexity.minSetVal f) ∧
        (∀ S : Finset V, DATG.Core.DiscreteConvexity.minSetVal f ≤ f.val S) ∧
        (∀ x : V → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
          DATG.Core.DiscreteConvexity.minSetVal f ≤ DATG.Core.DiscreteConvexity.lovaszExt f x) ∧
        sInf {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
          r = DATG.Core.DiscreteConvexity.lovaszExt f x} =
            DATG.Core.DiscreteConvexity.minSetVal f ∧
        (∃ y : V → ℝ, DATG.Core.DiscreteConvexity.InBasePoly f y ∧
          ∑ i : V, min 0 (y i) = DATG.Core.DiscreteConvexity.minSetVal f) ∧
        (∀ y : V → ℝ, DATG.Core.DiscreteConvexity.InBasePoly f y →
          ∑ i : V, min 0 (y i) ≤ DATG.Core.DiscreteConvexity.minSetVal f) ∧
        sSup {r : ℝ | ∃ y : V → ℝ, DATG.Core.DiscreteConvexity.InBasePoly f y ∧
          r = ∑ i : V, min 0 (y i)} = DATG.Core.DiscreteConvexity.minSetVal f) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {g : (V → ℤ) → ℝ},
        DATG.Core.DiscreteConvexity.IsLNatConvex g →
        ∀ (p : V → ℤ),
          (∀ S : Finset V,
            g p ≤ g (p + DATG.Core.DiscreteConvexity.indZ S) ∧
            g p ≤ g (p - DATG.Core.DiscreteConvexity.indZ S)) →
          ∀ q : V → ℤ, g p ≤ g q) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {dom : Set (V → ℤ)} {f : (V → ℤ) → ℝ},
        DATG.Core.DiscreteConvexity.IsMNatConvexOn dom f →
        ∀ {x : V → ℤ}, x ∈ dom →
          (∀ u : V, x + DATG.Core.DiscreteConvexity.unitZ u ∈ dom →
            f x ≤ f (x + DATG.Core.DiscreteConvexity.unitZ u)) →
          (∀ u : V, x - DATG.Core.DiscreteConvexity.unitZ u ∈ dom →
            f x ≤ f (x - DATG.Core.DiscreteConvexity.unitZ u)) →
          (∀ u v : V,
            x - DATG.Core.DiscreteConvexity.unitZ u + DATG.Core.DiscreteConvexity.unitZ v ∈ dom →
            f x ≤ f (x - DATG.Core.DiscreteConvexity.unitZ u +
              DATG.Core.DiscreteConvexity.unitZ v)) →
          ∀ y ∈ dom, f x ≤ f y) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (p f : Finset V → ℤ),
        p ∅ = 0 → f ∅ = 0 →
        DATG.Core.DiscreteConvexity.IsIntSupermodular p →
        DATG.Core.DiscreteConvexity.IsIntSubmodular f →
        (∀ S : Finset V, p S ≤ f S) →
        ∃ m : V → ℤ, ∀ S : Finset V, p S ≤ ∑ i ∈ S, m i ∧ ∑ i ∈ S, m i ≤ f S) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (f p : Finset V → ℤ),
        f ∅ = 0 → p ∅ = 0 →
        DATG.Core.DiscreteConvexity.IsIntSubmodular f →
        DATG.Core.DiscreteConvexity.IsIntSupermodular p →
        (∀ (S : Finset V) (m : V → ℤ),
          DATG.Core.DiscreteConvexity.concaveConjInt p m -
            DATG.Core.DiscreteConvexity.fenchelConjInt f m ≤ f S - p S) ∧
        ∃ (S : Finset V) (m : V → ℤ),
          (∀ T : Finset V, f S - p S ≤ f T - p T) ∧
          (∀ m' : V → ℤ,
            DATG.Core.DiscreteConvexity.concaveConjInt p m' -
              DATG.Core.DiscreteConvexity.fenchelConjInt f m' ≤
            DATG.Core.DiscreteConvexity.concaveConjInt p m -
              DATG.Core.DiscreteConvexity.fenchelConjInt f m) ∧
          DATG.Core.DiscreteConvexity.concaveConjInt p m -
            DATG.Core.DiscreteConvexity.fenchelConjInt f m = f S - p S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro V A _ _ _ _ D w hne
    exact (DATG.Core.LucchesiYounger.lucchesi_younger_weighted D w hne).1
  · intro V α _ _ _ D hdiff L hL
    exact DATG.Core.CombinatorialNullstellensatz.alon_tarsi_list_coloring D hdiff L hL
  · intro V _ _ _ D r hr hdeg
    have h := DATG.Core.CyclePacking.ai_yi_fractional_cycle_packing_ge D r hr hdeg
    exact ⟨h.1, h.2.1⟩
  · intro V _ _ G hKempe hPull c
    exact DATG.Targets.Tuza.zero_4ct_weighted_planar_tuza hKempe hPull c
  · intro Y _ _ q a hq B hB
    exact DATG.Core.TracialSOS.Esym_quartic_hermitian_nonpos hq hB
  · intro Y _ _ q a hq B hB hZD
    exact DATG.Core.TracialSOSSextic.Esym_sextic_zeroDiag_nonpos hq hB hZD
  · intro V _ _ _ G hG w hw
    exact DATG.Targets.SNC.real_weighted_seymour_second_neighborhood_theorem hG hw
  · intro V _ _ D hOr hapex
    exact DATG.Targets.NL.one_apex_deg_le_four_dichromatic_le_two D hOr hapex
  · intro T
    exact DATG.Targets.Woodall.stSeriesParallel_woodall T
  · intro V _ _ D d hd hsf hΔ
    exact (DATG.Targets.ES.TotalBipartite.universal_nonasymptotic_es_qk_tb D hd hsf hΔ).1
  · intro V _ _ D r color hproper hsemi
    exact DATG.Targets.ES.TotalBipartite.semicomplete_multipartite_hasHalfCovGe_half D color hproper hsemi
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.IndegreeFive.deltaIn_le_five_q2_le_half D hsf hΔ
  · intro V _ _ _ D _ _ hsf hΔ
    exact DATG.Targets.ES.IndegreeFive.deltaIn_le_four_vQK_le_19_30 D hsf hΔ
  · intro c hc_pos hc_le
    exact DATG.Targets.ES.IndegreeFive.strong_prime_reduction_all_c hc_pos hc_le
  · intro V _ _ D d hd hsf hΔ
    exact DATG.Targets.ES.IndegreeFive.all_degree_es_qk_subcubic_savings D hd hsf hΔ
  · intro V _ _ G
    exact DATG.Core.AdditiveStructure.oneAtom_disjoint_self_or_op G
  · intro Γ _ _ _ S hsep
    obtain ⟨H, H_sub, hA, h1, hEq, _, _⟩ :=
      DATG.Core.AdditiveStructure.cayley_commGroup_oneAtom_is_subgroup S hsep
    exact ⟨H, H_sub, hA, h1, hEq⟩
  · intro G _ _ A hA B m n
    exact DATG.Core.AdditiveStructure.pluennecke_ruzsa_diff_sum_real hA B m n
  · intro G _ _ A B hA hB
    exact DATG.Core.AdditiveStructure.kneser_add hA hB
  · intro V _ _ _ G q d hvt hq hd hreg hQ
    exact DATG.Targets.CH.ch_vertexTransitive_allQ hvt hq hd hreg hQ
  · intro Γ _ _ _ S q hq h1 hSne hQ
    exact DATG.Targets.CH.ch_cayley_allQ S hq h1 hSne hQ
  · intro V _ _ _ A hIrr
    exact ⟨DATG.Core.SpectralPerron.perron_frobenius_exists_right_and_left hIrr,
      DATG.Core.SpectralPerron.collatz_wielandt_minimax hIrr⟩
  · intro V _ _ P hDS
    exact DATG.Core.SpectralPerron.birkhoff_von_neumann hDS
  · intro V _ _ A hTS
    exact ⟨DATG.Core.SpectralPerron.exists_sinkhorn_scaling_of_hasTotalSupport hTS,
      fun d₁ d₂ d₁' d₂' hd₁ hd₂ hd₁' hd₂' h1 h2 =>
        DATG.Core.SpectralPerron.sinkhorn_scaling_unique hTS.1 hd₁ hd₂ hd₁' hd₂' h1 h2⟩
  · intro V _ _ D hcard
    exact DATG.Core.SpectralPerron.isStronglyConnected_iff_isIrreducible_adjMatrix D hcard
  · intro V _ _ D w hcyc
    exact DATG.Core.CyclePacking.karp_min_cycle_mean_duality D w hcyc
  · intro V _ _ D
    exact DATG.Core.CyclePacking.gallai_milgram_path_partition D
  · intro V _ _ D r hr hdeg z hz hz_le
    exact DATG.Core.CyclePacking.ai_yi_quantitative_price_inequality D r hr hdeg hz hz_le
  · intro V _ _ _ D q r hq hr hQ hdeg
    exact DATG.Targets.CH.ch_allQ_ai_yi_quantitative_bound hq hr hQ hdeg
  · intro E _ _ M₁ M₂
    exact DATG.Core.MatroidIntersection.edmonds_matroid_intersection M₁ M₂
  · intro ι E _ _ _ _ M S
    exact DATG.Core.MatroidIntersection.edmonds_matroid_union_rank M S
  · intro E _ _ M k
    exact DATG.Core.MatroidIntersection.edmonds_matroid_covering_iff M k
  · intro E _ _ M k
    exact DATG.Core.MatroidIntersection.edmonds_matroid_base_packing_iff M k
  · intro E _ _ f c
    exact DATG.Core.MatroidIntersection.edmonds_polymatroid_greedy f c
  · intro E _ _ f₁ f₂
    exact DATG.Core.MatroidIntersection.edmonds_polymatroid_intersection f₁ f₂
  · intro Ω I _ _ _ _ μ G A p x hdep hx0 hx1 hcond
    exact DATG.Core.EntropicLLL.lopsided_asymmetric_lll hdep hx0 hx1 hcond
  · intro Ω I _ _ _ _ μ G A p hp hdep hpos
    exact DATG.Core.EntropicLLL.shearer_lll_sufficiency hp hdep hpos
  · intro I _ _ G p hp hfail
    exact DATG.Core.EntropicLLL.shearer_lll_necessity hp hfail
  · intro Ω ι _ _ _ α _ μ X ℱ w k hw hcov
    exact DATG.Core.EntropicLLL.shearer_entropy_lemma μ X ℱ w k hw hcov
  · intro ι _ _ α _ 𝒜 h𝒜 ℱ w k hw hcov
    exact DATG.Core.EntropicLLL.shearer_projection_counting 𝒜 h𝒜 ℱ w k hw hcov
  · intro ι _ _ α _ hcard 𝒜
    exact DATG.Core.EntropicLLL.loomis_whitney hcard 𝒜
  · intro V _ _ D r hr hdeg z hz hz_le
    exact DATG.Core.CyclePacking.ai_yi_quantitative_price_inequality_sharp D r hr hdeg hz hz_le
  · intro V _ _ _ D q r hq hr hQ hdeg
    exact DATG.Targets.CH.V2Strike.ch_allQ_selfBootstrap_kappa_bound hq hr hQ hdeg
  · intro V _ _ _ D q r hq hQ hdeg
    exact DATG.Targets.CH.V2Strike.ch_allQ_universal_38_25_bound hq hQ hdeg
  · intro V _ _ _ D r hQ hdeg
    exact DATG.Targets.CH.V2Strike.ch_q3_golden_ratio hQ hdeg
  · intro V _ _ G q hq hQ w v hin
    exact DATG.Targets.CH.V2Strike.ch_weighted_kappa_shell_expansion hq hQ w v hin
  · intro V _ _ G q hq w hcontract ℱ α k hproper hα_nn hα_pos hcov
    exact DATG.Targets.CH.V2Strike.ch_polymatroid_shearer_sncQ_obstruction
      hq w hcontract ℱ α k hproper hα_nn hα_pos hcov
  · intro V _ _ f hf0
    exact DATG.Core.DiscreteConvexity.lovaszExt_convex_iff_submodular hf0
  · intro V _ _ f
    exact DATG.Core.DiscreteConvexity.lovasz_submodular_min_duality f
  · intro V _ _ g hg p hloc
    exact DATG.Core.DiscreteConvexity.lNatConvex_local_min_is_global hg p hloc
  · intro V _ _ dom f hf x hx hadd hsub hswap
    exact DATG.Core.DiscreteConvexity.mNatConvex_local_min_is_global hf hx hadd hsub hswap
  · intro V _ _ p f hp0 hf0 hp hf hle
    exact DATG.Core.DiscreteConvexity.frank_discrete_separation p f hp0 hf0 hp hf hle
  · intro V _ _ f p hf0 hp0 hf hp
    exact DATG.Core.DiscreteConvexity.discrete_fenchel_submod_supermod f p hf0 hp0 hf hp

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
