import DATG.Core
import DATG.Targets

/-!
# DATG.Capstone — Master Multi-Target Formal Capstone

Re-exports and witnesses headline kernel-verified theorems across all twenty-eight purified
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
            DATG.Core.DiscreteConvexity.fenchelConjInt f m = f S - p S) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        {H : SimpleGraph V} (_ : DATG.Core.DirectedTreewidth.IsKTree H 2)
        (x : V → ℝ) (q : V → V → ℝ),
        (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) →
        (∀ u v : V, q u v = q v u) →
        (∀ u v : V, 0 ≤ q u v) →
        (∀ u v : V, H.Adj u v → q u v ≤ x u ∧ q u v ≤ x v ∧ x u + x v - q u v ≤ 1) →
        (∀ u v w : V, H.Adj u v → H.Adj v w → H.Adj u w →
          0 ≤ x u - q u v - q u w ∧
          0 ≤ 1 - (x u + x v + x w) + (q u v + q u w + q v w)) →
        ∃ μ : Finset V → ℝ,
          (∀ S : Finset V, 0 ≤ μ S) ∧
          (∀ S : Finset V, 0 < μ S →
            ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) ∧
          (∑ S : Finset V, μ S = 1) ∧
          (∀ v : V, ∑ S : Finset V, (if v ∈ S then μ S else 0) = x v) ∧
          (∀ u v : V, H.Adj u v →
            ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then μ S else 0) = q u v)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        {k p b : ℕ} (_ : 1 ≤ k)
        (Inv : (Fin k → Fin k → Prop) → (Fin k → Finset (Fin p)) → Prop),
        (∀ T : Fin k → Fin k → Prop, DATG.Core.DirectedTreewidth.IsTournamentOn T →
          ∃ col : Fin k → Finset (Fin p), Inv T col) →
        (∀ T col, DATG.Core.DirectedTreewidth.IsTournamentOn T → Inv T col →
          (∀ i : Fin k, (col i).card = b) ∧
          (∀ x y z : Fin k, T x y → T y z → T z x →
            ∀ c : Fin p, ¬ (c ∈ col x ∧ c ∈ col y ∧ c ∈ col z))) →
        (∀ T col, DATG.Core.DirectedTreewidth.IsTournamentOn T → Inv T col → ∀ dir : Fin k → Bool,
          ∃ cw : Finset (Fin p),
            cw.card = b ∧
            (∀ x y : Fin k, T x y → dir y = true → dir x = false →
              ∀ c : Fin p, ¬ (c ∈ col x ∧ c ∈ col y ∧ c ∈ cw)) ∧
            (∀ j : Fin k,
              Inv (fun x y => DATG.Core.DirectedTreewidth.extTour T dir
                    (DATG.Core.DirectedTreewidth.facetMap j x)
                    (DATG.Core.DirectedTreewidth.facetMap j y))
                  (fun x => if x = j then cw else col x))) →
        ∀ {D : DATG.Core.HoleRotation.Digraph V},
          D.IsOriented →
          DATG.Core.DirectedTreewidth.IsPartialKTree
            (DATG.Core.DirectedTreewidth.digraphUnderlying D) k →
          DATG.Core.DirectedTreewidth.HasPBDicoloring D p b) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.HoleRotation.Digraph V) (V₁ V₂ : Finset V) (z : V),
        z ∈ V₁ → z ∈ V₂ →
        (∀ v : V, v ∈ V₁ → v ∈ V₂ → v = z) →
        (∀ a ∈ V₁, a ≠ z → ∀ b ∈ V₂, b ≠ z → ¬ D.undirAdj a b) →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        DATG.Core.DirectedTreewidth.HasRandomDAGOn D V₁ p →
        DATG.Core.DirectedTreewidth.HasRandomDAGOn D V₂ p →
        DATG.Core.DirectedTreewidth.HasRandomDAGOn D (V₁ ∪ V₂) p) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        {D : DATG.Core.HoleRotation.Digraph V},
        D.IsOriented →
        DATG.Core.DirectedTreewidth.IsPartialKTree
          (DATG.Core.DirectedTreewidth.digraphUnderlying D) 4 →
        DATG.Core.DirectedTreewidth.HasRandomDAG D (3 / 7) ∧
          D.HasFracAcyclicCover (7 / 3)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        {D : DATG.Core.HoleRotation.Digraph V},
        D.IsOriented →
        ∀ {a b c : V}, D.adj a b → D.adj b c → D.adj c a →
        DATG.Core.DirectedTreewidth.IsPartialKTree
          ((DATG.Core.DirectedTreewidth.digraphUnderlying D).induce
            {v : V | v ≠ a ∧ v ≠ b ∧ v ≠ c}) 2 →
        (∀ u ∈ DATG.Targets.NL.PartialFourTrees.fullContact D a b c,
         ∀ v ∈ DATG.Targets.NL.PartialFourTrees.fullContact D a b c, ¬ D.undirAdj u v) →
        DATG.Core.DirectedTreewidth.HasRandomDAG D (3 / 7) ∧
          D.HasFracAcyclicCover (7 / 3)) ∧
    (∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
        {D : DATG.Core.HoleRotation.Digraph V},
        D.IsOriented →
        ∀ (c : V → Fin 5),
        (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter (fun v : V => c v = i ∨ c v = j))) →
        (∀ S : Finset V,
          (∑ u ∈ S, ∑ v ∈ S, if (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v then (1 : ℝ) else 0) ≤
            5 * (S.card : ℝ)) →
        DATG.Core.DirectedTreewidth.HasRandomDAG D (17 / 42) ∧
          D.HasFracAcyclicCover (42 / 17)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ U : Finset V,
          2 * DATG.Core.BlossomMatching.matchingNumber G +
            DATG.Core.BlossomMatching.oddComponents (DATG.Core.BlossomMatching.deleteVerts G U) =
          Fintype.card V + U.card) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : Sym2 V → ℝ),
        DATG.Core.BlossomMatching.IsConvCombOfMatching G x ↔
          DATG.Core.BlossomMatching.InBlossomPolytope G x) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        {w : Sym2 V → ℝ}, (∀ e : Sym2 V, 0 ≤ w e) →
        (∃ (M : Finset (Sym2 V)) (y : V → ℝ) (z : Finset V → ℝ),
          DATG.Core.BlossomMatching.IsMatching G M ∧
          DATG.Core.BlossomMatching.IsOddSetCover G w y z ∧
          DATG.Core.BlossomMatching.matchingWeight w M =
            DATG.Core.BlossomMatching.oddSetCoverVal y z) ∧
        (∀ x : Sym2 V → ℝ, DATG.Core.BlossomMatching.InBlossomPolytope G x →
          DATG.Core.BlossomMatching.fracMatchingWeight G w x ≤
            DATG.Core.BlossomMatching.matchingNumberW G w)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ),
        (∃ f : Sym2 V → ℕ, DATG.Core.BlossomMatching.IsBFactor G b u f) ↔
          ∀ S T : Finset V, Disjoint S T →
            (∑ v ∈ T, b v) + DATG.Core.BlossomMatching.bFactorOddComps G b u S T ≤
              (∑ v ∈ S, b v) + ∑ v ∈ T,
                ∑ e ∈ DATG.Core.BlossomMatching.incidentEdges G v \
                  DATG.Core.BlossomMatching.betweenEdges G S {v}, u e) ∧
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        {M : ℕ} (cert : DATG.Core.FlagSOS.FlagSOSCert K M)
        {V : Type*} [Fintype V] (G : DATG.Core.Coverage.Digraph V),
        0 ≤ (cert.blocks.map fun B => B.evalBlock G).sum) ∧
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        {M : ℕ} (cert : DATG.Core.FlagSOS.FlagSOSCert K M)
        {V : Type*} [Fintype V] (G : DATG.Core.Coverage.Digraph V),
        DATG.Core.FlagSOS.SatisfiesTheory cert.theory G → M ≤ Fintype.card V →
        cert.gamma -
            (cert.blocks.map fun B => B.overlapBound / ((Fintype.card V - B.k : ℕ) : K)).sum ≤
          ∑ H : DATG.Core.FlagSOS.FinDigraph M,
            cert.target H * (DATG.Core.FlagSOS.indDensity H.toDigraph G : K)) ∧
    (∀ {V : Type*} [Fintype V] (G : DATG.Core.Coverage.Digraph V),
        DATG.Core.FlagSOS.IsSimpleUndirected G → 3 ≤ Fintype.card V →
        (1 : ℚ) / 4 - 9 / (2 * (Fintype.card V : ℚ)) ≤
          DATG.Core.FlagSOS.indDensity DATG.Core.FlagSOS.triFin.toDigraph G +
            DATG.Core.FlagSOS.indDensity DATG.Core.FlagSOS.antiTriFin.toDigraph G) ∧
    (∀ {V : Type*} [Fintype V] (G : DATG.Core.Coverage.Digraph V),
        DATG.Core.FlagSOS.IsSimpleUndirected G → DATG.Core.FlagSOS.IsTriangleFree G →
        2 ≤ Fintype.card V →
        2 * (DATG.Core.FlagSOS.edgeCount G : ℚ) / (Fintype.card V : ℚ) ^ 2 ≤ 1 / 2 ∧
          DATG.Core.FlagSOS.indDensity DATG.Core.FlagSOS.edgeFin.toDigraph G ≤
            1 / 2 + 1 / (2 * ((Fintype.card V : ℚ) - 1))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {A : Matrix V V ℝ} (hA : A.IsHermitian) {d : ℝ},
        0 < d → (∀ v : V, ∑ u : V, A v u = d) →
        DATG.Core.SpectralGap.minEig hA < 0 →
        ∀ {S : Finset V}, (∀ u ∈ S, ∀ v ∈ S, A u v = 0) →
        (S.card : ℝ) ≤ (Fintype.card V : ℝ) * (-DATG.Core.SpectralGap.minEig hA) /
          (d - DATG.Core.SpectralGap.minEig hA)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (D : DATG.Core.Coverage.Digraph V) {d : ℕ},
        (∀ v : V, (D.outN {v}).card = d) → (∀ v : V, (D.inN {v}).card = d) →
        ∀ S T : Finset V,
          |(DATG.Core.SpectralGap.arcCount D S T : ℝ) -
              (d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ)| ≤
            DATG.Core.SpectralGap.secondSingularVal (DATG.Core.SpectralPerron.adjMatrix D) (d : ℝ) *
              Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
                (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
                (1 - (T.card : ℝ) / (Fintype.card V : ℝ)))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {W : Matrix V V ℝ} (_ : W.IsHermitian),
        (∀ u v : V, 0 ≤ W u v) → (∀ v : V, 0 < DATG.Core.SpectralGap.wdeg W v) →
        2 ≤ Fintype.card V →
        DATG.Core.SpectralGap.normAlgConn W / 2 ≤ DATG.Core.SpectralGap.cheegerConst W ∧
          DATG.Core.SpectralGap.cheegerConst W ≤
            Real.sqrt (2 * DATG.Core.SpectralGap.normAlgConn W)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ},
        DATG.Core.SpectralPerron.IsIrreducible P →
        (∀ u : V, ∑ v : V, P u v = 1) → 2 ≤ Fintype.card V →
        ∃ π : V → ℝ, (∀ v : V, 0 < π v) ∧ (∑ v : V, π v = 1) ∧ Pᵀ *ᵥ π = π ∧
          DATG.Core.SpectralGap.chungDirAlgConn P π / 2 ≤
            DATG.Core.SpectralGap.chungDirConductance P π ∧
          DATG.Core.SpectralGap.chungDirConductance P π ≤
            Real.sqrt (2 * DATG.Core.SpectralGap.chungDirAlgConn P π)) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
        M.eulerChar = 2 * (M.numComps : ℤ) - 2 * (M.genus : ℤ)) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D] {M : DATG.Core.PlanarDuality.CombMap D},
        M.numComps = 1 → M.IsPlanarMap → (∀ f : M.Face, 3 ≤ M.faceDeg f) →
        (M.numEdges : ℤ) ≤ 3 * (M.numVertices : ℤ) - 6) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
        M.IsPlanarMap → M.IsSimpleMap →
        ∃ c : M.Vertex → Fin 6, ∀ d : D, c (M.vertOf d) ≠ c (M.vertOf (M.α d))) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D] {M : DATG.Core.PlanarDuality.OrientedCombMap D},
        M.numComps = 1 → M.IsPlanarMap → ∀ k : ℕ,
        (∃ F : Fin k → Finset M.FwdDarts,
          (∀ i, M.IsFeedbackArcSet (F i)) ∧
          (∀ i j, i ≠ j → Disjoint (F i) (F j))) ↔
        (∃ J : Fin k → Finset M.FwdDarts,
          (∀ i, M.IsDualDijoin (J i)) ∧
          (∀ i j, i ≠ j → Disjoint (J i) (J j)))) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D] {M : DATG.Core.PlanarDuality.OrientedCombMap D},
        M.numComps = 1 → M.IsPlanarMap →
        M.tauFAS (fun _ => 1) = M.nuDicycle (fun _ => 1) ∧
        ∃ (F : Finset M.FwdDarts) (C : Fin F.card → Finset M.FwdDarts),
          M.IsFeedbackArcSet F ∧
          F.card = M.tauFAS (fun _ => 1) ∧
          (∀ i, M.IsSimpleDicycle (C i)) ∧
          (∀ i j, i ≠ j → Disjoint (C i) (C j))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {q r : ℕ}, 2 ≤ q →
        DATG.Targets.CH.QFree D q → (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        10000 * q * r ≤ 13863 * Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {q d : ℕ}, 3 ≤ q →
        DATG.Targets.CH.QFree D q →
        (∀ v : V, (D.outN {v}).card = d) → (∀ v : V, (D.inN {v}).card = d) →
        DATG.Core.SpectralGap.secondSingularVal (DATG.Core.SpectralPerron.adjMatrix D) (d : ℝ) ≤
          (1 / 2 : ℝ) * (d : ℝ) →
        q * d + 1 ≤ Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {r : ℕ},
        DATG.Targets.CH.QFree D 3 → (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        2500 * r ≤ 897 * Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {k r : ℕ}, 1 ≤ k →
        DATG.Targets.CH.QFree D (3 * k) → (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        3 * (3 * k) * r ≤ 4 * Fintype.card V) ∧
    (∀ {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
        (D : DATG.Core.CutFlow.MultiDigraph V A),
        DATG.Targets.Woodall.ExactK3.NoDigons D →
        DATG.Targets.Woodall.ExactK3.IsDegenerate
          (DATG.Targets.Woodall.ExactK3.underlyingSimpleGraph D) 3 →
        DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS D) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D]
        (M : DATG.Core.PlanarDuality.OrientedCombMap D),
        M.numComps = 1 → M.IsPlanarMap →
        ∀ (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e),
        DATG.Targets.Woodall.ExactK3.NoDigons
          (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) →
        DATG.Targets.Woodall.ExactK3.TriangleFree
          (DATG.Targets.Woodall.ExactK3.underlyingSimpleGraph
            (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop)) →
        (∃ F : Fin 3 → Finset M.FwdDarts,
          (∀ i, M.IsFeedbackArcSet (F i)) ∧
          (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
        (∃ J : Fin 3 → Finset M.FwdDarts,
          (∀ i, M.IsDualDijoin (J i)) ∧
          (∀ i j, i ≠ j → Disjoint (J i) (J j)))) ∧
    (∀ {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
        (D : DATG.Core.CutFlow.MultiDigraph V A) (J₁ : Finset A),
        DATG.Core.CutFlow.IsDijoin D J₁ →
        (∀ U : Finset V, DATG.Core.CutFlow.IsDicutShore D U →
          2 ≤ ((DATG.Core.CutFlow.dicut D U) \ J₁).card) →
        (DATG.Targets.Woodall.ExactK3.bridgeComps
          ({ src := fun a : {a : A // a ∉ J₁} => D.src a.1
             tgt := fun a : {a : A // a ∉ J₁} => D.tgt a.1
             loopless := fun a => D.loopless a.1 } :
            DATG.Core.CutFlow.MultiDigraph V {a : A // a ∉ J₁})).card ≤ 2 →
        DATG.Core.CutFlow.HasDijoinPacking D (fun _ => 1) 3) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.Coverage.Digraph V) {d : ℕ}, 5 ≤ d → d ≤ 8 →
        D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ d) →
        (∀ v : V, ((DATG.Targets.ES.AsymmetricIndegreeEight.asymCov D).inN {v}).card ≤ 5) →
        DATG.Targets.ES.AsymmetricIndegreeEight.NoShortAsymCycleFive D d →
        ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (H : DATG.Core.Coverage.Digraph V),
        (∀ v : V, (H.inN {v}).card ≤ 2) →
        H.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ H.gammaCov) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (T : DATG.Core.Coverage.Digraph V), T.IsTournament →
        ∀ (f : V → ℝ), (∀ v : V, 0 ≤ f v) → (∑ v : V, f v = 1) →
        ∃ q : V, T.IsKing q ∧
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ v : V, (f v) ^ 2) ≤ ∑ u ∈ T.closedIn {q}, f u ∧
          (1 / 2 : ℝ) < ∑ u ∈ T.closedIn {q}, f u) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.HoleRotation.Digraph V), D.IsOriented →
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.HasPrivateArc D →
        ∀ c : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → ℕ,
        2 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3W D c ≤
          3 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3W D c) ∧
    (∀ {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
        G.CliqueFree 3 → (∀ v : W, G.degree v ≤ 3) →
        5 * Fintype.card W ≤ 14 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.indepNum G) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.HoleRotation.Digraph V), D.IsOriented →
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.MultLeTwo D →
        2 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
          3 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.HoleRotation.Digraph V), D.IsOriented →
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.MultLeTwo D →
        5 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauStarC3 D ≤
          7 * (DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D : ℝ)) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D]
        (M : DATG.Core.PlanarDuality.OrientedCombMap D) [Nonempty M.Vertex],
        M.numComps = 1 → M.IsPlanarMap →
        ∀ (hS : M.IsSimpleMap) (col : M.Vertex → Fin 3),
        (∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e)) →
        DATG.Core.DirectedTreewidth.HasRandomDAG
          (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS) (5 / 12) ∧
        (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).HasFracAcyclicCover (12 / 5)) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D]
        (M : DATG.Core.PlanarDuality.OrientedCombMap D) [Nonempty M.Vertex],
        M.numComps = 1 → M.IsPlanarMap →
        ∀ (hS : M.IsSimpleMap) (col : M.Vertex → Fin 3),
        (∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e)) →
        (∀ u₁ u₂ u₃ u₄ : M.Vertex,
          (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).adj u₁ u₂ →
          (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).adj u₂ u₃ →
          (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).adj u₃ u₄ →
          (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).adj u₄ u₁ →
          ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄)) →
        DATG.Core.DirectedTreewidth.HasRandomDAG
          (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS) (1 / 2) ∧
        (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).HasFracAcyclicCover 2) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {L : Matrix V V ℝ},
        DATG.Core.SignedSupport.IsMinimalPosSupport L →
        IsUnit L.det ∧ ∃ B : Matrix V V ℝ, L * B = 1 ∧ B * L = 1 ∧ ∀ i j : V, 0 ≤ B i j) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {L B D : Matrix V V ℝ},
        L * B = 1 → B * L = 1 → (∀ i j, 0 ≤ B i j) → (∀ i j, 0 ≤ D i j) →
        (DATG.Core.SignedSupport.HasStrictPosWitness (L - D) ↔
          DATG.Core.SpectralPerron.perronRoot (B * D) < 1)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {K : Finset V} {w : V → ℝ},
        (∀ i j : V, 0 ≤ M i j) → (∀ i ∈ K, 0 < M i i) → (∀ j ∈ Kᶜ, 0 ≤ w j) →
        (∃ (zStar lamStar : V → ℝ),
          DATG.Core.SignedSupport.IsReplacement M K w zStar ∧
          DATG.Core.SignedSupport.IsShoreDualPacking M K lamStar ∧
          ∑ i ∈ K, zStar i = ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j) ∧
        DATG.Core.SignedSupport.minReplacementCost M K w =
          DATG.Core.SignedSupport.maxShorePackingVal M K w) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {q d : ℕ}, 3 ≤ q → 1 ≤ d →
        ∀ (D : DATG.Core.Coverage.Digraph V), DATG.Core.GaloisResidual.QFree D q →
        ∀ (w p : V → ℝ), (∀ x, 0 ≤ w x) → (∀ x, 0 ≤ p x) →
        ∀ (K : Fin (q * d + 1) → Finset V), (Pairwise fun i j => Disjoint (K i) (K j)) →
        (∀ x : V, w x + (q : ℝ) * DATG.Core.MeasuredStability.mass w
          (DATG.Core.MeasuredStability.outNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32) →
        (∀ x : V, p x + (q : ℝ) * DATG.Core.MeasuredStability.mass p
          (DATG.Core.MeasuredStability.inNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32) →
        (∀ i, 1 - DATG.Core.MeasuredStability.cleanupEta q d ≤
          DATG.Core.MeasuredStability.mass w (K i) ∧
          DATG.Core.MeasuredStability.mass w (K i) ≤
            1 + DATG.Core.MeasuredStability.cleanupEta q d) →
        (∀ i, 1 - DATG.Core.MeasuredStability.cleanupEta q d ≤
          DATG.Core.MeasuredStability.mass p (K i) ∧
          DATG.Core.MeasuredStability.mass p (K i) ≤
            1 + DATG.Core.MeasuredStability.cleanupEta q d) →
        DATG.Core.MeasuredStability.mass w (Finset.univ \ Finset.univ.biUnion K) ≤
          DATG.Core.MeasuredStability.cleanupEta q d →
        DATG.Core.MeasuredStability.mass p (Finset.univ \ Finset.univ.biUnion K) ≤
          DATG.Core.MeasuredStability.cleanupEta q d →
        (∀ i j, DATG.Core.MeasuredStability.CyclicIntervalRel (q * d + 1) d i j →
          ∀ u ∈ K i, DATG.Core.MeasuredStability.mass w
            (K j \ DATG.Core.MeasuredStability.outNbhd D u) ≤
            DATG.Core.MeasuredStability.cleanupEta q d) →
        (∀ i j, DATG.Core.MeasuredStability.CyclicIntervalRel (q * d + 1) d i j →
          ∀ v ∈ K j, DATG.Core.MeasuredStability.mass w
            (K i \ DATG.Core.MeasuredStability.inNbhd D v) ≤
            DATG.Core.MeasuredStability.cleanupEta q d) →
        (∀ i j, DATG.Core.MeasuredStability.CyclicIntervalRel (q * d + 1) d i j →
          ∀ u ∈ K i, DATG.Core.MeasuredStability.mass p
            (K j \ DATG.Core.MeasuredStability.outNbhd D u) ≤
            DATG.Core.MeasuredStability.cleanupEta q d) →
        (∀ i j, DATG.Core.MeasuredStability.CyclicIntervalRel (q * d + 1) d i j →
          ∀ v ∈ K j, DATG.Core.MeasuredStability.mass p
            (K i \ DATG.Core.MeasuredStability.inNbhd D v) ≤
            DATG.Core.MeasuredStability.cleanupEta q d) →
        (q = 3 → ∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ 1 / 16) →
        ∃ label : V → Fin (q * d + 1),
          (∀ i, ∀ u ∈ K i, label u = i) ∧
          (∀ x y : V, D.adj x y → label x ≠ label y →
            DATG.Core.MeasuredStability.CyclicIntervalRel (q * d + 1) d (label x) (label y))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) {q : ℤ}, 2 ≤ q →
        IsUnit (((1 : Matrix V V ℤ) + q • A - DATG.Core.SignedSupport.allOnes).map
          (Int.cast : ℤ → ℝ)).det →
        (∀ i j : V, (0 : ℝ) ≤ (((1 : Matrix V V ℤ) + q • A - DATG.Core.SignedSupport.allOnes).map
          (Int.cast : ℤ → ℝ))⁻¹ i j) →
        ∀ {i j : V}, i ≠ j →
        (0 : ℝ) < (((1 : Matrix V V ℤ) + q • A - DATG.Core.SignedSupport.allOnes).map
          (Int.cast : ℤ → ℝ))⁻¹ i j) ∧
    (∀ {q : ℕ}, 2 ≤ q →
        (DATG.Targets.CH.SignedInverseAndStability.UniversalCH q ↔
          DATG.Targets.CH.SignedInverseAndStability.UniversalCHAdditiveError q) ∧
        (DATG.Targets.CH.SignedInverseAndStability.UniversalCH q ↔
          DATG.Targets.CH.SignedInverseAndStability.UniversalCHSublinearError q) ∧
        (DATG.Targets.CH.SignedInverseAndStability.UniversalCH q ↔
          DATG.Targets.CH.SignedInverseAndStability.UniversalWeightedCH q)) ∧
    (∀ {q : ℕ}, 2 ≤ q →
        (DATG.Targets.CH.SignedInverseAndStability.UniversalCH q ↔
          ¬ ∃ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)),
            0 < n ∧ DATG.Core.GaloisResidual.QFree D q ∧
            IsUnit (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D q).det ∧
            ∀ i j : Fin n, 0 ≤ (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D q)⁻¹ i j)) ∧
    (DATG.Targets.CH.SignedInverseAndStability.UniversalCH 2 ∧
        DATG.Targets.CH.SignedInverseAndStability.UniversalWeightedCH 2) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V},
        DATG.Core.GaloisResidual.QFree D 3 →
        DATG.Core.SignedSupport.IsMinimalPosSupport
          (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D 3) →
        let B : Matrix V V ℝ := (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D 3)⁻¹
        let u : V → ℝ := B *ᵥ fun _ => 1
        let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
        let T : ℝ := ∑ i : V, u i
        2 ≤ ∑ i : V, |v i - u i| ∧
        (∃ j : V, u j + 3 * DATG.Core.MeasuredStability.mass u
            (DATG.Core.MeasuredStability.inNbhd D j) ≤ T - 2 ∧
          1 ≤ DATG.Core.MeasuredStability.mass u
            (DATG.Core.MeasuredStability.outNbhd D j) -
            DATG.Core.MeasuredStability.mass u
              (DATG.Core.MeasuredStability.inNbhd D j)) ∧
        (∃ k : V, v k + 3 * DATG.Core.MeasuredStability.mass v
            (DATG.Core.MeasuredStability.outNbhd D k) ≤ T - 2 ∧
          1 ≤ DATG.Core.MeasuredStability.mass v
            (DATG.Core.MeasuredStability.inNbhd D k) -
            DATG.Core.MeasuredStability.mass v
              (DATG.Core.MeasuredStability.outNbhd D k)) ∧
        2 < T) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V) {q : ℕ},
        2 ≤ q →
        ∀ w : V → ℝ, (∑ v : V, w v) ≠ 0 →
        DATG.Targets.CH.SignedInverseAndStability.chLoadMat D q *ᵥ w =
          (fun _ => ∑ v : V, w v) →
        Fintype.card V ≡ 1 [MOD q] ∧ ∀ v : V, w v ≠ 0) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V} {q : ℕ},
        2 ≤ q → ∀ {v : V} {A B : Finset V},
        DATG.Targets.CH.SignedInverseAndStability.IsOneSum D v A B →
        DATG.Targets.CH.SignedInverseAndStability.HereditaryWeightedCH (D.induce (insert v A)) q →
        DATG.Targets.CH.SignedInverseAndStability.HereditaryWeightedCH (D.induce (insert v B)) q →
        DATG.Targets.CH.SignedInverseAndStability.HereditaryWeightedCH D q ∧
        DATG.Targets.CH.SignedInverseAndStability.WeightedCH D q) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V},
        DATG.Core.GaloisResidual.QFree D 3 →
        DATG.Core.SignedSupport.IsMinimalPosSupport
          (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D 3) →
        let B := (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D 3)⁻¹
        let u : V → ℝ := B *ᵥ fun _ => 1
        let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
        let T : ℝ := ∑ i : V, u i
        let w : V → ℝ := fun x => (4 / T) * u x
        let p : V → ℝ := fun x => (4 / T) * v x
        ¬ ∃ K : Fin 4 → Finset V,
          (Pairwise fun i j => Disjoint (K i) (K j)) ∧
          (∀ i, 1 - DATG.Core.MeasuredStability.cleanupEta 3 1 ≤
              DATG.Core.MeasuredStability.mass w (K i) ∧
            DATG.Core.MeasuredStability.mass w (K i) ≤
              1 + DATG.Core.MeasuredStability.cleanupEta 3 1) ∧
          (Finset.univ \ Finset.univ.biUnion K).Nonempty ∧
          DATG.Core.MeasuredStability.mass w (Finset.univ \ Finset.univ.biUnion K) ≤
            DATG.Core.MeasuredStability.cleanupEta 3 1 ∧
          (∀ i j, DATG.Core.MeasuredStability.CyclicIntervalRel 4 1 i j →
            ∀ x ∈ K i, DATG.Core.MeasuredStability.mass w
              (K j \ DATG.Core.MeasuredStability.outNbhd D x) ≤
              DATG.Core.MeasuredStability.cleanupEta 3 1) ∧
          (∀ i j, DATG.Core.MeasuredStability.CyclicIntervalRel 4 1 i j →
            ∀ y ∈ K j, DATG.Core.MeasuredStability.mass w
              (K i \ DATG.Core.MeasuredStability.inNbhd D y) ≤
              DATG.Core.MeasuredStability.cleanupEta 3 1) ∧
          (∀ i j, DATG.Core.MeasuredStability.CyclicIntervalRel 4 1 i j →
            ∀ x ∈ K i, DATG.Core.MeasuredStability.mass p
              (K j \ DATG.Core.MeasuredStability.outNbhd D x) ≤
              DATG.Core.MeasuredStability.cleanupEta 3 1) ∧
          (∀ x ∈ Finset.univ \ Finset.univ.biUnion K,
            (DATG.Core.MeasuredStability.visOut D w K
                (DATG.Core.MeasuredStability.cleanupEta 3 1) x = {0, 2} ∧
              DATG.Core.MeasuredStability.visIn D p K
                (DATG.Core.MeasuredStability.cleanupEta 3 1) x = {0, 2}) ∨
            (DATG.Core.MeasuredStability.visOut D w K
                (DATG.Core.MeasuredStability.cleanupEta 3 1) x = {1, 3} ∧
              DATG.Core.MeasuredStability.visIn D p K
                (DATG.Core.MeasuredStability.cleanupEta 3 1) x = {1, 3}))) ∧
    (let G := DATG.Targets.CH.SignedInverseAndStability.circCycle 13
     let H := DATG.Targets.CH.SignedInverseAndStability.circ134 13
     DATG.Core.GaloisResidual.Subdigraph G H ∧
     DATG.Core.GaloisResidual.QFree G 3 ∧
     DATG.Core.GaloisResidual.QFree H 3 ∧
     (∀ i : Fin 13, DATG.Core.GaloisResidual.galoisResidualSet G H i =
       {i, DATG.Core.MeasuredStability.cycShift i 3}) ∧
     DATG.Core.GaloisResidual.galoisResidualExpand G H = H ∧
     (∀ i : Fin 13,
       let R := DATG.Core.GaloisResidual.galoisResidualSet G H i
       let b1 := DATG.Core.GaloisResidual.expansion G R
       let b2 := (DATG.Core.GaloisResidual.reachBall G 2 R \
         DATG.Core.GaloisResidual.closedOut G R).card
       let b3 := (DATG.Core.GaloisResidual.reachBall G 3 R \
         DATG.Core.GaloisResidual.reachBall G 2 R).card
       b1 = 2 ∧ b2 = 2 ∧ b3 = 1 ∧ b2 + b3 = 3 ∧ b2 + b3 < 2 * b1)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ},
        DATG.Core.SchurMonotonicity.IsInvNonneg M → ∀ (S : Finset V),
        IsUnit (DATG.Core.SignedSupport.principalSub M Sᶜ).det →
        DATG.Core.SchurMonotonicity.IsInvNonneg (DATG.Core.SchurMonotonicity.schurComp M S)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ},
        IsUnit M.det → ∀ (S : Finset V),
        IsUnit (DATG.Core.SignedSupport.principalSub M Sᶜ).det →
        (∀ i j : V, i ≠ j → 0 < M⁻¹ i j) →
        ∀ i j : {x : V // x ∈ S}, i ≠ j →
          0 < (DATG.Core.SchurMonotonicity.schurComp M S)⁻¹ i j) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ},
        DATG.Core.SchurMonotonicity.IsZMatrix M →
        (DATG.Core.SchurMonotonicity.IsInvNonneg M ↔
          ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) ∧
        (DATG.Core.SchurMonotonicity.IsInvNonneg M ↔
          DATG.Core.SignedSupport.HasStrictPosWitness M) ∧
        (DATG.Core.SchurMonotonicity.IsInvNonneg M ↔
          ∀ S : Finset V, S.Nonempty →
            DATG.Core.SchurMonotonicity.IsInvNonneg (DATG.Core.SignedSupport.principalSub M S)) ∧
        (DATG.Core.SchurMonotonicity.IsInvNonneg M ↔
          ∀ S : Finset V, S.Nonempty → 0 < (DATG.Core.SignedSupport.principalSub M S).det)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {M P Q : Matrix V V ℝ},
        DATG.Core.SchurMonotonicity.IsRegularSplitting M P Q →
        (DATG.Core.SchurMonotonicity.IsInvNonneg M ↔
          DATG.Core.SignedSupport.HasStrictPosWitness M) ∧
        (DATG.Core.SchurMonotonicity.IsInvNonneg M ↔
          DATG.Core.SpectralPerron.perronRoot (P⁻¹ * Q) < 1) ∧
        (DATG.Core.SpectralPerron.perronRoot (P⁻¹ * Q) =
          DATG.Core.SpectralPerron.perronRoot (Q * P⁻¹)) ∧
        (DATG.Core.SchurMonotonicity.IsInvNonneg M ↔
          ∀ i j : V, Filter.Tendsto (fun k : ℕ => ((P⁻¹ * Q) ^ k) i j) Filter.atTop (nhds 0))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : DATG.Core.Coverage.Digraph V) {r q : ℕ},
        1 ≤ r → (∀ v : V, r ≤ DATG.Core.LayeredGirth.outDeg G v) →
        2 * r - 2 ≤ q → DATG.Core.GaloisResidual.QFree G q →
        r * q + 1 ≤ Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : DATG.Core.Coverage.Digraph V) {w : V → ℝ},
        (∀ v, 0 ≤ w v) → 0 < DATG.Core.LayeredGirth.totalWeight w →
        ∀ {r : ℝ}, 0 < r → (∀ v, 0 < w v → r ≤ DATG.Core.LayeredGirth.wOutDeg G w v) →
        ∃ m : ℕ, 1 ≤ m ∧
          (m : ℝ) ≤ DATG.Core.LayeredGirth.totalWeight w / r +
            6 * Real.sqrt (DATG.Core.LayeredGirth.totalWeight w / r) + 37 ∧
          DATG.Core.GaloisResidual.HasCycleOfLen G m) ∧
    (∀ {V : Type*} [Fintype V] [Nonempty V]
        (G : DATG.Core.Coverage.Digraph V) {q t : ℕ},
        DATG.Core.GaloisResidual.QFree G q → 1 ≤ t → 2 * t ≤ q →
        ∀ {w : V → ℝ}, (∀ v, 0 ≤ w v) →
        ∃ u : V,
          DATG.Core.LayeredGirth.wSet w (DATG.Core.LayeredGirth.outBall G u t \ {u}) ≤
            DATG.Core.LayeredGirth.wSet w
              (DATG.Core.LayeredGirth.outBall G u (2 * t) \ DATG.Core.LayeredGirth.outBall G u t) ∧
          2 * DATG.Core.LayeredGirth.wSet w (DATG.Core.LayeredGirth.outBall G u t \ {u}) ≤
            DATG.Core.LayeredGirth.wSet w (DATG.Core.LayeredGirth.outBall G u (2 * t) \ {u})) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (D : DATG.Core.Coverage.Digraph V),
        D.IsStronglyConnected ↔ DATG.Core.DirectedConnectivity.HasEarDecomp D) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (D : DATG.Core.Coverage.Digraph V) {s t : V},
        s ≠ t → ¬ D.adj s t → ∀ (k : ℕ),
        (∃ P : Fin k → List V, DATG.Core.DirectedConnectivity.IsInternallyDisjointPaths D s t k P) ↔
          ∀ W : Finset V, DATG.Core.DirectedConnectivity.IsSTVertexSep D s t W → k ≤ W.card) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : DATG.Core.DirectedConnectivity.CapDigraph V) (z : V),
        (∀ w : V, DATG.Core.DirectedConnectivity.outCap G w =
          DATG.Core.DirectedConnectivity.inCap G w) →
        ∃ G' : DATG.Core.DirectedConnectivity.CapDigraph V,
          DATG.Core.DirectedConnectivity.inCap G' z = 0 ∧
          DATG.Core.DirectedConnectivity.outCap G' z = 0 ∧
          (∀ w : V, DATG.Core.DirectedConnectivity.outCap G' w =
            DATG.Core.DirectedConnectivity.inCap G' w) ∧
          ∀ x y : V, x ≠ z → y ≠ z → x ≠ y →
            DATG.Core.DirectedConnectivity.localArcConn G' x y =
              DATG.Core.DirectedConnectivity.localArcConn G x y) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        {M : Matrix V V ℝ} {a b : V} {A B : Finset V},
        (∀ i j : V, 0 ≤ M i j) → (∀ i ∈ insert a (insert b A), 0 < M i i) →
        DATG.Core.DirectedConnectivity.IsTwoCutBlockMatrix M a b A B →
        ∀ {w : V → ℝ}, (∀ j ∈ B, 0 ≤ w j) →
        let K : Finset V := insert a (insert b A)
        ∃ (zStar : V → ℝ) (lamA lamB : ℝ),
          DATG.Core.SignedSupport.IsReplacement M K w zStar ∧
          0 ≤ lamA ∧ 0 ≤ lamB ∧
          (∀ j ∈ K, lamA * M a j + lamB * M b j ≤ 1) ∧
          DATG.Core.SignedSupport.minReplacementCost M K w = ∑ i ∈ K, zStar i ∧
          ∑ i ∈ K, zStar i = lamA * (∑ j ∈ B, M a j * w j) + lamB * (∑ j ∈ B, M b j * w j)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : DATG.Core.Coverage.Digraph V) {ε : ℝ}, 0 < ε →
        ∀ {m₀ : ℕ}, 1 ≤ m₀ → m₀ ≤ Fintype.card V →
        ∃ P : Finpartition (Finset.univ : Finset V),
          P.IsEquipartition ∧ m₀ ≤ P.parts.card ∧
          P.parts.card ≤ DATG.Core.RegularityStability.multiRegBound 2 ε m₀ ∧
          (((P.parts ×ˢ P.parts).filter
              (fun p => ¬ (DATG.Core.RegularityStability.IsKernelRegular
                  (DATG.Core.RegularityStability.dirKernel G) ε p.1 p.2 ∧
                DATG.Core.RegularityStability.IsKernelRegular
                  (DATG.Core.RegularityStability.dirKernel G) ε p.2 p.1))).card : ℝ) ≤
            ε * (P.parts.card : ℝ) ^ 2 ∧
          (∑ p ∈ (P.parts ×ˢ P.parts).filter
              (fun p => ¬ (DATG.Core.RegularityStability.IsKernelRegular
                  (DATG.Core.RegularityStability.dirKernel G) ε p.1 p.2 ∧
                DATG.Core.RegularityStability.IsKernelRegular
                  (DATG.Core.RegularityStability.dirKernel G) ε p.2 p.1)),
              (p.1.card : ℝ) * (p.2.card : ℝ)) ≤
            ε * (Fintype.card V : ℝ) ^ 2) ∧
    (∀ {q : ℕ}, 3 ≤ q → ∀ {δ : ℝ}, 0 < δ →
        ∃ η : ℝ, 0 < η ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : DATG.Core.Coverage.Digraph V),
            (∀ m, 2 ≤ m → m ≤ q →
              (DATG.Core.RegularityStability.simpleDirCycleCount G m : ℝ) <
                η * (Fintype.card V : ℝ) ^ m) →
            ∃ G' : DATG.Core.Coverage.Digraph V,
              DATG.Core.GaloisResidual.Subdigraph G' G ∧
              ((DATG.Core.GaloisResidual.arcSet G \
                DATG.Core.GaloisResidual.arcSet G').card : ℝ) ≤
                δ * (Fintype.card V : ℝ) ^ 2 ∧
              DATG.Core.GaloisResidual.QFree G' q) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        DATG.Core.RegularityStability.IsTriangleFree G →
        (∀ v : V, 2 * Fintype.card V < 5 * DATG.Core.RegularityStability.sDeg G v) →
        DATG.Core.RegularityStability.IsBipartite G) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
        2 ≤ Fintype.card V → D.IsStronglyConnected →
        ∀ {x : V → ℝ}, (∀ v : V, 0 < x v) →
        let P := DATG.Targets.CH.ConnectivityAndStationary.weightBiasedMarkov D x
        let s : V → ℝ := fun i =>
          DATG.Core.MeasuredStability.mass x (DATG.Core.MeasuredStability.outNbhd D i)
        let t : V → ℝ := fun i =>
          DATG.Core.MeasuredStability.mass x (DATG.Core.MeasuredStability.inNbhd D i)
        let z : (V → ℝ) → V → ℝ := fun π i => π i / (x i * s i)
        ∃ π : V → ℝ, (∀ i : V, 0 < π i) ∧ (∑ i : V, π i = 1) ∧ Pᵀ *ᵥ π = π ∧
          (1 ≤ ∑ i : V, π i * (t i / s i)) ∧
          ((∑ i : V, π i * (t i / s i) = 1) ↔ ∀ i j : V, D.adj i j → z π j = z π i) ∧
          (∀ k : ℕ, 1 ≤ ∑ i : V, ∑ j : V, π i * (P ^ k) i j * (s j / s i))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V} {q : ℕ},
        2 ≤ q → DATG.Core.GaloisResidual.QFree D q →
        DATG.Targets.CH.ConnectivityAndStationary.NoShortAlternateWalk D q →
        DATG.Targets.CH.SignedInverseAndStability.HereditaryWeightedCH D q ∧
        (Nonempty V → DATG.Targets.CH.SignedInverseAndStability.WeightedCH D q)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
        DATG.Core.GaloisResidual.QFree D 3 →
        DATG.Core.SignedSupport.IsMinimalPosSupport
          (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D 3) →
        4 ≤ Fintype.card V ∧
        (∀ S : Finset V, S.card ≤ 2 →
          (DATG.Targets.CH.ConnectivityAndStationary.undirGraph (D.induce Sᶜ)).Connected)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V} {q : ℕ},
        2 ≤ q → DATG.Core.GaloisResidual.QFree D q →
        DATG.Targets.CH.ConnectivityAndStationary.K4MinorFree
          (DATG.Targets.CH.ConnectivityAndStationary.undirGraph D) →
        DATG.Targets.CH.SignedInverseAndStability.HereditaryWeightedCH D q ∧
        (Nonempty V → DATG.Targets.CH.SignedInverseAndStability.WeightedCH D q)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (D : DATG.Core.Coverage.Digraph V) {r q : ℕ},
        1 ≤ r → (∀ v : V, r ≤ (DATG.Core.MeasuredStability.outNbhd D v).card) →
        2 * r - 2 ≤ q → DATG.Core.GaloisResidual.QFree D q →
        q * r + 1 ≤ Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {q : ℝ} {x π : V → ℝ},
        (∀ i, 0 < x i) → (∀ i, (DATG.Core.MeasuredStability.outNbhd D i).Nonempty) →
        DATG.Core.StationaryQuadratic.loadMatrix D q *ᵥ x = (fun _ => 1) →
        (∀ i, 0 < π i) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
        let s := DATG.Core.StationaryQuadratic.outMass D x
        let m := DATG.Core.StationaryQuadratic.dualProb π s
        (DATG.Core.StationaryQuadratic.secondMarkov D q x)ᵀ *ᵥ m = m) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
        DATG.Core.GaloisResidual.IsOriented D → ∀ {x π : V → ℝ},
        (∀ i, 0 < x i) → (∀ i, (DATG.Core.MeasuredStability.outNbhd D i).Nonempty) →
        (∀ i, 0 < π i) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
        let s := DATG.Core.StationaryQuadratic.outMass D x
        let m := DATG.Core.StationaryQuadratic.dualProb π s
        let h := DATG.Core.StationaryQuadratic.normPotential π x s
        DATG.Core.StationaryQuadratic.powerScore D x h 2 =
          1 - DATG.Core.StationaryQuadratic.stationaryQuad D 3 m +
            (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
              if DATG.Core.StationaryQuadratic.NonEdge D i j
              then x i * x j * (h i - h j) ^ 2 else 0) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
        2 ≤ Fintype.card V → D.IsStronglyConnected → DATG.Core.GaloisResidual.IsOriented D →
        ∀ {x π : V → ℝ}, (∀ i, 0 < x i) →
        DATG.Core.StationaryQuadratic.loadMatrix D 3 *ᵥ x = (fun _ => 1) →
        (∀ i, 0 < π i) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
        DATG.Core.StationaryQuadratic.stationaryQuad D 3
          (DATG.Core.StationaryQuadratic.dualProb π (DATG.Core.StationaryQuadratic.outMass D x)) ≤ 1 →
        let s := DATG.Core.StationaryQuadratic.outMass D x
        let z := DATG.Core.StationaryQuadratic.dualPotential π x s
        let h := DATG.Core.StationaryQuadratic.normPotential π x s
        (1 ≤ ∑ i : V, x i) ∧
        (∀ φ : ℝ → ℝ, (∀ u, 0 < u → 0 < φ u) →
          (∀ u v, 0 < u → u ≤ v → φ u ≤ φ v) →
          (∀ u v, 0 < u → u ≤ v → φ v / v ≤ φ u / u) →
          0 ≤ DATG.Core.StationaryQuadratic.tiltedScore D x z φ) ∧
        (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
          0 ≤ DATG.Core.StationaryQuadratic.powerScore D x h β ∧
          0 ≤ DATG.Core.StationaryQuadratic.tiltedScore D x z (fun u => u ^ β)) ∧
        (0 ≤ DATG.Core.StationaryQuadratic.stationaryScore D x π)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
        2 ≤ Fintype.card V → D.IsStronglyConnected → DATG.Core.GaloisResidual.QFree D 3 →
        ∀ {X lam p : V → ℝ}, (∀ i, 0 < X i) → (∀ i, 0 ≤ lam i) → (∀ i, lam i ≤ 1) →
        (∀ i, lam i * X i + 3 * DATG.Core.StationaryQuadratic.outMass D X i = 1) →
        (∀ i, 0 < p i) → (∑ i : V, p i = 1) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D X)ᵀ *ᵥ p = p →
        let c : V → ℝ := fun i => lam i * X i
        let b : V → ℝ := fun i => (1 - c i)⁻¹
        let m : V → ℝ := fun i => p i * b i / ∑ j : V, p j * b j
        (4 * ∑ i : V, lam i * (m i) ^ 2 ≤ 1) ∧
        (4 * ∑ i : V, lam i * (m i) ^ 2 = 1 →
          Fintype.card V = 4 ∧ (∀ i : V, lam i = 1) ∧ (∀ i : V, X i = 1 / 4) ∧
          ∃ e : Fin 4 ≃ V, ∀ a b : Fin 4, D.adj (e a) (e b) ↔ b.val = (a.val + 1) % 4)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
        DATG.Core.GaloisResidual.QFree D 3 →
        ∀ {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ},
        DATG.Core.StationaryQuadratic.IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ →
        let a := DATG.Core.StationaryQuadratic.twoBlockA V₀ d₀₀
        let b := DATG.Core.StationaryQuadratic.twoBlockB V₁ d₁₁
        let p := DATG.Core.StationaryQuadratic.twoBlockP V₁ d₀₁
        let q := DATG.Core.StationaryQuadratic.twoBlockQ V₀ d₁₀
        let e := DATG.Core.StationaryQuadratic.twoBlockE V₀ V₁ d₀₁ d₁₀
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ e ∧
          max 0 (2 * p + q - 1) * max 0 (p + 2 * q - 1) ≤ a * b) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
        D.IsStronglyConnected → DATG.Core.GaloisResidual.QFree D 3 →
        ∀ {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ},
        DATG.Core.StationaryQuadratic.IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ →
        ∀ {x π : V → ℝ}, (∀ v, 0 < x v) →
        DATG.Core.StationaryQuadratic.loadMatrix D 3 *ᵥ x = (fun _ => 1) →
        (∀ v, 0 < π v) → (∑ v : V, π v = 1) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
        (2 * DATG.Core.StationaryQuadratic.incomingGap D x π ≤
          ((∑ v : V, x v) - 1) *
            DATG.Core.StationaryQuadratic.dualLambda π
              (DATG.Core.StationaryQuadratic.outMass D x)) ∧
        (DATG.Core.StationaryQuadratic.stationaryQuad D 3
          (DATG.Core.StationaryQuadratic.dualProb π
            (DATG.Core.StationaryQuadratic.outMass D x)) ≤ 1) ∧
        (1 ≤ ∑ v : V, x v) ∧
        (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
          0 ≤ DATG.Core.StationaryQuadratic.powerScore D x
            (DATG.Core.StationaryQuadratic.normPotential π x
              (DATG.Core.StationaryQuadratic.outMass D x)) β ∧
          0 ≤ DATG.Core.StationaryQuadratic.tiltedScore D x
            (DATG.Core.StationaryQuadratic.dualPotential π x
              (DATG.Core.StationaryQuadratic.outMass D x)) (fun u => u ^ β)) ∧
        (∀ φ : ℝ → ℝ, (∀ u > 0, 0 < φ u) →
          MonotoneOn φ (Set.Ioi 0) →
          AntitoneOn (fun u => φ u / u) (Set.Ioi 0) →
          0 ≤ DATG.Core.StationaryQuadratic.tiltedScore D x
            (DATG.Core.StationaryQuadratic.dualPotential π x
              (DATG.Core.StationaryQuadratic.outMass D x)) φ) ∧
        (0 ≤ DATG.Core.StationaryQuadratic.stationaryScore D x π ∧
          (DATG.Core.StationaryQuadratic.twoBlockP V₁ d₀₁ ≠
              DATG.Core.StationaryQuadratic.twoBlockQ V₀ d₁₀ →
            0 < DATG.Core.StationaryQuadratic.stationaryScore D x π))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V} {q : ℕ},
        3 ≤ q → 2 ≤ Fintype.card V → D.IsStronglyConnected → DATG.Core.GaloisResidual.QFree D q →
        ∀ {X lam p : V → ℝ}, (∀ i, 0 < X i) → (∀ i, 0 ≤ lam i) → (∀ i, lam i ≤ 1) →
        (∀ i, lam i * X i + (q : ℝ) * DATG.Core.StationaryQuadratic.outMass D X i = 1) →
        (∀ i, 0 < p i) → (∑ i : V, p i = 1) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D X)ᵀ *ᵥ p = p →
        let c : V → ℝ := fun i => lam i * X i
        let b : V → ℝ := fun i => (1 - c i)⁻¹
        let m : V → ℝ := fun i => p i * b i / ∑ j : V, p j * b j
        ((q + 1 : ℝ) * ∑ i : V, lam i * (m i) ^ 2 ≤ 1) ∧
        ((q + 1 : ℝ) * ∑ i : V, lam i * (m i) ^ 2 = 1 →
          Fintype.card V = q + 1 ∧ (∀ i : V, lam i = 1) ∧
          (∀ i : V, X i = 1 / ((q : ℝ) + 1)) ∧
          ∃ e : Fin (q + 1) ≃ V, ∀ a b : Fin (q + 1),
            D.adj (e a) (e b) ↔ b.val = (a.val + 1) % (q + 1))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ω : ℕ},
        1 ≤ ω → G.CliqueFree (ω + 1) →
        ∀ {m : V → ℝ}, (∀ i, 0 ≤ m i) → (∑ i : V, m i = 1) →
        ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) ≤ 1 - 1 / (ω : ℝ)) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
        M.IsPlanarMap → M.IsSimpleMap →
        ∃ c : M.Vertex → Fin 5, ∀ d : D, c (M.vertOf d) ≠ c (M.vertOf (M.α d))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        (∀ v : V, G.degree v = 3) → (∀ e ∈ G.edgeSet, ¬G.IsBridge e) →
        DATG.Core.BlossomMatching.HasPerfectMatching G) ∧
    (∀ {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
        G.CliqueFree 3 → (∀ v : W, G.degree v ≤ 3) →
        5 * Fintype.card W ≤ 14 * DATG.Core.IndependentSets.indepNum G) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D] {α : Type*} [DecidableEq α]
        (M : DATG.Core.PlanarDuality.CombMap D),
        M.IsPlanarMap → M.IsSimpleMap →
        (∃ φ : M.Vertex → Bool, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → φ u ≠ φ v) →
        ∀ (L : M.Vertex → Finset α), (∀ v : M.Vertex, 3 ≤ (L v).card) →
        ∃ c : M.Vertex → α,
          (∀ v : M.Vertex, c v ∈ L v) ∧
          (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → c u ≠ c v)) ∧
    (∀ {V : Type*} [DecidableEq V] (ℒ₁ ℒ₂ : Finset (Finset V)),
        DATG.Core.TotalUnimodularity.IsLaminar ℒ₁ →
        DATG.Core.TotalUnimodularity.IsLaminar ℒ₂ →
        DATG.Core.TotalUnimodularity.IsTotallyUnimodular
          (fun (r : {U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}) (v : V) =>
            match r with
            | Sum.inl U => if v ∈ U.1 then (1 : ℤ) else 0
            | Sum.inr U => if v ∈ U.1 then (1 : ℤ) else 0)) ∧
    (∀ {α : Type*} [Fintype α] [DecidableEq α]
        (M : DATG.Core.MatroidIntersection.FinMatroid α) (F : Finset α),
        Fintype.card α = 2 * M.rank Finset.univ →
        (∃ B₀ B₁ : Finset α, M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
          Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ) →
        F.card = 4 → M.rank F = 2 →
        DATG.Core.MatroidIntersection.IsGoodMatroid
          (DATG.Core.MatroidIntersection.matroidContract M F) →
        DATG.Core.MatroidIntersection.IsGoodMatroid M) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V) {Δ : ℕ},
        3 ≤ Δ → ∀ (T : Finset V),
        (∀ u ∈ T, ∀ v ∈ T, DATG.Core.HoleRotation.Digraph.undirReach D T u v) →
        (∀ v ∈ T, D.totDegOn T v = Δ) → Δ + 1 < T.card →
        ∃ col : V → Fin Δ, ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
        DATG.Core.GaloisResidual.QFree D 3 →
        ∀ {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ},
        DATG.Core.StationaryQuadratic.IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ →
        DATG.Targets.CH.SignedInverseAndStability.WeightedCH D 3) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {r : ℕ},
        DATG.Targets.CH.QFree D 3 → (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        200 * r ≤ 69 * Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {q r : ℕ},
        2 ≤ q → DATG.Targets.CH.QFree D q → (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        3 * q * r ≤ 4 * Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {D : DATG.Core.Coverage.Digraph V} {q r : ℕ},
        5800 ≤ q → DATG.Targets.CH.QFree D q → (∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) →
        25 * q * r ≤ 32 * Fintype.card V) ∧
    (∀ {α : Type*} [Fintype α] [DecidableEq α]
        (M : DATG.Core.MatroidIntersection.FinMatroid α),
        M.rank Finset.univ ≤ 4 →
        DATG.Targets.Woodall.Rank4And5.HasThreeBasePartition M →
        DATG.Targets.Woodall.Rank4And5.HasGoodBasisComplement M) ∧
    (∀ {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
        (D : DATG.Core.CutFlow.MultiDigraph V A),
        DATG.Core.CutFlow.HasDicut D →
        3 ≤ DATG.Core.CutFlow.tauDC D (fun _ => 1) →
        min (DATG.Core.CutFlow.rho 3 D (fun _ => 1))
            (DATG.Core.CutFlow.rho 3 D.rev (fun _ => 1)) ≤ 4 →
        3 ≤ DATG.Core.CutFlow.nuDJ D (fun _ => 1)) ∧
    (∀ {α : Type*} [Fintype α] [DecidableEq α]
        (M : DATG.Core.MatroidIntersection.FinMatroid α),
        M.rank Finset.univ = 5 →
        DATG.Targets.Woodall.Rank4And5.HasThreeBasePartition M →
        ∀ (F : Finset α), 1 ≤ M.rank F → M.rank F ≤ 4 → F.card = 3 * M.rank F →
        DATG.Targets.Woodall.Rank4And5.HasGoodBasisComplement M) ∧
    (DATG.Targets.Woodall.Rank4And5.G012Map.IsPlanarMap ∧
      DATG.Targets.Woodall.Rank4And5.G012Map.IsSimpleMap ∧
      DATG.Targets.Woodall.Rank4And5.G012Map.numVertices = 36 ∧
      DATG.Targets.Woodall.Rank4And5.G012Map.numEdges = 102 ∧
      DATG.Targets.Woodall.Rank4And5.G012Map.numFaces = 68 ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS DATG.Targets.Woodall.Rank4And5.G012 ∧
      ¬ ∃ J : Finset (Fin 102),
        DATG.Targets.Woodall.ExactK3.IsFAS DATG.Targets.Woodall.Rank4And5.G012 J ∧
        DATG.Core.MatroidIntersection.IsForest DATG.Targets.Woodall.Rank4And5.G012 J ∧
        DATG.Targets.Woodall.Rank4And5.IsP2Free DATG.Targets.Woodall.Rank4And5.G012 J) ∧
    (∀ (d k : ℕ), 2 ≤ d → 1 ≤ k →
        (DATG.Targets.ES.ClosuresAndPaper2Complete.kautzDigraph d k).HasHalfCovGe
          ((2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1))) ∧
        (1 / 2 : ℝ) < (2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1)) ∧
        (1 / 2 : ℝ) < (DATG.Targets.ES.ClosuresAndPaper2Complete.kautzDigraph d k).gammaHalfCov) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (D : DATG.Core.HoleRotation.Digraph V)
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2)],
        D.IsSinkFree →
        DATG.Core.DirectedTreewidth.IsPartialKTree
          (DATG.Core.DirectedTreewidth.digraphUnderlying D.asym) 4 →
        (DATG.Core.Bridges.hrToCov D).HasCovGe (3 / 7 : ℝ) ∧
        (3 / 7 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
        (3 / 7 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (4 / 7 : ℝ) ∧
        7 * (DATG.Core.Bridges.hrToCov D).q2 ≤ 4 * Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
        D.IsOriented →
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.ExactTwoReg D →
        (∀ e ∈ (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triangleAdjGraph D).edgeSet,
          ¬(DATG.Targets.Tuza.OrientedTuzaThreeHalves.triangleAdjGraph D).IsBridge e) →
        5 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
          7 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V} {q : ℕ},
        2 ≤ q → DATG.Targets.NL.Paper1Complete.QFree D q →
        DATG.Targets.NL.Paper1Complete.IsOuterplanar
          (DATG.Core.DirectedTreewidth.digraphUnderlying D) →
        DATG.Core.DirectedTreewidth.HasRandomDAG D ((q : ℝ) / ((q : ℝ) + 1)) ∧
        D.HasFracAcyclicCover (((q : ℝ) + 1) / (q : ℝ))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
        D.IsOriented →
        DATG.Targets.NL.Paper1Complete.LdimLeOne (DATG.Targets.NL.Paper1Complete.outSystem D) →
        ∃ col : V → Fin 2, D.IsAcyclicColoring 2 col) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro V _ _ H hH x q hx hqs hqn hedge htri
    exact DATG.Core.DirectedTreewidth.twoTree_consistent_forest_distribution
      hH x q hx hqs hqn hedge htri
  · intro V _ _ k p b hk Inv h_init h_valid h_ext D hOr hpk
    exact DATG.Core.DirectedTreewidth.kTree_cliqueExtension_dicoloring
      hk Inv h_init h_valid h_ext hOr hpk
  · intro V _ _ D V₁ V₂ z hz1 hz2 hinter hcross p hp hp1 h1 h2
    exact DATG.Core.DirectedTreewidth.cutVertex_randomDAG_gluing
      D V₁ V₂ z hz1 hz2 hinter hcross hp hp1 h1 h2
  · intro V _ _ D hOr h4
    exact DATG.Targets.NL.PartialFourTrees.partialFourTree_vecChiF_le_seven_thirds hOr h4
  · intro V _ _ D hOr a b c hab hbc hca h2 hFindep
    exact DATG.Targets.NL.PartialFourTrees.cyclic_threeApex_indepF_7_3
      hOr hab hbc hca h2 hFindep
  · intro V _ _ _ D hOr c hacyc hmad
    exact DATG.Targets.NL.PartialFourTrees.mad_le_five_42_17 hOr c hacyc hmad
  · intro V _ _ G
    exact DATG.Core.BlossomMatching.tutte_berge_formula G
  · intro V _ _ G x
    exact DATG.Core.BlossomMatching.mem_conv_matchings_iff_inBlossomPolytope G x
  · intro V _ _ G w hw
    exact DATG.Core.BlossomMatching.edmonds_weighted_blossom_duality G hw
  · intro V _ _ G b u
    exact DATG.Core.BlossomMatching.hasBFactor_iff_tutte G b u
  · intro K _ _ _ M cert V _ G
    exact DATG.Core.FlagSOS.flagSOS_quadForm_nonneg cert G
  · intro K _ _ _ M cert V _ G hG hMn
    exact DATG.Core.FlagSOS.flagSOS_linear_lower_bound_sharp cert G hG hMn
  · intro V _ G hG hn
    exact DATG.Core.FlagSOS.goodman_triangle_density_bound G hG hn
  · intro V _ G hG hTF hn
    exact DATG.Core.FlagSOS.mantel_density_bound G hG hTF hn
  · intro V _ _ _ A hA d hd hreg hlam S hS
    exact DATG.Core.SpectralGap.hoffman_ratio_bound hA hd hreg hlam hS
  · intro V _ _ _ D d hout hin S T
    exact DATG.Core.SpectralGap.directed_expander_mixing_svd D hout hin S T
  · intro V _ _ _ W hW hnn hdeg hcard
    exact ⟨DATG.Core.SpectralGap.cheeger_lower_bound hW hnn hdeg hcard,
      DATG.Core.SpectralGap.cheeger_upper_bound hW hnn hdeg hcard⟩
  · intro V _ _ _ P hIrr hrow hcard
    exact DATG.Core.SpectralGap.exists_stationary_chung_directed_cheeger hIrr hrow hcard
  · intro D _ _ M
    exact M.euler_poincare_formula
  · intro D _ _ M hconn hP hface
    exact M.simple_planar_edge_bound hconn hP hface
  · intro D _ _ M hP hS
    exact DATG.Core.PlanarDuality.CombMap.planar_six_colorable M hP hS
  · intro D _ _ M hconn hP k
    exact M.planar_disjoint_fas_iff_dual_disjoint_dijoins hconn hP k
  · intro D _ _ M hconn hP
    exact M.planar_min_fas_eq_max_disjoint_dicycles hconn hP
  · intro V _ _ _ D q r hq hQ hdeg
    exact DATG.Targets.CH.BallGrowthAndSpectral.ch_allQ_twoball_13863_bound hq hQ hdeg
  · intro V _ _ _ D q d hq hQ hout hin hgap
    exact DATG.Targets.CH.BallGrowthAndSpectral.ch_nonnormal_svd_half_exact hq hQ hout hin hgap
  · intro V _ _ _ D r hQ hdeg
    exact DATG.Targets.CH.BallGrowthAndSpectral.ch_q3_897_2500 hQ hdeg
  · intro V _ _ _ D k r hk hQ hdeg
    exact DATG.Targets.CH.BallGrowthAndSpectral.ch_q3k_four_thirds hk hQ hdeg
  · intro V A _ _ _ _ D hnd hdeg
    exact DATG.Targets.Woodall.ExactK3.threeDegenerate_three_disjoint_fas D hnd hdeg
  · intro D _ _ M hconn hP hloop hnd htf
    exact DATG.Targets.Woodall.ExactK3.triangleFree_planar_three_disjoint_fas_and_dual_woodall_k3
      M hconn hP hloop hnd htf
  · intro V A _ _ _ _ D J₁ hJ₁ hres2 hbc2
    exact DATG.Targets.Woodall.ExactK3.twoComponent_bridge_peel_woodall_k3 D J₁ hJ₁ hres2 hbc2
  · intro V _ _ D d hd5 hd8 hsf hΔ hΔa hcyc
    exact DATG.Targets.ES.AsymmetricIndegreeEight.deltaIn_le_eight_asym_le_five_q2_le_half
      D hd5 hd8 hsf hΔ hΔa hcyc
  · intro V _ _ _ H hΔ
    exact DATG.Targets.ES.AsymmetricIndegreeEight.deltaIn_le_two_gammaCov_ge_half H hΔ
  · intro V _ _ _ T hT f hf_nn hf_sum
    exact DATG.Targets.ES.AsymmetricIndegreeEight.tournament_weighted_absorbing_king
      T hT f hf_nn hf_sum
  · intro V _ _ D hOr hpriv c
    exact DATG.Targets.Tuza.OrientedTuzaThreeHalves.oriented_tuza_three_halves_privateArc_weighted
      D hOr hpriv c
  · intro W _ _ G htf hdeg
    exact DATG.Targets.Tuza.OrientedTuzaThreeHalves.staton_subcubic_triangleFree_indep G htf hdeg
  · intro V _ _ D hOr hmult
    exact DATG.Targets.Tuza.OrientedTuzaThreeHalves.oriented_tuza_three_halves_multLeTwo D hOr hmult
  · intro V _ _ D hOr hmult
    exact DATG.Targets.Tuza.OrientedTuzaThreeHalves.oriented_tuza_frac_seven_fifths_multLeTwo
      D hOr hmult
  · intro D _ _ M _ hconn hP hS col hprop
    exact DATG.Targets.NL.ThreeColorPlanar.threeColorable_planar_vecChiF_le_twelve_fifths
      M hconn hP hS col hprop
  · intro D _ _ M _ hconn hP hS col hprop hnoC4
    exact DATG.Targets.NL.ThreeColorPlanar.threeColorable_planar_noBichromC4_vecChiF_le_two
      M hconn hP hS col hprop hnoC4
  · intro V _ _ L hmin
    exact DATG.Core.SignedSupport.minimal_support_invertible_and_inv_nonneg hmin
  · intro V _ _ _ L B D hLB hBL hB hD
    exact DATG.Core.SignedSupport.matrix_loss_iff_perron_lt_one hLB hBL hB hD
  · intro V _ _ M K w hM hdiag hwF
    exact DATG.Core.SignedSupport.shore_replacement_lp_duality hM hdiag hwF
  · intro V _ _ q d hq hd D hQFree w p hw hp K hK hw_l hp_l hw_c hp_c hw_u hp_u
      hw_lo hw_li hp_lo hp_li hdisc
    exact DATG.Core.MeasuredStability.twoWeight_interval_partition_cleanup hq hd D hQFree
      w p hw hp K hK hw_l hp_l hw_c hp_c hw_u hp_u hw_lo hw_li hp_lo hp_li hdisc
  · intro V _ _ A q hq hu hnn i j hij
    exact DATG.Core.SignedSupport.strict_offdiag_pos_of_mod_q A hq hu hnn hij
  · intro q hq
    exact DATG.Targets.CH.SignedInverseAndStability.ch_amplification_equivalence hq
  · intro q hq
    exact DATG.Targets.CH.SignedInverseAndStability.ch_iff_no_inv_nonneg hq
  · exact DATG.Targets.CH.SignedInverseAndStability.ch_q2_via_trace_deficit
  · intro V _ _ _ D hQ3 hmin
    exact DATG.Targets.CH.SignedInverseAndStability.ch3_minimal_failure_snc_separation hQ3 hmin
  · intro V _ _ D q hq w hsum hEq
    exact (DATG.Targets.CH.SignedInverseAndStability.exact_load_mod_q_order D hq).2.2 w hsum hEq
  · intro V _ _ D q hq v A B h1 hG1 hG2
    exact DATG.Targets.CH.SignedInverseAndStability.oneSum_weighted_ch_closure hq h1 hG1 hG2
  · intro V _ _ _ D hQ hmin
    exact DATG.Targets.CH.SignedInverseAndStability.ch3_minimal_failure_no_purely_antipodal_uncovered
      hQ hmin
  · exact DATG.Targets.CH.SignedInverseAndStability.c13_fixed_point_residual_refutation
  · intro V _ _ M hM S hD
    exact DATG.Core.SchurMonotonicity.schurComp_inv_nonneg hM S hD
  · intro V _ _ M hM S hD hoff i j hij
    exact DATG.Core.SchurMonotonicity.schurComp_inv_strict_offdiag_pos hM S hD hoff i j hij
  · intro V _ _ M hZ
    exact DATG.Core.SchurMonotonicity.fiedler_ptak_m_matrix_equivalences hZ
  · intro V _ _ _ M P Q hs
    exact DATG.Core.SchurMonotonicity.berman_plemmons_regular_splitting hs
  · intro V _ _ _ G r q hr hdeg hq hQ
    exact DATG.Core.LayeredGirth.high_girth_qFree_exact_bound G hr hdeg hq hQ
  · intro V _ _ G w hw hW r hr hdeg
    exact DATG.Core.LayeredGirth.weighted_slope_one_girth_bound G hw hW hr hdeg
  · intro V _ _ G q t hQ ht h2t w hw
    exact DATG.Core.LayeredGirth.exists_real_weighted_kStep_ball_doubling G hQ ht h2t hw
  · intro V _ _ _ D
    exact DATG.Core.DirectedConnectivity.stronglyConnected_iff_hasEarDecomp D
  · intro V _ _ D s t hst hnadj k
    exact DATG.Core.DirectedConnectivity.directed_menger_vertex D hst hnadj k
  · intro V _ _ G z heul
    exact DATG.Core.DirectedConnectivity.complete_splitting_off_eulerian_local G z heul
  · intro V _ _ M a b A B hM hdiag hblk w hwB
    exact DATG.Core.DirectedConnectivity.twoCut_block_shore_duality hM hdiag hblk hwB
  · intro V _ _ G ε hε m₀ hm₀ hn
    exact DATG.Core.RegularityStability.directed_regularity_lemma G hε hm₀ hn
  · intro q hq δ hδ
    exact DATG.Core.RegularityStability.directed_qfree_removal_lemma hq hδ
  · intro V _ _ G htf hminDeg
    exact DATG.Core.RegularityStability.andrasfai_erdos_sos G htf hminDeg
  · intro V _ _ D hcard hSC x hx
    exact DATG.Targets.CH.ConnectivityAndStationary.stationary_inOut_ratio_ge_one hcard hSC hx
  · intro V _ _ D q hq hQ hNo
    exact DATG.Targets.CH.ConnectivityAndStationary.shortcutFree_hereditary_weighted_ch hq hQ hNo
  · intro V _ _ _ D hQ hmin
    exact DATG.Targets.CH.ConnectivityAndStationary.ch3_minimal_failure_threeVertexConnected hQ hmin
  · intro V _ _ D q hq hQ hK4
    exact DATG.Targets.CH.ConnectivityAndStationary.k4MinorFree_hereditary_weighted_ch hq hQ hK4
  · intro V _ _ _ D r q hr hdeg hq hQ
    exact DATG.Targets.CH.ConnectivityAndStationary.ch_allQ_shen_high_girth_exact D hr hdeg hq hQ
  · intro V _ _ _ D q x π hx hO hload hπ hPπ
    exact DATG.Core.StationaryQuadratic.secondMarkov_stationary hx hO hload hπ hPπ
  · intro V _ _ _ D hOr x π hx hO hπ hPπ
    exact DATG.Core.StationaryQuadratic.exponent_two_nonedge_sos hOr hx hO hπ hPπ
  · intro V _ _ D hcard hSC hOr x π hx hload hπ hPπ hC
    exact DATG.Core.StationaryQuadratic.quadratic_le_one_implies_monotone_tilts_and_power_window
      hcard hSC hOr hx hload hπ hPπ hC
  · intro V _ _ D hcard hSC hQ X lam p hX hl0 hl1 hload hp hpsum hPp
    exact DATG.Core.StationaryQuadratic.fourStep_stationary_concentration
      hcard hSC hQ hX hl0 hl1 hload hp hpsum hPp
  · intro V _ _ D hQ V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ hB
    exact DATG.Core.StationaryQuadratic.biregular_twoBlock_secondNbhd_product_bound hQ hB
  · intro V _ _ D hSC hQ V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ hB x π hx hload hπ hπsum hPπ
    exact DATG.Core.StationaryQuadratic.biregular_twoBlock_halfRatio_and_quadratic_le_one
      hSC hQ hB hx hload hπ hπsum hPπ
  · intro V _ _ D q hq hcard hSC hQ X lam p hX hl0 hl1 hload hp hpsum hPp
    exact DATG.Core.StationaryQuadratic.qStep_stationary_concentration
      hq hcard hSC hQ hX hl0 hl1 hload hp hpsum hPp
  · intro V _ _ G ω hω hcf m hm_nn hm_sum
    exact DATG.Core.StationaryQuadratic.motzkin_straus_cliqueFree hω hcf hm_nn hm_sum
  · intro D _ _ M hP hS
    exact DATG.Core.PlanarDuality.CombMap.planar_five_colorable hP hS
  · intro V _ _ G hreg hnob
    exact DATG.Core.BlossomMatching.bridgeless_cubic_hasPerfectMatching G hreg hnob
  · intro W _ _ G htf hdeg
    exact DATG.Core.IndependentSets.staton_subcubic_triangleFree_indep G htf hdeg
  · intro D _ _ α _ M hP hS hBip L hL
    exact DATG.Core.Bridges.planar_bipartite_three_list_colorable M hP hS hBip L hL
  · intro V _ ℒ₁ ℒ₂ h₁ h₂
    exact DATG.Core.TotalUnimodularity.twoLaminar_isTotallyUnimodular ℒ₁ ℒ₂ h₁ h₂
  · intro α _ _ M F hcard hsplit hFc hFr hgood
    exact DATG.Core.MatroidIntersection.rank2_universal_gluing M F hcard hsplit hFc hFr hgood
  · intro V _ _ D Δ hΔ T hconn hreg hgt
    exact DATG.Core.HoleRotation.brooks_regular_coloring D hΔ T hconn hreg hgt
  · intro V _ _ D hQ V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ hB
    exact DATG.Targets.CH.ConnectivityAndStationary.biregular_twoBlock_weighted_ch3 hQ hB
  · intro V _ _ _ D r hQ hdeg
    exact DATG.Targets.CH.FlagSOSCerts.ch_q3_69_200 hQ hdeg
  · intro V _ _ _ D q r hq hQ hdeg
    exact DATG.Targets.CH.FlagSOSCerts.ch_allQ_three_fourths_universal hq hQ hdeg
  · intro V _ _ _ D q r hq hQ hdeg
    exact DATG.Targets.CH.FlagSOSCerts.ch_allQ_32_25_high_q hq hQ hdeg
  · intro α _ _ M hr hsplit
    exact DATG.Targets.Woodall.Rank4And5.rank_le_four_removable_basis_thm M hr hsplit
  · intro V A _ _ _ _ D hD htau hrho
    exact DATG.Targets.Woodall.Rank4And5.woodall_k3_of_rho_le_four D hD htau hrho
  · intro α _ _ M hr5 hsplit F hF1 hF4 hFt
    exact DATG.Targets.Woodall.Rank4And5.rank5_tight_split_reduction M hr5 hsplit F hF1 hF4 hFt
  · exact DATG.Targets.Woodall.Rank4And5.g012_refutes_p2free_forest_peel
  · intro d k hd hk
    exact DATG.Targets.ES.ClosuresAndPaper2Complete.kautz_halfCov_ge_half d k hd hk
  · intro V _ _ _ D _ _ hsf h4
    exact DATG.Targets.ES.ClosuresAndPaper2Complete.partialFourTree_es_qk_four_sevenths D hsf h4
  · intro V _ _ D hOr hreg hnob
    exact DATG.Targets.Tuza.OrientedTuzaThreeHalves.oriented_tuza_seven_fifths_bridgeless_exactTwoReg
      D hOr hreg hnob
  · intro V _ _ D q hq hQ hO
    exact DATG.Targets.NL.Paper1Complete.outerplanar_qFree_vecChiF_le hq hQ hO
  · intro V _ _ D hOr hL
    exact DATG.Targets.NL.Paper1Complete.ldim_le_one_two_dicolorable hOr hL

/-- Verification sentinel confirming `DATG.Core` and all six populated `DATG.Targets` pillars load. -/
theorem datg_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready,
   DATG.Targets.SNC.snc_pillar_ready⟩

end DATG.Capstone
