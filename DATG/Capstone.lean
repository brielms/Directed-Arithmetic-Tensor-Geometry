import DATG.Core
import DATG.Targets

/-!
# DATG.Capstone — Master Multi-Target Formal Capstone

Re-exports and witnesses headline kernel-verified theorems across all eighty-three purified
`DATG.Core` engines and all seven populated `DATG.Targets.*` pillars (`CH`, `ES`, `Woodall`,
`NL`, `Tuza`, `SNC`, `BT`) — `0` warnings under `-DwarningAsError=true`, zero proof holes,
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

/-!
## DATG v3.5 Modular Named Domain Bundles (Wave B + Wave C1 + Wave C2)

Nine domain-scoped named specification/theorem bundles witnessing all 90 flagship Wave B, Wave C1,
and Wave C2 theorems across `DATG.Core` and all six `DATG.Targets.*` pillars, unified by the
master conjunction `datg_v35_modular_showcase`.
-/

section ModularV35Bundles

universe u v w

/-- **Bundle 1 Spec (`MinimaxCoverageSpec`)**: Core Minimax, Affine Substitution,
Fractional Dichromatic, Galois & LLL (10 flagship theorems). -/
abbrev MinimaxCoverageSpec : Prop :=
  (∀ {G : Type u} {R : Type v} {A : Type w} [Group G] [Fintype G] [Fintype R] [Fintype A]
      [Nonempty R] [Nonempty A] [DecidableEq A] [MulAction G R] [MulAction G A]
      {M : R → A → ℝ},
      (∀ (g : G) (r : R) (a : A), M (g • r) (g • a) = M r a) →
      (∀ r₁ r₂ : R, ∃ g : G, g • r₁ = r₂) →
      DATG.Core.DPCG.vPrimal M =
        DATG.Core.DPCG.colMax M DATG.Core.DPCG.Simplex.uniform ∧
      DATG.Core.DPCG.vPrimal M =
        Finset.univ.sup' Finset.univ_nonempty
          (fun a : A => (Fintype.card R : ℝ)⁻¹ * ∑ r : R, M r a) ∧
      ∃ a₀ : A, ∀ r : R,
        DATG.Core.DPCG.matVec M
          (DATG.Core.DPCG.Simplex.orbitAvg (G := G) (DATG.Core.DPCG.Simplex.dirac a₀)) r =
        DATG.Core.DPCG.vPrimal M) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R] {q : ℕ},
      Fintype.card V = q ^ 2 + q + 1 →
      ∀ {S : Finset V},
        (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) →
        (∀ u ∈ S, (Finset.univ.filter (fun w => R u w)).card = q + 1) →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          (Finset.univ.filter (fun w => R u w ∧ R v w)).card ≤ 1) →
        (S.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ)) ∧
  (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {α : ι → Type v}
      [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [Nonempty ι] [∀ i, Nonempty (α i)]
      (B : DATG.Core.Coverage.Digraph ι) (H : ∀ i, DATG.Core.Coverage.Digraph (α i))
      {lam : ℝ}, 0 ≤ lam → lam ≤ 1 →
      (B.lex H).gammaAffineCov lam =
        sSup {t : ℝ |
          ∃ (μ : DATG.Core.Coverage.Digraph.ProbLaw B.QKSub)
            (π : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).QKSub)
            (σ : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).IndepSub),
            t = Finset.univ.inf' DATG.Core.Coverage.Digraph.univ_sigma_nonempty fun x : Σ i, α i =>
              DATG.Core.Coverage.Digraph.baseInProb B μ x.1 +
              DATG.Core.Coverage.Digraph.baseStrictProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) lam (π x.1) x.2 +
              DATG.Core.Coverage.Digraph.baseBypassProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) lam (σ x.1) x.2}) ∧
  (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {α : ι → Type v}
      [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [Nonempty ι] [∀ i, Nonempty (α i)]
      (B : DATG.Core.Coverage.Digraph ι) (H : ∀ i, DATG.Core.Coverage.Digraph (α i)),
      (B.lex H).gammaHalfCov =
        sSup {t : ℝ |
          ∃ (μ : DATG.Core.Coverage.Digraph.ProbLaw B.QKSub)
            (π : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).QKSub)
            (σ : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).IndepSub),
            t = Finset.univ.inf' DATG.Core.Coverage.Digraph.univ_sigma_nonempty fun x : Σ i, α i =>
              DATG.Core.Coverage.Digraph.baseInProb B μ x.1 +
              DATG.Core.Coverage.Digraph.baseStrictProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
              DATG.Core.Coverage.Digraph.baseBypassProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (σ x.1) x.2}) ∧
  (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {α : ι → Type v}
      [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
      (B : DATG.Core.Coverage.Digraph ι) (H : ∀ i, DATG.Core.Coverage.Digraph (α i)),
      (B.lex H).vecChiF = B.vecChiFWeighted (fun i => (H i).vecChiF)) ∧
  (∀ {k : ℕ} (hk : 2 ≤ k) {α : Fin k → Type u}
      [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
      (H : ∀ i : Fin k, DATG.Core.Coverage.Digraph (α i)),
      ((DATG.Core.Coverage.Digraph.dirCycle k).lex H).vecChiF =
        max (Finset.univ.sup' (DATG.Core.Coverage.Digraph.univ_fin_nonempty hk)
              (fun i => (H i).vecChiF))
            ((∑ i : Fin k, (H i).vecChiF) / ((k : ℝ) - 1))) ∧
  (∀ {V : Type u} [DecidableEq V] {M : Type v}
      [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
      (cl : Finset V → Finset V),
      (∀ X Y : Finset V, cl (X ∪ Y) = cl X ∪ cl Y) →
      ∀ (w : V → M), (∀ y : V, 0 ≤ w y) → ∀ X Y : Finset V,
      (∑ y ∈ cl (X ∩ Y) \ (X ∩ Y), w y) + (∑ y ∈ cl (X ∪ Y) \ (X ∪ Y), w y) ≤
        (∑ y ∈ cl X \ X, w y) + (∑ y ∈ cl Y \ Y, w y)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : DATG.Core.Coverage.Digraph V} {q : ℕ} {w : V → ℝ},
      (∀ v : V, 0 ≤ w v) →
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \
            DATG.Core.GaloisResidual.closedOut G S, w y <
          ((q - 1 : ℕ) : ℝ) * DATG.Core.GaloisResidual.realWeightedExpansion G w S) →
      G.IsStronglyConnected) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V) {k : ℕ}, 1 ≤ k →
      ∀ {p : DATG.Core.EntropicLLL.CycleSupport D → ℝ},
        (∀ C, 0 ≤ p C) →
        (∀ C : DATG.Core.EntropicLLL.CycleSupport D, 1 / (k : ℝ) ^ (C.1.card - 1) ≤ p C) →
        (∀ S : Finset (DATG.Core.EntropicLLL.CycleSupport D),
          0 < DATG.Core.EntropicLLL.indepPoly (DATG.Core.EntropicLLL.cycleDepGraph D) p S) →
        ∃ χ : V → Fin k, DATG.Core.EntropicLLL.IsAcyclicColoring D χ) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V)
      {p : DATG.Core.EntropicLLL.CycleSupport (DATG.Core.EntropicLLL.asymDigraph D) → ℝ},
      (∀ C, 0 ≤ p C) →
      (∀ C : DATG.Core.EntropicLLL.CycleSupport (DATG.Core.EntropicLLL.asymDigraph D),
        1 / (2 : ℝ) ^ (C.1.card - 1) ≤ p C) →
      (∀ S : Finset (DATG.Core.EntropicLLL.CycleSupport (DATG.Core.EntropicLLL.asymDigraph D)),
        0 < DATG.Core.EntropicLLL.indepPoly
          (DATG.Core.EntropicLLL.cycleDepGraph (DATG.Core.EntropicLLL.asymDigraph D)) p S) →
      D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧
        (D.SinkFree → 2 * D.q2 ≤ Fintype.card V))

/-- **Bundle 1 (`datg_bundle_minimax_coverage`)**: Core Minimax, Affine Substitution,
Fractional Dichromatic, Galois & LLL (10 flagship theorems). -/
theorem datg_bundle_minimax_coverage : MinimaxCoverageSpec.{u, v, w} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G R A _ _ _ _ _ _ _ _ _ M hEq htrans
    exact DATG.Core.DPCG.transitive_equivariant_minimax (G := G) hEq htrans
  · intro V _ _ R _ q hcard S hind hdeg hinter
    exact DATG.Core.DPCG.projective_incidence_indep_sqrt_bound R hcard hind hdeg hinter
  · intro ι _ _ α _ _ _ _ B H lam h0 h1
    exact DATG.Core.Coverage.Digraph.lex_gammaAffineCov_coupled_polytope_eq B H h0 h1
  · intro ι _ _ α _ _ _ _ B H
    exact DATG.Core.Coverage.Digraph.lex_gammaHalfCov_coupled_polytope_eq B H
  · intro ι _ _ α _ _ _ B H
    exact DATG.Core.Coverage.Digraph.lex_vecChiF_eq B H
  · intro k hk α _ _ _ H
    exact DATG.Core.Coverage.Digraph.dirCycle_lex_vecChiF_eq hk H
  · intro V _ M _ _ _ cl hcl w hw X Y
    exact DATG.Core.GaloisResidual.weighted_closure_boundary_submodular_monoid cl hcl w hw X Y
  · intro V _ _ G q w hw hcontract
    exact DATG.Core.GaloisResidual.strict_contraction_implies_strongly_connected hw hcontract
  · intro V _ _ D k hk p hp_nn hp hpos
    exact DATG.Core.EntropicLLL.shearer_acyclic_kColoring D hk hp_nn hp hpos
  · intro V _ _ _ D p hp_nn hp hpos
    exact DATG.Core.EntropicLLL.shearer_gammaCov_ge_half D hp_nn hp hpos

/-- **Bundle 2 Spec (`TUCutFlowMatroidsSpec`)**: Core TU, CutFlow Spectrum, Polymatroids &
Discrete Convexity (10 flagship theorems). -/
abbrev TUCutFlowMatroidsSpec : Prop :=
  (∀ {E : Type u} [DecidableEq E] {ℋ : DATG.Core.CutFlow.FinClutter E} {w : E → ℕ} {νs : ℚ},
      DATG.Core.CutFlow.IsFracOpt ℋ w νs →
      ∃ Q : ℕ, DATG.Core.CutFlow.HasOptDenom ℋ w νs Q) ∧
  (∀ {E : Type u} [DecidableEq E] {ℋ : DATG.Core.CutFlow.FinClutter E} {w : E → ℕ} {νs : ℚ},
      DATG.Core.CutFlow.IsFracOpt ℋ w νs → ∀ d : ℕ,
      d ∣ DATG.Core.CutFlow.asymPeriod ℋ w νs ↔
        ∀ Q : ℕ, DATG.Core.CutFlow.HasOptDenom ℋ w νs Q → d ∣ Q) ∧
  (∀ {E : Type u} [DecidableEq E] {ℋ : DATG.Core.CutFlow.FinClutter E} {w : E → ℕ} {νs : ℚ},
      DATG.Core.CutFlow.IsFracOpt ℋ w νs → ∀ {b : ℕ}, 2 ≤ b →
      ((∃ k : ℕ, DATG.Core.CutFlow.HasOptDenom ℋ w νs (b ^ k)) ↔
        (∃ k : ℕ, DATG.Core.CutFlow.asymPeriod ℋ w νs ∣ b ^ k))) ∧
  (∀ {E : Type u} [DecidableEq E] [Fintype E]
      {ℋ : DATG.Core.CutFlow.FinClutter E} {w : E → ℕ} {νs : ℚ},
      DATG.Core.CutFlow.IsFracOpt ℋ w νs → ∀ c : ℕ,
      DATG.Core.CutFlow.dilationLoss ℋ w νs c < (max 1 (Fintype.card E) : ℚ)) ∧
  (∀ {V : Type u} {A : Type v} [Fintype V] [DecidableEq V] [Fintype A]
      (arc : A → V × V) {lam : ℕ}, Odd lam →
      (∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
        lam ≤ DATG.Core.PlanarDuality.undirCutCard arc X) →
      ∀ ℱ : Finset (Finset V),
      (∀ U ∈ ℱ, U.Nonempty ∧ U ≠ Finset.univ ∧
        DATG.Core.PlanarDuality.undirCutCard arc U = lam) →
      (∀ U ∈ ℱ,
        (∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U)) ∨
        (∀ a : A, ¬ ((arc a).1 ∈ U ∧ (arc a).2 ∉ U))) →
      DATG.Core.TotalUnimodularity.IsTotallyUnimodular
        (fun (U : {U : Finset V // U ∈ ℱ}) (a : A) =>
          if a ∈ DATG.Core.PlanarDuality.undirCut arc U.1 then (1 : ℤ) else 0)) ∧
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      {M : DATG.Core.PlanarDuality.OrientedCombMap D},
      M.IsPlanarMap → M.IsSimpleMap →
      DATG.Core.TotalUnimodularity.IsTotallyUnimodular M.dicycle3Matrix) ∧
  (∀ {E : Type u} [Fintype E] [DecidableEq E]
      (f₁ f₂ : DATG.Core.MatroidIntersection.Polymatroid E) (c : E → ℝ),
      (∀ (c₁ c₂ : E → ℝ), (∀ e, c₁ e + c₂ e = c e) →
        ∀ y : E → ℝ, DATG.Core.MatroidIntersection.InPolytope f₁ y →
          DATG.Core.MatroidIntersection.InPolytope f₂ y →
          ∑ e : E, c e * y e ≤
            DATG.Core.MatroidIntersection.polyMax f₁ c₁ +
            DATG.Core.MatroidIntersection.polyMax f₂ c₂) ∧
      ∃ (x : E → ℕ) (c₁ c₂ : E → ℝ),
        DATG.Core.MatroidIntersection.InIntPolytope f₁ x ∧
        DATG.Core.MatroidIntersection.InIntPolytope f₂ x ∧
        (∀ e : E, c₁ e + c₂ e = c e) ∧
        (∀ y : E → ℝ, DATG.Core.MatroidIntersection.InPolytope f₁ y →
          DATG.Core.MatroidIntersection.InPolytope f₂ y →
          ∑ e : E, c e * y e ≤ ∑ e : E, c e * (x e : ℝ)) ∧
        ∑ e : E, c e * (x e : ℝ) =
          DATG.Core.MatroidIntersection.polyMax f₁ c₁ +
          DATG.Core.MatroidIntersection.polyMax f₂ c₂) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (𝒞 : Finset (Finset V)),
      DATG.Core.LucchesiYounger.IsCrossingFamily 𝒞 →
      ∀ (p : Finset V → ℤ), DATG.Core.LucchesiYounger.IsCrossingSupermodular 𝒞 p →
      ∀ (l u : V → ℤ) (r : ℤ) (j : ℕ), 1 ≤ j → ∀ (m : V → ℤ),
      (∀ v : V, (j : ℤ) * l v ≤ m v ∧ m v ≤ (j : ℤ) * u v) →
      (∑ v : V, m v = (j : ℤ) * r) →
      (∀ U ∈ 𝒞, (j : ℤ) * p U ≤ ∑ v ∈ U, m v) →
      ∃ x : Fin j → V → ℤ,
        (∀ i : Fin j, DATG.Core.MatroidIntersection.InIntCrossingBaseBox 𝒞 p l u r (x i)) ∧
        (∀ v : V, ∑ i : Fin j, x i v = m v)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (𝒞 : Finset (Finset V)),
      DATG.Core.LucchesiYounger.IsCrossingFamily 𝒞 →
      ∀ (p : Finset V → ℤ), DATG.Core.LucchesiYounger.IsCrossingSupermodular 𝒞 p →
      ∀ (E : Finset V) (r j : ℕ), 1 ≤ j → E.card = j * r →
      (∀ U ∈ 𝒞, (j : ℤ) * p U ≤ ((E ∩ U).card : ℤ)) →
      ∃ B : Fin j → Finset {v : V // v ∈ E},
        (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂)) ∧
        (Finset.univ.biUnion B = Finset.univ) ∧
        (∀ i : Fin j, (B i).card = r) ∧
        (∀ i : Fin j, ∀ U ∈ 𝒞, p U ≤ (((B i).filter fun a => a.1 ∈ U).card : ℤ))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
      (z : V → ℝ),
      DATG.Core.DiscreteConvexity.lovaszExt
        (DATG.Core.DiscreteConvexity.SubmodularFn.ofRealWeightedReachBoundary D k w hw) z =
      DATG.Core.DiscreteConvexity.reachBoundaryLovaszFormula D k w z)

/-- **Bundle 2 (`datg_bundle_tu_cutflow_matroids`)**: Core TU, CutFlow Spectrum, Polymatroids &
Discrete Convexity (10 flagship theorems). -/
theorem datg_bundle_tu_cutflow_matroids : TUCutFlowMatroidsSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E _ ℋ w νs hOpt
    exact DATG.Core.CutFlow.isFracOpt_exists_hasOptDenom hOpt
  · intro E _ ℋ w νs hOpt d
    exact DATG.Core.CutFlow.dvd_asymPeriod_iff_forall_hasOptDenom_dvd hOpt d
  · intro E _ ℋ w νs hOpt b hb
    exact DATG.Core.CutFlow.hasOptDenom_base_pow_iff hOpt hb
  · intro E _ _ ℋ w νs hOpt c
    exact DATG.Core.CutFlow.dilationLoss_lt_max_one_card hOpt c
  · intro V A _ _ _ arc lam hodd hmin ℱ hℱ hdir
    exact DATG.Core.PlanarDuality.odd_mincut_directed_isTotallyUnimodular
      arc hodd hmin ℱ hℱ hdir
  · intro D _ _ M hP hS
    exact DATG.Core.PlanarDuality.OrientedCombMap.simple_planar_dicycle3_isTotallyUnimodular hP hS
  · intro E _ _ f₁ f₂ c
    exact DATG.Core.MatroidIntersection.edmonds_weighted_polymatroid_intersection_split_duality
      f₁ f₂ c
  · intro V _ _ 𝒞 h𝒞 p hp l u r j hj m hlu hsum hfeas
    exact DATG.Core.MatroidIntersection.crossing_supermodular_box_int_decomp
      𝒞 h𝒞 p hp l u r j hj m hlu hsum hfeas
  · intro V _ _ 𝒞 h𝒞 p hp E r j hj hcard hfeas
    exact DATG.Core.MatroidIntersection.crossing_supermodular_j_base_partition
      𝒞 h𝒞 p hp E r j hj hcard hfeas
  · intro V _ _ D k w hw z
    exact DATG.Core.DiscreteConvexity.lovaszExt_reachBoundary_eq_sum_max_sub D k hw z

/-- **Bundle 3 Spec (`PlanarMatchingTreewidthSpec`)**: Core Planar Maps, Matching Polytopes,
Independent Sets, Bridges & Treewidth (12 flagship theorems). -/
abbrev PlanarMatchingTreewidthSpec : Prop :=
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      {M : DATG.Core.PlanarDuality.CombMap D} {g : ℕ},
      (∀ f : M.Face, g ≤ M.faceDeg f) →
      ((g : ℤ) - 2) * (M.numEdges : ℤ) ≤
        (g : ℤ) * ((M.numVertices : ℤ) - 2 * (M.numComps : ℤ) + 2 * (M.genus : ℤ))) ∧
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      {M : DATG.Core.PlanarDuality.CombMap D},
      M.numComps = 1 → M.IsSimpleMap →
      ∀ {U : Finset M.Face}, U.Nonempty → U ≠ Finset.univ →
      3 ≤ (Finset.univ.filter fun e : M.Edge =>
        ∃ d : D, M.edgeOf d = e ∧ M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∉ U).card) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ),
      (∃ (M : Finset (Sym2 V)) (y : V → ℝ) (z : Finset V → ℝ),
        DATG.Core.BlossomMatching.IsMatching G M ∧
        DATG.Core.BlossomMatching.IsOddSetCover G w y z ∧
        DATG.Core.BlossomMatching.matchingWeight w M =
          DATG.Core.BlossomMatching.oddSetCoverVal y z) ∧
      (∀ x : Sym2 V → ℝ, DATG.Core.BlossomMatching.InBlossomPolytope G x →
        DATG.Core.BlossomMatching.fracMatchingWeight G w x ≤
          DATG.Core.BlossomMatching.matchingNumberW G w)) ∧
  (∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (b : W → ℕ) (u : Sym2 W → ℕ),
      (∀ v : W, 0 < b v) → (∀ e ∈ G.edgeFinset, 0 < u e) →
      ∃ (f : Sym2 W → ℕ) (S T : Finset W),
        DATG.Core.BlossomMatching.IsBMatching G b u f ∧
        Disjoint S T ∧
        (∀ f' : Sym2 W → ℕ, DATG.Core.BlossomMatching.IsBMatching G b u f' →
          ∑ e ∈ G.edgeFinset, f' e ≤ ∑ e ∈ G.edgeFinset, f e) ∧
        ∑ e ∈ G.edgeFinset, f e =
          DATG.Core.BlossomMatching.matchingNumber (DATG.Core.BlossomMatching.tutteGraph G b u) -
            ∑ e ∈ G.edgeFinset, u e ∧
        2 * (∑ e ∈ G.edgeFinset, f e) =
          2 * (∑ v ∈ S, b v) +
          2 * (∑ e ∈ DATG.Core.BlossomMatching.innerEdges G T, u e) +
          ∑ K : (DATG.Core.BlossomMatching.deleteVerts G (S ∪ T)).ConnectedComponent,
            let UK :=
              (DATG.Core.BlossomMatching.compVerts
                (DATG.Core.BlossomMatching.deleteVerts G (S ∪ T)) K).image Subtype.val
            let valK := ∑ v ∈ UK, b v +
              ∑ e ∈ DATG.Core.BlossomMatching.betweenEdges G UK T, u e
            if Odd valK then valK - 1 else valK) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {d : ℕ},
      0 < d → (∀ v : V, G.degree v = d) →
      (∀ U : Finset V, Odd U.card → d ≤ (DATG.Core.BlossomMatching.cutEdges G U).card) →
      ∀ w : Sym2 V → ℝ,
      ∃ M : Finset (Sym2 V),
        DATG.Core.BlossomMatching.IsPerfectMatching G M ∧
        (∑ e ∈ G.edgeFinset, w e) / (d : ℝ) ≤ DATG.Core.BlossomMatching.matchingWeight w M) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.CliqueFree 3 → (∀ v : V, G.degree v ≤ 3) →
      13 * Fintype.card V ≤ 28 * DATG.Core.IndependentSets.indepNum G + 2 * G.edgeFinset.card) ∧
  (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      G.CliqueFree 3 → (∀ v : W, G.degree v ≤ 3) →
      2 * (Fintype.card W - DATG.Core.BlossomMatching.matchingNumber G) ≤
        3 * DATG.Core.IndependentSets.indepNum G) ∧
  (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      G.CliqueFree 3 → (∀ v : W, G.degree v ≤ 3) →
      (∀ S : Finset W, Odd S.card → (G.induce (S : Set W)).Connected →
        3 + 2 * (DATG.Core.BlossomMatching.innerEdges G S).card ≤ 3 * S.card) →
      ∃ Cs : Finset (Finset W),
        (∀ S ∈ Cs, Nonempty (G.induce (S : Set W) ≃g DATG.Core.IndependentSets.cycleGraph5)) ∧
        (∀ S₁ ∈ Cs, ∀ S₂ ∈ Cs, S₁ ≠ S₂ →
          Disjoint S₁ S₂ ∧ ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) ∧
        7 * (Fintype.card W - DATG.Core.BlossomMatching.matchingNumber G) ≤
          10 * DATG.Core.IndependentSets.indepNum G + Cs.card) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      DATG.Core.DirectedTreewidth.K4MinorFree G ↔
        DATG.Core.DirectedTreewidth.IsPartialKTree G 2) ∧
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      (∃ φ : M.Vertex → Bool, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → φ u ≠ φ v) →
      ∃ D_ori : DATG.Core.Coverage.Digraph M.Vertex,
        (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ D_ori.adj u v ∨ D_ori.adj v u) ∧
        D_ori.IsOriented ∧
        (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → (D_ori.adj u v ↔ ¬ D_ori.adj v u)) ∧
        (∀ v : M.Vertex, DATG.Core.CombinatorialNullstellensatz.outDeg D_ori v ≤ 2)) ∧
  (∀ {V : Type u} {α : Type v} [Fintype V] [DecidableEq V] [DecidableEq α]
      (G : SimpleGraph V) (b : V → ℕ) (D_ori : DATG.Core.Coverage.Digraph V),
      (∀ u v : V, G.Adj u v ↔ D_ori.adj u v ∨ D_ori.adj v u) →
      D_ori.IsOriented →
      (∀ v : V, DATG.Core.CombinatorialNullstellensatz.outDeg D_ori v ≤ b v) →
      (DATG.Core.CombinatorialNullstellensatz.evenEulerian D_ori).card ≠
        (DATG.Core.CombinatorialNullstellensatz.oddEulerian D_ori).card →
      ∀ (L : V → Finset α), (∀ v : V, b v + 1 ≤ (L v).card) →
      ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ (∀ u v : V, G.Adj u v → c u ≠ c v)) ∧
  (∀ {V : Type u} {α : Type v} [Fintype V] [DecidableEq V] [DecidableEq α]
      (G : SimpleGraph V),
      (∃ φ : V → Bool, ∀ u v : V, G.Adj u v → φ u ≠ φ v) →
      ∀ (b : V → ℕ),
      (∀ S : Finset V, DATG.Core.Bridges.inducedEdgeCard G S ≤ ∑ v ∈ S, b v) →
      ∀ (L : V → Finset α), (∀ v : V, b v + 1 ≤ (L v).card) →
      ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ (∀ u v : V, G.Adj u v → c u ≠ c v))

/-- **Bundle 3 (`datg_bundle_planar_matching_treewidth`)**: Core Planar Maps, Matching Polytopes,
Independent Sets, Bridges & Treewidth (12 flagship theorems). -/
theorem datg_bundle_planar_matching_treewidth : PlanarMatchingTreewidthSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D _ _ M g hface
    exact DATG.Core.PlanarDuality.CombMap.edge_bound_of_face_deg_ge hface
  · intro D _ _ M hconn hS U hUne hUprop
    exact DATG.Core.PlanarDuality.CombMap.simple_dual_edge_cut_card_ge_three
      hconn hS hUne hUprop
  · intro V _ _ G w
    exact DATG.Core.BlossomMatching.edmonds_weighted_blossom_duality_signed G w
  · intro W _ _ G b u hb hu
    exact DATG.Core.BlossomMatching.tutte_bMatching_cardinality_duality G b u hb hu
  · intro V _ _ G d hd hreg hodd w
    exact DATG.Core.BlossomMatching.regular_oddCut_exists_perfectMatching_weight_ge
      G hd hreg hodd w
  · intro V _ _ G ht hd
    exact DATG.Core.IndependentSets.triangleFree_subcubic_indep_deficit G ht hd
  · intro W _ _ G htf hdeg
    exact DATG.Core.IndependentSets.triangleFree_subcubic_two_card_sub_matching_le_three_indep
      G htf hdeg
  · intro W _ _ G htf hdeg hdef3
    exact
      DATG.Core.IndependentSets.triangleFree_subcubic_noDeficitOne_seven_sub_le_ten_indep_add_c5
        G htf hdeg hdef3
  · intro V _ _ G
    exact DATG.Core.DirectedTreewidth.k4MinorFree_iff_isPartialTwoTree G
  · intro D _ _ M hP hS hBip
    exact DATG.Core.Bridges.planar_bipartite_exists_strict_orientation_outDeg_le_two M hP hS hBip
  · intro V α _ _ _ G b D_ori hadj hori hout heul L hL
    exact DATG.Core.Bridges.alon_tarsi_strict_orientation_variable_list_colorable
      G b D_ori hadj hori hout heul L hL
  · intro V α _ _ _ G hBip b hdens L hL
    exact DATG.Core.Bridges.bipartite_variable_list_colorable_of_edge_density_le
      G hBip b hdens L hL

/-- **Bundle 4 Spec (`SpectralTracialRegularitySpec`)**: Core Tracial Cone, Stationary Schur,
Layered Girth & Spectral Stability (10 flagship theorems). -/
abbrev SpectralTracialRegularitySpec : Prop :=
  (∀ {Y : Type u} [Fintype Y] [DecidableEq Y] {q : ℕ}, 2 ≤ q →
      ∀ {dims : Fin (q + 1) → ℕ}
        {B : Matrix (DATG.Core.TracialSOSSextic.VarBlockIdx q dims Y)
                    (DATG.Core.TracialSOSSextic.VarBlockIdx q dims Y) ℂ},
        B.IsHermitian → DATG.Core.TracialSOSSextic.IsZeroVarBlockDiag B →
        ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β →
        α * DATG.Core.TracialSOSSextic.Esym_varBlock_pow q dims 4 B +
          β * DATG.Core.TracialSOSSextic.Esym_varBlock_pow q dims 6 B ≤ 0) ∧
  (∀ {V : Type u} (G : DATG.Core.Coverage.Digraph V) {q s t : ℕ},
      DATG.Core.GaloisResidual.QFree G q → s * t ≤ q →
      DATG.Core.GaloisResidual.QFree (DATG.Core.LayeredGirth.digraphPower G t) s) ∧
  (∀ {V : Type u} [Fintype V] (G : DATG.Core.Coverage.Digraph V) {q s t r : ℕ},
      DATG.Core.GaloisResidual.QFree G q → s * t ≤ q →
      (∀ u : V, r ≤ (DATG.Core.LayeredGirth.outBall G u t \ {u}).card) →
      ∀ {P : ℕ → ℕ → ℕ → Prop},
        (∀ H : DATG.Core.Coverage.Digraph V, DATG.Core.GaloisResidual.QFree H s →
          (∀ u : V, r ≤ DATG.Core.LayeredGirth.outDeg H u) → P s r (Fintype.card V)) →
        P s r (Fintype.card V)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) {q : ℤ},
      2 ≤ |q| → ((1 : Matrix V V ℤ) + q • A).det ≠ 0) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V}, DATG.Core.GaloisResidual.QFree D 3 →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      ∃ v : V,
        w v + 2 * DATG.Core.StationaryQuadratic.outMass D w v +
          DATG.Core.StationaryQuadratic.inMass D w v ≤
        DATG.Core.MeasuredStability.mass w Finset.univ) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      {D : DATG.Core.Coverage.Digraph V} {q : ℕ},
      3 ≤ q → 2 ≤ Fintype.card V → D.IsStronglyConnected →
      DATG.Core.GaloisResidual.QFree D q →
      ∀ {X lam p : V → ℝ}, (∀ i, 0 < X i) → (∀ i, 0 ≤ lam i) → (∀ i, lam i ≤ 1) →
      (∀ i, lam i * X i + (q : ℝ) * DATG.Core.StationaryQuadratic.outMass D X i = 1) →
      (∀ i, 0 < p i) → (∑ i : V, p i = 1) →
      (DATG.Core.StationaryQuadratic.weightBiasedMarkov D X)ᵀ *ᵥ p = p →
      let c : V → ℝ := fun i => lam i * X i
      let b : V → ℝ := fun i => (1 - c i)⁻¹
      let m : V → ℝ := fun i => p i * b i / ∑ j : V, p j * b j
      (((q : ℝ) + 1) * ∑ i : V, lam i * (m i) ^ 2 ≤ 1) ∧
      (((q : ℝ) + 1) * ∑ i : V, lam i * (m i) ^ 2 = 1 ↔
        Fintype.card V = q + 1 ∧ (∀ i : V, lam i = 1) ∧
        (∀ i : V, X i = 1 / ((q : ℝ) + 1)) ∧
        ∃ e : Fin (q + 1) ≃ V,
          ∀ a b : Fin (q + 1), D.adj (e a) (e b) ↔ b.val = (a.val + 1) % (q + 1))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V},
      2 ≤ Fintype.card V → D.IsStronglyConnected → ∀ {q : ℝ}, 0 < q →
      ∀ {x π : V → ℝ}, (∀ i, 0 < x i) →
      DATG.Core.StationaryQuadratic.loadMatrix D q *ᵥ x = (fun _ => 1) →
      (∀ i, 0 < π i) →
      (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      let L := DATG.Core.StationaryQuadratic.secondMarkov D q x
      let m := DATG.Core.StationaryQuadratic.dualProb π
        (DATG.Core.StationaryQuadratic.outMass D x)
      DATG.Core.SpectralPerron.perronRoot L = 1 ∧
      ∀ i j : V, Filter.Tendsto (fun r : ℕ => (L ^ r) i j) Filter.atTop (nhds (m j))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      2 ≤ Fintype.card V → D.IsStronglyConnected → ∀ {q : ℝ}, 0 < q →
      ∀ {x π : V → ℝ}, (∀ i, 0 < x i) →
      DATG.Core.StationaryQuadratic.loadMatrix D q *ᵥ x = (fun _ => 1) →
      (∀ i, 0 < π i) →
      (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      let L := DATG.Core.StationaryQuadratic.secondMarkov D q x
      let m := DATG.Core.StationaryQuadratic.dualProb π
        (DATG.Core.StationaryQuadratic.outMass D x)
      (∀ (S : Finset V), S.Nonempty →
        let T_S := DATG.Core.StationaryQuadratic.schurTraceChain L S
        let m_S : {u : V // u ∈ S} → ℝ := fun u => m u.1 / DATG.Core.MeasuredStability.mass m S
        DATG.Core.SpectralPerron.IsNonneg T_S ∧
        T_S *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
        T_Sᵀ *ᵥ m_S = m_S ∧
        ∀ (K : Finset V) (_hKne : K.Nonempty) (hKS : K ⊆ S),
          DATG.Core.StationaryQuadratic.schurTraceChain T_S
              (DATG.Core.SchurMonotonicity.nestedSub K S) =
            (DATG.Core.StationaryQuadratic.schurTraceChain L K).submatrix
              (DATG.Core.SchurMonotonicity.nestedSubEquiv hKS)
              (DATG.Core.SchurMonotonicity.nestedSubEquiv hKS)) ∧
      (∀ {c : V} {A B : Finset V}, DATG.Core.DirectedConnectivity.IsOneCut D c A B →
        DATG.Core.StationaryQuadratic.schurTraceChain L ({c} : Finset V) =
          DATG.Core.SignedSupport.principalSub L ({c} : Finset V) +
            DATG.Core.SchurMonotonicity.blockSub L ({c} : Finset V) A *
              (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) A)⁻¹ *
              DATG.Core.SchurMonotonicity.blockSub L A ({c} : Finset V) +
            DATG.Core.SchurMonotonicity.blockSub L ({c} : Finset V) B *
              (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) B)⁻¹ *
              DATG.Core.SchurMonotonicity.blockSub L B ({c} : Finset V)) ∧
      (∀ {a b : V} {A B : Finset V}, DATG.Core.DirectedConnectivity.IsTwoCut D a b A B →
        DATG.Core.StationaryQuadratic.schurTraceChain L ({a, b} : Finset V) =
          DATG.Core.SignedSupport.principalSub L ({a, b} : Finset V) +
            DATG.Core.SchurMonotonicity.blockSub L ({a, b} : Finset V) A *
              (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) A)⁻¹ *
              DATG.Core.SchurMonotonicity.blockSub L A ({a, b} : Finset V) +
            DATG.Core.SchurMonotonicity.blockSub L ({a, b} : Finset V) B *
              (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) B)⁻¹ *
              DATG.Core.SchurMonotonicity.blockSub L B ({a, b} : Finset V))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      2 ≤ Fintype.card V → D.IsStronglyConnected → ∀ q : ℝ,
      DATG.Core.SignedSupport.IsMinimalPosSupport
        (DATG.Core.StationaryQuadratic.loadMatrix D q - DATG.Core.SignedSupport.allOnes) →
      let B : Matrix V V ℝ :=
        (DATG.Core.StationaryQuadratic.loadMatrix D q - DATG.Core.SignedSupport.allOnes)⁻¹
      let u : V → ℝ := B *ᵥ fun _ => 1
      let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
      let T : ℝ := ∑ i : V, u i
      let x : V → ℝ := fun i => u i / (T + 1)
      let y : V → ℝ := fun i => v i / (T + 1)
      0 < T ∧
      (∀ i : V, 0 < x i) ∧
      (∀ i : V, 0 < y i) ∧
      DATG.Core.StationaryQuadratic.loadMatrix D q *ᵥ x = (fun _ => 1) ∧
      DATG.Core.StationaryQuadratic.loadMatrix D.op q *ᵥ y = (fun _ => 1) ∧
      ∑ i : V, x i = T / (T + 1) ∧
      ∑ i : V, y i = T / (T + 1) ∧
      (∀ π : V → ℝ, (∀ i, 0 < π i) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
        1 / T ≤ DATG.Core.StationaryQuadratic.stationaryQuad D q
          (DATG.Core.StationaryQuadratic.dualProb π
            (DATG.Core.StationaryQuadratic.outMass D x)) - 1) ∧
      (∀ π_op : V → ℝ, (∀ i, 0 < π_op i) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D.op y)ᵀ *ᵥ π_op = π_op →
        1 / T ≤ DATG.Core.StationaryQuadratic.stationaryQuad D.op q
          (DATG.Core.StationaryQuadratic.dualProb π_op
            (DATG.Core.StationaryQuadratic.outMass D.op y)) - 1) ∧
      (q = 3 → DATG.Core.GaloisResidual.IsOriented D → ∀ π : V → ℝ, (∀ i, 0 < π i) →
        (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
        0 ≤ DATG.Core.StationaryQuadratic.stationaryScore D x π →
        1 / T ≤ DATG.Core.StationaryQuadratic.stationaryStepCorrection D x
          (DATG.Core.StationaryQuadratic.dualProb π
            (DATG.Core.StationaryQuadratic.outMass D x))
          (DATG.Core.StationaryQuadratic.normPotential π x
            (DATG.Core.StationaryQuadratic.outMass D x)))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {ι : Type v} [Fintype ι] [DecidableEq ι]
      (D : DATG.Core.Coverage.Digraph V) (T : ι → ι → Prop) {d : ℕ},
      (∀ j : ι, (Finset.univ.filter fun i : ι => T i j).card ≤ d) →
      ∀ (ν : V → ℝ) (part : ι → Finset V),
      (Pairwise fun i j => Disjoint (part i) (part j)) →
      Finset.univ.biUnion part = Finset.univ →
      ∀ H : Matrix V V ℝ,
      (∀ i j : ι, T i j → ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1) →
      DATG.Core.RegularityStability.weightedMissingLinkEnergy D T ν part ≤
        Real.sqrt (d : ℝ) *
          DATG.Core.SpectralGap.singularVal1 (H - DATG.Core.SpectralPerron.adjMatrix D) *
          (∑ x : V, (ν x) ^ 2))

/-- **Bundle 4 (`datg_bundle_spectral_tracial_regularity`)**: Core Tracial Cone, Stationary Schur,
Layered Girth & Spectral Stability (10 flagship theorems). -/
theorem datg_bundle_spectral_tracial_regularity : SpectralTracialRegularitySpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y _ _ q hq dims B hB hZD α β hα hβ
    exact DATG.Core.TracialSOSSextic.Esym_varBlock_quartic_sextic_cone_nonpos hq hB hZD hα hβ
  · intro V G q s t hQ hst
    exact DATG.Core.LayeredGirth.digraphPower_qFree_of_mul_le G hQ hst
  · intro V _ G q s t r hQ hst hball P hbound
    exact DATG.Core.LayeredGirth.layered_power_degree_inheritance G hQ hst hball hbound
  · intro V _ _ A q hq
    exact DATG.Core.StationaryQuadratic.det_one_add_int_smul_ne_zero A hq
  · intro V _ _ _ D hQ w hw
    exact DATG.Core.StationaryQuadratic.exists_weighted_qFree3_irregular_floor hQ hw
  · intro V _ _ D q hq hcard hSC hQ X lam p hX hlam0 hlam1 hload hp hpsum hPp
    exact DATG.Core.StationaryQuadratic.qStep_stationary_concentration_iff
      hq hcard hSC hQ hX hlam0 hlam1 hload hp hpsum hPp
  · intro V _ _ _ D hcard hSC q hq x π hx hload hπ hPπ
    exact DATG.Core.StationaryQuadratic.secondMarkov_pow_tendsto hcard hSC hq hx hload hπ hPπ
  · intro V _ _ D hcard hSC q hq x π hx hload hπ hPπ
    exact DATG.Core.StationaryQuadratic.secondMarkov_schurTrace_on_separators
      hcard hSC hq hx hload hπ hPπ
  · intro V _ _ D hcard hSC q hmin
    exact DATG.Core.StationaryQuadratic.minimal_support_load_stationaryQuad_sub_one_ge_inv_mass
      hcard hSC q hmin
  · intro V _ _ _ ι _ _ D T d hinDeg ν part hdisj hcov H hH
    exact DATG.Core.RegularityStability.weightedMissingLinkEnergy_le_sqrt_deg_mul_singularVal1
      D T hinDeg ν part hdisj hcov H hH

/-- **Bundle 5 Spec (`TargetTuzaNLSpec`)**: Paper 1 — Unconditional Planar Tuza, Pentagon Tuza,
Planar Hoffman/Palette, `7/4` & `QR₇-0` Rigidity (13 flagship theorems). -/
abbrev TargetTuzaNLSpec : Prop :=
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      ∀ c : DATG.Targets.Tuza.UndirEdge M.toSimpleGraph → ℕ,
      DATG.Core.TotalUnimodularity.tauInt
        (DATG.Targets.Tuza.undirTriMatrix M.toSimpleGraph) c (fun _ => 1) ≤
      2 * DATG.Core.TotalUnimodularity.nuInt
        (DATG.Targets.Tuza.undirTriMatrix M.toSimpleGraph) c (fun _ => 1)) ∧
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → M.IsSimpleMap → ∀ c : M.Edge → ℕ,
      DATG.Core.TotalUnimodularity.tauInt
        (DATG.Targets.Tuza.combMapEdgeTriMatrix M) c (fun _ => 1) ≤
      2 * DATG.Core.TotalUnimodularity.nuInt
        (DATG.Targets.Tuza.combMapEdgeTriMatrix M) c (fun _ => 1)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.HoleRotation.Digraph V),
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.ExactTwoReg D →
      5 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        7 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.HoleRotation.Digraph V),
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.MultLeTwo D →
      ∃ Cs : Finset (Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
        (∀ S ∈ Cs,
          Nonempty ((DATG.Targets.Tuza.OrientedTuzaThreeHalves.triangleAdjGraph D).induce
            (S : Set (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)) ≃g
              DATG.Core.IndependentSets.cycleGraph5)) ∧
        (∀ S₁ ∈ Cs, ∀ S₂ ∈ Cs, S₁ ≠ S₂ →
          Disjoint S₁ S₂ ∧
            ∀ u ∈ S₁, ∀ v ∈ S₂,
              ¬ (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triangleAdjGraph D).Adj u v) ∧
        7 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
          10 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D + Cs.card) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.HoleRotation.Digraph V),
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.MultLeTwo D →
      (∀ S : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
        IsEmpty ((DATG.Targets.Tuza.OrientedTuzaThreeHalves.triangleAdjGraph D).induce
          (S : Set (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)) ≃g
            DATG.Core.IndependentSets.cycleGraph5)) →
      7 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        10 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.OrientedCombMap D),
      M.IsPlanarMap → ∀ (hS : M.IsSimpleMap) {m g : ℕ}, 2 ≤ m → 1 ≤ g →
      ∀ (col : M.Vertex → Fin m),
      (∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e)) →
      (∀ (i j : Fin m) (C : Finset M.FwdDarts),
        M.IsSimpleDicycle C →
        (∀ e ∈ C, (col (M.src e) = i ∨ col (M.src e) = j) ∧
          (col (M.tgt e) = i ∨ col (M.tgt e) = j)) →
        g ≤ C.card) →
      ∀ (w : M.Vertex → ℝ), (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ A : Finset M.Vertex,
        (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).IsAcyclic A ∧
        (((m : ℝ) - 1) - 3 / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) * (∑ v : M.Vertex, w v) ≤
          ∑ v ∈ A, w v) ∧
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D) [Nonempty M.Vertex],
      M.IsPlanarMap → M.IsSimpleMap →
      ∀ {W : Matrix M.Vertex M.Vertex ℝ} (hW : W.IsHermitian),
      (∀ v : M.Vertex, 0 < DATG.Core.SpectralGap.wdeg W v) →
      (∀ u v : M.Vertex, W u v ≠ 0 → ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.α d) = v) →
      DATG.Core.SpectralGap.minEig (DATG.Core.SpectralGap.normAdj_isHermitian hW) ≤
        -(1 / 4 : ℝ)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) {d : ℕ}, 1 ≤ d → d ≤ 3 → G.CliqueFree 3 →
      (∀ v : V, G.degree v = d) →
      DATG.Core.SpectralGap.minEig
        (DATG.Targets.NL.ThreeColorPlanar.simpleGraphAdjMatrix_isHermitian G) ≤
      -(5 / 9 : ℝ) * (d : ℝ)) ∧
  (DATG.Targets.NL.Paper1Complete.T5Star.vecChiF = 7 / 4) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V),
      D.IsOriented → Fintype.card V ≤ 5 → D.vecChiF ≤ 7 / 4) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V),
      D.IsOriented → Fintype.card V = 6 →
      D.vecChiF ≤ 2 ∧
      (D.vecChiF = 2 ↔
        ∃ e : V ≃ Fin 6,
          ∀ u v : V, D.adj u v ↔ DATG.Targets.NL.Paper1Complete.QR7Minus0.adj (e u) (e v)) ∧
      ((¬ ∃ e : V ≃ Fin 6,
          ∀ u v : V, D.adj u v ↔ DATG.Targets.NL.Paper1Complete.QR7Minus0.adj (e u) (e v)) →
        D.vecChiF ≤ 17 / 9)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      {D : DATG.Core.HoleRotation.Digraph V} {q : ℕ}, 2 ≤ q →
      DATG.Targets.NL.Paper1Complete.QFree D q →
      DATG.Targets.NL.Paper1Complete.IsEarAttachable
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D ((q : ℝ) / ((q : ℝ) + 1)) ∧
      D.HasFracAcyclicCover (((q : ℝ) + 1) / (q : ℝ))) ∧
  (∀ {V : Type u} [DecidableEq V] (H : Finset (Finset V)),
      DATG.Targets.NL.Paper1Complete.LdimLeOne H ↔
        ∀ v : V, (H.filter (fun R => v ∈ R)).card ≤ 1 ∨ (H.filter (fun R => v ∉ R)).card ≤ 1)

/-- **Bundle 5 (`datg_bundle_target_tuza_nl`)**: Paper 1 — Unconditional Planar Tuza, Pentagon Tuza,
Planar Hoffman/Palette, `7/4` & `QR₇-0` Rigidity (13 flagship theorems). -/
theorem datg_bundle_target_tuza_nl : TargetTuzaNLSpec.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D _ _ M hP hS c
    exact DATG.Targets.Tuza.zero_4ct_weighted_planar_tuza_unconditional M hP hS c
  · intro D _ _ M hP hS c
    exact DATG.Targets.Tuza.zero_4ct_weighted_planar_tuza_combMap_edge M hP hS c
  · intro V _ _ D hreg
    exact DATG.Targets.Tuza.OrientedTuzaThreeHalves.tuza_seven_fifths_exactTwoReg D hreg
  · intro V _ _ D hmult
    exact DATG.Targets.Tuza.OrientedTuzaThreeHalves.tuza_seven_tenths_add_pentagons D hmult
  · intro V _ _ D hmult hnoC5
    exact DATG.Targets.Tuza.OrientedTuzaThreeHalves.tuza_seven_tenths_of_c5Free D hmult hnoC5
  · intro D _ _ M hP hS m g hm hg col hprop hgirth w hw
    exact DATG.Targets.NL.ThreeColorPlanar.planar_mColor_palette_weighted_bound
      M hP hS hm hg col hprop hgirth w hw
  · intro D _ _ M _ hP hS W hW hdeg hsupp
    exact DATG.Targets.NL.ThreeColorPlanar.planar_weighted_normAdj_minEig_le_neg_quarter
      M hP hS hW hdeg hsupp
  · intro V _ _ _ G d hd1 hd3 htf hreg
    exact DATG.Targets.NL.ThreeColorPlanar.triangleFree_subcubic_regular_minEig_le
      G hd1 hd3 htf hreg
  · exact DATG.Targets.NL.Paper1Complete.T5Star_vecChiF_eq_seven_fourths
  · intro V _ _ D hOr hcard
    exact DATG.Targets.NL.Paper1Complete.oriented_card_le_five_vecChiF_le_seven_fourths D hOr hcard
  · intro V _ _ D hOr hcard
    exact DATG.Targets.NL.Paper1Complete.oriented_card_six_rigidity D hOr hcard
  · intro V _ _ D q hq hQ hO
    exact DATG.Targets.NL.Paper1Complete.earAttachable_qFree_vecChiF_le hq hQ hO
  · intro V _ H
    exact DATG.Targets.NL.Paper1Complete.ldimLeOne_iff_freq_extreme H

/-- **Bundle 6 Spec (`TargetESQKSpec`)**: Paper 2 — 100% Certified ES-QK, Affine Coupled-Polytope,
HAQT Separation, Equivariant/Singer/LLL (9 flagship theorems). -/
abbrev TargetESQKSpec : Prop :=
  (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {α : ι → Type v} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
      (B : DATG.Core.Coverage.Digraph ι) (H : ∀ i, DATG.Core.Coverage.Digraph (α i))
      {lam : ℝ}, 0 ≤ lam → lam ≤ 1 →
      ((B.lex H).gammaAffineCov lam =
        sSup {t : ℝ |
          ∃ (μ : DATG.Core.Coverage.Digraph.ProbLaw B.QKSub)
            (π : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).QKSub)
            (σ : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).IndepSub),
            t = Finset.univ.inf' DATG.Core.Coverage.Digraph.univ_sigma_nonempty fun x : Σ i, α i =>
              DATG.Core.Coverage.Digraph.baseInProb B μ x.1 +
              DATG.Core.Coverage.Digraph.baseStrictProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) lam (π x.1) x.2 +
              DATG.Core.Coverage.Digraph.baseBypassProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) lam (σ x.1) x.2} ∧
        ∃ (μ : DATG.Core.Coverage.Digraph.ProbLaw B.QKSub)
          (π : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).QKSub)
          (σ : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).IndepSub),
          ∀ x : Σ i, α i,
            (B.lex H).gammaAffineCov lam ≤
              DATG.Core.Coverage.Digraph.baseInProb B μ x.1 +
              DATG.Core.Coverage.Digraph.baseStrictProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) lam (π x.1) x.2 +
              DATG.Core.Coverage.Digraph.baseBypassProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) lam (σ x.1) x.2) ∧
      ((B.lex H).gammaCov =
        sSup {t : ℝ |
          ∃ (μ : DATG.Core.Coverage.Digraph.ProbLaw B.QKSub)
            (π : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).QKSub)
            (σ : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).IndepSub),
            t = Finset.univ.inf' DATG.Core.Coverage.Digraph.univ_sigma_nonempty fun x : Σ i, α i =>
              DATG.Core.Coverage.Digraph.baseInProb B μ x.1 +
              DATG.Core.Coverage.Digraph.baseStrictProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) 1 (π x.1) x.2 +
              DATG.Core.Coverage.Digraph.baseBypassProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) 1 (σ x.1) x.2} ∧
        ∃ (μ : DATG.Core.Coverage.Digraph.ProbLaw B.QKSub)
          (π : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).QKSub)
          (σ : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).IndepSub),
          ∀ x : Σ i, α i,
            (B.lex H).gammaCov ≤
              DATG.Core.Coverage.Digraph.baseInProb B μ x.1 +
              DATG.Core.Coverage.Digraph.baseStrictProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) 1 (π x.1) x.2 +
              DATG.Core.Coverage.Digraph.baseBypassProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) 1 (σ x.1) x.2) ∧
      ((B.lex H).gammaHalfCov =
        sSup {t : ℝ |
          ∃ (μ : DATG.Core.Coverage.Digraph.ProbLaw B.QKSub)
            (π : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).QKSub)
            (σ : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).IndepSub),
            t = Finset.univ.inf' DATG.Core.Coverage.Digraph.univ_sigma_nonempty fun x : Σ i, α i =>
              DATG.Core.Coverage.Digraph.baseInProb B μ x.1 +
              DATG.Core.Coverage.Digraph.baseStrictProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
              DATG.Core.Coverage.Digraph.baseBypassProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (σ x.1) x.2} ∧
        ∃ (μ : DATG.Core.Coverage.Digraph.ProbLaw B.QKSub)
          (π : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).QKSub)
          (σ : ∀ i, DATG.Core.Coverage.Digraph.ProbLaw (H i).IndepSub),
          ∀ x : Σ i, α i,
            (B.lex H).gammaHalfCov ≤
              DATG.Core.Coverage.Digraph.baseInProb B μ x.1 +
              DATG.Core.Coverage.Digraph.baseStrictProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
              DATG.Core.Coverage.Digraph.baseBypassProb B μ x.1 *
                DATG.Core.Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (σ x.1) x.2)) ∧
  (DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.IsTournament ∧
    DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.IsHAQT ∧
    DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.vecChiF = 7 / 4 ∧
    (∀ v : Fin 5, 0 < DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v) ∧
    (∑ v : Fin 5, DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v = 1) ∧
    (∃ Q_F : Finset (Fin 5),
      DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.IsQuasiKernel Q_F ∧
      (1 / 2 + 1 / (2 * (Fintype.card (Fin 5) : ℝ))) *
          (∑ v : Fin 5, DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v) ≤
        ∑ v ∈ DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.closedIn Q_F,
          DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v) ∧
    (∃ Q_H : Finset (Fin 5),
      DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.IsQuasiKernel Q_H ∧
      (1 / 2 : ℝ) * (∑ v : Fin 5, DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v) ≤
        DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.halfWeight
          DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight Q_H) ∧
    (¬ ∃ Q : Finset (Fin 5),
      DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.IsQuasiKernel Q ∧
      (1 / 2 + 1 / (2 * (Fintype.card (Fin 5) : ℝ))) *
          (∑ v : Fin 5, DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v) ≤
        ∑ v ∈ DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.closedIn Q,
          DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v ∧
      (1 / 2 : ℝ) * (∑ v : Fin 5, DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v) ≤
        DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.halfWeight
          DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight Q) ∧
    (¬ ∃ S : Finset (Fin 5), S.Nonempty ∧
      DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.IsIndep S ∧
      (1 / 2 + 1 / (2 * (Fintype.card (Fin 5) : ℝ))) *
          (∑ v : Fin 5, DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v) ≤
        ∑ v ∈ DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.closedIn S,
          DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v ∧
      (1 / 2 : ℝ) * (∑ v : Fin 5, DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight v) ≤
        DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarDigraph.halfWeight
          DATG.Targets.ES.ClosuresAndPaper2Complete.t5StarWeight S)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V) (f : V → ℝ),
      (∀ v : V, 0 ≤ f v) →
      (∀ Q : Finset V, D.IsQuasiKernel Q → D.halfWeight f Q < (1 / 2 : ℝ) * ∑ v : V, f v) →
      (∀ W : Finset V, W.card < Fintype.card V → (D.induce W).HasHalfCovGe (1 / 2 : ℝ)) →
      D.IsStronglyConnected ∧
      (∀ K : Finset V, ¬ D.IsKernel K) ∧
      2 ≤ Fintype.card V ∧
      (DATG.Targets.ES.AsymmetricIndegreeEight.asymCov D).SinkFree ∧
      1 < DATG.Core.SpectralPerron.perronRoot (DATG.Core.SpectralPerron.adjMatrix D) ∧
      (DATG.Core.Bridges.covToHR D).IsAcyclic
        (Finset.univ.filter fun v : V => (D.inN {v}).card = 1) ∧
      (∀ v : V, f v < ((DATG.Core.SpectralPerron.adjMatrix D)ᵀ *ᵥ f) v)) ∧
  (∀ j : ℕ,
      Fintype.card (DATG.Targets.ES.ClosuresAndPaper2Complete.IterC3Vert j) = 2 * j + 1 ∧
      (DATG.Targets.ES.ClosuresAndPaper2Complete.iterC3Digraph j).vecChiF = 2 - (1 / 2 : ℝ) ^ j ∧
      (DATG.Targets.ES.ClosuresAndPaper2Complete.iterC3Digraph j).vecChiF < 2 ∧
      (1 ≤ j →
        (DATG.Targets.ES.ClosuresAndPaper2Complete.iterC3Digraph j).HasCovGe (1 / 2 : ℝ) ∧
        2 * (DATG.Targets.ES.ClosuresAndPaper2Complete.iterC3Digraph j).q2 ≤
          Fintype.card (DATG.Targets.ES.ClosuresAndPaper2Complete.IterC3Vert j))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V), D.IsTournament →
      ∀ (f : V → ℝ), (∀ v : V, 0 ≤ f v) → (∑ v : V, f v = 1) →
      ∀ {q : V},
        (∀ v : V,
          (∑ u ∈ D.closedIn {v}, f u) < (∑ u ∈ D.closedIn {q}, f u) ∨
          ((∑ u ∈ D.closedIn {v}, f u) = (∑ u ∈ D.closedIn {q}, f u) ∧
            (D.inN {v}).card ≤ (D.inN {q}).card)) →
        D.IsKing q ∧
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ v : V, (f v) ^ 2) ≤ ∑ u ∈ D.closedIn {q}, f u ∧
        (1 / 2 : ℝ) < ∑ u ∈ D.closedIn {q}, f u) ∧
  (∀ {q : ℕ} {S' : Finset (ZMod (q ^ 2 + q + 1))}
      (hS' : DATG.Targets.ES.ClosuresAndPaper2Complete.IsOrientedSingerDiffSet q S')
      {S : Finset (ZMod (q ^ 2 + q + 1))},
      (DATG.Targets.ES.ClosuresAndPaper2Complete.singerDigraph S' hS'.2.1).IsIndep S →
      (S.card + q) ^ 2 ≤ (q + 1) ^ 2 * q ∧
      (S.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      DATG.Targets.ES.ClosuresAndPaper2Complete.IsVertexTransitive D →
      D.SinkFree → ∀ {Q : Finset V}, D.IsQuasiKernel Q →
      Fintype.card V ≤ 2 * (D.closedIn Q).card →
      D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧ 2 * D.q2 ≤ Fintype.card V) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V), D.SinkFree →
      ∀ {p : DATG.Core.EntropicLLL.CycleSupport (DATG.Core.EntropicLLL.asymDigraph D) → ℝ},
      (∀ C, 0 ≤ p C) →
      (∀ C : DATG.Core.EntropicLLL.CycleSupport (DATG.Core.EntropicLLL.asymDigraph D),
        1 / (2 : ℝ) ^ (C.1.card - 1) ≤ p C) →
      (∀ S : Finset (DATG.Core.EntropicLLL.CycleSupport (DATG.Core.EntropicLLL.asymDigraph D)),
        0 < DATG.Core.EntropicLLL.indepPoly
          (DATG.Core.EntropicLLL.cycleDepGraph (DATG.Core.EntropicLLL.asymDigraph D)) p S) →
      haveI : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.covToDPCG D)
      D.HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ D.gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.covToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * D.q2 ≤ Fintype.card V) ∧
  (let SF_Q2 := ∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n
   let COV_SC := ∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)),
     D.IsStronglyConnected → D.HasCovGe (1 / 2 : ℝ)
   let HS_ALL := ∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)), D.HasHalfCovGe (1 / 2 : ℝ)
   let HS_SP := ∀ (n : ℕ) (D : DATG.Core.Coverage.Digraph (Fin n)),
     D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe (1 / 2 : ℝ)
   (SF_Q2 ↔ COV_SC) ∧ (COV_SC ↔ HS_ALL) ∧ (HS_ALL ↔ HS_SP))

/-- **Bundle 6 (`datg_bundle_target_es_qk`)**: Paper 2 — 100% Certified ES-QK, Affine Coupled-Polytope,
HAQT Separation, Equivariant/Singer/LLL (9 flagship theorems). -/
theorem datg_bundle_target_es_qk : TargetESQKSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ _ _ α _ _ _ B H lam h0 h1
    exact DATG.Targets.ES.ClosuresAndPaper2Complete.paper2_affine_coupled_polytope_master
      B H h0 h1
  · exact DATG.Targets.ES.ClosuresAndPaper2Complete.haqt_full_vs_half_witness_separation
  · intro V _ _ _ D f hf_nn hf_lt hind
    exact
      DATG.Targets.ES.ClosuresAndPaper2Complete.minimal_halfCov_counterexample_anatomy_of_weight
        D f hf_nn hf_lt hind
  · intro j
    exact DATG.Targets.ES.ClosuresAndPaper2Complete.iterC3Blowup_vecChiF_eq j
  · intro V _ _ _ D hT f hf_nn hf_sum q hlex
    exact
      DATG.Targets.ES.ClosuresAndPaper2Complete.tournament_lex_maximizer_weighted_absorbing_king
        D hT f hf_nn hf_sum hlex
  · intro q S' hS' S hS
    exact DATG.Targets.ES.ClosuresAndPaper2Complete.singer_indep_sqrt_bound hS' hS
  · intro V _ _ _ D hvt hsf Q hQ hcard
    exact DATG.Targets.ES.ClosuresAndPaper2Complete.es_qk_of_vertexTransitive_uniform
      D hvt hsf hQ hcard
  · intro V _ _ _ D hsf p hp_nn hp hpos
    exact DATG.Targets.ES.ClosuresAndPaper2Complete.es_qk_of_shearer_acyclic_twoColoring
      D hsf hp_nn hp hpos
  · exact DATG.Targets.ES.quadruple_universal_strong_prime_equivalence_full

/-- **Bundle 7 Spec (`TargetSNCSpec`)**: Paper 3 — SNC `4–5–6` Connectivity Threshold &
`C₇+05` Witnesses (7 flagship theorems). -/
abbrev TargetSNCSpec : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G H : DATG.Core.Coverage.Digraph V},
      Fintype.card V ≤ 3 → DATG.Targets.SNC.IsMaximalExtQ G H 3 →
      DATG.Core.GaloisResidual.totalExpansion G (DATG.Core.GaloisResidual.galoisResidualSet G H) ≤
        DATG.Core.GaloisResidual.totalExpansion G (DATG.Core.GaloisResidual.closedOutPt H)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G H : DATG.Core.Coverage.Digraph V},
      Fintype.card V = 4 → DATG.Targets.SNC.IsWeaklyConnected G →
      DATG.Targets.SNC.IsMaximalExtQ G H 3 →
      DATG.Core.GaloisResidual.totalExpansion G (DATG.Core.GaloisResidual.galoisResidualSet G H) ≤
        DATG.Core.GaloisResidual.totalExpansion G (DATG.Core.GaloisResidual.closedOutPt H)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G H : DATG.Core.Coverage.Digraph V},
      Fintype.card V ≤ 4 → DATG.Targets.SNC.IsGlobalPhi1Minimizer G H 3 →
      DATG.Core.GaloisResidual.totalExpansion G (DATG.Core.GaloisResidual.galoisResidualSet G H) ≤
        DATG.Core.GaloisResidual.totalExpansion G (DATG.Core.GaloisResidual.closedOutPt H)) ∧
  (DATG.Core.GaloisResidual.QFree DATG.Targets.SNC.G4 3 ∧
    ¬ DATG.Targets.SNC.IsWeaklyConnected DATG.Targets.SNC.G4 ∧
    DATG.Targets.SNC.IsMaximalExtQ DATG.Targets.SNC.G4 DATG.Targets.SNC.H4 3 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G4
      (DATG.Core.GaloisResidual.closedOutPt DATG.Targets.SNC.H4) = 2 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G4
      (DATG.Core.GaloisResidual.galoisResidualSet DATG.Targets.SNC.G4 DATG.Targets.SNC.H4) = 3 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G4
      (DATG.Core.GaloisResidual.closedOutPt DATG.Targets.SNC.H4) <
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G4
      (DATG.Core.GaloisResidual.galoisResidualSet DATG.Targets.SNC.G4 DATG.Targets.SNC.H4)) ∧
  (DATG.Core.GaloisResidual.QFree DATG.Targets.SNC.G5 3 ∧
    DATG.Targets.SNC.IsWeaklyConnected DATG.Targets.SNC.G5 ∧
    ¬ DATG.Targets.SNC.G5.IsStronglyConnected ∧
    DATG.Targets.SNC.IsMaximalExtQ DATG.Targets.SNC.G5 DATG.Targets.SNC.H5 3 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G5
      (DATG.Core.GaloisResidual.closedOutPt DATG.Targets.SNC.H5) = 2 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G5
      (DATG.Core.GaloisResidual.galoisResidualSet DATG.Targets.SNC.G5 DATG.Targets.SNC.H5) = 3 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G5
      (DATG.Core.GaloisResidual.closedOutPt DATG.Targets.SNC.H5) <
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G5
      (DATG.Core.GaloisResidual.galoisResidualSet DATG.Targets.SNC.G5 DATG.Targets.SNC.H5)) ∧
  (DATG.Core.GaloisResidual.QFree DATG.Targets.SNC.G6 3 ∧
    DATG.Targets.SNC.G6.IsStronglyConnected ∧
    DATG.Targets.SNC.IsMaximalExtQ DATG.Targets.SNC.G6 DATG.Targets.SNC.H6 3 ∧
    DATG.Targets.SNC.IsGlobalPhi1Minimizer DATG.Targets.SNC.G6 DATG.Targets.SNC.H6 3 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G6
      (DATG.Core.GaloisResidual.closedOutPt DATG.Targets.SNC.H6) = 8 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G6
      (DATG.Core.GaloisResidual.galoisResidualSet DATG.Targets.SNC.G6 DATG.Targets.SNC.H6) = 9 ∧
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G6
      (DATG.Core.GaloisResidual.closedOutPt DATG.Targets.SNC.H6) <
    DATG.Core.GaloisResidual.totalExpansion DATG.Targets.SNC.G6
      (DATG.Core.GaloisResidual.galoisResidualSet DATG.Targets.SNC.G6 DATG.Targets.SNC.H6)) ∧
  (DATG.Core.GaloisResidual.IsOriented DATG.Targets.SNC.C7Plus05 ∧
    DATG.Core.GaloisResidual.Subdigraph DATG.Targets.SNC.C7 DATG.Targets.SNC.C7Plus05 ∧
    DATG.Targets.SNC.C7Plus05.IsQuasiKernel ({2, 5} : Finset (Fin 7)) ∧
    ¬ DATG.Targets.SNC.C7Plus05.IsQuasiKernel ({0, 3} : Finset (Fin 7)) ∧
    DATG.Targets.SNC.C7Plus05.q2 = 2 ∧
    (DATG.Core.GaloisResidual.galoisResidualExpand
      DATG.Targets.SNC.C7 DATG.Targets.SNC.C7Plus05).q2 = 3)

/-- **Bundle 7 (`datg_bundle_target_snc`)**: Paper 3 — SNC `4–5–6` Connectivity Threshold &
`C₇+05` Witnesses (7 flagship theorems). -/
theorem datg_bundle_target_snc : TargetSNCSpec.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ G H hcard hmax
    exact DATG.Targets.SNC.ext3_maximal_residual_le_of_card_le_three hcard hmax
  · intro V _ _ G H hcard hweak hmax
    exact DATG.Targets.SNC.ext3_maximal_residual_le_of_weaklyConnected_card_four hcard hweak hmax
  · intro V _ _ G H hcard hmin
    exact DATG.Targets.SNC.ext3_globalPhi1Minimizer_residual_le_of_card_le_four hcard hmin
  · exact DATG.Targets.SNC.order4_maximalExt3_counterexample
  · exact DATG.Targets.SNC.order5_weaklyConnected_maximalExt3_counterexample
  · exact DATG.Targets.SNC.order6_stronglyConnected_globalMin_counterexample
  · exact DATG.Targets.SNC.c7Plus05_absorbing_set_correction

/-- **Bundle 8 Spec (`TargetWoodallSpec`)**: Paper 5 — Woodall Block-Local Reversal Gluing &
`G012Map ≃ G012` (3 flagship theorems). -/
abbrev TargetWoodallSpec : Prop :=
  (∀ {V : Type u} {A : Type v} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (D : DATG.Core.CutFlow.MultiDigraph V A) (w : A → ℕ) (k : ℕ),
      (∀ u x : V, DATG.Targets.Woodall.Rank4And5.WeakReach D u x) →
      (∀ B : Finset V, DATG.Targets.Woodall.Rank4And5.IsTwoConnBlock D B →
        DATG.Core.CutFlow.HasDijoinPacking
          (DATG.Targets.Woodall.Rank4And5.induceSub D B) (fun a => w a.1) k ∨
        DATG.Core.CutFlow.HasDijoinPacking
          (DATG.Targets.Woodall.Rank4And5.induceSub D B).rev (fun a => w a.1) k) →
      DATG.Core.CutFlow.HasDijoinPacking D w k) ∧
  (∀ {V : Type u} {A : Type v} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (D : DATG.Core.CutFlow.MultiDigraph V A),
      DATG.Core.CutFlow.HasDicut D →
      3 ≤ DATG.Core.CutFlow.tauDC D (fun _ => 1) →
      (∀ B : Finset V, DATG.Targets.Woodall.Rank4And5.IsTwoConnBlock D B →
        min (DATG.Core.CutFlow.rho 3 (DATG.Targets.Woodall.Rank4And5.induceSub D B) (fun _ => 1))
            (DATG.Core.CutFlow.rho 3 (DATG.Targets.Woodall.Rank4And5.induceSub D B).rev
              (fun _ => 1)) ≤ 4) →
      3 ≤ DATG.Core.CutFlow.nuDJ D (fun _ => 1)) ∧
  ((∀ e : DATG.Targets.Woodall.Rank4And5.G012Map.FwdDarts,
      DATG.Targets.Woodall.Rank4And5.g012MapVertexEquiv
        (DATG.Targets.Woodall.Rank4And5.G012Map.src e) =
      DATG.Targets.Woodall.Rank4And5.G012.src
        (DATG.Targets.Woodall.Rank4And5.g012MapFwdDartEquiv e)) ∧
    (∀ e : DATG.Targets.Woodall.Rank4And5.G012Map.FwdDarts,
      DATG.Targets.Woodall.Rank4And5.g012MapVertexEquiv
        (DATG.Targets.Woodall.Rank4And5.G012Map.tgt e) =
      DATG.Targets.Woodall.Rank4And5.G012.tgt
        (DATG.Targets.Woodall.Rank4And5.g012MapFwdDartEquiv e)) ∧
    (∀ v : Fin 36,
      (DATG.Core.CutFlow.outArcs DATG.Targets.Woodall.Rank4And5.G012 {v}).card =
      (DATG.Core.CutFlow.inArcs DATG.Targets.Woodall.Rank4And5.G012 {v}).card) ∧
    (∀ f : DATG.Targets.Woodall.Rank4And5.G012Map.Face,
      DATG.Targets.Woodall.Rank4And5.G012Map.faceDeg f = 3))

/-- **Bundle 8 (`datg_bundle_target_woodall`)**: Paper 5 — Woodall Block-Local Reversal Gluing &
`G012Map ≃ G012` (3 flagship theorems). -/
theorem datg_bundle_target_woodall : TargetWoodallSpec.{u, v} := by
  refine ⟨?_, ?_, ?_⟩
  · intro V A _ _ _ _ D w k hconn hblocks
    exact DATG.Targets.Woodall.Rank4And5.hasDijoinPacking_of_blocks D w k hconn hblocks
  · intro V A _ _ _ _ D hD htau hblock_rho
    exact DATG.Targets.Woodall.Rank4And5.woodall_k3_of_block_local_min_rho_le_four
      D hD htau hblock_rho
  · exact DATG.Targets.Woodall.Rank4And5.g012Map_iso_g012

/-- **Bundle 9 Spec (`TargetCHSpec`)**: Paper 4 — Direct 1-Sum/Subst CH, Layered-Power Flag-SOS,
Real-Slack Minimax, Astra #120 & Fin-25 Obstructions (16 flagship theorems). -/
abbrev TargetCHSpec : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V) (v : V) (A B : Finset V),
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ v ∉ A ∧ v ∉ B ∧
        insert v (A ∪ B) = Finset.univ ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬ D.adj a b ∧ ¬ D.adj b a) ↔
      DATG.Core.DirectedConnectivity.IsOneCut D v A B) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      {D : DATG.Core.Coverage.Digraph V} {q : ℕ} {v : V} {A B : Finset V},
      DATG.Core.DirectedConnectivity.IsOneCut D v A B →
      (∀ w : {x : V // x ∈ insert v A} → ℝ, (∀ u, 0 ≤ w u) →
        ∃ x, w x + (q : ℝ) * DATG.Core.MeasuredStability.mass w
          (DATG.Core.MeasuredStability.outNbhd (D.induce (insert v A)) x) ≤
          DATG.Core.MeasuredStability.mass w Finset.univ) →
      (∀ w : {x : V // x ∈ insert v B} → ℝ, (∀ u, 0 ≤ w u) →
        ∃ x, w x + (q : ℝ) * DATG.Core.MeasuredStability.mass w
          (DATG.Core.MeasuredStability.outNbhd (D.induce (insert v B)) x) ≤
          DATG.Core.MeasuredStability.mass w Finset.univ) →
      ∀ w : V → ℝ, (∀ u : V, 0 ≤ w u) →
      ∃ x : V, w x + (q : ℝ) * DATG.Core.MeasuredStability.mass w
        (DATG.Core.MeasuredStability.outNbhd D x) ≤
        DATG.Core.MeasuredStability.mass w Finset.univ) ∧
  (∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {α : ι → Type v} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      {B : DATG.Core.Coverage.Digraph ι} {H : ∀ i, DATG.Core.Coverage.Digraph (α i)}
      {D : DATG.Core.Coverage.Digraph (Σ i, α i)} {q : ℕ},
      DATG.Core.GaloisResidual.Subdigraph D (DATG.Core.Coverage.Digraph.lex B H) →
      (∀ W : ι → ℝ, (∀ i, 0 ≤ W i) →
        ∃ i, W i + (q : ℝ) * DATG.Core.MeasuredStability.mass W
          (DATG.Core.MeasuredStability.outNbhd B i) ≤
          DATG.Core.MeasuredStability.mass W Finset.univ) →
      (∀ i : ι, ∀ w : α i → ℝ, (∀ a, 0 ≤ w a) →
        ∃ a, w a + (q : ℝ) * DATG.Core.MeasuredStability.mass w
          (DATG.Core.MeasuredStability.outNbhd (H i) a) ≤
          DATG.Core.MeasuredStability.mass w Finset.univ) →
      ∀ w : (Σ i, α i) → ℝ, (∀ u, 0 ≤ w u) →
      ∃ u, w u + (q : ℝ) * DATG.Core.MeasuredStability.mass w
        (DATG.Core.MeasuredStability.outNbhd D u) ≤
        DATG.Core.MeasuredStability.mass w Finset.univ) ∧
  ((DATG.Core.SignedSupport.allOnes -
      (1 / 3 : ℚ) • ((2 : ℚ) • DATG.Targets.CH.SignedInverseAndStability.obstr3M +
        DATG.Targets.CH.SignedInverseAndStability.obstr3Mᵀ) =
      (1 / 256 : ℚ) • DATG.Targets.CH.SignedInverseAndStability.obstr3E) ∧
    (∀ i : Fin 3,
      0 < DATG.Targets.CH.SignedInverseAndStability.obstr3M i i ∧
      DATG.Targets.CH.SignedInverseAndStability.obstr3M i i ≤ 1) ∧
    (∀ i j : Fin 3, i ≠ j →
      0 < DATG.Targets.CH.SignedInverseAndStability.obstr3M i j ∧
      DATG.Targets.CH.SignedInverseAndStability.obstr3M i j +
        DATG.Targets.CH.SignedInverseAndStability.obstr3M j i ≤ 3) ∧
    (∀ S : Finset (Fin 3), S.Nonempty →
      (∀ w : Fin 3 → ℚ, (∀ j ∈ S, 0 ≤ w j) →
        ∃ i ∈ S, 0 ≤ ∑ j ∈ S, DATG.Targets.CH.SignedInverseAndStability.obstr3E i j * w j) ∧
      (∀ w : Fin 3 → ℚ, (∀ j ∈ S, 0 ≤ w j) →
        ∃ i ∈ S, 0 ≤ ∑ j ∈ S, DATG.Targets.CH.SignedInverseAndStability.obstr3E j i * w j)) ∧
    (DATG.Targets.CH.SignedInverseAndStability.obstr3K *ᵥ (fun _ => (1 : ℚ)) = fun _ => -1) ∧
    (DATG.Targets.CH.SignedInverseAndStability.obstr3M *ᵥ (fun _ => (256 / 769 : ℚ)) =
      fun _ => 1) ∧
    (∑ _i : Fin 3, (256 / 769 : ℚ) = 768 / 769) ∧
    ((DATG.Targets.CH.SignedInverseAndStability.obstr3M - DATG.Core.SignedSupport.allOnes) *
      DATG.Targets.CH.SignedInverseAndStability.obstr3Inv = 1) ∧
    (DATG.Targets.CH.SignedInverseAndStability.obstr3Inv *
      (DATG.Targets.CH.SignedInverseAndStability.obstr3M - DATG.Core.SignedSupport.allOnes) = 1) ∧
    (∀ i j : Fin 3, 0 < DATG.Targets.CH.SignedInverseAndStability.obstr3Inv i j) ∧
    (let y : Fin 3 → ℚ :=
      (1 / 769 : ℚ) • (DATG.Targets.CH.SignedInverseAndStability.obstr3Invᵀ *ᵥ fun _ => 1)
     (∀ i : Fin 3, 0 < y i) ∧
     DATG.Targets.CH.SignedInverseAndStability.obstr3Mᵀ *ᵥ y = (fun _ => 1) ∧
     ∑ i : Fin 3, y i = 768 / 769)) ∧
  (DATG.Core.GaloisResidual.QFree DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph 3 ∧
    DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph.IsStronglyConnected ∧
    (∀ i j : Fin 9,
      DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph.adj
          (DATG.Targets.CH.SignedInverseAndStability.nineVertRev i)
          (DATG.Targets.CH.SignedInverseAndStability.nineVertRev j) ↔
        DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph.adj j i) ∧
    (∀ i : Fin 9, 0 < DATG.Targets.CH.SignedInverseAndStability.nineVertX i) ∧
    (DATG.Targets.CH.SignedInverseAndStability.chLoadMat
        DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph 3 *ᵥ
      DATG.Targets.CH.SignedInverseAndStability.nineVertX = fun _ => 1) ∧
    (∑ i : Fin 9, DATG.Targets.CH.SignedInverseAndStability.nineVertX i = 13866 / 13811) ∧
    (∀ i : Fin 9, 0 < DATG.Targets.CH.SignedInverseAndStability.nineVertPi i) ∧
    (∑ i : Fin 9, DATG.Targets.CH.SignedInverseAndStability.nineVertPi i = 1) ∧
    (∀ i : Fin 9,
      DATG.Targets.CH.SignedInverseAndStability.nineVertPi i =
        DATG.Targets.CH.SignedInverseAndStability.nineVertX i *
          DATG.Core.MeasuredStability.mass
            DATG.Targets.CH.SignedInverseAndStability.nineVertNu
            (DATG.Core.MeasuredStability.inNbhd
              DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i)) ∧
    (∑ i : Fin 9, DATG.Targets.CH.SignedInverseAndStability.nineVertNu i *
        (DATG.Core.MeasuredStability.mass DATG.Targets.CH.SignedInverseAndStability.nineVertX
          (DATG.Core.GaloisResidual.secondOutN
            DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i) -
         DATG.Core.MeasuredStability.mass DATG.Targets.CH.SignedInverseAndStability.nineVertX
          (DATG.Core.MeasuredStability.outNbhd
            DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i)) =
      -145322279668422748621 / 4597251620870825586104000) ∧
    (∑ i : Fin 9, DATG.Targets.CH.SignedInverseAndStability.nineVertNu i *
        (DATG.Core.MeasuredStability.mass DATG.Targets.CH.SignedInverseAndStability.nineVertX
          (DATG.Core.GaloisResidual.secondOutN
            DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i) -
         DATG.Core.MeasuredStability.mass DATG.Targets.CH.SignedInverseAndStability.nineVertX
          (DATG.Core.MeasuredStability.outNbhd
            DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i)) < 0) ∧
    (∑ i : Fin 9, DATG.Targets.CH.SignedInverseAndStability.nineVertNu i *
        (DATG.Core.MeasuredStability.mass DATG.Targets.CH.SignedInverseAndStability.nineVertX
          (DATG.Targets.CH.SignedInverseAndStability.nonAdjNbhd
            DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i) -
         DATG.Core.MeasuredStability.mass DATG.Targets.CH.SignedInverseAndStability.nineVertX
          (DATG.Core.MeasuredStability.outNbhd
            DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i)) =
      67008561202280398547379 / 4597251620870825586104000) ∧
    (0 < ∑ i : Fin 9, DATG.Targets.CH.SignedInverseAndStability.nineVertNu i *
        (DATG.Core.MeasuredStability.mass DATG.Targets.CH.SignedInverseAndStability.nineVertX
          (DATG.Targets.CH.SignedInverseAndStability.nonAdjNbhd
            DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i) -
         DATG.Core.MeasuredStability.mass DATG.Targets.CH.SignedInverseAndStability.nineVertX
          (DATG.Core.MeasuredStability.outNbhd
            DATG.Targets.CH.SignedInverseAndStability.nineVertDigraph i)))) ∧
  (∀ {r : ℕ}, 1 ≤ r →
      let D := DATG.Targets.CH.SignedInverseAndStability.threeLayerDigraph r
      let n : ℕ := (3 * r + 1) * (1 + 2 * r + 2 * r ^ 2)
      let L : ℕ := r + 4 * r ^ 2 + 6 * r ^ 3
      let x : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r → ℝ :=
        fun _ => 1 / (9 * (r : ℝ) + 1)
      let π : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r → ℝ :=
        DATG.Targets.CH.SignedInverseAndStability.threeLayerPi r
      let s : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r → ℝ :=
        fun u => DATG.Core.MeasuredStability.mass x (DATG.Core.MeasuredStability.outNbhd D u)
      let t : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r → ℝ :=
        fun u => DATG.Core.MeasuredStability.mass x (DATG.Core.MeasuredStability.inNbhd D u)
      let J_t : ℝ :=
        ∑ u : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r,
          π u * ((t u - s u) / s u)
      let Λ : ℝ :=
        ∑ u : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r, π u / s u
      let σ : ℝ :=
        ∑ u : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r, x u
      Fintype.card (DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r) = n ∧
      DATG.Core.GaloisResidual.QFree D 3 ∧
      D.IsStronglyConnected ∧
      (∀ u : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r,
        (DATG.Core.MeasuredStability.outNbhd D u).card = 3 * r) ∧
      (∀ i : Fin (3 * r + 1),
        (DATG.Core.MeasuredStability.inNbhd D (Sum.inl i)).card = L) ∧
      (∀ ij : Fin (3 * r + 1) × Fin (2 * r),
        (DATG.Core.MeasuredStability.inNbhd D (Sum.inr (Sum.inl ij))).card = 1) ∧
      (∀ ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r,
        (DATG.Core.MeasuredStability.inNbhd D (Sum.inr (Sum.inr ijk))).card = 1) ∧
      (∀ u : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r, 0 < x u) ∧
      (DATG.Targets.CH.SignedInverseAndStability.chLoadMat D 3 *ᵥ x = fun _ => 1) ∧
      (∀ u : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r, 0 < π u) ∧
      (∑ u : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r, π u = 1) ∧
      (∀ u : DATG.Targets.CH.SignedInverseAndStability.ThreeLayerVert r,
        π u = x u * ∑ v ∈ DATG.Core.MeasuredStability.inNbhd D u, π v / s v) ∧
      (J_t / ((σ - 1) * Λ) =
        (9 * (L : ℝ) + 8 - 51 * (r : ℝ)) / (17 * ((n : ℝ) - 1 - 9 * (r : ℝ)))) ∧
      (11 ≤ r → (1 / 2 : ℝ) < J_t / ((σ - 1) * Λ)) ∧
      (J_t / ((σ - 1) * Λ) < 1)) ∧
  (Filter.Tendsto
      (fun r : ℕ =>
        (9 * ((r + 4 * r ^ 2 + 6 * r ^ 3 : ℕ) : ℝ) + 8 - 51 * (r : ℝ)) /
          (17 * ((((3 * r + 1) * (1 + 2 * r + 2 * r ^ 2) : ℕ) : ℝ) - 1 - 9 * (r : ℝ))))
      Filter.atTop (nhds (9 / 17 : ℝ))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : DATG.Core.Coverage.Digraph V} {q : ℕ}, 1 ≤ q →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      ∀ {T : Finset V},
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T \
            DATG.Core.GaloisResidual.closedOut G T, w y <
          ((q : ℝ) - 1) * ∑ y ∈ DATG.Core.GaloisResidual.outBoundary G T, w y →
        ∀ (ℱ : Finset (Finset V)) (α : Finset V → ℝ) {k : ℝ}, 0 < k →
        (∀ S ∈ ℱ, S ⊆ T) → (∀ S ∈ ℱ, 0 ≤ α S) →
        (∀ v ∈ T, k ≤ ∑ S ∈ ℱ, if v ∈ S then α S else 0) →
        k * (∑ y ∈ DATG.Core.GaloisResidual.outBoundary G T, w y) ≤
          ∑ S ∈ ℱ, α S * (∑ y ∈ DATG.Core.GaloisResidual.outBoundary G S, w y) ∧
        k * (∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T, w y) <
          ∑ S ∈ ℱ, α S * ((q : ℝ) * (∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y) -
            ((q : ℝ) - 1) * (∑ y ∈ S, w y))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : DATG.Core.Coverage.Digraph V) (q : ℕ), 2 ≤ Fintype.card V →
      let P : Finset (Finset V) :=
        Finset.univ.filter fun S : Finset V => S.Nonempty ∧ S ≠ Finset.univ
      (¬ ∃ w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧
        ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
          ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \
              DATG.Core.GaloisResidual.closedOut G S, w y <
            ((q : ℝ) - 1) * ∑ y ∈ DATG.Core.GaloisResidual.outBoundary G S, w y) ↔
      (∃ α : Finset V → ℝ,
        (∀ S : Finset V, 0 ≤ α S) ∧
        (∑ S ∈ P, α S = 1) ∧
        ∀ y : V,
          ((q : ℝ) - 1) * (∑ S ∈ P, if y ∈ DATG.Core.GaloisResidual.outBoundary G S then α S else 0) ≤
            ∑ S ∈ P, if y ∈ DATG.Core.GaloisResidual.reachBall G q S \
              DATG.Core.GaloisResidual.closedOut G S then α S else 0)) ∧
  (∀ {V : Type u} [Fintype V] [Nonempty V]
      {G : DATG.Core.Coverage.Digraph V} {q s t r : ℕ},
      2 ≤ s → s * t ≤ q → DATG.Targets.CH.QFree G q →
      (∀ v : V, r ≤ (DATG.Core.LayeredGirth.outBall G v t \ {v}).card) →
      3 * s * r ≤ 4 * Fintype.card V) ∧
  (∀ {V : Type u} [Fintype V] [Nonempty V]
      {G : DATG.Core.Coverage.Digraph V} {q t r : ℕ},
      3 * t ≤ q → DATG.Targets.CH.QFree G q →
      (∀ v : V, r ≤ (DATG.Core.LayeredGirth.outBall G v t \ {v}).card) →
      200 * r ≤ 69 * Fintype.card V) ∧
  (∀ {V : Type u} [Fintype V] [Nonempty V]
      {G : DATG.Core.Coverage.Digraph V} {q s t r : ℕ},
      5800 ≤ s → s * t ≤ q → DATG.Targets.CH.QFree G q →
      (∀ v : V, r ≤ (DATG.Core.LayeredGirth.outBall G v t \ {v}).card) →
      25 * s * r ≤ 32 * Fintype.card V) ∧
  (Fintype.card (Fin 25) = 25 ∧
    DATG.Targets.CH.QFree DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 3 ∧
    DATG.Core.GaloisResidual.IsOriented DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 ∧
    (∀ u v : Fin 25,
      DATG.Core.DirectedConnectivity.StronglyReachable
        DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 u v) ∧
    (∀ v : Fin 25, 4 ≤ DATG.Targets.CH.outDeg DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 v) ∧
    DATG.Targets.CH.outDeg DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 0 = 4 ∧
    (DATG.Core.LayeredGirth.outLayer DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 0 1).card = 4 ∧
    (DATG.Core.LayeredGirth.outLayer DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 0 2).card = 4 ∧
    (DATG.Core.LayeredGirth.outLayer DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 0 3).card = 3 ∧
    (DATG.Core.GaloisResidual.reachBall DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 3 {0} \
      DATG.Core.GaloisResidual.closedOut DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 {0}).card = 7 ∧
    (DATG.Core.GaloisResidual.reachBall DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 3 {0} \
      DATG.Core.GaloisResidual.closedOut DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 {0}).card <
      2 * DATG.Targets.CH.outDeg DATG.Targets.CH.FlagSOSCerts.obstr25SNC3 0) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V},
      2 ≤ Fintype.card V → D.IsStronglyConnected → ∀ {q : ℕ}, 1 ≤ q →
      ∀ {x π : V → ℝ}, (∀ i, 0 < x i) →
      DATG.Targets.CH.SignedInverseAndStability.chLoadMat D q *ᵥ x = (fun _ => 1) →
      (∀ i, 0 < π i) →
      (DATG.Targets.CH.ConnectivityAndStationary.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      let L := DATG.Core.StationaryQuadratic.secondMarkov D (q : ℝ) x
      let m := DATG.Core.StationaryQuadratic.dualProb π
        (DATG.Core.StationaryQuadratic.outMass D x)
      DATG.Core.SpectralPerron.IsPrimitive L ∧
      DATG.Core.SpectralPerron.perronRoot L = 1 ∧
      ∀ i j : V, Filter.Tendsto (fun r : ℕ => (L ^ r) i j) Filter.atTop (nhds (m j))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V} {q : ℕ},
      DATG.Core.SignedSupport.IsMinimalPosSupport
        (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D q) →
      let B : Matrix V V ℝ := (DATG.Targets.CH.SignedInverseAndStability.chSignedMat D q)⁻¹
      let u : V → ℝ := B *ᵥ fun _ => 1
      let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
      let T : ℝ := ∑ i : V, u i
      let x : V → ℝ := fun i => u i / (T + 1)
      let y : V → ℝ := fun i => v i / (T + 1)
      0 < T ∧
      (∀ i : V, 0 < x i) ∧
      (∀ i : V, 0 < y i) ∧
      DATG.Targets.CH.SignedInverseAndStability.chLoadMat D q *ᵥ x = (fun _ => 1) ∧
      DATG.Targets.CH.SignedInverseAndStability.chLoadMat D.op q *ᵥ y = (fun _ => 1) ∧
      ∑ i : V, x i = T / (T + 1) ∧
      ∑ i : V, y i = T / (T + 1) ∧
      (∀ π : V → ℝ, (∀ i, 0 < π i) →
        (DATG.Targets.CH.ConnectivityAndStationary.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
        1 / T ≤ DATG.Core.StationaryQuadratic.stationaryQuad D (q : ℝ)
          (DATG.Core.StationaryQuadratic.dualProb π
            (DATG.Core.StationaryQuadratic.outMass D x)) - 1) ∧
      (∀ π_op : V → ℝ, (∀ i, 0 < π_op i) →
        (DATG.Targets.CH.ConnectivityAndStationary.weightBiasedMarkov D.op y)ᵀ *ᵥ π_op = π_op →
        1 / T ≤ DATG.Core.StationaryQuadratic.stationaryQuad D.op (q : ℝ)
          (DATG.Core.StationaryQuadratic.dualProb π_op
            (DATG.Core.StationaryQuadratic.outMass D.op y)) - 1) ∧
      (q = 3 → DATG.Core.GaloisResidual.QFree D 3 → ∀ π : V → ℝ, (∀ i, 0 < π i) →
        (DATG.Targets.CH.ConnectivityAndStationary.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
        0 ≤ DATG.Core.StationaryQuadratic.stationaryScore D x π →
        1 / T ≤ DATG.Core.StationaryQuadratic.stationaryStepCorrection D x
          (DATG.Core.StationaryQuadratic.dualProb π
            (DATG.Core.StationaryQuadratic.outMass D x))
          (DATG.Core.StationaryQuadratic.normPotential π x
            (DATG.Core.StationaryQuadratic.outMass D x)))) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {q d : ℕ},
      3 ≤ q → 1 ≤ d →
      ∀ (D : DATG.Core.Coverage.Digraph V), DATG.Core.GaloisResidual.QFree D q →
      ∀ (w p : V → ℝ), (∀ x, 0 ≤ w x) → (∀ x, 0 ≤ p x) →
      ∀ (part : Fin (q * d + 1) → Finset V),
      (Pairwise fun i j => Disjoint (part i) (part j)) →
      Finset.univ.biUnion part = Finset.univ →
      ∀ H : Matrix V V ℝ,
      (∀ i j : Fin (q * d + 1),
        DATG.Core.MeasuredStability.CyclicIntervalRel (q * d + 1) d i j →
        ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1) →
      (∀ x : V,
        w x + (q : ℝ) * DATG.Core.MeasuredStability.mass w
          (DATG.Core.MeasuredStability.outNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32) →
      (∀ x : V,
        p x + (q : ℝ) * DATG.Core.MeasuredStability.mass p
          (DATG.Core.MeasuredStability.inNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32) →
      (∀ i,
        1 - DATG.Core.MeasuredStability.cleanupEta q d / 2 ≤
          DATG.Core.MeasuredStability.mass w (part i) ∧
        DATG.Core.MeasuredStability.mass w (part i) ≤
          1 + DATG.Core.MeasuredStability.cleanupEta q d / 2) →
      (∀ i,
        1 - DATG.Core.MeasuredStability.cleanupEta q d / 2 ≤
          DATG.Core.MeasuredStability.mass p (part i) ∧
        DATG.Core.MeasuredStability.mass p (part i) ≤
          1 + DATG.Core.MeasuredStability.cleanupEta q d / 2) →
      Real.sqrt (d : ℝ) *
          DATG.Core.SpectralGap.singularVal1
            (H - DATG.Targets.CH.SignedInverseAndStability.adjMat D) *
          (∑ x : V, (w x + p x) ^ 2) ≤
        (DATG.Core.MeasuredStability.cleanupEta q d) ^ 2 / 8 →
      (q = 3 → ∀ i, ∑ x ∈ part i, max (w x - p x) 0 ≤ 1 / 16) →
      ∃ K : Fin (q * d + 1) → Finset V, ∃ label : V → Fin (q * d + 1),
        (∀ i, K i ⊆ part i) ∧
        (∀ i, 1 - DATG.Core.MeasuredStability.cleanupEta q d ≤
          DATG.Core.MeasuredStability.mass w (K i)) ∧
        (∀ i, ∀ u ∈ K i, label u = i) ∧
        (∀ x y : V, D.adj x y → label x ≠ label y →
          DATG.Core.MeasuredStability.CyclicIntervalRel (q * d + 1) d (label x) (label y)))

/-- **Bundle 9 (`datg_bundle_target_ch`)**: Paper 4 — Direct 1-Sum/Subst CH, Layered-Power Flag-SOS,
Real-Slack Minimax, Astra #120 & Fin-25 Obstructions (16 flagship theorems). -/
theorem datg_bundle_target_ch : TargetCHSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ D v A B
    exact DATG.Targets.CH.oneSum_partition_iff_isOneCut D v A B
  · intro V _ _ D q v A B hcut hA hB w hw
    exact DATG.Targets.CH.direct_oneCut_weighted_ch hcut hA hB w hw
  · intro ι _ _ α _ _ B H D q hsub hB hH w hw
    exact DATG.Targets.CH.direct_subBlowup_weighted_ch hsub hB hH w hw
  · exact DATG.Targets.CH.SignedInverseAndStability.threeBlock_algebraic_obstruction
  · exact DATG.Targets.CH.SignedInverseAndStability.nineVert_secondNbhd_vs_nonNbhd_separation
  · intro r hr
    exact DATG.Targets.CH.SignedInverseAndStability.threeLayer_infinite_nine_seventeenths_family hr
  · exact DATG.Targets.CH.SignedInverseAndStability.threeLayer_ratio_tendsto_nine_seventeenths
  · intro V _ _ G q hq w hw T hT ℱ α k hk hsub hα hcov
    exact DATG.Targets.CH.FlagSOSCerts.shearer_polymatroid_subset_dominance_real
      hq hw hT ℱ α hk hsub hα hcov
  · intro V _ _ G q hcard
    exact DATG.Targets.CH.FlagSOSCerts.hcontract_real_infeasible_iff_exists_columnwise_dual
      G q hcard
  · intro V _ _ G q s t r hs hst hQ hball
    exact DATG.Targets.CH.FlagSOSCerts.layered_power_flagSOS_three_fourths hs hst hQ hball
  · intro V _ _ G q t r h3t hQ hball
    exact DATG.Targets.CH.FlagSOSCerts.layered_power_flagSOS_sixtyNine_twoHundredths h3t hQ hball
  · intro V _ _ G q s t r hs hst hQ hball
    exact DATG.Targets.CH.FlagSOSCerts.layered_power_flagSOS_twentyFive_thirtyTwo hs hst hQ hball
  · exact DATG.Targets.CH.FlagSOSCerts.obstr25SNC3_witness
  · intro V _ _ _ D hcard hSC q hq x π hx hload hπ hPπ
    exact DATG.Targets.CH.ConnectivityAndStationary.ch_secondMarkov_pow_tendsto
      hcard hSC hq hx hload hπ hPπ
  · intro V _ _ _ D q hmin
    exact DATG.Targets.CH.ConnectivityAndStationary.ch_minimal_failure_stationaryQuad_ge hmin
  · intro V _ _ _ q d hq hd D hQFree w p hw hp part hdisj hcov H hH hwl hpl hwp hpp hspec hdisc
    exact DATG.Targets.CH.ConnectivityAndStationary.ch_twoLaw_spectral_interval_cleanup
      hq hd D hQFree w p hw hp part hdisj hcov H hH hwl hpl hwp hpp hspec hdisc

/-- **DATG v3.5 Modular Master Showcase**: unified 1-line conjunction of all 9 named domain
bundles (90 flagship Wave B + Wave C1 + Wave C2 theorems). -/
theorem datg_v35_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch⟩

/-- Type specification for Bundle 10 (`datg_bundle_upper_half_plane`): Sovereign `DATG.Core`
Engines #29–#32 (`DegeneratePeeling`, `RepairSampling`, `BackwardSeparator`, &
`LightCycleCharge`) and `DATG.Targets.CH.UpperHalfPlane` — zero-exception all-`q` unweighted &
continuous real-weighted CH upper half-plane (`0 < δ ≤ q`) and unconditional first subdiagonal
(`0 < δ ≤ q + 1`, `w v ≥ 1`, unbounded `w_max`), out-prime subdiagonal growth & exact radius-`2`
sharpness witness, subdiagonal unit-record trap extraction, exact Farkas weighted peeling
(`x_y`-cancellation), and all-`s` sharp layered-power ball pullback (19 flagship theorems). -/
def UpperHalfPlaneSpec : Prop :=
  -- (1) Non-uniform fiber blowup preserves QFree(q)
  (∀ {V : Type u} [Fintype V] (G : DATG.Core.Coverage.Digraph V) (m : V → ℕ) {q : ℕ},
      DATG.Core.GaloisResidual.QFree G q →
      DATG.Core.GaloisResidual.QFree (DATG.Core.DegeneratePeeling.fiberBlowup G m) q) ∧
  -- (2) 16-Line Continuous Real-Weighted Shen Half-Radius Growth (w v ≥ 1, unbounded w_max)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q : ℕ} (_ : 1 ≤ q) (_ : DATG.Core.GaloisResidual.QFree G q)
      {w : V → ℝ} (_ : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (_ : 0 < δ)
      (_ : δ ≤ ((q / 2 : ℕ) : ℝ) + 1) (_ : ∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v),
      ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
        (j : ℝ) * δ ≤
          DATG.Core.LayeredGirth.wSet w (DATG.Core.DegeneratePeeling.puncturedOutBall G o j)) ∧
  -- (3) Continuous Real-Weighted Shen Second-Moment Order (W ≥ qδ + (∑ w_v^2)/W)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q : ℕ} (_ : 1 ≤ q) (_ : DATG.Core.GaloisResidual.QFree G q)
      {w : V → ℝ} (_ : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (_ : 0 < δ)
      (_ : δ ≤ ((q / 2 : ℕ) : ℝ) + 1) (_ : ∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v),
      (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / DATG.Core.LayeredGirth.totalWeight w ≤
        DATG.Core.LayeredGirth.totalWeight w) ∧
  -- (4) Continuous Real-Weighted Radius-2 Ball Growth (q ≥ 2, 0 < δ ≤ q, unbounded w_max)
  (∀ {V : Type u} [Fintype V] (G : DATG.Core.Coverage.Digraph V)
      {q : ℕ} (_ : 2 ≤ q) (_ : DATG.Core.GaloisResidual.QFree G q)
      {w : V → ℝ} (_ : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (_ : 0 < δ) (_ : δ ≤ (q : ℝ))
      (_ : ∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v),
      ∀ o : V, 2 * δ ≤
        DATG.Core.LayeredGirth.wSet w (DATG.Core.DegeneratePeeling.puncturedOutBall G o 2)) ∧
  -- (5) Exact Farkas Weighted Prefix-Repair Peeling (x_y-Cancellation Law)
  (∀ {V : Type u} [Fintype V] (G : DATG.Core.Coverage.Digraph V) {q : ℕ} (_ : 1 ≤ q)
      (x : V → ℝ) (Y : Finset V) (_ : ∀ v ∈ Y, 0 ≤ x v) (b_w : ℝ)
      (_ : ∀ y ∈ Y, (q : ℝ) * (1 - b_w) ≤
        x y + (q : ℝ) * DATG.Core.LayeredGirth.wSet x (G.outN {y} ∩ Y))
      (_ : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
        ∃ y ∈ S, x y + (q : ℝ) * DATG.Core.LayeredGirth.wSet x (G.outN {y} ∩ S) ≤
          DATG.Core.LayeredGirth.wSet x S),
      ∃ e : Fin Y.card ≃ {y : V // y ∈ Y},
        ∀ i : Fin Y.card,
          1 - b_w - DATG.Core.LayeredGirth.wSet x Y / (q : ℝ) ≤
            DATG.Core.LayeredGirth.wSet x
              (G.outN {(e i).1} ∩ DATG.Core.DegeneratePeeling.earlierSet Y e i)) ∧
  -- (6) 100%-Table-Free Unweighted 3/4 Linear Window (q ≥ 70, 4d ≤ 3q)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q d : ℕ} (_ : 70 ≤ q) (_ : 1 ≤ d) (_ : 4 * d ≤ 3 * q)
      (_ : DATG.Core.GaloisResidual.QFree G q)
      (_ : ∀ v : V, d ≤ DATG.Core.LayeredGirth.outDeg G v),
      (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
        j * d ≤ (DATG.Core.DegeneratePeeling.puncturedOutBall G o j).card) ∧
      q * d + 1 ≤ Fintype.card V) ∧
  -- (7) 100%-Table-Free Unweighted 5/6 Linear Window (q ≥ 74, 6d ≤ 5q)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q d : ℕ} (_ : 74 ≤ q) (_ : 1 ≤ d) (_ : 6 * d ≤ 5 * q)
      (_ : DATG.Core.GaloisResidual.QFree G q)
      (_ : ∀ v : V, d ≤ DATG.Core.LayeredGirth.outDeg G v),
      (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
        j * d ≤ (DATG.Core.DegeneratePeeling.puncturedOutBall G o j).card) ∧
      q * d + 1 ≤ Fintype.card V) ∧
  -- (8) 100%-Table-Free Unweighted Full Diagonal Window (q ≥ 83, 1 ≤ d ≤ q)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q d : ℕ} (_ : 83 ≤ q) (_ : 1 ≤ d) (_ : d ≤ q)
      (_ : DATG.Core.GaloisResidual.QFree G q)
      (_ : ∀ v : V, d ≤ DATG.Core.LayeredGirth.outDeg G v),
      (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
        j * d ≤ (DATG.Core.DegeneratePeeling.puncturedOutBall G o j).card) ∧
      q * d + 1 ≤ Fintype.card V) ∧
  -- (9) 100%-Table-Free Subdiagonal Unit-Record Trap Extraction (q ≥ 89, 1 ≤ d ≤ q + 3)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q d j : ℕ} (_ : 89 ≤ q) (_ : 1 ≤ d) (_ : d ≤ q + 3)
      (_ : DATG.Core.GaloisResidual.QFree G q)
      (_ : ∀ v : V, d ≤ DATG.Core.LayeredGirth.outDeg G v)
      (_ : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : DATG.Core.Coverage.Digraph W),
        DATG.Core.GaloisResidual.QFree H q →
        (∀ x : W, d - 1 ≤ DATG.Core.LayeredGirth.outDeg H x) →
        q * (d - 1) + 1 ≤ Fintype.card W)
      (o : V) (_ : 1 ≤ j) (_ : j ≤ (q + 1) / 2 + 1)
      (_ : (DATG.Core.DegeneratePeeling.puncturedOutBall G o j).card < j * d)
      (_ : ∀ k : ℕ, k < j →
        k * d ≤ (DATG.Core.DegeneratePeeling.puncturedOutBall G o k).card),
      ∃ T : Finset V, T ⊆ DATG.Core.LayeredGirth.outLayer G o (j - 1) ∧ T.Nonempty ∧
        (∀ u ∈ T, 1 ≤ (G.outN {u} ∩ T).card) ∧
        q + 1 ≤ T.card ∧ T.card ≤ d ∧
        DATG.Core.GaloisResidual.outBoundary G T = DATG.Core.LayeredGirth.outLayer G o j ∧
        (DATG.Core.GaloisResidual.outBoundary G T).card = d - 1 ∧
        (∀ x ∈ T, ∀ y ∈ T, ∃ k : ℕ, DATG.Core.GaloisResidual.ReachInOn G T k x y)) ∧
  -- (10) 100%-Table-Free Continuous Real-Weighted Full Diagonal (q ≥ 185, 0 < δ ≤ q, w v ≥ 1)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q : ℕ} (_ : 185 ≤ q) (_ : DATG.Core.GaloisResidual.QFree G q)
      {w : V → ℝ} (_ : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (_ : 0 < δ) (_ : δ ≤ (q : ℝ))
      (_ : ∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v),
      (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
        (j : ℝ) * δ ≤
          DATG.Core.LayeredGirth.wSet w (DATG.Core.DegeneratePeeling.puncturedOutBall G o j)) ∧
      (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / DATG.Core.LayeredGirth.totalWeight w ≤
        DATG.Core.LayeredGirth.totalWeight w) ∧
  -- (11) Sharp Layered-Power Diagonal Ball Pullback (s = q / t ≥ 83, |V| ≤ s^2)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V) {q t : ℕ}
      (_ : DATG.Core.GaloisResidual.QFree G q) (_ : 83 ≤ q / t)
      (_ : Fintype.card V ≤ (q / t) * (q / t)),
      ∃ v : V, (DATG.Core.DegeneratePeeling.puncturedOutBall G v t).card ≤
        (Fintype.card V - 1) / (q / t)) ∧
  -- (12) Sharp Layered-Power 5/6-Window Ball Pullback (s = q / t ≥ 74, 6(|V| - 1) ≤ 5 s^2)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V) {q t : ℕ}
      (_ : DATG.Core.GaloisResidual.QFree G q) (_ : 74 ≤ q / t)
      (_ : 6 * (Fintype.card V - 1) ≤ 5 * (q / t) * (q / t)),
      ∃ v : V, (DATG.Core.DegeneratePeeling.puncturedOutBall G v t).card ≤
        (Fintype.card V - 1) / (q / t)) ∧
  -- (13) Zero-Exception All-q Unweighted Upper Half-Plane (ALL q ≥ 1, 1 ≤ d ≤ q)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q d : ℕ} (_ : 1 ≤ q) (_ : 1 ≤ d) (_ : d ≤ q)
      (_ : DATG.Core.GaloisResidual.QFree G q)
      (_ : ∀ v : V, d ≤ DATG.Core.LayeredGirth.outDeg G v),
      q * d + 1 ≤ Fintype.card V) ∧
  -- (14) Unconditional All-q Unweighted First Subdiagonal (ALL q ≥ 1, 1 ≤ d ≤ q + 1)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q d : ℕ} (_ : 1 ≤ q) (_ : 1 ≤ d) (_ : d ≤ q + 1)
      (_ : DATG.Core.GaloisResidual.QFree G q)
      (_ : ∀ v : V, d ≤ DATG.Core.LayeredGirth.outDeg G v),
      q * d + 1 ≤ Fintype.card V) ∧
  -- (15) Zero-Exception All-q Continuous Real-Weighted Full Diagonal (ALL q ≥ 1, 0 < δ ≤ q)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q : ℕ} (_ : 1 ≤ q) (_ : DATG.Core.GaloisResidual.QFree G q)
      {w : V → ℝ} (_ : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (_ : 0 < δ) (_ : δ ≤ (q : ℝ))
      (_ : ∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v),
      (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
        (j : ℝ) * δ ≤
          DATG.Core.LayeredGirth.wSet w (DATG.Core.DegeneratePeeling.puncturedOutBall G o j)) ∧
      (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / DATG.Core.LayeredGirth.totalWeight w ≤
        DATG.Core.LayeredGirth.totalWeight w) ∧
  -- (16) Zero-Exception All-q Out-Prime Continuous Real-Weighted First Subdiagonal (0 < δ ≤ q + 1)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q : ℕ} (_ : 1 ≤ q) (_ : DATG.Core.GaloisResidual.QFree G q)
      (_ : DATG.Core.LightCycleCharge.IsOutPrime G)
      {w : V → ℝ} (_ : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (_ : 0 < δ) (_ : δ ≤ ((q + 1 : ℕ) : ℝ))
      (_ : ∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v),
      (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
        (j : ℝ) * δ ≤
          DATG.Core.LayeredGirth.wSet w (DATG.Core.DegeneratePeeling.puncturedOutBall G o j)) ∧
      (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / DATG.Core.LayeredGirth.totalWeight w ≤
        DATG.Core.LayeredGirth.totalWeight w) ∧
  -- (17) Unconditional All-q Continuous Real-Weighted First Subdiagonal Order (q * δ + 1 ≤ W)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V)
      {q : ℕ} (_ : 1 ≤ q) (_ : DATG.Core.GaloisResidual.QFree G q)
      {w : V → ℝ} (_ : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (_ : 0 < δ) (_ : δ ≤ ((q + 1 : ℕ) : ℝ))
      (_ : ∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v),
      (q : ℝ) * δ + 1 ≤ DATG.Core.LayeredGirth.totalWeight w) ∧
  -- (18) Zero-Exception All-s Sharp Layered-Power Subdiagonal Pullback (1 ≤ q / t, |V| ≤ s(s+1))
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V) {q t : ℕ}
      (_ : DATG.Core.GaloisResidual.QFree G q) (_ : 1 ≤ q / t)
      (_ : Fintype.card V ≤ (q / t) * ((q / t) + 1)),
      ∃ v : V, (DATG.Core.DegeneratePeeling.puncturedOutBall G v t).card ≤
        (Fintype.card V - 1) / (q / t)) ∧
  -- (19) Exact Out-Prime Radius-2 Sharpness Witness (q ≥ 2, q + 1 < δ ≤ q + 2)
  (∀ {q : ℕ} (hq : 2 ≤ q) {δ : ℝ}, ((q + 1 : ℕ) : ℝ) < δ → δ ≤ ((q + 2 : ℕ) : ℝ) →
      let G := DATG.Core.LightCycleCharge.sharpDigraph q hq
      let w := DATG.Core.LightCycleCharge.sharpWeight q δ
      DATG.Core.GaloisResidual.QFree G q ∧ DATG.Core.LightCycleCharge.IsOutPrime G ∧
      (∀ v : DATG.Core.LightCycleCharge.SharpVert q, (1 : ℝ) ≤ w v) ∧
      (∀ v : DATG.Core.LightCycleCharge.SharpVert q, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v) ∧
      DATG.Core.LayeredGirth.wSet w (DATG.Core.DegeneratePeeling.puncturedOutBall G .root 2) <
        2 * δ)

/-- **Bundle 10 (`datg_bundle_upper_half_plane`)**: Paper 6 — Zero-Exception All-`q` CH Upper
Half-Plane (`0 < δ ≤ q`) and Unconditional First Subdiagonal (`0 < δ ≤ q + 1`), Out-Prime
Subdiagonal Growth & Exact Radius-`2` Sharpness, Zero-Cloning Continuous Real-Weighted Shen &
Diagonal (`w v ≥ 1`, unbounded `w_max`), Exact Farkas Peeling (`x_y`-Cancellation), and All-`s`
Sharp Layered-Power Pullback (19 flagship theorems). -/
theorem datg_bundle_upper_half_plane : UpperHalfPlaneSpec.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ G m q hQ
    exact DATG.Core.DegeneratePeeling.fiberBlowup_qFree (G := G) (m := m) hQ
  · intro V _ _ G q hq hQ w hw δ hδ_pos hδ_le hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_shen_halfRadius
      G hq hQ hw hδ_pos hδ_le hdeg
  · intro V _ _ G q hq hQ w hw δ hδ_pos hδ_le hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_shen_order_secondMoment
      G hq hQ hw hδ_pos hδ_le hdeg
  · intro V _ G q hq hQ w hw δ hδ_pos hδq hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_radius_two_ball_growth
      G hq hQ hw hδ_pos hδq hdeg
  · intro V _ G q hq x Y hx b_w hscore horacle
    exact DATG.Targets.CH.UpperHalfPlane.ch_exact_farkas_weighted_peeling
      G hq x Y hx b_w hscore horacle
  · intro V _ _ G q d hq hd1 h34 hQ hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_threeFourths_linear_window G hq hd1 h34 hQ hdeg
  · intro V _ _ G q d hq hd1 h56 hQ hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_fiveSixths_linear_window G hq hd1 h56 hQ hdeg
  · intro V _ _ G q d hq hd1 hdq hQ hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_diagonal_window G hq hd1 hdq hQ hdeg
  · intro V _ _ G q d j hq hd1 hd_hi hQ hdeg hord_D o hj1 hjl hj_fail hj_prev
    exact DATG.Targets.CH.UpperHalfPlane.ch_unit_record_ball_window
      G hq hd1 hd_hi hQ hdeg hord_D o hj1 hjl hj_fail hj_prev
  · intro V _ _ G q hq hQ w hw δ hδ_pos hδq hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_diagonal_bound
      G hq hQ hw hδ_pos hδq hdeg
  · intro V _ _ G q t hQ hs hn
    exact DATG.Targets.CH.UpperHalfPlane.ch_layered_power_sharp_ball_bound_diagonal G hQ hs hn
  · intro V _ _ G q t hQ hs hn
    exact DATG.Targets.CH.UpperHalfPlane.ch_layered_power_sharp_ball_bound_fiveSixths G hQ hs hn
  · intro V _ _ G q d hq hd hdq hQ hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_upper_half_plane_all G hq hd hdq hQ hdeg
  · intro V _ _ G q d hq hd hdq hQ hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_subdiagonal_all G hq hd hdq hQ hdeg
  · intro V _ _ G q hq hQ w hw δ hδ_pos hδq hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_diagonal_allQ G hq hQ hw hδ_pos hδq hdeg
  · intro V _ _ G q hq hQ hP w hw δ hδ_pos hδ_le hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_subdiagonal_outPrime_allQ
      G hq hQ hP hw hδ_pos hδ_le hdeg
  · intro V _ _ G q hq hQ w hw δ hδ_pos hδ_le hdeg
    exact DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_subdiagonal_order_allQ
      G hq hQ hw hδ_pos hδ_le hdeg
  · intro V _ _ G q t hQ hs hn
    exact DATG.Targets.CH.UpperHalfPlane.ch_layered_power_sharp_ball_bound_allS G hQ hs hn
  · intro q hq δ hδ_gt hδ_le
    exact DATG.Targets.CH.UpperHalfPlane.ch_outPrime_sharp_radius_two_witness hq hδ_gt hδ_le

/-- **DATG v3.6 Modular Master Showcase**: unified 1-line conjunction of all 10 named domain
bundles (109 flagship theorems across all 32 Core engines and 6 Target pillars). -/
theorem datg_v36_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane⟩

/-- Type specification for Bundle 11 (`datg_bundle_signed_traversal_marked_maps`): Sovereign
`DATG.Core` Engines #33–#36 (`SignedTraversal`, `OrientationBalance`, `MapPeriods`, &
`MapSectors`) together with triple-target exports `DATG.Targets.Woodall.TwoFaces`,
`DATG.Targets.NL.MarkedFaces`, and `DATG.Targets.ES.MarkedAsym` — pure signed-traversal switching
& simultaneous precoloring, crossing-supermodular & hierarchical orientation balancing, spherical
shore-period exact 2-of-3 linear orders / 3-strong-flips / Woodall `k = 3` (including the cut-side
two-arbitrary-faces dual theorem), close-pole planar sector decomposition & unconditional two-mark
acyclic 2-coloring (connected and componentwise), and digons-allowed single- & multi-component
marked-face `ES-QK` half-bounds including weighted half-weight quasi-kernels (21 flagship theorems). -/
def SignedTraversalMarkedMapsSpec : Prop :=
  -- (1) Engine #33: Two-Mark Prefix Switch & Split to Exact 3-Way DAG Flips + Exact 2-of-3 Orders
  (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] {src dst : E → V} {c : E → Bool}
      {S : Finset V} {p : V → Bool} (_ : S.card ≤ 2)
      (hA : ∀ u w, DATG.Core.SignedTraversal.IsSimpleCircuit src dst u w →
        1 ≤ DATG.Core.SignedTraversal.walkA c w)
      (_ : ∀ u w, DATG.Core.SignedTraversal.IsSimpleCircuit src dst u w →
        2 ≤ DATG.Core.SignedTraversal.walkR c w)
      (_ : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e))),
      let hloop := DATG.Core.SignedTraversal.loopless_of_simple_circuit_A_pos hA
      ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
        (∀ i : Fin 3, ∀ cyc : List V,
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
        (∀ (i : Fin 3) (e : E),
          if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
          else (ord i (src e)).1 < (ord i (dst e)).1) ∧
        (∀ e : E,
          (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2)) ∧
  -- (2) Engine #33: Simultaneous Marked-Source Acyclic 2-Coloring
  (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] {src dst : E → V} {c : E → Bool}
      {S : Finset V} {p : V → Bool} (hloop : ∀ e : E, src e ≠ dst e)
      (_ : ∀ e : E, ¬ (src e ∈ S ∧ dst e ∈ S))
      (_ : ∀ e : E, (src e ∈ S → c e = false) ∧ (dst e ∈ S → c e = true))
      (_ : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e)))
      (_ : ∀ u w, DATG.Core.SignedTraversal.IsSimpleCircuit src dst u w → (∀ s ∈ w, s.2 = false) →
        (∀ x ∈ w.map (DATG.Core.SignedTraversal.stepSrc src dst), x ∉ S) →
        1 ≤ DATG.Core.SignedTraversal.walkR c w)
      (_ : ∀ u w, DATG.Core.SignedTraversal.IsSimpleCircuit src dst u w → (∀ s ∈ w, s.2 = false) →
        let t := ((w.map (DATG.Core.SignedTraversal.stepSrc src dst)).filter
          (fun x => decide (x ∈ S))).length
        1 ≤ t → (t : ℤ) < DATG.Core.SignedTraversal.walkR c w),
      let D := DATG.Core.SignedTraversal.flipDigraph src dst (fun _ => false) hloop
      let U₀ : Finset V := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset V := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List V, DATG.Core.DirectedConnectivity.IsDirCycle D cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List V, DATG.Core.DirectedConnectivity.IsDirCycle D cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : V → Bool, (∀ v : V, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List V),
          DATG.Core.DirectedConnectivity.IsDirCycle D cyc → ¬ (∀ v ∈ cyc, q v = b))) ∧
  -- (3) Engine #34: Multiplicity-3 Crossing-Supermodular Outdegree Decomposition
  (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]
      (u v : E → V) (d : V → ℕ)
      (_ : ∑ x : V, d x = 3 * Fintype.card E)
      (_ : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
        3 + 3 * DATG.Core.OrientationBalance.internalCount u v X ≤ ∑ x ∈ X, d x),
      ∃ a : Fin 3 → V → ℕ,
        (∀ (i : Fin 3) (x : V), d x / 3 ≤ a i x ∧ a i x ≤ (d x + 2) / 3) ∧
        (∀ i : Fin 3, ∑ x : V, a i x = Fintype.card E) ∧
        (∀ (i : Fin 3) (X : Finset V), X.Nonempty → X ≠ Finset.univ →
          1 + DATG.Core.OrientationBalance.internalCount u v X ≤ ∑ x ∈ X, a i x) ∧
        (∀ x : V, a 0 x + a 1 x + a 2 x = d x)) ∧
  -- (4) Engine #34: Multiplicity-3 Grouped Even-Residual Orientation Selector
  (∀ {V : Type u} {E : Type v} {G : Type w}
      [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq G]
      (u v : E → V) (b : V → ℕ)
      (_ : ∑ x : V, b x = 3 * Fintype.card E)
      (_ : ∀ X : Finset V, 3 * DATG.Core.OrientationBalance.internalCount u v X ≤ ∑ x ∈ X, b x)
      (grp : V → G) (g₁ g₂ : G)
      (_ : ∀ g : G, g ≠ g₁ → g ≠ g₂ →
        3 ∣ ∑ x ∈ Finset.univ.filter (fun x : V => grp x = g), b x),
      ∃ (dir : Fin 3 → E → Bool) (i₀ : Fin 3),
        (∀ x : V, ∑ i : Fin 3, DATG.Core.OrientationBalance.oriOutDeg u v (dir i) x = b x) ∧
        (∀ g : G,
          let Ug := Finset.univ.filter fun x : V => grp x = g
          Even (∑ x ∈ Ug, b x - ∑ x ∈ Ug, DATG.Core.OrientationBalance.oriOutDeg u v (dir i₀) x)) ∧
        (∀ X : Finset V, (∀ x y : V, grp x = grp y → (x ∈ X ↔ y ∈ X)) →
          |3 * (∑ x ∈ X, (DATG.Core.OrientationBalance.oriOutDeg u v (dir i₀) x : ℤ)) -
            (∑ x ∈ X, (b x : ℤ))| ≤ 2)) ∧
  -- (5) Engine #35: Two-Mark Exact 3-Way DAG Flips & Exact 2-of-3 Linear Orders
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (_ : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
      (S : Finset M.Vertex) (_ : S.card ≤ 2)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
        (∀ i : Fin 3, ∀ cyc : List M.Vertex,
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun e => decide (col e = i)) hloop)
              cyc) ∧
        (∀ (i : Fin 3) (e : M.FwdDarts),
          if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
          else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
        (∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2)) ∧
  -- (6) Engine #35: Separated-Marks Exact 2-of-3 Orders & Simultaneous 2-Dicoloring
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (_ : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
      (S : Finset M.Vertex) (_ : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
      (assign : M.Face → Option M.Vertex)
      (_ : ∀ f m, assign f = some m → m ∈ S ∧ DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) → (assign f).isSome)
      (m₁ m₂ : M.Vertex)
      (_ : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
        3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), DATG.Core.MapPeriods.faceLoad M f)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.SignedTraversal.IsSimpleCircuit M.src M.tgt u w →
        3 * (((w.map (DATG.Core.SignedTraversal.stepSrc M.src M.tgt)).filter
          fun x => decide (x ∈ S)).length : ℤ) ≤ DATG.Core.SignedTraversal.walkK w),
      (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
        (∀ i : Fin 3, ∀ cyc : List M.Vertex,
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun e => decide (col e = i)) hloop)
              cyc) ∧
        (∀ (i : Fin 3) (e : M.FwdDarts),
          if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
          else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
        (∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2)) ∧
      (∃ (p : M.Vertex → Bool),
        let Dpr := DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun _ => false) hloop
        let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
        let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
        Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
        U₀ ∪ U₁ ∪ S = Finset.univ ∧
        (∀ cyc : List M.Vertex, DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc →
          ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
        (∀ cyc : List M.Vertex, DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc →
          ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
        (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          ∀ (b : Bool) (cyc : List M.Vertex),
            DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)))) ∧
  -- (7) Engine #36: Close-Poles Planar Sector 2-Dicoloring Theorem
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (a b : M.Vertex) (_ : a ≠ b)
      (_ : (∃ d : D, M.vertOf d = a ∧ M.vertOf (M.α d) = b) ∨
        (∃ u : M.Vertex, (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = u) ∧
          (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = u)))
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        DATG.Core.MapPeriods.FaceIncident M.toCombMap a f ∨
        DATG.Core.MapPeriods.FaceIncident M.toCombMap b f),
      ∃ col : M.Vertex → Fin 2,
        (M.toDigraph hS).IsAcyclicColoring 2 col ∧ col a = 1 ∧ col b = 1) ∧
  -- (8) Engine #36: Unified Connected Two-Mark Core Acyclic 2-Coloring Theorem
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (S : Finset M.Vertex) (_ : S.card ≤ 2)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      ∃ col : M.Vertex → Fin 2,
        (M.toDigraph hS).IsAcyclicColoring 2 col ∧ ∀ u ∈ S, ∀ v ∈ S, col u = col v) ∧
  -- (9) Engine #36: Componentwise Unconditional Two-Mark Core Acyclic 2-Coloring Theorem
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (_ : ∀ c : M.Comp, ∃ S_c : Finset M.Vertex, S_c.card ≤ 2 ∧
        ∀ f : M.Face, DATG.Core.MapSectors.faceComp M.toCombMap f = c →
          ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
          ∃ v ∈ S_c, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
  -- (10) Target Woodall.TwoFaces — Theorem I(1): Two-Mark Exact 3-Orders, 3-FAS, Strong Flips & Dual Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (_ : DATG.Targets.Woodall.ExactK3.NoDigons
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop))
      (S : Finset M.Vertex) (_ : S.card ≤ 2)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        ∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      (∃ F : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
      (∃ J : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3) ∧
  -- (11) Target Woodall.TwoFaces — Theorem I(3): Cut-Side Two-Arbitrary-Faces 3-Strong-Flips & Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (G : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : G.numComps = 1) (_ : G.IsPlanarMap)
      (hG_loop : ∀ e : G.FwdDarts, G.src e ≠ G.tgt e)
      (_ : ∀ U : Finset G.Vertex,
        DATG.Core.CutFlow.IsDicutShore
          (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph G hG_loop) U →
        3 ≤ (DATG.Core.CutFlow.outArcs
          (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph G hG_loop) U).card)
      (f₁ f₂ : G.Face)
      (_ : ∀ v : G.Vertex,
        ¬ ((3 : ℤ) ∣
          ((Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card : ℤ) -
          ((Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card : ℤ)) →
        DATG.Core.MapPeriods.FaceIncident G.toCombMap v f₁ ∨
        DATG.Core.MapPeriods.FaceIncident G.toCombMap v f₂),
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph G hG_loop) ∧
      DATG.Core.CutFlow.HasDijoinPacking
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph G hG_loop) (fun _ => 1) 3) ∧
  -- (12) Target Woodall.TwoFaces — Theorem II: Separated-Marks Exact 3-Orders, Strong Flips & Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (_ : DATG.Targets.Woodall.ExactK3.NoDigons
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop))
      (S : Finset M.Vertex) (_ : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
      (assign : M.Face → Option M.Vertex)
      (_ : ∀ f m, assign f = some m → m ∈ S ∧ DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) → (assign f).isSome)
      (m₁ m₂ : M.Vertex)
      (_ : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
        3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), DATG.Core.MapPeriods.faceLoad M f)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.SignedTraversal.IsSimpleCircuit M.src M.tgt u w →
        3 * (((w.map (DATG.Core.SignedTraversal.stepSrc M.src M.tgt)).filter
          fun x => decide (x ∈ S)).length : ℤ) ≤ DATG.Core.SignedTraversal.walkK w),
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        ∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
      (∃ p : M.Vertex → Bool,
        ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          ∀ (b : Bool) (cyc : List M.Vertex),
            DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
            ¬ (∀ v ∈ cyc, q v = b))) ∧
  -- (13) Target Woodall.TwoFaces — Theorem II: Distance-≥3 Marks Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (_ : DATG.Targets.Woodall.ExactK3.NoDigons
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop))
      (S : Finset M.Vertex)
      (_ : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
      (_ : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
        m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
        ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
        ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)))
      (assign : M.Face → Option M.Vertex)
      (_ : ∀ f m, assign f = some m → m ∈ S ∧ DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) → (assign f).isSome)
      (m₁ m₂ : M.Vertex)
      (_ : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
        3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), DATG.Core.MapPeriods.faceLoad M f),
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        ∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
      (∃ p : M.Vertex → Bool,
        ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          ∀ (b : Bool) (cyc : List M.Vertex),
            DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
            ¬ (∀ v ∈ cyc, q v = b))) ∧
  -- (14) Target NL.MarkedFaces — Theorem I(2): Connected Two-Mark Integral vecChi ≤ 2 & vecChiF ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (S : Finset M.Vertex) (_ : S.card ≤ 2)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      (∃ col : M.Vertex → Fin 2,
        (M.toDigraph hS).IsAcyclicColoring 2 col ∧ ∀ u ∈ S, ∀ v ∈ S, col u = col v) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (15) Target NL.MarkedFaces — Componentwise Unconditional Two-Mark vecChi ≤ 2 & vecChiF ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (_ : ∀ c : M.Comp, ∃ S_c : Finset M.Vertex, S_c.card ≤ 2 ∧
        ∀ f : M.Face, DATG.Core.MapSectors.faceComp M.toCombMap f = c →
          ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
          ∃ v ∈ S_c, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (16) Target NL.MarkedFaces — Theorem II: Separated-Marks Simultaneous Precoloring vecChi ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (S : Finset M.Vertex) (_ : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
      (assign : M.Face → Option M.Vertex)
      (_ : ∀ f m, assign f = some m → m ∈ S ∧ DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) → (assign f).isSome)
      (m₁ m₂ : M.Vertex)
      (_ : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
        3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), DATG.Core.MapPeriods.faceLoad M f)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.SignedTraversal.IsSimpleCircuit M.src M.tgt u w →
        3 * (((w.map (DATG.Core.SignedTraversal.stepSrc M.src M.tgt)).filter
          fun x => decide (x ∈ S)).length : ℤ) ≤ DATG.Core.SignedTraversal.walkK w),
      (∃ p : M.Vertex → Fin 2,
        (∀ q : M.Vertex → Bool,
          (M.toDigraph hS).IsAcyclicColoring 2
            (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
        (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (17) Target NL.MarkedFaces — Theorem II: Distance-≥3 Marks Simultaneous Precoloring vecChi ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (S : Finset M.Vertex)
      (_ : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
      (_ : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
        m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
        ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
        ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)))
      (assign : M.Face → Option M.Vertex)
      (_ : ∀ f m, assign f = some m → m ∈ S ∧ DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) → (assign f).isSome)
      (m₁ m₂ : M.Vertex)
      (_ : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
        3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), DATG.Core.MapPeriods.faceLoad M f),
      (∃ p : M.Vertex → Fin 2,
        (∀ q : M.Vertex → Bool,
          (M.toDigraph hS).IsAcyclicColoring 2
            (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
        (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (18) Target ES.MarkedAsym — Theorem I Single-Component ES-QK (Digons Allowed + Weighted Half-Weight QK)
  (∀ {V : Type u} {Dart : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype Dart] [DecidableEq Dart]
      (D : DATG.Core.HoleRotation.Digraph V) (_ : D.IsSinkFree)
      (M : DATG.Core.PlanarDuality.OrientedCombMap Dart)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (e : V ≃ M.Vertex)
      (_ : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
      (S : Finset M.Vertex) (_ : S.card ≤ 2)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      D.asym.HasFracAcyclicCover 2 ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov D).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v)) ∧
  -- (19) Target ES.MarkedAsym — Theorem I Multi-Component (Weak Components of D.asym) ES-QK
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V) (_ : D.IsSinkFree)
      (_ : ∀ c : DATG.Targets.ES.MarkedAsym.WeakComp D.asym,
        (∀ x y : DATG.Targets.ES.MarkedAsym.CompVert D.asym c,
          ¬ (DATG.Targets.ES.MarkedAsym.induceWeakComp D.asym c).adj x y) ∨
        ∃ (Dart : Type v) (_ : Fintype Dart) (_ : DecidableEq Dart)
          (M : DATG.Core.PlanarDuality.OrientedCombMap Dart)
          (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
          (e : DATG.Targets.ES.MarkedAsym.CompVert D.asym c ≃ M.Vertex),
          (∀ x y : DATG.Targets.ES.MarkedAsym.CompVert D.asym c,
            (DATG.Targets.ES.MarkedAsym.induceWeakComp D.asym c).adj x y ↔
              (M.toDigraph hS).adj (e x) (e y)) ∧
          ∃ S : Finset M.Vertex, S.card ≤ 2 ∧
            ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
              ∃ u ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap u f),
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      D.asym.HasFracAcyclicCover 2 ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov D).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v)) ∧
  -- (20) Target ES.MarkedAsym — Theorem II Multi-Component Separated-Marks ES-QK
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V) (_ : D.IsSinkFree)
      (_ : ∀ c : DATG.Targets.ES.MarkedAsym.WeakComp D.asym,
        (∀ x y : DATG.Targets.ES.MarkedAsym.CompVert D.asym c,
          ¬ (DATG.Targets.ES.MarkedAsym.induceWeakComp D.asym c).adj x y) ∨
        ∃ (Dart : Type v) (_ : Fintype Dart) (_ : DecidableEq Dart)
          (M : DATG.Core.PlanarDuality.OrientedCombMap Dart)
          (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
          (e : DATG.Targets.ES.MarkedAsym.CompVert D.asym c ≃ M.Vertex),
          (∀ x y : DATG.Targets.ES.MarkedAsym.CompVert D.asym c,
            (DATG.Targets.ES.MarkedAsym.induceWeakComp D.asym c).adj x y ↔
              (M.toDigraph hS).adj (e x) (e y)) ∧
          ∃ (S : Finset M.Vertex)
            (_ : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
            (assign : M.Face → Option M.Vertex)
            (_ : ∀ f m, assign f = some m →
              m ∈ S ∧ DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
            (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) → (assign f).isSome)
            (m₁ m₂ : M.Vertex),
            (∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
              3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m),
                DATG.Core.MapPeriods.faceLoad M f) ∧
            (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
              DATG.Core.SignedTraversal.IsSimpleCircuit M.src M.tgt u w →
              3 * (((w.map (DATG.Core.SignedTraversal.stepSrc M.src M.tgt)).filter
                fun x => decide (x ∈ S)).length : ℤ) ≤ DATG.Core.SignedTraversal.walkK w)),
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      D.asym.HasFracAcyclicCover 2 ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov D).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v)) ∧
  -- (21) Target ES.MarkedAsym — Theorem II Multi-Component Distance-≥3 Marks ES-QK
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V) (_ : D.IsSinkFree)
      (_ : ∀ c : DATG.Targets.ES.MarkedAsym.WeakComp D.asym,
        (∀ x y : DATG.Targets.ES.MarkedAsym.CompVert D.asym c,
          ¬ (DATG.Targets.ES.MarkedAsym.induceWeakComp D.asym c).adj x y) ∨
        ∃ (Dart : Type v) (_ : Fintype Dart) (_ : DecidableEq Dart)
          (M : DATG.Core.PlanarDuality.OrientedCombMap Dart)
          (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
          (e : DATG.Targets.ES.MarkedAsym.CompVert D.asym c ≃ M.Vertex),
          (∀ x y : DATG.Targets.ES.MarkedAsym.CompVert D.asym c,
            (DATG.Targets.ES.MarkedAsym.induceWeakComp D.asym c).adj x y ↔
              (M.toDigraph hS).adj (e x) (e y)) ∧
          ∃ (S : Finset M.Vertex)
            (_ : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
            (_ : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
              m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
              ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
              ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)))
            (assign : M.Face → Option M.Vertex)
            (_ : ∀ f m, assign f = some m →
              m ∈ S ∧ DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
            (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) → (assign f).isSome)
            (m₁ m₂ : M.Vertex),
            ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
              3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m),
                DATG.Core.MapPeriods.faceLoad M f),
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      D.asym.HasFracAcyclicCover 2 ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov D).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v))

/-- **Bundle 11 (`datg_bundle_signed_traversal_marked_maps`)**: Triple-Target Signed-Traversal &
Spherical-Period Engine (Core Engines #33–#36 + `Woodall.TwoFaces` + `NL.MarkedFaces` +
`ES.MarkedAsym`, 21 flagship theorems). -/
theorem datg_bundle_signed_traversal_marked_maps : SignedTraversalMarkedMapsSpec.{u, v, w} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V E _ _ src dst c S p hS hA hR hp
    exact DATG.Core.SignedTraversal.two_mark_switch_and_split hS hA hR hp
  · intro V E _ _ src dst c S p hloop hind hsrc_mark hp hord_pos hmark_gt
    exact DATG.Core.SignedTraversal.simultaneous_dicoloring_of_marked_sources
      hloop hind hsrc_mark hp hord_pos hmark_gt
  · intro V E _ _ _ u v d hsum hcut
    exact DATG.Core.OrientationBalance.exists_three_crossing_outdeg_decomp u v d hsum hcut
  · intro V E G _ _ _ _ _ u v b hsum hcut grp g₁ g₂ hdiv
    exact DATG.Core.OrientationBalance.exists_three_grouped_even_residual
      u v b hsum hcut grp g₁ g₂ hdiv
  · intro D _ _ M hconn hP hloop hnd S hS hdef
    exact DATG.Core.MapPeriods.planar_two_mark_exact_three_dag_flips
      M hconn hP hloop hnd S hS hdef
  · intro D _ _ M hconn hP hloop hnd S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
    exact DATG.Core.MapPeriods.planar_separated_marks_exact_orders_and_simultaneous_dicoloring
      M hconn hP hloop hnd S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
  · intro D _ _ M hconn hP hS a b hab hclose hdef
    exact DATG.Core.MapSectors.planar_close_poles_two_dicoloring
      M hconn hP hS a b hab hclose hdef
  · intro D _ _ M hconn hP hS S hScard hdef
    exact DATG.Core.MapSectors.planar_two_mark_two_dicoloring M hconn hP hS S hScard hdef
  · intro D _ _ M hP hS hdef_comp
    exact DATG.Core.MapSectors.planar_two_mark_two_dicoloring_uncond M hP hS hdef_comp
  · intro D _ _ M hconn hP hloop hnd S hS hdef
    exact DATG.Targets.Woodall.TwoFaces.planar_two_mark_exact_three_orders_and_fas
      M hconn hP hloop hnd S hS hdef
  · intro D _ _ G hconn hP hG_loop hmin_dicut f₁ f₂ hdef
    exact DATG.Targets.Woodall.TwoFaces.planar_two_faces_three_strong_flips_and_woodall_k3
      G hconn hP hG_loop hmin_dicut f₁ f₂ hdef
  · intro D _ _ M hconn hP hloop hnd S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
    exact DATG.Targets.Woodall.TwoFaces.planar_separated_marks_exact_three_orders_and_strong_flips
      M hconn hP hloop hnd S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
  · intro D _ _ M hconn hP hloop hnd S hno_adj hno_common assign hassign_inc hdef m₁ m₂ hmod3
    exact DATG.Targets.Woodall.TwoFaces.planar_dist_three_marks_woodall_k3
      M hconn hP hloop hnd S hno_adj hno_common assign hassign_inc hdef m₁ m₂ hmod3
  · intro D _ _ M hconn hP hS S hScard hdef
    exact DATG.Targets.NL.MarkedFaces.planar_two_mark_vecChi_le_two M hconn hP hS S hScard hdef
  · intro D _ _ M hP hS hdef_comp
    exact DATG.Targets.NL.MarkedFaces.planar_two_mark_vecChi_le_two_uncond M hP hS hdef_comp
  · intro D _ _ M hconn hP hS S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
    exact DATG.Targets.NL.MarkedFaces.planar_separated_marks_simultaneous_vecChi_le_two
      M hconn hP hS S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
  · intro D _ _ M hconn hP hS S hno_adj hno_common assign hassign_inc hdef m₁ m₂ hmod3
    exact DATG.Targets.NL.MarkedFaces.planar_dist_three_marks_simultaneous_vecChi_le_two
      M hconn hP hS S hno_adj hno_common assign hassign_inc hdef m₁ m₂ hmod3
  · intro V Dart _ _ _ _ _ D hsf M hconn hP hS e he S hScard hdef
    exact DATG.Targets.ES.MarkedAsym.planar_two_mark_asym_es_qk
      D hsf M hconn hP hS e he S hScard hdef
  · intro V _ _ _ D hsf hcomps
    exact DATG.Targets.ES.MarkedAsym.planar_two_mark_weakComps_asym_es_qk.{u, v} D hsf hcomps
  · intro V _ _ _ D hsf hcomps
    exact DATG.Targets.ES.MarkedAsym.planar_separated_marks_weakComps_asym_es_qk.{u, v} D hsf hcomps
  · intro V _ _ _ D hsf hcomps
    exact DATG.Targets.ES.MarkedAsym.planar_dist_three_marks_weakComps_asym_es_qk.{u, v} D hsf hcomps

/-- **DATG v3.7 Modular Master Showcase**: unified 1-line conjunction of all 11 named domain
bundles (130 flagship theorems across all 36 Core engines and 6 Target pillars). -/
theorem datg_v37_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps⟩

/-- Type specification for Bundle 12 (`datg_bundle_multi_group_transshipment_rooted`): Sovereign
`DATG.Core` Engines #37–#40 (`HeightSwitching`, `FluxSplitting`, `SignedTransshipment`, &
`RootedSectors`) together with all five Study #125 Target export suites
(`DATG.Targets.Woodall.MarkedRegions`, `DATG.Targets.NL.MarkedRegions`,
`DATG.Targets.ES.MarkedRegions`, `DATG.Targets.Tuza.DirectedBooks`, and
`DATG.Targets.CH.PeriodicTolls`) — Bellman–Ford difference constraints & 3-mark height-switching
criterion, `≤ 8` arbitrary defective faces (primal & cut-side dual), weighted Petersen matching
sphere triangulations (`N + N / 3 < 2 * g`), integral dual transshipment & unbounded unbalanced
cluster-tree routing, 5-connected sphere triangulations with 3 separated marks, two-triangle label
spaces, rooted marked triangle exact-order & 2-coloring extensions, unified connected 3-mark and
DAG-tree 2-dicoloring, heterogeneous weak-componentwise digons-allowed `ES-QK`, arbitrary-multiplicity
directed-book `C₃`-Tuza (`τ ≤ ν + r`, bipartite `τ = ν`, signed 2-balancing), and CH periodic
transition tolls (32 flagship theorems). -/
def MultiGroupTransshipmentRootedSpec : Prop :=
  -- (1) Engine #37: General Integral Difference-Constraint Theorem
  (∀ {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I]
      (cSrc cDst : I → V) (cWt : I → ℤ),
      (∃ h : V → ℤ, ∀ i : I, h (cSrc i) - h (cDst i) ≤ cWt i) ↔
      (∀ (u : V) (w : List I),
        DATG.Core.HeightSwitching.IsSimpleConstrCircuit cSrc cDst u w →
        0 ≤ DATG.Core.HeightSwitching.constrWalkWt cWt w)) ∧
  -- (2) Engine #37 (Theorem 4): Three-Mark Exact 4-Inequality Integer Height-Switching Criterion
  (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]
      (src dst : E → V) (c : E → Bool) (m : Fin 3 → V) (_ : Function.Injective m),
      let S : Finset V := Finset.univ.image m
      (∃ h : V → ℤ,
        DATG.Core.HeightSwitching.IsFeasibleHeight src dst c h ∧
        ∀ cyc : List {v : V // v ∈ S},
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.linkDigraph src dst
                (DATG.Core.HeightSwitching.switchBitInt src dst c h) S) cyc) ↔
      (∃ σ : Equiv.Perm (Fin 3),
        let x := m (σ 0); let y := m (σ 1); let z := m (σ 2)
        (2 : WithTop ℤ) ≤
          DATG.Core.HeightSwitching.minWalkA src dst c y x +
            DATG.Core.HeightSwitching.minWalkR src dst c y x ∧
        (2 : WithTop ℤ) ≤
          DATG.Core.HeightSwitching.minWalkA src dst c z x +
            DATG.Core.HeightSwitching.minWalkR src dst c z x ∧
        (2 : WithTop ℤ) ≤
          DATG.Core.HeightSwitching.minWalkA src dst c z y +
            DATG.Core.HeightSwitching.minWalkR src dst c z y ∧
        (4 : WithTop ℤ) ≤
          DATG.Core.HeightSwitching.minWalkR src dst c y x +
            DATG.Core.HeightSwitching.minWalkR src dst c z y +
            DATG.Core.HeightSwitching.minWalkA src dst c z x)) ∧
  -- (3) Engine #37 (§9.2): Periodic Transition Toll Potential Characterization
  (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]
      (src dst : E → V) (ℓ b : E → ℤ),
      (∃ h : V → ℤ, ∀ e : E, b e ≤ ℓ e + h (src e) - h (dst e)) ↔
      (∀ (u : V) (w : List E),
        DATG.Core.HeightSwitching.IsConstrWalk src dst u u w →
        (w.map b).sum ≤ (w.map ℓ).sum)) ∧
  -- (4) Engine #38: Four-Terminal Always-Splits Flux Orientation Theorem
  (∀ {V : Type u} {EM : Type v} {EZ : Type w}
      [Fintype V] [DecidableEq V] [Fintype EM] [DecidableEq EM] [Fintype EZ]
      (uM vM : EM → V) (uZ vZ : EZ → V)
      (_ : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
        2 ≤ DATG.Core.FluxSplitting.fluxCap uM vM uZ vZ X)
      (_ : (DATG.Core.FluxSplitting.oddTerminals uM vM).card ≤ 4),
      ∃ dir : EM → Bool, ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
        1 ≤ DATG.Core.FluxSplitting.inCutM uM vM dir X + DATG.Core.FluxSplitting.outCutZ uZ vZ X ∧
        1 ≤ DATG.Core.FluxSplitting.outCutM uM vM dir X + DATG.Core.FluxSplitting.outCutZ uZ vZ X) ∧
  -- (5) Engine #38 (Theorem 3): Master Planar ≤ 8 Defective-Face Exact Three-Order Theorem
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (_ : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
      (_ : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f)).card ≤ 8),
      ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
        (∀ i : Fin 3, ∀ cyc : List M.Vertex,
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun e => decide (col e = i)) hloop) cyc) ∧
        (∀ (i : Fin 3) (e : M.FwdDarts),
          if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
          else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
        (∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2)) ∧
  -- (6) Engine #38 (Theorem 8): Weighted Petersen Matching 2-Dicoloring for Sphere Triangulations
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (_ : ∀ f : M.Face, M.faceDeg f = 3) (_ : 4 ≤ M.numVertices) (g : ℕ)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.FluxSplitting.IsSeparatingDirCircuit M u w → g ≤ w.length)
      (_ : let N := (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f)).card
        N + N / 3 < 2 * g),
      ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
  -- (7) Engine #39 (Theorem 1): Integral Dual Transshipment Characterization
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) {S P : Finset M.Vertex}
      (_ : DATG.Core.SignedTransshipment.IsTwoGapSet M S P)
      {e : DATG.Core.SignedTransshipment.FaceGroup M S → ℤ}
      (_ : ∑ U : DATG.Core.SignedTransshipment.FaceGroup M S, e U = 0),
      (∃ f : DATG.Core.SignedTransshipment.DualArc M S → ℕ,
        (∀ a : DATG.Core.SignedTransshipment.DualArc M S,
          f a ≤ DATG.Core.SignedTransshipment.dualArcCap M S P a) ∧
        (∀ U : DATG.Core.SignedTransshipment.FaceGroup M S,
          DATG.Core.CutFlow.div (DATG.Core.SignedTransshipment.dualTransDigraph M S)
            (fun a => (f a : ℤ)) U = -e U)) ↔
      (∀ X : Finset (DATG.Core.SignedTransshipment.FaceGroup M S),
        0 ≤ DATG.Core.SignedTransshipment.shoreQF M S
              (DATG.Core.SignedTransshipment.twoGapReservedSet M S P) X + ∑ U ∈ X, e U)) ∧
  -- (8) Engine #39 (Theorem 1): Master Ordered-Gap Exact Orders & Simultaneous 2-Dicoloring
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (S : Finset M.Vertex) (_ : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
      {e : DATG.Core.SignedTransshipment.FaceGroup M S → ℤ}
      (_ : DATG.Core.SignedTransshipment.IsValidErrorVector M S e)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.SignedTraversal.IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (DATG.Core.SignedTraversal.stepSrc M.src M.tgt), x ∉ S) →
        ∀ X : Finset (DATG.Core.SignedTransshipment.FaceGroup M S),
          (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
            M.faceOf ed.1 ∈ DATG.Core.SignedTransshipment.liftGroupShore M S X ∧
            M.faceOf (M.α ed.1) ∉ DATG.Core.SignedTransshipment.liftGroupShore M S X) →
          (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
            M.faceOf ed.1 ∉ DATG.Core.SignedTransshipment.liftGroupShore M S X ∧
            M.faceOf (M.α ed.1) ∈ DATG.Core.SignedTransshipment.liftGroupShore M S X) →
          3 - DATG.Core.SignedTraversal.walkK w ≤ ∑ U ∈ X, e U ∧
          ∑ U ∈ X, e U ≤ 2 * DATG.Core.SignedTraversal.walkK w - 6)
      (pos gap : M.Vertex → ℕ)
      (_ : DATG.Core.SignedTransshipment.IsAdmissibleGap M S pos gap)
      (_ : ∀ X : Finset (DATG.Core.SignedTransshipment.FaceGroup M S),
        0 ≤ DATG.Core.SignedTransshipment.shoreQF M S
              (DATG.Core.SignedTransshipment.gapReservedSet M S gap) X + ∑ U ∈ X, e U),
      (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
        (∀ i : Fin 3, ∀ cyc : List M.Vertex,
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc) ∧
        (∀ i : Fin 3, ∀ U : Finset M.Face,
          ¬ (DATG.Core.MapPeriods.reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
        (∀ (i : Fin 3) (ed : M.FwdDarts),
          if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
          else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) ∧
        (∀ ed : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2)) ∧
      (∃ (p : M.Vertex → Bool),
        let Dpr := DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun _ => false) hloop
        let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
        let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
        Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
        U₀ ∪ U₁ ∪ S = Finset.univ ∧
        (∀ cyc : List M.Vertex, DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc →
          ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
        (∀ cyc : List M.Vertex, DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc →
          ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
        (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          (∀ (b : Bool) (cyc : List M.Vertex),
            DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
          (∀ hS : M.IsSimpleMap,
            (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if q v then 1 else 0))))) ∧
  -- (9) Engine #39 (Theorem 2): Five-Connected Sphere Triangulation with Three Separated Marks
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (_ : DATG.Core.SignedTransshipment.IsTriangulation M.toCombMap)
      (_ : DATG.Core.SignedTransshipment.IsFiveConnected M.toCombMap)
      (S : Finset M.Vertex) (_ : S.card ≤ 3)
      (_ : DATG.Core.SignedTransshipment.PairwiseDistGe M.toCombMap S 5)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ m ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
      (_ : DATG.Core.SignedTransshipment.EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S),
      let hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e :=
        (DATG.Core.SignedTransshipment.simple_hloop_hnd hS).1
      (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
        (∀ i : Fin 3, ∀ cyc : List M.Vertex,
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc) ∧
        (∀ i : Fin 3, ∀ U : Finset M.Face,
          ¬ (DATG.Core.MapPeriods.reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
        (∀ (i : Fin 3) (ed : M.FwdDarts),
          if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
          else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) ∧
        (∀ ed : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2)) ∧
      (∃ (p : M.Vertex → Bool),
        let Dpr := DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun _ => false) hloop
        let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
        let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
        Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
        U₀ ∪ U₁ ∪ S = Finset.univ ∧
        (∀ cyc : List M.Vertex, DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc →
          ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
        (∀ cyc : List M.Vertex, DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc →
          ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
        (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          (∀ (b : Bool) (cyc : List M.Vertex),
            DATG.Core.DirectedConnectivity.IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
          (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if q v then 1 else 0)))) ∧
  -- (10) Engine #40 (Theorem 5): Two Directed Triangles as Label Spaces
  (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
      {src dst : E → V} (hloop : ∀ e : E, src e ≠ dst e)
      (S : Finset V) (labO labS : V → ZMod 3)
      (_ : DATG.Core.RootedSectors.IsCyclicLabeling src dst {v | v ∉ S} labO)
      (_ : DATG.Core.RootedSectors.IsCyclicLabeling src dst {v | v ∈ S} labS)
      (_ : ∀ (a b : ZMod 3) (cyc : List {v : V // (v ∉ S ∧ labO v = a) ∨ (v ∈ S ∧ labS v = b)}),
        ¬ DATG.Core.DirectedConnectivity.IsDirCycle
            (DATG.Core.RootedSectors.blockDigraph src dst hloop
              (fun v => (v ∉ S ∧ labO v = a) ∨ (v ∈ S ∧ labS v = b))) cyc),
      ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
        (∀ i : Fin 3, ∀ cyc : List V,
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
        (∀ (i : Fin 3) (e : E),
          if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
          else (ord i (src e)).1 < (ord i (dst e)).1) ∧
        (∀ e : E,
          (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2)) ∧
  -- (11) Engine #40 (Theorem 6A): Rooted Marked Triangle Exact Three-Order Extension
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      {a b c : M.Vertex} (_ : a ≠ b) (_ : b ≠ c) (_ : c ≠ a)
      (_ : (M.toDigraph hS).undirAdj a b) (_ : (M.toDigraph hS).undirAdj b c)
      (_ : (M.toDigraph hS).undirAdj c a)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ ({a, b, c} : Finset M.Vertex), DATG.Core.MapPeriods.FaceIncident M.toCombMap v f)
      (rootOrd : Fin 3 → Fin 3 ≃ Fin 3)
      (_ : DATG.Core.RootedSectors.IsExactTripleOn
        (fun p q : Fin 3 => (M.toDigraph hS).adj (![a, b, c] p) (![a, b, c] q)) rootOrd),
      ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
        (∀ i : Fin 3, ∀ cyc : List M.Vertex,
          ¬ DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun e => decide (col e = i))
                (DATG.Core.MapSectors.isSimpleMap_loopless M hS)) cyc) ∧
        (∀ (i : Fin 3) (e : M.FwdDarts),
          if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
          else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
        (∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
        (∀ (i p q : Fin 3),
          (ord i (![a, b, c] p)).1 < (ord i (![a, b, c] q)).1 ↔ (rootOrd i p).1 < (rootOrd i q).1)) ∧
  -- (12) Engine #40 (Theorem 7): Unified Connected 3-Mark Acyclic 2-Coloring
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (S : Finset M.Vertex) (_ : S.card ≤ 3)
      (_ : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (DATG.Core.RootedSectors.MarkAdj M.toCombMap S) u v)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
  -- (13) Target Woodall.MarkedRegions (Theorem 3 Primal): ≤ 8 Defects Anywhere Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (_ : DATG.Targets.Woodall.ExactK3.NoDigons
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop))
      (_ : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f)).card ≤ 8),
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        ∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      (∃ F : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
      (∃ J : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3) ∧
  -- (14) Target Woodall.MarkedRegions (Theorem 3 Cut-Side Dual): ≤ 8 Imbalanced Vertices Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (G : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : G.numComps = 1) (_ : G.IsPlanarMap)
      (hG_loop : ∀ e : G.FwdDarts, G.src e ≠ G.tgt e)
      (_ : ∀ U : Finset G.Vertex,
        DATG.Core.CutFlow.IsDicutShore
          (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph G hG_loop) U →
        3 ≤ (DATG.Core.CutFlow.outArcs
          (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph G hG_loop) U).card)
      (_ : (Finset.univ.filter fun v : G.Vertex =>
        ¬ ((3 : ℤ) ∣
          ((Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card : ℤ) -
          ((Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card : ℤ))).card ≤ 8),
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph G hG_loop) ∧
      DATG.Core.CutFlow.HasDijoinPacking
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph G hG_loop) (fun _ => 1) 3) ∧
  -- (15) Target Woodall.MarkedRegions (Theorem 1): Cluster-Tree Unbounded Unbalanced Groups Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap)
      (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
      (S P : Finset M.Vertex) (_ : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
      (_ : DATG.Core.SignedTransshipment.IsTwoGapSet M S P)
      {e : DATG.Core.SignedTransshipment.FaceGroup M S → ℤ}
      (_ : DATG.Core.SignedTransshipment.IsValidErrorVector M S e)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.SignedTraversal.IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (DATG.Core.SignedTraversal.stepSrc M.src M.tgt), x ∉ S) →
        ∀ X : Finset (DATG.Core.SignedTransshipment.FaceGroup M S),
          (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
            M.faceOf ed.1 ∈ DATG.Core.SignedTransshipment.liftGroupShore M S X ∧
            M.faceOf (M.α ed.1) ∉ DATG.Core.SignedTransshipment.liftGroupShore M S X) →
          (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
            M.faceOf ed.1 ∉ DATG.Core.SignedTransshipment.liftGroupShore M S X ∧
            M.faceOf (M.α ed.1) ∈ DATG.Core.SignedTransshipment.liftGroupShore M S X) →
          3 - DATG.Core.SignedTraversal.walkK w ≤ ∑ U ∈ X, e U ∧
          ∑ U ∈ X, e U ≤ 2 * DATG.Core.SignedTraversal.walkK w - 6)
      (T : DATG.Core.OrientationBalance.ClusterTree (DATG.Core.SignedTransshipment.FaceGroup M S))
      (_ : T.IsPartition)
      (rep : Finset (DATG.Core.SignedTransshipment.FaceGroup M S) →
        DATG.Core.SignedTransshipment.FaceGroup M S)
      (_ : ∀ U : DATG.Core.SignedTransshipment.FaceGroup M S, rep {U} = U)
      (route : Finset (DATG.Core.SignedTransshipment.FaceGroup M S) ×
        Finset (DATG.Core.SignedTransshipment.FaceGroup M S) →
        DATG.Core.SignedTransshipment.DualArc M S → ℤ)
      (_ : ∀ ep ∈ DATG.Core.SignedTransshipment.clusterTreeEdges T,
        ∀ U : DATG.Core.SignedTransshipment.FaceGroup M S,
          DATG.Core.CutFlow.div (DATG.Core.SignedTransshipment.dualTransDigraph M S) (route ep) U =
            (if U = rep ep.1 then -(∑ x ∈ ep.1, e x) else 0) +
            (if U = rep ep.2 then (∑ x ∈ ep.1, e x) else 0))
      (_ : ∀ a : DATG.Core.SignedTransshipment.DualArc M S,
        ((DATG.Core.SignedTransshipment.clusterTreeEdges T).map fun ep => route ep a).sum -
        ((DATG.Core.SignedTransshipment.clusterTreeEdges T).map fun ep =>
          route ep (DATG.Core.SignedTransshipment.dualArcRev a)).sum ≤
          (DATG.Core.SignedTransshipment.dualArcCap M S P a : ℤ)),
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        ∀ ed : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      (∃ F : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
      (∃ J : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
      (∃ p : M.Vertex → Bool,
        ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          ∀ (b : Bool) (cyc : List M.Vertex),
            DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
            ¬ (∀ v ∈ cyc, q v = b))) ∧
  -- (16) Target Woodall.MarkedRegions (Theorem 2): Five-Connected 3 Separated Marks Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (_ : DATG.Core.SignedTransshipment.IsTriangulation M.toCombMap)
      (_ : DATG.Core.SignedTransshipment.IsFiveConnected M.toCombMap)
      (S : Finset M.Vertex) (_ : S.card ≤ 3)
      (_ : DATG.Core.SignedTransshipment.PairwiseDistGe M.toCombMap S 5)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ m ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
      (_ : DATG.Core.SignedTransshipment.EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S),
      let hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e :=
        (DATG.Core.SignedTransshipment.simple_hloop_hnd hS).1
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        ∀ ed : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      (∃ F : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
      (∃ J : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
      (∃ p : M.Vertex → Bool,
        ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          ∀ (b : Bool) (cyc : List M.Vertex),
            DATG.Core.DirectedConnectivity.IsDirCycle
              (DATG.Core.SignedTraversal.flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
            ¬ (∀ v ∈ cyc, q v = b))) ∧
  -- (17) Target Woodall.MarkedRegions (Theorem 6): Rooted Marked Triangle Extension + Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      {a b c : M.Vertex} (_ : a ≠ b) (_ : b ≠ c) (_ : c ≠ a)
      (_ : (M.toDigraph hS).undirAdj a b) (_ : (M.toDigraph hS).undirAdj b c)
      (_ : (M.toDigraph hS).undirAdj c a)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ ({a, b, c} : Finset M.Vertex), DATG.Core.MapPeriods.FaceIncident M.toCombMap v f)
      (rootOrd : Fin 3 → Fin 3 ≃ Fin 3)
      (_ : DATG.Core.RootedSectors.IsExactTripleOn
        (fun p q : Fin 3 => (M.toDigraph hS).adj (![a, b, c] p) (![a, b, c] q)) rootOrd),
      let hloop := DATG.Core.MapSectors.isSimpleMap_loopless M hS
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        (∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
        (∀ (i p q : Fin 3),
          (ord i (![a, b, c] p)).1 < (ord i (![a, b, c] q)).1 ↔ (rootOrd i p).1 < (rootOrd i q).1)) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      (∃ F : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
      (∃ J : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3) ∧
  -- (18) Target Woodall.MarkedRegions (Theorem 7A): Directed 3-Mark Path Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      {a c b : M.Vertex} (_ : a ≠ c) (_ : c ≠ b) (_ : a ≠ b)
      (_ : (M.toDigraph hS).adj a c) (_ : (M.toDigraph hS).adj c b)
      (_ : ¬ (M.toDigraph hS).adj a b)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ ({a, c, b} : Finset M.Vertex), DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      let hloop := DATG.Core.MapSectors.isSimpleMap_loopless M hS
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        ∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      (∃ F : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
      (∃ J : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3) ∧
  -- (19) Target Woodall.MarkedRegions (Theorem 7C): Fork ≤ 1 Common Neighbor Woodall k=3
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      {a c b : M.Vertex} (_ : a ≠ c) (_ : c ≠ b) (_ : a ≠ b)
      (_ : ((M.toDigraph hS).adj a c ∧ (M.toDigraph hS).adj b c) ∨
           ((M.toDigraph hS).adj c a ∧ (M.toDigraph hS).adj c b))
      (_ : ¬ (M.toDigraph hS).undirAdj a b)
      (_ : ∀ x₁ x₂ : M.Vertex,
        x₁ ∉ ({a, c, b} : Finset M.Vertex) → x₂ ∉ ({a, c, b} : Finset M.Vertex) →
        (M.toDigraph hS).undirAdj a x₁ → (M.toDigraph hS).undirAdj b x₁ →
        (M.toDigraph hS).undirAdj a x₂ → (M.toDigraph hS).undirAdj b x₂ → x₁ = x₂)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ ({a, c, b} : Finset M.Vertex), DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      let hloop := DATG.Core.MapSectors.isSimpleMap_loopless M hS
      (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
        ∀ e : M.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
      DATG.Targets.Woodall.ExactK3.HasThreeDisjointFAS
        (DATG.Targets.Woodall.ExactK3.orientedToMultiDigraph M hloop) ∧
      (∃ F : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
      (∃ J : Fin 3 → Finset M.FwdDarts,
        (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips M.dualMultiDigraph ∧
      DATG.Core.CutFlow.HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3) ∧
  -- (20) Target NL.MarkedRegions (Theorem 8): Weighted Petersen Sphere Triangulation vecChi ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (_ : ∀ f : M.Face, M.faceDeg f = 3) (_ : 4 ≤ M.numVertices) (g : ℕ)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.FluxSplitting.IsSeparatingDirCircuit M u w → g ≤ w.length)
      (_ : let N := (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f)).card
        N + N / 3 < 2 * g),
      (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (21) Target NL.MarkedRegions (Theorem 1): Cluster-Tree Unbounded Unbalanced Simultaneous vecChi ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (S P : Finset M.Vertex) (_ : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
      (_ : DATG.Core.SignedTransshipment.IsTwoGapSet M S P)
      {e : DATG.Core.SignedTransshipment.FaceGroup M S → ℤ}
      (_ : DATG.Core.SignedTransshipment.IsValidErrorVector M S e)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.SignedTraversal.IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (DATG.Core.SignedTraversal.stepSrc M.src M.tgt), x ∉ S) →
        ∀ X : Finset (DATG.Core.SignedTransshipment.FaceGroup M S),
          (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
            M.faceOf ed.1 ∈ DATG.Core.SignedTransshipment.liftGroupShore M S X ∧
            M.faceOf (M.α ed.1) ∉ DATG.Core.SignedTransshipment.liftGroupShore M S X) →
          (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
            M.faceOf ed.1 ∉ DATG.Core.SignedTransshipment.liftGroupShore M S X ∧
            M.faceOf (M.α ed.1) ∈ DATG.Core.SignedTransshipment.liftGroupShore M S X) →
          ∑ U ∈ X, e U ≤ 2 * DATG.Core.SignedTraversal.walkK w - 6)
      (T : DATG.Core.OrientationBalance.ClusterTree (DATG.Core.SignedTransshipment.FaceGroup M S))
      (_ : T.IsPartition)
      (rep : Finset (DATG.Core.SignedTransshipment.FaceGroup M S) →
        DATG.Core.SignedTransshipment.FaceGroup M S)
      (_ : ∀ U : DATG.Core.SignedTransshipment.FaceGroup M S, rep {U} = U)
      (route : Finset (DATG.Core.SignedTransshipment.FaceGroup M S) ×
        Finset (DATG.Core.SignedTransshipment.FaceGroup M S) →
        DATG.Core.SignedTransshipment.DualArc M S → ℤ)
      (_ : ∀ ep ∈ DATG.Core.SignedTransshipment.clusterTreeEdges T,
        ∀ U : DATG.Core.SignedTransshipment.FaceGroup M S,
          DATG.Core.CutFlow.div (DATG.Core.SignedTransshipment.dualTransDigraph M S) (route ep) U =
            (if U = rep ep.1 then -(∑ x ∈ ep.1, e x) else 0) +
            (if U = rep ep.2 then (∑ x ∈ ep.1, e x) else 0))
      (_ : ∀ a : DATG.Core.SignedTransshipment.DualArc M S,
        ((DATG.Core.SignedTransshipment.clusterTreeEdges T).map fun ep => route ep a).sum -
        ((DATG.Core.SignedTransshipment.clusterTreeEdges T).map fun ep =>
          route ep (DATG.Core.SignedTransshipment.dualArcRev a)).sum ≤
          (DATG.Core.SignedTransshipment.dualArcCap M S P a : ℤ)),
      (∃ p : M.Vertex → Fin 2,
        (∀ q : M.Vertex → Bool,
          (M.toDigraph hS).IsAcyclicColoring 2
            (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
        (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (22) Target NL.MarkedRegions (Theorem 2): Five-Connected 3 Separated Marks Simultaneous vecChi ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (_ : DATG.Core.SignedTransshipment.IsTriangulation M.toCombMap)
      (_ : DATG.Core.SignedTransshipment.IsFiveConnected M.toCombMap)
      (S : Finset M.Vertex) (_ : S.card ≤ 3)
      (_ : DATG.Core.SignedTransshipment.PairwiseDistGe M.toCombMap S 5)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ m ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap m f)
      (_ : DATG.Core.SignedTransshipment.EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S),
      (∃ p : M.Vertex → Fin 2,
        (∀ q : M.Vertex → Bool,
          (M.toDigraph hS).IsAcyclicColoring 2
            (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
        (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
          (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (23) Target NL.MarkedRegions (Theorem 6B): Rooted Marked Triangle Nonconstant 2-Coloring Extension
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      {a b c : M.Vertex} (_ : a ≠ b) (_ : b ≠ c) (_ : c ≠ a)
      (_ : (M.toDigraph hS).undirAdj a b) (_ : (M.toDigraph hS).undirAdj b c)
      (_ : (M.toDigraph hS).undirAdj c a)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ ({a, b, c} : Finset M.Vertex), DATG.Core.MapPeriods.FaceIncident M.toCombMap v f)
      (cR : Fin 3 → Fin 2) (_ : ¬ (cR 0 = cR 1 ∧ cR 1 = cR 2)),
      (∃ col : M.Vertex → Fin 2,
        col a = cR 0 ∧ col b = cR 1 ∧ col c = cR 2 ∧
        (M.toDigraph hS).IsAcyclicColoring 2 col ∧
        (∀ (p q : Fin 3) (x : M.Vertex), p ≠ q → cR p = cR q →
          x ∉ ({a, b, c} : Finset M.Vertex) →
          (M.toDigraph hS).undirAdj (![a, b, c] p) x →
          (M.toDigraph hS).undirAdj (![a, b, c] q) x →
          col x ≠ cR p)) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (24) Target NL.MarkedRegions (Theorem 7): Connected 3-Mark Subgraph vecChi ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (S : Finset M.Vertex) (_ : S.card ≤ 3)
      (_ : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (DATG.Core.RootedSectors.MarkAdj M.toCombMap S) u v)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (25) Target NL.MarkedRegions (§7.4): DAG-Tree Marks vecChi ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.OrientedCombMap D)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (S : Finset M.Vertex)
      (_ : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (DATG.Core.RootedSectors.MarkAdj M.toCombMap S) u v)
      (_ : (M.toDigraph hS).IsAcyclic S)
      (_ : ∀ v : M.Vertex, v ∉ S → ∀ s₁ ∈ S, ∀ s₂ ∈ S,
        (M.toDigraph hS).undirAdj s₁ v → (M.toDigraph hS).undirAdj s₂ v → s₁ = s₂)
      (_ : ∀ f : M.Face, ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f) →
        ∃ v ∈ S, DATG.Core.MapPeriods.FaceIncident M.toCombMap v f),
      (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col ∧ ∀ s ∈ S, col s = 1) ∧
      (M.toDigraph hS).HasFracAcyclicCover 2) ∧
  -- (26) Target ES.MarkedRegions (Theorem 8): Weighted Petersen Sphere Triangulation Digons-Allowed ES-QK
  (∀ {V : Type u} {Dart : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype Dart] [DecidableEq Dart]
      (D : DATG.Core.HoleRotation.Digraph V) (_ : D.IsSinkFree)
      (M : DATG.Core.PlanarDuality.OrientedCombMap Dart)
      (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
      (e : V ≃ M.Vertex)
      (_ : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
      (_ : ∀ f : M.Face, M.faceDeg f = 3) (_ : 4 ≤ M.numVertices) (g : ℕ)
      (_ : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        DATG.Core.FluxSplitting.IsSeparatingDirCircuit M u w → g ≤ w.length)
      (_ : let N := (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ DATG.Core.MapPeriods.faceLoad M f)).card
        N + N / 3 < 2 * g),
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      D.asym.HasFracAcyclicCover 2 ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov D).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v)) ∧
  -- (27) Target ES.MarkedRegions: Unified Weak-Componentwise Heterogeneous Study #125 ES-QK Lift
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V) (_ : D.IsSinkFree)
      (_ : ∀ c : DATG.Targets.ES.MarkedAsym.WeakComp D.asym,
        DATG.Targets.ES.MarkedRegions.IsMarkedRegionComponent.{u, v}
          (DATG.Targets.ES.MarkedAsym.induceWeakComp D.asym c)),
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      D.asym.HasFracAcyclicCover 2 ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov D).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v)) ∧
  -- (28) Target Tuza.DirectedBooks (§9.2): Directed-Book Odd-Cycle-Hitting Tuza Bound (τ ≤ ν + r)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (_ : ∀ t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D,
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D t ∩
          DATG.Targets.Tuza.DirectedBooks.sharedArcs D).card ≤ 2)
      (R : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D))
      (_ : ∀ (x : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D)
        (w : List (DATG.Core.FluxSplitting.SharedPairEdge
          (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D) R × Bool)),
        DATG.Core.SignedTraversal.IsSimpleCircuit
          (fun e : DATG.Core.FluxSplitting.SharedPairEdge
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D) R => e.1.2.1)
          (fun e : DATG.Core.FluxSplitting.SharedPairEdge
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D) R => e.1.2.2) x w →
        Even w.length),
      (∃ (C : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D))
         (P : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
        (∀ t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D,
          ∃ e ∈ C, DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc D t e) ∧
        (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
          Disjoint (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D t₁)
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D t₂)) ∧
        C.card ≤ P.card + R.card) ∧
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D + R.card) ∧
  -- (29) Target Tuza.DirectedBooks (§9.2): Exact Bipartite Directed-Book Equality (τ = ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (_ : ∀ t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D,
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D t ∩
          DATG.Targets.Tuza.DirectedBooks.sharedArcs D).card ≤ 2)
      (_ : ∀ (x : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D)
        (w : List (DATG.Core.FluxSplitting.SharedPairEdge
          (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D) ∅ × Bool)),
        DATG.Core.SignedTraversal.IsSimpleCircuit
          (fun e : DATG.Core.FluxSplitting.SharedPairEdge
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D) ∅ => e.1.2.1)
          (fun e : DATG.Core.FluxSplitting.SharedPairEdge
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D) ∅ => e.1.2.2) x w →
        Even w.length),
      (∃ (C : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D))
         (P : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
        (∀ t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D,
          ∃ e ∈ C, DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc D t e) ∧
        (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
          Disjoint (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D t₁)
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D t₂)) ∧
        C.card = P.card) ∧
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D =
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (30) Target Tuza.DirectedBooks (§9.2): Signed Euler-Tour 2-Balancing of Book Incidences
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      ∃ col : DATG.Targets.Tuza.DirectedBooks.BookTriEdge D → Bool,
        ∀ a₀ : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D,
          let u := DATG.Targets.Tuza.DirectedBooks.bookSpineU D
          let v := DATG.Targets.Tuza.DirectedBooks.bookSpineV D
          let C : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D) :=
            Finset.univ.filter fun a => DATG.Core.FluxSplitting.MultiCompRel u v a₀ a
          let EC : Finset (DATG.Targets.Tuza.DirectedBooks.BookTriEdge D) :=
            Finset.univ.filter fun t => u t ∈ C
          ((∃ y ∈ C, Odd (DATG.Core.FluxSplitting.degM u v y)) →
            ∀ a ∈ C,
              |(DATG.Core.FluxSplitting.colDeg u v col true a : ℤ) -
                (DATG.Core.FluxSplitting.colDeg u v col false a : ℤ)| ≤ 1) ∧
          ((∀ y ∈ C, Even (DATG.Core.FluxSplitting.degM u v y)) → Even EC.card →
            ∀ a ∈ C,
              (DATG.Core.FluxSplitting.colDeg u v col true a : ℤ) -
                (DATG.Core.FluxSplitting.colDeg u v col false a : ℤ) = 0) ∧
          ((∀ y ∈ C, Even (DATG.Core.FluxSplitting.degM u v y)) → Odd EC.card →
            ∃ r ∈ C,
              |(DATG.Core.FluxSplitting.colDeg u v col true r : ℤ) -
                (DATG.Core.FluxSplitting.colDeg u v col false r : ℤ)| = 2 ∧
              ∀ a ∈ C, a ≠ r →
                (DATG.Core.FluxSplitting.colDeg u v col true a : ℤ) -
                  (DATG.Core.FluxSplitting.colDeg u v col false a : ℤ) = 0)) ∧
  -- (31) Target CH.PeriodicTolls (§9.2): CH Transition-Toll Potential Characterization
  (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]
      (src dst : E → V) (ℓ b : E → ℤ),
      (∃ h : V → ℤ, ∀ e : E, b e ≤ ℓ e + h (src e) - h (dst e)) ↔
      (∀ (u : V) (w : List E),
        DATG.Core.HeightSwitching.IsConstrWalk src dst u u w →
        (w.map b).sum ≤ (w.map ℓ).sum)) ∧
  -- (32) Target CH.PeriodicTolls (§9.2): CH Simultaneous Arc-Change Short-Return Exclusion
  (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]
      (src dst : E → V) (ℓ : E → ℤ) {q s : ℕ} (_ : 1 ≤ s)
      (_ : ∀ (u : V) (w : List E),
        DATG.Core.HeightSwitching.IsConstrWalk src dst u u w →
        (w.length : ℤ) * ((q / s + 1 : ℕ) : ℤ) ≤ (w.map ℓ).sum)
      {u : V} {w : List E} {L : ℤ}
      (_ : DATG.Core.HeightSwitching.IsConstrWalk src dst u u w)
      (_ : s ≤ w.length) (_ : (w.map ℓ).sum ≤ L),
      (q : ℤ) < L)

/-- **Bundle 12 (`datg_bundle_multi_group_transshipment_rooted`)**: Study #125 Multi-Group
Transshipment, Height Switching, Weighted Petersen Matching, & Rooted-Sector Suite (Core Engines
#37–#40 + `Woodall.MarkedRegions` + `NL.MarkedRegions` + `ES.MarkedRegions` + `Tuza.DirectedBooks` +
`CH.PeriodicTolls`, 32 flagship theorems). -/
theorem datg_bundle_multi_group_transshipment_rooted :
    MultiGroupTransshipmentRootedSpec.{u, v, w} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V I _ _ _ cSrc cDst cWt
    exact DATG.Core.HeightSwitching.exists_int_potential_of_no_neg_circuit cSrc cDst cWt
  · intro V E _ _ _ src dst c m hm
    exact DATG.Core.HeightSwitching.exists_int_switch_three_marks_iff src dst c m hm
  · intro V E _ _ _ src dst ℓ b
    exact DATG.Core.HeightSwitching.exists_toll_potential_of_closed_word_bound src dst ℓ b
  · intro V EM EZ _ _ _ _ _ uM vM uZ vZ hr hT
    exact DATG.Core.FluxSplitting.exists_flux_split_of_card_odd_le_four uM vM uZ vZ hr hT
  · intro D _ _ M hconn hP hloop hnd hdef
    exact DATG.Core.FluxSplitting.planar_le_eight_defects_exact_three_orders
      M hconn hP hloop hnd hdef
  · intro D _ _ M hconn hP hS htri hV4 g hg hN
    exact DATG.Core.FluxSplitting.planar_triangulation_weighted_matching_two_dicoloring
      M hconn hP hS htri hV4 g hg hN
  · intro D _ _ M hconn S P hPG e hsum0
    exact DATG.Core.SignedTransshipment.exists_integral_dual_transshipment_iff M hconn hPG hsum0
  · intro D _ _ M hconn hP hloop S hind e he h4 pos gap hadm h6
    exact DATG.Core.SignedTransshipment.ordered_gaps_exact_orders_and_simultaneous_dicoloring
      M hconn hP hloop S hind he h4 pos gap hadm h6
  · intro D _ _ M hconn hP hS htri h5 S hScard hdist5 hcov hone
    exact DATG.Core.SignedTransshipment.planar_fiveConn_three_separated_marks_exact_orders_and_dicoloring
      M hconn hP hS htri h5 S hScard hdist5 hcov hone
  · intro V E _ _ src dst hloop S labO labS hO hS htie
    exact DATG.Core.RootedSectors.exact_three_orders_of_two_cyclic_labelings
      hloop S labO labS hO hS htie
  · intro D _ _ M hconn hP hS a b c hab hbc hca h_ab h_bc h_ca hdef rootOrd hex
    exact DATG.Core.RootedSectors.planar_rooted_triangle_exact_three_orders_extension
      M hconn hP hS hab hbc hca h_ab h_bc h_ca hdef rootOrd hex
  · intro D _ _ M hconn hP hS S hScard hS_conn hdef
    exact DATG.Core.RootedSectors.planar_connected_three_marks_two_dicoloring
      M hconn hP hS S hScard hS_conn hdef
  · intro D _ _ M hconn hP hloop hnd hdef
    exact DATG.Targets.Woodall.MarkedRegions.planar_le_eight_defects_exact_orders_and_woodall_k3
      M hconn hP hloop hnd hdef
  · intro D _ _ G hconn hP hG_loop hmin_dicut himb
    exact DATG.Targets.Woodall.MarkedRegions.planar_le_eight_imbalanced_vertices_woodall_k3
      G hconn hP hG_loop hmin_dicut himb
  · intro D _ _ M hconn hP hloop S P hind hPG e he h4 T hT rep hrep_sing route hroute_div hcap_cancel
    exact DATG.Targets.Woodall.MarkedRegions.planar_cluster_tree_unbounded_unbalanced_woodall_k3
      M hconn hP hloop S P hind hPG he h4 T hT rep hrep_sing route hroute_div hcap_cancel
  · intro D _ _ M hconn hP hS htri h5 S hScard hdist5 hcov hone
    exact DATG.Targets.Woodall.MarkedRegions.planar_fiveConn_three_separated_marks_woodall_k3
      M hconn hP hS htri h5 S hScard hdist5 hcov hone
  · intro D _ _ M hconn hP hS a b c hab hbc hca h_ab h_bc h_ca hdef rootOrd hex
    exact DATG.Targets.Woodall.MarkedRegions.planar_rooted_triangle_exact_orders_and_woodall_k3
      M hconn hP hS hab hbc hca h_ab h_bc h_ca hdef rootOrd hex
  · intro D _ _ M hconn hP hS a c b hac_ne hcb_ne hab_ne hac hcb hno_ab hdef
    exact DATG.Targets.Woodall.MarkedRegions.planar_directed_three_path_woodall_k3
      M hconn hP hS hac_ne hcb_ne hab_ne hac hcb hno_ab hdef
  · intro D _ _ M hconn hP hS a c b hac_ne hcb_ne hab_ne hfork hno_ab hle1 hdef
    exact DATG.Targets.Woodall.MarkedRegions.planar_fork_le_one_common_woodall_k3
      M hconn hP hS hac_ne hcb_ne hab_ne hfork hno_ab hle1 hdef
  · intro D _ _ M hconn hP hS htri hV4 g hg hN
    exact DATG.Targets.NL.MarkedRegions.planar_triangulation_weighted_matching_vecChi_le_two
      M hconn hP hS htri hV4 g hg hN
  · intro D _ _ M hconn hP hS S P hind hPG e he hR_upper T hT rep hrep_sing route hroute_div hcap_cancel
    exact DATG.Targets.NL.MarkedRegions.planar_cluster_tree_unbounded_unbalanced_vecChi_le_two
      M hconn hP hS S P hind hPG he hR_upper T hT rep hrep_sing route hroute_div hcap_cancel
  · intro D _ _ M hconn hP hS htri h5 S hScard hdist5 hcov hone
    exact DATG.Targets.NL.MarkedRegions.planar_fiveConn_three_separated_marks_simultaneous_vecChi_le_two
      M hconn hP hS htri h5 S hScard hdist5 hcov hone
  · intro D _ _ M hconn hP hS a b c hab hbc hca h_ab h_bc h_ca hdef cR hnonconst
    exact DATG.Targets.NL.MarkedRegions.planar_rooted_triangle_nonconstant_vecChi_le_two
      M hconn hP hS hab hbc hca h_ab h_bc h_ca hdef cR hnonconst
  · intro D _ _ M hconn hP hS S hScard hS_conn hdef
    exact DATG.Targets.NL.MarkedRegions.planar_connected_three_marks_vecChi_le_two
      M hconn hP hS S hScard hS_conn hdef
  · intro D _ _ M hconn hP hS S hS_conn hS_ac hno_com hdef
    exact DATG.Targets.NL.MarkedRegions.planar_dag_tree_marks_vecChi_le_two
      M hconn hP hS S hS_conn hS_ac hno_com hdef
  · intro V Dart _ _ _ _ _ D hsf M hconn hP hS e he htri hV4 g hg hN
    exact DATG.Targets.ES.MarkedRegions.planar_triangulation_weighted_matching_asym_es_qk
      D hsf M hconn hP hS e he htri hV4 g hg hN
  · intro V _ _ _ D hsf hcomps
    exact DATG.Targets.ES.MarkedRegions.planar_marked_regions_weakComps_asym_es_qk.{u, v} D hsf hcomps
  · intro V _ _ D hle2 R hoddHit
    exact DATG.Targets.Tuza.DirectedBooks.directed_book_tau_le_nu_add_oddHit D hle2 R hoddHit
  · intro V _ _ D hle2 hbip
    exact DATG.Targets.Tuza.DirectedBooks.directed_book_bipartite_tau_eq_nu D hle2 hbip
  · intro V _ _ D
    exact DATG.Targets.Tuza.DirectedBooks.directed_book_signed_two_balance D
  · intro V E _ _ _ src dst ℓ b
    exact DATG.Targets.CH.PeriodicTolls.ch_transition_toll_potential_iff src dst ℓ b
  · intro V E _ _ _ src dst ℓ q s hs htoll u w L hw hslen hL
    exact DATG.Targets.CH.PeriodicTolls.ch_no_short_changed_return_of_uniform_toll
      src dst ℓ hs htoll hw hslen hL

/-- **DATG v3.8 Modular Master Showcase**: unified 1-line conjunction of all 12 named domain
bundles (162 flagship theorems across all 40 Core engines and 6 Target pillars). -/
theorem datg_v38_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted⟩

/-- Type specification for Bundle 13 (`datg_bundle_profile_schur_tuza_frontier`): Sovereign
`DATG.Core` Engines #41–#42 (`ProfileAutomaton` & `InhomogeneousSchur`) together with all 11
v3.9 Target suites across `CH`, `ES`, `NL`, and `Tuza` (`CH.SecondSubdiagonalAndSchur`,
`CH.DenseBridgeRigidity`, `ES.BoundedTreewidth`, `ES.ObligationPruning`, `ES.BrooksAndPlanar`,
`NL.HereditaryAndC4Free`, `Tuza.BoundedTreewidth`, `Tuza.MultLeThree`,
`Tuza.ActiveExchangeAndMultiplicityGap`, `Tuza.WidthThreeFourThirdsCert`, and
`Tuza.WidthThreeFourThirds`) — unified qualitative/tropical profile automata with two-sided
clamping, inhomogeneous Schur-reward conservation / diagonal conjugacy / Crabtree–Haynsworth
towers / constructive Kac–Poisson potentials, many-gate CH surgery & trap-free second-subdiagonal
orders, dense 3-block CH(3) bridge rigidity & realizability exclusion, digons-allowed `tw ≤ 3`
`ES-QK` & dynamic obligation pruning (`Δ⁻ ≤ 6, Δ⁻_asym ≤ 5 ⇒ 2q₂ ≤ |V|`, `346 q₂ ≤ 205 |V|`),
zero-4CT Brooks & planar digons `ES-QK`, `C₄`-free & diamond-free planar `NL` strictly below
`5 / 2` + vertex-disjoint `C₃` integral `vecChi ≤ 2`, bounded-treewidth `C₃`-Tuza (`tw ≤ 2` TU,
sharp hereditary `3τ ≤ 4ν` on oriented partial `3`-trees & complete `a = 2` link-cycle TFAE),
girth-`≥ 8` incidence & `MultLeThree` Tuza bounds, width-free active-packing exchange, and
uniform multiplicity-cap gaps strictly below `2` (76 flagship theorems). -/
def ProfileSchurTuzaFrontierSpec : Prop :=
  -- (1) Engine #41: Witness-Symmetry Orbit Gluing Across a Separator
  (∀ {Γ : Type u} {W₁ : Type v} {W₂ : Type w} {W_F : Type v} [Group Γ]
      [MulAction Γ W₂] [MulAction Γ W_F]
      (r₁ : W₁ → W_F) (r₂ : W₂ → W_F)
      (_ : ∀ (γ : Γ) (w₂ : W₂), r₂ (γ • w₂) = γ • r₂ w₂) (q : W_F),
      (∃ (w₁ : W₁) (w₂ : W₂), r₁ w₁ = r₂ w₂ ∧ ∃ γ : Γ, γ • r₁ w₁ = q) ↔
      (∃ (w₁ : W₁) (γ₁ : Γ), γ₁ • r₁ w₁ = q) ∧
      (∃ (w₂ : W₂) (γ₂ : Γ), γ₂ • r₂ w₂ = q)) ∧
  -- (2) Engine #41: BooleanProfileAutomaton Top-Down Invariant Join-Tree Soundness
  (∀ {SortId : Type} (A : DATG.Core.ProfileAutomaton.BooleanProfileAutomaton SortId)
      (I : ∀ s : SortId, Set (A.Prof s)),
      A.IsTopDownInvariant I →
      (∀ (s : SortId) (α : Equiv.Perm (A.Prof s)), α ∈ A.autAct s →
        ∀ p, p ∈ I s → α p ∈ I s) →
      ∀ {s : SortId} (t : DATG.Core.ProfileAutomaton.BooleanProfileAutomaton.BoolJoinTree A s),
      I s ⊆ t.realized) ∧
  -- (3) Engine #41: TropicalProfileAutomaton Unconditional Two-Sided Clamping Soundness
  (∀ {SortId : Type} (A : DATG.Core.ProfileAutomaton.TropicalProfileAutomaton SortId)
      (lo hi : ℤ) (𝒢 : ∀ s : SortId, Set (A.Prof s → WithTop ℤ)),
      (∀ (τ : A.Trans)
        (gs : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) → WithTop ℤ),
        (∀ i, gs i ∈ 𝒢 (A.childSort τ i)) →
        ∃ g₀ ∈ 𝒢 (A.parentSort τ),
          DATG.Core.ProfileAutomaton.TableLe
            (A.clampTable lo hi (A.parentSort τ) (A.liftTrans τ gs)) g₀) →
      (∀ (s : SortId) (α : Equiv.Perm (A.Prof s)), α ∈ A.autAct s →
        ∀ g₁ ∈ 𝒢 s, ∀ g₂ ∈ 𝒢 s,
        ∃ g₀ ∈ 𝒢 s,
          DATG.Core.ProfileAutomaton.TableLe (A.clampTable lo hi s (A.liftJoin s α g₁ g₂)) g₀) →
      A.IsClosedTropicalFamily 𝒢) ∧
  -- (4) Engine #41: TropicalProfileAutomaton 1-Facet Root Evaluation Soundness
  (∀ {SortId : Type} (A : DATG.Core.ProfileAutomaton.TropicalProfileAutomaton SortId)
      {𝒢 : ∀ s : SortId, Set (A.Prof s → WithTop ℤ)},
      A.IsClosedTropicalFamily 𝒢 → ∀ {B : ℤ},
      (∀ s : SortId, ∀ g ∈ 𝒢 s, A.evalRoot s g ≤ (B : ℤ)) →
      ∀ {s : SortId} (t : DATG.Core.ProfileAutomaton.TropicalProfileAutomaton.TropTree A s),
      A.evalRoot s (A.evalTree t) ≤ (B : ℤ)) ∧
  -- (5) Engine #41: No-Scalar-Potential Obstruction for Join-Idempotent Profiles
  (∀ {SortId : Type} (A : DATG.Core.ProfileAutomaton.TropicalProfileAutomaton SortId)
      {s : SortId} {p₀ : A.Prof s},
      A.joinCost s p₀ p₀ p₀ = (0 : ℤ) →
      ∀ Φ : A.Prof s → ℤ,
      A.liftJoin s (Equiv.refl (A.Prof s))
        (DATG.Core.ProfileAutomaton.TropicalProfileAutomaton.singletonTable p₀ (Φ p₀))
        (DATG.Core.ProfileAutomaton.TropicalProfileAutomaton.singletonTable p₀ (Φ p₀)) p₀ ≤ (Φ p₀ : ℤ) →
      Φ p₀ ≤ 0 ∧
      ∀ t : DATG.Core.ProfileAutomaton.TropicalProfileAutomaton.TropTree A s,
        ((0 : ℤ) : WithTop ℤ) < A.evalTree t p₀ →
        ¬ (A.evalTree t p₀ ≤ (Φ p₀ : ℤ))) ∧
  -- (6) Engine #41: Simplicial Oriented Partial 3-Tree Integral Acyclic 2-Coloring
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 3 →
      ∃ col : V → Fin 2, D.IsAcyclicColoring 2 col) ∧
  -- (7) Engine #41: Simplicial Oriented Partial 2-Tree Fractional Acyclic Cover ≤ 3 / 2
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 2 →
      D.HasFracAcyclicCover (3 / 2 : ℝ)) ∧
  -- (8) Engine #42: Inhomogeneous Schur-Reward Stationary & Coboundary Conservation
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ} {π : V → ℝ}
      (g : V → ℝ) {S : Finset V},
      Pᵀ *ᵥ π = π →
      IsUnit (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det →
      ∀ hS : {i : V // i ∈ S} → ℝ,
      dotProduct π g =
        dotProduct (DATG.Core.InhomogeneousSchur.blockVec π S)
          (DATG.Core.InhomogeneousSchur.schurReward P S g +
            ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) -
              DATG.Core.StationaryQuadratic.schurTraceChain P S) *ᵥ hS)) ∧
  -- (9) Engine #42: Exact Chain-1 / Chain-2 Diagonal Schur-Reward Conjugacy
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V} {q : ℝ}, 0 < q →
      ∀ {x π : V → ℝ},
      (∀ i : V, 0 < DATG.Core.StationaryQuadratic.outMass D x i) →
      DATG.Core.StationaryQuadratic.loadMatrix D q *ᵥ x = (fun _ => 1) →
      (∀ i, 0 < π i) → (∑ i : V, π i = 1) →
      ∀ (S : Finset V),
      IsUnit (DATG.Core.SignedSupport.principalSub
        ((1 : Matrix V V ℝ) - DATG.Core.StationaryQuadratic.weightBiasedMarkov D x) Sᶜ).det →
      let P := DATG.Core.StationaryQuadratic.weightBiasedMarkov D x
      let L := DATG.Core.StationaryQuadratic.secondMarkov D q x
      let s := DATG.Core.StationaryQuadratic.outMass D x
      let m := DATG.Core.StationaryQuadratic.dualProb π s
      (1 : Matrix V V ℝ) - L = (q • Matrix.diagonal s) * ((1 : Matrix V V ℝ) - P) ∧
      (∀ i : V, π i = m i * s i / ∑ k : V, m k * s k) ∧
      IsUnit (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ).det ∧
      (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ =
        q⁻¹ • ((DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
          Matrix.diagonal (fun j : {u : V // u ∈ Sᶜ} => (s j.1)⁻¹)) ∧
      (1 : Matrix {u : V // u ∈ S} {u : V // u ∈ S} ℝ) -
          DATG.Core.StationaryQuadratic.schurTraceChain L S =
        (q • Matrix.diagonal (DATG.Core.InhomogeneousSchur.blockVec s S)) *
          ((1 : Matrix {u : V // u ∈ S} {u : V // u ∈ S} ℝ) -
            DATG.Core.StationaryQuadratic.schurTraceChain P S) ∧
      (∀ g : V → ℝ,
        DATG.Core.InhomogeneousSchur.schurReward L S (fun i => s i * g i) =
          fun i => s i.1 * DATG.Core.InhomogeneousSchur.schurReward P S g i) ∧
      (∀ g : V → ℝ,
        dotProduct π g = dotProduct m (fun i => s i * g i) / ∑ k : V, m k * s k)) ∧
  -- (10) Engine #42: Crabtree–Haynsworth Iterated Schur-Reward Tower Law
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (g : V → ℝ)
      {K S : Finset V} (hKS : K ⊆ S),
      IsUnit (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det →
      IsUnit (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Kᶜ).det →
      IsUnit (DATG.Core.SignedSupport.principalSub
        ((1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) -
          DATG.Core.StationaryQuadratic.schurTraceChain P S)
        (DATG.Core.SchurMonotonicity.nestedSub K S)ᶜ).det ∧
      DATG.Core.StationaryQuadratic.schurTraceChain
        (DATG.Core.StationaryQuadratic.schurTraceChain P S)
        (DATG.Core.SchurMonotonicity.nestedSub K S) =
        (DATG.Core.StationaryQuadratic.schurTraceChain P K).submatrix
          (DATG.Core.SchurMonotonicity.nestedSubEquiv hKS)
          (DATG.Core.SchurMonotonicity.nestedSubEquiv hKS) ∧
      DATG.Core.InhomogeneousSchur.schurReward
        (DATG.Core.StationaryQuadratic.schurTraceChain P S)
        (DATG.Core.SchurMonotonicity.nestedSub K S)
        (DATG.Core.InhomogeneousSchur.schurReward P S g) =
        (DATG.Core.InhomogeneousSchur.schurReward P K g) ∘
          (DATG.Core.SchurMonotonicity.nestedSubEquiv hKS)) ∧
  -- (11) Engine #42: Cut-Separator Branch Additivity of Schur Reward
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ},
      DATG.Core.SpectralPerron.IsIrreducible P →
      P *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) →
      ∀ (g : V → ℝ) {S A B : Finset V}, S.Nonempty → Disjoint A B → A ∪ B = Sᶜ →
      (∀ a ∈ A, ∀ b ∈ B, P a b = 0 ∧ P b a = 0) →
      DATG.Core.SchurMonotonicity.IsInvNonneg
        (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) A) ∧
      DATG.Core.SchurMonotonicity.IsInvNonneg
        (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) B) ∧
      DATG.Core.InhomogeneousSchur.schurReward P S g =
        DATG.Core.InhomogeneousSchur.blockVec g S +
          (DATG.Core.SchurMonotonicity.blockSub P S A *
            (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) A)⁻¹) *ᵥ
            DATG.Core.InhomogeneousSchur.blockVec g A +
          (DATG.Core.SchurMonotonicity.blockSub P S B *
            (DATG.Core.SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) B)⁻¹) *ᵥ
            DATG.Core.InhomogeneousSchur.blockVec g B) ∧
  -- (12) Engine #42: Constructive Pinned M-Matrix Kac–Poisson Potential & Return-Time Identity
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ},
      DATG.Core.SpectralPerron.IsIrreducible P →
      P *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) →
      ∀ {π : V → ℝ}, (∀ i : V, 0 < π i) → Pᵀ *ᵥ π = π →
      ∀ (g : V → ℝ) {S : Finset V}, S.Nonempty → ∀ s₀ : {i : V // i ∈ S},
      let T_S := DATG.Core.StationaryQuadratic.schurTraceChain P S
      let S' : Finset {i : V // i ∈ S} := ({s₀} : Finset {i : V // i ∈ S})ᶜ
      let N' := (DATG.Core.SignedSupport.principalSub
        ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T_S) S')⁻¹
      let τ : ℝ := ∑ j : {x : {i : V // i ∈ S} // x ∈ S'}, T_S s₀ j.1 * (N' *ᵥ fun _ => (1 : ℝ)) j
      let c : ℝ := dotProduct π g / ∑ i ∈ S, π i
      DATG.Core.SchurMonotonicity.IsInvNonneg
        (DATG.Core.SignedSupport.principalSub
          ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T_S) S') ∧
      0 ≤ τ ∧
      1 + τ = (∑ i ∈ S, π i) / π s₀.1 ∧
      ∃ hS : {i : V // i ∈ S} → ℝ,
        hS s₀ = 0 ∧
        (∀ x : {i : V // i ∈ S}, ∀ hx : x ∈ S',
          hS x = (N' *ᵥ fun j => c - DATG.Core.InhomogeneousSchur.schurReward P S g j.1) ⟨x, hx⟩) ∧
        DATG.Core.InhomogeneousSchur.schurReward P S g +
          ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T_S) *ᵥ hS = fun _ => c) ∧
  -- (13) Engine #42: Coboundary Nonnegativity Minimax Equivalence
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ},
      DATG.Core.SpectralPerron.IsIrreducible P →
      P *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) →
      ∀ {π : V → ℝ}, (∀ i : V, 0 < π i) → Pᵀ *ᵥ π = π →
      ∀ (g : V → ℝ) {S : Finset V}, S.Nonempty →
      (0 ≤ dotProduct π g ↔
        ∃ hS : {i : V // i ∈ S} → ℝ, ∀ i : {x : V // x ∈ S},
          0 ≤ (DATG.Core.InhomogeneousSchur.schurReward P S g +
            ((1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) -
              DATG.Core.StationaryQuadratic.schurTraceChain P S) *ᵥ hS) i)) ∧
  -- (14) Target CH.SecondSubdiagonalAndSchur: Exact 3-Way Many-Gate Surgery Equivalence
  (∀ {V : Type u} {G : DATG.Core.Coverage.Digraph V} {q : ℕ}, 1 ≤ q →
      DATG.Core.GaloisResidual.QFree G q → ∀ {u z : V}, u ≠ z → ¬ G.adj z u →
      (DATG.Core.GaloisResidual.QFree (DATG.Core.BackwardSeparator.transferGraph G u z) q ↔
        ∀ a : V, G.adj a u → ∀ r : ℕ, 1 ≤ r → r < q →
          ¬ DATG.Core.GaloisResidual.ReachIn
              (DATG.Targets.CH.SecondSubdiagonalAndSchur.delVert G u) r z a) ∧
      (DATG.Core.GaloisResidual.QFree (DATG.Core.BackwardSeparator.transferGraph G u z) q ↔
        ∀ r : ℕ, 1 ≤ r → r ≤ q → ¬ DATG.Core.GaloisResidual.ReachIn G r z u) ∧
      (DATG.Core.GaloisResidual.QFree (DATG.Core.BackwardSeparator.transferGraph G u z) q ↔
        (q : ℕ∞) < DATG.Core.LayeredGirth.dirDist G z u)) ∧
  -- (15) Target CH.SecondSubdiagonalAndSchur: Minimal Counterexample Diameter ≤ q & Strong Connectivity
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : DATG.Core.Coverage.Digraph V} {q : ℕ},
      1 ≤ q → DATG.Core.GaloisResidual.QFree G q → 2 ≤ Fintype.card V →
      ∀ {w : V → ℝ}, (∀ v : V, (1 : ℝ) ≤ w v) →
      ∀ {δ M : ℝ}, (∀ v : V, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v) →
      DATG.Core.LayeredGirth.totalWeight w < M →
      (∀ (m : ℕ), 0 < m → m < Fintype.card V →
        ∀ (H : DATG.Core.Coverage.Digraph (Fin m)) (wH : Fin m → ℝ),
          DATG.Core.GaloisResidual.QFree H q → (∀ x, (1 : ℝ) ≤ wH x) →
          (∀ x, δ ≤ DATG.Core.LayeredGirth.wOutDeg H wH x) →
          M ≤ DATG.Core.LayeredGirth.totalWeight wH) →
      (∀ z u : V, z ≠ u → DATG.Core.LayeredGirth.dirDist G z u ≤ (q : ℕ∞)) ∧
      G.IsStronglyConnected) ∧
  -- (16) Target CH.SecondSubdiagonalAndSchur: Trap-Free Second-Subdiagonal Order (Even q & q ≤ 3)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V) {q : ℕ},
      ((Even q ∧ 2 ≤ q) ∨ q = 1 ∨ q = 2 ∨ q = 3) → DATG.Core.GaloisResidual.QFree G q →
      ∀ {w : V → ℝ}, (∀ v, (1 : ℝ) ≤ w v) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ ((q + 2 : ℕ) : ℝ) →
      (∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v) →
      DATG.Targets.CH.SecondSubdiagonalAndSchur.packTrapCharge G w q δ Finset.univ = 0 →
      ((q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / DATG.Core.LayeredGirth.totalWeight w ≤
        DATG.Core.LayeredGirth.totalWeight w) ∧
      ((q : ℝ) * δ + 1 ≤ DATG.Core.LayeredGirth.totalWeight w)) ∧
  -- (17) Target CH.SecondSubdiagonalAndSchur: Trap-Free Second-Subdiagonal Order (Odd q ≥ 5)
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V) {q : ℕ},
      5 ≤ q → Odd q → DATG.Core.GaloisResidual.QFree G q →
      ∀ {w : V → ℝ}, (∀ v, (1 : ℝ) ≤ w v) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ ((q + 2 : ℕ) : ℝ) →
      (∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v) →
      DATG.Targets.CH.SecondSubdiagonalAndSchur.packTrapCharge G w q δ Finset.univ = 0 →
      (((q - 1 : ℕ) : ℝ) * δ + min δ ((q + 1 : ℕ) : ℝ) +
        (∑ v : V, (w v) ^ 2) / DATG.Core.LayeredGirth.totalWeight w ≤
          DATG.Core.LayeredGirth.totalWeight w) ∧
      (((q - 1 : ℕ) : ℝ) * δ + min δ ((q + 1 : ℕ) : ℝ) + 1 ≤
        DATG.Core.LayeredGirth.totalWeight w)) ∧
  -- (18) Target CH.SecondSubdiagonalAndSchur: Unidirectional 3-Block WeightedCH(3)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      ∀ {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ},
      DATG.Targets.CH.SecondSubdiagonalAndSchur.IsUnidirBiregularThreeBlock
        D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ →
      DATG.Targets.CH.SignedInverseAndStability.WeightedCH D 3) ∧
  -- (19) Target CH.SecondSubdiagonalAndSchur: Unidirectional 3-Block Strict C < 1 & [0, 2] Tilt
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 → D.IsStronglyConnected →
      ∀ {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ},
      DATG.Targets.CH.SecondSubdiagonalAndSchur.IsUnidirBiregularThreeBlock
        D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ →
      0 < d₀₁ → 0 < d₁₂ → 0 < d₂₀ →
      ∀ {x π : V → ℝ}, (∀ v, 0 < x v) →
      DATG.Core.StationaryQuadratic.loadMatrix D 3 *ᵥ x = (fun _ => 1) →
      (∀ v, 0 < π v) → (∑ v : V, π v = 1) →
      (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      let s := DATG.Core.StationaryQuadratic.outMass D x
      let m := DATG.Core.StationaryQuadratic.dualProb π s
      let z := DATG.Core.StationaryQuadratic.dualPotential π x s
      let h := DATG.Core.StationaryQuadratic.normPotential π x s
      DATG.Core.StationaryQuadratic.stationaryQuad D 3 m < 1 ∧
      1 < ∑ v : V, x v ∧
      0 < DATG.Core.StationaryQuadratic.stationaryScore D x π ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
        0 ≤ DATG.Core.StationaryQuadratic.powerScore D x h β ∧
        0 ≤ DATG.Core.StationaryQuadratic.tiltedScore D x z (fun u => u ^ β))) ∧
  -- (20) Target CH.SecondSubdiagonalAndSchur: Private-Periphery Strict C < 1 & Positive Core Schur Reward
  (∀ (v r m h : ℕ), 1 ≤ r → 1 ≤ m → 1 ≤ h → 3 * r + 1 ≤ v →
      ∀ {x π : DATG.Targets.CH.SecondSubdiagonalAndSchur.PPVert v m h → ℝ},
      (∀ u, 0 < x u) →
      DATG.Core.StationaryQuadratic.loadMatrix
        (DATG.Targets.CH.SecondSubdiagonalAndSchur.privatePeripheryDigraph v r m h) 3 *ᵥ x =
          (fun _ => 1) →
      (∀ u, 0 < π u) → (∑ u, π u = 1) →
      (DATG.Core.StationaryQuadratic.weightBiasedMarkov
        (DATG.Targets.CH.SecondSubdiagonalAndSchur.privatePeripheryDigraph v r m h) x)ᵀ *ᵥ π = π →
      let D := DATG.Targets.CH.SecondSubdiagonalAndSchur.privatePeripheryDigraph v r m h
      let P := DATG.Core.StationaryQuadratic.weightBiasedMarkov D x
      let s := DATG.Core.StationaryQuadratic.outMass D x
      let mprob := DATG.Core.StationaryQuadratic.dualProb π s
      let z := DATG.Core.StationaryQuadratic.dualPotential π x s
      let hpot := DATG.Core.StationaryQuadratic.normPotential π x s
      let g_P : DATG.Targets.CH.SecondSubdiagonalAndSchur.PPVert v m h → ℝ :=
        fun u =>
          (DATG.Core.StationaryQuadratic.nonMass D x u -
            DATG.Core.StationaryQuadratic.outMass D x u) /
          DATG.Core.StationaryQuadratic.outMass D x u
      DATG.Core.StationaryQuadratic.stationaryQuad D 3 mprob < 1 ∧
      1 < ∑ u, x u ∧
      0 < DATG.Core.StationaryQuadratic.stationaryScore D x π ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
        0 ≤ DATG.Core.StationaryQuadratic.powerScore D x hpot β ∧
        0 ≤ DATG.Core.StationaryQuadratic.tiltedScore D x z (fun u => u ^ β)) ∧
      (∃ c_X : ℝ, 0 < c_X ∧
        ∀ i : {u // u ∈ DATG.Targets.CH.SecondSubdiagonalAndSchur.ppCoreSet v m h},
          DATG.Core.InhomogeneousSchur.schurReward P
            (DATG.Targets.CH.SecondSubdiagonalAndSchur.ppCoreSet v m h) g_P i = c_X)) ∧
  -- (21) Target CH.DenseBridgeRigidity: Unconditional Dense 3-Block Bridge WeightedCH(3)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Targets.CH.DenseBridgeRigidity.DenseBridgeData D →
      DATG.Targets.CH.SignedInverseAndStability.WeightedCH D 3) ∧
  -- (22) Target CH.DenseBridgeRigidity: Strict C < 1, Unique Lifts, & Both Stationary Scores U₁, U₂ > 0
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V}
      (B : DATG.Targets.CH.DenseBridgeRigidity.DenseBridgeData D) {dX dY dZ : ℕ},
      DATG.Targets.CH.DenseBridgeRigidity.IsBlockInternalRegular D B.X dX →
      DATG.Targets.CH.DenseBridgeRigidity.IsBlockInternalRegular D B.Y dY →
      DATG.Targets.CH.DenseBridgeRigidity.IsBlockInternalRegular D B.Z dZ →
      ∀ {ℓ : Fin 3 → ℝ}, (∀ i : Fin 3, 0 < ℓ i) →
      DATG.Targets.CH.DenseBridgeRigidity.bridgeQuotientMat
        ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ))
        ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ))
        ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ))
        B.a B.b B.c B.f *ᵥ ℓ = (fun _ => 1) →
      let αX : ℝ := (1 + 3 * (dX : ℝ)) / (B.X.card : ℝ)
      let αY : ℝ := (1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ)
      let αZ : ℝ := (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ)
      let M := DATG.Targets.CH.DenseBridgeRigidity.bridgeQuotientMat αX αY αZ B.a B.b B.c B.f
      let blk : V → Fin 3 := fun v => if v ∈ B.X then 0 else if v ∈ B.Y then 1 else 2
      let nblk : Fin 3 → ℝ := ![(B.X.card : ℝ), (B.Y.card : ℝ), (B.Z.card : ℝ)]
      let ξ : V → ℝ := fun v => ℓ (blk v) / nblk (blk v)
      ∃ (m : Fin 3 → ℝ) (π : V → ℝ),
        let μ : V → ℝ := fun v => m (blk v) / nblk (blk v)
        let hV : V → ℝ :=
          DATG.Core.StationaryQuadratic.normPotential π ξ
            (DATG.Core.StationaryQuadratic.outMass D ξ)
        let C : ℝ := m ⬝ᵥ (M *ᵥ m)
        (∀ i : Fin 3, 0 < m i) ∧ (∑ i : Fin 3, m i = 1) ∧
        ((M * Matrix.diagonal ℓ)ᵀ *ᵥ m = m) ∧
        (∀ v : V, 0 < ξ v) ∧
        (DATG.Core.StationaryQuadratic.loadMatrix D 3 *ᵥ ξ = fun _ => 1) ∧
        (∀ ξ' : V → ℝ, DATG.Core.StationaryQuadratic.loadMatrix D 3 *ᵥ ξ' = (fun _ => 1) → ξ' = ξ) ∧
        (∀ v : V, 0 < π v) ∧ (∑ v : V, π v = 1) ∧
        ((DATG.Core.StationaryQuadratic.weightBiasedMarkov D ξ)ᵀ *ᵥ π = π) ∧
        (∀ π' : V → ℝ, (∀ v, 0 ≤ π' v) → (∑ v, π' v = 1) →
          (DATG.Core.StationaryQuadratic.weightBiasedMarkov D ξ)ᵀ *ᵥ π' = π' → π' = π) ∧
        (DATG.Core.StationaryQuadratic.dualProb π
          (DATG.Core.StationaryQuadratic.outMass D ξ) = μ) ∧
        (DATG.Core.SpectralPerron.IsNonneg (DATG.Core.StationaryQuadratic.secondMarkov D 3 ξ) ∧
          DATG.Core.StationaryQuadratic.secondMarkov D 3 ξ *ᵥ (fun _ => 1) = fun _ => 1) ∧
        ((DATG.Core.StationaryQuadratic.secondMarkov D 3 ξ)ᵀ *ᵥ μ = μ) ∧
        (DATG.Core.StationaryQuadratic.stationaryQuad D 3 μ = C ∧ C < 1) ∧
        (DATG.Targets.CH.DenseBridgeRigidity.quotientU1 M ℓ m =
            DATG.Core.StationaryQuadratic.stationaryScore D ξ π /
              DATG.Core.StationaryQuadratic.dualLambda π
                (DATG.Core.StationaryQuadratic.outMass D ξ) ∧
          DATG.Targets.CH.DenseBridgeRigidity.quotientU1 M ℓ m =
            DATG.Core.StationaryQuadratic.powerScore D ξ hV 1 ∧
          1 - C ≤ DATG.Targets.CH.DenseBridgeRigidity.quotientU1 M ℓ m ∧
          0 < DATG.Targets.CH.DenseBridgeRigidity.quotientU1 M ℓ m ∧
          0 < DATG.Core.StationaryQuadratic.stationaryScore D ξ π ∧
          DATG.Targets.CH.DenseBridgeRigidity.quotientU1 M ℓ m =
            1 - C + DATG.Core.StationaryQuadratic.stationaryStepCorrection D ξ μ hV ∧
          0 ≤ DATG.Core.StationaryQuadratic.stationaryStepCorrection D ξ μ hV) ∧
        (DATG.Targets.CH.DenseBridgeRigidity.quotientU2 M ℓ m =
            DATG.Core.StationaryQuadratic.powerScore D ξ hV 2 ∧
          DATG.Targets.CH.DenseBridgeRigidity.quotientER2 M ℓ m =
            DATG.Core.StationaryQuadratic.nonEdgeEnergy D ξ hV 2 ∧
          0 ≤ DATG.Targets.CH.DenseBridgeRigidity.quotientER2 M ℓ m ∧
          DATG.Targets.CH.DenseBridgeRigidity.quotientU2 M ℓ m =
            1 - C + DATG.Targets.CH.DenseBridgeRigidity.quotientER2 M ℓ m ∧
          0 < DATG.Targets.CH.DenseBridgeRigidity.quotientU2 M ℓ m) ∧
        (∀ β : ℝ, 1 ≤ β → β ≤ 2 → 0 < DATG.Core.StationaryQuadratic.powerScore D ξ hV β)) ∧
  -- (23) Target CH.DenseBridgeRigidity: Non-Realizability Exclusion of C > 1 Bridge Quotient
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      ∀ {X Y Z : Finset V}, X.Nonempty → Y.Nonempty → Z.Nonempty →
      Disjoint X Y → Disjoint Y Z → Disjoint Z X → X ∪ Y ∪ Z = Finset.univ →
      (∀ x ∈ X, ∀ z ∈ Z, ¬ D.adj x z) → (∀ z ∈ Z, ∀ y ∈ Y, ¬ D.adj z y) →
      (∀ x ∈ X, ((DATG.Core.MeasuredStability.outNbhd D x ∩ Y).card : ℝ) = (1 / 2 : ℝ) * (Y.card : ℝ)) →
      (∀ y ∈ Y, ((DATG.Core.MeasuredStability.inNbhd D y ∩ X).card : ℝ) = (1 / 2 : ℝ) * (X.card : ℝ)) →
      (∀ y ∈ Y, ((DATG.Core.MeasuredStability.outNbhd D y ∩ Z).card : ℝ) = (1 / 2 : ℝ) * (Z.card : ℝ)) →
      (∀ z ∈ Z, ((DATG.Core.MeasuredStability.inNbhd D z ∩ Y).card : ℝ) = (1 / 2 : ℝ) * (Y.card : ℝ)) →
      (∀ z ∈ Z, ((DATG.Core.MeasuredStability.outNbhd D z ∩ X).card : ℝ) = (1 / 2 : ℝ) * (X.card : ℝ)) →
      (∀ x ∈ X, ((DATG.Core.MeasuredStability.inNbhd D x ∩ Z).card : ℝ) = (1 / 2 : ℝ) * (Z.card : ℝ)) →
      (∀ y ∈ Y, ((DATG.Core.MeasuredStability.outNbhd D y ∩ X).card : ℝ) = (1 / 4 : ℝ) * (X.card : ℝ)) →
      (∀ x ∈ X, ((DATG.Core.MeasuredStability.inNbhd D x ∩ Y).card : ℝ) = (1 / 4 : ℝ) * (Y.card : ℝ)) →
      DATG.Targets.CH.DenseBridgeRigidity.avgBlockAlpha D X < 3 / 4 ∧
      DATG.Targets.CH.DenseBridgeRigidity.avgBlockAlpha D Y < 3 / 4 ∧
      DATG.Targets.CH.DenseBridgeRigidity.avgBlockAlpha D X ≠ 1 ∧
      DATG.Targets.CH.DenseBridgeRigidity.avgBlockAlpha D Y ≠ 1 ∧
      (∀ dX : ℕ, DATG.Targets.CH.DenseBridgeRigidity.IsBlockInternalRegular D X dX →
        (1 + 3 * (dX : ℝ)) / (X.card : ℝ) < 3 / 5 ∧ (1 + 3 * (dX : ℝ)) / (X.card : ℝ) ≠ 1) ∧
      (∀ dY : ℕ, DATG.Targets.CH.DenseBridgeRigidity.IsBlockInternalRegular D Y dY →
        (1 + 3 * (dY : ℝ)) / (Y.card : ℝ) < 3 / 5 ∧ (1 + 3 * (dY : ℝ)) / (Y.card : ℝ) ≠ 1)) ∧
  -- (24) Target CH.DenseBridgeRigidity: Exact Rational Verification of Corrected Bridge Matrix
  (let Mstar : Matrix (Fin 3) (Fin 3) ℝ :=
      DATG.Targets.CH.DenseBridgeRigidity.bridgeQuotientMat 1 1 (1 / 4) (1 / 2) (1 / 2) (1 / 2) (1 / 4)
    let ℓ_printed : Fin 3 → ℝ := ![71 / 107, 24 / 107, 19 / 107]
    let ℓ : Fin 3 → ℝ := ![68 / 107, 26 / 107, 20 / 107]
    let m : Fin 3 → ℝ := ![459 / 745, 221 / 745, 65 / 745]
    (Mstar *ᵥ ℓ_printed = ![1, 423 / 428, 445 / 428]) ∧
    (∀ i : Fin 3, 0 < ℓ i) ∧
    (Mstar *ᵥ ℓ = fun _ => 1) ∧
    (∑ i : Fin 3, ℓ i = 114 / 107) ∧
    (∀ i : Fin 3, 0 < m i) ∧
    (∑ i : Fin 3, m i = 1) ∧
    ((Mstar * Matrix.diagonal ℓ)ᵀ *ᵥ m = m) ∧
    (m ⬝ᵥ (Mstar *ᵥ m) = 555116 / 555025 ∧ (1 : ℝ) < m ⬝ᵥ (Mstar *ᵥ m)) ∧
    (DATG.Targets.CH.DenseBridgeRigidity.quotientU1 Mstar ℓ m = 6853 / 159430 ∧
      0 < DATG.Targets.CH.DenseBridgeRigidity.quotientU1 Mstar ℓ m) ∧
    (DATG.Targets.CH.DenseBridgeRigidity.quotientU2 Mstar ℓ m = 134071 / 4440200 ∧
      0 < DATG.Targets.CH.DenseBridgeRigidity.quotientU2 Mstar ℓ m) ∧
    (DATG.Targets.CH.DenseBridgeRigidity.quotientER2 Mstar ℓ m = 134799 / 4440200) ∧
    (DATG.Targets.CH.DenseBridgeRigidity.quotientU2 Mstar ℓ m =
      1 - m ⬝ᵥ (Mstar *ᵥ m) + DATG.Targets.CH.DenseBridgeRigidity.quotientER2 Mstar ℓ m) ∧
    (DATG.Targets.CH.DenseBridgeRigidity.quotientU1 Mstar ℓ m ≠
      DATG.Targets.CH.DenseBridgeRigidity.quotientU2 Mstar ℓ m)) ∧
  -- (25) Target ES.BoundedTreewidth: Full 9-Part ES-QK on All Partial 3-Trees (Digons Allowed!)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V),
      D.IsSinkFree →
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 3 →
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      (∃ col : V → Fin 2, D.asym.IsAcyclicColoring 2 col) ∧
      D.asym.HasFracAcyclicCover 2 ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov D).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v)) ∧
  -- (26) Target ES.BoundedTreewidth: Strengthened tw ≤ 2 ES-QK (γ_cov ≥ 2 / 3, Digons Allowed!)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V),
      D.IsSinkFree →
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 2 →
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      D.asym.HasFracAcyclicCover (3 / 2 : ℝ) ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (2 / 3 : ℝ) ∧
      (2 / 3 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (2 / 3 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov D).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v)) ∧
  -- (27) Target ES.BoundedTreewidth: Unconditional tw ≤ 4 ES-QK (γ_cov ≥ 3 / 7, v_QK ≤ 4 / 7)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V),
      D.IsSinkFree →
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 4 →
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG D)
      D.asym.HasFracAcyclicCover (7 / 3 : ℝ) ∧
      (DATG.Core.Bridges.hrToCov D).HasCovGe (3 / 7 : ℝ) ∧
      (3 / 7 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov ∧
      (3 / 7 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG D) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ (4 / 7 : ℝ) ∧
      7 * (DATG.Core.Bridges.hrToCov D).q2 ≤ 4 * Fintype.card V ∧
      (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 7 * K.card ≤ 4 * Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (4 / 7 : ℝ) * ∑ v : V, w v)) ∧
  -- (28) Target ES.BoundedTreewidth: Sharpness Witness T₈ (Oriented 4-Tree Not 2-Dicolorable)
  (DATG.Targets.ES.BoundedTreewidth.T8.IsOriented ∧
    DATG.Targets.ES.BoundedTreewidth.T8.IsSinkFree ∧
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      DATG.Targets.ES.BoundedTreewidth.T8.adj p.1 p.2)).card = 22 ∧
    DATG.Core.DirectedTreewidth.IsKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying DATG.Targets.ES.BoundedTreewidth.T8) 4 ∧
    DATG.Core.DirectedTreewidth.IsPartialKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying DATG.Targets.ES.BoundedTreewidth.T8) 4 ∧
    ∀ col : Fin 8 → Fin 2, ¬ DATG.Targets.ES.BoundedTreewidth.T8.IsAcyclicColoring 2 col) ∧
  -- (29) Target ES.ObligationPruning: All-d Dynamic Obligation-Priced Minimum-QK Pruning
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V) {d : ℕ},
      2 ≤ d → D.IsSinkFree → (∀ v : V, D.inDeg v ≤ d) →
      ∀ {Q : Finset V}, D.IsQuasiKernel 2 Q →
      (∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card) →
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
             d * E + (d - 1) * τ + σ + u' + (d - 2) * (s' + b'_1) + (d - 1) * a'_X ≤ (d - 1) * y))) ∧
  -- (30) Target ES.ObligationPruning: Unconditional Δ⁻ ≤ 6 ∧ Δ⁻_asym ≤ 5 ⇒ 2q₂ ≤ |V| (Digons Allowed!)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) →
      (∀ v : V, ((DATG.Targets.ES.AsymmetricIndegreeEight.asymCov D).inN {v}).card ≤ 5) →
      2 * D.q2 ≤ Fintype.card V) ∧
  -- (31) Target ES.ObligationPruning: Δ⁻ ≤ 8 ∧ Δ⁻_asym ≤ 5 ∧ NoAsymC3Five ⇒ 2q₂ ≤ |V|
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 8) →
      (∀ v : V, ((DATG.Targets.ES.AsymmetricIndegreeEight.asymCov D).inN {v}).card ≤ 5) →
      DATG.Targets.ES.AsymmetricIndegreeEight.NoAsymC3Five D →
      2 * D.q2 ≤ Fintype.card V) ∧
  -- (32) Target ES.ObligationPruning: Δ⁻ ≤ 9 ∧ Δ⁻_asym ≤ 5 ∧ NoAsymC3Five ∧ NoAsymC4Five ⇒ 2q₂ ≤ |V|
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 9) →
      (∀ v : V, ((DATG.Targets.ES.AsymmetricIndegreeEight.asymCov D).inN {v}).card ≤ 5) →
      DATG.Targets.ES.AsymmetricIndegreeEight.NoAsymC3Five D →
      DATG.Targets.ES.AsymmetricIndegreeEight.NoAsymC4Five D →
      2 * D.q2 ≤ Fintype.card V) ∧
  -- (33) Target ES.ObligationPruning: Unconditional Δ⁻ ≤ 6 ⇒ 346 q₂ ≤ 205 |V| (Digons Allowed!)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) →
      346 * D.q2 ≤ 205 * Fintype.card V) ∧
  -- (34) Target ES.BrooksAndPlanar: All-d Brooks Even-Color Pairing v_QK ≤ 1 - kappaBrooks (d - 1)
  (∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      (D : DATG.Core.DPCG.SimpleDigraph V) [DecidableRel D.adj]
      [Fintype (DATG.Core.DPCG.QKSet D 2)] [Nonempty (DATG.Core.DPCG.QKSet D 2)]
      {d : ℕ}, 4 ≤ d → D.IsSinkFree → (∀ v : V, (D.inN v).card ≤ d) →
      DATG.Core.DPCG.vQK D 2 ≤ 1 - DATG.Targets.ES.BrooksAndPlanar.kappaBrooks (d - 1)) ∧
  -- (35) Target ES.BrooksAndPlanar: Unconditional Δ⁻ ≤ 5 ⇒ v_QK ≤ 5 / 7
  (∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      (D : DATG.Core.DPCG.SimpleDigraph V) [DecidableRel D.adj]
      [Fintype (DATG.Core.DPCG.QKSet D 2)] [Nonempty (DATG.Core.DPCG.QKSet D 2)],
      D.IsSinkFree → (∀ v : V, (D.inN v).card ≤ 5) →
      DATG.Core.DPCG.vQK D 2 ≤ 5 / 7 ∧ (5 / 7 : ℝ) < 229 / 315) ∧
  -- (36) Target ES.BrooksAndPlanar: Unconditional Δ⁻ ≤ 6 ⇒ v_QK ≤ 241 / 315
  (∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      (D : DATG.Core.DPCG.SimpleDigraph V) [DecidableRel D.adj]
      [Fintype (DATG.Core.DPCG.QKSet D 2)] [Nonempty (DATG.Core.DPCG.QKSet D 2)],
      D.IsSinkFree → (∀ v : V, (D.inN v).card ≤ 6) →
      DATG.Core.DPCG.vQK D 2 ≤ 241 / 315 ∧ (241 / 315 : ℝ) < 1075 / 1386) ∧
  -- (37) Target ES.BrooksAndPlanar: Δ⁻ ≤ 4 & (Δ⁺ ≤ 2 ∨ MAD < 5) ⇒ v_QK ≤ 3 / 5 < 19 / 30
  (∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      (D : DATG.Core.DPCG.SimpleDigraph V) [DecidableRel D.adj]
      [Fintype (DATG.Core.DPCG.QKSet D 2)] [Nonempty (DATG.Core.DPCG.QKSet D 2)],
      D.IsSinkFree → (∀ v : V, (D.inN v).card ≤ 4) →
      ((∀ v : V, (D.outN v).card ≤ 2) ∨
        DATG.Targets.ES.BrooksAndPlanar.HasMADLt (DATG.Core.Bridges.dpcgToHR D) 5) →
      DATG.Core.DPCG.vQK D 2 ≤ 3 / 5 ∧ (3 / 5 : ℝ) < 19 / 30) ∧
  -- (38) Target ES.BrooksAndPlanar: Zero-4CT Planar Arbitrary-Digons ES-QK (γ ≥ 2/5, v_QK ≤ 3/5)
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart),
      M.IsPlanarMap → M.IsSimpleMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      G.HasCovGe (2 / 5 : ℝ) ∧
      (2 / 5 : ℝ) ≤ G.gammaCov ∧
      G.HasHalfCovGe (13 / 40 : ℝ) ∧
      (13 / 40 : ℝ) ≤ G.gammaHalfCov ∧
      (G.SinkFree → 5 * G.q2 ≤ 3 * Fintype.card M.Vertex) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (DATG.Core.Bridges.covToDPCG G).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)],
        G.SinkFree → DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG G) 2 ≤ 3 / 5)) ∧
  -- (39) Target ES.BrooksAndPlanar: Zero-4CT Triangle-Free Planar Arbitrary-Digons ES-QK (Half-Bound!)
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart),
      M.IsPlanarMap →
      (∀ u v w : M.Vertex,
        M.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj v w → ¬ M.toSimpleGraph.Adj u w) →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      G.HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ G.gammaCov ∧
      G.HasHalfCovGe (3 / 8 : ℝ) ∧
      (3 / 8 : ℝ) ≤ G.gammaHalfCov ∧
      (G.SinkFree → 2 * G.q2 ≤ Fintype.card M.Vertex) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (DATG.Core.Bridges.covToDPCG G).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)],
        G.SinkFree → DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG G) 2 ≤ 1 / 2)) ∧
  -- (40) Target ES.BrooksAndPlanar: Sink-Free Bipartite Lex Amplification ES-QK Half-Bound
  (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {α : ι → Type v} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
      (B : DATG.Core.Coverage.Digraph ι), B.SinkFree →
      ∀ (col : ι → Fin 2), (∀ i j : ι, B.adj i j → col i ≠ col j) →
      ∀ (H : ∀ i, DATG.Core.Coverage.Digraph (α i)),
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
        (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          Finset.univ.inf' Finset.univ_nonempty
            (fun i => DATG.Targets.ES.BrooksAndPlanar.gammaIndAffineCov (H i) lam) ∧
        (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          Finset.univ.inf' Finset.univ_nonempty
            (fun i => DATG.Targets.ES.BrooksAndPlanar.gammaIndAffineCov (H i) lam) ≤
          (B.lex H).gammaAffineCov lam) ∧
      (∀ [Nonempty (Σ i, α i)] [DecidableRel (DATG.Core.Bridges.covToDPCG (B.lex H)).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG (B.lex H)) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG (B.lex H)) 2)],
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG (B.lex H)) 2 ≤ 1 / 2) ∧
      2 * (B.lex H).q2 ≤ Fintype.card (Σ i, α i)) ∧
  -- (41) Target NL.HereditaryAndC4Free: Zero-4CT Constructive 4-Degenerate Planar 4-Coloring
  (∀ {D : Type u} [Fintype D] [DecidableEq D] {M : DATG.Core.PlanarDuality.CombMap D},
      M.IsPlanarMap → M.IsSimpleMap →
      (∀ S : Finset M.Vertex, S.Nonempty →
        ∃ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card ≤ 4) →
      ∃ c : M.Vertex → Fin 4, ∀ d : D, c (M.vertOf d) ≠ c (M.vertOf (M.α d))) ∧
  -- (42) Target NL.HereditaryAndC4Free: C₄-Free Simple Planar Orientations vecChiF ≤ 84 / 37
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.OrientedCombMap D) [Nonempty M.Vertex],
      M.IsPlanarMap → ∀ (hS : M.IsSimpleMap),
      DATG.Targets.NL.HereditaryAndC4Free.IsC4FreeMap M.toCombMap →
      DATG.Core.DirectedTreewidth.HasRandomDAG (M.toDigraph hS) (37 / 84) ∧
      (M.toDigraph hS).HasFracAcyclicCover (84 / 37)) ∧
  -- (43) Target NL.HereditaryAndC4Free: Diamond-Free No-Directed-C₄ Planar vecChiF ≤ 30 / 13
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.OrientedCombMap D) [Nonempty M.Vertex],
      M.IsPlanarMap → ∀ (hS : M.IsSimpleMap),
      DATG.Targets.NL.HereditaryAndC4Free.IsDiamondFreeMap M.toCombMap →
      (∀ u₁ u₂ u₃ u₄ : M.Vertex,
        (M.toDigraph hS).adj u₁ u₂ → (M.toDigraph hS).adj u₂ u₃ →
        (M.toDigraph hS).adj u₃ u₄ → (M.toDigraph hS).adj u₄ u₁ → False) →
      DATG.Core.DirectedTreewidth.HasRandomDAG (M.toDigraph hS) (13 / 30) ∧
      (M.toDigraph hS).HasFracAcyclicCover (30 / 13)) ∧
  -- (44) Target NL.HereditaryAndC4Free: Borodin 60-Palette Δ ≤ 5 ⇒ vecChiF ≤ 12 / 5
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V), D.IsOriented →
      ∀ (c : V → Fin 5), (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      (∀ v : V, D.totDeg v ≤ 5) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (5 / 12) ∧ D.HasFracAcyclicCover (12 / 5)) ∧
  -- (45) Target NL.HereditaryAndC4Free: Planar Max Induced DAG ≥ (2n + 1) / 5
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.OrientedCombMap D),
      M.IsPlanarMap → ∀ (hS : M.IsSimpleMap), 3 ≤ Fintype.card M.Vertex →
      ∀ (c : M.Vertex → Fin 5),
      (∀ u v : M.Vertex, (M.toDigraph hS).adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, (M.toDigraph hS).IsAcyclic
        (Finset.univ.filter fun v : M.Vertex => c v = i ∨ c v = j)) →
      ∃ A : Finset M.Vertex, (M.toDigraph hS).IsAcyclic A ∧
        2 * Fintype.card M.Vertex + 1 ≤ 5 * A.card) ∧
  -- (46) Target NL.HereditaryAndC4Free: Continuous MAD < 36 / 7 Bound (< 5 / 2)
  (∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      {D : DATG.Core.HoleRotation.Digraph V}, D.IsOriented →
      ∀ (c : V → Fin 5),
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter (fun v : V => c v = i ∨ c v = j))) →
      ∀ {d : ℝ}, d < 36 / 7 →
      (∀ S : Finset V,
        (∑ u ∈ S, ∑ v ∈ S, if (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v then (1 : ℝ) else 0) ≤
          d * (S.card : ℝ)) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D ((120 - 7 * d) / 210) ∧
      D.HasFracAcyclicCover (210 / (120 - 7 * d)) ∧
      (210 / (120 - 7 * d) < 5 / 2)) ∧
  -- (47) Target NL.HereditaryAndC4Free: Diamond-Free Simple Planar (With Dir-C₄s) vecChiF ≤ 175 / 72
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.OrientedCombMap D) [Nonempty M.Vertex],
      M.IsPlanarMap → ∀ (hS : M.IsSimpleMap),
      DATG.Targets.NL.HereditaryAndC4Free.IsDiamondFreeMap M.toCombMap →
      ∀ (c : M.Vertex → Fin 5),
      (∀ i j : Fin 5, (M.toDigraph hS).IsAcyclic
        (Finset.univ.filter fun v : M.Vertex => c v = i ∨ c v = j)) →
      DATG.Core.DirectedTreewidth.HasRandomDAG (M.toDigraph hS) (72 / 175) ∧
      (M.toDigraph hS).HasFracAcyclicCover (175 / 72)) ∧
  -- (48) Target NL.HereditaryAndC4Free: All Order-≤ 13 Simple Planar Orientations vecChiF ≤ 455 / 183
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.OrientedCombMap D) [Nonempty M.Vertex],
      M.IsPlanarMap → ∀ (hS : M.IsSimpleMap), Fintype.card M.Vertex ≤ 13 →
      ∀ (c : M.Vertex → Fin 5),
      (∀ i j : Fin 5, (M.toDigraph hS).IsAcyclic
        (Finset.univ.filter fun v : M.Vertex => c v = i ∨ c v = j)) →
      DATG.Core.DirectedTreewidth.HasRandomDAG (M.toDigraph hS) (183 / 455) ∧
      (M.toDigraph hS).HasFracAcyclicCover (455 / 183)) ∧
  -- (49) Target NL.HereditaryAndC4Free: C₄-Free Planar Vertex-Disjoint Dir-C₃ vecChi ≤ 2
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.OrientedCombMap D),
      M.IsPlanarMap → ∀ (hS : M.IsSimpleMap),
      DATG.Targets.NL.HereditaryAndC4Free.IsC4FreeMap M.toCombMap →
      DATG.Targets.NL.HereditaryAndC4Free.HasVertexDisjointDirC3 (M.toDigraph hS) →
      ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
  -- (50) Target NL.HereditaryAndC4Free: C₄-Free Planar Vertex-Disjoint Dir-C₃ Digons-Allowed ES-QK
  (∀ {V : Type u} {D : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype D] [DecidableEq D]
      (H : DATG.Core.HoleRotation.Digraph V), H.IsSinkFree →
      ∀ (M : DATG.Core.PlanarDuality.OrientedCombMap D), M.IsPlanarMap → ∀ (hS : M.IsSimpleMap),
      DATG.Targets.NL.HereditaryAndC4Free.IsC4FreeMap M.toCombMap →
      DATG.Targets.NL.HereditaryAndC4Free.HasVertexDisjointDirC3 (M.toDigraph hS) →
      ∀ (e : V ≃ M.Vertex),
      (∀ u v : V, H.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v)) →
      have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG H) 2) :=
        DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG H)
      H.asym.HasFracAcyclicCover 2 ∧
      (DATG.Core.Bridges.hrToCov H).HasCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov H).gammaCov ∧
      (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG H) 2 ∧
      DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG H) 2 ≤ (1 / 2 : ℝ) ∧
      2 * (DATG.Core.Bridges.hrToCov H).q2 ≤ Fintype.card V ∧
      (∃ K : Finset V, H.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ K : Finset V, H.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v)) ∧
  -- (51) Target Tuza.BoundedTreewidth: Partial 2-Tree Arbitrary-Digon C₃-TU & Exact Minimax τ = ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 2 →
      DATG.Core.TotalUnimodularity.IsTotallyUnimodular
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.c3Matrix D) ∧
      (∀ c : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → ℕ,
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3W D c : ℝ) =
          DATG.Core.TotalUnimodularity.tauStar
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.c3Matrix D) c (fun _ => 1) ∧
        DATG.Core.TotalUnimodularity.tauStar
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.c3Matrix D) c (fun _ => 1) =
          DATG.Core.TotalUnimodularity.nuStar
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.c3Matrix D) c (fun _ => 1) ∧
        DATG.Core.TotalUnimodularity.nuStar
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.c3Matrix D) c (fun _ => 1) =
          (DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3W D c : ℝ) ∧
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3W D c =
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3W D c) ∧
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D =
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (52) Target Tuza.BoundedTreewidth: Partial 3-Tree Undirected K₃-Tuza τ ≤ 2ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      DATG.Core.DirectedTreewidth.IsPartialKTree G 3 →
      DATG.Targets.Tuza.BoundedTreewidth.tauUndir G ≤
        2 * DATG.Targets.Tuza.BoundedTreewidth.nuUndir G) ∧
  -- (53) Target Tuza.BoundedTreewidth: Partial 3-Tree Oriented C₃-Tuza 2τ ≤ 3ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 3 →
      2 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        3 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (54) Target Tuza.BoundedTreewidth: Sharp Extremal Oriented 3-Tree Witness D₇ (τ = 4, ν = 3)
  (DATG.Targets.Tuza.BoundedTreewidth.D7.IsOriented ∧
    (Finset.univ.filter (fun p : Fin 7 × Fin 7 =>
      DATG.Targets.Tuza.BoundedTreewidth.D7.adj p.1 p.2)).card = 15 ∧
    DATG.Core.DirectedTreewidth.IsKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying DATG.Targets.Tuza.BoundedTreewidth.D7) 3 ∧
    DATG.Core.DirectedTreewidth.IsPartialKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying DATG.Targets.Tuza.BoundedTreewidth.D7) 3 ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
      DATG.Targets.Tuza.BoundedTreewidth.D7) = 7 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 DATG.Targets.Tuza.BoundedTreewidth.D7 = 4 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 DATG.Targets.Tuza.BoundedTreewidth.D7 = 3) ∧
  -- (55) Target Tuza.BoundedTreewidth: Sharp Extremal 1-Digon 3-Tree Witness D₅ (τ = 3, ν = 2)
  ((DATG.Targets.Tuza.BoundedTreewidth.D5.adj 0 1 ∧
      DATG.Targets.Tuza.BoundedTreewidth.D5.adj 1 0) ∧
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 =>
      DATG.Targets.Tuza.BoundedTreewidth.D5.adj p.1 p.2)).card = 10 ∧
    DATG.Core.DirectedTreewidth.IsKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying DATG.Targets.Tuza.BoundedTreewidth.D5) 3 ∧
    DATG.Core.DirectedTreewidth.IsPartialKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying DATG.Targets.Tuza.BoundedTreewidth.D5) 3 ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
      DATG.Targets.Tuza.BoundedTreewidth.D5) = 5 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 DATG.Targets.Tuza.BoundedTreewidth.D5 = 3 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 DATG.Targets.Tuza.BoundedTreewidth.D5 = 2) ∧
  -- (56) Target Tuza.MultLeThree: Universal Bipartite Triangle–Arc Incidence Girth ≥ 8
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      {k : ℕ} (hk3 : 3 ≤ k), k < 8 →
      ∀ (f : Fin k → DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D ⊕
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D),
      Function.Injective f →
      (∀ i : Fin k, (DATG.Targets.Tuza.MultLeThree.triArcIncGraph D).Adj (f i)
        (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
      False) ∧
  -- (57) Target Tuza.MultLeThree: Odd-Multiplicity Eulerian Boundary Parity (|B_odd| ≠ 1, 2)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (S : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      (DATG.Targets.Tuza.MultLeThree.oddBoundary D S).card ≠ 1 ∧
      (D.IsOriented → (DATG.Targets.Tuza.MultLeThree.oddBoundary D S).card ≠ 2)) ∧
  -- (58) Target Tuza.MultLeThree: Conflict C₅ Across 5 Shared Arcs Forces I(5, 2)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented →
      ∀ (T : Fin 5 → DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)
        (e : Fin 5 → DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D),
      Function.Injective T → Function.Injective e →
      (∀ i : Fin 5, DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc D (T i) (e i)) →
      (∀ i : Fin 5, DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc D (T i) (e (i + 1))) →
      ∃ v : Fin 5 → V, Function.Injective v ∧
        ∀ i : Fin 5, D.adj (v i) (v (i + 1)) ∧ D.adj (v (i + 2)) (v i)) ∧
  -- (59) Target Tuza.MultLeThree: K₄-Free MultLeTwo Oriented 7τ ≤ 10ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → DATG.Targets.Tuza.OrientedTuzaThreeHalves.MultLeTwo D →
      (DATG.Targets.Tuza.MultLeThree.underlyingGraph D).CliqueFree 4 →
      7 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        10 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (60) Target Tuza.MultLeThree: Unconditional MultLeThree 5τ ≤ 11ν (Digons Allowed!)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      DATG.Targets.Tuza.MultLeThree.MultLeThree D →
      5 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        11 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (61) Target Tuza.MultLeThree: K₄-Free MultLeThree Oriented 7τ ≤ 15ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → DATG.Targets.Tuza.MultLeThree.MultLeThree D →
      (DATG.Targets.Tuza.MultLeThree.underlyingGraph D).CliqueFree 4 →
      7 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        15 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (62) Target Tuza.MultLeThree: ExactThreeReg Tutte 8-Cage Moore Bound & Half-Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      DATG.Targets.Tuza.MultLeThree.ExactThreeReg D →
      Nonempty (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D) →
      15 ≤ Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D) ∧
      2 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)) ∧
  -- (63) Target Tuza.ActiveExchangeAndMultiplicityGap: General (a, b) 1-Column Hereditary Gluing
  (∀ {Col : Type u} [DecidableEq Col] {a b : ℕ}, 0 < a → a ≤ b →
      ∀ {H₁ H₂ : Finset (Finset Col)},
      (∀ r ∈ H₁, r.Nonempty) → (∀ r ∈ H₂, r.Nonempty) →
      (H₁.biUnion id ∩ H₂.biUnion id).card ≤ 1 →
      (∀ H' ⊆ H₁, a * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setTau H' ≤
        b * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setNu H') →
      (∀ H' ⊆ H₂, a * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setTau H' ≤
        b * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setNu H') →
      (∀ H ⊆ H₁ ∪ H₂, a * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setTau H ≤
        b * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setNu H) ∧
      (∀ H ⊆ H₁ ∪ H₂, ∀ c : Col → ℕ, (∀ e, c e ≤ 1) →
        a * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setTauBin H c ≤
          b * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setNuBin H c)) ∧
  -- (64) Target Tuza.ActiveExchangeAndMultiplicityGap: Width-Free Active-Packing Exchange Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking D F M →
      M.card = DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F →
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card +
        3 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card +
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.singleCompCenters D F M).card / 2) ∧
  -- (65) Target Tuza.ActiveExchangeAndMultiplicityGap: Entirely Active Packing ⇒ 2τ ≤ 3ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D Finset.univ M 3 →
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D Finset.univ M = ∅ →
      2 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        3 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (66) Target Tuza.ActiveExchangeAndMultiplicityGap: Entirely Active + I(5,2)-Free ⇒ τ = ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D Finset.univ M 3 →
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D Finset.univ M = ∅ →
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.I52Free D ∨
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.singleCompCenters
          D Finset.univ M).card ≤ 1) →
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D =
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (67) Target Tuza.ActiveExchangeAndMultiplicityGap: Uniform Multiplicity-Cap Gap Below 2 (All d ≥ 2)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V} {d : ℕ},
      2 ≤ d →
      (∀ e : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D,
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.trisContaining D e).card ≤ d) →
      let K := 3 * d * (3 * d - 1)
      let L := ((2 * d - 3) * K + 3) / 2
      let Q := (K / 3) * Nat.choose (3 * d + L) (3 * d)
      Q * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        (2 * Q - 1) * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (68) Target Tuza.ActiveExchangeAndMultiplicityGap: Explicit Sharp Oriented Mult-≤ 3 Uniform Gap
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      (∀ e : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D,
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.trisContaining D e).card ≤ 3) →
      284012277780 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        568024555559 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (69) Target Tuza.WidthThreeFourThirdsCert: Pure-Kernel 64-Orientation K₄ Sort Verification
  (DATG.Targets.Tuza.WidthThreeFourThirdsCert.allLt 64
      DATG.Targets.Tuza.WidthThreeFourThirdsCert.checkK4Orientation = true) ∧
  -- (70) Target Tuza.WidthThreeFourThirdsCert: Pure-Kernel 4-Sort Oriented Contraction Verification
  (∀ i, i < 757 →
      DATG.Targets.Tuza.WidthThreeFourThirdsCert.orientCert.checkContractRow i = true) ∧
  -- (71) Target Tuza.WidthThreeFourThirdsCert: Pure-Kernel 2-Sort Link-C₃-Free Contraction Verification
  (∀ i, i < 493 →
      DATG.Targets.Tuza.WidthThreeFourThirdsCert.link2Cert.checkContractRow i = true) ∧
  -- (72) Target Tuza.WidthThreeFourThirds (Study #126 Headline): Sharp Hereditary 3τ ≤ 4ν on Oriented Partial 3-Trees
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 3 →
      ∀ F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
      3 * DATG.Targets.Tuza.WidthThreeFourThirds.tauSel D F ≤
        4 * DATG.Targets.Tuza.WidthThreeFourThirds.nuSel D F) ∧
  -- (73) Target Tuza.WidthThreeFourThirds (Study #126 Headline): Sharp 3τ ≤ 4ν on Oriented Partial 3-Trees
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) 3 →
      3 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        4 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (74) Target Tuza.WidthThreeFourThirds: Wheel Odd-Link-Cycle Obstruction Lower Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      {ℱ : Finset (Finset V)} {v : V} {j : ℕ}, 1 ≤ j →
      ∀ (cyc : Fin (2 * j + 1) → V), Function.Injective cyc →
      (∀ i : Fin (2 * j + 1),
        (DATG.Targets.Tuza.WidthThreeFourThirds.triLink ℱ v).Adj (cyc i) (cyc (i + 1))) →
      let ℋ : Finset (Finset V) := Finset.univ.image fun i : Fin (2 * j + 1) =>
        ({v, cyc i, cyc (i + 1)} : Finset V)
      ℋ ⊆ ℱ ∧
      DATG.Targets.Tuza.WidthThreeFourThirds.nuTri ℋ = j ∧
      DATG.Targets.Tuza.WidthThreeFourThirds.tauTri ℋ = j + 1 ∧
      DATG.Targets.Tuza.WidthThreeFourThirds.HasIncidenceCycle ℋ (2 * j + 1)) ∧
  -- (75) Target Tuza.WidthThreeFourThirds (Theorem 2.1): Complete Partial 3-Tree Hereditary 2τ ≤ 3ν TFAE
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      DATG.Core.DirectedTreewidth.IsPartialKTree G 3 →
      ∀ {ℱ : Finset (Finset V)},
      (∀ T ∈ ℱ, DATG.Targets.Tuza.WidthThreeFourThirds.Is3Clique G T) →
      List.TFAE [
        (∀ ℋ ⊆ ℱ, 2 * DATG.Targets.Tuza.WidthThreeFourThirds.tauTri ℋ ≤
          3 * DATG.Targets.Tuza.WidthThreeFourThirds.nuTri ℋ),
        (∀ v : V, (DATG.Targets.Tuza.WidthThreeFourThirds.triLink ℱ v).CliqueFree 3),
        (¬ DATG.Targets.Tuza.WidthThreeFourThirds.HasIncidenceCycle ℱ 3)
      ]) ∧
  -- (76) Target Tuza.WidthThreeFourThirds: Hereditary 3τ ≤ 4ν Excludes Incidence 6- and 10-Cycles
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)},
      DATG.Targets.Tuza.WidthThreeFourThirds.IsTriFamily ℱ →
      (∀ ℋ ⊆ ℱ, 3 * DATG.Targets.Tuza.WidthThreeFourThirds.tauTri ℋ ≤
        4 * DATG.Targets.Tuza.WidthThreeFourThirds.nuTri ℋ) →
      ¬ DATG.Targets.Tuza.WidthThreeFourThirds.HasIncidenceCycle ℱ 3 ∧
      ¬ DATG.Targets.Tuza.WidthThreeFourThirds.HasIncidenceCycle ℱ 5)

/-- **Bundle 13 (`datg_bundle_profile_schur_tuza_frontier`)**: DATG v3.9 Carbons #1–#4 & Study #126
Frontier Suite — Core Engines #41–#42 (`ProfileAutomaton` & `InhomogeneousSchur`) + all 11 new
Target modules across `CH`, `ES`, `NL`, and `Tuza` (76 flagship theorems). -/
theorem datg_bundle_profile_schur_tuza_frontier :
    ProfileSchurTuzaFrontierSpec.{u, v, w} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ W₁ W₂ W_F _ _ _ r₁ r₂ heq q
    exact DATG.Core.ProfileAutomaton.orbitGluing_iff r₁ r₂ heq q
  · intro SortId A I htd haut s t
    exact A.boolJoinTree_realizes_topDownInvariant I htd haut t
  · intro SortId A lo hi 𝒢 hstep hjoin
    exact A.isClosedTropicalFamily_of_clamped lo hi 𝒢 hstep hjoin
  · intro SortId A 𝒢 hclosed B hroot s t
    exact A.tropical_oneFacet_root_soundness hclosed hroot t
  · intro SortId A s p₀ hidem Φ hclosed
    exact A.no_scalar_potential_of_joinIdempotent hidem Φ hclosed
  · intro V _ _ D hOr h3
    exact DATG.Core.ProfileAutomaton.partialThreeTree_isAcyclicColoring_two hOr h3
  · intro V _ _ D hOr h2
    exact DATG.Core.ProfileAutomaton.partialTwoTree_hasFracAcyclicCover_three_halves hOr h2
  · intro V _ _ P π g S hStat hInv hS
    exact DATG.Core.InhomogeneousSchur.schurReward_add_coboundary_conservation g hStat hInv hS
  · intro V _ _ _ D q hq x π hs hload hπ_pos hπ_sum S hInvP
    exact DATG.Core.InhomogeneousSchur.secondMarkov_schurReward_conjugacy
      hq hs hload hπ_pos hπ_sum S hInvP
  · intro V _ _ P g K S hKS hSc hKc
    exact DATG.Core.InhomogeneousSchur.schurReward_tower P g hKS hSc hKc
  · intro V _ _ P hIrr hP1 g S A B hSne hdisj hcov hno
    exact DATG.Core.InhomogeneousSchur.schurReward_separator_decomp_of_irreducible
      hIrr hP1 g hSne hdisj hcov hno
  · intro V _ _ P hIrr hP1 π hπ_pos hStat g S hSne s₀
    exact DATG.Core.InhomogeneousSchur.exists_kac_poisson_potential
      hIrr hP1 hπ_pos hStat g hSne s₀
  · intro V _ _ P hIrr hP1 π hπ_pos hStat g S hSne
    exact DATG.Core.InhomogeneousSchur.dotProduct_nonneg_iff_exists_coboundary_nonneg
      hIrr hP1 hπ_pos hStat g hSne
  · intro V G q hq hQ u z huz hzu
    exact DATG.Targets.CH.SecondSubdiagonalAndSchur.qFree_transferGraph_iff_dist_gt_q hq hQ huz hzu
  · intro V _ _ G q hq hQ hcard w hw δ M hdeg hfail hmin
    exact DATG.Targets.CH.SecondSubdiagonalAndSchur.minimal_counterexample_diam_le_q
      hq hQ hcard hw hdeg hfail hmin
  · intro V _ _ G q hq hQ w hw δ hδ_pos hδ_le hdeg htrapFree
    exact DATG.Targets.CH.SecondSubdiagonalAndSchur.realWeighted_secondSubdiagonal_trapFree_order
      G hq hQ hw hδ_pos hδ_le hdeg htrapFree
  · intro V _ _ G q hq hodd hQ w hw δ hδ_pos hδ_le hdeg htrapFree
    exact DATG.Targets.CH.SecondSubdiagonalAndSchur.realWeighted_secondSubdiagonal_trapFree_order_oddQ
      G hq hodd hQ hw hδ_pos hδ_le hdeg htrapFree
  · intro V _ _ D hQ V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ hB
    exact DATG.Targets.CH.SecondSubdiagonalAndSchur.unidirThreeBlock_weightedCH_three hQ hB
  · intro V _ _ D hQ hSC V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ hB hd₀₁ hd₁₂ hd₂₀ x π hx hload hπ_pos hπ_sum hPπ
    exact DATG.Targets.CH.SecondSubdiagonalAndSchur.unidirThreeBlock_stationaryQuad_lt_one
      hQ hSC hB hd₀₁ hd₁₂ hd₂₀ hx hload hπ_pos hπ_sum hPπ
  · intro v r m h hr hm hh hv x π hx hload hπ_pos hπ_sum hPπ
    exact DATG.Targets.CH.SecondSubdiagonalAndSchur.privatePeriphery_stationaryQuad_lt_one_and_schurReward_pos
      v r m h hr hm hh hv hx hload hπ_pos hπ_sum hPπ
  · intro V _ _ D B
    exact DATG.Targets.CH.DenseBridgeRigidity.dense_bridge_weighted_ch3 B
  · intro V _ _ D B dX dY dZ hregX hregY hregZ ℓ hℓ_pos hload
    exact DATG.Targets.CH.DenseBridgeRigidity.dense_bridge_stationary_scores_pos
      B hregX hregY hregZ hℓ_pos hload
  · intro V _ _ D hQ X Y Z hX_ne hY_ne hZ_ne hdXY hdYZ hdZX hcov hno_XZ hno_ZY
      hout_XY hin_XY hout_YZ hin_YZ hout_ZX hin_ZX hout_YX hin_YX
    exact DATG.Targets.CH.DenseBridgeRigidity.no_biregular_realization_of_C_gt_one_matrix
      hQ hX_ne hY_ne hZ_ne hdXY hdYZ hdZX hcov hno_XZ hno_ZY
      hout_XY hin_XY hout_YZ hin_YZ hout_ZX hin_ZX hout_YX hin_YX
  · exact DATG.Targets.CH.DenseBridgeRigidity.corrected_carbon1_bridge_matrix_identities
  · intro V _ _ _ D hsf h3
    exact DATG.Targets.ES.BoundedTreewidth.partialThreeTree_es_qk_full D hsf h3
  · intro V _ _ _ D hsf h2
    exact DATG.Targets.ES.BoundedTreewidth.partialTwoTree_es_qk_two_thirds D hsf h2
  · intro V _ _ _ D hsf h4
    exact DATG.Targets.ES.BoundedTreewidth.partialFourTree_es_qk_four_sevenths D hsf h4
  · exact DATG.Targets.ES.BoundedTreewidth.oriented_partialFourTree_T8_not_two_dicolorable
  · intro V _ D d hd hsf hΔ Q hQ hQ_min
    exact DATG.Targets.ES.ObligationPruning.dynamic_obligation_min_qk_pruning
      D hd hsf hΔ hQ hQ_min
  · intro V _ _ D hsf hΔ hΔa
    exact DATG.Targets.ES.ObligationPruning.deltaIn_le_six_asym_le_five_q2_le_half_uncond
      D hsf hΔ hΔa
  · intro V _ _ D hsf hΔ hΔa hC3
    exact DATG.Targets.ES.ObligationPruning.deltaIn_le_eight_asym_le_five_noAsymC3_q2_le_half
      D hsf hΔ hΔa hC3
  · intro V _ _ D hsf hΔ hΔa hC3 hC4
    exact DATG.Targets.ES.ObligationPruning.deltaIn_le_nine_asym_le_five_q2_le_half
      D hsf hΔ hΔa hC3 hC4
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.ObligationPruning.deltaIn_le_six_q2_le_205_346 D hsf hΔ
  · intro V _ _ _ D _ _ _ d hd hsf hΔ
    exact DATG.Targets.ES.BrooksAndPlanar.deltaIn_le_d_vQK_brooks D hd hsf hΔ
  · intro V _ _ _ D _ _ _ hsf hΔ
    exact DATG.Targets.ES.BrooksAndPlanar.deltaIn_le_five_vQK_le_five_sevenths D hsf hΔ
  · intro V _ _ _ D _ _ _ hsf hΔ
    exact DATG.Targets.ES.BrooksAndPlanar.deltaIn_le_six_vQK_le_241_315 D hsf hΔ
  · intro V _ _ _ D _ _ _ hsf hΔin hsub
    exact DATG.Targets.ES.BrooksAndPlanar.deltaIn_le_four_fiveColorable_vQK_le_three_fifths
      D hsf hΔin hsub
  · intro Dart _ _ M hP hS G hsub
    exact DATG.Targets.ES.BrooksAndPlanar.planar_digons_es_qk_three_fifths M hP hS G hsub
  · intro Dart _ _ M hP htf G hsub
    exact DATG.Targets.ES.BrooksAndPlanar.triangleFree_planar_digons_es_qk_half M hP htf G hsub
  · intro ι _ _ _ α _ _ _ B hsf col hproper H
    exact DATG.Targets.ES.BrooksAndPlanar.sinkFree_bipartite_lex_es_qk_half B hsf col hproper H
  · intro D _ _ M hP hS h4deg
    exact DATG.Targets.NL.HereditaryAndC4Free.fourDegenerate_planar_four_colorable hP hS h4deg
  · intro D _ _ M _ hP hS hC4
    exact DATG.Targets.NL.HereditaryAndC4Free.c4Free_planar_vecChiF_le_84_37 M hP hS hC4
  · intro D _ _ M _ hP hS hDia hNoDirC4
    exact DATG.Targets.NL.HereditaryAndC4Free.diamondFree_noDirC4_planar_vecChiF_le_30_13
      M hP hS hDia hNoDirC4
  · intro V _ _ _ D hOr c hprop hacyc hdeg
    exact DATG.Targets.NL.HereditaryAndC4Free.planar_maxDeg_le_five_vecChiF_le_twelve_fifths
      D hOr c hprop hacyc hdeg
  · intro D _ _ M hP hS hn3 c hprop hacyc
    exact DATG.Targets.NL.HereditaryAndC4Free.planar_maxInducedDAG_ge_two_fifths_plus
      M hP hS hn3 c hprop hacyc
  · intro V _ _ _ D hOr c hacyc d hd hmad
    exact DATG.Targets.NL.HereditaryAndC4Free.mad_lt_36_7_vecChiF_le hOr c hacyc hd hmad
  · intro D _ _ M _ hP hS hDia c hacyc
    exact DATG.Targets.NL.HereditaryAndC4Free.diamondFree_planar_vecChiF_le_175_72
      M hP hS hDia c hacyc
  · intro D _ _ M _ hP hS hn13 c hacyc
    exact DATG.Targets.NL.HereditaryAndC4Free.planar_order_le_13_vecChiF_le_455_183
      M hP hS hn13 c hacyc
  · intro D _ _ M hP hS hC4 hDisj
    exact DATG.Targets.NL.HereditaryAndC4Free.c4Free_planar_vertexDisjoint_dirC3_vecChi_le_two
      M hP hS hC4 hDisj
  · intro V D _ _ _ _ _ H hsf M hP hS hC4 hDisj e hadj
    exact DATG.Targets.NL.HereditaryAndC4Free.c4Free_planar_vertexDisjoint_dirC3_es_qk
      H hsf M hP hS hC4 hDisj e hadj
  · intro V _ _ D h2
    exact DATG.Targets.Tuza.BoundedTreewidth.partialTwoTree_digon_c3_tuza_eq_and_tu h2
  · intro V _ _ G h3
    exact DATG.Targets.Tuza.BoundedTreewidth.partialThreeTree_undir_tuza_le_two h3
  · intro V _ _ D hOr h3
    exact DATG.Targets.Tuza.BoundedTreewidth.partialThreeTree_oriented_tuza_three_halves hOr h3
  · exact DATG.Targets.Tuza.BoundedTreewidth.orientedThreeTree_D7_tau_four_nu_three
  · exact DATG.Targets.Tuza.BoundedTreewidth.digonThreeTree_D5_tau_three_nu_two
  · intro V _ _ D k hk3 hk8 f hinj hadj
    exact DATG.Targets.Tuza.MultLeThree.dirC3_incidence_girth_ge_eight D hk3 hk8 f hinj hadj
  · intro V _ _ D S
    exact DATG.Targets.Tuza.MultLeThree.odd_multiplicity_boundary_ne_one_two D S
  · intro V _ _ D hOr T e hT_inj he_inj h1 h2
    exact DATG.Targets.Tuza.MultLeThree.conflict_c5_forces_I52 D hOr T e hT_inj he_inj h1 h2
  · intro V _ _ D hOr hmult hk4
    exact DATG.Targets.Tuza.MultLeThree.k4Free_multLeTwo_tuza_seven_tenths D hOr hmult hk4
  · intro V _ _ D hmult
    exact DATG.Targets.Tuza.MultLeThree.multLeThree_tuza_eleven_fifths D hmult
  · intro V _ _ D hOr hmult hk4
    exact DATG.Targets.Tuza.MultLeThree.k4Free_multLeThree_tuza_fifteen_sevenths D hOr hmult hk4
  · intro V _ _ D hreg hne
    exact DATG.Targets.Tuza.MultLeThree.exactThreeReg_moore_and_half D hreg hne
  · intro Col _ a b ha hab H₁ H₂ hne₁ hne₂ hshare h₁ h₂
    exact DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.hereditary_oneSharedCol_gluing
      ha hab hne₁ hne₂ hshare h₁ h₂
  · intro V _ _ D hOr F M hM hmax
    exact DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.active_packing_exchange_bound
      hOr hM hmax
  · intro V _ _ D hOr M hM hact
    exact DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.entirely_active_packing_tuza_three_halves_univ
      hOr hM hact
  · intro V _ _ D hOr M hM hact hno
    exact DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.entirely_active_I52Free_tuza_eq_univ
      hOr hM hact hno
  · intro V _ _ D d hd hmult
    exact DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.uniform_mult_cap_tuza_below_two_univ
      hd hmult
  · intro V _ _ D hOr hmult
    exact DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.oriented_multLeThree_uniform_gap_univ
      hOr hmult
  · exact DATG.Targets.Tuza.WidthThreeFourThirdsCert.orient_k4_sorts_ok
  · exact DATG.Targets.Tuza.WidthThreeFourThirdsCert.orient_contract_ok
  · exact DATG.Targets.Tuza.WidthThreeFourThirdsCert.link2_contract_ok
  · intro V _ _ D hOr h3 F
    exact DATG.Targets.Tuza.WidthThreeFourThirds.oriented_partialThreeTree_hereditary_tuza_four_thirds
      hOr h3 F
  · intro V _ _ D hOr h3
    exact DATG.Targets.Tuza.WidthThreeFourThirds.oriented_partialThreeTree_tuza_four_thirds hOr h3
  · intro V _ _ ℱ v j hj cyc hinj hcyc
    exact DATG.Targets.Tuza.WidthThreeFourThirds.wheel_odd_link_cycle_lower_bound hj cyc hinj hcyc
  · intro V _ _ G h3 ℱ hℱ
    exact DATG.Targets.Tuza.WidthThreeFourThirds.partialThreeTree_hereditary_three_halves_tfae
      h3 hℱ
  · intro V _ _ ℱ hℱ hher
    exact DATG.Targets.Tuza.WidthThreeFourThirds.no_incidence_six_or_tenCycle_of_hereditary_four_thirds
      hℱ hher

/-- **DATG v3.9 Modular Master Showcase**: unified conjunction of `datg_v38_modular_showcase`
with Bundle 13 (`238` flagship theorems across `13` named domain bundles, all `42` Sovereign Core
engines, and all `6` Target pillars). -/
theorem datg_v39_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier⟩

/-- Type specification for Bundle 14 (`datg_bundle_coupled_pivot_inactive_tuza`): Sovereign
`DATG.Core` Engine #43 (`CoupledMatching`) together with both v3.10 Study #127 Tuza modules
(`Tuza.CapThreeCoupledPivot` & `Tuza.InactiveCenterCompression`) — complementary block covers,
forest partial-matching 2-coloring, paired bipartite matching König duality with duplicable edges,
degree-`≤ 2` multiset two-matching decomposition, subcubic free-edge slot-charging credit,
generic well-founded averaged pair-descent, coupled vertex-pivot duality, all-multiplicity local
defect law, exponentially sharpened all-`d` multiplicity-cap gap, unbounded-multiplicity sparse-
inactive gap, orientation-forced safe-side cap-3 defect & Staton marked-arc cover yielding sharp
oriented `MultLeThree` `73τ ≤ 144ν` and hereditary arbitrary-multiplicity 1-arc-glued cap-3 /
partial-3-tree hierarchy, exact exchange calculus & activity-maximizer loss bounds, split-inactive
global `2τ ≤ 3ν`, forest splitting, random-order `6τ ≤ 6A + 6t + 9D + 3f + b`, fair-bit
`4τ ≤ 4A + 4t + 9D + f`, cap-3 repair-matching refinement, inactive-subfamily recursion,
7-vertex circulant & sharp `I(5, 2)`-free gap minima, 8- and 9-vertex forced-3 obstructions,
sharp oriented `ExactThreeReg ≥ 27` + 27-triangle blowup rigidity, `QR₁₁`, and the infinite
odd-rim unsplit obstruction family (41 flagship theorems). -/
def CoupledPivotInactiveTuzaSpec : Prop :=
  -- (1) Engine #43: Two-Color Complementary Block Cover Bound
  (∀ {ι : Type u} {Col : Type v} [DecidableEq Col]
      (I : Finset ι) (block : ι → Finset Col) (L : Finset Col),
      L ⊆ I.biUnion block →
      ∀ (rows : Finset (Finset Col)),
      (∀ r ∈ rows, r.Nonempty) → (∀ r ∈ rows, r ⊆ I.biUnion block) →
      ∀ (col : Col → Bool),
      (∀ i ∈ I, (∃ e ∈ block i, col e = false) ∧ (∃ e ∈ block i, col e = true)) →
      let unsplit := rows.filter fun r =>
        Disjoint r L ∧ ((∀ e ∈ r, col e = false) ∨ (∀ e ∈ r, col e = true))
      ∃ C₀ C₁ : Finset Col,
        L ⊆ C₀ ∧ L ⊆ C₁ ∧
        (∀ i ∈ I, (∃ e ∈ C₀, e ∈ block i) ∧ (∃ e ∈ C₁, e ∈ block i)) ∧
        (∀ r ∈ rows, (∃ e ∈ C₀, e ∈ r) ∧ (∃ e ∈ C₁, e ∈ r)) ∧
        C₀.card + C₁.card ≤ (∑ i ∈ I, (block i).card) + L.card + unsplit.card ∧
        2 * min C₀.card C₁.card ≤ (∑ i ∈ I, (block i).card) + L.card + unsplit.card) ∧
  -- (2) Engine #43: Forest 3-Block Partial-Matching Two-Color Splitting Lemma
  (∀ {ι : Type u} {Col : Type v} [DecidableEq ι] [DecidableEq Col] [Fintype ι]
      (block : ι → Finset Col),
      (∀ i : ι, (block i).card = 3) →
      (Pairwise fun i j : ι => Disjoint (block i) (block j)) →
      ∀ (T : SimpleGraph ι), T.IsAcyclic →
      ∀ (Req : ι → ι → Col → Col → Prop),
      (∀ i j a b, T.Adj i j → Req i j a b → a ∈ block i ∧ b ∈ block j) →
      (∀ i j a b, T.Adj i j → Req i j a b → Req j i b a) →
      (∀ i j a₁ a₂ b, T.Adj i j → Req i j a₁ b → Req i j a₂ b → a₁ = a₂) →
      (∀ i j, T.Adj i j →
        ((block i ×ˢ block j).filter fun p : Col × Col => Req i j p.1 p.2).card ≤ 2) →
      ∃ col : Col → Bool,
        (∀ i : ι, (∃ e ∈ block i, col e = false) ∧ (∃ e ∈ block i, col e = true)) ∧
        (∀ i j a b, T.Adj i j → Req i j a b → col a ≠ col b)) ∧
  -- (3) Engine #43: Paired Bipartite Matching König Duality with Duplicable Edges
  (∀ {E : Type u} {L : Type v} {R : Type w} [Fintype E] [DecidableEq E]
      [DecidableEq L] [DecidableEq R]
      (left : E → L) (right : E → R) (free : Finset E),
      ∃ (M₁ M₂ : Finset E) (CL₁ CL₂ : Finset L) (CR₁ CR₂ : Finset R),
        DATG.Core.CoupledMatching.IsOptPairedMatching left right free M₁ M₂ ∧
        CL₁.card + CR₁.card = M₂.card ∧
        (∀ e : E, e ∉ M₁ \ free → left e ∈ CL₁ ∨ right e ∈ CR₁) ∧
        CL₂.card + CR₂.card = M₁.card ∧
        (∀ e : E, e ∉ M₂ \ free → left e ∈ CL₂ ∨ right e ∈ CR₂)) ∧
  -- (4) Engine #43: Degree-≤ 2 Bipartite Multiset Decomposition Into Two Matchings
  (∀ {E : Type u} {L : Type v} {R : Type w} [Fintype E] [DecidableEq E]
      [DecidableEq L] [DecidableEq R]
      (left : E → L) (right : E → R) (free : Finset E) (m : E → ℕ),
      (∀ e : E, m e ≤ if e ∈ free then 2 else 1) →
      (∀ u : L, ∑ e ∈ Finset.univ.filter (fun e => left e = u), m e ≤ 2) →
      (∀ v : R, ∑ e ∈ Finset.univ.filter (fun e => right e = v), m e ≤ 2) →
      ∃ M₁ M₂ : Finset E,
        DATG.Core.CoupledMatching.IsPairedMatching left right free M₁ M₂ ∧
        ∀ e : E, (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0) = m e) ∧
  -- (5) Engine #43: Subcubic Free-Edge Slot-Charging Credit (6 n₂₂ + 4 n₂₃ ≤ 9 (g₁ + g₂))
  (∀ {E : Type u} {L : Type v} {R : Type w} [Fintype E] [DecidableEq E]
      [DecidableEq L] [DecidableEq R]
      (left : E → L) (right : E → R) (free M₁ M₂ : Finset E),
      DATG.Core.CoupledMatching.IsOptPairedMatching left right free M₁ M₂ →
      (∀ u : L, (Finset.univ.filter fun e : E => left e = u).card ≤ 3) →
      (∀ v : R, (Finset.univ.filter fun e : E => right e = v).card ≤ 3) →
      (∀ e ∈ free,
        2 ≤ (Finset.univ.filter fun f : E => left f = left e).card ∧
        2 ≤ (Finset.univ.filter fun f : E => right f = right e).card) →
      let degL (u : L) := (Finset.univ.filter fun e : E => left e = u).card
      let degR (v : R) := (Finset.univ.filter fun e : E => right e = v).card
      let n22 := (free.filter fun e => degL (left e) = 2 ∧ degR (right e) = 2).card
      let n23 := (free.filter fun e =>
        (degL (left e) = 2 ∧ degR (right e) = 3) ∨ (degL (left e) = 3 ∧ degR (right e) = 2)).card
      6 * n22 + 4 * n23 ≤ 9 * ((M₁ ∩ free).card + (M₂ ∩ free).card)) ∧
  -- (6) Engine #43: Well-Founded Averaged Pair-Descent Principle
  (∀ {Elem : Type u} {ι : Type v} {α : Type w} [DecidableEq Elem] [DecidableEq ι]
      [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
      (D Φ : Finset Elem → α),
      Φ ∅ ≤ D ∅ →
      (∀ F : Finset Elem, F.Nonempty →
        (∃ F' : Finset Elem, F'.card < F.card ∧ Φ F - Φ F' ≤ D F - D F') ∨
        (∃ (I : Finset ι) (F₁ F₂ : ι → Finset Elem) (gain : ι → α),
          I.Nonempty ∧
          (∀ i ∈ I, (F₁ i).card < F.card ∧ (F₂ i).card < F.card) ∧
          (∀ i ∈ I, D (F₁ i) + D (F₂ i) + gain i ≤ D F + D F) ∧
          0 ≤ ∑ i ∈ I, (gain i + Φ (F₁ i) + Φ (F₂ i) - (Φ F + Φ F)))) →
      ∀ F : Finset Elem, Φ F ≤ D F) ∧
  -- (7) Target Tuza.CapThreeCoupledPivot: Coupled Two-Matching Vertex Pivot Duality (Eq. (6))
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.HoleRotation.Digraph V)
      (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)) (v : V),
      let B := {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D //
        t ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.trisAt D F v}
      let freeSub : Finset B := Finset.univ.filter fun t =>
        DATG.Targets.Tuza.CapThreeCoupledPivot.arcMult D F
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.oppArcAt D v t.1) = 1
      ∃ (M₁sub M₂sub : Finset B),
        DATG.Core.CoupledMatching.IsOptPairedMatching
          (fun t : B => DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.outArcAt D v t.1)
          (fun t : B => DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inArcAt D v t.1)
          freeSub M₁sub M₂sub ∧
        let M₁ := M₁sub.image Subtype.val
        let M₂ := M₂sub.image Subtype.val
        let F₁ := DATG.Targets.Tuza.CapThreeCoupledPivot.coupledResidual D F M₁ v
        let F₂ := DATG.Targets.Tuza.CapThreeCoupledPivot.coupledResidual D F M₂ v
        let g₁ := (M₁.filter fun t => DATG.Targets.Tuza.CapThreeCoupledPivot.arcMult D F
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.oppArcAt D v t) = 1).card
        let g₂ := (M₂.filter fun t => DATG.Targets.Tuza.CapThreeCoupledPivot.arcMult D F
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.oppArcAt D v t) = 1).card
        M₁ ⊆ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.trisAt D F v ∧
        M₂ ⊆ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.trisAt D F v ∧
        M₁.card = M₁sub.card ∧ M₂.card = M₂sub.card ∧
        g₁ = (M₁sub ∩ freeSub).card ∧ g₂ = (M₂sub ∩ freeSub).card ∧
        (∀ t ∈ M₁ ∩ M₂, DATG.Targets.Tuza.CapThreeCoupledPivot.arcMult D F
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.oppArcAt D v t) = 1) ∧
        (∀ t₁ ∈ M₁, ∀ t₂ ∈ M₁, t₁ ≠ t₂ →
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.outArcAt D v t₁ ≠
            DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.outArcAt D v t₂ ∧
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inArcAt D v t₁ ≠
            DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inArcAt D v t₂) ∧
        (∀ t₁ ∈ M₂, ∀ t₂ ∈ M₂, t₁ ≠ t₂ →
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.outArcAt D v t₁ ≠
            DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.outArcAt D v t₂ ∧
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inArcAt D v t₁ ≠
            DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inArcAt D v t₂) ∧
        M₁.card + DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F₁ ≤
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F ∧
        M₂.card + DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F₂ ≤
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F ∧
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F + g₁ ≤
          M₂.card + M₁.card + DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F₁ ∧
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F + g₂ ≤
          M₁.card + M₂.card + DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F₂ ∧
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F₁ +
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F₂ +
          (g₁ : ℤ) + (g₂ : ℤ) ≤
          2 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F) ∧
  -- (8) Target Tuza.CapThreeCoupledPivot: All-Multiplicity Local Defect Law (Eq. (8))
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
      ∑ T ∈ F, DATG.Targets.Tuza.CapThreeCoupledPivot.defectWeightQ
        (DATG.Targets.Tuza.CapThreeCoupledPivot.triLoad D F T) ≤
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F : ℚ)) ∧
  -- (9) Target Tuza.CapThreeCoupledPivot: Exponentially Sharpened All-d Gap (Selected, Eq. (9))
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)} {d : ℕ},
      2 ≤ d → DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F d →
      let P_d := 2 ^ (3 * d - 3) * Nat.choose (3 * d) 3
      (12 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℤ) ≤
        ((P_d + 8 : ℕ) : ℤ) * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F ∧
      (P_d + 8) * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        (2 * P_d + 4) * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F) ∧
  -- (10) Target Tuza.CapThreeCoupledPivot: Exponentially Sharpened All-d Gap (Full Family)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {d : ℕ}, 2 ≤ d →
      (∀ e : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D,
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.trisContaining D e).card ≤ d) →
      let P_d := 2 ^ (3 * d - 3) * Nat.choose (3 * d) 3
      (P_d + 8) * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        (2 * P_d + 4) * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (11) Target Tuza.CapThreeCoupledPivot: Unbounded-Multiplicity Sparse Inactive-Centers Gap
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking D F M →
      M.card = DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F →
      ∀ {r : ℕ} {ρ : ℚ}, 0 ≤ ρ →
      ρ * ((DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card : ℚ) ≤
        (((DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).filter
          fun T => DATG.Targets.Tuza.CapThreeCoupledPivot.triLoad D F T ≤ r).card : ℚ) →
      let z := ρ * DATG.Targets.Tuza.CapThreeCoupledPivot.defectWeightQ r
      z * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℚ) ≤
        (3 + 2 * z) * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F : ℚ)) ∧
  -- (12) Target Tuza.CapThreeCoupledPivot: Orientation-Forced Safe Side on Label Death
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)} {v : V},
      M ⊆ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.trisAt D F v →
      (∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ →
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.outArcAt D v t₁ ≠
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.outArcAt D v t₂ ∧
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inArcAt D v t₁ ≠
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inArcAt D v t₂) →
      ∀ {T U : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D},
      T ∈ F → v ∉ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.triVerts D T →
      U ∈ M →
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc D T
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.oppArcAt D v U) →
      ∃ side ∈ (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D T).erase
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.oppArcAt D v U),
        (∀ R ∈ F, R ≠ T → DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc D R side →
          R ∈ DATG.Targets.Tuza.CapThreeCoupledPivot.coupledResidual D F M v) ∧
        (∀ W ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.trisAt D F v,
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.oppArcAt D v W ≠ side) ∧
        (∀ R ∈ F, DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc D R side →
          v ∉ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.triVerts D R)) ∧
  -- (13) Target Tuza.CapThreeCoupledPivot: Cap-3 Defect Lower Bound (m ≤ 168 σ)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F 3 →
      ((DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.usedArcs D F).card : ℤ) ≤
        168 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F) ∧
  -- (14) Target Tuza.CapThreeCoupledPivot: Cap-3 Staton Marked-Arc Cover (7τ ≤ 3m)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F 3 →
      7 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        3 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.usedArcs D F).card) ∧
  -- (15) Target Tuza.CapThreeCoupledPivot (Study #127 Headline): Selected Cap-3 73τ ≤ 144ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F 3 →
      73 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        144 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F) ∧
  -- (16) Target Tuza.CapThreeCoupledPivot (Study #127 Headline): Full Oriented MultLeThree 73τ ≤ 144ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → DATG.Targets.Tuza.MultLeThree.MultLeThree D →
      73 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        144 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (17) Target Tuza.CapThreeCoupledPivot: Hereditary Arbitrary-Multiplicity Glued Cap-3 / Width-3 73τ ≤ 144ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.CapThreeCoupledPivot.GluedCapThreeWidthThree D F →
      (∀ F' ⊆ F,
        73 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F' ≤
          144 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F') ∧
      (∀ F' ⊆ F, ∀ c : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → ℕ, (∀ e, c e ≤ 1) →
        73 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setTauBin
            (F'.image (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D)) c ≤
          144 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setNuBin
            (F'.image (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D)) c)) ∧
  -- (18) Target Tuza.InactiveCenterCompression: Exact Exchange Contact Update (Eq. (1))
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.HoleRotation.Digraph V)
      (M S X : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D))
      (R : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
      DATG.Targets.Tuza.InactiveCenterCompression.contacts D ((M \ S) ∪ X) R =
        (DATG.Targets.Tuza.InactiveCenterCompression.contacts D M R \ S) ∪
        (X.filter fun Q => ¬ Disjoint
          (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D R)
          (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D Q))) ∧
  -- (19) Target Tuza.InactiveCenterCompression: No Inactive Center Can Leave Alone (1-for-1)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)} {k : ℕ},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M k →
      ∀ {I : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D},
      I ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M →
      DATG.Targets.Tuza.InactiveCenterCompression.exchangePool D F M {I} = ∅) ∧
  -- (20) Target Tuza.InactiveCenterCompression: Two-Inactive 2-for-2 Exchange iff Two Bridges
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)} {k : ℕ},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M k →
      ∀ {I J : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D},
      I ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M →
      J ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M →
      I ≠ J →
      (∀ R ∈ DATG.Targets.Tuza.InactiveCenterCompression.exchangePool D F M {I, J},
        DATG.Targets.Tuza.InactiveCenterCompression.contacts D M R = {I, J}) ∧
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking D
        (DATG.Targets.Tuza.InactiveCenterCompression.exchangePool D F M {I, J})
        (DATG.Targets.Tuza.InactiveCenterCompression.exchangePool D F M {I, J}) ∧
      (DATG.Targets.Tuza.InactiveCenterCompression.exchangePool D F M {I, J}).card ≤ 2 ∧
      ((∃ X : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking D
            (DATG.Targets.Tuza.InactiveCenterCompression.exchangePool D F M {I, J}) X ∧
          X.card = 2) ↔
        (DATG.Targets.Tuza.InactiveCenterCompression.exchangePool D F M {I, J}).card = 2)) ∧
  -- (21) Target Tuza.InactiveCenterCompression: Activity-Maximizer Loss Bound |G_I| ≤ |B(P)| (Zero Cap)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.InactiveCenterCompression.IsActivityMaxPacking D F M →
      ∀ {I P : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D},
      I ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M →
      P ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.privComps D F M I →
      (DATG.Targets.Tuza.InactiveCenterCompression.iaTargets D F M I).card ≤
        (DATG.Targets.Tuza.InactiveCenterCompression.blockedActives D F M I P).card) ∧
  -- (22) Target Tuza.InactiveCenterCompression: Activity-Maximizer Cap-d Potential Bound (Eq. (2))
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)} {d : ℕ},
      DATG.Targets.Tuza.InactiveCenterCompression.IsActivityMaxPacking D F M →
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F d →
      ∑ I ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M,
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.privComps D F M I).card *
          (DATG.Targets.Tuza.InactiveCenterCompression.iaTargets D F M I).card ≤
        2 * (d - 1) *
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.singleCompCenters D F M).card) ∧
  -- (23) Target Tuza.InactiveCenterCompression: Simultaneous Disjoint Private Reps ⇒ f = t = 0
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.InactiveCenterCompression.IsActivityMaxPacking D F M →
      ∀ (rep : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D →
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
      (∀ I ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M,
        rep I ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.privComps D F M I) →
      (∀ I ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M,
       ∀ J ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M,
        I ≠ J → Disjoint
          (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D (rep I))
          (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D (rep J))) →
      DATG.Targets.Tuza.InactiveCenterCompression.iaRows D F M = ∅ ∧
      DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M = ∅ ∧
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M = ∅) ∧
  -- (24) Target Tuza.InactiveCenterCompression: Two-Color Complementary Inactive Cover (Eq. (3))
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M 1 →
      ∀ (col : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → Bool),
      DATG.Targets.Tuza.InactiveCenterCompression.IsProperBlockTwoColoring D F M col →
      2 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        2 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card +
        2 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M).card +
        3 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card +
        (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card +
        (DATG.Targets.Tuza.InactiveCenterCompression.monochromaticII D F M col).card) ∧
  -- (25) Target Tuza.InactiveCenterCompression: Split-Inactive Global 2τ ≤ 3ν & 4τ ≤ 7ν (Zero Cap!)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M 3 →
      ∀ (col : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → Bool),
      DATG.Targets.Tuza.InactiveCenterCompression.IsProperBlockTwoColoring D F M col →
      ((DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card +
          (DATG.Targets.Tuza.InactiveCenterCompression.monochromaticII D F M col).card +
          2 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M).card ≤
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card →
        2 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
          3 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F) ∧
      ((DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card = 0 →
        (DATG.Targets.Tuza.InactiveCenterCompression.monochromaticII D F M col).card = 0 →
        2 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
          3 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F) ∧
      (2 * ((DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card +
          (DATG.Targets.Tuza.InactiveCenterCompression.monochromaticII D F M col).card) ≤
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card →
        4 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
          7 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F)) ∧
  -- (26) Target Tuza.InactiveCenterCompression: Forest II-Constraints Always Split (u = 0)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M 1 →
      ∀ (choosePair : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D →
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D ×
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
      (∀ R ∈ DATG.Targets.Tuza.InactiveCenterCompression.iiRows D F M,
        (choosePair R).1 ∈ DATG.Targets.Tuza.InactiveCenterCompression.contacts D M R ∩
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M ∧
        (choosePair R).2 ∈ DATG.Targets.Tuza.InactiveCenterCompression.contacts D M R ∩
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M ∧
        (choosePair R).1 ≠ (choosePair R).2) →
      (DATG.Targets.Tuza.InactiveCenterCompression.chosenPairGraph D F M choosePair).IsAcyclic →
      ∃ col : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → Bool,
        DATG.Targets.Tuza.InactiveCenterCompression.IsProperBlockTwoColoring D F M col ∧
        DATG.Targets.Tuza.InactiveCenterCompression.monochromaticII D F M col = ∅ ∧
        2 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
          2 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card +
          2 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M).card +
          3 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card +
          (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card) ∧
  -- (27) Target Tuza.InactiveCenterCompression: Random-Order Bound 6τ ≤ 6A + 6t + 9D + 3f + b (Eq. (4))
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M 1 →
      6 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        6 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card +
        6 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M).card +
        9 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card +
        3 * (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card +
        (DATG.Targets.Tuza.InactiveCenterCompression.ii2Rows D F M).card) ∧
  -- (28) Target Tuza.InactiveCenterCompression: Random-Order 3f + b ≤ 2D ⇒ 6τ ≤ 11ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M 3 →
      3 * (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card +
        (DATG.Targets.Tuza.InactiveCenterCompression.ii2Rows D F M).card ≤
        2 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card →
      6 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        11 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F) ∧
  -- (29) Target Tuza.InactiveCenterCompression: Fair-Bit Cut Bound 4τ ≤ 4A + 4t + 9D + f
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M 1 →
      4 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        4 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card +
        4 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M).card +
        9 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card +
        (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card) ∧
  -- (30) Target Tuza.InactiveCenterCompression: Cap-3 Repair-Matching Refinement (Eq. (5))
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M 1 →
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F 3 →
      60 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F +
        (2 * (DATG.Targets.Tuza.InactiveCenterCompression.ii2Rows D F M).card -
          3 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card) ≤
        60 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card +
        60 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M).card +
        90 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card +
        30 * (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card +
        10 * (DATG.Targets.Tuza.InactiveCenterCompression.ii2Rows D F M).card ∧
      60 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        60 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card +
        60 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M).card +
        117 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card +
        26 * (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card) ∧
  -- (31) Target Tuza.InactiveCenterCompression: Inactive Subfamily Recursion Bound (§2.3)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsLocallyExchangeMax D F M 1 →
      (M.card = DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F →
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D
          (DATG.Targets.Tuza.InactiveCenterCompression.inactiveOnlySubfamily D F M) =
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M).card) ∧
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M).card +
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows D F M).card +
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D
          (DATG.Targets.Tuza.InactiveCenterCompression.inactiveOnlySubfamily D F M) +
        (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs D F M).card +
        (DATG.Targets.Tuza.InactiveCenterCompression.mixedII2Rows D F M).card) ∧
  -- (32) Target Tuza.InactiveCenterCompression: Circulant 7-Vertex K₄-Free Gap & Unavoidable Inactivity
  (DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph.IsOriented ∧
    DATG.Targets.Tuza.InactiveCenterCompression.K4Free
      DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc
      DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph) = 14 ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
      DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph) = 7 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
      DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph = 3 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
      DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph = 4 ∧
    ∀ M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
        DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph),
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking
        DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph Finset.univ M →
      M.card = 3 →
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters
        DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph Finset.univ M).card = 2 ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters
        DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph Finset.univ M).card = 1 ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows
        DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph Finset.univ M).card = 0 ∧
      (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs
        DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph Finset.univ M).card = 2 ∧
      2 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters
          DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph Finset.univ M).card +
        2 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows
          DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph Finset.univ M).card +
        3 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters
          DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph Finset.univ M).card <
        2 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
          DATG.Targets.Tuza.InactiveCenterCompression.c7Digraph) ∧
  -- (33) Target Tuza.InactiveCenterCompression: Sharp I(5, 2)-Free Gap Minima (≥ 7v, ≥ 14a, ≥ 7r)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.I52Free D →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F <
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F →
      7 ≤ (DATG.Targets.Tuza.InactiveCenterCompression.usedVerts D F).card ∧
      14 ≤ (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.usedArcs D F).card ∧
      7 ≤ F.card) ∧
  -- (34) Target Tuza.InactiveCenterCompression: 8-Vertex 19-Arc 10-Row I(5, 2)-Free Forced Triple
  (DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph.IsOriented ∧
    DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.I52Free
      DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc
      DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph) = 19 ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
      DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph) = 10 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
      DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph = 4 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
      DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph = 5 ∧
    ∃ M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
        DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph),
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking
        DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph Finset.univ M ∧
      M.card = 4 ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters
        DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph Finset.univ M).card = 3 ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters
        DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph Finset.univ M).card = 1 ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows
        DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph Finset.univ M).card = 0 ∧
      (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs
        DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph Finset.univ M).card = 3 ∧
      ∃ J ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters
          DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph Finset.univ M,
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs
          DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph J ⊆
          DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs
            DATG.Targets.Tuza.InactiveCenterCompression.eightDigraph Finset.univ M) ∧
  -- (35) Target Tuza.InactiveCenterCompression: 9-Vertex K₄-Free All-Activity-Maximizers Forced Triple
  (DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph.IsOriented ∧
    DATG.Targets.Tuza.InactiveCenterCompression.K4Free
      DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc
      DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph) = 22 ∧
    DATG.Targets.Tuza.InactiveCenterCompression.nineSelF.card = 12 ∧
    DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel
      DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
      DATG.Targets.Tuza.InactiveCenterCompression.nineSelF = 5 ∧
    DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel
      DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
      DATG.Targets.Tuza.InactiveCenterCompression.nineSelF = 6 ∧
    (∀ M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
        DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph),
      DATG.Targets.Tuza.InactiveCenterCompression.IsActivityMaxPacking
        DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
        DATG.Targets.Tuza.InactiveCenterCompression.nineSelF M →
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters
        DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
        DATG.Targets.Tuza.InactiveCenterCompression.nineSelF M).card = 4 ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters
        DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
        DATG.Targets.Tuza.InactiveCenterCompression.nineSelF M).card = 1 ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.residualRows
        DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
        DATG.Targets.Tuza.InactiveCenterCompression.nineSelF M).card = 0 ∧
      (DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs
        DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
        DATG.Targets.Tuza.InactiveCenterCompression.nineSelF M).card = 3 ∧
      ∃ J ∈ DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters
          DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
          DATG.Targets.Tuza.InactiveCenterCompression.nineSelF M,
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs
          DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph J ⊆
          DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs
            DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph
            DATG.Targets.Tuza.InactiveCenterCompression.nineSelF M) ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
      DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph = 6 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
      DATG.Targets.Tuza.InactiveCenterCompression.nineDigraph = 6) ∧
  -- (36) Target Tuza.InactiveCenterCompression: Sharp Selected ExactThreeReg Minimum (≥ 9v, ≥ 27 Rows)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.InactiveCenterCompression.SelectedExactThreeReg D F → F.Nonempty →
      9 ≤ (DATG.Targets.Tuza.InactiveCenterCompression.usedVerts D F).card ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.usedArcs D F).card = F.card ∧
      27 ≤ F.card) ∧
  -- (37) Target Tuza.InactiveCenterCompression: Sharp Full ExactThreeReg Minimum ≥ 27 & Half-Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → DATG.Targets.Tuza.MultLeThree.ExactThreeReg D →
      Nonempty (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D) →
      9 ≤ (DATG.Targets.Tuza.InactiveCenterCompression.usedVerts D Finset.univ).card ∧
      (DATG.Targets.Tuza.MultLeThree.activeArcs D).card =
        Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D) ∧
      27 ≤ Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D) ∧
      2 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)) ∧
  -- (38) Target Tuza.InactiveCenterCompression: ExactThreeReg Equality Rigidity ↔ 27-Row Blowup
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)}, F.Nonempty →
      ((DATG.Targets.Tuza.InactiveCenterCompression.SelectedExactThreeReg D F ∧ F.card = 27) ↔
        DATG.Targets.Tuza.InactiveCenterCompression.IsCyclicThreeBlowup27 D F)) ∧
  -- (39) Target Tuza.InactiveCenterCompression: 27-Row Blowup Has ν = τ = 9 & All Packings Inactive
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.InactiveCenterCompression.IsCyclicThreeBlowup27 D F →
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F = 9 ∧
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F = 9 ∧
      ∀ M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking D F M → M.card = 9 →
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters D F M = ∅ ∧
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters D F M = M) ∧
  -- (40) Target Tuza.InactiveCenterCompression: QR₁₁ ExactThreeReg (ν = 17, τ = 20, All Max Packings A = 2)
  (DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph.IsOriented ∧
    DATG.Targets.Tuza.MultLeThree.ExactThreeReg
      DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc
      DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph) = 55 ∧
    Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
      DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph) = 55 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
      DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph = 17 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
      DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph = 20 ∧
    ∀ M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
        DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph),
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking
        DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph Finset.univ M →
      M.card = 17 →
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters
        DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph Finset.univ M).card = 2 ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters
        DATG.Targets.Tuza.InactiveCenterCompression.qr11Digraph Finset.univ M).card = 15) ∧
  -- (41) Target Tuza.InactiveCenterCompression: Infinite Odd-Rim Unsplit Obstruction Family (Odd k ≥ 5)
  (∀ (k : ℕ) (hk5 : 5 ≤ k), Odd k →
      (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5).IsOriented ∧
      Fintype.card (Fin k ⊕ Fin k) = 2 * k ∧
      Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
        (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5)) = 2 * k ∧
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
        (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) = k ∧
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
        (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) = k ∧
      ∃ M : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
          (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5)),
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking
          (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) Finset.univ M ∧
        M.card = k ∧
        (∀ M' : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
            (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5)),
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking
            (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) Finset.univ M' →
          M'.card = k → M' = M) ∧
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.activeCenters
          (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) Finset.univ M = ∅ ∧
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.inactiveCenters
          (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) Finset.univ M = M ∧
        DATG.Targets.Tuza.InactiveCenterCompression.forcedInactiveArcs
          (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) Finset.univ M = ∅ ∧
        ∀ col : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc
            (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) → Bool,
          DATG.Targets.Tuza.InactiveCenterCompression.IsProperBlockTwoColoring
            (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) Finset.univ M col →
          (DATG.Targets.Tuza.InactiveCenterCompression.monochromaticII
            (DATG.Targets.Tuza.InactiveCenterCompression.oddRimDigraph k hk5) Finset.univ M col).Nonempty)

/-- **Bundle 14 (`datg_bundle_coupled_pivot_inactive_tuza`)**: DATG v3.10 Study #127
Coupled-Pivot & Inactive-Center Tuza Suite — Core Engine #43 (`CoupledMatching`) + both new Tuza
modules (`CapThreeCoupledPivot` & `InactiveCenterCompression`: 41 flagship theorems). -/
theorem datg_bundle_coupled_pivot_inactive_tuza :
    CoupledPivotInactiveTuzaSpec.{u, v, w} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι Col _ I block L hL rows hne hsub col hboth
    exact DATG.Core.CoupledMatching.twoClassCover_bound I block L hL rows hne hsub col hboth
  · intro ι Col _ _ _ block hcard hdisj T hacyc Req hmem hsym hright hsize
    exact DATG.Core.CoupledMatching.forest_matching_twoColor_split
      block hcard hdisj T hacyc Req hmem hsym hright hsize
  · intro E L R _ _ _ _ left right free
    exact DATG.Core.CoupledMatching.pairedMatching_duality left right free
  · intro E L R _ _ _ _ left right free m hcap hdegL hdegR
    exact DATG.Core.CoupledMatching.degTwo_multiset_eq_union_two_matchings
      left right free m hcap hdegL hdegR
  · intro E L R _ _ _ _ left right free M₁ M₂ hopt hsubL hsubR hfree_deg
    exact DATG.Core.CoupledMatching.subcubic_free_edge_credit
      left right free M₁ M₂ hopt hsubL hsubR hfree_deg
  · intro Elem ι α _ _ _ _ _ D Φ hEmpty hStep F
    exact DATG.Core.CoupledMatching.averaged_pair_descent D Φ hEmpty hStep F
  · intro V _ _ D F v
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.coupled_vertex_pivot_duality D F v
  · intro V _ _ D hOr F
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.local_defect_sum_bound hOr F
  · intro V _ _ D hOr F d hd hmult
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.fixed_mult_cap_tuza_exp_gap hOr hd hmult
  · intro V _ _ D hOr d hd hmult
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.fixed_mult_cap_tuza_exp_gap_univ hOr hd hmult
  · intro V _ _ D hOr F M hM hmax r ρ hρ hsparse
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.sparse_inactive_centers_gap
      hOr hM hmax hρ hsparse
  · intro V _ _ D hOr F M v hMsub hMdist T U hTF hvT hUM hTe
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.orientation_forced_safe_side
      hOr hMsub hMdist hTF hvT hUM hTe
  · intro V _ _ D hOr F hcap
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.oriented_multLeThree_defect_ge_usedArcs hOr hcap
  · intro V _ _ D F hcap
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.oriented_multLeThree_tau_le_three_sevenths_usedArcs hcap
  · intro V _ _ D hOr F hcap
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.oriented_multLeThree_sel_tuza_144_73 hOr hcap
  · intro V _ _ D hOr hmult
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.oriented_multLeThree_tuza_144_73 hOr hmult
  · intro V _ _ D hOr F hG
    exact DATG.Targets.Tuza.CapThreeCoupledPivot.glued_capThree_and_widthThree_tuza_144_73 hOr hG
  · intro V _ _ D M S X R
    exact DATG.Targets.Tuza.InactiveCenterCompression.contacts_after_exchange D M S X R
  · intro V _ _ D F M k hM I hI
    exact DATG.Targets.Tuza.InactiveCenterCompression.inactive_cannot_leave_alone hM hI
  · intro V _ _ D hOr F M k hM I J hI hJ hIJ
    exact DATG.Targets.Tuza.InactiveCenterCompression.two_inactive_exchange_iff_two_bridges
      hOr hM hI hJ hIJ
  · intro V _ _ D F M hAct I P hI hP
    exact DATG.Targets.Tuza.InactiveCenterCompression.inactive_ia_targets_card_le_blocked
      hAct hI hP
  · intro V _ _ D F M d hAct hcap
    exact DATG.Targets.Tuza.InactiveCenterCompression.sum_privComps_mul_ia_targets_le hAct hcap
  · intro V _ _ D F M hAct rep hrep_mem hrep_disj
    exact DATG.Targets.Tuza.InactiveCenterCompression.simultaneous_disjoint_privReps_imp_f_t_zero
      hAct rep hrep_mem hrep_disj
  · intro V _ _ D F M hM col hcol
    exact DATG.Targets.Tuza.InactiveCenterCompression.twoColor_inactive_cover_bound hM col hcol
  · intro V _ _ D hOr F M hM col hcol
    exact DATG.Targets.Tuza.InactiveCenterCompression.split_inactive_tuza_three_halves
      hOr hM col hcol
  · intro V _ _ D hOr F M hM choosePair hchoose_mem hforest
    exact DATG.Targets.Tuza.InactiveCenterCompression.forest_ii_constraints_split
      hOr hM choosePair hchoose_mem hforest
  · intro V _ _ D F M hM
    exact DATG.Targets.Tuza.InactiveCenterCompression.random_order_inactive_bound hM
  · intro V _ _ D hOr F M hM hfb
    exact DATG.Targets.Tuza.InactiveCenterCompression.random_order_eleven_sixths hOr hM hfb
  · intro V _ _ D F M hM
    exact DATG.Targets.Tuza.InactiveCenterCompression.fair_bit_cut_inactive_bound hM
  · intro V _ _ D F M hM hcap
    exact DATG.Targets.Tuza.InactiveCenterCompression.capThree_repair_matching_inactive_bound hM hcap
  · intro V _ _ D F M hM
    exact DATG.Targets.Tuza.InactiveCenterCompression.inactive_subfamily_recursion_bound hM
  · exact DATG.Targets.Tuza.InactiveCenterCompression.c7_circulant_gap_and_unavoidable_inactivity
  · intro V _ _ D hor hI52 F hgap
    exact DATG.Targets.Tuza.InactiveCenterCompression.i52Free_gap_minima hor hI52 hgap
  · exact DATG.Targets.Tuza.InactiveCenterCompression.eight_vertex_i52Free_three_forced
  · exact DATG.Targets.Tuza.InactiveCenterCompression.nine_vertex_k4Free_all_actMax_three_forced
  · intro V _ _ D hOr F hreg hFne
    exact DATG.Targets.Tuza.InactiveCenterCompression.oriented_exactThreeReg_ge_27 hOr hreg hFne
  · intro V _ _ D hOr hreg hne
    exact DATG.Targets.Tuza.InactiveCenterCompression.oriented_exactThreeReg_univ_ge_27 hOr hreg hne
  · intro V _ _ D hOr F hFne
    exact DATG.Targets.Tuza.InactiveCenterCompression.oriented_exactThreeReg_eq_27_iff_blowup hOr hFne
  · intro V _ _ D hOr F hb
    exact DATG.Targets.Tuza.InactiveCenterCompression.blowup27_nu_tau_all_inactive hOr hb
  · exact DATG.Targets.Tuza.InactiveCenterCompression.qr11_nu_17_tau_20_all_packings_A_eq_2
  · intro k hk5 hodd
    exact DATG.Targets.Tuza.InactiveCenterCompression.odd_rim_unsplit_family k hk5 hodd

/-- **DATG v3.10 Modular Master Showcase**: unified conjunction of `datg_v39_modular_showcase`
with Bundle 14 (`279` flagship theorems across `14` named domain bundles, all `43` Sovereign Core
engines, and all `6` Target pillars). -/
theorem datg_v310_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza⟩

/-- Specification of **Bundle 15 (`datg_bundle_tensor_types_contraction`)**: Core Engine #44
(`TensorPowerAndTypes`) & Core Engine #45 (`MapContraction`) — 14 headline theorems. -/
abbrev TensorTypesContractionSpec : Prop :=
  -- (1) Engine #44: Frequent Logarithmic-Slack Tensor-Power Trick
  (∀ {a b c d : ℝ},
      (∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) * a ≤ (n : ℝ) * b + c * Real.log (n : ℝ) + d) →
      a ≤ b) ∧
  -- (2) Engine #44: Multiplicative Tensor-Power Trick with Polynomial-Exponential Slack
  (∀ {x y c d : ℝ}, 0 ≤ x → 0 ≤ y →
      (∀ n : ℕ, 1 ≤ n → x ^ n ≤ c * y ^ n * Real.exp (d * Real.log (n : ℝ))) → x ≤ y) ∧
  -- (3) Engine #44: Quadratic Tensor-Power Trick & Multiplicative ε-Slack Elimination
  ((∀ {a b c d : ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 * a ≤ (n : ℝ) ^ 2 * b + (n : ℝ) * c + d) →
      a ≤ b) ∧
   (∀ {x y : ℝ}, (∀ ε : ℝ, 0 < ε → x ≤ y * Real.exp ε) → x ≤ y)) ∧
  -- (4) Engine #44: Type-Counting Bound for Permutation-Invariant Maps
  (∀ {α : Type u} {β : Type v} [Fintype α] [DecidableEq α] [DecidableEq β]
      {n : ℕ} (f : (Fin n → α) → β),
      (∀ (w : Fin n → α) (σ : Equiv.Perm (Fin n)), f (w ∘ σ) = f w) →
      (Finset.univ.image f).card ≤ (n + 1) ^ Fintype.card α) ∧
  -- (5) Engine #44: Two-Sided Method-of-Types Entropy Bounds for Rearrangement Classes
  (∀ {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n) (w₀ : Fin n → α),
      Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy
          (DATG.Core.TensorPowerAndTypes.empiricalDist hn w₀)) /
          ((n + 1 : ℝ) ^ Fintype.card α) ≤
        (Fintype.card (DATG.Core.TensorPowerAndTypes.Rearrangement w₀) : ℝ) ∧
      (Fintype.card (DATG.Core.TensorPowerAndTypes.Rearrangement w₀) : ℝ) ≤
        Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy
          (DATG.Core.TensorPowerAndTypes.empiricalDist hn w₀))) ∧
  -- (6) Engine #44: Uniform Fibre Resampling Lookup Bijection & Exact Entropy Law
  ((∀ {Γ : Type u} {α : Type v} [DecidableEq Γ] (κ : Γ → α),
      Function.Bijective (DATG.Core.TensorPowerAndTypes.FibreTable.lookUp (κ := κ))) ∧
   (∀ {Γ : Type u} {α : Type v} [Fintype Γ] [DecidableEq Γ] [DecidableEq α]
      (κ : Γ → α) (μ : DATG.Core.EntropicLLL.ProbSpace Γ),
      DATG.Core.EntropicLLL.rvEntropy
          (DATG.Core.EntropicLLL.prodProb μ
            (DATG.Core.DPCG.Simplex.uniform (α := DATG.Core.TensorPowerAndTypes.FibreTable κ)))
          (fun z : Γ × DATG.Core.TensorPowerAndTypes.FibreTable κ => (z.1, z.2.1 z.1)) =
        DATG.Core.EntropicLLL.shannonEntropy μ +
          ∑ x : Γ, μ x * Real.log (DATG.Core.TensorPowerAndTypes.fibreCard κ (κ x) : ℝ))) ∧
  -- (7) Engine #44: Conditional Pair Entropy Subadditivity & Real-Valued Fiber Cardinality
  ((∀ {Ω : Type u} {α : Type v} {β : Type w} [Fintype Ω] [Fintype α] [Fintype β]
      (μ : DATG.Core.EntropicLLL.ProbSpace Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → β),
      DATG.Core.EntropicLLL.condEntropy μ (DATG.Core.EntropicLLL.pairRV X Y) Z ≤
        DATG.Core.EntropicLLL.condEntropy μ X Z + DATG.Core.EntropicLLL.condEntropy μ Y Z) ∧
   (∀ {α : Type u} {β : Type v} {f : α → β} {s : Set α} {t : Set β} {x y : ℝ},
      Set.MapsTo f s t → Set.CardLE t x → 0 ≤ y →
      (∀ b ∈ t, Set.CardLE (s ∩ f ⁻¹' {b}) y) → Set.CardLE s (x * y))) ∧
  -- (8) Engine #45: Exact Two-Way Combinatorial-Map Deletion–Contraction Duality
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D) (d₀ : D),
      (DATG.Core.MapContraction.contractEdge M d₀).dualMap = M.dualMap.deleteEdge d₀ ∧
      (M.deleteEdge d₀).dualMap = DATG.Core.MapContraction.contractEdge M.dualMap d₀) ∧
  -- (9) Engine #45: Universal Edge-Contraction Genus Monotonicity & Planarity Heredity
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D) (d₀ : D),
      (DATG.Core.MapContraction.contractEdge M d₀).numEdges + 1 = M.numEdges ∧
      (DATG.Core.MapContraction.contractEdge M d₀).genus ≤ M.genus ∧
      (M.IsPlanarMap → (DATG.Core.MapContraction.contractEdge M d₀).IsPlanarMap)) ∧
  -- (10) Engine #45: Exact Non-Isolated Non-Loop Edge-Contraction Invariants (V' = V-1, F' = F, C' = C, χ' = χ)
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D) (d₀ : D),
      DATG.Core.MapContraction.IsNonLoop M d₀ →
      ¬ DATG.Core.MapContraction.IsIsolatedEdge M d₀ →
      (DATG.Core.MapContraction.contractEdge M d₀).numVertices + 1 = M.numVertices ∧
      (DATG.Core.MapContraction.contractEdge M d₀).numFaces = M.numFaces ∧
      (DATG.Core.MapContraction.contractEdge M d₀).numComps = M.numComps ∧
      (DATG.Core.MapContraction.contractEdge M d₀).eulerChar = M.eulerChar) ∧
  -- (11) Engine #45: Universal Non-Loop Exact Genus & Planarity Equivalence
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D) (d₀ : D),
      DATG.Core.MapContraction.IsNonLoop M d₀ →
      (DATG.Core.MapContraction.contractEdge M d₀).genus = M.genus ∧
      ((DATG.Core.MapContraction.contractEdge M d₀).IsPlanarMap ↔ M.IsPlanarMap)) ∧
  -- (12) Engine #45: Exact Vertex-Orbit Merging Characterization under Non-Loop Contraction
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D) (d₀ : D),
      DATG.Core.MapContraction.IsNonLoop M d₀ →
      ∀ x y : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀},
        (DATG.Core.MapContraction.contractEdge M d₀).vertOf x =
          (DATG.Core.MapContraction.contractEdge M d₀).vertOf y ↔
        M.vertOf x.1 = M.vertOf y.1 ∨
        ((M.vertOf x.1 = M.vertOf d₀ ∨ M.vertOf x.1 = M.vertOf (M.α d₀)) ∧
         (M.vertOf y.1 = M.vertOf d₀ ∨ M.vertOf y.1 = M.vertOf (M.α d₀)))) ∧
  -- (13) Engine #45: Exact Face-Permutation Splicing under Edge Contraction
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D) (d₀ : D),
      (DATG.Core.MapContraction.contractEdge M d₀).φ =
        DATG.Core.PlanarDuality.spliceOutPair M.φ (M.α_ne d₀).symm) ∧
  -- (14) Engine #45: Exact Oriented Combinatorial-Map Deletion–Contraction Duality
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.OrientedCombMap D) (d₀ : D),
      (DATG.Core.MapContraction.contractEdgeOriented M d₀).dualOrientedMap =
        DATG.Core.MapContraction.deleteEdgeOriented M.dualOrientedMap d₀ ∧
      (DATG.Core.MapContraction.deleteEdgeOriented M d₀).dualOrientedMap =
        DATG.Core.MapContraction.contractEdgeOriented M.dualOrientedMap d₀)

/-- **Bundle 15 (`datg_bundle_tensor_types_contraction`)**: Core Engines #44
(`TensorPowerAndTypes`) & #45 (`MapContraction`: `14` flagship theorems). -/
theorem datg_bundle_tensor_types_contraction :
    TensorTypesContractionSpec.{u, v, w} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d h
    exact DATG.Core.TensorPowerAndTypes.le_of_frequently_nat_mul_le_add_log h
  · intro x y c d hx hy h
    exact DATG.Core.TensorPowerAndTypes.le_of_forall_pow_le_pow_mul_exp hx hy h
  · exact ⟨fun h => DATG.Core.TensorPowerAndTypes.le_of_eventually_mul_sq_le h,
           fun h => DATG.Core.TensorPowerAndTypes.le_of_forall_lt_exp h⟩
  · intro α β _ _ _ n f hinv
    exact DATG.Core.TensorPowerAndTypes.card_image_le_of_comp_perm f hinv
  · intro α _ _ n hn w₀
    exact ⟨DATG.Core.TensorPowerAndTypes.exp_entropy_div_le_card_rearrangement hn w₀,
           DATG.Core.TensorPowerAndTypes.card_rearrangement_le_exp_entropy hn w₀⟩
  · exact ⟨fun κ => DATG.Core.TensorPowerAndTypes.bijective_lookUp (κ := κ),
           fun κ μ => DATG.Core.TensorPowerAndTypes.rvEntropy_uniform_fibre_resampling κ μ⟩
  · exact ⟨fun μ X Y Z => DATG.Core.TensorPowerAndTypes.condEntropy_pair_subadd μ X Y Z,
           fun hmaps ht hy hfib => DATG.Core.TensorPowerAndTypes.CardLE.of_fibers hmaps ht hy hfib⟩
  · intro D _ _ M d₀
    exact ⟨DATG.Core.MapContraction.contractEdge_dualMap M d₀,
           DATG.Core.MapContraction.deleteEdge_dualMap M d₀⟩
  · intro D _ _ M d₀
    exact ⟨DATG.Core.MapContraction.contractEdge_numEdges M d₀,
           DATG.Core.MapContraction.contractEdge_genus_le M d₀,
           fun hP => DATG.Core.MapContraction.planar_contractEdge_isPlanar hP d₀⟩
  · intro D _ _ M d₀ hnl hniso
    exact ⟨DATG.Core.MapContraction.contractEdge_numVertices hnl hniso,
           DATG.Core.MapContraction.contractEdge_numFaces hnl hniso,
           DATG.Core.MapContraction.contractEdge_numComps hnl hniso,
           DATG.Core.MapContraction.contractEdge_eulerChar hnl hniso⟩
  · intro D _ _ M d₀ hnl
    exact ⟨DATG.Core.MapContraction.contractEdge_genus_eq hnl,
           DATG.Core.MapContraction.contractEdge_isPlanar_iff hnl⟩
  · intro D _ _ M d₀ hnl x y
    exact DATG.Core.MapContraction.contractEdge_vertOf_eq_iff hnl x y
  · intro D _ _ M d₀
    exact DATG.Core.MapContraction.contractEdge_φ M d₀
  · intro D _ _ M d₀
    exact ⟨DATG.Core.MapContraction.contractEdgeOriented_dual M d₀,
           DATG.Core.MapContraction.deleteEdgeOriented_dual M d₀⟩

/-- **DATG v3.11 Modular Master Showcase**: unified conjunction of `datg_v310_modular_showcase`
with Bundle 15 (`293` flagship theorems across `15` named domain bundles, all `45` Sovereign Core
engines, and all `6` Target pillars). -/
theorem datg_v311_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction⟩

/-- Specification of **Bundle 16 (`datg_bundle_nibble_tournament_asymfive_planar`)**: DATG v3.12
Study #128 & Study #129 Suite — Core Engines #46 (`LinearTripleNibble`) & #47
(`HypergraphNeighborhoodPacking`), Tuza (`FractionalAndTournamentGap`,
`CapThreeFortyNineTwentyFifths`), & ES (`AsymFiveAndWeightedDAG`,
`LocalPaletteAndTwoFoldPlanar`: `37` flagship theorems). -/
abbrev NibbleTournamentAsymFivePlanarSpec : Prop :=
  -- (1) Engine #46 LinearTripleNibble: Finite Linear 3-Uniform Small-Weight Nibble Packing
  (∀ {Row : Type u} {Col : Type v} [Fintype Row] [Fintype Col] [DecidableEq Row] [DecidableEq Col]
      (cols : Row → Finset Col),
      (∀ T : Row, (cols T).card = 3) →
      (∀ T₁ T₂ : Row, T₁ ≠ T₂ → (cols T₁ ∩ cols T₂).card ≤ 1) →
      ∀ (y : Row → ℝ), (∀ T, 0 ≤ y T) →
      (∀ e : Col, DATG.Core.LinearTripleNibble.colLoad cols y e ≤ 1) →
      (∀ T, y T ≤ (1 / 10 ^ 32 : ℝ)) →
      ∃ P : Finset Row,
        (∀ T ∈ P, 0 < y T) ∧
        (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (cols T₁) (cols T₂)) ∧
        (99 / 100 : ℝ) * (∑ T : Row, y T) ≤ (P.card : ℝ)) ∧
  -- (2) Engine #46 LinearTripleNibble: Randomized Padded Interval Block Partition
  (∀ {n : ℕ} (Bset : Finset (Fin n × Fin n)),
      (∀ p ∈ Bset, p.1.1 < p.2.1) → ∀ {L : ℕ}, 2 ≤ L → ∀ {a : ℝ}, 0 < a →
      ∃ blocks : Finset (Finset (Fin n)),
        DATG.Core.LinearTripleNibble.IsIntervalPartition n blocks ∧
        (∑ P ∈ blocks.filter (fun P => 1 < P.card), (P.card : ℝ) ^ 2) ≤
          121 * (L : ℝ) ^ 2 * (Bset.card : ℝ) / a ∧
        ((Bset.filter fun p =>
          DATG.Core.LinearTripleNibble.IsDensePair Bset a p ∧
          DATG.Core.LinearTripleNibble.IsCrossing blocks p).card : ℝ) ≤
          52 * (Bset.card : ℝ) / (L : ℝ)) ∧
  -- (3) Engine #46 LinearTripleNibble: Dyadic Sparse Two-Busy Ordered-Pair Scale Summation
  (∀ {n : ℕ} (Bset Cand : Finset (Fin n × Fin n)),
      (∀ p ∈ Bset, p.1.1 < p.2.1) → Cand ⊆ Bset →
      ∀ {δ b : ℝ}, 0 < δ → 0 < b → ∀ {S_max : ℕ}, 6 / δ ≤ (2 : ℝ) ^ S_max →
      (∀ p ∈ Cand, ∀ l r : ℕ, l ≤ p.1.1 → p.2.1 ≤ r → r < n →
        (DATG.Core.LinearTripleNibble.intervalCount Bset l r : ℝ) ≤
          b * ((r - l + 1 : ℕ) : ℝ) ^ 2) →
      (∀ p ∈ Cand,
        δ * ((p.2.1 - p.1.1 : ℕ) : ℝ) ≤
          ((Bset.filter fun q => q.1 = p.1 ∧ q.2.1 ≤ p.2.1).card : ℝ)) →
      (∀ p ∈ Cand,
        δ * ((p.2.1 - p.1.1 : ℕ) : ℝ) ≤
          ((Bset.filter fun q => q.2 = p.2 ∧ p.1.1 ≤ q.1.1).card : ℝ)) →
      (Cand.card : ℝ) ≤ 108 * (S_max : ℝ) * b * (Bset.card : ℝ) / δ ^ 2) ∧
  -- (4) Engine #47 HypergraphNeighborhoodPacking: Linear Triple Cap-3 Neighborhood-Deletion Packing
  (∀ {Row : Type u} {Col : Type v} [DecidableEq Row] [DecidableEq Col]
      (cols : Row → Finset Col) (F : Finset Row),
      (∀ T ∈ F, (cols T).card = 3) →
      (∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ → (cols T₁ ∩ cols T₂).card ≤ 1) →
      (∀ e : Col, DATG.Core.HypergraphNeighborhoodPacking.colMult cols F e ≤ 3) →
      (∀ T₁ ∈ F, ∀ T₂ ∈ F, ∀ T₃ ∈ F,
        T₁ ≠ T₂ → T₁ ≠ T₃ → T₂ ≠ T₃ →
        ∀ e₁₂ e₁₃ e₂₃ : Col, e₁₂ ≠ e₁₃ → e₁₂ ≠ e₂₃ → e₁₃ ≠ e₂₃ →
        e₁₂ ∈ cols T₁ → e₁₂ ∈ cols T₂ →
        e₁₃ ∈ cols T₁ → e₁₃ ∈ cols T₃ →
        e₂₃ ∈ cols T₂ → e₂₃ ∈ cols T₃ → False) →
      ∀ (w : ℕ → ℕ → ℕ → ℚ),
      (∀ a b c, w a b c = w b a c) →
      (∀ a b c, w a b c = w a c b) →
      (∀ k b₁ c₁ b₂ c₂,
        2 ≤ k → k ≤ 3 → 1 ≤ b₁ → b₁ ≤ 3 → 1 ≤ c₁ → c₁ ≤ 3 →
        1 ≤ b₂ → b₂ ≤ 3 → 1 ≤ c₂ → c₂ ≤ 3 →
        (DATG.Core.HypergraphNeighborhoodPacking.coordGain w k b₁ c₁ -
          DATG.Core.HypergraphNeighborhoodPacking.coordGain w k b₂ c₂) *
          (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) ≥ 0) →
      (∀ a b c a' b' c',
        1 ≤ a' → a' ≤ a → a ≤ 3 → a - a' ≤ 1 →
        1 ≤ b' → b' ≤ b → b ≤ 3 → b - b' ≤ 1 →
        1 ≤ c' → c' ≤ c → c ≤ 3 → c - c' ≤ 1 →
        w a b c +
          (if a' < a then DATG.Core.HypergraphNeighborhoodPacking.coordGain w a b c else 0) +
          (if b' < b then DATG.Core.HypergraphNeighborhoodPacking.coordGain w b a c else 0) +
          (if c' < c then DATG.Core.HypergraphNeighborhoodPacking.coordGain w c a b else 0) ≤
            w a' b' c') →
      (∀ a b c, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ c → c ≤ 3 →
        DATG.Core.HypergraphNeighborhoodPacking.netLoss w a b c ≤ 1) →
      ∃ P : Finset Row,
        DATG.Core.HypergraphNeighborhoodPacking.IsDisjointPacking cols F P ∧
        ∑ T ∈ F, DATG.Core.HypergraphNeighborhoodPacking.tripleWeight w
          (DATG.Core.HypergraphNeighborhoodPacking.colMult cols F) (cols T) ≤ (P.card : ℚ)) ∧
  -- (5) Engine #47 HypergraphNeighborhoodPacking: Triangle-Free Independent Set Bound (3|V| ≤ 5α + |E|)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.CliqueFree 3 →
      3 * Fintype.card V ≤ 5 * DATG.Core.IndependentSets.indepNum G + G.edgeFinset.card) ∧
  -- (6) Engine #47 HypergraphNeighborhoodPacking: Triangle-Free Degree-≤ 2 Matching Bound (2|E| ≤ 5|M|)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.CliqueFree 3 → (∀ v : V, G.degree v ≤ 2) →
      ∃ M : Finset (Sym2 V), DATG.Core.BlossomMatching.IsMatching G M ∧
        2 * G.edgeFinset.card ≤ 5 * M.card) ∧
  -- (7) Target Tuza.FractionalAndTournamentGap: Bounded-Load Defect Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → ∀ (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)) (r : ℕ),
      ((F.filter fun T => DATG.Targets.Tuza.CapThreeCoupledPivot.triLoad D F T ≤ r).card : ℤ) ≤
        ((2 ^ r * Nat.choose (r + 3) 3 : ℕ) : ℤ) *
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F) ∧
  -- (8) Target Tuza.FractionalAndTournamentGap: Global Fractional Oriented Tuza 5ν/3 (Zero Caps)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → ∀ (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F =
        DATG.Targets.Tuza.FractionalAndTournamentGap.nuStarSel D F ∧
      3 * DATG.Targets.Tuza.FractionalAndTournamentGap.nuStarSel D F ≤
        5 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℝ)) ∧
  -- (9) Target Tuza.FractionalAndTournamentGap: All-d Multiplicity-Capped Fractional Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)} {d : ℕ},
      2 ≤ d → DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F d →
      ((3 * d - 2 : ℕ) : ℝ) * DATG.Targets.Tuza.FractionalAndTournamentGap.nuStarSel D F ≤
        ((5 * d - 4 : ℕ) : ℝ) *
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℝ)) ∧
  -- (10) Target Tuza.FractionalAndTournamentGap: Bit-Threshold Cover Rounding (5τ ≤ 9τ*)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      5 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℝ) ≤
        9 * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F) ∧
  -- (11) Target Tuza.FractionalAndTournamentGap: Capped-Dual Exceptional-Family Decomposition
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → ∀ (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      ∃ (E : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D))
        (x : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → ℝ)
        (y : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F} → ℝ),
        E ⊆ F ∧
        (∀ e, 0 ≤ x e) ∧
        (∀ t, 0 ≤ y t ∧ y t ≤ (1 / 10 ^ 32 : ℝ)) ∧
        (∀ e : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D,
          ∑ t : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F},
            (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.selectedMatrix D F t e : ℝ) * y t ≤ 1) ∧
        E.card ≤ 2 * 10 ^ 34 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F ∧
        20 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D (F \ E) ≤
          37 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F ∧
        20 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
          37 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F +
          40 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D E ∧
        (∀ P : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
          DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking D E P →
          P.card = DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D E →
          let Y : ℝ := ∑ t : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F}, y t
          let X : ℝ := ∑ e : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D, x e
          let L_P : ℝ := ∑ t ∈ Finset.univ.filter
            (fun t : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F} =>
              ∃ Q ∈ P, ¬ Disjoint (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D t.1)
                (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D Q)), y t
          (19 / 20 : ℝ) * X ≤ Y - L_P →
          ((DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℤ) -
            (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D E : ℤ)) +
            20 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D E ≤
            20 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tuzaDefect D F)) ∧
  -- (12) Target Tuza.FractionalAndTournamentGap: Dense Oriented Tuza (37/20 + η n²)
  (∀ {η : ℝ}, 0 < η →
      ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
        D.IsOriented → N ≤ Fintype.card V →
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
          (DATG.Targets.Tuza.FractionalAndTournamentGap.toHRDigraph D) : ℝ) ≤
          (37 / 20 : ℝ) * (DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
            (DATG.Targets.Tuza.FractionalAndTournamentGap.toHRDigraph D) : ℝ) +
          η * (Fintype.card V : ℝ) ^ 2) ∧
  -- (13) Target Tuza.FractionalAndTournamentGap: Universal Tournament C₃-Tuza Gap Below 2
  (∃ Q : ℕ, 0 < Q ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
        D.IsTournament →
        Q * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
          (DATG.Targets.Tuza.FractionalAndTournamentGap.toHRDigraph D) +
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
            (DATG.Targets.Tuza.FractionalAndTournamentGap.toHRDigraph D) ≤
          2 * Q * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
            (DATG.Targets.Tuza.FractionalAndTournamentGap.toHRDigraph D)) ∧
  -- (14) Target Tuza.CapThreeFortyNineTwentyFifths: Cap-3 Packing Weight Lower Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F 3 →
      ∑ T ∈ F, DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.packWeight3
        (DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.sortedMult D F T) ≤
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℚ)) ∧
  -- (15) Target Tuza.CapThreeFortyNineTwentyFifths: Joint-Mark Orientation Cover Upper Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F 3 →
      ¬ DATG.Targets.Tuza.CapThreeCoupledPivot.HasBookRow D F →
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℚ) ≤
        ∑ T ∈ F, DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.coverCharge3
          (DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.sortedMult D F T)) ∧
  -- (16) Target Tuza.CapThreeFortyNineTwentyFifths: Selected Oriented Cap-3 Tuza 25τ ≤ 49ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D F 3 →
      25 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        49 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F) ∧
  -- (17) Target Tuza.CapThreeFortyNineTwentyFifths: Full Oriented MultLeThree Tuza 25τ ≤ 49ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → DATG.Targets.Tuza.MultLeThree.MultLeThree D →
      25 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        49 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (18) Target Tuza.CapThreeFortyNineTwentyFifths: Selected Oriented ExactThreeReg Tuza 50τ ≤ 93ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.ExactThreeRegSel D F →
      50 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        93 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F) ∧
  -- (19) Target Tuza.CapThreeFortyNineTwentyFifths: Full Oriented ExactThreeReg Tuza 50τ ≤ 93ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → DATG.Targets.Tuza.MultLeThree.ExactThreeReg D →
      50 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        93 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (20) Target Tuza.CapThreeFortyNineTwentyFifths: 1-Arc-Glued Cap-3 & Width-3 Hierarchy 25τ ≤ 49ν
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.CapThreeCoupledPivot.GluedCapThreeWidthThree D F →
      (∀ F' ⊆ F, 25 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F' ≤
        49 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F') ∧
      (∀ F' ⊆ F, ∀ c : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → ℕ, (∀ e, c e ≤ 1) →
        25 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setTauBin
          (F'.image (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D)) c ≤
        49 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setNuBin
          (F'.image (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D)) c)) ∧
  -- (21) Target ES.AsymFiveAndWeightedDAG: Asymmetric-Only Pricing Inequality
  (∀ {V : Type u} [Fintype V] {D : DATG.Core.HoleRotation.Digraph V}
      (d : DATG.Targets.ES.AsymFiveAndWeightedDAG.MinQKDecomp D) {k : ℕ},
      1 ≤ k → (∀ a ∈ d.A, D.asym.inDeg a ≤ k) →
      ∀ {R₀ : Finset V}, D.IsQuasiKernelOn d.F 2 R₀ →
      (k + 1) * d.E R₀ + k * d.τ R₀ + d.σ R₀ ≤ k * d.y) ∧
  -- (22) Target ES.AsymFiveAndWeightedDAG: Global Quasi-Kernel Trimming Inequality
  (∀ {V : Type u} [Fintype V] {D : DATG.Core.HoleRotation.Digraph V}
      (d : DATG.Targets.ES.AsymFiveAndWeightedDAG.MinQKDecomp D) {Qstar : Finset V},
      D.IsQuasiKernel 2 Qstar →
      (∑ v ∈ d.T ∩ D.closedIn Qstar, (d.w v - 1)) +
        (d.T ∩ D.inNbrsSet Qstar).card + (d.Z \ Qstar).card ≤ d.y) ∧
  -- (23) Target ES.AsymFiveAndWeightedDAG: Parameterized Heavy-Target Lemma on Subset H₀
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V) (w : V → ℕ) (H₀ : Finset V),
      (∀ v ∈ H₀, 2 ≤ w v) → (∀ v ∈ H₀, D.asym.inDegOn H₀ v + w v ≤ 4) →
      let V₃ := H₀.filter (fun v => w v = 3)
      let Cyc := V₃.filter (fun v => Relation.TransGen (D.asym.stepIn V₃) v v)
      let W₃ := V₃ \ Cyc
      let N := H₀ \ Cyc
      ∃ (K_target : Finset V) (orbits : Finset (Finset V)) (r : ℕ),
        K_target ⊆ H₀ ∧
        D.asym.IsAcyclic K_target ∧
        Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id ∧
        orbits.biUnion id = Cyc ∧
        (∀ O ∈ orbits, 3 ≤ O.card) ∧
        4 * r ≤ W₃.card ∧
        (∀ R : Finset V, D.IsIndep R → K_target ⊆ D.closedIn R →
          let L_N := ∑ v ∈ N, (w v - 1)
          let E_N := ∑ v ∈ N ∩ D.closedIn R, (w v - 1)
          let τ_N := (N ∩ D.inNbrsSet R).card
          L_N ≤ E_N + τ_N + r ∧
          2 * W₃.card ≤ E_N ∧
          (∀ O ∈ orbits,
            let E_O := ∑ v ∈ O ∩ D.closedIn R, (w v - 1)
            let τ_O := (O ∩ D.inNbrsSet R).card
            let σ_O := (O ∩ D.inNbrsSet (R ∩ O)).card
            2 * (O.card - 1) ≤ E_O ∧
            (O ⊆ D.closedIn R ∨ (1 ≤ τ_O ∧ 2 ≤ τ_O + σ_O))))) ∧
  -- (24) Target ES.AsymFiveAndWeightedDAG: Unrestricted Δ⁻_asym ≤ 5 ⇒ 2q₂ ≤ |V| (Zero Total-Indegree Cap!)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree →
      (∀ v : V, ((DATG.Targets.ES.AsymmetricIndegreeEight.asymCov D).inN {v}).card ≤ 5) →
      2 * D.q2 ≤ Fintype.card V) ∧
  -- (25) Target ES.AsymFiveAndWeightedDAG: Weighted Random-Order Asymmetric DAG Expectation
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V) (M : Finset V) (a : V → ℝ),
      ∃ N : Finset V, N ⊆ M ∧ D.asym.IsAcyclic N ∧
        ∑ v ∈ M, a v *
          DATG.Targets.ES.AsymFiveAndWeightedDAG.pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v) ≤
          ∑ v ∈ N, a v) ∧
  -- (26) Target ES.AsymFiveAndWeightedDAG: Unconditional Δ⁻ ≤ 6 ⇒ 19q₂ ≤ 10|V| (Digons Allowed)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) →
      19 * D.q2 ≤ 10 * Fintype.card V) ∧
  -- (27) Target ES.AsymFiveAndWeightedDAG: Unconditional Δ⁻ ≤ 7 ⇒ 16q₂ ≤ 9|V| (Digons Allowed)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 7) →
      16 * D.q2 ≤ 9 * Fintype.card V) ∧
  -- (28) Target ES.AsymFiveAndWeightedDAG: Unrestricted Δ⁻_asym ≤ 6 ⇒ 17q₂ ≤ 9|V|
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree →
      (∀ v : V, ((DATG.Targets.ES.AsymmetricIndegreeEight.asymCov D).inN {v}).card ≤ 6) →
      17 * D.q2 ≤ 9 * Fintype.card V) ∧
  -- (29) Target ES.AsymFiveAndWeightedDAG: Unrestricted Δ⁻_asym ≤ 7 ⇒ 62q₂ ≤ 35|V|
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree →
      (∀ v : V, ((DATG.Targets.ES.AsymmetricIndegreeEight.asymCov D).inN {v}).card ≤ 7) →
      62 * D.q2 ≤ 35 * Fintype.card V) ∧
  -- (30) Target ES.AsymFiveAndWeightedDAG: Exact 51-Vertex Oriented & Digon Single-Step Obstruction
  ((DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51HR false).IsOriented ∧
    ((DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51HR true).adj ⟨30, by omega⟩ ⟨34, by omega⟩ ∧
     (DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51HR true).adj ⟨34, by omega⟩ ⟨30, by omega⟩) ∧
    (∀ digon : Bool,
      let D := DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51HR digon
      D.IsSinkFree ∧
      (∀ v : Fin 51, D.inDeg v ≤ 6) ∧
      D.IsQuasiKernel 2 DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Qref ∧
      DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Qref.card = 26 ∧
      2 * DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Qref.card = Fintype.card (Fin 51) + 1 ∧
      D.inNbrsSet DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Qref =
        DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51A ∧
      D.inNbrsSet DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51P =
        DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51A ∧
      Finset.univ \ D.closedIn DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Qref =
        DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51F ∧
      (∀ R₀ : Finset (Fin 51),
        D.IsQuasiKernelOn DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51F 2 R₀ →
        let D₀ := DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51T ∩
          D.closedInOn DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51F R₀
        let E := ∑ v ∈ D₀, (DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51W v - 1)
        let τ := (DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51T ∩
          D.inNbrsOnSet DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51F R₀).card
        let σ := (DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51T ∩
          D.inNbrsOnSet DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51F
            (R₀ ∩ DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51T)).card
        let U := DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
        let Qnew := (DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51P \ U) ∪
          (DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51X \ D.iterClosedIn 2 R₀) ∪ R₀
        let y := DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Z.card +
          (DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51A.card -
            DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51P.card)
        DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Z ⊆ R₀ ∧
        E = 12 ∧ τ = 2 ∧ σ = 2 ∧ U.card = 1 ∧ y = 17 ∧
        6 * E + 5 * τ + σ + U.card = 5 * y ∧
        D.IsQuasiKernel 2 Qnew ∧
        Qnew.card = DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Qref.card) ∧
      D.IsQuasiKernel 2 DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Qopt ∧
      DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Qopt.card = 2 ∧
      Disjoint DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Ball1
        DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Ball2 ∧
      (∀ Q : Finset (Fin 51), D.IsQuasiKernel 2 Q →
        (Q ∩ DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Ball1).Nonempty ∧
        (Q ∩ DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Ball2).Nonempty ∧
        2 ≤ Q.card) ∧
      (DATG.Targets.ES.AsymFiveAndWeightedDAG.obs51Cov digon).q2 = 2)) ∧
  -- (31) Target ES.LocalPaletteAndTwoFoldPlanar: Δ⁻ ≤ 3 Local Color-Order KP Cover (γ_KP ≥ 7/18)
  (∀ {V : Type u} [Fintype V] (H : DATG.Core.HoleRotation.Digraph V),
      (∀ v : V, H.inDeg v ≤ 3) →
      DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProbFn H Finset.univ (fun v =>
        match H.inDeg v with
        | 0 => 1
        | 1 => 28 / 45
        | 2 => 4 / 9
        | _ => 7 / 18) ∧
      DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb H Finset.univ (7 / 18 : ℝ)) ∧
  -- (32) Target ES.LocalPaletteAndTwoFoldPlanar: Δ⁻ ≤ 4 ⇒ v_QK ≤ 11/18 < 19/30 (Arbitrary Digons)
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsSinkFree → (∀ v : V, D.inDeg v ≤ 4) →
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe D (11 / 18 : ℝ) ∧
      ((11 / 18 : ℝ) < 19 / 30) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
          18 * ∑ v ∈ Q, w v ≤ 11 * ∑ v : V, w v) ∧
      (∀ [DecidableEq V] [Nonempty V] [DecidableRel (DATG.Core.Bridges.hrToDPCG D).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2)],
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ 11 / 18)) ∧
  -- (33) Target ES.LocalPaletteAndTwoFoldPlanar: Exact γ_KP(H7tb) = 3/5 Certificate
  ((∀ v : Fin 7, DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.H7tb.inDeg v ≤ 3) ∧
    DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb
      DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.H7tb Finset.univ (3 / 5 : ℝ) ∧
    (∀ K : Finset (Fin 7),
      DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.H7tb.IsKernelPerfect K →
      (K ∩ ({0, 1, 3, 4, 5} : Finset (Fin 7))).card ≤ 3) ∧
    (∀ θ : ℝ,
      DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb
        DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.H7tb Finset.univ θ → θ ≤ 3 / 5)) ∧
  -- (34) Target ES.LocalPaletteAndTwoFoldPlanar: Δ⁻ ≤ 6 Mixed Barriers B & C Global Closure (2q₂ ≤ |V|)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) →
      (let H_D := DATG.Core.Bridges.covToHR D
       ∃ (Q P : Finset V) (ex : V → V) (Bs Cs : Finset (Finset V)),
         H_D.IsQuasiKernel 2 Q ∧
         (∀ Q' : Finset V, H_D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card) ∧
         DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.IsMinimalInCover H_D Q P ∧
         (∀ x ∈ Q \ P, H_D.adj x (ex x) ∧ ex x ∈ Finset.univ \ H_D.closedIn Q) ∧
         (let F := Finset.univ \ H_D.closedIn Q
          let w : V → ℕ := fun v => ((Q \ P).filter (fun x => ex x = v)).card
          let H := F.filter (fun v => 2 ≤ w v)
          let H₀ := H \ (Bs.biUnion id ∪ Cs.biUnion id)
          (∀ B ∈ Bs, B ⊆ H) ∧
          (∀ C ∈ Cs, C ⊆ H) ∧
          Set.PairwiseDisjoint (↑Bs : Set (Finset V)) id ∧
          Set.PairwiseDisjoint (↑Cs : Set (Finset V)) id ∧
          Disjoint (Bs.biUnion id) (Cs.biUnion id) ∧
          (∀ B ∈ Bs, DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.IsBarrierBCopy H_D w B) ∧
          (∀ C ∈ Cs, DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.IsBarrierCCopy H_D w C) ∧
          (∀ v ∈ H₀, H_D.asym.inDegOn H₀ v + w v ≤ 4))) →
      2 * D.q2 ≤ Fintype.card V) ∧
  -- (35) Target ES.LocalPaletteAndTwoFoldPlanar: Two-Fold 9-Coloring ⇒ v_QK ≤ 7/12 & 12q₂ ≤ 7|V|
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V),
      DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.HasTwoFoldNineColoring
        (DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.undirSimpleGraph D) →
      DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb D Finset.univ (5 / 12 : ℝ) ∧
      (∀ [DecidableEq V],
        (DATG.Core.Bridges.hrToCov D).HasCovGe (5 / 12 : ℝ) ∧
        (5 / 12 : ℝ) ≤ (DATG.Core.Bridges.hrToCov D).gammaCov) ∧
      (D.IsSinkFree →
        DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe D (7 / 12 : ℝ) ∧
        (∀ [DecidableEq V], 12 * (DATG.Core.Bridges.hrToCov D).q2 ≤ 7 * Fintype.card V) ∧
        (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
          ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 12 * ∑ v ∈ Q, w v ≤ 7 * ∑ v : V, w v) ∧
        (∀ [DecidableEq V] [Nonempty V] [DecidableRel (DATG.Core.Bridges.hrToDPCG D).adj]
          [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2)]
          [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG D) 2)],
          DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG D) 2 ≤ 7 / 12))) ∧
  -- (36) Target ES.LocalPaletteAndTwoFoldPlanar: Zero-4CT Planar CombMap Two-Fold 9-Coloring
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap →
      DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.HasTwoFoldNineColoring M.toSimpleGraph) ∧
  -- (37) Target ES.LocalPaletteAndTwoFoldPlanar: Zero-4CT Planar Digons ES-QK (v_QK ≤ 7/12, 12q₂ ≤ 7|V|)
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart),
      M.IsPlanarMap → M.IsSimpleMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb
        (DATG.Core.Bridges.covToHR G) Finset.univ (5 / 12 : ℝ) ∧
      G.HasCovGe (5 / 12 : ℝ) ∧
      (5 / 12 : ℝ) ≤ G.gammaCov ∧
      (G.SinkFree →
        DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR G) (7 / 12 : ℝ) ∧
        12 * G.q2 ≤ 7 * Fintype.card M.Vertex ∧
        (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
          ∃ Q : Finset M.Vertex, (DATG.Core.Bridges.covToHR G).IsQuasiKernel 2 Q ∧
            12 * ∑ v ∈ Q, w v ≤ 7 * ∑ v : M.Vertex, w v) ∧
        (∀ [Nonempty M.Vertex] [DecidableRel (DATG.Core.Bridges.covToDPCG G).adj]
          [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)]
          [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)],
          DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG G) 2 ≤ 7 / 12)))

/-- **Bundle 16 (`datg_bundle_nibble_tournament_asymfive_planar`)**: DATG v3.12 Study #128 &
Study #129 Suite — Core Engines #46 (`LinearTripleNibble`) & #47 (`HypergraphNeighborhoodPacking`),
Tuza (`FractionalAndTournamentGap`, `CapThreeFortyNineTwentyFifths`), & ES
(`AsymFiveAndWeightedDAG`, `LocalPaletteAndTwoFoldPlanar`: `37` flagship theorems). -/
theorem datg_bundle_nibble_tournament_asymfive_planar :
    NibbleTournamentAsymFivePlanarSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Row Col _ _ _ _ cols h3 hlin y hy_nn hy_load hy_small
    exact DATG.Core.LinearTripleNibble.linearTriple_smallWeight_packing
      cols h3 hlin y hy_nn hy_load hy_small
  · intro n Bset hB L hL a ha
    exact DATG.Core.LinearTripleNibble.padded_interval_partition Bset hB hL ha
  · intro n Bset Cand hB hCand δ b hδ hb S_max hS hsparse hbusyL hbusyR
    exact DATG.Core.LinearTripleNibble.sparse_pairs_two_busy_bound
      Bset Cand hB hCand hδ hb hS hsparse hbusyL hbusyR
  · intro Row Col _ _ cols F h3 hlin hcap hno6 w hsym12 hsym23 hmono hsuper hloss
    exact DATG.Core.HypergraphNeighborhoodPacking.linearTriple_neighborhood_weight_bound
      cols F h3 hlin hcap hno6 w hsym12 hsym23 hmono hsuper hloss
  · intro V _ _ G htf
    exact DATG.Core.HypergraphNeighborhoodPacking.triangleFree_indepNum_ge_threeV_sub_E_div_five G htf
  · intro V _ _ G htf hdeg
    exact DATG.Core.HypergraphNeighborhoodPacking.degTwo_triangleFree_matching_ge_two_fifths G htf hdeg
  · intro V _ _ D hOr F r
    exact DATG.Targets.Tuza.FractionalAndTournamentGap.bounded_load_defect_bound hOr F r
  · intro V _ _ D hOr F
    exact DATG.Targets.Tuza.FractionalAndTournamentGap.oriented_sel_frac_five_thirds hOr F
  · intro V _ _ D hOr F d hd hmult
    exact DATG.Targets.Tuza.FractionalAndTournamentGap.oriented_sel_frac_of_multCap hOr hd hmult
  · intro V _ _ D F
    exact DATG.Targets.Tuza.FractionalAndTournamentGap.oriented_sel_tau_le_nine_fifths_tauStar D F
  · intro V _ _ D hOr F
    exact DATG.Targets.Tuza.FractionalAndTournamentGap.capped_dual_exceptional_decomp hOr F
  · intro η hη
    exact DATG.Targets.Tuza.FractionalAndTournamentGap.dense_full_oriented_tuza_thirty_seven_twentieths.{u} hη
  · exact DATG.Targets.Tuza.FractionalAndTournamentGap.tournament_universal_tuza_gap.{u}
  · intro V _ _ D F hcap
    exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.capThree_packing_weight_lower_bound hcap
  · intro V _ _ D hOr F hcap hnob
    exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.capThree_jointMark_cover_upper_bound
      hOr hcap hnob
  · intro V _ _ D hOr F hcap
    exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.oriented_multLeThree_sel_tuza_49_25 hOr hcap
  · intro V _ _ D hOr hmult
    exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.oriented_multLeThree_tuza_49_25 hOr hmult
  · intro V _ _ D hOr F hreg
    exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.oriented_exactThreeReg_sel_tuza_93_50 hOr hreg
  · intro V _ _ D hOr hreg
    exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.oriented_exactThreeReg_tuza_93_50 hOr hreg
  · intro V _ _ D hOr F hG
    exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.glued_capThree_and_widthThree_tuza_49_25
      hOr hG
  · intro V _ D d k hk hA R₀ hR₀
    exact d.asym_pricing hk hA hR₀
  · intro V _ D d Qstar hQstar
    exact d.global_trim hQstar
  · intro V _ D w H₀ hw2 hdeg
    exact DATG.Targets.ES.AsymFiveAndWeightedDAG.heavy_target_on_subset D w H₀ hw2 hdeg
  · intro V _ _ D hsf hΔa
    exact DATG.Targets.ES.AsymFiveAndWeightedDAG.asymInDeg_le_five_q2_le_half D hsf hΔa
  · intro V _ D M a
    exact DATG.Targets.ES.AsymFiveAndWeightedDAG.order_dag_expectation D M a
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.AsymFiveAndWeightedDAG.deltaIn_le_six_q2_le_ten_nineteenths D hsf hΔ
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.AsymFiveAndWeightedDAG.deltaIn_le_seven_q2_le_nine_sixteenths D hsf hΔ
  · intro V _ _ D hsf hΔa
    exact DATG.Targets.ES.AsymFiveAndWeightedDAG.asymInDeg_le_six_q2_le_nine_seventeenths D hsf hΔa
  · intro V _ _ D hsf hΔa
    exact DATG.Targets.ES.AsymFiveAndWeightedDAG.asymInDeg_le_seven_q2_le_35_62 D hsf hΔa
  · exact DATG.Targets.ES.AsymFiveAndWeightedDAG.obstruction51_oriented_and_digon
  · intro V _ H hΔ
    exact DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.deltaIn_le_three_kp_cover_seven_eighteenths
      H hΔ
  · intro V _ D hsf hΔ
    exact DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.deltaIn_le_four_vQK_le_eleven_eighteenths
      D hsf hΔ
  · exact DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.H7tb_gammaKP_eq_three_fifths
  · intro V _ _ D hsf hΔ hdecomp
    exact DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.deltaIn_le_six_mixed_barriers_BC_q2_le_half
      D hsf hΔ hdecomp
  · intro V _ D hcol
    exact DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.twoFoldNineColorable_es_qk_seven_twelfths
      D hcol
  · intro D _ _ M hP
    exact DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.planar_combMap_hasTwoFoldNineColoring M hP
  · intro Dart _ _ M hP hS G hsub
    exact DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar.planar_digons_es_qk_seven_twelfths
      M hP hS G hsub

/-- **DATG v3.12 Modular Master Showcase**: unified conjunction of `datg_v311_modular_showcase`
with Bundle 16 (`330` flagship theorems across `16` named domain bundles, all `47` Sovereign Core
engines, and all `6` Target pillars). -/
theorem datg_v312_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} ∧
    NibbleTournamentAsymFivePlanarSpec.{u, v} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction,
   datg_bundle_nibble_tournament_asymfive_planar⟩

/-- Specification of **Bundle 17 (`datg_bundle_discharging_frontier_bt_and_rounding`)**: DATG v4.0
Suite — Sovereign Core Engine #48 (`Discharging`), Undirected Tuza Frontier (`UndirectedFrontier`),
Oriented Potential Rounding `25τ ≤ 42τ*` & Cap-3 `23τ ≤ 45ν` (`PotentialRoundingFortyTwo`),
NEW 7th Target Pillar Bermond–Thomassen (`BT`), SNC Two-Seymour & Sullivan
(`TwoSeymourAndSullivan`), Unconditional ES-QK Reselection (`UnconditionalSixReselection`),
NL Zero-Borodin Order & Tight-Core Mixtures (`TightCoreAndOrderBounds`), and CH Second-Subdiagonal
Out-Modules (`SecondSubdiagonalOutModules`: `64` flagship theorems). -/
abbrev DischargingFrontierBTAndRoundingSpec : Prop :=
  -- (1) Engine #48 Discharging: Exact Skew-Flow Charge Conservation
  (∀ {V : Type u} {R : Type v} [Fintype V]
      [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
      (init : V → R) (flow : V → V → R),
      (∀ u v : V, flow u v + flow v u = 0) →
      ∑ v : V, DATG.Core.Discharging.finalChargeOfFlow init flow v = ∑ v : V, init v) ∧
  -- (2) Engine #48 Discharging: Unified (a, b)-Euler Planar Vertex–Face Ledger
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D),
      Nonempty D → M.IsPlanarMap → ∀ {a : ℤ}, 0 ≤ a → ∀ b : ℤ,
      (∑ v : M.Vertex, ((a - b) * (M.vertexDeg v : ℤ) - 2 * a)) +
      (∑ f : M.Face, (b * (M.faceDeg f : ℤ) - 2 * a)) ≤ -4 * a) ∧
  -- (3) Engine #48 Discharging: Pure-Kernel 3-Bucket Ring-Word Certificate (d = 5)
  (DATG.Core.Discharging.checkAllRingWords 3
      (fun w : DATG.Core.Discharging.RingWord 3 5 =>
        !DATG.Core.Discharging.admissible3Deg5 w ||
        decide (0 ≤ DATG.Core.Discharging.minFinalScaled3Deg5 w)) = true) ∧
  -- (4) Engine #48 Discharging: Pure-Kernel 3-Bucket Ring-Word Certificate (d = 6)
  (DATG.Core.Discharging.checkAllRingWords 3
      (fun w : DATG.Core.Discharging.RingWord 3 6 =>
        !DATG.Core.Discharging.admissible3Deg6 w ||
        decide (0 ≤ DATG.Core.Discharging.minFinalScaled3Deg6 w)) = true) ∧
  -- (5) Engine #48 Discharging: Pure-Kernel 3-Bucket Ring-Word Certificate (d = 7)
  (DATG.Core.Discharging.checkAllRingWords 3
      (fun w : DATG.Core.Discharging.RingWord 3 7 =>
        !DATG.Core.Discharging.admissible3Deg7 w ||
        decide (0 ≤ DATG.Core.Discharging.minFinalScaled3Deg7 w)) = true) ∧
  -- (6) Engine #48 Discharging: Exact Admissible Ring-Word Total (57 + 94 + 863 = 1014)
  (DATG.Core.Discharging.countAllRingWords 3 DATG.Core.Discharging.admissible3Deg5 +
   DATG.Core.Discharging.countAllRingWords 3 DATG.Core.Discharging.admissible3Deg6 +
   DATG.Core.Discharging.countAllRingWords 3 DATG.Core.Discharging.admissible3Deg7 = 1014) ∧
  -- (7) Engine #48 Discharging: All-d ≥ 8 Donor Cyclic Slot-Shift Amortization
  (∀ {m : ℕ} (_hm : 8 ≤ m)
      (b : Fin m → Fin 3) (isBonus : Fin m → Bool) (s : Fin m → ℤ),
      (∀ k : Fin m, isBonus k = true → b k = 0) →
      (∀ k : Fin m, isBonus k = true →
        b ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 2) →
      (∀ k : Fin m,
        s k ≤ if b k = 0 then (if isBonus k then 12 else 6)
              else if b k = 1 then 3 else 0) →
      0 ≤ 24 * ((m : ℤ) - 6) - ∑ k : Fin m, s k) ∧
  -- (8) Engine #48 Discharging: Planar Vacated-Disk Quotient Reducibility
  (∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap →
      ∀ (Del : Finset M.Vertex), Del.Nonempty → ∀ (es : List D),
      (∀ d ∈ es, M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del) →
      (∀ x y : M.Vertex, x ∉ Del → y ∉ Del →
        DATG.Core.Discharging.dartListEqv M es x y → ¬ M.toSimpleGraph.Adj x y) →
      ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : DATG.Core.PlanarDuality.CombMap D')
        (π : DATG.Core.Discharging.GraphHom
          (DATG.Core.Discharging.inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del})
          M'.toSimpleGraph),
        M'.IsPlanarMap ∧
        M'.numVertices ≤ M.numVertices - Del.card ∧
        M'.numVertices < M.numVertices ∧
        (∀ a b : {v : M.Vertex // v ∉ Del}, M.toSimpleGraph.Adj a.1 b.1 →
          M'.toSimpleGraph.Adj (π a) (π b)) ∧
        (∀ a b : {v : M.Vertex // v ∉ Del},
          DATG.Core.Discharging.dartListEqv M es a.1 b.1 → π a = π b)) ∧
  -- (9) Engine #48 Discharging: Algebraic Jordan Simple-Dicycle Dual-Dicut Separation
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (M : DATG.Core.PlanarDuality.CombMap D),
      M.numComps = 1 → M.IsPlanarMap →
      ∀ {m : ℕ} (_hm : 1 ≤ m) (c : Fin m → D),
      (∀ k : Fin m,
        M.vertOf (M.α (c k)) = M.vertOf (c ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) →
      Function.Injective (fun k => M.vertOf (c k)) →
      (∀ i j : Fin m, c i ≠ M.α (c j)) →
      ∃ U : Finset M.Face,
        (∀ k : Fin m, M.faceOf (c k) ∈ U ∧ M.faceOf (M.α (c k)) ∉ U) ∧
        (∀ x : D, (∀ k : Fin m, x ≠ c k) → (∀ k : Fin m, M.α x ≠ c k) →
          (M.faceOf x ∈ U ↔ M.faceOf (M.α x) ∈ U)) ∧
        (∀ x y : D, M.vertOf x = M.vertOf y → (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
          (M.faceOf x ∈ U ↔ M.faceOf y ∈ U)) ∧
        (∀ x y : D, (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
          (∀ k : Fin m, M.vertOf y ≠ M.vertOf (c k)) →
          M.faceOf x ∈ U → M.faceOf y ∉ U →
          M.vertOf x ≠ M.vertOf y ∧ ¬ M.toSimpleGraph.Adj (M.vertOf x) (M.vertOf y))) ∧
  -- (10) Target Tuza.UndirectedFrontier: All 4-Degenerate Hereditary Undirected Tuza (τ ≤ 2ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      DATG.Targets.Tuza.UndirectedFrontier.IsKDegenerate G 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        2 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (11) Target Tuza.UndirectedFrontier: All 8-Degenerate K₄-Free Hereditary Undirected Tuza
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      DATG.Targets.Tuza.UndirectedFrontier.IsKDegenerate G 8 →
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        2 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (12) Target Tuza.UndirectedFrontier: All 9-Degenerate K₄-Free Cap-3 Hereditary Undirected Tuza
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      DATG.Targets.Tuza.UndirectedFrontier.IsKDegenerate G 9 →
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      DATG.Targets.Tuza.UndirectedFrontier.UndirMultCap G H 3 →
      DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        2 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (13) Target Tuza.UndirectedFrontier: K₄-Free Conflict C₅ Forces Wheel W₅
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {t : Fin 5 → DATG.Targets.Tuza.UndirectedFrontier.UndirTri G},
      Function.Injective t →
      ∀ {e : Fin 5 → Sym2 V}, Function.Injective e →
      (∀ i : Fin 5,
        e i ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges (t i) ∧
        e i ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges
          (t ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)) →
      ∃ (hub : V) (rim : Fin 5 → V),
        Function.Injective rim ∧
        (∀ i : Fin 5, rim i ≠ hub) ∧
        (∀ i : Fin 5, e i = s(hub, rim i)) ∧
        (∀ i : Fin 5,
          (t ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 =
            {hub, rim i, rim ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩})) ∧
  -- (14) Target Tuza.UndirectedFrontier: Global K₄-Free Undirected Fractional Tuza (3ν* ≤ 5ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G H =
        DATG.Targets.Tuza.UndirectedFrontier.nuStarUndir G H ∧
      3 * DATG.Targets.Tuza.UndirectedFrontier.nuStarUndir G H ≤
        5 * (DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H : ℝ)) ∧
  -- (15) Target Tuza.UndirectedFrontier: All-d Multiplicity-Capped K₄-Free Fractional Tuza
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)} {d : ℕ},
      2 ≤ d → DATG.Targets.Tuza.UndirectedFrontier.UndirMultCap G H d →
      ((3 * d - 2 : ℕ) : ℝ) * DATG.Targets.Tuza.UndirectedFrontier.nuStarUndir G H ≤
        ((5 * d - 4 : ℕ) : ℝ) * (DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H : ℝ)) ∧
  -- (16) Target Tuza.UndirectedFrontier: Unrestricted Cap-2 Undirected Tuza (τ ≤ 2ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      DATG.Targets.Tuza.UndirectedFrontier.UndirMultCap G H 2 →
      DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        2 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (17) Target Tuza.UndirectedFrontier: Cap-2 K₄-Free Undirected Tuza (2τ ≤ 3ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)},
      DATG.Targets.Tuza.UndirectedFrontier.UndirMultCap G H 2 →
      2 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        3 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (18) Target Tuza.UndirectedFrontier: Cap-2 K₄-Free W₅-Free Undirected Tuza (7τ ≤ 10ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)},
      DATG.Targets.Tuza.UndirectedFrontier.UndirMultCap G H 2 →
      DATG.Targets.Tuza.UndirectedFrontier.W5Free G H →
      7 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        10 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (19) Target Tuza.UndirectedFrontier: Cap-3 K₄-Free Neighborhood-Deletion Packing Floor
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)},
      DATG.Targets.Tuza.UndirectedFrontier.UndirMultCap G H 3 →
      617603 * H.card ≤ 2770625 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H ∧
      2 * H.card ≤ 9 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H ∧
      9 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        50 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (20) Target Tuza.PotentialRoundingFortyTwo: Affine Signed-Potential Rounding (4τ ≤ 7τ*)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      4 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℝ) ≤
        7 * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F) ∧
  -- (21) Target Tuza.PotentialRoundingFortyTwo: Hybrid Finite-Alphabet Rounding (135τ ≤ 226τ*)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      135 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℝ) ≤
        226 * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F) ∧
  -- (22) Target Tuza.PotentialRoundingFortyTwo: Hybrid Finite-Alphabet Rounding (250τ ≤ 419τ*)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      250 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℝ) ≤
        419 * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F) ∧
  -- (23) Target Tuza.PotentialRoundingFortyTwo: Headline Potential Rounding (25τ ≤ 42τ*)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      25 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℝ) ≤
        42 * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F) ∧
  -- (24) Target Tuza.PotentialRoundingFortyTwo: Dense Oriented Tuza (43/25 + η n²)
  (∀ {η : ℝ}, 0 < η →
      ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
        D.IsOriented → N ≤ Fintype.card V →
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D : ℝ) ≤
          (43 / 25 : ℝ) * (DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D : ℝ) +
          η * (Fintype.card V : ℝ) ^ 2) ∧
  -- (25) Target Tuza.PotentialRoundingFortyTwo: α-Packing-Dense Oriented Tuza Gap Below 2
  (∀ {α : ℝ}, 0 < α →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
          D.IsOriented →
          α * (Fintype.card V : ℝ) ^ 2 ≤
            (DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D : ℝ) →
          (DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D : ℝ) ≤
            (2 - ε) * (DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D : ℝ)) ∧
  -- (26) Target Tuza.PotentialRoundingFortyTwo: Sharpened Oriented MultLeThree Tuza (23τ ≤ 45ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → DATG.Targets.Tuza.MultLeThree.MultLeThree D →
      23 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 D ≤
        45 * DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 D) ∧
  -- (27) Target Tuza.PotentialRoundingFortyTwo: 1-Arc-Glued Cap-3 & Width-3 Hierarchy (23τ ≤ 45ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented → ∀ {F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)},
      DATG.Targets.Tuza.CapThreeCoupledPivot.GluedCapThreeWidthThree D F →
      (∀ F' ⊆ F, 23 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F' ≤
        45 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F') ∧
      (∀ F' ⊆ F, ∀ c : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → ℕ, (∀ e, c e ≤ 1) →
        23 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setTauBin
          (F'.image (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D)) c ≤
        45 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setNuBin
          (F'.image (DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D)) c)) ∧
  -- (28) Target Tuza.PotentialRoundingFortyTwo: Abstract H₁₀ (τ*/ν = 4/3) Non-Orientability Separation
  ((DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10System.card = 10) ∧
    (∀ r : Fin 10, (DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r).card = 3) ∧
    (∀ r₁ r₂ : Fin 10, r₁ ≠ r₂ →
      (DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r₁ ∩
        DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r₂).card ≤ 1) ∧
    (∀ c : Fin 14, DATG.Core.HypergraphNeighborhoodPacking.colMult
      DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols Finset.univ c ≤ 3) ∧
    (∀ r₁ r₂ r₃ : Fin 10, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      ∀ c₁₂ c₁₃ c₂₃ : Fin 14, c₁₂ ≠ c₁₃ → c₁₂ ≠ c₂₃ → c₁₃ ≠ c₂₃ →
        c₁₂ ∈ DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r₁ →
        c₁₂ ∈ DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r₂ →
        c₁₃ ∈ DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r₁ →
        c₁₃ ∈ DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r₃ →
        c₂₃ ∈ DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r₂ →
        c₂₃ ∈ DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r₃ → False) ∧
    DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setNu
      DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10System = 3 ∧
    DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.setTau
      DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10System = 4 ∧
    DATG.Core.TotalUnimodularity.tauStar
      DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Matrix (fun _ => 1) (fun _ => 1) = 4 ∧
    DATG.Core.TotalUnimodularity.nuStar
      DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Matrix (fun _ => 1) (fun _ => 1) = 4 ∧
    (∀ (V : Type u) [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented →
      ¬ ∃ (fArc : Fin 14 → DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D)
          (fTri : Fin 10 → DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D),
        Function.Injective fArc ∧ Function.Injective fTri ∧
        ∀ r : Fin 10, ∀ c : Fin 14,
          c ∈ DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r ↔
            DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc D (fTri r) (fArc c))) ∧
  -- (29) Target BT (7th Pillar): General Bermond–Thomassen k = 2 (δ⁺ ≥ 3, Digons Allowed)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 3 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D 2) ∧
  -- (30) Target BT: Sharp Planar δ⁺ ≥ 5 Six-Digon Theorem (ν_cyc ≥ 6)
  (∀ {D_dart : Type u} [Fintype D_dart] [DecidableEq D_dart]
      (M : DATG.Core.PlanarDuality.CombMap D_dart),
      M.IsPlanarMap → M.IsSimpleMap → ∀ [Nonempty M.Vertex]
      {D : DATG.Core.Coverage.Digraph M.Vertex},
      DATG.Targets.BT.underlyingGraph D ≤ M.toSimpleGraph →
      (∀ v : M.Vertex, 5 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D 6) ∧
  -- (31) Target BT: Sharpness of Six-Digon Bound on Bidirected Planar Icosahedron
  (DATG.Targets.BT.icosahedronMap.IsPlanarMap ∧
    DATG.Targets.BT.icosahedronMap.IsSimpleMap ∧
    (∀ v : Fin 12, DATG.Core.DirectedConnectivity.outDeg DATG.Targets.BT.icosahedronBidir v = 5) ∧
    DATG.Targets.BT.HasKDisjointDirCycles DATG.Targets.BT.icosahedronBidir 6 ∧
    ¬ DATG.Targets.BT.HasKDisjointDirCycles DATG.Targets.BT.icosahedronBidir 7 ∧
    DATG.Targets.BT.vcycNum DATG.Targets.BT.icosahedronBidir = 6) ∧
  -- (32) Target BT: Unconditional All-k Bermond–Thomassen on Planar Digraphs (Digons Allowed)
  (∀ {D_dart : Type u} [Fintype D_dart] [DecidableEq D_dart]
      (M : DATG.Core.PlanarDuality.CombMap D_dart),
      M.IsPlanarMap → M.IsSimpleMap → ∀ [Nonempty M.Vertex]
      {D : DATG.Core.Coverage.Digraph M.Vertex},
      DATG.Targets.BT.underlyingGraph D ≤ M.toSimpleGraph →
      ∀ {k : ℕ}, 1 ≤ k →
      (∀ v : M.Vertex, 2 * k - 1 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
  -- (33) Target BT: Unconditional All-k Bermond–Thomassen on Toroidal Digraphs (genus ≤ 1)
  (∀ {D_dart : Type u} [Fintype D_dart] [DecidableEq D_dart]
      (M : DATG.Core.PlanarDuality.CombMap D_dart),
      M.genus ≤ 1 → M.IsSimpleMap → ∀ [Nonempty M.Vertex]
      {D : DATG.Core.Coverage.Digraph M.Vertex},
      DATG.Targets.BT.underlyingGraph D ≤ M.toSimpleGraph →
      ∀ {k : ℕ}, 1 ≤ k →
      (∀ v : M.Vertex, 2 * k - 1 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
  -- (34) Target BT: Unconditional All-k Bermond–Thomassen on K₅-Minor-Free Digraphs (Mader)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      DATG.Targets.BT.K5MinorFree (DATG.Targets.BT.underlyingGraph D) →
      ∀ {k : ℕ}, 1 ≤ k →
      (∀ v : V, 2 * k - 1 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
  -- (35) Target BT: Unconditional All-k Bermond–Thomassen on Partial 3-Trees (Digons Allowed)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      DATG.Core.DirectedTreewidth.IsPartialKTree (DATG.Targets.BT.underlyingGraph D) 3 →
      ∀ {k : ℕ}, 1 ≤ k →
      (∀ v : V, 2 * k - 1 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
  -- (36) Target BT: Unconditional All-k Bermond–Thomassen on Oriented Partial 5-Trees
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      (∀ u v : V, D.adj u v → ¬ D.adj v u) →
      DATG.Core.DirectedTreewidth.IsPartialKTree (DATG.Targets.BT.underlyingGraph D) 5 →
      ∀ {k : ℕ}, 1 ≤ k →
      (∀ v : V, 2 * k - 1 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
  -- (37) Target BT: Exact 2× Integrality Gap & δ⁺ = 3 Sharpness on Eulerian Planar Octahedron
  (DATG.Targets.BT.octahedronMap.IsPlanarMap ∧
    DATG.Targets.BT.octahedronMap.IsSimpleMap ∧
    (∀ u v : Fin 6, DATG.Targets.BT.octahedronEulerian.adj u v →
      ¬ DATG.Targets.BT.octahedronEulerian.adj v u) ∧
    (∀ v : Fin 6,
      DATG.Core.DirectedConnectivity.outDeg DATG.Targets.BT.octahedronEulerian v = 2 ∧
      DATG.Core.DirectedConnectivity.inDeg DATG.Targets.BT.octahedronEulerian v = 2) ∧
    DATG.Targets.BT.HasKDisjointDirCycles DATG.Targets.BT.octahedronEulerian 1 ∧
    ¬ DATG.Targets.BT.HasKDisjointDirCycles DATG.Targets.BT.octahedronEulerian 2 ∧
    DATG.Targets.BT.vcycNum DATG.Targets.BT.octahedronEulerian = 1 ∧
    DATG.Core.CyclePacking.nuCycStar DATG.Targets.BT.octahedronEulerian = 2) ∧
  -- (38) Target SNC.TwoSeymourAndSullivan: Planar Sink-Free Two-Seymour-Vertices Theorem
  (∀ {D_dart : Type u} [Fintype D_dart] [DecidableEq D_dart]
      (M : DATG.Core.PlanarDuality.CombMap D_dart),
      M.IsPlanarMap → M.IsSimpleMap → ∀ [Nonempty M.Vertex]
      {D : DATG.Core.Coverage.Digraph M.Vertex},
      DATG.Targets.SNC.TwoSeymourAndSullivan.underlyingGraph D ≤ M.toSimpleGraph →
      D.SinkFree → DATG.Core.GaloisResidual.IsOriented D →
      2 ≤ (Finset.univ.filter (DATG.Targets.SNC.TwoSeymourAndSullivan.IsSeymourVertex D)).card) ∧
  -- (39) Target SNC.TwoSeymourAndSullivan: Planar δ⁺ ≥ 2 Six-Seymour-Vertices Theorem
  (∀ {D_dart : Type u} [Fintype D_dart] [DecidableEq D_dart]
      (M : DATG.Core.PlanarDuality.CombMap D_dart),
      M.IsPlanarMap → M.IsSimpleMap → ∀ [Nonempty M.Vertex]
      {D : DATG.Core.Coverage.Digraph M.Vertex},
      DATG.Targets.SNC.TwoSeymourAndSullivan.underlyingGraph D ≤ M.toSimpleGraph →
      (∀ v : M.Vertex, 2 ≤ (D.outN {v}).card) → DATG.Core.GaloisResidual.IsOriented D →
      6 ≤ (Finset.univ.filter (DATG.Targets.SNC.TwoSeymourAndSullivan.IsSeymourVertex D)).card) ∧
  -- (40) Target SNC.TwoSeymourAndSullivan: K₅-Minor-Free Sink-Free Two-Seymour-Vertices Theorem
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Targets.SNC.TwoSeymourAndSullivan.K5MinorFree
        (DATG.Targets.SNC.TwoSeymourAndSullivan.underlyingGraph D) →
      D.SinkFree → DATG.Core.GaloisResidual.IsOriented D →
      2 ≤ (Finset.univ.filter (DATG.Targets.SNC.TwoSeymourAndSullivan.IsSeymourVertex D)).card) ∧
  -- (41) Target SNC.TwoSeymourAndSullivan: Partial 3-Tree Sink-Free Two-Seymour-Vertices Theorem
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Targets.SNC.TwoSeymourAndSullivan.underlyingGraph D) 3 →
      D.SinkFree → DATG.Core.GaloisResidual.IsOriented D →
      2 ≤ (Finset.univ.filter (DATG.Targets.SNC.TwoSeymourAndSullivan.IsSeymourVertex D)).card) ∧
  -- (42) Target SNC.TwoSeymourAndSullivan: Multi-Terminal-SCC Seymour Vertices Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.IsOriented D →
      (DATG.Targets.SNC.TwoSeymourAndSullivan.terminalSCCs D).card ≤
        (Finset.univ.filter (DATG.Targets.SNC.TwoSeymourAndSullivan.IsSeymourVertex D)).card) ∧
  -- (43) Target SNC.TwoSeymourAndSullivan: Real-Weighted Sub-Balanced Sullivan Theorem
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.IsOriented D →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      ∀ {w_in : V → ℝ}, (∀ v : V, w_in v ≤ ∑ x ∈ D.outN {v}, w x) →
      ∃ v : V, w_in v ≤ ∑ y ∈ DATG.Core.GaloisResidual.secondOutN D v, w y) ∧
  -- (44) Target SNC.TwoSeymourAndSullivan: All-Degree Eulerian Sullivan Theorem
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.IsOriented D →
      (∀ v : V, (D.inN {v}).card ≤ (D.outN {v}).card) →
      (∀ v : V, (D.inN {v}).card = (D.outN {v}).card) ∧
      ∃ v : V, DATG.Targets.SNC.TwoSeymourAndSullivan.IsSullivanVertex D v) ∧
  -- (45) Target SNC.TwoSeymourAndSullivan: Perron-Spectral SNC on Strongly Connected Digraphs
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      2 ≤ Fintype.card V → DATG.Core.GaloisResidual.IsOriented D → D.IsStronglyConnected →
      ∃ w : V → ℝ,
        (∀ v : V, 0 < w v) ∧
        (∑ v : V, w v = 1) ∧
        0 < DATG.Core.SpectralPerron.perronRoot (DATG.Core.SpectralPerron.adjMatrix D) ∧
        (DATG.Core.SpectralPerron.adjMatrix D) *ᵥ w =
          DATG.Core.SpectralPerron.perronRoot (DATG.Core.SpectralPerron.adjMatrix D) • w ∧
        ∃ v : V, DATG.Core.SpectralPerron.perronRoot (DATG.Core.SpectralPerron.adjMatrix D) * w v ≤
          ∑ y ∈ DATG.Core.GaloisResidual.secondOutN D v, w y) ∧
  -- (46) Target SNC.TwoSeymourAndSullivan: Oriented Split Sullivan (Source Core or |Y| ≤ 3)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V} {Y X : Finset V},
      DATG.Targets.SNC.TwoSeymourAndSullivan.IsOrientedSplit D Y X →
      (Y = ∅ ∨ (∃ y₀ ∈ Y, ∀ y ∈ Y, ¬ D.adj y y₀) ∨ Y.card ≤ 3) →
      ∃ v : V, DATG.Targets.SNC.TwoSeymourAndSullivan.IsSullivanVertex D v) ∧
  -- (47) Target SNC.TwoSeymourAndSullivan: Explicit 12-Vertex Split Core-Sullivan Refutation
  (DATG.Targets.SNC.TwoSeymourAndSullivan.IsOrientedSplit
      DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph
      DATG.Targets.SNC.TwoSeymourAndSullivan.split12Y
      DATG.Targets.SNC.TwoSeymourAndSullivan.split12X ∧
    DATG.Targets.SNC.TwoSeymourAndSullivan.split12Y.card = 4 ∧
    DATG.Targets.SNC.TwoSeymourAndSullivan.split12X.card = 8 ∧
    (∀ v : Fin 12,
      1 ≤ (DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph.inN {v}).card) ∧
    (DATG.Core.GaloisResidual.secondOutN
      DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph 0).card + 1 =
      (DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph.inN {0}).card ∧
    (DATG.Core.GaloisResidual.secondOutN
      DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph 1).card + 2 =
      (DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph.inN {1}).card ∧
    (DATG.Core.GaloisResidual.secondOutN
      DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph 2).card + 2 =
      (DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph.inN {2}).card ∧
    (DATG.Core.GaloisResidual.secondOutN
      DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph 3).card + 1 =
      (DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph.inN {3}).card ∧
    (∀ y ∈ DATG.Targets.SNC.TwoSeymourAndSullivan.split12Y,
      ¬ DATG.Targets.SNC.TwoSeymourAndSullivan.IsSullivanVertex
        DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph y) ∧
    (∃ x ∈ DATG.Targets.SNC.TwoSeymourAndSullivan.split12X,
      DATG.Targets.SNC.TwoSeymourAndSullivan.IsSullivanVertex
        DATG.Targets.SNC.TwoSeymourAndSullivan.split12Digraph x)) ∧
  -- (48) Target ES.UnconditionalSixReselection: Unconditional Δ⁻ ≤ 6 ⇒ 1785 q₂ ≤ 926 |V|
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) →
      1785 * D.q2 ≤ 926 * Fintype.card V) ∧
  -- (49) Target ES.UnconditionalSixReselection: Unconditional Δ⁻ ≤ 7 ⇒ 9071 q₂ ≤ 5040 |V|
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 7) →
      9071 * D.q2 ≤ 5040 * Fintype.card V) ∧
  -- (50) Target ES.UnconditionalSixReselection: Zero-4CT Planar Δ⁻ ≤ 3 ⇒ v_QK ≤ 34 / 63
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart),
      M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      G.SinkFree → (∀ v : M.Vertex, (G.inN {v}).card ≤ 3) →
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR G) (34 / 63 : ℝ) ∧
      63 * G.q2 ≤ 34 * Fintype.card M.Vertex ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (DATG.Core.Bridges.covToHR G).IsQuasiKernel 2 Q ∧
          63 * ∑ v ∈ Q, w v ≤ 34 * ∑ v : M.Vertex, w v) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (DATG.Core.Bridges.covToDPCG G).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)],
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG G) 2 ≤ 34 / 63)) ∧
  -- (51) Target ES.UnconditionalSixReselection: Zero-4CT Planar Δ⁻ ≤ 2 Independent-Set Trace ≤ 155 / 378
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart),
      M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      (∀ v : M.Vertex, (G.inN {v}).card ≤ 2) →
      ∀ (S : Finset M.Vertex), (DATG.Core.Bridges.covToHR G).IsIndep S →
      ∀ (ex : M.Vertex → M.Vertex),
      (∀ v : M.Vertex, (DATG.Core.Bridges.covToHR G).adj v (ex v)) →
      DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb
        (DATG.Core.Bridges.covToHR G) (S.image ex) (223 / 378 : ℝ) ∧
      ∃ ν : Finset M.Vertex → ℝ,
        DATG.Core.HoleRotation.Digraph.IsProbDist
          ((DATG.Core.Bridges.covToHR G).qkFinset 2) ν ∧
        ∀ s ∈ S,
          ∑ Q ∈ (DATG.Core.Bridges.covToHR G).qkFinset 2, (if s ∈ Q then ν Q else 0) ≤
            155 / 378) ∧
  -- (52) Target ES.UnconditionalSixReselection: Zero-4CT Planar Δ⁻ ≤ 2 ⇒ v_QK ≤ 1 / 2
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart),
      M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      G.SinkFree → (∀ v : M.Vertex, (G.inN {v}).card ≤ 2) →
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR G) (1 / 2 : ℝ) ∧
      2 * G.q2 ≤ Fintype.card M.Vertex ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (DATG.Core.Bridges.covToHR G).IsQuasiKernel 2 Q ∧
          2 * ∑ v ∈ Q, w v ≤ ∑ v : M.Vertex, w v) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (DATG.Core.Bridges.covToDPCG G).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)],
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG G) 2 ≤ 1 / 2)) ∧
  -- (53) Target ES.UnconditionalSixReselection: Oriented C₄ Sharpness (Δ⁻ = 1, v_QK ≥ 1 / 2)
  (let C4 : DATG.Core.HoleRotation.Digraph (Fin 4) :=
      { adj := fun u v => v.val = (u.val + 1) % 4
        loopless := fun u h => by have := u.isLt; omega };
    C4.IsSinkFree ∧
    (∀ u v : Fin 4, C4.adj u v → ¬ C4.adj v u) ∧
    (∀ v : Fin 4, C4.inDeg v = 1) ∧
    (∀ Q : Finset (Fin 4), C4.IsQuasiKernel 2 Q → 2 ≤ Q.card) ∧
    (∀ θ : ℝ, DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe C4 θ → (1 / 2 : ℝ) ≤ θ)) ∧
  -- (54) Target NL.TightCoreAndOrderBounds: Nonplanar Δ ≤ 5 ⇒ vecChiF ≤ 12 / 5 (Zero Borodin/4CT)
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → (∀ v : V, D.totDeg v ≤ 5) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (5 / 12) ∧ D.HasFracAcyclicCover (12 / 5)) ∧
  -- (55) Target NL.TightCoreAndOrderBounds: Unbounded-Δ avgDeg < 120 / 23 ⇒ α_acyc > 2|V| / 5
  (∀ {V : Type u} [Fintype V] [Nonempty V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → DATG.Targets.NL.TightCoreAndOrderBounds.avgDeg D < 120 / 23 →
      ∃ A : Finset V, D.IsAcyclic A ∧
        ((24 / 35 : ℝ) - (23 / 420 : ℝ) * DATG.Targets.NL.TightCoreAndOrderBounds.avgDeg D) *
          (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
        (2 / 5 : ℝ) * (Fintype.card V : ℝ) < (A.card : ℝ)) ∧
  -- (56) Target NL.TightCoreAndOrderBounds: Hereditary MAD < 120 / 23 ⇒ α_acyc > 2|S| / 5
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → ∀ {d : ℝ}, d < 120 / 23 → ∀ (S : Finset V), S.Nonempty →
      (∑ v ∈ S, (D.totDegOn S v : ℝ)) ≤ d * (S.card : ℝ) →
      ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧
        ((24 / 35 : ℝ) - (23 / 420 : ℝ) * d) * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        (2 / 5 : ℝ) * (S.card : ℝ) < (A.card : ℝ)) ∧
  -- (57) Target NL.TightCoreAndOrderBounds: Borodin Tight-Core Convex Mixture (vecChiF < 5 / 2)
  (∀ {V : Type u} [Fintype V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V) (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      ∀ {δ_T : ℝ}, 0 < δ_T →
      DATG.Core.DirectedTreewidth.HasRandomDAG
        (D.induce (· ∈ DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c)) (2 / 5 + δ_T) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D ((2 + 5 * δ_T) / (5 + 12 * δ_T)) ∧
      D.HasFracAcyclicCover ((5 + 12 * δ_T) / (2 + 5 * δ_T)) ∧
      (5 + 12 * δ_T) / (2 + 5 * δ_T) < 5 / 2) ∧
  -- (58) Target NL.TightCoreAndOrderBounds: Acyclic Tight-Core ⇒ vecChiF ≤ 61 / 25
  (∀ {V : Type u} [Fintype V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V) (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      D.IsAcyclic (DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (25 / 61) ∧ D.HasFracAcyclicCover (61 / 25)) ∧
  -- (59) Target NL.TightCoreAndOrderBounds: 2-Dicolorable / Bipartite Tight-Core ⇒ vecChiF ≤ 62 / 25
  (∀ {V : Type u} [Fintype V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V) (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      (∃ b : {v : V // v ∈ DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c} → Fin 2,
        (D.induce (· ∈ DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c)).IsAcyclicColoring 2 b) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (25 / 62) ∧ D.HasFracAcyclicCover (62 / 25)) ∧
  -- (60) Target NL.TightCoreAndOrderBounds: Δ(D[T]) ≤ 5 Tight-Core ⇒ vecChiF ≤ 312 / 125
  (∀ {V : Type u} [Fintype V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → ∀ (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      (∀ v ∈ DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c,
        D.totDegOn (DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c) v ≤ 5) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (125 / 312) ∧ D.HasFracAcyclicCover (312 / 125)) ∧
  -- (61) Target CH.SecondSubdiagonalOutModules: All-q ≥ 2 Unweighted IsLightTrap2 Trichotomy
  (∀ {V : Type u} [Fintype V] {G : DATG.Core.Coverage.Digraph V} {q : ℕ},
      2 ≤ q → DATG.Core.GaloisResidual.QFree G q →
      ∀ {T : Finset V},
      DATG.Targets.CH.SecondSubdiagonalAndSchur.IsLightTrap2 G (fun _ => (1 : ℝ)) q
        ((q + 2 : ℕ) : ℝ) T →
      (T.card = q + 1 ∧ (DATG.Core.GaloisResidual.outBoundary G T).card = q + 1 ∧
        DATG.Targets.CH.SecondSubdiagonalAndSchur.trapDeficit G (fun _ => (1 : ℝ))
          ((q + 2 : ℕ) : ℝ) T = 2 ∧
        DATG.Core.LightCycleCharge.IsDirCycleSet G (q + 1) T ∧
        DATG.Core.LightCycleCharge.IsOutModule G T ∧
        ∀ b ∈ DATG.Core.GaloisResidual.outBoundary G T, ∀ y ∈ T, ∀ r ≥ 1,
          DATG.Core.GaloisResidual.ReachIn G r b y → q ≤ r) ∨
      (T.card = q + 1 ∧ (DATG.Core.GaloisResidual.outBoundary G T).card = q + 2 ∧
        DATG.Targets.CH.SecondSubdiagonalAndSchur.trapDeficit G (fun _ => (1 : ℝ))
          ((q + 2 : ℕ) : ℝ) T = 1 ∧
        DATG.Core.LightCycleCharge.IsDirCycleSet G (q + 1) T ∧
        (∑ b ∈ DATG.Core.GaloisResidual.outBoundary G T,
          DATG.Targets.CH.SecondSubdiagonalOutModules.trapMissingCount G T b ≤ q + 1) ∧
        ∀ b ∈ DATG.Core.GaloisResidual.outBoundary G T, ∀ y ∈ T, ∀ r ≥ 1,
          DATG.Core.GaloisResidual.ReachIn G r b y →
            q ≤ r + DATG.Targets.CH.SecondSubdiagonalOutModules.trapMissingCount G T b) ∨
      (T.card = q + 2 ∧ (DATG.Core.GaloisResidual.outBoundary G T).card = q + 1 ∧
        DATG.Targets.CH.SecondSubdiagonalAndSchur.trapDeficit G (fun _ => (1 : ℝ))
          ((q + 2 : ℕ) : ℝ) T = 1 ∧
        q ≤ (T.filter fun x => (G.outN {x} ∩ T).card = 1).card ∧
        ∀ x ∈ T, (G.outN {x} ∩ T).card = 1 →
          DATG.Core.GaloisResidual.outBoundary G T ⊆ G.outN {x})) ∧
  -- (62) Target CH.SecondSubdiagonalOutModules: Out-Module Quotient & Exact G_q = C_{q+1}[C_{q+1}] Order
  (∀ (q : ℕ) (hq : 2 ≤ q),
      DATG.Core.GaloisResidual.QFree
        (DATG.Targets.CH.SecondSubdiagonalOutModules.blowupCycleGq q (by omega)) q ∧
      (∀ u : Fin (q + 1) × Fin (q + 1),
        DATG.Core.LayeredGirth.outDeg
          (DATG.Targets.CH.SecondSubdiagonalOutModules.blowupCycleGq q (by omega)) u = q + 2) ∧
      (∀ i : Fin (q + 1),
        let Bi : Finset (Fin (q + 1) × Fin (q + 1)) := Finset.univ.filter fun u => u.1 = i
        DATG.Core.LightCycleCharge.IsOutModule
          (DATG.Targets.CH.SecondSubdiagonalOutModules.blowupCycleGq q (by omega)) Bi ∧
        DATG.Targets.CH.SecondSubdiagonalAndSchur.IsLightTrap2
          (DATG.Targets.CH.SecondSubdiagonalOutModules.blowupCycleGq q (by omega))
          (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) Bi ∧
        DATG.Targets.CH.SecondSubdiagonalAndSchur.trapDeficit
          (DATG.Targets.CH.SecondSubdiagonalOutModules.blowupCycleGq q (by omega))
          (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) Bi = 2) ∧
      ((q : ℝ) * ((q + 2 : ℕ) : ℝ) + 1 ≤
          DATG.Core.LayeredGirth.totalWeight (fun _ : Fin (q + 1) × Fin (q + 1) => (1 : ℝ)) ∧
        Fintype.card (Fin (q + 1) × Fin (q + 1)) = q * (q + 2) + 1)) ∧
  -- (63) Target CH.SecondSubdiagonalOutModules: Odd-q ≥ 5 Trap-Free Second-Subdiagonal Exact Order
  (∀ {V : Type u} [Fintype V] [Nonempty V] (G : DATG.Core.Coverage.Digraph V) {q : ℕ},
      5 ≤ q → Odd q → DATG.Core.GaloisResidual.QFree G q →
      ∀ {w : V → ℝ}, (∀ v, (1 : ℝ) ≤ w v) → ∀ {δ : ℝ},
      0 < δ → δ ≤ ((q + 2 : ℕ) : ℝ) →
      (∀ v, δ ≤ DATG.Core.LayeredGirth.wOutDeg G w v) →
      DATG.Targets.CH.SecondSubdiagonalAndSchur.packTrapCharge G w q δ Finset.univ = 0 →
      δ - (q : ℝ) ≤ (∑ v : V, (w v) ^ 2) / DATG.Core.LayeredGirth.totalWeight w →
      (q : ℝ) * δ + 1 ≤ DATG.Core.LayeredGirth.totalWeight w) ∧
  -- (64) Target CH.SecondSubdiagonalOutModules: All-q ≥ 2 Unweighted Out-Prime Obstruction D_op(q)
  (∀ (q : ℕ) (hq : 2 ≤ q),
      Fintype.card (DATG.Targets.CH.SecondSubdiagonalOutModules.DopVert q) = q ^ 2 + 3 * q + 1 ∧
      (∀ v : DATG.Targets.CH.SecondSubdiagonalOutModules.DopVert q,
        DATG.Core.LayeredGirth.outDeg
          (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq) v = q + 2) ∧
      (∀ u v : DATG.Targets.CH.SecondSubdiagonalOutModules.DopVert q,
        ∃ k : ℕ, DATG.Core.GaloisResidual.ReachIn
          (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq) k u v) ∧
      DATG.Core.GaloisResidual.QFree
        (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq) q ∧
      DATG.Core.LightCycleCharge.IsOutPrime
        (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq) ∧
      (DATG.Core.DegeneratePeeling.puncturedOutBall
        (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq)
        (DATG.Targets.CH.SecondSubdiagonalOutModules.dopRoot q hq) 2).card = 2 * (q + 2) - 1 ∧
      DATG.Targets.CH.SecondSubdiagonalOutModules.dopT1 q ⊂
        DATG.Targets.CH.SecondSubdiagonalOutModules.dopT2 q hq ∧
      DATG.Targets.CH.SecondSubdiagonalAndSchur.IsLightTrap2
        (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq) (fun _ => (1 : ℝ)) q
        ((q + 2 : ℕ) : ℝ) (DATG.Targets.CH.SecondSubdiagonalOutModules.dopT1 q) ∧
      DATG.Targets.CH.SecondSubdiagonalAndSchur.IsLightTrap2
        (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq) (fun _ => (1 : ℝ)) q
        ((q + 2 : ℕ) : ℝ) (DATG.Targets.CH.SecondSubdiagonalOutModules.dopT2 q hq) ∧
      (DATG.Targets.CH.SecondSubdiagonalOutModules.dopT1 q ∩
        DATG.Core.BackwardSeparator.seedBall
          (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq)
          (DATG.Core.GaloisResidual.outBoundary
            (DATG.Targets.CH.SecondSubdiagonalOutModules.DopDigraph q hq)
            (DATG.Targets.CH.SecondSubdiagonalOutModules.dopT1 q)) 2).Nonempty)

/-- **Bundle 17 (`datg_bundle_discharging_frontier_bt_and_rounding`)**: DATG v4.0 Suite — Core
Engine #48 (`Discharging`), Undirected Tuza Frontier, Oriented Potential Rounding `25τ ≤ 42τ*` &
Cap-3 `23τ ≤ 45ν`, NEW 7th Target Pillar Bermond–Thomassen (`BT`), SNC Two-Seymour & Sullivan,
Unconditional ES-QK Reselection, NL Zero-Borodin Order & Tight-Core Mixtures, and CH
Second-Subdiagonal Out-Modules (`64` flagship theorems). -/
theorem datg_bundle_discharging_frontier_bt_and_rounding :
    DischargingFrontierBTAndRoundingSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V R _ _ _ _ init flow hskew
    exact DATG.Core.Discharging.sum_finalCharge_eq_sum_initCharge init flow hskew
  · intro D _ _ M hne hP a ha b
    exact DATG.Core.Discharging.euler_ab_ledger_planar_le M hne hP ha b
  · exact DATG.Core.Discharging.cert_checkAll_ringWord3_deg5
  · exact DATG.Core.Discharging.cert_checkAll_ringWord3_deg6
  · exact DATG.Core.Discharging.cert_checkAll_ringWord3_deg7
  · exact DATG.Core.Discharging.cert_admissible_total_1014
  · intro m hm b isBonus s hbon_b hbon_next hs_le
    exact DATG.Core.Discharging.highDeg_donor_finalCharge_nonneg hm b isBonus s hbon_b hbon_next hs_le
  · intro D _ _ M hP Del hDel es hes hindep
    exact DATG.Core.Discharging.planar_vacatedDisk_quotient M hP Del hDel es hes hindep
  · intro D _ _ M hconn hP m hm c hstep hinj hnoopp
    exact DATG.Core.Discharging.simple_dicycle_dual_dicut_separation M hconn hP hm c hstep hinj hnoopp
  · intro V _ _ G h4 H
    exact DATG.Targets.Tuza.UndirectedFrontier.fourDegenerate_hereditary_tuza_le_two h4 H
  · intro V _ _ G h8 hk4 H
    exact DATG.Targets.Tuza.UndirectedFrontier.eightDegenerate_k4Free_hereditary_tuza_le_two h8 hk4 H
  · intro V _ _ G h9 hk4 H hcap
    exact DATG.Targets.Tuza.UndirectedFrontier.nineDegenerate_k4Free_capThree_hereditary_tuza_le_two
      h9 hk4 H hcap
  · intro V _ _ G hk4 t ht e he hshare
    exact DATG.Targets.Tuza.UndirectedFrontier.k4Free_conflict_c5_forces_W5 hk4 ht he hshare
  · intro V _ _ G hk4 H
    exact DATG.Targets.Tuza.UndirectedFrontier.k4Free_undir_frac_five_thirds hk4 H
  · intro V _ _ G hk4 H d hd hmult
    exact DATG.Targets.Tuza.UndirectedFrontier.k4Free_undir_frac_of_multCap hk4 hd hmult
  · intro V _ _ G H hcap
    exact DATG.Targets.Tuza.UndirectedFrontier.capTwo_undir_tuza_le_two G H hcap
  · intro V _ _ G hk4 H hcap
    exact DATG.Targets.Tuza.UndirectedFrontier.capTwo_k4Free_tuza_three_halves hk4 hcap
  · intro V _ _ G hk4 H hcap hw5
    exact DATG.Targets.Tuza.UndirectedFrontier.capTwo_k4Free_w5Free_tuza_ten_sevenths hk4 hcap hw5
  · intro V _ _ G hk4 H hcap
    exact DATG.Targets.Tuza.UndirectedFrontier.capThree_k4Free_packing_floor hk4 hcap
  · intro V _ _ D F
    exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.oriented_sel_tau_le_seven_fourths_tauStar D F
  · intro V _ _ D F
    exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.oriented_sel_tau_le_twoTwentySix_135_tauStar D F
  · intro V _ _ D F
    exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.oriented_sel_tau_le_fourNineteen_250_tauStar D F
  · intro V _ _ D F
    exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.oriented_sel_tau_le_fortyTwo_twentyFifths_tauStar D F
  · intro η hη
    exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.dense_full_oriented_tuza_fortyThree_twentyFifths.{u} hη
  · intro α hα
    exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.alpha_packing_dense_oriented_tuza_gap.{u} hα
  · intro V _ _ D hOr hmult
    exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.oriented_multLeThree_tuza_45_23 hOr hmult
  · intro V _ _ D hOr F hG
    exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.glued_capThree_and_widthThree_tuza_45_23 hOr hG
  · exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.abstract_H10_four_thirds_non_orientable.{u}
  · intro V _ _ _ D hdeg
    exact DATG.Targets.BT.bermond_thomassen_k2 D hdeg
  · intro D_dart _ _ M hP hS _ D hemb hdeg5
    exact DATG.Targets.BT.planar_deltaOut_ge_five_six_digons M hP hS hemb hdeg5
  · exact DATG.Targets.BT.icosahedron_bidir_deltaOut_five_vcyc_six
  · intro D_dart _ _ M hP hS _ D hemb k hk hdeg
    exact DATG.Targets.BT.bermond_thomassen_allK_planar M hP hS hemb hk hdeg
  · intro D_dart _ _ M hG hS _ D hemb k hk hdeg
    exact DATG.Targets.BT.bermond_thomassen_allK_toroidal M hG hS hemb hk hdeg
  · intro V _ _ _ D hfree k hk hdeg
    exact DATG.Targets.BT.bermond_thomassen_allK_k5MinorFree D hfree hk hdeg
  · intro V _ _ _ D h3 k hk hdeg
    exact DATG.Targets.BT.bermond_thomassen_allK_partialThreeTree D h3 hk hdeg
  · intro V _ _ _ D hOr h5 k hk hdeg
    exact DATG.Targets.BT.bermond_thomassen_allK_partialFiveTree_oriented D hOr h5 hk hdeg
  · exact DATG.Targets.BT.octahedron_eulerian_sharp_gap
  · intro D_dart _ _ M hP hS _ D hemb hsf hOr
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.planar_sinkFree_two_seymour M hP hS hemb hsf hOr
  · intro D_dart _ _ M hP hS _ D hemb hmin2 hOr
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.planar_deltaOut_two_six_seymour M hP hS hemb hmin2 hOr
  · intro V _ _ _ D hfree hsf hOr
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.k5MinorFree_sinkFree_two_seymour hfree hsf hOr
  · intro V _ _ _ D h3 hsf hOr
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.partialThreeTree_sinkFree_two_seymour h3 hsf hOr
  · intro V _ _ D hOr
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.multiTerminalSCC_seymour_vertices hOr
  · intro V _ _ _ D hOr w hw w_in hbal
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.weighted_subBalanced_sullivan hOr hw hbal
  · intro V _ _ _ D hOr hbal
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.eulerian_sullivan_all_deg hOr hbal
  · intro V _ _ _ D hcard hOr hSC
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.perron_spectral_snc hcard hOr hSC
  · intro V _ _ _ D Y X hsplit hcond
    exact DATG.Targets.SNC.TwoSeymourAndSullivan.split_sullivan_sourceCore_and_le_three hsplit hcond
  · exact DATG.Targets.SNC.TwoSeymourAndSullivan.split12_core_sullivan_refutation
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.UnconditionalSixReselection.deltaIn_le_six_q2_le_926_1785 D hsf hΔ
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.UnconditionalSixReselection.deltaIn_le_seven_q2_le_5040_9071 D hsf hΔ
  · intro Dart _ _ M hP G hsub hsf hΔ
    exact DATG.Targets.ES.UnconditionalSixReselection.planar_deltaIn_le_three_vQK_le_34_63
      M hP G hsub hsf hΔ
  · intro Dart _ _ M hP G hsub hΔ S hS ex hex
    exact DATG.Targets.ES.UnconditionalSixReselection.planar_deltaIn_le_two_indep_trace_le_155_378
      M hP G hsub hΔ S hS ex hex
  · intro Dart _ _ M hP G hsub hsf hΔ
    exact DATG.Targets.ES.UnconditionalSixReselection.planar_deltaIn_le_two_vQK_le_half
      M hP G hsub hsf hΔ
  · exact DATG.Targets.ES.UnconditionalSixReselection.oriented_C4_deltaIn_one_vQK_ge_half
  · intro V _ D hOr hΔ
    exact DATG.Targets.NL.TightCoreAndOrderBounds.nonplanar_maxDeg_le_five_vecChiF_le_twelve_fifths
      D hOr hΔ
  · intro V _ _ D hOr havg
    exact DATG.Targets.NL.TightCoreAndOrderBounds.avgDeg_lt_120_23_alphaAcyc_gt_two_fifths
      D hOr havg
  · intro V _ D hOr d hd S hS hdeg
    exact DATG.Targets.NL.TightCoreAndOrderBounds.hereditary_mad_lt_120_23_alphaAcyc_gt_two_fifths
      D hOr hd S hS hdeg
  · intro V _ _ D c hprop hacyc δ_T hδ hT
    exact DATG.Targets.NL.TightCoreAndOrderBounds.borodin_tightCore_convexMixture_vecChiF_lt_five_halves
      D c hprop hacyc hδ hT
  · intro V _ _ D c hprop hacyc hT
    exact DATG.Targets.NL.TightCoreAndOrderBounds.borodin_tightCore_acyclic_vecChiF_le_61_25
      D c hprop hacyc hT
  · intro V _ _ D c hprop hacyc hT
    exact DATG.Targets.NL.TightCoreAndOrderBounds.borodin_tightCore_bipartite_vecChiF_le_62_25
      D c hprop hacyc hT
  · intro V _ _ D hOr c hprop hacyc hT
    exact DATG.Targets.NL.TightCoreAndOrderBounds.borodin_tightCore_maxDeg_le_five_vecChiF_le_312_125
      D hOr c hprop hacyc hT
  · intro V _ G q hq hQ T hT
    exact DATG.Targets.CH.SecondSubdiagonalOutModules.isLightTrap2_trichotomy hq hQ hT
  · intro q hq
    exact DATG.Targets.CH.SecondSubdiagonalOutModules.outModule_quotient_qFree_and_exact_Gq_order q hq
  · intro V _ _ G q hq hodd hQ w hw δ hδ_pos hδ_le hdeg htrapFree hsm
    exact DATG.Targets.CH.SecondSubdiagonalOutModules.oddQ_secondSubdiagonal_trapFree_exact_order
      G hq hodd hQ hw hδ_pos hδ_le hdeg htrapFree hsm
  · intro q hq
    exact DATG.Targets.CH.SecondSubdiagonalOutModules.outPrime_secondSubdiagonal_obstruction_Dop q hq

/-- **DATG v4.0 Modular Master Showcase**: unified conjunction of `datg_v312_modular_showcase`
with Bundle 17 (`394` flagship theorems across `17` named domain bundles, all `48` Sovereign Core
engines, and all `7` Target pillars). -/
theorem datg_v40_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} ∧
    NibbleTournamentAsymFivePlanarSpec.{u, v} ∧
    DischargingFrontierBTAndRoundingSpec.{u, v} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction,
   datg_bundle_nibble_tournament_asymfive_planar,
   datg_bundle_discharging_frontier_bt_and_rounding⟩

/-- **Bundle 18 Spec (`V41ModularEnginesAndFrontierSpec`)**: DATG v4.1 Suite — Sovereign Core
Engines #49–#55 (`FeedbackArcDeficit`, `AcyclicPlanarColoring`, `ListColoring`, `LovaszTheta`,
`SPaths`, `StationaryReset`, `VariablePriceBalls`) and all 7 new v4.1 Target modules
(`BT.ExactK3`, `CH.IrregularFibersAndRecurrence`, `ES.TwoFoldThresholdPlanar`,
`ES.RescuedSixColorAndGlobalSix`, `Tuza.InterfaceCoupledNibble`,
`Tuza.UndirectedCapThreeAndRounding`, `Tuza.K4FreeGlobalFiftyNine`) (`80` flagship theorems). -/
abbrev V41ModularEnginesAndFrontierSpec : Prop :=
  -- (1) Engine #49 FeedbackArcDeficit: Vertex-Weighted Triangle-Free FAS ≤ Non-Edge Deficit
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      DATG.Core.FeedbackArcDeficit.fasWeight D (fun u v => w u * w v) ≤
        DATG.Core.FeedbackArcDeficit.nonEdgeWeight D w) ∧
  -- (2) Engine #49 FeedbackArcDeficit: Strict Positive-Weighted Triangle-Free FAS < Non-Edge Deficit
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      ∀ {w : V → ℝ}, (∀ v : V, 0 < w v) →
      0 < DATG.Core.FeedbackArcDeficit.nonEdgeWeight D w →
      DATG.Core.FeedbackArcDeficit.fasWeight D (fun u v => w u * w v) <
        DATG.Core.FeedbackArcDeficit.nonEdgeWeight D w) ∧
  -- (3) Engine #49 FeedbackArcDeficit: Classical Chudnovsky–Seymour–Sullivan (β(D) < γ(D))
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      0 < DATG.Core.FeedbackArcDeficit.nonEdgeCount D →
      DATG.Core.FeedbackArcDeficit.fasNum D < DATG.Core.FeedbackArcDeficit.nonEdgeCount D) ∧
  -- (4) Engine #49 FeedbackArcDeficit: Complete Multipartite QFree(3) Weighted Half-Bound (2 β_w ≤ γ_w)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {ι : Type v} {D : DATG.Core.Coverage.Digraph V}
      {col : V → ι},
      DATG.Core.GaloisResidual.QFree D 3 →
      DATG.Core.FeedbackArcDeficit.IsCompleteMultipartite D col →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      2 * DATG.Core.FeedbackArcDeficit.fasWeight D (fun u v => w u * w v) ≤
        DATG.Core.FeedbackArcDeficit.nonEdgeWeight D w) ∧
  -- (5) Engine #49 FeedbackArcDeficit: Exact Blow-Up Sharpness on C₄[T_k]
  (∀ k : ℕ,
      2 * DATG.Core.FeedbackArcDeficit.fasNum (DATG.Core.FeedbackArcDeficit.dirCycle4Blowup k) =
        DATG.Core.FeedbackArcDeficit.nonEdgeCount (DATG.Core.FeedbackArcDeficit.dirCycle4Blowup k)) ∧
  -- (6) Engine #49 FeedbackArcDeficit: Fractional FAS–Arc-Cycle-Packing Strong Duality
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      DATG.Core.FeedbackArcDeficit.tauFasStar D = DATG.Core.FeedbackArcDeficit.nuArcCycStar D) ∧
  -- (7) Engine #49 FeedbackArcDeficit: Min-Out-Degree → Cycle-Packing → FAS → Non-Edge Chain
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      ∀ (r : ℕ), 1 ≤ r → (∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v) →
      ((r + 1 : ℝ) / 2) ≤ DATG.Core.CyclePacking.nuCycStar D ∧
      DATG.Core.CyclePacking.nuCycStar D = DATG.Core.CyclePacking.tauFvsStar D ∧
      DATG.Core.CyclePacking.nuCycStar D ≤ (DATG.Core.FeedbackArcDeficit.fasNum D : ℝ) ∧
      (DATG.Core.FeedbackArcDeficit.fasNum D : ℝ) <
        (DATG.Core.FeedbackArcDeficit.nonEdgeCount D : ℝ)) ∧
  -- (8) Engine #50 AcyclicPlanarColoring: Unconditional Planar Acyclic 8-Coloring on Every CombMap
  (∀ {D : Type} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap →
      DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring M.toSimpleGraph 8) ∧
  -- (9) Engine #50 AcyclicPlanarColoring: Oriented Planar Directed Acyclic 4-Coloring
  (∀ {D : Type} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap →
      ∀ (G_or : DATG.Core.HoleRotation.Digraph M.Vertex), G_or.IsOriented →
      (∀ u v : M.Vertex, G_or.adj u v → M.toSimpleGraph.Adj u v) →
      ∃ c : M.Vertex → Fin 4, G_or.IsAcyclicColoring 4 c) ∧
  -- (10) Engine #50 AcyclicPlanarColoring: Planar Girth-≥ 8 Acyclic 3-Coloring
  (∀ {D : Type} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      (∀ m : ℕ, 3 ≤ m → m < 8 →
        ¬ DATG.Core.DirectedTreewidth.HasUndirCycleOfLen M.toSimpleGraph m) →
      DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring M.toSimpleGraph 3) ∧
  -- (11) Engine #50 AcyclicPlanarColoring: Planar Girth-≥ 6 Acyclic 4-Coloring
  (∀ {D : Type} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      (∀ m : ℕ, 3 ≤ m → m < 6 →
        ¬ DATG.Core.DirectedTreewidth.HasUndirCycleOfLen M.toSimpleGraph m) →
      DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring M.toSimpleGraph 4) ∧
  -- (12) Engine #50 AcyclicPlanarColoring: MAD < 8/3 Acyclic 3-Coloring
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      (∀ S : Finset V, S.Nonempty →
        3 * ∑ v : S,
          DATG.Core.DirectedTreewidth.undirDeg
            (DATG.Core.Discharging.inducedSubgraph G S) v < 8 * S.card) →
      DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring G 3) ∧
  -- (13) Engine #50 AcyclicPlanarColoring: MAD < 3 Acyclic 4-Coloring
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      (∀ S : Finset V, S.Nonempty →
        ∑ v : S,
          DATG.Core.DirectedTreewidth.undirDeg
            (DATG.Core.Discharging.inducedSubgraph G S) v < 3 * S.card) →
      DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring G 4) ∧
  -- (14) Engine #50 AcyclicPlanarColoring: Subcubic Acyclic 4-Coloring & Oriented 2-Dicoloring
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      (∀ v : V, DATG.Core.DirectedTreewidth.undirDeg G v ≤ 3) →
      DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring G 4 ∧
      ∀ (G_or : DATG.Core.HoleRotation.Digraph V), G_or.IsOriented →
        (∀ u v : V, G_or.adj u v → G.Adj u v) →
        ∃ c : V → Fin 2, G_or.IsAcyclicColoring 2 c) ∧
  -- (15) Engine #50 AcyclicPlanarColoring: Planar Girth-≥ 6 Oriented 2-Dicoloring & K₄-Minor-Free 3/2
  ((∀ {D : Type} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      (∀ m : ℕ, 3 ≤ m → m < 6 →
        ¬ DATG.Core.DirectedTreewidth.HasUndirCycleOfLen M.toSimpleGraph m) →
      ∀ (G_or : DATG.Core.HoleRotation.Digraph M.Vertex), G_or.IsOriented →
      (∀ u v : M.Vertex, G_or.adj u v → M.toSimpleGraph.Adj u v) →
      ∃ c : M.Vertex → Fin 2, G_or.IsAcyclicColoring 2 c) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      DATG.Core.DirectedTreewidth.K4MinorFree G →
      ∀ (G_or : DATG.Core.HoleRotation.Digraph V), G_or.IsOriented →
      (∀ u v : V, G_or.adj u v → G.Adj u v) →
      G_or.HasFracAcyclicCover (3 / 2 : ℝ) ∧
        DATG.Core.DirectedTreewidth.HasRandomDAG G_or (2 / 3 : ℝ))) ∧
  -- (16) Engine #51 ListColoring: Thomassen's Planar 5-Choosability on Every CombMap
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → DATG.Core.ListColoring.IsKChoosable M.toSimpleGraph 5) ∧
  -- (17) Engine #51 ListColoring: Galvin's Theorem (Bipartite List Edge-Coloring χ'_ℓ = Δ)
  (∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : SimpleGraph V) (Δ : ℕ),
      (∃ φ : V → Bool, ∀ u v : V, G.Adj u v → φ u ≠ φ v) →
      (∀ v : V, G.degree v ≤ Δ) →
      ∀ (L : {e : Sym2 V // e ∈ G.edgeFinset} → Finset C),
      (∀ e, Δ ≤ (L e).card) →
      DATG.Core.ListColoring.HasListColoring (DATG.Core.ListColoring.lineGraph G) L) ∧
  -- (18) Engine #51 ListColoring: Dinitz's Conjecture (n × n Grid List Coloring)
  (∀ {C : Type u} [DecidableEq C] (n : ℕ) (L : Fin n → Fin n → Finset C),
      (∀ i j : Fin n, n ≤ (L i j).card) →
      ∃ f : Fin n → Fin n → C,
        (∀ i j, f i j ∈ L i j) ∧
        (∀ i j₁ j₂, j₁ ≠ j₂ → f i j₁ ≠ f i j₂) ∧
        (∀ i₁ i₂ j, i₁ ≠ i₂ → f i₁ j ≠ f i₂ j)) ∧
  -- (19) Engine #51 ListColoring: Gale–Shapley Stable Matching Theorem
  (∀ {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
      (U : Finset (A × B))
      (prefA : A → B → B → Prop) [∀ a, IsStrictTotalOrder B (prefA a)]
      (prefB : B → A → A → Prop) [∀ b, IsStrictTotalOrder A (prefB b)],
      ∃ M : Finset (A × B), DATG.Core.ListColoring.IsStableMatching U M prefA prefB) ∧
  -- (20) Engine #51 ListColoring: Galvin's Kernel-Perfect List-Coloring Theorem
  (∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [DecidableEq C]
      (D : DATG.Core.HoleRotation.Digraph V),
      D.IsKernelPerfect Finset.univ →
      ∀ (L : V → Finset C), (∀ v : V, D.outDeg v < (L v).card) →
      DATG.Core.ListColoring.HasListColoring
        (DATG.Core.DirectedTreewidth.digraphUnderlying D) L) ∧
  -- (21) Engine #51 ListColoring: Planar Girth-6 3-Choosability & Girth-5 4-Choosability
  ((∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → DATG.Core.ListColoring.HasGirthAtLeast M.toSimpleGraph 6 →
      DATG.Core.ListColoring.IsKChoosable M.toSimpleGraph 3) ∧
    (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → DATG.Core.ListColoring.HasGirthAtLeast M.toSimpleGraph 5 →
      DATG.Core.ListColoring.IsKChoosable M.toSimpleGraph 4)) ∧
  -- (22) Engine #51 ListColoring: Planar Bipartite 3-Choosability
  (∀ {D : Type u} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap →
      (∃ φ : M.Vertex → Bool, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → φ u ≠ φ v) →
      DATG.Core.ListColoring.IsKChoosable M.toSimpleGraph 3) ∧
  -- (23) Engine #52 LovaszTheta: Strong SDP Duality (ϑ_primal = ϑ = ϑ_dual)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      DATG.Core.LovaszTheta.lovaszThetaPrimal G = DATG.Core.LovaszTheta.lovaszTheta G ∧
      DATG.Core.LovaszTheta.lovaszTheta G = DATG.Core.LovaszTheta.lovaszThetaDual G) ∧
  -- (24) Engine #52 LovaszTheta: Complete Lovász Sandwich Inequality (α ≤ ϑ ≤ χ̄_f ≤ χ̄)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (DATG.Core.IndependentSets.indepNum G : ℝ) ≤ DATG.Core.LovaszTheta.lovaszTheta G ∧
      DATG.Core.LovaszTheta.lovaszTheta G ≤ DATG.Core.LovaszTheta.fracCliqueCover G ∧
      DATG.Core.LovaszTheta.fracCliqueCover G ≤ (DATG.Core.LovaszTheta.cliqueCover G : ℝ)) ∧
  -- (25) Engine #52 LovaszTheta: Strong-Product Multiplicativity ϑ(G ⊠ H) = ϑ(G) * ϑ(H)
  (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
      DATG.Core.LovaszTheta.lovaszTheta (DATG.Core.LovaszTheta.strongProd G H) =
        DATG.Core.LovaszTheta.lovaszTheta G * DATG.Core.LovaszTheta.lovaszTheta H) ∧
  -- (26) Engine #52 LovaszTheta: Shannon Capacity Bound Θ(G) ≤ ϑ(G)
  (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      DATG.Core.LovaszTheta.shannonCapacity G ≤ DATG.Core.LovaszTheta.lovaszTheta G) ∧
  -- (27) Engine #52 LovaszTheta: Exact Pentagon Theorem ϑ(C₅) = Θ(C₅) = √5 & Strict Sandwich
  (DATG.Core.LovaszTheta.lovaszTheta DATG.Core.LovaszTheta.graphC5 = Real.sqrt 5 ∧
    DATG.Core.LovaszTheta.shannonCapacity DATG.Core.LovaszTheta.graphC5 = Real.sqrt 5 ∧
    (DATG.Core.IndependentSets.indepNum DATG.Core.LovaszTheta.graphC5 : ℝ) <
      DATG.Core.LovaszTheta.lovaszTheta DATG.Core.LovaszTheta.graphC5 ∧
    DATG.Core.LovaszTheta.lovaszTheta DATG.Core.LovaszTheta.graphC5 <
      DATG.Core.LovaszTheta.fracCliqueCover DATG.Core.LovaszTheta.graphC5) ∧
  -- (28) Engine #52 LovaszTheta: Hoffman Spectral Upper Bound for Regular Graphs
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {d : ℕ},
      0 < d → (∀ v : V, G.degree v = d) →
      DATG.Core.LovaszTheta.lovaszTheta G ≤
        -(Fintype.card V : ℝ) *
          DATG.Core.SpectralGap.minEig (DATG.Core.LovaszTheta.simpleAdjMat_isHermitian G) /
          ((d : ℝ) -
            DATG.Core.SpectralGap.minEig (DATG.Core.LovaszTheta.simpleAdjMat_isHermitian G))) ∧
  -- (29) Engine #52 LovaszTheta: Schrijver's ϑ'(G) Strong Duality, Sandwich & ϑ'(C₅) = √5
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (DATG.Core.IndependentSets.indepNum G : ℝ) ≤ DATG.Core.LovaszTheta.schrijverTheta G ∧
      DATG.Core.LovaszTheta.schrijverTheta G ≤ DATG.Core.LovaszTheta.lovaszTheta G ∧
      DATG.Core.LovaszTheta.schrijverTheta G = DATG.Core.LovaszTheta.schrijverThetaDual G) ∧
    DATG.Core.LovaszTheta.schrijverTheta DATG.Core.LovaszTheta.graphC5 = Real.sqrt 5) ∧
  -- (30) Engine #52 LovaszTheta: Hypergraph Conflict-Graph Packing Bridge (ν ≤ ϑ ≤ ν*)
  (∀ {R : Type u} {E : Type v} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]
      (cols : R → Finset E), (∀ r : R, (cols r).Nonempty) →
      (DATG.Core.LovaszTheta.hypergraphNu cols : ℝ) ≤
        DATG.Core.LovaszTheta.lovaszTheta (DATG.Core.LovaszTheta.conflictGraph cols) ∧
      DATG.Core.LovaszTheta.lovaszTheta (DATG.Core.LovaszTheta.conflictGraph cols) ≤
        DATG.Core.DPCG.nuStar (DATG.Core.LovaszTheta.incidenceMat cols)) ∧
  -- (31) Engine #53 SPaths: Gallai's A-Paths Min-Max Theorem (1961)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V),
      (∀ X : Finset V, DATG.Core.SPaths.maxAPaths G A ≤ DATG.Core.SPaths.gallaiBound G A X) ∧
      ∃ X : Finset V, DATG.Core.SPaths.maxAPaths G A = DATG.Core.SPaths.gallaiBound G A X) ∧
  -- (32) Engine #53 SPaths: Mader's S-Paths Min-Max Theorem (1978)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {r : ℕ}
      {S : Fin r → Finset V},
      Pairwise (fun i j : Fin r => Disjoint (S i) (S j)) →
      (∀ P : DATG.Core.SPaths.MaderPartition G S, DATG.Core.SPaths.maxSPaths G S ≤ P.val) ∧
      ∃ P : DATG.Core.SPaths.MaderPartition G S, DATG.Core.SPaths.maxSPaths G S = P.val) ∧
  -- (33) Engine #53 SPaths: Mader Singleton Collapse to Gallai
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {r : ℕ}
      {S : Fin r → Finset V},
      Pairwise (fun i j : Fin r => Disjoint (S i) (S j)) →
      (∀ i : Fin r, (S i).card = 1) →
      DATG.Core.SPaths.maxSPaths G S =
        DATG.Core.SPaths.maxAPaths G (DATG.Core.SPaths.indexedUnion S)) ∧
  -- (34) Engine #53 SPaths: Mader r = 2 Exact Collapse to Menger
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Fin 2 → Finset V),
      Pairwise (fun i j : Fin 2 => Disjoint (S i) (S j)) →
      (∀ W : Finset V,
        DATG.Core.CyclePacking.IsABSeparator (DATG.Core.SPaths.symmDigraph G) (S 0) (S 1) W →
        DATG.Core.SPaths.maxSPaths G S ≤ W.card) ∧
      ∃ W : Finset V,
        DATG.Core.CyclePacking.IsABSeparator (DATG.Core.SPaths.symmDigraph G) (S 0) (S 1) W ∧
        DATG.Core.SPaths.maxSPaths G S = W.card) ∧
  -- (35) Engine #53 SPaths: Exact SCC Additivity of Vertex-Disjoint Directed Cycle Packing
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      DATG.Core.SPaths.dirCyclePackNum D =
        ∑ C : DATG.Core.DirectedConnectivity.SCC D,
          DATG.Core.SPaths.dirCyclePackNum
            (D.induce (DATG.Core.SPaths.sccVerts D C))) ∧
  -- (36) Engine #53 SPaths: Arc-Dominated Three Disjoint Cycles Criterion
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.IsOriented D → DATG.Core.SPaths.IsArcDominated D →
      ∀ {c₁ c₂ : List V},
      DATG.Core.DirectedConnectivity.IsDirCycle D c₁ →
      DATG.Core.SPaths.IsInducedDirCycle D c₂ →
      (∀ v, v ∈ c₁ → v ∉ c₂) →
      (∀ u ∈ c₁, ∀ v ∈ c₂, ¬ D.adj u v) →
      DATG.Core.SPaths.HasDisjointDirCycles D 3) ∧
  -- (37) Engine #54 StationaryReset: U₁ ≥ 0 and U₂ ≥ 0 Sign-to-Load-Floor (1 ≤ ∑ x_i)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      2 ≤ Fintype.card V → D.IsStronglyConnected → DATG.Core.GaloisResidual.IsOriented D →
      ∀ {x π : V → ℝ}, (∀ i, 0 < x i) →
      DATG.Core.StationaryQuadratic.loadMatrix D 3 *ᵥ x = (fun _ => 1) →
      (∀ i, 0 < π i) →
      (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      (0 ≤ DATG.Core.StationaryQuadratic.powerScore D x
          (DATG.Core.StationaryQuadratic.normPotential π x
            (DATG.Core.StationaryQuadratic.outMass D x)) 1 ∨
       0 ≤ DATG.Core.StationaryQuadratic.powerScore D x
          (DATG.Core.StationaryQuadratic.normPotential π x
            (DATG.Core.StationaryQuadratic.outMass D x)) 2) →
      1 ≤ ∑ i : V, x i) ∧
  -- (38) Engine #54 StationaryReset: Unique Geometric-Reset Law & Variance Damping Bound
  ((∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ},
      DATG.Core.SpectralPerron.IsNonneg A → A *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) →
      ∀ {p : ι → ℝ}, (∀ i, 0 ≤ p i) → ∑ i : ι, p i = 1 →
      ∀ {α : ℝ}, 0 ≤ α → α < 1 →
      ∃! μ : ι → ℝ, μ = (1 - α) • p + α • (Aᵀ *ᵥ μ) ∧
        (∀ i, 0 ≤ μ i) ∧ (∑ i : ι, μ i = 1)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ},
      DATG.Core.SpectralPerron.IsNonneg A → A *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) →
      ∀ {p ψ μ : ι → ℝ}, (∀ i, 0 < p i) → ∑ i : ι, p i = 1 →
      ∑ i : ι, ψ i = 1 → Aᵀ *ᵥ ψ = ψ →
      ∀ {α K : ℝ}, 0 < α → α < 1 → 0 ≤ K → (∀ i j, A i j ≤ K * p j) →
      μ = (1 - α) • p + α • (Aᵀ *ᵥ μ) →
      α * (Real.sqrt (K / 2)) ^ 2 ≤ 1 →
      let k := Real.sqrt (K / 2)
      α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * DATG.Core.StationaryReset.chiSq ψ p ≤
        α * DATG.Core.StationaryReset.chiSq ψ p - DATG.Core.StationaryReset.chiSq μ p)) ∧
  -- (39) Engine #54 StationaryReset: Explicit 8-Vertex Refutation of Squared Reset Damping
  (let F := DATG.Core.StationaryReset.resetObstructionFiber
   let G := DATG.Core.StationaryReset.resetObstructionGraph
   let y : Fin 5 → ℝ := ![20 / 161, 47 / 161, 38 / 161, 41 / 161, 20 / 161]
   let ψ : Fin 5 → ℝ :=
     ![15580 / 142033, 38540 / 142033, 35720 / 142033, 36613 / 142033, 15580 / 142033]
   let x : Fin 8 → ℝ :=
     ![80 / 2657, 188 / 2657, 152 / 2657, 164 / 2657, 80 / 2657,
       671 / 2657, 662 / 2657, 665 / 2657]
   let m : Fin 8 → ℝ :=
     ![2496883071136720 / 86057113554016699,
       6066278125353180 / 86057113554016699,
       5029400119745624 / 86057113554016699,
       5247947601765316 / 86057113554016699,
       2496883071136720 / 86057113554016699,
       148143380 / 589471969,
       147475064 / 589471969,
       147697165 / 589471969]
   let α : ℝ := 644 / 2657
   let p : Fin 5 → ℝ := fun i => y i / ∑ j : Fin 5, y j
   let μ : Fin 5 → ℝ := fun i => m ⟨i.val, by omega⟩ / ∑ j : Fin 5, m ⟨j.val, by omega⟩
   DATG.Core.GaloisResidual.QFree F 3 ∧ DATG.Core.GaloisResidual.QFree G 3 ∧
   DATG.Core.StationaryQuadratic.loadMatrix F 3 *ᵥ y = (fun _ => 1) ∧
   (DATG.Core.StationaryQuadratic.secondMarkov F 3 y)ᵀ *ᵥ ψ = ψ ∧
   DATG.Core.StationaryQuadratic.stationaryQuad F 3 ψ ≤ 1 ∧
   DATG.Core.StationaryQuadratic.loadMatrix G 3 *ᵥ x = (fun _ => 1) ∧
   (DATG.Core.StationaryQuadratic.secondMarkov G 3 x)ᵀ *ᵥ m = m ∧
   (∀ i : Fin 5, x ⟨i.val, by omega⟩ = α * y i) ∧
   μ = (1 - α) • p + α • ((DATG.Core.StationaryQuadratic.secondMarkov F 3 y)ᵀ *ᵥ μ) ∧
   DATG.Core.StationaryReset.chiSq ψ p = 103302645 / 20173373089 ∧
   DATG.Core.StationaryReset.chiSq μ p = 18123284159404736 / 44224744809364175075 ∧
   α ^ 2 * DATG.Core.StationaryReset.chiSq ψ p < DATG.Core.StationaryReset.chiSq μ p ∧
   DATG.Core.StationaryReset.chiSq μ p < α * DATG.Core.StationaryReset.chiSq ψ p) ∧
  -- (40) Engine #54 StationaryReset: All-q ≥ 3 Irregular-Fiber Stationary Concentration
  (∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {B : DATG.Core.Coverage.Digraph ι} {q : ℕ}, 3 ≤ q → 2 ≤ Fintype.card ι →
      B.IsStronglyConnected → DATG.Core.GaloisResidual.QFree B q →
      ∀ {α : ι → Type v} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
      {F : ∀ i, DATG.Core.Coverage.Digraph (α i)},
      (∀ i, DATG.Core.GaloisResidual.QFree (F i) q) →
      ∀ {x m : (Σ i, α i) → ℝ}, (∀ v, 0 < x v) →
      DATG.Core.StationaryQuadratic.loadMatrix (B.lex F) (q : ℝ) *ᵥ x = (fun _ => 1) →
      (∀ v, 0 < m v) → ∑ v, m v = 1 →
      (DATG.Core.StationaryQuadratic.secondMarkov (B.lex F) (q : ℝ) x)ᵀ *ᵥ m = m →
      (∀ i : ι,
        let X : ι → ℝ := fun j => ∑ u : α j, x ⟨j, u⟩
        let α_i : ℝ := 1 - (q : ℝ) * DATG.Core.StationaryQuadratic.outMass B X i
        let y_i : α i → ℝ := fun u => x ⟨i, u⟩ / α_i
        ∃ ψ : α i → ℝ, (∀ u, 0 ≤ ψ u) ∧ (∑ u, ψ u = 1) ∧
          (DATG.Core.StationaryQuadratic.secondMarkov (F i) (q : ℝ) y_i)ᵀ *ᵥ ψ = ψ ∧
          DATG.Core.StationaryQuadratic.stationaryQuad (F i) (q : ℝ) ψ ≤ 1) →
      let X : ι → ℝ := fun j => ∑ u : α j, x ⟨j, u⟩
      let z : ι → ℝ := fun i => ∑ u : α i, m ⟨i, u⟩
      let α_f : ι → ℝ := fun i => 1 - (q : ℝ) * DATG.Core.StationaryQuadratic.outMass B X i
      let σ_f : ι → ℝ := fun i => X i / α_f i
      let μ_f : ∀ i : ι, α i → ℝ := fun i u => m ⟨i, u⟩ / z i
      let lam' : ι → ℝ := fun i => DATG.Core.StationaryQuadratic.stationaryQuad (F i) (q : ℝ) (μ_f i)
      (((q : ℝ) + 1) * ∑ i : ι, (z i) ^ 2 * lam' i ≤ 1) ∧
      ((((q : ℝ) + 1) * ∑ i : ι, (z i) ^ 2 * lam' i = 1) ↔
        (∀ i : ι, σ_f i = 1) ∧
        ∃ e : Fin (q + 1) ≃ ι, ∀ a b : Fin (q + 1), B.adj (e a) (e b) ↔ b.val = (a.val + 1) % (q + 1))) ∧
  -- (41) Engine #55 VariablePriceBalls: 20× Sharpened Weighted 1/5 Price-Variance & Diagonal Correction
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V)
      {w z : V → ℝ} {δ : ℝ},
      (∀ i, 0 ≤ w i) → 0 < ∑ i : V, w i →
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) → DATG.Core.CyclePacking.IsFeasibleCyclePrice D z →
      (∀ i, 0 < w i → δ ≤ DATG.Core.LayeredGirth.wOutDeg D w i) →
      let Y : ℝ := ∑ i : V, w i * (z i - z i * (1 - z i) / 5)
      let Z : ℝ := ∑ i : V, w i * (z i - z i * (1 - z i) / 5) * ((1 - z i) * (1 + z i / 2))
      (∑ i : V, (w i) ^ 2 * (z i - z i * (1 - z i) / 5) ^ 2 * ((1 - z i) * (1 + z i / 2)) ≤
        (Y - δ) * Z) ∧
      (δ ≤ Y)) ∧
  -- (42) Engine #55 VariablePriceBalls: Independent Vertex-Toll Contraction ((g - 4√g) δ ≤ ∑ w_i λ_i)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V)
      {w lam : V → ℝ} {δ g : ℝ},
      (∀ i, 0 ≤ w i) → 0 < ∑ i : V, w i →
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) → 0 ≤ δ → 0 < g →
      DATG.Core.VariablePriceBalls.HasCycleTollGe D lam g →
      (∀ i, 0 < w i → δ ≤ DATG.Core.LayeredGirth.wOutDeg D w i) →
      (g - 4 * Real.sqrt g) * δ ≤ ∑ i : V, w i * lam i) ∧
  -- (43) Engine #55 VariablePriceBalls: Small-Price Toll Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V)
      {w z : V → ℝ} {δ η : ℝ},
      (∀ i, 0 ≤ w i) → 0 < ∑ i : V, w i → 0 < η →
      (∀ i, 0 ≤ z i ∧ z i ≤ η) → DATG.Core.CyclePacking.IsFeasibleCyclePrice D z →
      0 ≤ δ → (∀ i, 0 < w i → δ ≤ DATG.Core.LayeredGirth.wOutDeg D w i) →
      (2 - 4 * Real.sqrt (2 * η)) * δ ≤ ∑ i : V, w i * z i) ∧
  -- (44) Engine #55 VariablePriceBalls: Leading-Constant Sharpness on Directed m-Cycles
  (∀ (m : ℕ) (hm : 2 ≤ m),
      let D := DATG.Core.VariablePriceBalls.dirCycleGraph m hm
      let w : Fin m → ℝ := fun _ => 1
      let z : Fin m → ℝ := fun _ => 2 / (m : ℝ)
      (∀ i : Fin m, DATG.Core.LayeredGirth.wOutDeg D w i = 1) ∧
      (∀ i : Fin m, 0 ≤ z i ∧ z i ≤ 2 / (m : ℝ)) ∧
      DATG.Core.CyclePacking.IsFeasibleCyclePrice D z ∧
      ∑ i : Fin m, w i * z i = 2) ∧
  -- (45) Target BT.ExactK3: Lichiardopol–Pór–Sereni (2009) Bermond–Thomassen k = 3 (δ⁺ ≥ 5 ⇒ ν_cyc ≥ 3)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 5 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D 3 ∧ 3 ≤ DATG.Targets.BT.vcycNum D) ∧
  -- (46) Target BT.ExactK3: Bermond–Thomassen k = 2 with ≤ 2 Out-Degree-2 Exceptions
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 2 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      (Finset.univ.filter fun v : V => DATG.Core.DirectedConnectivity.outDeg D v = 2).card ≤ 2 →
      DATG.Targets.BT.HasKDisjointDirCycles D 2) ∧
  -- (47) Target BT.ExactK3: Exact Bidirected K₅ Sharpness (δ⁺ = 4, ν_cyc = 2)
  ((∀ v : Fin 5,
      DATG.Core.DirectedConnectivity.outDeg DATG.Targets.BT.ExactK3.completeBidirFive v = 4) ∧
    DATG.Targets.BT.vcycNum DATG.Targets.BT.ExactK3.completeBidirFive = 2) ∧
  -- (48) Target CH.IrregularFibersAndRecurrence: Arbitrary-Depth Irregular-Fiber CH(3) Stationary Closure
  (∀ {n : ℕ} {D : DATG.Core.Coverage.Digraph (Fin n)},
      DATG.Targets.CH.IrregularFibersAndRecurrence.InIrregularShortcutFreeClass D →
      DATG.Core.GaloisResidual.QFree D 3 ∧
      DATG.Targets.CH.SignedInverseAndStability.HereditaryWeightedCH D 3 ∧
      (∀ (_hcard : 2 ≤ n) (_hSC : D.IsStronglyConnected)
        {x π : Fin n → ℝ} (_hx : ∀ i, 0 < x i)
        (_hload : DATG.Core.StationaryQuadratic.loadMatrix D 3 *ᵥ x = fun _ => 1)
        (_hπ_pos : ∀ i, 0 < π i)
        (_hPπ : (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π),
        let s := DATG.Core.StationaryQuadratic.outMass D x
        let m := DATG.Core.StationaryQuadratic.dualProb π s
        let h := DATG.Core.StationaryQuadratic.normPotential π x s
        let z := DATG.Core.StationaryQuadratic.dualPotential π x s
        DATG.Core.StationaryQuadratic.stationaryQuad D 3 m ≤ 1 ∧
        1 ≤ ∑ i : Fin n, x i ∧
        (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
          0 ≤ DATG.Core.StationaryQuadratic.powerScore D x h β ∧
          0 ≤ DATG.Core.StationaryQuadratic.tiltedScore D x z (fun u => u ^ β)) ∧
        0 ≤ DATG.Core.StationaryQuadratic.stationaryScore D x π)) ∧
  -- (49) Target CH.IrregularFibersAndRecurrence: Universal Weighted All-q ≥ 2 CH (100 q δ ≤ 127 W)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {q : ℕ}, 2 ≤ q →
      ∀ (D : DATG.Core.Coverage.Digraph V) {w : V → ℝ},
      DATG.Core.GaloisResidual.QFree D q → (∀ v, 0 ≤ w v) →
      0 < DATG.Core.LayeredGirth.totalWeight w →
      (∀ δ : ℝ, (∀ v, 0 < w v → δ ≤ DATG.Core.LayeredGirth.wOutDeg D w v) →
        100 * (q : ℝ) * δ ≤ 127 * DATG.Core.LayeredGirth.totalWeight w) ∧
      (∀ m : ℝ, (∀ v, 0 < w v → m ≤ w v + (q : ℝ) * DATG.Core.LayeredGirth.wOutDeg D w v) →
        100 * m ≤ 127 * DATG.Core.LayeredGirth.totalWeight w)) ∧
  -- (50) Target CH.IrregularFibersAndRecurrence: Weighted q ≥ 27 CH (4 q δ ≤ 5 W)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {q : ℕ}, 27 ≤ q →
      ∀ (D : DATG.Core.Coverage.Digraph V) {w : V → ℝ},
      DATG.Core.GaloisResidual.QFree D q → (∀ v, 0 ≤ w v) →
      0 < DATG.Core.LayeredGirth.totalWeight w →
      (∀ δ : ℝ, (∀ v, 0 < w v → δ ≤ DATG.Core.LayeredGirth.wOutDeg D w v) →
        4 * (q : ℝ) * δ ≤ 5 * DATG.Core.LayeredGirth.totalWeight w) ∧
      (∀ m : ℝ, (∀ v, 0 < w v → m ≤ w v + (q : ℝ) * DATG.Core.LayeredGirth.wOutDeg D w v) →
        4 * m ≤ 5 * DATG.Core.LayeredGirth.totalWeight w)) ∧
  -- (51) Target CH.IrregularFibersAndRecurrence: Weighted q ≥ 116 CH (5 q δ ≤ 6 W)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {q : ℕ}, 116 ≤ q →
      ∀ (D : DATG.Core.Coverage.Digraph V) {w : V → ℝ},
      DATG.Core.GaloisResidual.QFree D q → (∀ v, 0 ≤ w v) →
      0 < DATG.Core.LayeredGirth.totalWeight w →
      (∀ δ : ℝ, (∀ v, 0 < w v → δ ≤ DATG.Core.LayeredGirth.wOutDeg D w v) →
        5 * (q : ℝ) * δ ≤ 6 * DATG.Core.LayeredGirth.totalWeight w) ∧
      (∀ m : ℝ, (∀ v, 0 < w v → m ≤ w v + (q : ℝ) * DATG.Core.LayeredGirth.wOutDeg D w v) →
        5 * m ≤ 6 * DATG.Core.LayeredGirth.totalWeight w)) ∧
  -- (52) Target CH.IrregularFibersAndRecurrence: Weighted Asymptotic Tail (q - √(8q) + 10) δ ≤ W (q ≥ 116)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {q : ℕ}, 116 ≤ q →
      ∀ (D : DATG.Core.Coverage.Digraph V) {w : V → ℝ},
      DATG.Core.GaloisResidual.QFree D q → (∀ v, 0 ≤ w v) →
      0 < DATG.Core.LayeredGirth.totalWeight w →
      (∀ δ : ℝ, (∀ v, 0 < w v → δ ≤ DATG.Core.LayeredGirth.wOutDeg D w v) →
        ((q : ℝ) - Real.sqrt (8 * (q : ℝ)) + 10) * δ ≤ DATG.Core.LayeredGirth.totalWeight w) ∧
      (∀ m : ℝ, (∀ v, 0 < w v → m ≤ w v + (q : ℝ) * DATG.Core.LayeredGirth.wOutDeg D w v) →
        ((q : ℝ) - Real.sqrt (8 * (q : ℝ)) + 10) * m ≤
          (q : ℝ) * DATG.Core.LayeredGirth.totalWeight w)) ∧
  -- (53) Target ES.TwoFoldThresholdPlanar: 2-Fold 9-Color Local Threshold Law L₉ Kernel-Perfection
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V) (T : Finset V)
      {f : V → Finset (Fin 9)},
      (∀ v ∈ T, (f v).Nonempty) →
      (∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v)) →
      ∀ π : Equiv.Perm (Fin 9),
      D.IsKernelPerfect (DATG.Targets.ES.TwoFoldThresholdPlanar.twoFoldThresholdSet D T f π)) ∧
  -- (54) Target ES.TwoFoldThresholdPlanar: Zero-4CT Planar Δ⁻ ≤ 3 ⇒ v_QK ≤ 6356 / 12475
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      G.SinkFree → (∀ v : M.Vertex, (G.inN {v}).card ≤ 3) →
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR G) (6356 / 12475 : ℝ) ∧
      12475 * G.q2 ≤ 6356 * Fintype.card M.Vertex ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (DATG.Core.Bridges.covToHR G).IsQuasiKernel 2 Q ∧
          12475 * ∑ v ∈ Q, w v ≤ 6356 * ∑ v : M.Vertex, w v) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (DATG.Core.Bridges.covToDPCG G).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)],
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG G) 2 ≤ 6356 / 12475)) ∧
  -- (55) Target ES.TwoFoldThresholdPlanar: Zero-4CT Planar Δ⁻ ≤ 2 Independent-Set Exit Trace ≤ 1169 / 3438
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      (∀ v : M.Vertex, (G.inN {v}).card ≤ 2) →
      ∀ (S : Finset M.Vertex), (DATG.Core.Bridges.covToHR G).IsIndep S →
      ∀ (ex : M.Vertex → M.Vertex),
      (∀ v : M.Vertex, (DATG.Core.Bridges.covToHR G).adj v (ex v)) →
      DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb
        (DATG.Core.Bridges.covToHR G) (S.image ex) (2269 / 3438 : ℝ) ∧
      ∃ ν : Finset M.Vertex → ℝ,
        DATG.Core.HoleRotation.Digraph.IsProbDist ((DATG.Core.Bridges.covToHR G).qkFinset 2) ν ∧
        ∀ s ∈ S,
          ∑ Q ∈ (DATG.Core.Bridges.covToHR G).qkFinset 2, (if s ∈ Q then ν Q else 0) ≤
            1169 / 3438) ∧
  -- (56) Target ES.TwoFoldThresholdPlanar: Zero-4CT Oriented Diamond-Free & C₄-Free Planar KP Floors
  ((∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart),
      M.IsPlanarMap → M.IsSimpleMap → DATG.Targets.NL.HereditaryAndC4Free.IsDiamondFreeMap M →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      (∀ u v : M.Vertex, G.adj u v → ¬ G.adj v u) →
      ∃ K : Finset M.Vertex, (DATG.Core.Bridges.covToHR G).IsKernelPerfect K ∧
        17053 * Fintype.card M.Vertex ≤ 37050 * K.card) ∧
    (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart),
      M.IsPlanarMap → M.IsSimpleMap → DATG.Targets.NL.HereditaryAndC4Free.IsC4FreeMap M →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      (∀ u v : M.Vertex, G.adj u v → ¬ G.adj v u) →
      ∃ K : Finset M.Vertex, (DATG.Core.Bridges.covToHR G).IsKernelPerfect K ∧
        49687 * Fintype.card M.Vertex ≤ 103740 * K.card)) ∧
  -- (57) Target ES.TwoFoldThresholdPlanar: Global Unbounded-Δ⁻ Planar High-Indegree Core < 7/12 Mixture
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      G.SinkFree → ∀ {ε₄ : ℝ}, 0 < ε₄ →
      (∀ U : Finset M.Vertex,
        U ⊆ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (DATG.Core.Bridges.covToHR G).inDeg v) →
        DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb
          (DATG.Core.Bridges.covToHR G) U (5 / 12 + ε₄)) →
      let θ_vqk : ℝ := 7 / 12 - 1077 * ε₄ / (7252 + 14820 * ε₄)
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR G) θ_vqk ∧
      θ_vqk < 7 / 12 ∧
      ((G.q2 : ℝ) ≤ θ_vqk * (Fintype.card M.Vertex : ℝ)) ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (DATG.Core.Bridges.covToHR G).IsQuasiKernel 2 Q ∧
          ∑ v ∈ Q, w v ≤ θ_vqk * ∑ v : M.Vertex, w v) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (DATG.Core.Bridges.covToDPCG G).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG G) 2)],
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG G) 2 ≤ θ_vqk)) ∧
  -- (58) Target ES.TwoFoldThresholdPlanar: Independent & Triangle-Free High-Indegree Core < 7/12
  ((∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) → G.SinkFree →
      (DATG.Core.Bridges.covToHR G).IsIndep
        (Finset.univ.filter (fun v : M.Vertex => 4 ≤ (DATG.Core.Bridges.covToHR G).inDeg v)) →
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR G) (8645 / 15897 : ℝ) ∧
      15897 * G.q2 ≤ 8645 * Fintype.card M.Vertex) ∧
    (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) → G.SinkFree →
      (∀ u ∈ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (DATG.Core.Bridges.covToHR G).inDeg v),
        ∀ v ∈ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (DATG.Core.Bridges.covToHR G).inDeg v),
        ∀ w ∈ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (DATG.Core.Bridges.covToHR G).inDeg v),
        M.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj v w → ¬ M.toSimpleGraph.Adj u w) →
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR G) (4861 / 8487 : ℝ) ∧
      8487 * G.q2 ≤ 4861 * Fintype.card M.Vertex)) ∧
  -- (59) Target ES.TwoFoldThresholdPlanar: C₉ Antihole 5/12 Sharpness & Vacated-Disk 9/2 Wall
  (((∀ u v : Fin 9,
      DATG.Targets.ES.TwoFoldThresholdPlanar.C9Antihole.adj u v →
      ¬ DATG.Targets.ES.TwoFoldThresholdPlanar.C9Antihole.adj v u) ∧
    (∀ v : Fin 9,
      DATG.Targets.ES.TwoFoldThresholdPlanar.C9Antihole.inDeg v = 3 ∧
      DATG.Targets.ES.TwoFoldThresholdPlanar.C9Antihole.outDeg v = 3) ∧
    (∀ v : Fin 9,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        v ∈ DATG.Targets.ES.TwoFoldThresholdPlanar.twoFoldThresholdSet
          DATG.Targets.ES.TwoFoldThresholdPlanar.C9Antihole Finset.univ
          DATG.Targets.ES.TwoFoldThresholdPlanar.c9AntiholeColor π)).card : ℝ) / 362880 = 5 / 12)) ∧
    (∀ a b : ℤ, 2 * (a - 4 * b) < b ↔ 2 * a < 9 * b)) ∧
  -- (60) Target ES.RescuedSixColorAndGlobalSix: Δ⁻ ≤ 3 Rescued 6-Color KP Cover ≥ 51 / 130
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, (D.inN {v}).card ≤ 3) →
      DATG.Targets.ES.BrooksAndPlanar.HasKPCoverProb
        (DATG.Core.Bridges.covToHR D) Finset.univ (51 / 130 : ℝ) ∧
      D.HasCovGe (51 / 130 : ℝ) ∧
      (51 / 130 : ℝ) ≤ D.gammaCov) ∧
  -- (61) Target ES.RescuedSixColorAndGlobalSix: Unconditional Δ⁻ ≤ 4 ⇒ v_QK ≤ 79 / 130
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 4) →
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR D) (79 / 130 : ℝ) ∧
      130 * D.q2 ≤ 79 * Fintype.card V ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ Q : Finset V, (DATG.Core.Bridges.covToHR D).IsQuasiKernel 2 Q ∧
          130 * ∑ v ∈ Q, w v ≤ 79 * ∑ v : V, w v) ∧
      (∀ [Nonempty V] [DecidableRel (DATG.Core.Bridges.covToDPCG D).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG D) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG D) 2)],
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG D) 2 ≤ 79 / 130)) ∧
  -- (62) Target ES.RescuedSixColorAndGlobalSix: Unconditional Nonplanar Δ⁻ ≤ 3 ⇒ v_QK ≤ 53 / 105
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 3) →
      DATG.Targets.ES.BrooksAndPlanar.HasQKLoadLe (DATG.Core.Bridges.covToHR D) (53 / 105 : ℝ) ∧
      105 * D.q2 ≤ 53 * Fintype.card V ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ Q : Finset V, (DATG.Core.Bridges.covToHR D).IsQuasiKernel 2 Q ∧
          105 * ∑ v ∈ Q, w v ≤ 53 * ∑ v : V, w v) ∧
      (∀ [Nonempty V] [DecidableRel (DATG.Core.Bridges.covToDPCG D).adj]
        [Fintype (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG D) 2)]
        [Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.covToDPCG D) 2)],
        DATG.Core.DPCG.vQK (DATG.Core.Bridges.covToDPCG D) 2 ≤ 53 / 105)) ∧
  -- (63) Target ES.RescuedSixColorAndGlobalSix: Upgraded Unconditional Δ⁻ ≤ 6 (3695 q₂ ≤ 1902 |V|)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) →
      3695 * D.q2 ≤ 1902 * Fintype.card V) ∧
  -- (64) Target ES.RescuedSixColorAndGlobalSix: Upgraded Unconditional Δ⁻ ≤ 7 (1184 q₂ ≤ 657 |V|)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 7) →
      1184 * D.q2 ≤ 657 * Fintype.card V) ∧
  -- (65) Target ES.RescuedSixColorAndGlobalSix: Auto-Peel Unrestricted W₄ ∪ W₅ Half Closure at Δ⁻ ≤ 6
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) →
      (let H_D := DATG.Core.Bridges.covToHR D
       ∃ d : DATG.Targets.ES.AsymFiveAndWeightedDAG.MinQKDecomp H_D,
         let W₄ : Finset V := d.H.filter (fun v => d.w v = 4)
         let Cyc₄ : Finset V := W₄.filter (fun v => Relation.TransGen (H_D.asym.stepIn W₄) v v)
         let C₅fam : Finset (Finset V) :=
           (d.H.powersetCard 5).filter
             (DATG.Targets.ES.RescuedSixColorAndGlobalSix.IsRegFiveTournamentW3 H_D d.w)
         let H₀ : Finset V := d.H \ (Cyc₄ ∪ C₅fam.biUnion id)
         ∀ v ∈ H₀, (d.w v = 2 ∨ d.w v = 3) → H_D.asym.inDegOn H₀ v + d.w v ≤ 4) →
      2 * D.q2 ≤ Fintype.card V) ∧
  -- (66) Target ES.RescuedSixColorAndGlobalSix: Certified pOrd Dual Wall & H₈^rot Refutation
  ((∀ (qFn : ℕ → ℝ) (α γ lam β : ℝ),
      qFn 2 ≤ 1 / 2 → 1 ≤ α → 3 * α - 3 / 2 ≤ γ →
      0 ≤ DATG.Targets.ES.UnconditionalSixReselection.FResel 6 qFn α γ lam β 3 0 0 →
      0 ≤ DATG.Targets.ES.UnconditionalSixReselection.FResel 6 qFn α γ lam β 3 1 1 →
      (1 / 30 : ℝ) ≤ lam) ∧
    (DATG.Targets.ES.RescuedSixColorAndGlobalSix.H8rot.IsOriented ∧
      (∀ v : Fin 8, DATG.Targets.ES.RescuedSixColorAndGlobalSix.H8rot.inDeg v ≤ 2) ∧
      (∀ S : Finset (Fin 8),
        DATG.Targets.ES.RescuedSixColorAndGlobalSix.H8rot.IsAcyclic S → S.card ≤ 5))) ∧
  -- (67) Target Tuza.InterfaceCoupledNibble: Re-Optimized Residual & Small-X Capped Closure
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (F E : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)), E ⊆ F →
      ∀ (C_E : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D)),
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriCover D E C_E →
      25 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℝ) ≤
        25 * (C_E.card : ℝ) +
        42 * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D
          (DATG.Targets.Tuza.InterfaceCoupledNibble.residualAfterCover D F C_E)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D))
      (x : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D → ℝ)
      (z : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F} → ℝ),
      (∀ e, 0 ≤ x e) →
      (∀ t : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F},
        1 ≤ (∑ e : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D,
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.selectedMatrix D F t e : ℝ) * x e) +
            z t) →
      let E : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D) :=
        F.filter fun T => ∃ hT : T ∈ F, (1 / 100 : ℝ) < z ⟨T, hT⟩
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℝ) ≤
        (56 / 33 : ℝ) * (∑ e : DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D, x e) +
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D E : ℝ))) ∧
  -- (68) Target Tuza.InterfaceCoupledNibble: Interface Packing-Gain Closure
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V)
      (F E : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)), E ⊆ F →
      let R := DATG.Targets.Tuza.InterfaceCoupledNibble.interfaceArcs D F E
      let E' := DATG.Targets.Tuza.InterfaceCoupledNibble.residualAfterCover D E R
      let F' := DATG.Targets.Tuza.InterfaceCoupledNibble.residualAfterCover D (F \ E) R
      Disjoint (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.usedArcs D E')
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.usedArcs D F') ∧
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D E' +
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F' ≤
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F ∧
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F : ℝ) ≤
        (R.card : ℝ) + (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D E' : ℝ) +
        (42 / 25 : ℝ) * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F') ∧
  -- (69) Target Tuza.InterfaceCoupledNibble: Hereditary Cap-3 Interface < 2ν Closure (92τ ≤ 183ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented →
      ∀ (F E : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)), E ⊆ F →
      let R := DATG.Targets.Tuza.InterfaceCoupledNibble.interfaceArcs D F E
      let E' := DATG.Targets.Tuza.InterfaceCoupledNibble.residualAfterCover D E R
      let F' := DATG.Targets.Tuza.InterfaceCoupledNibble.residualAfterCover D (F \ E) R
      let dNu : ℕ :=
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F -
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D E' +
           DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F')
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.MultCap D E 3 →
      DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F' ≤
        (100 / 99 : ℝ) * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F' : ℝ) →
      (R.card : ℝ) ≤ (45 / 23 : ℝ) * (dNu : ℝ) +
        (1 / 46 : ℝ) * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℝ) →
      92 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D F ≤
        183 * DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F) ∧
  -- (70) Target Tuza.InterfaceCoupledNibble: D_{5block}(q) Zero-Parasitic-C₃ & MOLS Degenerate Dual
  ((∀ {q : ℕ}, 2 ≤ q →
      (DATG.Targets.Tuza.InterfaceCoupledNibble.d5BlockDigraph q).IsOriented ∧
      Fintype.card (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri
        (DATG.Targets.Tuza.InterfaceCoupledNibble.d5BlockDigraph q)) = 5 * q + 5 * q ^ 3 ∧
      DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
        (DATG.Targets.Tuza.InterfaceCoupledNibble.d5BlockDigraph q) = 5 * q ^ 2) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)], 5 ≤ p →
      let D := DATG.Targets.Tuza.InterfaceCoupledNibble.molsDigraph p
      let F := DATG.Targets.Tuza.InterfaceCoupledNibble.molsFamily p
      let E := DATG.Targets.Tuza.InterfaceCoupledNibble.molsEP p
      let R := DATG.Targets.Tuza.InterfaceCoupledNibble.interfaceArcs D F E
      D.IsOriented ∧
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F = 5 * p ^ 2 ∧
      R.card = 5 * p ^ 2 ∧
      (R.card : ℝ) +
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel D
          (DATG.Targets.Tuza.InterfaceCoupledNibble.residualAfterCover D E R) : ℝ) +
        (42 / 25 : ℝ) * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D
          (DATG.Targets.Tuza.InterfaceCoupledNibble.residualAfterCover D (F \ E) R) =
        (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℝ))) ∧
  -- (71) Target Tuza.InterfaceCoupledNibble: Mantel 3/2 Labeling Floor & Simple-Graph H₁₀ Exclusion
  ((∀ {Alph : Type u} [Fintype Alph] [DecidableEq Alph],
      0 < Fintype.card Alph →
      ∀ (S_half : Finset (Alph × Alph)),
      (∀ i j k : Alph, (j, k) ∈ S_half ∨ (k, i) ∈ S_half) →
      (3 / 2 : ℝ) ≤ 2 * ((S_half.card : ℝ) / (Fintype.card Alph : ℝ) ^ 2)) ∧
    (∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ¬ ∃ (fEdge : Fin 14 → Sym2 V)
          (fTri : Fin 10 → DATG.Targets.Tuza.UndirectedFrontier.UndirTri G),
        Function.Injective fEdge ∧ Function.Injective fTri ∧
        (∀ c : Fin 14, fEdge c ∈ G.edgeFinset) ∧
        (∀ r : Fin 10, ∀ c : Fin 14,
          c ∈ DATG.Targets.Tuza.PotentialRoundingFortyTwo.h10Cols r ↔
            fEdge c ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges (fTri r)))) ∧
  -- (72) Target Tuza.UndirectedCapThreeAndRounding: Unconditional Cap-3 K₄-Free Tuza (19τ ≤ 41ν & 4976τ ≤ 10725ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)},
      DATG.Targets.Tuza.UndirectedFrontier.UndirMultCap G H 3 →
      19 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        41 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H ∧
      4976 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        10725 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (73) Target Tuza.UndirectedCapThreeAndRounding: Exact-3-Regular K₄-Free Tuza (19τ ≤ 40ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)},
      (∀ t ∈ H, ∀ e ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t,
        DATG.Targets.Tuza.UndirectedFrontier.undirEdgeMult G H e = 3) →
      19 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        40 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (74) Target Tuza.UndirectedCapThreeAndRounding: Subfamily Krivelevich (τ ≤ 2τ*) & Heavy-Free K₄-Free (2τ ≤ 5ν)
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      (DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H : ℝ) ≤
        2 * DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G H) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G))
        (x : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ),
      DATG.Core.TotalUnimodularity.IsFracCover
        (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G H) (fun _ => 1) x →
      ∑ e, x e = DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G H →
      (∀ e, x e < 1 / 2) →
      2 * (DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H : ℝ) ≤
        3 * DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G H ∧
      2 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        5 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H)) ∧
  -- (75) Target Tuza.UndirectedCapThreeAndRounding: Strict 2-Colorable K₄-Free Tuza ((1+√17)/2 & 16τ ≤ 41ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)},
      DATG.Targets.Tuza.UndirectedCapThreeAndRounding.IsStrictTwoColorable G H →
      (DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H : ℝ) ≤
        ((1 + Real.sqrt 17) / 2) * (DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H : ℝ) ∧
      16 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        41 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
  -- (76) Target Tuza.UndirectedCapThreeAndRounding: Staton Subcubic Link-Peeling (5τ ≤ 12ν) & adv21 Refutation
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      (∀ H' ⊆ H, H'.Nonempty →
        ∃ z : V,
          (DATG.Targets.Tuza.UndirectedFrontier.triLink G H' z).edgeFinset.Nonempty ∧
          (DATG.Targets.Tuza.UndirectedFrontier.triLink G H' z).CliqueFree 3 ∧
          ∀ v : V, (DATG.Targets.Tuza.UndirectedFrontier.triLink G H' z).degree v ≤ 3) →
      5 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        12 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
    (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.adv21Graph.Connected ∧
      (∀ v : Fin 21, DATG.Targets.Tuza.UndirectedCapThreeAndRounding.adv21Graph.degree v ≤ 3) ∧
      DATG.Targets.Tuza.UndirectedCapThreeAndRounding.adv21Graph.CliqueFree 3 ∧
      ¬ DATG.Targets.Tuza.UndirectedFrontier.HasLinkMatchingCover
        DATG.Targets.Tuza.UndirectedCapThreeAndRounding.adv21Graph)) ∧
  -- (77) Target Tuza.UndirectedCapThreeAndRounding: K₄-Free Integrality Gap sup = 2, mcGeeP3 & Dense 41/20
  ((∀ {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.CliqueFree 4 ∧
        0 < DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G
          (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) ∧
        (2 - ε) * DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G
          (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) ≤
          (DATG.Targets.Tuza.UndirectedFrontier.tauUndir G
            (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) : ℝ) ∧
        (2 - ε) * (DATG.Targets.Tuza.UndirectedFrontier.nuUndir G
            (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) : ℝ) ≤
          (DATG.Targets.Tuza.UndirectedFrontier.tauUndir G
            (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) : ℝ)) ∧
    (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.mcGeeP3.CliqueFree 4 ∧
      (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris
        DATG.Targets.Tuza.UndirectedCapThreeAndRounding.mcGeeP3).card = 48 ∧
      DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir
        DATG.Targets.Tuza.UndirectedCapThreeAndRounding.mcGeeP3
        (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris
          DATG.Targets.Tuza.UndirectedCapThreeAndRounding.mcGeeP3) ≤ 18) ∧
    (∀ {η : ℝ}, 0 < η →
      ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        N ≤ Fintype.card V →
        (DATG.Targets.Tuza.UndirectedFrontier.tauUndir G
          (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) : ℝ) ≤
          (41 / 20 : ℝ) * (DATG.Targets.Tuza.UndirectedFrontier.nuUndir G
            (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) : ℝ) +
          η * (Fintype.card V : ℝ) ^ 2)) ∧
  -- (78) Target Tuza.K4FreeGlobalFiftyNine: Global Unconditional K₄-Free Undirected Tuza (59τ ≤ 153ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      59 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G
        (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) ≤
      153 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G
        (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G)) ∧
  -- (79) Target Tuza.K4FreeGlobalFiftyNine: Global (K₄, W₅)-Free Undirected Tuza (22τ ≤ 57ν)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      DATG.Targets.Tuza.UndirectedFrontier.W5Free G
        (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) →
      22 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G
        (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G) ≤
      57 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G
        (DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G)) ∧
  -- (80) Target Tuza.K4FreeGlobalFiftyNine: Marked-Packing Cover (9ν) & Light-Center Base Cover (3ν)
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H N ℳ : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)},
      DATG.Targets.Tuza.UndirectedFrontier.IsUndirTriPacking G H N →
      DATG.Targets.Tuza.UndirectedFrontier.IsUndirTriPacking G H ℳ →
      (∀ d ∈ ℳ,
        (DATG.Targets.Tuza.UndirectedFrontier.triEdges d ∩
          DATG.Targets.Tuza.K4FreeGlobalFiftyNine.packEdges N).card = 1) →
      DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H + 6 * N.card + 2 * ℳ.card ≤
        9 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ {H M S₁ : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)},
      DATG.Targets.Tuza.UndirectedFrontier.IsUndirTriPacking G H M →
      M.card = DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H →
      S₁ ⊆ M →
      ∀ (priv : DATG.Targets.Tuza.UndirectedFrontier.UndirTri G →
        DATG.Targets.Tuza.UndirectedFrontier.UndirTri G),
      (∀ I ∈ S₁, priv I ∈ H) →
      (∀ I ∈ S₁, priv I ≠ I) →
      (∀ I ∈ S₁, ¬ Disjoint (DATG.Targets.Tuza.UndirectedFrontier.triEdges (priv I))
        (DATG.Targets.Tuza.UndirectedFrontier.triEdges I)) →
      (∀ I ∈ S₁, ∀ J ∈ M, J ≠ I →
        Disjoint (DATG.Targets.Tuza.UndirectedFrontier.triEdges (priv I))
          (DATG.Targets.Tuza.UndirectedFrontier.triEdges J)) →
      (∀ I ∈ S₁, ∀ T ∈ H, T ∉ M →
        ¬ Disjoint (DATG.Targets.Tuza.UndirectedFrontier.triEdges T)
          (DATG.Targets.Tuza.UndirectedFrontier.triEdges I) →
        (∀ J ∈ M, J ≠ I →
          Disjoint (DATG.Targets.Tuza.UndirectedFrontier.triEdges T)
            (DATG.Targets.Tuza.UndirectedFrontier.triEdges J)) → T = priv I) →
      (∀ I₁ ∈ S₁, ∀ I₂ ∈ S₁, I₁ ≠ I₂ →
        Disjoint (DATG.Targets.Tuza.UndirectedFrontier.triEdges (priv I₁))
          (DATG.Targets.Tuza.UndirectedFrontier.triEdges (priv I₂))) →
      DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H + 2 * S₁.card ≤
        3 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H))

/-- **Bundle 18 (`datg_bundle_v41_modular_engines_and_frontier`)**: DATG v4.1 Suite — Sovereign
Core Engines #49–#55 (`FeedbackArcDeficit`, `AcyclicPlanarColoring`, `ListColoring`, `LovaszTheta`,
`SPaths`, `StationaryReset`, `VariablePriceBalls`) and all 7 new Target modules (`BT.ExactK3`,
`CH.IrregularFibersAndRecurrence`, `ES.TwoFoldThresholdPlanar`, `ES.RescuedSixColorAndGlobalSix`,
`Tuza.InterfaceCoupledNibble`, `Tuza.UndirectedCapThreeAndRounding`, `Tuza.K4FreeGlobalFiftyNine`)
(`80` flagship theorems). -/
theorem datg_bundle_v41_modular_engines_and_frontier :
    V41ModularEnginesAndFrontierSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ D hQ w hw
    exact DATG.Core.FeedbackArcDeficit.qFree3_vertexWeighted_fas_le_nonEdgeWeight hQ hw
  · intro V _ _ D hQ w hw hne
    exact DATG.Core.FeedbackArcDeficit.qFree3_vertexWeighted_fas_lt_nonEdgeWeight hQ hw hne
  · intro V _ _ D hQ hne
    exact DATG.Core.FeedbackArcDeficit.qFree3_fas_lt_nonEdgeCount hQ hne
  · intro V _ _ ι D col hQ hCM w hw
    exact DATG.Core.FeedbackArcDeficit.completeMultipartite_qFree3_vertexWeighted_two_mul_fas_le_nonEdgeWeight hQ hCM hw
  · intro k
    exact DATG.Core.FeedbackArcDeficit.dirCycle4Blowup_sharp_half k
  · intro V _ _ D
    exact DATG.Core.FeedbackArcDeficit.tauFasStar_eq_nuArcCycStar D
  · intro V _ _ _ D hQ r hr hdeg
    exact DATG.Core.FeedbackArcDeficit.qFree3_minOutDeg_le_fasNum_le_nonEdgeCount hQ r hr hdeg
  · intro D _ _ M hP
    exact DATG.Core.AcyclicPlanarColoring.planar_combMap_hasAcyclicEightColoring M hP
  · intro D _ _ M hP G_or hOr hsub
    exact DATG.Core.AcyclicPlanarColoring.planar_combMap_oriented_hasDirectedAcyclicFourColoring M hP G_or hOr hsub
  · intro D _ _ M hP hS hg8
    exact DATG.Core.AcyclicPlanarColoring.planar_girth8_hasAcyclicThreeColoring M hP hS hg8
  · intro D _ _ M hP hS hg6
    exact DATG.Core.AcyclicPlanarColoring.planar_girth6_hasAcyclicFourColoring M hP hS hg6
  · intro V _ _ G hmad
    exact DATG.Core.AcyclicPlanarColoring.mad_lt_eight_thirds_hasAcyclicThreeColoring hmad
  · intro V _ _ G hmad
    exact DATG.Core.AcyclicPlanarColoring.mad_lt_three_hasAcyclicFourColoring hmad
  · intro V _ _ G hΔ
    exact ⟨DATG.Core.AcyclicPlanarColoring.subcubic_hasAcyclicFourColoring hΔ,
      fun G_or hOr hsub =>
        DATG.Core.AcyclicPlanarColoring.subcubic_oriented_hasDirectedAcyclicTwoColoring hΔ G_or hOr hsub⟩
  · exact ⟨fun M hP hS hg6 G_or hOr hsub =>
        DATG.Core.AcyclicPlanarColoring.planar_girth6_oriented_hasDirectedAcyclicTwoColoring M hP hS hg6 G_or hOr hsub,
      fun hK4 G_or hOr hsub =>
        DATG.Core.AcyclicPlanarColoring.k4MinorFree_oriented_hasFracAcyclicCover_threeHalves hK4 G_or hOr hsub⟩
  · intro D _ _ M hP
    exact DATG.Core.ListColoring.planar_combMap_five_choosable M hP
  · intro V C _ _ _ G Δ hBip hΔ L hL
    exact DATG.Core.ListColoring.bipartite_lineGraph_hasListColoring G Δ hBip hΔ L hL
  · intro C _ n L hL
    exact DATG.Core.ListColoring.dinitz_latin_square_list_coloring n L hL
  · intro A B _ _ U prefA _ prefB _
    exact DATG.Core.ListColoring.exists_stable_matching U prefA prefB
  · intro V C _ _ _ D hKP L hL
    exact DATG.Core.ListColoring.hasListColoring_of_kernelPerfect_outDeg_lt D hKP L hL
  · exact ⟨fun M hP hg => DATG.Core.ListColoring.planar_girth6_three_choosable M hP hg,
      fun M hP hg => DATG.Core.ListColoring.planar_girth5_four_choosable M hP hg⟩
  · intro D _ _ M hP hBip
    exact DATG.Core.ListColoring.planar_bipartite_three_choosable M hP hBip
  · intro V _ _ G
    exact DATG.Core.LovaszTheta.lovaszTheta_strong_duality G
  · intro V _ _ G
    exact DATG.Core.LovaszTheta.lovasz_sandwich G
  · intro V W _ _ G H
    exact DATG.Core.LovaszTheta.lovaszTheta_strongProd G H
  · intro V _ G
    exact DATG.Core.LovaszTheta.shannonCapacity_le_lovaszTheta G
  · exact ⟨DATG.Core.LovaszTheta.lovaszTheta_C5_eq_sqrt_five,
      DATG.Core.LovaszTheta.shannonCapacity_C5_eq_sqrt_five,
      DATG.Core.LovaszTheta.C5_strict_sandwich.1,
      DATG.Core.LovaszTheta.C5_strict_sandwich.2⟩
  · intro V _ _ _ G d hd hreg
    exact DATG.Core.LovaszTheta.lovaszTheta_le_hoffman_of_regular hd hreg
  · exact ⟨fun G => ⟨DATG.Core.LovaszTheta.indepNum_le_schrijverTheta G,
        DATG.Core.LovaszTheta.schrijverTheta_le_lovaszTheta G,
        DATG.Core.LovaszTheta.schrijverTheta_strong_duality G⟩,
      DATG.Core.LovaszTheta.schrijverTheta_C5_eq_sqrt_five⟩
  · intro R E _ _ _ _ cols hrow
    exact DATG.Core.LovaszTheta.hypergraph_nu_le_lovaszTheta_le_nuStar cols hrow
  · intro V _ _ G A
    exact ⟨fun X => DATG.Core.SPaths.gallai_aPaths_weak G A X,
      DATG.Core.SPaths.gallai_aPaths_minMax G A⟩
  · intro V _ _ G r S hdisj
    exact ⟨fun P => DATG.Core.SPaths.mader_sPaths_weak G hdisj P,
      DATG.Core.SPaths.mader_sPaths_minMax G hdisj⟩
  · intro V _ _ G r S hdisj hsing
    exact DATG.Core.SPaths.mader_singleton_gallai_collapse G hdisj hsing
  · intro V _ _ G S hdisj
    exact DATG.Core.SPaths.mader_r2_menger_collapse G S hdisj
  · intro V _ _ D
    exact DATG.Core.SPaths.dirCyclePackNum_eq_sum_sccs D
  · intro V _ _ D hOr hdom c₁ c₂ hc₁ hc₂ hdisj hnoarc
    exact DATG.Core.SPaths.arcDominated_three_disjoint_of_no_arc_to_induced hOr hdom hc₁ hc₂ hdisj hnoarc
  · intro V _ _ D hcard hSC hOr x π hx hload hπ_pos hPπ hU
    rcases hU with hu1 | hu2
    · exact DATG.Core.StationaryReset.u1_nonneg_implies_sigma_ge_one hcard hSC hOr hx hload hπ_pos hPπ hu1
    · exact DATG.Core.StationaryReset.u2_nonneg_implies_sigma_ge_one hcard hSC hOr hx hload hπ_pos hPπ hu2
  · refine ⟨?_, ?_⟩
    · intro ι _ _ A hA_nn hA1 p hp_nn hp_sum α hα0 hα1
      exact DATG.Core.StationaryReset.existsUnique_geometric_reset_law hA_nn hA1 hp_nn hp_sum hα0 hα1
    · intro ι _ _ A hA_nn hA1 p ψ μ hp_pos hp_sum hψ_sum hAψ α K hα0 hα1 hK_nn hAK hμ hαk2
      exact DATG.Core.StationaryReset.geometric_reset_variance_damping_bound
        hA_nn hA1 hp_pos hp_sum hψ_sum hAψ hα0 hα1 hK_nn hAK hμ hαk2
  · exact DATG.Core.StationaryReset.squared_reset_damping_refuted_eight
  · intro ι _ _ B q hq hcardB hSCB hQB α _ _ _ F hQF x m hx hload hm_pos hm_sum hLm hfib
    exact DATG.Core.StationaryReset.irregular_fiber_stationary_concentration
      hq hcardB hSCB hQB hQF hx hload hm_pos hm_sum hLm hfib
  · intro V _ _ D w z δ hw_nn hW_pos hz_bnds hz_feas hdeg
    exact DATG.Core.VariablePriceBalls.variable_price_variance_one_fifth D hw_nn hW_pos hz_bnds hz_feas hdeg
  · intro V _ _ D w lam δ g hw_nn hW_pos hlam_bnds hδ0 hg0 hlam_toll hdeg
    exact DATG.Core.VariablePriceBalls.independent_vertex_toll_contraction
      D hw_nn hW_pos hlam_bnds hδ0 hg0 hlam_toll hdeg
  · intro V _ _ D w z δ η hw_nn hW_pos hη_pos hz_bnds hz_feas hδ0 hdeg
    exact DATG.Core.VariablePriceBalls.small_price_toll_bound D hw_nn hW_pos hη_pos hz_bnds hz_feas hδ0 hdeg
  · intro m hm
    exact DATG.Core.VariablePriceBalls.small_price_leading_constant_sharp m hm
  · intro V _ _ _ D hdeg
    exact ⟨DATG.Targets.BT.ExactK3.bermond_thomassen_k3 D hdeg,
      DATG.Targets.BT.ExactK3.bermond_thomassen_k3_vcycNum D hdeg⟩
  · intro V _ _ _ D hdeg2 hexc
    exact DATG.Targets.BT.ExactK3.bermond_thomassen_k2_two_exceptions D hdeg2 hexc
  · exact DATG.Targets.BT.ExactK3.completeBidir_five_vcyc_two
  · intro n D hD
    exact DATG.Targets.CH.IrregularFibersAndRecurrence.irregular_fibers_ch3_stationary_closure hD
  · intro V _ _ q hq D w hQ hw hW
    exact DATG.Targets.CH.IrregularFibersAndRecurrence.ch_universal_weighted_127_100 hq D hQ hw hW
  · intro V _ _ q hq D w hQ hw hW
    exact DATG.Targets.CH.IrregularFibersAndRecurrence.ch_weighted_five_fourths_ge_27 hq D hQ hw hW
  · intro V _ _ q hq D w hQ hw hW
    exact DATG.Targets.CH.IrregularFibersAndRecurrence.ch_weighted_six_fifths_ge_116 hq D hQ hw hW
  · intro V _ _ q hq D w hQ hw hW
    exact DATG.Targets.CH.IrregularFibersAndRecurrence.ch_weighted_sqrt_eight_ge_116 hq D hQ hw hW
  · intro V _ D T f hfne hfadj π
    exact DATG.Targets.ES.TwoFoldThresholdPlanar.isKernelPerfect_twoFoldThresholdSet D T hfne hfadj π
  · intro Dart _ _ M hP G hsub hsf hΔ
    exact DATG.Targets.ES.TwoFoldThresholdPlanar.planar_deltaIn_le_three_vQK_le_6356_12475 M hP G hsub hsf hΔ
  · intro Dart _ _ M hP G hsub hΔ S hS ex hex
    exact DATG.Targets.ES.TwoFoldThresholdPlanar.planar_deltaIn_le_two_indep_trace_le_1169_3438 M hP G hsub hΔ S hS ex hex
  · exact ⟨fun M hP hS hDia G hsub hori =>
        DATG.Targets.ES.TwoFoldThresholdPlanar.planar_oriented_diamondFree_kp_17053_37050 M hP hS hDia G hsub hori,
      fun M hP hS hC4 G hsub hori =>
        DATG.Targets.ES.TwoFoldThresholdPlanar.planar_oriented_c4Free_kp_49687_103740 M hP hS hC4 G hsub hori⟩
  · intro Dart _ _ M hP G hsub hsf ε₄ hε hcore
    exact DATG.Targets.ES.TwoFoldThresholdPlanar.planar_highInDegCore_convex_mixture_vQK_lt_seven_twelfths
      M hP G hsub hsf hε hcore
  · exact ⟨fun M hP G hsub hsf hind =>
        let h := DATG.Targets.ES.TwoFoldThresholdPlanar.planar_indep_highInDegCore_vQK_le_8645_15897 M hP G hsub hsf hind
        ⟨h.1, h.2.1⟩,
      fun M hP G hsub hsf htf =>
        let h := DATG.Targets.ES.TwoFoldThresholdPlanar.planar_triangleFree_highInDegCore_vQK_le_4861_8487 M hP G hsub hsf htf
        ⟨h.1, h.2.1⟩⟩
  · exact ⟨⟨DATG.Targets.ES.TwoFoldThresholdPlanar.oriented_C9_antihole_twoFold_five_twelfths_sharp.1,
        DATG.Targets.ES.TwoFoldThresholdPlanar.oriented_C9_antihole_twoFold_five_twelfths_sharp.2.1,
        fun v => (DATG.Targets.ES.TwoFoldThresholdPlanar.oriented_C9_antihole_twoFold_five_twelfths_sharp.2.2.2.2 v).2⟩,
      DATG.Targets.ES.TwoFoldThresholdPlanar.vacatedDisk_star_listExtension_nine_halves_wall.{u}.1⟩
  · intro V _ _ D hΔ
    have h := DATG.Targets.ES.RescuedSixColorAndGlobalSix.deltaIn_le_three_kp_cover_51_130 D hΔ
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.RescuedSixColorAndGlobalSix.deltaIn_le_four_vQK_le_79_130 D hsf hΔ
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.RescuedSixColorAndGlobalSix.deltaIn_le_three_vQK_le_53_105 D hsf hΔ
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.RescuedSixColorAndGlobalSix.deltaIn_le_six_q2_le_1902_3695 D hsf hΔ
  · intro V _ _ D hsf hΔ
    exact DATG.Targets.ES.RescuedSixColorAndGlobalSix.deltaIn_le_seven_q2_le_657_1184 D hsf hΔ
  · intro V _ _ D hsf hΔ hdecomp
    exact DATG.Targets.ES.RescuedSixColorAndGlobalSix.deltaIn_le_six_auto_peel_unrestricted_W4_W5_q2_le_half D hsf hΔ hdecomp
  · exact ⟨DATG.Targets.ES.RescuedSixColorAndGlobalSix.pord_deltaIn_six_dual_wall.2.2,
      ⟨DATG.Targets.ES.RescuedSixColorAndGlobalSix.h8rot_naive_holeRotation_refutation.1,
       DATG.Targets.ES.RescuedSixColorAndGlobalSix.h8rot_naive_holeRotation_refutation.2.1,
       DATG.Targets.ES.RescuedSixColorAndGlobalSix.h8rot_naive_holeRotation_refutation.2.2.2.1⟩⟩
  · exact ⟨fun D F E hEF C_E hCE =>
        (DATG.Targets.Tuza.InterfaceCoupledNibble.oriented_reoptimized_residual_tuza_42_25 D F E hEF C_E hCE).1,
      fun D F x z hx hdual =>
        DATG.Targets.Tuza.InterfaceCoupledNibble.oriented_smallX_capped_closure D F x z hx hdual⟩
  · intro V _ _ D F E hEF
    exact DATG.Targets.Tuza.InterfaceCoupledNibble.oriented_interface_packing_gain_closure D F E hEF
  · intro V _ _ D hOr F E hEF
    dsimp only
    intro hcap hstar hR
    exact (DATG.Targets.Tuza.InterfaceCoupledNibble.oriented_capThree_interface_tuza_below_two D hOr F E hEF).2 hcap hstar hR
  · exact ⟨fun hq =>
        let h := DATG.Targets.Tuza.InterfaceCoupledNibble.full_oriented_D5block_no_parasitic_C3 hq
        ⟨h.1, h.2.2.1, h.2.2.2⟩,
      fun p _ hp5 =>
        let h := DATG.Targets.Tuza.InterfaceCoupledNibble.mols_degenerate_dual_separation p hp5
        ⟨h.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩
  · exact ⟨fun hK S_half hcov =>
        (DATG.Targets.Tuza.InterfaceCoupledNibble.mantel_vertexLabeling_three_halves_floor hK S_half hcov).2.2.2.2.1,
      DATG.Targets.Tuza.InterfaceCoupledNibble.h10_no_simpleGraph_embedding.{u}⟩
  · intro V _ _ G hk4 H hcap
    exact ⟨DATG.Targets.Tuza.UndirectedCapThreeAndRounding.k4Free_cap3_unconditional_tuza_41_19 hk4 hcap,
      DATG.Targets.Tuza.UndirectedCapThreeAndRounding.k4Free_cap3_unconditional_tuza_10725_4976 hk4 hcap⟩
  · intro V _ _ G hk4 H hreg
    exact DATG.Targets.Tuza.UndirectedCapThreeAndRounding.k4Free_exactThreeReg_tuza_40_19 hk4 hreg
  · exact ⟨fun G H => DATG.Targets.Tuza.UndirectedCapThreeAndRounding.undir_subfamily_krivelevich_two_tauStar G H,
      fun hk4 H x hx_cov hx_opt hlight =>
        let h := DATG.Targets.Tuza.UndirectedCapThreeAndRounding.k4Free_heavyFree_two_tau_le_five_nu hk4 H x hx_cov hx_opt hlight
        ⟨h.1, h.2.1⟩⟩
  · intro V _ _ G hk4 H h2c
    exact ⟨DATG.Targets.Tuza.UndirectedCapThreeAndRounding.k4Free_strictTwoColorable_tuza_real hk4 h2c,
      DATG.Targets.Tuza.UndirectedCapThreeAndRounding.k4Free_strictTwoColorable_tuza_41_16 hk4 h2c⟩
  · exact ⟨fun G H hlink => DATG.Targets.Tuza.UndirectedCapThreeAndRounding.subcubic_triangleFree_link_tuza_12_5 G H hlink,
      DATG.Targets.Tuza.UndirectedCapThreeAndRounding.adv21_refutes_linkMatchingCover⟩
  · exact ⟨fun hε => DATG.Targets.Tuza.UndirectedCapThreeAndRounding.k4Free_integrality_gap_arbitrarily_close_to_two hε,
      DATG.Targets.Tuza.UndirectedCapThreeAndRounding.mcGeeP3_k4Free_and_exact_triangles,
      fun hη => DATG.Targets.Tuza.UndirectedCapThreeAndRounding.dense_undir_tuza_fortyOne_twentieths.{u} hη⟩
  · intro V _ _ G hk4
    exact DATG.Targets.Tuza.K4FreeGlobalFiftyNine.k4Free_global_tuza_153_59 hk4
  · intro V _ _ G hk4 hw5
    exact DATG.Targets.Tuza.K4FreeGlobalFiftyNine.k4Free_wheelFiveFree_global_tuza_57_22 hk4 hw5
  · refine ⟨?_, ?_⟩
    · intro V _ _ G hk4 H N ℳ hN hℳ hspine
      exact DATG.Targets.Tuza.K4FreeGlobalFiftyNine.k4Free_marked_packing_cover_9_6_2 hk4 hN hℳ hspine
    · intro V _ _ G hk4 H M S₁ hM hM_max hS₁ priv h1 h2 h3 h4 h5 h6
      exact DATG.Targets.Tuza.K4FreeGlobalFiftyNine.k4Free_light_center_base_cover
        hk4 hM hM_max hS₁ priv h1 h2 h3 h4 h5 h6

/-- **DATG v4.1 Modular Master Showcase**: unified conjunction of `datg_v40_modular_showcase`
with Bundle 18 (`474` flagship theorems across `18` named domain bundles, all `55` Sovereign Core
engines, and all `7` Target pillars). -/
theorem datg_v41_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} ∧
    NibbleTournamentAsymFivePlanarSpec.{u, v} ∧
    DischargingFrontierBTAndRoundingSpec.{u, v} ∧
    V41ModularEnginesAndFrontierSpec.{u, v} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction,
   datg_bundle_nibble_tournament_asymfive_planar,
   datg_bundle_discharging_frontier_bt_and_rounding,
   datg_bundle_v41_modular_engines_and_frontier⟩

/-- Specification of **Bundle 19 (`V50ClosingEnginesAndFrontierSpec`)**: DATG v5.0 Suite —
Sovereign Core Engines #56–#58 (`AcyclicExchange`, `IncidenceMoments`, `WeightedRectangles`) and
all 6 new Target modules (`ES.DeltaSixExactHalf`, `ES.ZeroFourCTPlanarThreeSevenths`,
`Tuza.FractionalEightFifths`, `BT.AllKSevenAndHighGirth`, `BT.FractionalGapRigidity`,
`NL.DeltaSixBelowFiveHalvesAndAcyclicSeven`) (`56` headline theorems). -/
def V50ClosingEnginesAndFrontierSpec : Prop :=
  -- (1) Engine #56 AcyclicExchange: Oriented In-Degree ≤ 2 Half-Cardinality Acyclic Subset
  (∀ {V : Type u} [DecidableEq V] {R : V → V → Prop} {S : Finset V},
      (∀ u ∈ S, ∀ v ∈ S, R u v → ¬ R v u) →
      (∀ v ∈ S, DATG.Core.AcyclicExchange.inDegOn R S v ≤ 2) →
      ∃ A ⊆ S, DATG.Core.AcyclicExchange.IsAcyclicOn R A ∧ S.card ≤ 2 * A.card) ∧
  -- (2) Engine #56 AcyclicExchange: Unique-Parent Injectivity
  (∀ {V : Type u} [DecidableEq V] {R : V → V → Prop} {N K : Finset V},
      DATG.Core.AcyclicExchange.IsMaxCardAcyclic R N K →
      (∀ a ∈ N, ∀ b ∈ N, R a b → ¬ R b a) →
      ∀ {u₁ u₂ p : V}, u₁ ∈ N → u₁ ∉ K → u₂ ∈ N → u₂ ∉ K →
      DATG.Core.AcyclicExchange.inNbrsOn R K u₁ = {p} →
      DATG.Core.AcyclicExchange.inNbrsOn R K u₂ = {p} → u₁ = u₂) ∧
  -- (3) Engine #56 AcyclicExchange: Prioritized Tie-Break Preservation
  (∀ {V : Type u} [DecidableEq V] {R : V → V → Prop} {N P₁ P₂ K : Finset V},
      DATG.Core.AcyclicExchange.IsPrioritizedMaxAcyclic R N P₁ P₂ K →
      P₂ ⊆ N → P₂ ⊆ P₁ → DATG.Core.AcyclicExchange.IsAcyclicOn R P₂ →
      (∀ w ∈ P₂, DATG.Core.AcyclicExchange.inDegOn R N w ≤ 1) → P₂ ⊆ K) ∧
  -- (4) Engine #56 AcyclicExchange: Blended (4/9, 1/9) Lifted Compression Bound
  (∀ {V : Type u} [DecidableEq V] {R : V → V → Prop} {B D : Finset V},
      Disjoint B D → DATG.Core.AcyclicExchange.IsAcyclicOn R D →
      (∀ d ∈ D, DATG.Core.AcyclicExchange.inDegOn R (B ∪ D) d ≤ 1) →
      (∀ u ∈ B, ∀ v ∈ B, R u v → ¬ R v u) →
      (∀ b ∈ B, DATG.Core.AcyclicExchange.inDegOn R (B ∪ D) b ≤ 2) →
      ∃ A ⊆ B ∪ D, DATG.Core.AcyclicExchange.IsAcyclicOn R A ∧
        9 * D.card + 4 * (DATG.Core.AcyclicExchange.ordinaryRoots R B D).card +
          (DATG.Core.AcyclicExchange.exceptionalNonloopRoots R B D).card ≤ 9 * A.card) ∧
  -- (5) Engine #56 AcyclicExchange: Quarter Lifted Compression Bound (Root In-Degree ≤ 3)
  (∀ {V : Type u} [DecidableEq V] {R : V → V → Prop} {B D : Finset V},
      Disjoint B D → DATG.Core.AcyclicExchange.IsAcyclicOn R D →
      (∀ x ∈ D, DATG.Core.AcyclicExchange.inDegOn R (B ∪ D) x ≤ 1) →
      (∀ b ∈ B, DATG.Core.AcyclicExchange.inDegOn R (B ∪ D) b ≤ 3) →
      ∃ A ⊆ B ∪ D, DATG.Core.AcyclicExchange.IsAcyclicOn R A ∧
        4 * D.card + (DATG.Core.AcyclicExchange.nonloopRoots R B D).card ≤ 4 * A.card) ∧
  -- (6) Engine #56 AcyclicExchange: Indegree-≤ 1 Canonical Cycle Decomposition Acyclicity Iff
  (∀ {V : Type u} [DecidableEq V] {R : V → V → Prop} {S T : Finset V},
      (∀ v ∈ S, DATG.Core.AcyclicExchange.inDegOn R S v ≤ 1) → T ⊆ S →
      (DATG.Core.AcyclicExchange.IsAcyclicOn R T ↔
        ∀ cyc ∈ DATG.Core.AcyclicExchange.cyclesOf R S, ¬ cyc ⊆ T)) ∧
  -- (7) Engine #56 AcyclicExchange: Parent-of-Selected-Cycle-Parents Second-Hit Bound
  (∀ {V : Type u} [DecidableEq V] {R : V → V → Prop} {N K C P_C S : Finset V}
      {cycles : Finset (Finset V)} {p : V → V},
      DATG.Core.AcyclicExchange.IsMaxCardAcyclic R N K →
      C ⊆ N → Disjoint K C → S ⊆ P_C → P_C ⊆ K →
      DATG.Core.AcyclicExchange.IsIndepOn R S →
      (∀ v ∈ C, ∀ x ∈ S, ¬ R v x) →
      Set.InjOn p C → C.image p = P_C →
      (∀ v ∈ C, ∀ k ∈ K, R k v → k = p v) →
      Set.PairwiseDisjoint (cycles : Set (Finset V)) id →
      (∀ cyc ∈ cycles, 3 ≤ cyc.card) →
      (∀ W ⊆ C, (∀ cyc ∈ cycles, ¬ cyc ⊆ W) → DATG.Core.AcyclicExchange.IsAcyclicOn R W) →
      S.card - S.card / 3 ≤ (DATG.Core.AcyclicExchange.parentsOn R K S).card ∧
      2 * S.card ≤ 3 * (DATG.Core.AcyclicExchange.parentsOn R K S).card ∧
      S.card ≤ 2 * (DATG.Core.AcyclicExchange.parentsOn R K S).card) ∧
  -- (8) Engine #57 IncidenceMoments: Reusable Common-Index Second Factorial Moment
  (∀ {J : Type u} {α : Type v} [DecidableEq α]
      (S : Finset J) (B : J → Finset α) (P : Finset (Sym2 α)) (r : ℕ),
      (∀ j ∈ S, ∀ x ∈ B j, ∀ y ∈ B j, x ≠ y → s(x, y) ∈ P) →
      (∀ x y : α, x ≠ y → s(x, y) ∈ P →
        (S.filter fun j => x ∈ B j ∧ y ∈ B j).card ≤ r) →
      ∑ j ∈ S, (B j).card ^ 2 ≤ (∑ j ∈ S, (B j).card) + 2 * r * P.card) ∧
  -- (9) Engine #57 IncidenceMoments: Exact Shortcut-Surplus Identity on r-Out-Regular QFree(3)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      ∀ {r : ℕ}, (∀ v : V, (DATG.Core.MeasuredStability.outNbhd D v).card = r) →
      DATG.Core.IncidenceMoments.inducedTwoPathCount D =
        Fintype.card V * (r * (r + 1) / 2) +
          DATG.Core.IncidenceMoments.outNbhdNonEdgeSurplus D) ∧
  -- (10) Engine #57 IncidenceMoments: Parallel-Nonadjacent CH(3) (3 δ⁺ + 1 ≤ |V|)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      DATG.Core.IncidenceMoments.ParallelNonadj D →
      ∀ {r : ℕ}, (∀ v : V, r ≤ (DATG.Core.MeasuredStability.outNbhd D v).card) →
      3 * r + 1 ≤ Fintype.card V) ∧
  -- (11) Engine #57 IncidenceMoments: Global Unconditional Weighted 15 β_w ≤ 11 γ_w
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      15 * DATG.Core.IncidenceMoments.weightedFAS D w ≤
        11 * DATG.Core.FeedbackArcDeficit.nonEdgeWeight D w) ∧
  -- (12) Engine #57 IncidenceMoments: QFree(4) Weighted 2 β_w ≤ (3 - √5) γ_w
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 4 →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      2 * DATG.Core.IncidenceMoments.weightedFAS D w ≤
        (3 - Real.sqrt 5) * DATG.Core.FeedbackArcDeficit.nonEdgeWeight D w) ∧
  -- (13) Engine #57 IncidenceMoments: ParallelNoShortPath Correlated Pivot 2 β_w ≤ γ_w
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      DATG.Core.IncidenceMoments.ParallelNoShortPath D →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      2 * DATG.Core.IncidenceMoments.weightedFAS D w ≤
        DATG.Core.FeedbackArcDeficit.nonEdgeWeight D w) ∧
  -- (14) Engine #57 IncidenceMoments: UniqueSquare Correlated Pivot 2 β_w ≤ γ_w
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      DATG.Core.IncidenceMoments.UniqueSquare D →
      ∀ {w : V → ℝ}, (∀ v : V, 0 ≤ w v) →
      2 * DATG.Core.IncidenceMoments.weightedFAS D w ≤
        DATG.Core.FeedbackArcDeficit.nonEdgeWeight D w) ∧
  -- (15) Engine #57 IncidenceMoments: UniqueSquare Exact Load Floor & Rigidity
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.QFree D 3 →
      DATG.Core.IncidenceMoments.UniqueSquare D →
      ∀ {x : V → ℝ}, (∀ i : V, 0 < x i) →
      DATG.Core.StationaryQuadratic.loadMatrix D 3 *ᵥ x = (fun _ => 1) →
      1 ≤ ∑ i : V, x i ∧
      (∑ i : V, x i = 1 ↔
        Fintype.card V = 1 ∨
        (Fintype.card V = 4 ∧ (∀ v : V, x v = 1 / 4) ∧
          ∃ e : Fin 4 ≃ V, ∀ a b : Fin 4,
            D.adj (e a) (e b) ↔ DATG.Core.FeedbackArcDeficit.dirCycle4.adj a b))) ∧
  -- (16) Engine #57 IncidenceMoments: Exponent-2 Non-Edge Lovász ϑ Stationary Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.IsOriented D →
      ∀ {x π : V → ℝ}, (∀ i, 0 < x i) →
      (∀ i, (DATG.Core.MeasuredStability.outNbhd D i).Nonempty) →
      (∀ i, 0 < π i) →
      (DATG.Core.StationaryQuadratic.weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      let s := DATG.Core.StationaryQuadratic.outMass D x
      let m := DATG.Core.StationaryQuadratic.dualProb π s
      let h := DATG.Core.StationaryQuadratic.normPotential π x s
      let t := DATG.Core.LovaszTheta.lovaszTheta (DATG.Core.IncidenceMoments.nonEdgeGraph D)
      let V0 := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if DATG.Core.StationaryQuadratic.NonEdge D i j then x i * x j * (h i - h j) ^ 2 else 0
      V0 - (∑ i : V, (m i) ^ 2) + (3 - t) / (2 * t) ≤
        DATG.Core.StationaryQuadratic.powerScore D x h 2) ∧
  -- (17) Engine #57 IncidenceMoments: Order-15 Circulant Strict-Separation Witness
  (DATG.Core.GaloisResidual.QFree DATG.Core.IncidenceMoments.circulant15 3 ∧
    DATG.Core.IncidenceMoments.ParallelNoShortPath DATG.Core.IncidenceMoments.circulant15 ∧
    ¬ DATG.Core.IncidenceMoments.UniqueSquare DATG.Core.IncidenceMoments.circulant15) ∧
  -- (18) Engine #58 WeightedRectangles: Cut ↔ Boundary Duality Equivalence
  (∀ {Y : Type u} [Fintype Y] [DecidableEq Y] {T : DATG.Core.Coverage.Digraph Y},
      DATG.Core.GaloisResidual.IsTournament T → ∀ {w p : Y → ℝ}, (∀ y, 0 ≤ w y) → (∀ y, 0 ≤ p y) →
      (DATG.Core.WeightedRectangles.RespectsCuts T w p ↔
        DATG.Core.WeightedRectangles.RespectsBoundary T w p)) ∧
  -- (19) Engine #58 WeightedRectangles: Minimax Extraction from TwoRelationIneq
  (DATG.Core.WeightedRectangles.TwoRelationIneq.{u} →
      ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
        {T : DATG.Core.Coverage.Digraph Y}, DATG.Core.GaloisResidual.IsTournament T →
      ∀ {w : Y → ℝ}, (∀ y, 0 ≤ w y) →
      ∃ p : DATG.Core.DPCG.Simplex Y,
        (∀ h, ¬ T.IsOutKing h → p h = 0) ∧
        DATG.Core.WeightedRectangles.RespectsCuts T w p) ∧
  -- (20) Engine #58 WeightedRectangles: Split-Attachment Dominance from RespectsCuts
  (∀ {Y : Type u} {X : Type v} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype X] [DecidableEq X]
      {D : DATG.Core.Coverage.Digraph (Y ⊕ X)} {T : DATG.Core.Coverage.Digraph Y},
      DATG.Core.WeightedRectangles.IsSplitOriented D T →
      ∀ {w : Y ⊕ X → ℝ}, (∀ v, 0 ≤ w v) →
      ∀ {p : DATG.Core.DPCG.Simplex Y}, (∀ y, ¬ T.IsOutKing y → p y = 0) →
      DATG.Core.WeightedRectangles.RespectsCuts T (fun y => w (Sum.inl y)) p →
      (∃ x : X, (∑ u ∈ D.inN {Sum.inr x}, w u) ≤
          ∑ y ∈ DATG.Core.WeightedRectangles.bPlus T
            (DATG.Core.WeightedRectangles.splitOutShore D x), w (Sum.inl y)) ∨
      (∃ y : Y, T.IsOutKing y ∧ (∑ u ∈ D.inN {Sum.inl y}, w u) ≤
          ∑ u ∈ DATG.Core.GaloisResidual.secondOutN D (Sum.inl y), w u)) ∧
  -- (21) Engine #58 WeightedRectangles: Exact Substitution Minimum-Support Multiplicativity
  (∀ {ι : Type u} {β : Type v} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
      {B : DATG.Core.Coverage.Digraph ι} {F : DATG.Core.Coverage.Digraph β},
      DATG.Core.GaloisResidual.IsTournament B → DATG.Core.GaloisResidual.IsTournament F →
      ∀ {wB : ι → ℝ} {wF : β → ℝ}, (∀ i, 0 < wB i) → (∀ b, 0 ≤ wF b) → 0 < ∑ b : β, wF b →
      (∃ pB : DATG.Core.DPCG.Simplex ι, DATG.Core.WeightedRectangles.RespectsCuts B wB pB) →
      (∃ pF : DATG.Core.DPCG.Simplex β, DATG.Core.WeightedRectangles.RespectsCuts F wF pF) →
      DATG.Core.WeightedRectangles.minSupport
          (DATG.Core.WeightedRectangles.prodSubstTournament B F)
          (DATG.Core.WeightedRectangles.prodWeight wB wF) =
        DATG.Core.WeightedRectangles.minSupport B wB *
          DATG.Core.WeightedRectangles.minSupport F wF) ∧
  -- (22) Engine #58 WeightedRectangles: Unbounded 3^k Minimum-Support Growth (6^k & Unit 45^k)
  ((∀ k : ℕ,
      Fintype.card (DATG.Core.WeightedRectangles.iterVert (Fin 6) k) = 6 ^ k ∧
      DATG.Core.GaloisResidual.IsTournament (DATG.Core.WeightedRectangles.iterTournament
        DATG.Core.WeightedRectangles.obstruction6 k) ∧
      DATG.Core.WeightedRectangles.minSupport
        (DATG.Core.WeightedRectangles.iterTournament
          DATG.Core.WeightedRectangles.obstruction6 k)
        (DATG.Core.WeightedRectangles.iterWeight
          DATG.Core.WeightedRectangles.obstruction6Weight k) = 3 ^ k) ∧
    (∀ k : ℕ,
      Fintype.card (DATG.Core.WeightedRectangles.iterVert
        DATG.Core.WeightedRectangles.UnitObs45Vert k) = 45 ^ k ∧
      DATG.Core.GaloisResidual.IsTournament (DATG.Core.WeightedRectangles.iterTournament
        DATG.Core.WeightedRectangles.unitObstruction45 k) ∧
      DATG.Core.WeightedRectangles.minSupport
        (DATG.Core.WeightedRectangles.iterTournament
          DATG.Core.WeightedRectangles.unitObstruction45 k)
        (fun _ => 1) = 3 ^ k)) ∧
  -- (23) Engine #58 WeightedRectangles: Unconditional Equilibrium Split Dominance
  (∀ {Y : Type u} {X : Type v} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype X] [DecidableEq X]
      {D : DATG.Core.Coverage.Digraph (Y ⊕ X)} {T : DATG.Core.Coverage.Digraph Y},
      DATG.Core.WeightedRectangles.IsSplitOriented D T →
      ∀ {p : DATG.Core.DPCG.Simplex Y}, DATG.Core.WeightedRectangles.IsEquilibriumProb T p →
      ∀ {wX : X → ℝ}, (∀ x, 0 ≤ wX x) →
      ∃ v : Y ⊕ X,
        (∑ u ∈ D.inN {v}, Sum.elim (p : Y → ℝ) wX u) ≤
          ∑ u ∈ DATG.Core.GaloisResidual.secondOutN D v, Sum.elim (p : Y → ℝ) wX u) ∧
  -- (24) Engine #58 WeightedRectangles: Regular Top-SCC Split Dominance
  (∀ {Y : Type u} {X : Type v} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
      {D : DATG.Core.Coverage.Digraph (Y ⊕ X)} {T : DATG.Core.Coverage.Digraph Y},
      DATG.Core.WeightedRectangles.IsSplitOriented D T →
      ∀ {S₁ : Finset Y}, S₁.Nonempty →
      (∀ u ∈ S₁, ∀ v : Y, v ∉ S₁ → T.adj u v) →
      (∀ v : ↥S₁, ((T.induce S₁).outN {v}).card = ((T.induce S₁).inN {v}).card) →
      ∀ {w : Y ⊕ X → ℝ}, (∀ v, 0 ≤ w v) →
      ∀ {c : ℝ}, (∀ y ∈ S₁, w (Sum.inl y) = c) →
      ∃ v : Y ⊕ X, (∑ u ∈ D.inN {v}, w u) ≤
        ∑ u ∈ DATG.Core.GaloisResidual.secondOutN D v, w u) ∧
  -- (25) Engine #58 WeightedRectangles: Small Top-SCC (|S₁| ≤ 5) Split Dominance
  (∀ {Y : Type u} {X : Type v} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
      {D : DATG.Core.Coverage.Digraph (Y ⊕ X)} {T : DATG.Core.Coverage.Digraph Y},
      DATG.Core.WeightedRectangles.IsSplitOriented D T →
      ∀ {S₁ : Finset Y}, S₁.Nonempty → S₁.card ≤ 5 →
      (∀ u ∈ S₁, ∀ v : Y, v ∉ S₁ → T.adj u v) →
      ∀ {w : Y ⊕ X → ℝ}, (∀ v, 0 ≤ w v) →
      ∃ v : Y ⊕ X, (∑ u ∈ D.inN {v}, w u) ≤
        ∑ u ∈ DATG.Core.GaloisResidual.secondOutN D v, w u) ∧
  -- (26) Engine #58 WeightedRectangles: Certified Order-6 & Order-8 Obstructions
  ((let I : Finset (Fin 6) := {4, 5}
    let O : Finset (Fin 6) := {0, 1}
    Disjoint I O ∧
    (∑ y ∈ DATG.Core.WeightedRectangles.bMinus DATG.Core.WeightedRectangles.obstructionT6Sub I,
      DATG.Core.WeightedRectangles.t6SubEquilibrium y) <
      (∑ y ∈ O, DATG.Core.WeightedRectangles.t6SubEquilibrium y) ∧
    ¬ (I ⊆ DATG.Core.WeightedRectangles.bPlus DATG.Core.WeightedRectangles.obstructionT6Sub O)) ∧
   (let I : Finset (Fin 8) := {4, 5, 6, 7}
    let O : Finset (Fin 8) := {0, 1}
    Disjoint I O ∧
    (∑ y ∈ DATG.Core.WeightedRectangles.bMinus DATG.Core.WeightedRectangles.obstructionT8Card I,
      DATG.Core.WeightedRectangles.t8CardEquilibrium y) <
      (∑ y ∈ O, DATG.Core.WeightedRectangles.t8CardEquilibrium y) ∧
    (DATG.Core.WeightedRectangles.bPlus DATG.Core.WeightedRectangles.obstructionT8Card O).card <
      I.card ∧
    ¬ DATG.Core.WeightedRectangles.RespectsBoundary
      DATG.Core.WeightedRectangles.obstructionT8Card (fun _ => 1)
      DATG.Core.WeightedRectangles.t8CardEquilibrium)) ∧
  -- (27) Engine #58 WeightedRectangles: Tight-Vertex Second-Witness Perturbation
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.GaloisResidual.IsOriented D → D.SinkFree →
      ∀ (w : V → ℕ) {v₁ : V},
      ∑ y ∈ DATG.Core.GaloisResidual.secondOutN D v₁, w y = ∑ y ∈ D.outN {v₁}, w y →
      ∃ v₂ : V, v₂ ≠ v₁ ∧
        ∑ y ∈ D.outN {v₂}, w y ≤ ∑ y ∈ DATG.Core.GaloisResidual.secondOutN D v₂, w y) ∧
  -- (28) Target ES.DeltaSixExactHalf: Full Closure Δ⁻(D) ≤ 6 (HoleRotation Form, Arbitrary Digons)
  (∀ {V : Type u} [Fintype V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsSinkFree → (∀ v : V, D.inDeg v ≤ 6) →
      ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V) ∧
  -- (29) Target ES.DeltaSixExactHalf: Full Closure Δ⁻(D) ≤ 6 (Coverage q₂ & Witness Forms)
  ((∀ {V : Type u} [DecidableEq V] [Fintype V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) → 2 * D.q2 ≤ Fintype.card V) ∧
    (∀ {V : Type u} [DecidableEq V] [Fintype V] (D : DATG.Core.Coverage.Digraph V),
      D.SinkFree → (∀ v : V, (D.inN {v}).card ≤ 6) →
      ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V)) ∧
  -- (30) Target ES.DeltaSixExactHalf: H₈^{2reg} Dissolution Certificate
  (DATG.Targets.ES.DeltaSixExactHalf.H8_2reg.IsOriented ∧
    (∀ v : Fin 8, DATG.Targets.ES.DeltaSixExactHalf.H8_2reg.inDeg v = 2) ∧
    13 - 3 * DATG.Targets.ES.DeltaSixExactHalf.aPrice = 414 / 105 ∧
    0 < 13 - 3 * DATG.Targets.ES.DeltaSixExactHalf.aPrice) ∧
  -- (31) Target ES.ZeroFourCTPlanarThreeSevenths: |V(H_{7,3})| = 280 & Planar Homomorphism
  (Fintype.card DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.H73Vertex = 280 ∧
    ∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      Nonempty (M.toSimpleGraph →g
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.ThreeFoldSevenBipartite)) ∧
  -- (32) Target ES.ZeroFourCTPlanarThreeSevenths: Zero-4CT Planar γ_bip ≥ 3/7 & Weighted 3/7
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.HasBipartiteCoverProb
        M.toSimpleGraph (3 / 7 : ℝ) ∧
      3 * M.numVertices ≤
        7 * DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.maxBipartiteInduced M.toSimpleGraph ∧
      (∀ w : M.Vertex → ℝ, ∃ S : Finset M.Vertex,
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.IsBipartiteSubset M.toSimpleGraph S ∧
        3 * ∑ v : M.Vertex, w v ≤ 7 * ∑ v ∈ S, w v)) ∧
  -- (33) Target ES.ZeroFourCTPlanarThreeSevenths: Unconditional Planar 7 q₂ ≤ 4|V| & Weighted
  (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      G.SinkFree →
      7 * G.q2 ≤ 4 * Fintype.card M.Vertex ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (DATG.Core.Bridges.covToHR G).IsQuasiKernel 2 Q ∧
          7 * ∑ v ∈ Q, w v ≤ 4 * ∑ v : M.Vertex, w v)) ∧
  -- (34) Target ES.ZeroFourCTPlanarThreeSevenths: KG(9,2) 5/12 Wall & (7,3) Arithmetic Optimality
  ((DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.maxBipartiteInduced
      DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.Kneser92 = 15 ∧
    (5 / 12 : ℝ) < 3 / 7) ∧
   (∀ {a b : ℕ}, 2 ≤ b → b + 3 * b / 2 ≤ a →
      7 * b ≤ 3 * a ∧ (7 * b = 3 * a ↔ a = 7 ∧ b = 3))) ∧
  -- (35) Target ES.ZeroFourCTPlanarThreeSevenths: Planar Girth-5 & Girth-6 Digon Half-Bounds
  ((∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      DATG.Core.ListColoring.HasGirthAtLeast M.toSimpleGraph 5 →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) → G.SinkFree →
      2 * G.q2 ≤ Fintype.card M.Vertex) ∧
   (∀ {Dart : Type u} [Fintype Dart] [DecidableEq Dart]
      (M : DATG.Core.PlanarDuality.CombMap Dart), M.IsPlanarMap →
      DATG.Core.ListColoring.HasGirthAtLeast M.toSimpleGraph 6 →
      ∀ (G : DATG.Core.Coverage.Digraph M.Vertex),
      (∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) →
      (2 / 3 : ℝ) ≤ G.gammaCov ∧ (G.SinkFree → 2 * G.q2 ≤ Fintype.card M.Vertex))) ∧
  -- (36) Target ES.ZeroFourCTPlanarThreeSevenths: K₂ & C₇ Refutations of 3 q₂ ≤ |V| at Girth ≥ 6
  ((∃ G : DATG.Core.Coverage.Digraph
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.edgeK2CombMap.Vertex,
      G.SinkFree ∧ G.q2 = 1 ∧ ¬ (3 * G.q2 ≤ Fintype.card
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.edgeK2CombMap.Vertex)) ∧
   (∃ G : DATG.Core.Coverage.Digraph
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.cycle7CombMap.Vertex,
      G.IsOriented ∧ G.SinkFree ∧ G.q2 = 3 ∧ ¬ (3 * G.q2 ≤ Fintype.card
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.cycle7CombMap.Vertex))) ∧
  -- (37) Target Tuza.FractionalEightFifths: K₄-Free Undirected 20Y + Z ≤ 32ν & 5ν* ≤ 8ν
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G))
        {y : {t : DATG.Targets.Tuza.UndirectedFrontier.UndirTri G // t ∈ H} → ℝ},
      DATG.Targets.Tuza.FractionalEightFifths.IsRowFracPacking (fun r =>
        DATG.Targets.Tuza.UndirectedFrontier.triEdges r.1) y →
      ∃ M : Finset {t : DATG.Targets.Tuza.UndirectedFrontier.UndirTri G // t ∈ H},
        DATG.Targets.Tuza.FractionalEightFifths.IsRowPacking (fun r =>
          DATG.Targets.Tuza.UndirectedFrontier.triEdges r.1) M ∧
        M.card = DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H ∧
        20 * (∑ r, y r) + DATG.Targets.Tuza.FractionalEightFifths.tripleContactMass (fun r =>
          DATG.Targets.Tuza.UndirectedFrontier.triEdges r.1) M y ≤
        32 * (DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H : ℝ)) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      5 * DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G H ≤
        8 * (DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H : ℝ))) ∧
  -- (38) Target Tuza.FractionalEightFifths: Oriented 20Y + Z ≤ 32ν & 5ν* ≤ 8ν
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D))
        {y : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F} → ℝ},
      DATG.Targets.Tuza.FractionalEightFifths.IsRowFracPacking (fun r =>
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D r.1) y →
      ∃ M : Finset {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F},
        DATG.Targets.Tuza.FractionalEightFifths.IsRowPacking (fun r =>
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D r.1) M ∧
        M.card = DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F ∧
        20 * (∑ r, y r) + DATG.Targets.Tuza.FractionalEightFifths.tripleContactMass (fun r =>
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D r.1) M y ≤
        32 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℝ)) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      5 * DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel D F ≤
        8 * (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel D F : ℝ))) ∧
  -- (39) Target Tuza.FractionalEightFifths: K₄-Free Positive-Support & Heavy-Free 5τ ≤ 12ν
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G))
        (x : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ),
      DATG.Core.TotalUnimodularity.IsFracCover
        (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G H) (fun _ => 1) x →
      ∑ e, x e = DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G H →
      (∀ t ∈ H, ∀ e ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t,
        ∀ heG : e ∈ G.edgeFinset, 0 < x ⟨e, heG⟩) →
      5 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        12 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G))
        (x : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ),
      DATG.Core.TotalUnimodularity.IsFracCover
        (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G H) (fun _ => 1) x →
      ∑ e, x e = DATG.Targets.Tuza.UndirectedFrontier.tauStarUndir G H →
      (∀ e, x e < 1 / 2) →
      5 * DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H ≤
        12 * DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H)) ∧
  -- (40) Target Tuza.FractionalEightFifths: Sharp Weighted Claw-Free SDPs (9/8 & √5/2)
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.CliqueFree 4 →
      ∀ (H : Finset (DATG.Targets.Tuza.UndirectedFrontier.UndirTri G)),
      DATG.Targets.Tuza.FractionalEightFifths.IsPrivateRowSystem (fun r :
        {t : DATG.Targets.Tuza.UndirectedFrontier.UndirTri G // t ∈ H} =>
          DATG.Targets.Tuza.UndirectedFrontier.triEdges r.1) →
      ∀ (w : {t : DATG.Targets.Tuza.UndirectedFrontier.UndirTri G // t ∈ H} → ℝ),
      (∀ r, 0 ≤ w r) →
      let cols : {t : DATG.Targets.Tuza.UndirectedFrontier.UndirTri G // t ∈ H} →
        Finset (Sym2 V) := fun r => DATG.Targets.Tuza.UndirectedFrontier.triEdges r.1
      DATG.Targets.Tuza.FractionalEightFifths.weightedLovaszTheta
        (DATG.Core.LovaszTheta.conflictGraph cols) w ≤
        (9 / 8 : ℝ) * DATG.Targets.Tuza.FractionalEightFifths.weightedIndepNum
          (DATG.Core.LovaszTheta.conflictGraph cols) w ∧
      DATG.Targets.Tuza.FractionalEightFifths.weightedSchrijverTheta
        (DATG.Core.LovaszTheta.conflictGraph cols) w ≤
        (Real.sqrt 5 / 2) * DATG.Targets.Tuza.FractionalEightFifths.weightedIndepNum
          (DATG.Core.LovaszTheta.conflictGraph cols) w) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V},
      D.IsOriented →
      ∀ (F : Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D)),
      DATG.Targets.Tuza.FractionalEightFifths.IsPrivateRowSystem (fun r :
        {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F} =>
          DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D r.1) →
      ∀ (w : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F} → ℝ),
      (∀ r, 0 ≤ w r) →
      let cols : {t : DATG.Targets.Tuza.OrientedTuzaThreeHalves.DirTri D // t ∈ F} →
        Finset (DATG.Targets.Tuza.OrientedTuzaThreeHalves.Arc D) :=
          fun r => DATG.Targets.Tuza.OrientedTuzaThreeHalves.triArcs D r.1
      DATG.Targets.Tuza.FractionalEightFifths.weightedLovaszTheta
        (DATG.Core.LovaszTheta.conflictGraph cols) w ≤
        (Real.sqrt 5 / 2) * DATG.Targets.Tuza.FractionalEightFifths.weightedIndepNum
          (DATG.Core.LovaszTheta.conflictGraph cols) w)) ∧
  -- (41) Target Tuza.FractionalEightFifths: Paley QR₁₁ Projector P² = 55P & Cone(A) Separation
  ((DATG.Targets.Tuza.FractionalEightFifths.qr11P *
      DATG.Targets.Tuza.FractionalEightFifths.qr11P =
      (55 : ℤ) • DATG.Targets.Tuza.FractionalEightFifths.qr11P ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3
      DATG.Targets.Tuza.FractionalEightFifths.qr11Digraph = 17 ∧
    DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3
      DATG.Targets.Tuza.FractionalEightFifths.qr11Digraph = 20) ∧
   (let G := DATG.Targets.Tuza.FractionalEightFifths.coneGraph
      DATG.Targets.Tuza.FractionalEightFifths.graphA
    let cols : {t : DATG.Targets.Tuza.UndirectedFrontier.UndirTri G //
      t ∈ DATG.Targets.Tuza.UndirectedCapThreeAndRounding.allUndirTris G} →
        Finset (Sym2 (Option (Fin 9))) :=
          fun r => DATG.Targets.Tuza.UndirectedFrontier.triEdges r.1
    DATG.Core.LovaszTheta.schrijverTheta
      (DATG.Core.LovaszTheta.conflictGraph cols) ≤ 4472 / 1000 ∧
    (4472 / 1000 : ℝ) < DATG.Core.LovaszTheta.lovaszTheta
      (DATG.Core.LovaszTheta.conflictGraph cols) ∧
    DATG.Core.LovaszTheta.lovaszTheta
      (DATG.Core.LovaszTheta.conflictGraph cols) = 9 / 2)) ∧
  -- (42) Target BT.AllKSevenAndHighGirth: Pure-ℕ Erdős–Gallai Matching–Edge Bound
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {s : ℕ},
      DATG.Core.BlossomMatching.matchingNumber H ≤ s →
      2 * H.edgeFinset.card ≤ max (2 * s * (2 * s + 1)) (s * (2 * Fintype.card V - s - 1))) ∧
  -- (43) Target BT.AllKSevenAndHighGirth: All-k BT for |E| < 7|V|, MAD < 14 & |V| ≤ 2k + 6
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      (DATG.Targets.BT.underlyingGraph D).edgeFinset.card < 7 * Fintype.card V →
      ∀ {k : ℕ}, 1 ≤ k → (∀ v : V, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      (∀ W : Finset V, W.Nonempty →
        ((DATG.Targets.BT.underlyingGraph D).induce (W : Set V)).edgeFinset.card < 7 * W.card) →
      ∀ {k : ℕ}, 1 ≤ k → (∀ v : V, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V)
      {k : ℕ}, 1 ≤ k → Fintype.card V ≤ 2 * k + 6 →
      (∀ v : V, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k)) ∧
  -- (44) Target BT.AllKSevenAndHighGirth: All-k BT for Euler Genus ≤ 21 & Orientable Genus ≤ 10
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V)
      {γ : ℕ}, γ ≤ 21 →
      DATG.Targets.BT.AllKSevenAndHighGirth.SatisfiesEulerGenusBound
        (DATG.Targets.BT.underlyingGraph D) γ →
      ∀ {k : ℕ}, 1 ≤ k → (∀ v : V, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
   (∀ {D_dart : Type u} [Fintype D_dart] [DecidableEq D_dart]
      (M : DATG.Core.PlanarDuality.CombMap D_dart), M.genus ≤ 10 → M.IsSimpleMap →
      ∀ [Nonempty M.Vertex] {D : DATG.Core.Coverage.Digraph M.Vertex},
      DATG.Targets.BT.underlyingGraph D ≤ M.toSimpleGraph →
      ∀ {k : ℕ}, 1 ≤ k → (∀ v : M.Vertex, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k)) ∧
  -- (45) Target BT.AllKSevenAndHighGirth: All-k BT for Partial 9-Trees & K₆-Minor-Free
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      DATG.Core.DirectedTreewidth.IsPartialKTree (DATG.Targets.BT.underlyingGraph D) 9 →
      ∀ {k : ℕ}, 1 ≤ k → (∀ v : V, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      ¬ DATG.Core.DirectedTreewidth.HasMinor
        (DATG.Targets.BT.underlyingGraph D) (⊤ : SimpleGraph (Fin 6)) →
      ∀ {k : ℕ}, 1 ≤ k → (∀ v : V, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v) →
      DATG.Targets.BT.HasKDisjointDirCycles D k)) ∧
  -- (46) Target BT.AllKSevenAndHighGirth: BT k = 4 Digon Closure & Toroidal 3-Digon Theorem
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 7 ≤ DATG.Core.CyclePacking.outDeg D v) →
      (∃ x y : V, D.adj x y ∧ D.adj y x) →
      DATG.Targets.BT.HasKDisjointDirCycles D 4) ∧
   (∀ {D_dart : Type u} [Fintype D_dart] [DecidableEq D_dart]
      (M : DATG.Core.PlanarDuality.CombMap D_dart), M.genus ≤ 1 → M.IsSimpleMap →
      ∀ [Nonempty M.Vertex] {D : DATG.Core.Coverage.Digraph M.Vertex},
      DATG.Targets.BT.underlyingGraph D ≤ M.toSimpleGraph →
      (∀ v : M.Vertex, 5 ≤ DATG.Core.CyclePacking.outDeg D v) →
      3 ≤ DATG.Core.BlossomMatching.matchingNumber
        (DATG.Targets.BT.digonGraph D) ∧
      DATG.Targets.BT.HasKDisjointDirCycles D 3)) ∧
  -- (47) Target BT.AllKSevenAndHighGirth: Six-Invariant High-Girth Equivalence & Thresholds
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V)
      {d : ℕ}, 1 ≤ d → ∀ (L : V → ℕ), (∀ v, 1 ≤ L v) →
      let D' := DATG.Targets.BT.AllKSevenAndHighGirth.routedLift D d L
      DATG.Targets.BT.vcycNum D' = DATG.Targets.BT.vcycNum D ∧
      DATG.Core.CyclePacking.nuCycStar D' = DATG.Core.CyclePacking.nuCycStar D ∧
      DATG.Targets.BT.AllKSevenAndHighGirth.fvsNum D' =
        DATG.Targets.BT.AllKSevenAndHighGirth.fvsNum D ∧
      DATG.Core.CyclePacking.tauFvsStar D' = DATG.Core.CyclePacking.tauFvsStar D ∧
      DATG.Core.LovaszTheta.lovaszTheta
        (DATG.Targets.BT.AllKSevenAndHighGirth.cycleConflictGraph D') =
        DATG.Core.LovaszTheta.lovaszTheta
          (DATG.Targets.BT.AllKSevenAndHighGirth.cycleConflictGraph D) ∧
      DATG.Core.LovaszTheta.schrijverTheta
        (DATG.Targets.BT.AllKSevenAndHighGirth.cycleConflictGraph D') =
        DATG.Core.LovaszTheta.schrijverTheta
          (DATG.Targets.BT.AllKSevenAndHighGirth.cycleConflictGraph D)) ∧
   (∀ {k : ℕ}, 2 ≤ k → ∀ g d : ℕ,
      DATG.Targets.BT.AllKSevenAndHighGirth.ForcesKCyclesHighGirthBipartiteOriented k g d ↔
        DATG.Targets.BT.AllKSevenAndHighGirth.ForcesKCycles k d) ∧
   (∀ g : ℕ,
      DATG.Targets.BT.AllKSevenAndHighGirth.minForcingOutDegHighGirth 3 g = 5 ∧
      ∀ d ≤ 6,
        ¬ DATG.Targets.BT.AllKSevenAndHighGirth.ForcesKCyclesHighGirthBipartiteOriented 4 g d)) ∧
  -- (48) Target BT.FractionalGapRigidity: Three-Way Fractional Gap Equivalence
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V)
      (d : ℕ), 2 ≤ d → (∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v) →
      (2 * DATG.Core.CyclePacking.nuCycStar D ≤ (d : ℝ) + 1 +
          DATG.Targets.BT.FractionalGapRigidity.gapEta d ↔
        2 * DATG.Core.CyclePacking.nuCycStar D = (d : ℝ) + 1) ∧
      (2 * DATG.Core.CyclePacking.nuCycStar D = (d : ℝ) + 1 ↔
        ∃ W : Finset V, W.card = d + 1 ∧
          ∀ c : List V, DATG.Core.CyclePacking.IsDirectedCycle D c →
            2 ≤ (c.toFinset ∩ W).card)) ∧
  -- (49) Target BT.FractionalGapRigidity: Unique Binary Optimal Price 1_W
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V}
      {d : ℕ}, 2 ≤ d → (∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v) →
      ∀ {W : Finset V}, W.card = d + 1 →
      (∀ c : List V, DATG.Core.CyclePacking.IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card) →
      ∀ {z : V → ℝ}, DATG.Core.CyclePacking.IsFeasibleCyclePrice D z →
      ∑ v : V, z v = (d : ℝ) + 1 →
      ∀ v : V, z v = if v ∈ W then 1 else 0) ∧
  -- (50) Target BT.FractionalGapRigidity: Exact Integral Rounding & Odd-Degree Gap Band
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V)
      (d : ℕ), 2 ≤ d → (∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v) →
      2 * DATG.Core.CyclePacking.nuCycStar D ≤ (d : ℝ) + 1 +
        DATG.Targets.BT.FractionalGapRigidity.gapEta d →
      DATG.Targets.BT.vcycNum D = (d + 1) / 2 ∧
      DATG.Targets.BT.FractionalGapRigidity.fvsNum D = d) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V)
      (k : ℕ), 2 ≤ k → (∀ v : V, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v) →
      2 * DATG.Core.CyclePacking.nuCycStar D ≤ (2 * k : ℝ) +
        DATG.Targets.BT.FractionalGapRigidity.gapEta (2 * k - 1) →
      DATG.Targets.BT.vcycNum D = k ∧ DATG.Targets.BT.HasKDisjointDirCycles D k ∧
      DATG.Targets.BT.FractionalGapRigidity.fvsNum D = 2 * k - 1)) ∧
  -- (51) Target BT.FractionalGapRigidity: SDP Equality & 2-Vertex-Strong Rigidity
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V)
      (d : ℕ), 3 ≤ d → (∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v) →
      2 * DATG.Core.CyclePacking.nuCycStar D ≤ (d : ℝ) + 1 +
        DATG.Targets.BT.FractionalGapRigidity.gapEta d →
      DATG.Core.LovaszTheta.schrijverTheta
        (DATG.Targets.BT.FractionalGapRigidity.cycleConflictGraph D) = ((d : ℝ) + 1) / 2 ∧
      DATG.Core.LovaszTheta.lovaszTheta
        (DATG.Targets.BT.FractionalGapRigidity.cycleConflictGraph D) = ((d : ℝ) + 1) / 2 ∧
      DATG.Core.CyclePacking.nuCycStar D = ((d : ℝ) + 1) / 2) ∧
   (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V)
      (d : ℕ), 2 ≤ d → (∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v) →
      DATG.Core.DirectedConnectivity.IsKVertexConnected D 2 →
      2 * DATG.Core.CyclePacking.nuCycStar D ≤ (d : ℝ) + 1 +
        DATG.Targets.BT.FractionalGapRigidity.gapEta d →
      Fintype.card V = d + 1 ∧ ∀ u v : V, D.adj u v ↔ u ≠ v)) ∧
  -- (52) Target NL.DeltaSixBelowFiveHalvesAndAcyclicSeven: Doubled-Slack Law B (30/13 & 162/65)
  ((∀ {V : Type u} [Fintype V] [Nonempty V] (D : DATG.Core.HoleRotation.Digraph V) (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c = ∅ →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (13 / 30) ∧
      D.HasFracAcyclicCover (30 / 13)) ∧
   (∀ {V : Type u} [Fintype V] [Nonempty V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → ∀ (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      (∀ v ∈ DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c,
        D.totDegOn (DATG.Targets.NL.TightCoreAndOrderBounds.tightCore D c) v ≤ 5) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (65 / 162) ∧
      D.HasFracAcyclicCover (162 / 65))) ∧
  -- (53) Target NL.DeltaSixBelowFiveHalvesAndAcyclicSeven: Δ(D) ≤ 6 Below 5/2 (13545/5419 & 31570/12629)
  ((∀ {V : Type u} [Fintype V] [Nonempty V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → ∀ (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      (∀ v : V, D.totDeg v ≤ 6) →
      (∀ S : Finset V,
        S ⊆ DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.deg6Core D c →
        ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ (4 / 9 : ℝ) * (S.card : ℝ) ≤ (A.card : ℝ)) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (5419 / 13545) ∧
      D.HasFracAcyclicCover (13545 / 5419) ∧ (13545 / 5419 : ℝ) < 5 / 2) ∧
   (∀ {V : Type u} [Fintype V] [Nonempty V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → ∀ (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.qCap D c = ∅ →
      (∀ S : Finset V,
        S ⊆ DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.deg6Core D c →
        ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ (3 / 7 : ℝ) * (S.card : ℝ) ≤ (A.card : ℝ)) →
      DATG.Core.DirectedTreewidth.HasRandomDAG D (12629 / 31570) ∧
      D.HasFracAcyclicCover (31570 / 12629) ∧ (31570 / 12629 : ℝ) < 5 / 2)) ∧
  -- (54) Target NL.DeltaSixBelowFiveHalvesAndAcyclicSeven: Planar Abel-Summation min-Weight ≤ 3 ∑ w
  (∀ {D : Type} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      ∀ (w : M.Vertex → ℝ), (∀ v : M.Vertex, 0 ≤ w v) →
      ∀ (H : DATG.Core.HoleRotation.Digraph M.Vertex), H.IsOriented →
      (∀ u v : M.Vertex, H.adj u v → M.toSimpleGraph.Adj u v) →
      (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0) ≤
        3 * (∑ v : M.Vertex, w v)) ∧
  -- (55) Target NL.DeltaSixBelowFiveHalvesAndAcyclicSeven: Harutyunyan–Mohar Δ ≤ 4 2-Dichoosability
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → (∀ v : V, D.totDeg v ≤ 4) →
      DATG.Core.ListColoring.IsKDichoosable D 2 ∧
      (∃ c : V → Fin 2, D.IsAcyclicColoring 2 c) ∧
      DATG.Core.DirectedTreewidth.HasRandomDAG D (1 / 2) ∧
      D.HasFracAcyclicCover 2) ∧
  -- (56) Target NL.DeltaSixBelowFiveHalvesAndAcyclicSeven: Planar Acyclic k = 7 Leap & KM₂₇ Witness
  ((DATG.Core.Discharging.countAllRingWords 4
        (fun w => DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.admissibleK7Before w &&
          !DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.budgetOkK7 w &&
          DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.isCanonDihedral7 w) = 18 ∧
    DATG.Core.Discharging.countAllRingWords 4
        (fun w => DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.admissibleK7After w &&
          !DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.budgetOkK7 w &&
          DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.isCanonDihedral7 w) = 13) ∧
   (∀ {D : Type} [Fintype D] [DecidableEq D] (M : DATG.Core.PlanarDuality.CombMap D),
      M.numComps = 1 → M.IsPlanarMap → M.IsSimpleMap →
      (∀ f : M.Face, M.faceDeg f = 3) →
      ¬ DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring M.toSimpleGraph 7 →
      (∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : DATG.Core.PlanarDuality.CombMap D'),
        M'.IsPlanarMap → M'.numVertices < M.numVertices →
        DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring M'.toSimpleGraph 7) →
      ∃ v : M.Vertex, M.vertexDeg v = 7 ∧
        (((Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 4).card = 1 ∧
          2 ≤ (Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 5).card) ∨
         ((Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 4).card = 0 ∧
          (Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 5).card = 4))) ∧
   (¬ DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring
        DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.km27Map.toSimpleGraph 4 ∧
    DATG.Core.AcyclicPlanarColoring.HasAcyclicColoring
        DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.km27Map.toSimpleGraph 5))

/-- **Bundle 19 (`datg_bundle_v50_closing_engines_and_frontier`)**: DATG v5.0 Suite — Sovereign
Core Engines #56–#58 (`AcyclicExchange`, `IncidenceMoments`, `WeightedRectangles`) and all 6 new
Target modules (`ES.DeltaSixExactHalf`, `ES.ZeroFourCTPlanarThreeSevenths`,
`Tuza.FractionalEightFifths`, `BT.AllKSevenAndHighGirth`, `BT.FractionalGapRigidity`,
`NL.DeltaSixBelowFiveHalvesAndAcyclicSeven`) (`56` flagship theorems). -/
theorem datg_bundle_v50_closing_engines_and_frontier :
    V50ClosingEnginesAndFrontierSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ R S hori hdeg
    exact DATG.Core.AcyclicExchange.exists_acyclic_card_ge_half_of_oriented_inDegOn_le_two hori hdeg
  · intro V _ R N K hK hori u₁ u₂ p hu₁N hu₁K hu₂N hu₂K hp₁ hp₂
    exact DATG.Core.AcyclicExchange.uniqueParent_injective hK hori hu₁N hu₁K hu₂N hu₂K hp₁ hp₂
  · intro V _ R N P₁ P₂ K hK hP₂N hP₂P₁ hP₂a hP₂in
    exact DATG.Core.AcyclicExchange.subset_of_acyclic_inDegOn_le_one_priority hK hP₂N hP₂P₁ hP₂a hP₂in
  · intro V _ R B D hdisj hDa hDin hBori hBin
    exact DATG.Core.AcyclicExchange.exists_lifted_acyclic_four_ninths_one_ninth hdisj hDa hDin hBori hBin
  · intro V _ R B D hdisj hDa hDin hBin
    exact DATG.Core.AcyclicExchange.exists_lifted_acyclic_quarter hdisj hDa hDin hBin
  · intro V _ R S T hdeg hTS
    exact DATG.Core.AcyclicExchange.isAcyclicOn_iff_not_subset_cyclesOf hdeg hTS
  · intro V _ R N K C P_C S cycles p hK hCN hKC hSP hPK hSi hno hpi himg hpu hcd hcg hca
    exact DATG.Core.AcyclicExchange.parent_of_selected_cycle_parents_bound
      hK hCN hKC hSP hPK hSi hno hpi himg hpu hcd hcg hca
  · intro J α _ S B P r hpair hload
    exact DATG.Core.IncidenceMoments.sum_sq_le_of_pair_load S B P r hpair hload
  · intro V _ _ D hQ r hreg
    exact (DATG.Core.IncidenceMoments.shortcut_surplus_identity hQ hreg).2.1
  · intro V _ _ _ D hQ hPN r hdeg
    exact DATG.Core.IncidenceMoments.parallel_nonadj_three_outdeg_le hQ hPN hdeg
  · intro V _ _ D hQ w hw
    exact DATG.Core.IncidenceMoments.qFree3_fifteen_mul_weightedFAS_le_eleven_mul_nonEdgeWeight hQ hw
  · intro V _ _ D hQ w hw
    exact DATG.Core.IncidenceMoments.qFree4_two_mul_weightedFAS_le_three_sub_sqrt5 hQ hw
  · intro V _ _ D hQ hP w hw
    exact DATG.Core.IncidenceMoments.parallelNoShortPath_two_mul_weightedFAS_le_nonEdgeWeight hQ hP hw
  · intro V _ _ D hQ hUS w hw
    exact DATG.Core.IncidenceMoments.uniqueSquare_two_mul_weightedFAS_le_nonEdgeWeight hQ hUS hw
  · intro V _ _ _ D hQ hUS x hx hload
    exact DATG.Core.IncidenceMoments.uniqueSquare_exactLoad_floor_and_rigidity hQ hUS hx hload
  · intro V _ _ _ D hOr x π hx hO hπ hPπ
    exact DATG.Core.IncidenceMoments.exponent_two_nonedge_lovaszTheta_bound hOr hx hO hπ hPπ
  · exact ⟨DATG.Core.IncidenceMoments.circulant15_qFree3,
      DATG.Core.IncidenceMoments.circulant15_parallelNoShortPath,
      DATG.Core.IncidenceMoments.circulant15_not_uniqueSquare⟩
  · intro Y _ _ T hT w p hw hp
    exact DATG.Core.WeightedRectangles.respectsCuts_iff_boundary hT hw hp
  · intro h2R Y _ _ _ T hT w hw
    exact DATG.Core.WeightedRectangles.exists_respectsCuts_of_twoRelationIneq h2R hT hw
  · intro Y X _ _ _ _ _ D T hS w hw p hking hCuts
    exact DATG.Core.WeightedRectangles.split_exists_dom_of_respectsCuts hS hw hking hCuts
  · intro ι β _ _ _ _ _ B F hB hF wB wF hwB hwF hsumF hexB hexF
    exact DATG.Core.WeightedRectangles.minSupport_product hB hF hwB hwF hsumF hexB hexF
  · exact ⟨DATG.Core.WeightedRectangles.iter_obstruction6_minSupport,
      DATG.Core.WeightedRectangles.iter_unitObstruction45_minSupport⟩
  · intro Y X _ _ _ _ _ D T hS p hp wX hwX
    exact DATG.Core.WeightedRectangles.split_exists_dom_equilibrium hS hp hwX
  · intro Y X _ _ _ _ D T hS S₁ hne hDom hreg w hw c hconst
    exact DATG.Core.WeightedRectangles.split_exists_dom_of_regular_topSCC hS hne hDom hreg hw hconst
  · intro Y X _ _ _ _ D T hS S₁ hne hcard hDom w hw
    exact DATG.Core.WeightedRectangles.split_exists_dom_of_topSCC_card_le_five hS hne hcard hDom hw
  · exact ⟨DATG.Core.WeightedRectangles.obstructionT6Sub_inclusion_fails,
      DATG.Core.WeightedRectangles.obstructionT8Card_card_lift_fails⟩
  · intro V _ _ D hOr hSF w v₁ htight
    exact DATG.Core.WeightedRectangles.exists_second_dom_vertex_of_tight hOr hSF w htight
  · intro V _ D hsf hΔ
    exact DATG.Targets.ES.DeltaSixExactHalf.deltaSix_exact_half_quasikernel_hr D hsf hΔ
  · exact ⟨fun D hsf hΔ => DATG.Targets.ES.DeltaSixExactHalf.deltaSix_exact_half_quasikernel D hsf hΔ,
      fun D hsf hΔ => DATG.Targets.ES.DeltaSixExactHalf.deltaSix_exact_half_quasikernel_exists D hsf hΔ⟩
  · have h := DATG.Targets.ES.DeltaSixExactHalf.h8_2reg_dissolution_certificate
    exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.card_H73Vertex,
      fun M hP => DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.planar_threeFoldSevenBipartite_hom M hP⟩
  · intro Dart _ _ M hP
    exact DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.planar_bipartite_fraction_ge_three_sevenths M hP
  · intro Dart _ _ M hP G hsub hsf
    have h := (DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.planar_sinkFree_qk_le_four_sevenths M hP G hsub).2.2.2.2.2 hsf
    exact ⟨h.2.1, h.2.2.1⟩
  · exact ⟨⟨DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.maxBipartiteInduced_kneser92_eq_15.1,
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.maxBipartiteInduced_kneser92_eq_15.2.2⟩,
      fun hb hwall =>
        let h := DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.hab_optimal_ratio_three_sevenths hb hwall
        ⟨h.1, h.2.1⟩⟩
  · exact ⟨fun M hP hg G hsub hsf =>
        ((DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.planar_girth5_digons_es_qk_half M hP hg G hsub).2.2.2.2.2 hsf).2.1,
      fun M hP hg G hsub =>
        let h := DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.planar_girth6_digons_bipartite_two_thirds_and_es_qk_half M hP hg G hsub
        ⟨h.2.2.2.2.1, fun hsf => (h.2.2.2.2.2 hsf).2.1⟩⟩
  · exact ⟨let ⟨_, _, _, G, _, hsf, _, hq, hnot, _⟩ :=
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.digon_K2_girth_inf_q2_exceeds_one_third
      ⟨G, hsf, hq, hnot⟩,
      let ⟨_, _, _, _, G, _, hori, hsf, _, hq, hnot, _⟩ :=
        DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths.directed_C7_girth7_q2_exceeds_one_third
      ⟨G, hori, hsf, hq, hnot⟩⟩
  · exact ⟨fun hk4 H _ hy => DATG.Targets.Tuza.FractionalEightFifths.k4Free_twenty_Y_add_Z_le_thirtyTwo_nu hk4 H hy,
      fun hk4 H => DATG.Targets.Tuza.FractionalEightFifths.k4Free_five_tauStar_le_eight_nu hk4 H⟩
  · exact ⟨fun hOr F _ hy => DATG.Targets.Tuza.FractionalEightFifths.oriented_twenty_Y_add_Z_le_thirtyTwo_nu hOr F hy,
      fun hOr F => DATG.Targets.Tuza.FractionalEightFifths.oriented_five_tauStar_le_eight_nu hOr F⟩
  · exact ⟨fun hk4 H x hcov hopt hpos =>
        DATG.Targets.Tuza.FractionalEightFifths.k4Free_posSupport_five_tau_le_twelve_nu hk4 H x hcov hopt hpos,
      fun hk4 H x hcov hopt hlight =>
        DATG.Targets.Tuza.FractionalEightFifths.k4Free_heavyFree_five_tau_le_twelve_nu hk4 H x hcov hopt hlight⟩
  · exact ⟨fun hk4 H hpriv w hw =>
        ⟨DATG.Targets.Tuza.FractionalEightFifths.k4Free_private_weighted_lovaszTheta_le_nine_eighths hk4 H hpriv w hw,
         DATG.Targets.Tuza.FractionalEightFifths.k4Free_private_weighted_schrijverTheta_le_sqrt5_div2 hk4 H hpriv w hw⟩,
      fun hOr F hpriv w hw =>
        (DATG.Targets.Tuza.FractionalEightFifths.oriented_private_weighted_sdp_le_sqrt5_div2 hOr F hpriv w hw).2⟩
  · have hq := DATG.Targets.Tuza.FractionalEightFifths.qr11_certified_obstruction
    have hc := DATG.Targets.Tuza.FractionalEightFifths.coneA_strict_sdp_separation
    exact ⟨⟨DATG.Targets.Tuza.FractionalEightFifths.qr11_projector_spec.2.1, hq.2.2.1, hq.2.2.2.2.2.2⟩,
      ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩⟩
  · intro V _ _ H s hν
    exact DATG.Targets.BT.AllKSevenAndHighGirth.erdos_gallai_matching_edge_bound H hν
  · exact ⟨fun D he k hk hdeg =>
        DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_allK_of_edge_lt_seven_mul D he hk hdeg,
      fun D hm k hk hdeg =>
        DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_allK_of_mad_lt_fourteen D hm hk hdeg,
      fun D k hk hc hdeg =>
        DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_allK_of_card_le_two_k_add_six D hk hc hdeg⟩
  · exact ⟨fun D γ hγ he k hk hdeg =>
        DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_allK_of_eulerGenus_le_21 D hγ he hk hdeg,
      fun M hG hS _ D hemb k hk hdeg =>
        DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_allK_genus_le_ten M hG hS hemb hk hdeg⟩
  · exact ⟨fun D h9 k hk hdeg =>
        DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_allK_partialNineTree D h9 hk hdeg,
      fun D hf k hk hdeg =>
        DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_allK_k6MinorFree D hf hk hdeg⟩
  · exact ⟨fun D hdeg hdig =>
        DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_k4_of_has_digon D hdeg hdig,
      fun M hG hS _ D hemb hdeg =>
        DATG.Targets.BT.AllKSevenAndHighGirth.toroidal_deltaOut_ge_five_three_digons M hG hS hemb hdeg⟩
  · exact ⟨fun D d hd L hL =>
        DATG.Targets.BT.AllKSevenAndHighGirth.routedLift_six_invariants D hd L hL,
      fun hk g d =>
        DATG.Targets.BT.AllKSevenAndHighGirth.highGirth_bipartite_oriented_forces_iff hk g d,
      fun g =>
        ⟨(DATG.Targets.BT.AllKSevenAndHighGirth.oriented_k3_threshold_exact_five g).2.2.1,
         (DATG.Targets.BT.AllKSevenAndHighGirth.oriented_k4_threshold_ge_seven g).1⟩⟩
  · intro V _ _ _ D d hd hdeg
    exact DATG.Targets.BT.FractionalGapRigidity.bt_fractional_gap_rigidity_equiv D d hd hdeg
  · intro V _ _ _ D d hd hdeg W hWc hWh z hz hsum v
    exact DATG.Targets.BT.FractionalGapRigidity.unique_binary_optimal_price hd hdeg hWc hWh hz hsum v
  · exact ⟨fun D d hd hdeg hgap =>
        DATG.Targets.BT.FractionalGapRigidity.exact_integral_rounding_at_floor D d hd hdeg hgap,
      fun D k hk hdeg hgap =>
        DATG.Targets.BT.FractionalGapRigidity.bermond_thomassen_odd_degree_gap_band D k hk hdeg hgap⟩
  · exact ⟨fun D d hd hdeg hgap =>
        DATG.Targets.BT.FractionalGapRigidity.sdp_equality_on_line_graph_complete D d hd hdeg hgap,
      fun D d hd hdeg h2 hgap =>
        DATG.Targets.BT.FractionalGapRigidity.twoVertexStrong_equality_is_completeBidir D d hd hdeg h2 hgap⟩
  · exact ⟨fun D c hp ha he =>
        DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.lawB_empty_tightCore_vecChiF_le_30_13 D c hp ha he,
      fun D hOr c hp ha hd =>
        DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.lawB_tightCore_maxDeg_le_five_vecChiF_le_162_65 D hOr c hp ha hd⟩
  · exact ⟨fun D hOr c hp ha hΔ hDr =>
        DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.maxDeg_le_six_vecChiF_le_13545_5419 D hOr c hp ha hΔ hDr,
      fun D hOr c hp ha hQ hUnw =>
        DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.delta6_universal_chiA5_vecChiF_le_31570_12629 D hOr c hp ha hQ hUnw⟩
  · intro D _ _ M hP hS w hw H hOr hsub
    exact (DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.abel_summation_min_weight_planar_le_three M hP hS w hw).2 H hOr hsub
  · intro V _ _ D hOr hΔ
    have h2 := DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.oriented_maxDeg_le_four_vecChiF_le_two D hOr hΔ
    exact ⟨DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.oriented_maxDeg_le_four_two_dichoosable D hOr hΔ,
      h2.1, h2.2.1, h2.2.2⟩
  · have hc := DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.cert_k7_bad_orbits_18_to_13
    have hk := DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.km27_planar_girth4_chiA_eq_five
    exact ⟨⟨hc.1, hc.2.1⟩,
      fun M hconn hP hS hf hno ihV =>
        DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven.triangulation_k7_must_have_family_7A_or_7B M hconn hP hS hf hno ihV,
      ⟨hk.2.2.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- **DATG v5.0 Modular Master Showcase**: unified conjunction of `datg_v41_modular_showcase`
with Bundle 19 (`530` flagship theorems across `19` named domain bundles, all `58` Sovereign Core
engines, and all `7` Target pillars). -/
theorem datg_v50_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} ∧
    NibbleTournamentAsymFivePlanarSpec.{u, v} ∧
    DischargingFrontierBTAndRoundingSpec.{u, v} ∧
    V41ModularEnginesAndFrontierSpec.{u, v} ∧
    V50ClosingEnginesAndFrontierSpec.{u, v} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction,
   datg_bundle_nibble_tournament_asymfive_planar,
   datg_bundle_discharging_frontier_bt_and_rounding,
   datg_bundle_v41_modular_engines_and_frontier,
   datg_bundle_v50_closing_engines_and_frontier⟩

/-- **Bundle 20 (`DATG` v6.0 Sovereign Core Engines #59–#68):** headline endpoints of all 10 new
pure-Core engines (`AbsorbingNibble`, `SpanningTreeFlows`, `SymplecticTwoRelation`,
`NowhereZeroFlows`, `BoundedDegreeFasd`, `SpreadThresholds`, `HypergraphTransversals`,
`HypergraphContainers`, `LasserreHierarchy`, `DirectedOriginSeparation`) (`48` headline theorems). -/
def V60ModularEnginesAndFrontierSpec : Prop :=
  -- (1) Engine #59 AbsorbingNibble: Freedman (1975) terminal martingale tail
  (∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
      (μ : DATG.Core.EntropicLLL.ProbSpace Ω) {m : ℕ}
      (F : DATG.Core.AbsorbingNibble.FinFiltration Ω m) (X : Fin m → Ω → ℝ)
      {B V u : ℝ}, 0 ≤ B → 0 ≤ V → 0 < u →
      (∀ k : Fin m, F.IsAdapted k.succ (X k)) →
      (∀ (k : Fin m) ω, 0 < DATG.Core.EntropicLLL.prob μ (F.atom k.castSucc ω) →
        F.condExp μ k.castSucc (X k) ω = 0) →
      (∀ (k : Fin m) ω, |X k ω| ≤ B) →
      (∀ ω, DATG.Core.AbsorbingNibble.predVar μ F X m ω ≤ V) →
      DATG.Core.EntropicLLL.prob μ
          (Finset.univ.filter fun ω => u ≤ |∑ k : Fin m, X k ω|) ≤
        2 * Real.exp (-(u ^ 2 / (2 * V + 2 * B * u / 3)))) ∧
  -- (2) Engine #59 AbsorbingNibble: McDiarmid bounded differences
  (∀ {m : ℕ} {α : Fin m → Type u} [∀ i, Fintype (α i)]
      (ν : ∀ i, DATG.Core.EntropicLLL.ProbSpace (α i)) (f : (∀ i, α i) → ℝ)
      {b : Fin m → ℝ} {B u : ℝ}, 0 ≤ B → (∀ i, b i ≤ B) → 0 < u →
      (∀ (ω : ∀ i, α i) (i : Fin m) (a : α i), |f (Function.update ω i a) - f ω| ≤ b i) →
      DATG.Core.EntropicLLL.prob (DATG.Core.AbsorbingNibble.piProb ν)
          (Finset.univ.filter fun ω => u ≤ |f ω - DATG.Core.AbsorbingNibble.expect
            (DATG.Core.AbsorbingNibble.piProb ν) f|) ≤
        2 * Real.exp (-(u ^ 2 / (2 * (∑ i : Fin m, (b i) ^ 2) + 2 * B * u / 3)))) ∧
  -- (3) Engine #59 AbsorbingNibble: dimension-free vector-score Rödl nibble
  (∀ (r : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (lam₀ H₀ : ℝ), 0 < lam₀ ∧ 0 < H₀ ∧
        ∀ {ι α E : Type u} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
          [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          (row : ι → Finset α) (w : ι → ℝ) (c : ι → E) (H : ℝ),
          (∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r) →
          (Fintype.card α : ℝ) ≤ H → H₀ ≤ H →
          (∀ e, 0 ≤ w e) → (∀ e, ‖c e‖ ≤ 1) →
          (∀ x y : α, x ≠ y → DATG.Core.AbsorbingNibble.pairLoad row w x y ≤ lam₀) →
          ∃ I : Finset ι,
            DATG.Core.AbsorbingNibble.IsHypergraphMatching row I ∧
            (∀ e ∈ I, 0 < w e) ∧
            ‖(∑ e ∈ I, c e) - (∑ e : ι, w e • c e)‖ ≤
              ε * H + DATG.Core.AbsorbingNibble.trimExcess row w) ∧
  -- (4) Engine #59 AbsorbingNibble: Montgomery deletion-resilient bipartite absorber
  (∀ {α : Type u} [DecidableEq α] (Q R : Finset α) (l : ℕ),
      Disjoint Q R → 2 * Q.card ≤ R.card → 4 * l ≤ Q.card → 12 ≤ Q.card + R.card →
      let u := Q.card + R.card - 2 * l
      ∃ B : Fin u → α → Prop,
        (∀ i x, B i x → x ∈ Q ∪ R) ∧
        (∀ i : Fin u, ((Q ∪ R).filter fun x => B i x).card ≤ 120) ∧
        (∀ x ∈ Q ∪ R, (Finset.univ.filter fun i : Fin u => B i x).card ≤ 120) ∧
        ∀ D ⊆ Q, D.card = 2 * l →
          ∃ φ : Fin u → α,
            Function.Injective φ ∧
            (∀ i : Fin u, φ i ∈ (Q \ D) ∪ R) ∧
            (∀ x ∈ (Q \ D) ∪ R, ∃ i : Fin u, φ i = x) ∧
            (∀ i : Fin u, B i (φ i))) ∧
  -- (5) Engine #60 SpanningTreeFlows: Nash-Williams–Tutte tree-packing equivalence
  (∀ {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : DATG.Core.SpanningTreeFlows.FiniteMultigraph V E), Nonempty V → ∀ (k : ℕ),
      (∃ T : Fin k → Finset E,
          (∀ i, DATG.Core.SpanningTreeFlows.IsMSpanningTree G (T i)) ∧
          Pairwise (fun i j => Disjoint (T i) (T j))) ↔
        ∀ P : Finset (Finset V), DATG.Core.SpanningTreeFlows.IsVertexPartition P →
          k * (P.card - 1) ≤ (DATG.Core.SpanningTreeFlows.crossingEdges G P).card) ∧
  -- (6) Engine #60 SpanningTreeFlows: 4-edge-connected 2 spanning trees
  (∀ {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : DATG.Core.SpanningTreeFlows.FiniteMultigraph V E), Nonempty V →
      (∀ A : Finset V, A.Nonempty → A ≠ Finset.univ →
        4 ≤ (DATG.Core.SpanningTreeFlows.cutEdges G A).card) →
      ∃ T₁ T₂ : Finset E,
        DATG.Core.SpanningTreeFlows.IsMSpanningTree G T₁ ∧
        DATG.Core.SpanningTreeFlows.IsMSpanningTree G T₂ ∧ Disjoint T₁ T₂) ∧
  -- (7) Engine #60 SpanningTreeFlows: bounded-away-from-zero flow perturbation
  (∀ {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : DATG.Core.SpanningTreeFlows.FiniteMultigraph V E) {A₁ A₂ : Finset E},
      DATG.Core.SpanningTreeFlows.IsMSpanningTree G A₁ →
      DATG.Core.SpanningTreeFlows.IsMSpanningTree G A₂ → Disjoint A₁ A₂ →
      ∀ (f : E → ℤ) (Tstar : ℤ), 0 ≤ Tstar →
      ∃ f' : E → ℤ,
        (∀ x : V, DATG.Core.SpanningTreeFlows.mDiv G f' x =
          DATG.Core.SpanningTreeFlows.mDiv G f x) ∧
        (∀ e : E, Tstar ≤ |f' e|) ∧
        (∀ e : E, |f' e - f e| ≤ 8 * Tstar)) ∧
  -- (8) Engine #60 SpanningTreeFlows: 24-port permutation cut-expander
  (∀ (m' : ℕ), ∃ π : Equiv.Perm (Fin m' × Fin 24),
      ∀ U : Finset (Fin m'), 1 ≤ U.card → 2 * U.card ≤ m' →
        8 * U.card ≤ DATG.Core.SpanningTreeFlows.totalPortCrossings π U) ∧
  -- (9) Engine #60 SpanningTreeFlows: rooted-tree heavy-closure stratification
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (T : DATG.Core.SpanningTreeFlows.RootedTree V) {d a : ℕ}, 2 ≤ d → 1 ≤ a →
      let p := 10 * a + d + 1
      let t := p * 2 ^ p
      ∃ (j : ℕ), j < t ∧
        let Δ := 2 ^ (j + p)
        let M := Finset.univ.filter fun u : V => Δ ≤ DATG.Core.SpanningTreeFlows.closureCost T d u
        d < Δ ∧
        DATG.Core.SpanningTreeFlows.highDeg T Δ ⊆ M ∧
        M ⊆ DATG.Core.SpanningTreeFlows.highDeg T d ∧
        a * Δ * M.card ≤ Fintype.card V ∧
        ∀ Y : Finset V, Disjoint Y M →
          ∃ Y' : Finset V,
            Y ⊆ Y' ∧ Disjoint Y' M ∧ Y'.card ≤ Δ * Y.card ∧
            ∀ u ∈ Y' ∩ DATG.Core.SpanningTreeFlows.highDeg T d,
              (DATG.Core.SpanningTreeFlows.children T u \ Y').card ≤ 1) ∧
  -- (10) Engine #61 SymplecticTwoRelation: Rado linear-independent transversal theorem
  (∀ (K : Type u) [Field K] {W E ι : Type u} [AddCommGroup W] [Module K W]
      [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
      (v : E → W) (S : ι → Finset E),
      (∃ f : ι → E, (∀ i, f i ∈ S i) ∧ Function.Injective f ∧
        LinearIndependent K (fun i => v (f i))) ↔
      ∀ J : Finset ι,
        J.card ≤ Module.finrank K (Submodule.span K (v '' ((J.biUnion S : Finset E) : Set E)))) ∧
  -- (11) Engine #61 SymplecticTwoRelation: unconditional TwoRelationIneq (Chang–Feng–Zhao)
  DATG.Core.WeightedRectangles.TwoRelationIneq.{u} ∧
  -- (12) Engine #61 SymplecticTwoRelation: unconditional real-weighted Sullivan conjecture
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V}, DATG.Core.GaloisResidual.IsOriented D →
      ∀ {w : V → ℝ}, (∀ v, 0 ≤ w v) →
      ∃ v : V, (∑ u ∈ D.inN {v}, w u) ≤
        (∑ u ∈ DATG.Core.GaloisResidual.secondOutN D v, w u)) ∧
  -- (13) Engine #61 SymplecticTwoRelation: unconditional RespectsCuts existence
  (∀ {Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
      {T : DATG.Core.Coverage.Digraph Y}, DATG.Core.GaloisResidual.IsTournament T →
      ∀ {w : Y → ℝ}, (∀ y, 0 ≤ w y) →
      ∃ p : DATG.Core.DPCG.Simplex Y,
        (∀ h, ¬ T.IsOutKing h → p h = 0) ∧
        DATG.Core.WeightedRectangles.RespectsCuts T w p) ∧
  -- (14) Engine #61 SymplecticTwoRelation: unconditional split-oriented Sullivan dominance
  (∀ {Y X : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype X] [DecidableEq X]
      {D : DATG.Core.Coverage.Digraph (Y ⊕ X)} {T : DATG.Core.Coverage.Digraph Y},
      DATG.Core.WeightedRectangles.IsSplitOriented D T →
      ∀ {w : Y ⊕ X → ℝ}, (∀ v, 0 ≤ w v) →
      (∃ x : X,
        (∑ u ∈ D.inN {Sum.inr x}, w u) ≤
          (∑ y ∈ DATG.Core.WeightedRectangles.bPlus T
            (DATG.Core.WeightedRectangles.splitOutShore D x), w (Sum.inl y))) ∨
      (∃ y : Y, T.IsOutKing y ∧
        (∑ u ∈ D.inN {Sum.inl y}, w u) ≤
          (∑ u ∈ DATG.Core.GaloisResidual.secondOutN D (Sum.inl y), w u))) ∧
  -- (15) Engine #62 NowhereZeroFlows: Seymour's 6-Flow Theorem (DeVos–Nurse)
  (∀ {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : DATG.Core.SpanningTreeFlows.FiniteMultigraph V E),
      DATG.Core.NowhereZeroFlows.IsBridgeless G →
      ∃ φ : E → ℤ, DATG.Core.NowhereZeroFlows.IsNowhereZeroKFlow G 6 φ) ∧
  -- (16) Engine #62 NowhereZeroFlows: Jaeger's 4-Flow Theorem
  (∀ {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : DATG.Core.SpanningTreeFlows.FiniteMultigraph V E),
      DATG.Core.NowhereZeroFlows.IsFourEdgeConnected G →
      ∃ φ : E → ℤ, DATG.Core.NowhereZeroFlows.IsNowhereZeroKFlow G 4 φ) ∧
  -- (17) Engine #62 NowhereZeroFlows: Hoffman's Circulation Theorem
  (∀ {V A : Type u} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (D : DATG.Core.CutFlow.MultiDigraph V A) (l u : A → ℤ), (∀ a, l a ≤ u a) →
      ((∃ f : A → ℤ, (∀ v : V, DATG.Core.CutFlow.div D f v = 0) ∧
        (∀ a : A, l a ≤ f a ∧ f a ≤ u a)) ↔
      ∀ U : Finset V,
        ∑ a ∈ DATG.Core.CutFlow.inArcs D U, l a ≤
          ∑ a ∈ DATG.Core.CutFlow.outArcs D U, u a)) ∧
  -- (18) Engine #62 NowhereZeroFlows: unconditional ⌈τ_dc / 6⌉ ≤ ν_dj
  (∀ {V A : Type u} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (D : DATG.Core.CutFlow.MultiDigraph V A), DATG.Core.CutFlow.HasDicut D →
      ⌈(DATG.Core.CutFlow.tauDC D (fun _ => 1) : ℚ) / 6⌉.toNat ≤
        DATG.Core.CutFlow.nuDJ D (fun _ => 1)) ∧
  -- (19) Engine #62 NowhereZeroFlows: 4-edge-connected ⌈τ_dc / 4⌉ ≤ ν_dj
  (∀ {V A : Type u} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (D : DATG.Core.CutFlow.MultiDigraph V A), DATG.Core.CutFlow.HasDicut D →
      DATG.Core.NowhereZeroFlows.IsFourEdgeConnected
        (DATG.Core.NowhereZeroFlows.ofMultiDigraph D) →
      ⌈(DATG.Core.CutFlow.tauDC D (fun _ => 1) : ℚ) / 4⌉.toNat ≤
        DATG.Core.CutFlow.nuDJ D (fun _ => 1)) ∧
  -- (20) Engine #62 NowhereZeroFlows: CLR nowhere-zero τ-SCO equivalence
  (∀ (τ : ℕ),
      (∀ (V A : Type u) [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
          (D : DATG.Core.CutFlow.MultiDigraph V A), DATG.Core.CutFlow.HasDicut D →
          DATG.Core.CutFlow.tauDC D (fun _ => 1) = τ →
          ∃ J : Fin τ → Finset A,
            (∀ i U, DATG.Core.CutFlow.IsDicutShore D U →
              (J i ∩ DATG.Core.CutFlow.dicut D U).Nonempty) ∧
            (∀ a : A, (∑ i : Fin τ, if a ∈ J i then 1 else 0) ≤ 1)) ↔
      (∀ (V E : Type u) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
          (G : DATG.Core.SpanningTreeFlows.FiniteMultigraph V E) (x : E × Bool → ℕ),
          (∀ e : E, G.u e ≠ G.v e) →
          DATG.Core.NowhereZeroFlows.IsNowhereZeroTauSCO G τ x →
          DATG.Core.NowhereZeroFlows.DecomposesIntoSCOs G τ x)) ∧
  -- (21) Engine #63 BoundedDegreeFasd: GNYZ Theorem 1 (fasd(4, 3) = 3)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.HoleRotation.Digraph V),
      D.IsOriented → DATG.Core.BoundedDegreeFasd.maxTotalDegLe D 4 →
      DATG.Core.BoundedDegreeFasd.HasFASDecomposition D 3) ∧
  -- (22) Engine #63 BoundedDegreeFasd: weighted FAS ≤ w(A) / k from k-FAS decomposition
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V} {k : ℕ},
      0 < k → DATG.Core.BoundedDegreeFasd.HasFASDecomposition D k →
      ∀ (w : V × V → ℕ),
      ∃ F : Finset (V × V),
        F ⊆ DATG.Core.BoundedDegreeFasd.digraphArcs D ∧
        DATG.Core.BoundedDegreeFasd.IsFAS D F ∧
        k * (∑ e ∈ F, w e) ≤ ∑ e ∈ DATG.Core.BoundedDegreeFasd.digraphArcs D, w e) ∧
  -- (23) Engine #63 BoundedDegreeFasd: short-cycle obstruction to k-FAS decomposition
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.HoleRotation.Digraph V}
      {l : List V}, DATG.Core.BoundedDegreeFasd.IsDirCycle D l →
      ∀ {k : ℕ}, l.length < k → ¬ DATG.Core.BoundedDegreeFasd.HasFASDecomposition D k) ∧
  -- (24) Engine #64 SpreadThresholds: Park–Pham (2024) Kahn–Kalai Threshold Theorem
  (∀ {α : Type u} [DecidableEq α] {X : Finset α} {F : Finset (Finset α)},
      DATG.Core.SpreadThresholds.IsNontrivialUpSet X F →
      DATG.Core.SpreadThresholds.threshold X F ≤
        (26 * (2 : ℝ) ^ 24) * DATG.Core.SpreadThresholds.expectThreshold X F *
          Real.log (DATG.Core.SpreadThresholds.minElemBound F : ℝ)) ∧
  -- (25) Engine #64 SpreadThresholds: FKNP (2021) fractional expectation-threshold spread measure
  (∀ {α : Type u} [DecidableEq α] {X : Finset α} {F : Finset (Finset α)},
      DATG.Core.SpreadThresholds.IsNontrivialUpSet X F →
      ∀ {q : ℝ}, 0 < q → DATG.Core.SpreadThresholds.fracExpectThreshold X F ≤ q →
      ∃ ν : Finset α → ℝ, (∀ A, 0 < ν A → A ∈ F) ∧
        DATG.Core.SpreadThresholds.IsSpread X ν (2 * q)) ∧
  -- (26) Engine #64 SpreadThresholds: MNSZ (2022) optimal log(ℓ/δ) Spread Lemma
  (∀ {α : Type u} [DecidableEq α] {X : Finset α} {ν : Finset α → ℝ} {κ p δ : ℝ} {ℓ : ℕ},
      DATG.Core.SpreadThresholds.IsSpread X ν κ →
      (∀ S ∈ DATG.Core.SpreadThresholds.supp X ν, S.card ≤ ℓ) →
      0 < κ → 2 ≤ ℓ → 0 < δ → δ ≤ 1 → p ≤ 1 →
      (2 : ℝ) ^ 38 * κ * Real.log ((ℓ : ℝ) / δ) ≤ p →
      1 - δ ≤ DATG.Core.SpreadThresholds.prodProb X p
        (DATG.Core.SpreadThresholds.upSet X (DATG.Core.SpreadThresholds.supp X ν))) ∧
  -- (27) Engine #64 SpreadThresholds: BCW (2021) spread disjoint sets
  (∀ {α : Type u} [DecidableEq α] {F : Finset (Finset α)} {p k : ℕ},
      2 ≤ p → 2 ≤ k →
      DATG.Core.SpreadThresholds.IsRSpreadFamily F
        ((2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)) k →
      ((2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)) ^ k ≤ (F.card : ℝ) →
      ∃ P : Finset (Finset α), P ⊆ F ∧ P.card = p ∧
        ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  -- (28) Engine #64 SpreadThresholds: BCW (2021) Improved Sunflower Lemma
  (∀ {α : Type u} [DecidableEq α] {F : Finset (Finset α)} {p k : ℕ},
      (∀ A ∈ F, A.card = k) →
      ((2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)) ^ k < (F.card : ℝ) →
      DATG.Core.SpreadThresholds.IsSunflower F p) ∧
  -- (29) Engine #65 HypergraphTransversals: Haxell (1995) hypergraph Hall matching
  (∀ {A B E : Type u} [Fintype A] [Fintype B] [Fintype E]
      [DecidableEq A] [DecidableEq B] [DecidableEq E]
      (H : DATG.Core.HypergraphTransversals.BipartiteHypergraph A B E) {t : ℕ}, 1 ≤ t →
      (∀ f ∈ H.edges, (H.edges.filter fun e => e ≠ f ∧ ¬ Disjoint (H.right e) (H.right f)).card ≤ t) →
      (∀ a : A, 2 * t ≤ (H.edges.filter fun e => H.left e = a).card) →
      DATG.Core.HypergraphTransversals.HasASaturatingMatching H) ∧
  -- (30) Engine #65 HypergraphTransversals: Haxell (2001) 2Δ independent transversal
  (∀ {V I : Type u} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
      (G : SimpleGraph V) (part : V → I) {Δ : ℕ}, 1 ≤ Δ →
      (∀ v : V, G.degree v ≤ Δ) →
      (∀ i : I, 2 * Δ ≤ (DATG.Core.HypergraphTransversals.partBlock part i).card) →
      DATG.Core.HypergraphTransversals.HasIndependentTransversal G part) ∧
  -- (31) Engine #65 HypergraphTransversals: Reed local-color-degree list coloring
  (∀ {V C : Type u} [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : SimpleGraph V) (L : V → Finset C) {d : ℕ}, 1 ≤ d →
      (∀ v : V, 2 * d ≤ (L v).card) →
      (∀ v : V, ∀ c ∈ L v, ((G.neighborFinset v).filter fun u => c ∈ L u).card ≤ d) →
      DATG.Core.ListColoring.HasListColoring G L) ∧
  -- (32) Engine #65 HypergraphTransversals: Haxell 2Δ - 1 sharpness witness (Δ = 2)
  (∃ (G : SimpleGraph (Fin 4 × Fin 3)),
      (∀ v, G.degree v ≤ 2) ∧
      (∀ i : Fin 4,
        (DATG.Core.HypergraphTransversals.partBlock (Prod.fst : Fin 4 × Fin 3 → Fin 4) i).card =
          2 * 2 - 1) ∧
      ¬ DATG.Core.HypergraphTransversals.HasIndependentTransversal G Prod.fst) ∧
  -- (33) Engine #66 HypergraphContainers: BDTT print-container theorem
  (∀ {V : Type u} [DecidableEq V] {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {π ε : ℝ},
      2 ≤ X.card → 1 ≤ k → 0 ≤ π → π ≤ 1 → 0 < ε →
      2 * (k : ℝ) * DATG.Core.HypergraphContainers.logBase (X.card : ℝ) 2 ≤ ε →
      ((k - 1 : ℕ) : ℝ) * DATG.Core.HypergraphContainers.logBase (X.card : ℝ) 2 ≤ π →
      DATG.Core.HypergraphContainers.IsHomogeneous X k H (1 - π) ε →
      Nonempty (DATG.Core.HypergraphContainers.PrintContainerPair X k H π
        ((3 : ℝ) ^ (k - 1) * ε))) ∧
  -- (34) Engine #66 HypergraphContainers: BMS–ST / BDTT hypergraph container theorem
  (∀ {V : Type u} [DecidableEq V] {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {τ ε : ℝ},
      2 ≤ X.card → 1 ≤ k → 0 < τ → τ ≤ 1 → 0 < ε →
      2 * (k : ℝ) * DATG.Core.HypergraphContainers.logBase (X.card : ℝ) 2 ≤ ε →
      (2 : ℝ) ^ (k - 1) ≤ τ * (X.card : ℝ) →
      DATG.Core.HypergraphContainers.IsHomogeneous X k H
        (-DATG.Core.HypergraphContainers.logBase (X.card : ℝ) τ) ε →
      let σ := (3 : ℝ) ^ (k - 1) * ε
      let m := Nat.floor (τ * (X.card : ℝ))
      ∃ (containers : Finset (Finset V)) (f : Finset V → List (Finset V))
        (g : List (Finset V) → Finset V),
        (∀ I ∈ DATG.Core.HypergraphContainers.indepSets X H,
          DATG.Core.HypergraphContainers.printUnion (f I) ⊆ I ∧
          I ⊆ g (f I) ∧ g (f I) ∈ containers ∧
          (DATG.Core.HypergraphContainers.printUnion (f I)).card ≤ (k - 1) * m) ∧
        (∀ C ∈ containers, C ⊆ X ∧
          (C.card : ℝ) ≤ (X.card : ℝ) - (X.card : ℝ) ^ (1 - σ) +
            ((k - 1 : ℕ) : ℝ) * τ * (X.card : ℝ)) ∧
        containers.card ≤
          ∑ ℓ ∈ Finset.range k, (∑ i ∈ Finset.range (m + 1), X.card.choose i) ^ ℓ ∧
        (2 ≤ k → 1 ≤ m → (k : ℝ) * (12 * k : ℝ) ^ (k - 1) * τ ≤ 1 →
          containers.card ≤ ∑ i ∈ Finset.range (k * m + 1), X.card.choose i)) ∧
  -- (35) Engine #66 HypergraphContainers: k = 2 graph container theorem
  (∀ {V : Type u} [DecidableEq V] {X : Finset V} {H : Finset (Finset V)} {π ε : ℝ},
      2 ≤ X.card → 0 ≤ π → π ≤ 1 → 0 < ε →
      4 * DATG.Core.HypergraphContainers.logBase (X.card : ℝ) 2 ≤ ε →
      DATG.Core.HypergraphContainers.logBase (X.card : ℝ) 2 ≤ π →
      DATG.Core.HypergraphContainers.IsUniform X 2 H →
      (∀ x ∈ X, (DATG.Core.HypergraphContainers.vertexDeg H x : ℝ) ≤ (X.card : ℝ) ^ (1 - π)) →
      (X.card : ℝ) ^ (2 - π - ε) ≤ (H.card : ℝ) →
      ∃ (containers : Finset (Finset V)) (f : Finset V → List (Finset V))
        (g : List (Finset V) → Finset V),
        (∀ I ∈ DATG.Core.HypergraphContainers.indepSets X H,
          DATG.Core.HypergraphContainers.printUnion (f I) ⊆ I ∧ I ⊆ g (f I) ∧
          g (f I) ∈ containers ∧
          (DATG.Core.HypergraphContainers.printUnion (f I)).card ≤
            Nat.floor ((X.card : ℝ) ^ π)) ∧
        (∀ C ∈ containers, C ⊆ X ∧
          (C.card : ℝ) ≤ (X.card : ℝ) - (X.card : ℝ) ^ (1 - 3 * ε) + (X.card : ℝ) ^ π) ∧
        containers.card ≤
          1 + ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1), X.card.choose i) ∧
  -- (36) Engine #66 HypergraphContainers: triangle-free subset counting bound
  (∀ {V : Type u} [DecidableEq V] {X : Finset V} {G : SimpleGraph V} {M s_step α₀ : ℕ}
      {δ δ₀ ε₀ E : ℝ},
      2 ≤ X.card → 2 ≤ M → 1 ≤ s_step → 0 ≤ δ₀ → δ₀ ≤ 1 → 0 < ε₀ →
      (∀ x ∈ X, (DATG.Core.HypergraphContainers.vertexDeg
        (DATG.Core.HypergraphContainers.triangleHypergraph X G) x : ℝ) ≤
        (X.card : ℝ) ^ (2 * δ)) →
      (∀ u ∈ X.powersetCard 2, (DATG.Core.HypergraphContainers.deg
        (DATG.Core.HypergraphContainers.triangleHypergraph X G) u : ℝ) ≤
        (X.card : ℝ) ^ δ) →
      (X.card : ℝ) ^ δ ≤ (M : ℝ) ^ δ₀ →
      6 * DATG.Core.HypergraphContainers.logBase (M : ℝ) 2 ≤ ε₀ →
      2 * DATG.Core.HypergraphContainers.logBase (M : ℝ) 2 ≤ 1 - δ₀ →
      ε₀ ≤ 1 + 2 * δ₀ →
      (X.card : ℝ) ^ (1 + 2 * δ₀ - ε₀) ≤ E →
      2 * (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤ (M : ℝ) ^ (1 - 9 * ε₀) →
      (∀ C₀ ⊆ X, ((DATG.Core.HypergraphContainers.induced
        (DATG.Core.HypergraphContainers.triangleHypergraph X G) C₀).card : ℝ) < E →
        C₀.card ≤ α₀) →
      M ≤ α₀ →
      let S := ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ (1 - δ₀)) + 1), X.card.choose i
      let d := (X.card - M + s_step - 1) / s_step
      (X.powerset.filter fun I =>
        ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, G.Adj a b → G.Adj b c → ¬ G.Adj a c).card ≤
        (1 + S + S ^ 2) ^ d * 2 ^ α₀) ∧
  -- (37) Engine #67 LasserreHierarchy: Boolean strong SOS duality
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {t : ℕ}, 1 ≤ t →
      ∀ {c : ℝ}, DATG.Core.LasserreHierarchy.lasserreIndepOpt G t < c →
      ∃ (r : ℕ) (q : Fin r → DATG.Core.LasserreHierarchy.BoolPoly V),
        (∀ i : Fin r, DATG.Core.LasserreHierarchy.HasDegLE t (q i)) ∧
        (∀ U : Finset V, DATG.Core.LasserreHierarchy.IsIndepFinset G U →
          (c • DATG.Core.LasserreHierarchy.monomial (∅ : Finset V) -
            DATG.Core.LasserreHierarchy.linObjPoly V) U =
            (∑ i : Fin r, DATG.Core.LasserreHierarchy.boolMul (q i) (q i)) U) ∧
        (∀ A : Finset V, DATG.Core.LasserreHierarchy.IsIndepFinset G A →
          c - (A.card : ℝ) =
            ∑ i : Fin r, (DATG.Core.LasserreHierarchy.boolEval (q i) A) ^ 2)) ∧
  -- (38) Engine #67 LasserreHierarchy: level-1 equality with Lovász ϑ
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      DATG.Core.LasserreHierarchy.lasserreIndepOpt G 1 = DATG.Core.LovaszTheta.lovaszTheta G) ∧
  -- (39) Engine #67 LasserreHierarchy: level-1 equality with Schrijver ϑ'
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      DATG.Core.LasserreHierarchy.lasserreNNIndepOpt G 1 =
        DATG.Core.LovaszTheta.schrijverTheta G) ∧
  -- (40) Engine #67 LasserreHierarchy: strict C₅ level-2 separation
  ((DATG.Core.IndependentSets.indepNum DATG.Core.LovaszTheta.graphC5 : ℝ) =
      DATG.Core.LasserreHierarchy.lasserreIndepOpt DATG.Core.LovaszTheta.graphC5 2 ∧
    DATG.Core.LasserreHierarchy.lasserreIndepOpt DATG.Core.LovaszTheta.graphC5 2 <
      DATG.Core.LasserreHierarchy.lasserreIndepOpt DATG.Core.LovaszTheta.graphC5 1 ∧
    DATG.Core.LasserreHierarchy.lasserreIndepOpt DATG.Core.LovaszTheta.graphC5 1 =
      DATG.Core.LovaszTheta.lovaszTheta DATG.Core.LovaszTheta.graphC5 ∧
    DATG.Core.LasserreHierarchy.lasserreNNIndepOpt DATG.Core.LovaszTheta.graphC5 2 <
      DATG.Core.LasserreHierarchy.lasserreNNIndepOpt DATG.Core.LovaszTheta.graphC5 1 ∧
    DATG.Core.LasserreHierarchy.lasserreNNIndepOpt DATG.Core.LovaszTheta.graphC5 1 =
      DATG.Core.LovaszTheta.schrijverTheta DATG.Core.LovaszTheta.graphC5) ∧
  -- (41) Engine #67 LasserreHierarchy: Reynolds invariant SDP reduction
  (∀ {G X : Type u} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
      {ρ : G → Matrix X X ℝ}, DATG.Core.LasserreHierarchy.IsOrthoGroupRep ρ →
      ∀ {F : Matrix X X ℝ → Prop},
      (∀ M, F M → F (DATG.Core.LasserreHierarchy.reynoldsAvgRep ρ M)) →
      ∀ {C : Matrix X X ℝ}, C.IsSymm → (∀ g : G, ρ g * C * (ρ g)ᵀ = C) →
      ∀ {M : Matrix X X ℝ}, M.PosSemidef → F M →
      ∃ M' : Matrix X X ℝ,
        M'.PosSemidef ∧ F M' ∧ (∀ g : G, ρ g * M' * (ρ g)ᵀ = M') ∧ M'.trace = M.trace ∧
        ∑ i : X, ∑ j : X, C i j * M' i j = ∑ i : X, ∑ j : X, C i j * M i j) ∧
  -- (42) Engine #67 LasserreHierarchy: invariant block-PSD FlagSOS verifier
  (∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : ℕ}
      (theory : DATG.Core.FlagSOS.FinDigraph M → Prop)
      (target : DATG.Core.FlagSOS.FinDigraph M → K) (gamma : K)
      (blocks : List (DATG.Core.LasserreHierarchy.BlockDecompBlock K M))
      (hcert : ∀ H : DATG.Core.FlagSOS.FinDigraph M, theory H →
        gamma + (blocks.map fun B => B.toFlagBlock.blockCoeff H).sum ≤ target H)
      {V : Type u} [Fintype V] (G : DATG.Core.Coverage.Digraph V),
      DATG.Core.FlagSOS.SatisfiesTheory theory G → M ≤ Fintype.card V →
      let cert : DATG.Core.FlagSOS.FlagSOSCert K M :=
        { theory := theory
          target := target
          gamma := gamma
          blocks := blocks.map DATG.Core.LasserreHierarchy.BlockDecompBlock.toFlagBlock
          cert_ge := fun H hH => by simpa [List.map_map, Function.comp_def] using hcert H hH }
      gamma - cert.explicitErrorConst / (Fintype.card V : K) ≤
        ∑ H : DATG.Core.FlagSOS.FinDigraph M,
          target H * (DATG.Core.FlagSOS.indDensity H.toDigraph G : K)) ∧
  -- (43) Engine #68 DirectedOriginSeparation: Ai–Yi fan Menger
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V) (v : V) (B : Finset V), v ∉ B → ∀ (ℓ : ℕ),
      (∀ W : Finset V, v ∉ W → DATG.Core.CyclePacking.IsABSeparator D {v} B W →
        ℓ ≤ W.card) →
      ∃ F : Fin ℓ → List V, DATG.Core.DirectedOriginSeparation.IsFan D v B ℓ F) ∧
  -- (44) Engine #68 DirectedOriginSeparation: degree-bounded Menger linkage
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V) (P Y E : Finset V),
      Disjoint P Y → E ⊆ P ∪ Y → ∀ (a b : ℕ) (R : V → V → Prop),
      (∀ x ∈ Y, (P.filter fun p => R p x).card ≤ b) →
      (∀ v ∈ (P ∪ Y) \ E, a + b < (Y.filter fun y => D.adj v y).card) →
      (∀ p ∈ P \ E, ∀ W ⊆ Y,
        ∃ q : List V, ∃ hne : q ≠ [],
          q.Nodup ∧ DATG.Core.CyclePacking.IsWalk D q ∧ q.head hne = p ∧
          (∀ u ∈ q.tail, u ∈ W) ∧
          (W.filter fun y => D.adj (q.getLast hne) y).card ≤ a ∧
          (∀ x ∈ Y \ W, D.adj (q.getLast hne) x → R p x)) →
      ∃ Q : V → List V,
        (∀ p ∈ P, ∃ hne : Q p ≠ [],
          (Q p).Nodup ∧ DATG.Core.CyclePacking.IsWalk D (Q p) ∧
          (Q p).head hne = p ∧ (Q p).getLast hne ∈ E ∧ (∀ u ∈ (Q p).tail, u ∈ Y)) ∧
        (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, v ∈ Q p₁ → v ∉ Q p₂) ∧
        (∀ p ∈ P ∩ E, Q p = [p])) ∧
  -- (45) Engine #68 DirectedOriginSeparation: Ai–Yi Origin-Bounding Separation Lemma
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V) (P : Finset V) (a c b : ℕ), 1 ≤ b →
      ∀ (L : ℝ), 1 ≤ L → ((Fintype.card V : ℝ) ^ 2) < Real.exp (4 * L) →
      (¬ ∃ C : Fin (c + 1) → List V,
        (∀ i, DATG.Core.DirectedOriginSeparation.IsOneRootCycle D P (C i)) ∧
        ∀ i j, i ≠ j → ∀ v, v ∈ C i → v ∉ C j) →
      (∀ Y : Finset V, Y.Nonempty → Y ⊆ Finset.univ \ P →
        ∃ y ∈ Y, (Y.filter fun u => D.adj y u).card ≤ a) →
      (∀ x ∈ Finset.univ \ P,
        ((Finset.univ \ P).filter fun u => D.adj x u).card ≤ a + 4 * (c + 1) →
        (P.filter fun p => ¬ D.adj x p).card ≤ b) →
      ∃ Z : Finset V,
        (Z.card : ℝ) ≤ 69 * (b : ℝ) * (c : ℝ) * L ∧
        (∀ x ∈ (Finset.univ \ P) \ Z,
          (P.filter fun p => DATG.Core.DirectedOriginSeparation.IsOriginInDel D P Z p x).card <
            4 * b) ∧
        (∀ cyc : List V, ¬ DATG.Core.DirectedOriginSeparation.IsOneRootCycleInDel D P Z cyc)) ∧
  -- (46) Engine #68 DirectedOriginSeparation: acyclic dual-rule two-path exchange
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V),
      (∀ c : List V, ¬ DATG.Core.CyclePacking.IsDirectedCycle D c) →
      ∀ {x₁ x₂ : V}, x₁ ≠ x₂ → ∀ (E₁ E₂ : Finset V) (N₁ N₂ : V → Finset V),
      (∀ v, v ∉ E₁ → 2 ≤ (N₁ v).card ∧ ∀ u ∈ N₁ v, D.adj v u) →
      (∀ v, v ∉ E₂ → 2 ≤ (N₂ v).card ∧ ∀ u ∈ N₂ v, D.adj v u) →
      ∃ W₁ W₂ : List V,
        (∃ h1 : W₁ ≠ [], W₁.Nodup ∧ DATG.Core.CyclePacking.IsWalk D W₁ ∧
          W₁.head h1 = x₁ ∧ W₁.getLast h1 ∈ E₁ ∧
          W₁.IsChain (fun v u => v ∉ E₁ ∧ u ∈ N₁ v)) ∧
        (∃ h2 : W₂ ≠ [], W₂.Nodup ∧ DATG.Core.CyclePacking.IsWalk D W₂ ∧
          W₂.head h2 = x₂ ∧ W₂.getLast h2 ∈ E₂ ∧
          W₂.IsChain (fun v u => v ∉ E₂ ∧ u ∈ N₂ v)) ∧
        ∀ v : V, v ∈ W₁ → v ∉ W₂) ∧
  -- (47) Engine #68 DirectedOriginSeparation: Bang-Jensen–Wang–Wang out-regular lifts
  (∀ (k d : ℕ), 1 ≤ k → 1 ≤ d →
      (((∀ (n : ℕ), 1 ≤ n → ∀ D : DATG.Core.Coverage.Digraph (Fin n),
          (∀ v, d ≤ DATG.Core.CyclePacking.outDeg D v) →
            DATG.Core.SPaths.HasDisjointDirCycles D k) ↔
        (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : DATG.Core.Coverage.Digraph (Fin n),
          (∀ v, d ≤ DATG.Core.CyclePacking.outDeg D v) →
            DATG.Core.SPaths.HasDisjointDirCycles D k)) ∧
       ((∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : DATG.Core.Coverage.Digraph (Fin n),
          (∀ v, d ≤ DATG.Core.CyclePacking.outDeg D v) →
            DATG.Core.SPaths.HasDisjointDirCycles D k) ↔
        (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : DATG.Core.Coverage.Digraph (Fin n),
          D.IsStronglyConnected → DATG.Core.DirectedOriginSeparation.IsOutRegular D d →
            DATG.Core.SPaths.HasDisjointDirCycles D k))) ∧
      (((∀ (n : ℕ), 1 ≤ n → ∀ D : DATG.Core.Coverage.Digraph (Fin n),
          DATG.Core.DirectedOriginSeparation.IsOriented D →
          (∀ v, d ≤ DATG.Core.CyclePacking.outDeg D v) →
            DATG.Core.SPaths.HasDisjointDirCycles D k) ↔
        (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : DATG.Core.Coverage.Digraph (Fin n),
          DATG.Core.DirectedOriginSeparation.IsOriented D →
          (∀ v, d ≤ DATG.Core.CyclePacking.outDeg D v) →
            DATG.Core.SPaths.HasDisjointDirCycles D k)) ∧
       ((∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : DATG.Core.Coverage.Digraph (Fin n),
          DATG.Core.DirectedOriginSeparation.IsOriented D →
          (∀ v, d ≤ DATG.Core.CyclePacking.outDeg D v) →
            DATG.Core.SPaths.HasDisjointDirCycles D k) ↔
        (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : DATG.Core.Coverage.Digraph (Fin n),
          DATG.Core.DirectedOriginSeparation.IsOriented D →
          D.IsStronglyConnected → DATG.Core.DirectedOriginSeparation.IsOutRegular D d →
            DATG.Core.SPaths.HasDisjointDirCycles D k)))) ∧
  -- (48) Engine #68 DirectedOriginSeparation: concave regularized row-potential harmonic induction
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V) (F : Finset V → ℝ) {T : ℝ}, 0 ≤ T →
      (∀ S : Finset V, S.Nonempty →
        F S ≤ (DATG.Core.DirectedOriginSeparation.minRowSize D S : ℝ)) →
      (∀ S : Finset V, S.Nonempty →
        2 * (DATG.Core.SPaths.dirCyclePackNum (D.induce S) : ℝ) + 2 * T <
          (DATG.Core.DirectedOriginSeparation.minRowSize D S : ℝ) →
        ∃ C : List V, DATG.Core.DirectedConnectivity.IsDirCycle D C ∧
          C.toFinset ⊆ S ∧ (S \ C.toFinset).Nonempty ∧
          F S - F (S \ C.toFinset) ≤
            2 + 4 * T / (DATG.Core.DirectedOriginSeparation.minRowSize D S : ℝ)) →
      ∀ S : Finset V, S.Nonempty →
        F S ≤ 2 * (DATG.Core.SPaths.dirCyclePackNum (D.induce S) : ℝ) +
          2 * T * (1 + DATG.Core.DirectedOriginSeparation.harmonicReal
            (DATG.Core.SPaths.dirCyclePackNum (D.induce S)))) ∧
  -- (49) Engine #69 InCyclePacking: all-N triangle-free arc-dominated average out-degree < 5 ⇒ ν ≥ 3
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D → DATG.Core.SPaths.IsArcDominated D →
      DATG.Core.InCyclePacking.IsTriangleFree D →
      (∀ v : V, 1 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      (∑ v : V, DATG.Core.DirectedConnectivity.outDeg D v) < 5 * Fintype.card V →
      DATG.Core.SPaths.HasDisjointDirCycles D 3) ∧
  -- (50) Engine #69 InCyclePacking: pure-analytic 4-out-regular arc-dominated common-center elimination (τ_Δ ≥ 2)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D → DATG.Core.SPaths.IsArcDominated D →
      (∀ v : V, DATG.Core.DirectedConnectivity.outDeg D v = 4) →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles D 3 →
      ∀ x : V, ¬ DATG.Core.InCyclePacking.HitsAllTriangles D x) ∧
  -- (51) Engine #69 InCyclePacking: 3-strong-connectivity and forbidden K_{3,3}
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D → DATG.Core.SPaths.IsArcDominated D →
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles D 3 →
      DATG.Core.InCyclePacking.IsKStrong D 3 ∧ ¬ DATG.Core.InCyclePacking.HasDirBiclique D 3 3) ∧
  -- (52) Target BT.K3OneException: unconditional McCuaig-free Bermond–Thomassen k = 3 with one degree-4 exception
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      (Finset.univ.filter fun v : V => DATG.Core.DirectedConnectivity.outDeg D v = 4).card ≤ 1 →
      DATG.Targets.BT.HasKDisjointDirCycles D 3) ∧
  -- (53) Target BT.K3OneException: immediate McCuaig-free δ⁺ ≥ 7 universal-predecessor floor (|U(T)| ≥ 2)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 7 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ¬ DATG.Targets.BT.HasKDisjointDirCycles D 4 →
      ∀ {a b c : V}, DATG.Targets.BT.ExactK3.IsTriangle D a b c →
      2 ≤ (DATG.Targets.BT.K3OneException.univPreds D a b c).card) ∧
  -- (54) Target BT.K4InCycleStructure: unconditional 4-strong-connectivity and forbidden K_{4,4} for triangle-free MinCEK4
  (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      DATG.Core.InCyclePacking.IsTriangleFree H →
      DATG.Core.InCyclePacking.IsKStrong H 4 ∧ ¬ DATG.Core.InCyclePacking.HasDirBiclique H 4 4)

/-- Proof of **Bundle 20 (`DATG` v6.0 Sovereign Core Engines #59–#69 & BT `k = 3`/`k = 4` Closures)**. -/
theorem datg_bundle_v60_modular_engines_and_frontier :
    V60ModularEnginesAndFrontierSpec.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_⟩
  · intro Ω _ _ μ m F X B V u hB hV hu hAd hZ hBdd hVb
    exact DATG.Core.AbsorbingNibble.freedman_martingale_tail μ F X hB hV hu hAd hZ hBdd hVb
  · intro m α _ ν f b B u hB hb hu hdiff
    exact DATG.Core.AbsorbingNibble.mcdiarmid_bounded_differences ν f hB hb hu hdiff
  · intro r ε hε
    exact DATG.Core.AbsorbingNibble.vector_score_rodl_nibble_asymptotic r hε
  · intro α _ Q R l hQR hrq hlq hv12
    exact DATG.Core.AbsorbingNibble.exists_montgomery_deletion_resilient_absorber
      Q R l hQR hrq hlq hv12
  · intro V E _ _ _ _ G hV k
    exact DATG.Core.SpanningTreeFlows.nash_williams_tutte_tree_packing_iff G hV k
  · intro V E _ _ _ _ G hV h4
    exact DATG.Core.SpanningTreeFlows.four_edge_connected_two_spanning_trees G hV h4
  · intro V E _ _ _ _ G A₁ A₂ hA₁ hA₂ hdisj f Tstar hT
    exact DATG.Core.SpanningTreeFlows.exists_bounded_away_from_zero_flow_of_two_spanning_trees
      G hA₁ hA₂ hdisj f Tstar hT
  · intro m'
    exact DATG.Core.SpanningTreeFlows.exists_permutation_cut_expander_24_port m'
  · intro V _ _ T d a hd ha
    exact DATG.Core.SpanningTreeFlows.rooted_tree_heavy_closure_stratification T hd ha
  · intro K _ W E ι _ _ _ _ _ _ v S
    exact DATG.Core.SymplecticTwoRelation.rado_linear_transversal_iff K v S
  · exact DATG.Core.SymplecticTwoRelation.twoRelationIneq_proved
  · intro V _ _ _ D hD w hw
    exact DATG.Core.SymplecticTwoRelation.exists_real_weighted_secondOutN_ge_inN_uncond hD hw
  · intro Y _ _ _ T hT w hw
    exact DATG.Core.SymplecticTwoRelation.exists_respectsCuts_uncond hT hw
  · intro Y X _ _ _ _ _ D T hS w hw
    exact DATG.Core.SymplecticTwoRelation.split_exists_dom_uncond hS hw
  · intro V E _ _ _ _ G hbr
    exact DATG.Core.NowhereZeroFlows.bridgeless_has_nz_six_flow G hbr
  · intro V E _ _ _ _ G h4
    exact DATG.Core.NowhereZeroFlows.four_edge_connected_has_nz_four_flow G h4
  · intro V A _ _ _ _ D l u hlu
    exact DATG.Core.NowhereZeroFlows.hoffman_circulation_iff D l u hlu
  · intro V A _ _ _ _ D hD
    exact DATG.Core.NowhereZeroFlows.universal_cut_transversal_packing_ceil_sixth D hD
  · intro V A _ _ _ _ D hD h4
    exact DATG.Core.NowhereZeroFlows.four_edge_connected_cut_transversal_packing_ceil_fourth D hD h4
  · intro τ
    exact DATG.Core.NowhereZeroFlows.clr_nowhere_zero_tau_sco_equiv τ
  · intro V _ _ D hO hΔ
    exact DATG.Core.BoundedDegreeFasd.fasd_maxDeg4_girth3 D hO hΔ
  · intro V _ _ D k hk h w
    exact DATG.Core.BoundedDegreeFasd.exists_fas_weight_le_div_of_fasd hk h w
  · intro V _ _ D l hc k hlt
    exact DATG.Core.BoundedDegreeFasd.not_hasFASDecomposition_of_short_cycle hc hlt
  · intro α _ X F hF
    exact DATG.Core.SpreadThresholds.kahn_kalai_threshold_theorem hF
  · intro α _ X F hF q hq hle
    exact DATG.Core.SpreadThresholds.fknp_prop_1_5_of_qFrac_le hF hq hle
  · intro α _ X ν κ p δ ℓ hsp hbd hκ hℓ hδ0 hδ1 hp1 hp
    exact DATG.Core.SpreadThresholds.mnsz_spread_lemma hsp hbd hκ hℓ hδ0 hδ1 hp1 hp
  · intro α _ F p k hp hk hsp hcard
    exact DATG.Core.SpreadThresholds.bcw_spread_disjoint_sets hp hk hsp hcard
  · intro α _ F p k hunif hsize
    exact DATG.Core.SpreadThresholds.improved_sunflower_lemma hunif hsize
  · intro A B E _ _ _ _ _ _ H t ht hdeg hsize
    exact DATG.Core.HypergraphTransversals.haxell_matchable_of_conflict_degree H ht hdeg hsize
  · intro V I _ _ _ _ G part Δ hΔ hdeg hsize
    exact DATG.Core.HypergraphTransversals.haxell_two_delta_independent_transversal
      G part hΔ hdeg hsize
  · intro V C _ _ _ G L d hd hlist hcdeg
    exact DATG.Core.HypergraphTransversals.listColoring_of_local_color_degree G L hd hlist hcdeg
  · exact DATG.Core.HypergraphTransversals.haxell_2delta_sub_one_fails
  · intro V _ X k H π ε hX hk hπ0 hπ1 hε hε_lb hπ_lb hH
    exact DATG.Core.HypergraphContainers.bdtt_print_container_theorem
      hX hk hπ0 hπ1 hε hε_lb hπ_lb hH
  · intro V _ X k H τ ε hX hk hτ0 hτ1 hε hε_lb hτ_lb hH
    exact DATG.Core.HypergraphContainers.hypergraph_container_theorem
      hX hk hτ0 hτ1 hε hε_lb hτ_lb hH
  · intro V _ X H π ε hX hπ0 hπ1 hε hε_lb hπ_lb hH_unif hΔ1 hH_lb
    exact DATG.Core.HypergraphContainers.bdtt_graph_container_theorem
      hX hπ0 hπ1 hε hε_lb hπ_lb hH_unif hΔ1 hH_lb
  · intro V _ X G M s_step α₀ δ δ₀ ε₀ E hX hM2 hs hδ₀0 hδ₀1 hε₀ hΔ1 hΔ2
      hδ_sc hε₀_lb hπ₀_lb hε₀_ub hE_lb hsh hsp hM_le
    exact DATG.Core.HypergraphContainers.card_triangleFree_subsets_le
      hX hM2 hs hδ₀0 hδ₀1 hε₀ hΔ1 hΔ2 hδ_sc hε₀_lb hπ₀_lb hε₀_ub hE_lb hsh hsp hM_le
  · intro V _ _ G t ht c hc
    exact DATG.Core.LasserreHierarchy.lasserre_strong_sos_duality G ht hc
  · intro V _ _ G
    exact DATG.Core.LasserreHierarchy.lasserreIndepOpt_one_eq_lovaszTheta G
  · intro V _ _ G
    exact DATG.Core.LasserreHierarchy.lasserreNNIndepOpt_one_eq_schrijverTheta G
  · exact DATG.Core.LasserreHierarchy.lasserre_C5_strict_level2_separation
  · intro G X _ _ _ _ ρ hρ F hF C hCsym hC M hM_psd hM_F
    exact DATG.Core.LasserreHierarchy.invariant_sdp_reduction hρ hF hCsym hC hM_psd hM_F
  · intro K _ _ _ M theory target gamma blocks hcert V _ G hG hMn
    exact DATG.Core.LasserreHierarchy.flagSOS_of_invariant_block_psd
      theory target gamma blocks hcert G hG hMn
  · intro V _ _ D v B hvB ℓ hsep
    exact DATG.Core.DirectedOriginSeparation.directed_menger_fan D v B hvB ℓ hsep
  · intro V _ _ D P Y E hPY hE a b R hrel hdeg hext
    exact DATG.Core.DirectedOriginSeparation.menger_degree_bounded_linkage
      D P Y E hPY hE a b R hrel hdeg hext
  · intro V _ _ D P a c b hb L hL1 hLn hno hdeg hmiss
    exact DATG.Core.DirectedOriginSeparation.origin_separation_lemma
      D P a c b hb L hL1 hLn hno hdeg hmiss
  · intro V _ _ D hacyc x₁ x₂ hxne E₁ E₂ N₁ N₂ hN₁ hN₂
    exact DATG.Core.DirectedOriginSeparation.acyclic_dual_rule_two_paths
      D hacyc hxne E₁ E₂ N₁ N₂ hN₁ hN₂
  · intro k d hk hd
    exact ⟨DATG.Core.DirectedOriginSeparation.out_regular_lift_equiv k d hk hd,
      DATG.Core.DirectedOriginSeparation.out_regular_lift_oriented_equiv k d hk hd⟩
  · intro V _ _ _ D F T hT hupper hstep
    exact DATG.Core.DirectedOriginSeparation.row_potential_harmonic_induction
      D F hT hupper hstep
  · intro V _ _ _ D hori hdom htf hdeg hsum
    exact DATG.Core.InCyclePacking.three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card
      hori hdom htf hdeg hsum
  · intro V _ _ _ D hori hdom hreg hnu x
    exact DATG.Core.InCyclePacking.no_triangle_hitting_vertex_of_four_outRegular_arcDominated
      hori hdom hreg hnu x
  · intro V _ _ _ D hori hdom hdeg hnu
    exact ⟨DATG.Core.InCyclePacking.arcDominated_degFour_nu_le_two_three_strong hori hdom hdeg hnu,
      DATG.Core.InCyclePacking.arcDominated_degFour_nu_le_two_no_K33 hori hdom hdeg hnu⟩
  · intro V _ _ _ D hdeg hexc
    exact DATG.Targets.BT.K3OneException.bermond_thomassen_k3_one_exception D hdeg hexc
  · intro V _ _ D hdeg hno4 a b c htri
    exact DATG.Targets.BT.K3OneException.univPreds_triangle_ge_two_of_minOutDeg_seven_no_four
      D hdeg hno4 htri
  · intro N H hCE htf
    exact ⟨DATG.Targets.BT.K4InCycleStructure.minCEK4_triangleFree_four_strong hCE htf,
      DATG.Targets.BT.K4InCycleStructure.minCEK4_triangleFree_no_K44 hCE htf⟩

/-- **DATG v6.0 Modular Master Showcase**: unified conjunction of `datg_v50_modular_showcase`
with Bundle 20 (`584` flagship theorems across `20` named domain bundles, all `69` Sovereign Core
engines, and all `7` Target pillars). -/
theorem datg_v60_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} ∧
    NibbleTournamentAsymFivePlanarSpec.{u, v} ∧
    DischargingFrontierBTAndRoundingSpec.{u, v} ∧
    V41ModularEnginesAndFrontierSpec.{u, v} ∧
    V50ClosingEnginesAndFrontierSpec.{u, v} ∧
    V60ModularEnginesAndFrontierSpec.{u} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction,
   datg_bundle_nibble_tournament_asymfive_planar,
   datg_bundle_discharging_frontier_bt_and_rounding,
   datg_bundle_v41_modular_engines_and_frontier,
   datg_bundle_v50_closing_engines_and_frontier,
   datg_bundle_v60_modular_engines_and_frontier⟩

/-- **Bundle 21 (`v6.1` Pure-Analytic Intercyclic, `4`-Reg Arc-Dom, & BT `k = 4` Siege):**
15 unconditional, 100% McCuaig-free headline theorems spanning Core Engines `#70`–`#71`
(`FourRegArcDom`, `IntercyclicClassification`) and BT `k = 4` structural breakthroughs
(`K4FourExceptions`, `K4TriangleExchange`, `K4TriangleFreeMiracle`). -/
abbrev V61PureAnalyticBTAndFourRegSpec : Prop :=
  -- (1) Engine #70 FourRegArcDom: all-N 4-out-regular arc-dominated ν ≥ 3
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D →
      DATG.Core.SPaths.IsArcDominated D →
      (∀ v : V, DATG.Core.DirectedConnectivity.outDeg D v = 4) →
      DATG.Core.SPaths.HasDisjointDirCycles D 3) ∧
  -- (2) Engine #70 FourRegArcDom: mixed-degree Hall assignment extension
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D →
      DATG.Core.SPaths.IsArcDominated D →
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      (∀ S : Finset V, S ⊆ Finset.univ.filter
        (fun v : V => 4 < DATG.Core.DirectedConnectivity.outDeg D v) →
        ((DATG.Core.DirectedConnectivity.arcFinset D).filter fun e : V × V =>
          DATG.Core.SPaths.inNeighbors D e.1 ∩
            DATG.Core.SPaths.inNeighbors D e.2 ⊆ S).card ≤ 2 * S.card) →
      DATG.Core.SPaths.HasDisjointDirCycles D 3) ∧
  -- (3) Engine #70 FourRegArcDom: 4-reg cyclic triangle-free I(v) without arc-domination hypothesis
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D →
      (∀ v : V, DATG.Core.DirectedConnectivity.outDeg D v = 4) →
      (∀ v : V, DATG.Core.InCyclePacking.HasInCycle D v) →
      (∀ v : V, DATG.Core.InCyclePacking.IsTriangleFree
        (D.induce (DATG.Core.SPaths.inNeighbors D v))) →
      DATG.Core.SPaths.HasDisjointDirCycles D 3) ∧
  -- (4) Engine #71 IntercyclicClassification: pure-analytic digon-tolerant k = 2 in-cycle packing
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 2 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Core.IntercyclicClassification.PureInCycleAtDeg D 2 →
      DATG.Core.SPaths.HasDisjointDirCycles D 2) ∧
  -- (5) Engine #71 IntercyclicClassification: flagship oriented k = 2 in-cycle packing
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      DATG.Core.SPaths.IsOriented D →
      (∀ v : V, 2 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Core.InCyclePacking.InCycleAtDeg D 2 →
      DATG.Core.SPaths.HasDisjointDirCycles D 2) ∧
  -- (6) Engine #71 IntercyclicClassification: zero-digon equivalence for pure-in-cycle δ⁺ ≥ 4, ν ≤ 2
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V},
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Core.IntercyclicClassification.PureInCycleAtDeg D 4 →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles D 3 →
      DATG.Core.SPaths.IsOriented D) ∧
  -- (7) Engine #71 IntercyclicClassification: universal 2-deletion stability at δ⁺ ≥ 4
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D →
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      DATG.Core.InCyclePacking.InCycleAtDeg D 4 →
      ∀ {A : Finset V}, A.card ≤ 2 →
      DATG.Core.SPaths.HasDisjointDirCycles (D.induce (Finset.univ \ A)) 2) ∧
  -- (8) Engine #71 IntercyclicClassification: pure-analytic zero-search e = 2 three-cycle packing
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      (Finset.univ.filter fun v : V => DATG.Core.DirectedConnectivity.outDeg D v = 4).card ≤ 2 →
      DATG.Core.SPaths.HasDisjointDirCycles D 3) ∧
  -- (9) Target BT/K4FourExceptions: exact sharp e_gen = e_ori = 4 theorem & oriented Fin 30 sharpness
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      (Finset.univ.filter fun v : V => DATG.Core.DirectedConnectivity.outDeg D v = 4).card ≤ 4 →
      DATG.Targets.BT.HasKDisjointDirCycles D 3) ∧
    (DATG.Core.SPaths.IsOriented DATG.Targets.BT.K4FourExceptions.sharpOriented30 ∧
      (∀ v : Fin 30, 4 ≤ DATG.Core.DirectedConnectivity.outDeg
        DATG.Targets.BT.K4FourExceptions.sharpOriented30 v) ∧
      (Finset.univ.filter fun v : Fin 30 =>
        DATG.Core.DirectedConnectivity.outDeg
          DATG.Targets.BT.K4FourExceptions.sharpOriented30 v = 4).card = 5 ∧
      ¬ DATG.Targets.BT.HasKDisjointDirCycles
          DATG.Targets.BT.K4FourExceptions.sharpOriented30 3 ∧
      DATG.Targets.BT.vcycNum DATG.Targets.BT.K4FourExceptions.sharpOriented30 = 2)) ∧
  -- (10) Target BT/K4FourExceptions: |U(T)| ≥ 5 on every directed triangle (δ⁺ ≥ 7, ν ≤ 3)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 7 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ¬ DATG.Targets.BT.HasKDisjointDirCycles D 4 →
      ∀ {a b c : V}, DATG.Core.InCyclePacking.IsDirTriangle D a b c →
      5 ≤ (DATG.Core.InCyclePacking.univPreds D {a, b, c}).card) ∧
  -- (11) Target BT/K4FourExceptions: Formula (3) & Two-Cycle Test (4)
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V),
      (∀ v : V, 7 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ¬ DATG.Targets.BT.HasKDisjointDirCycles D 4 →
      ∀ {A : List V}, DATG.Core.SPaths.IsInducedDirCycle D A →
      (∃ z : V, z ∉ A ∧ 4 ≤ (A.toFinset.filter fun a => D.adj z a).card) ∨
      5 ≤ (Finset.univ.filter fun z : V =>
        z ∉ A ∧ (A.toFinset.filter fun a => D.adj z a).card = 3).card) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (D : DATG.Core.Coverage.Digraph V),
      DATG.Core.SPaths.IsOriented D →
      DATG.Core.SPaths.IsArcDominated D →
      (∀ v : V, 7 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ¬ DATG.Targets.BT.HasKDisjointDirCycles D 4 →
      ∀ {A B : List V},
      DATG.Core.DirectedConnectivity.IsDirCycle D A →
      DATG.Core.DirectedConnectivity.IsDirCycle D B →
      (∀ v, v ∈ A → v ∉ B) →
      (Finset.univ \ (A.toFinset ∪ B.toFinset)).Nonempty →
      ∃ z : V, z ∉ (A.toFinset ∪ B.toFinset) ∧
        (6 ≤ ((A.toFinset ∪ B.toFinset).filter fun p => D.adj z p).card ∨
         (((A.toFinset ∪ B.toFinset).filter fun p => D.adj z p).card = 5 ∧
          ∃ p ∈ (A.toFinset ∪ B.toFinset), D.adj p z)))) ∧
  -- (12) Target BT/K4TriangleExchange: no K_{4,4} on Y & double-dominator cap-3
  ((∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      ∀ {U V : Finset (Fin N)},
      (∀ u ∈ U, DATG.Targets.BT.K4InCycleStructure.OnTriangle H u) →
      4 ≤ U.card → 4 ≤ V.card → (∀ u ∈ U, ∀ v ∈ V, H.adj u v) → False) ∧
    (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Fin N},
      DATG.Core.InCyclePacking.IsDirTriangle H a₁ b₁ c₁ →
      DATG.Core.InCyclePacking.IsDirTriangle H a₂ b₂ c₂ →
      Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂} →
      (∀ z ∈ DATG.Core.InCyclePacking.univPreds H {a₁, b₁, c₁} ∩
          DATG.Core.InCyclePacking.univPreds H {a₂, b₂, c₂},
        DATG.Targets.BT.K4InCycleStructure.OnTriangle H z) ∧
      (DATG.Core.InCyclePacking.univPreds H {a₁, b₁, c₁} ∩
        DATG.Core.InCyclePacking.univPreds H {a₂, b₂, c₂}).card ≤ 3)) ∧
  -- (13) Target BT/K4TriangleExchange: complete all-N ν_Δ = 3 exchange termination to (3,3,1)-only sinks
  (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      ∀ {s₀ : DATG.Targets.BT.K4TriangleExchange.LabTriTriple N},
      DATG.Targets.BT.K4TriangleExchange.IsLabDisjTriple H s₀ →
      ∃ s : DATG.Targets.BT.K4TriangleExchange.LabTriTriple N,
        Relation.ReflTransGen (DATG.Targets.BT.K4TriangleExchange.Swap322 H) s₀ s ∧
        DATG.Targets.BT.K4TriangleExchange.IsLabDisjTriple H s ∧
        (Finset.univ \ DATG.Targets.BT.K4TriangleExchange.tripleVerts s).Nonempty ∧
        ∀ v : Fin N, v ∉ DATG.Targets.BT.K4TriangleExchange.tripleVerts s →
          (∀ u : Fin N, u ∉ DATG.Targets.BT.K4TriangleExchange.tripleVerts s → ¬ H.adj v u) →
          DATG.Targets.BT.K4TriangleExchange.IsSink331 H s v) ∧
  -- (14) Target BT/K4TriangleFreeMiracle: 3-vertex DAG magic contraction lemma
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
      {H : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented H →
      DATG.Core.InCyclePacking.IsTriangleFree H →
      ∀ {z : V}, DATG.Core.DirectedConnectivity.outDeg H z = 3 →
      DATG.Core.InCyclePacking.HasInCycle H z →
      ∃ v : V, H.adj z v ∧
        let H' := DATG.Core.SPaths.contractArcOutPruned H z v
        DATG.Core.SPaths.IsOriented H' ∧
        (∀ k : ℕ, DATG.Core.SPaths.HasDisjointDirCycles H' k →
          DATG.Core.SPaths.HasDisjointDirCycles H k) ∧
        (∀ q : {w : V // w ≠ z}, DATG.Core.InCyclePacking.HasInCycle H q.1 →
          DATG.Core.InCyclePacking.HasInCycle H' q) ∧
        (∀ p : {w : V // w ≠ z},
          DATG.Core.DirectedConnectivity.outDeg H' p =
            DATG.Core.DirectedConnectivity.outDeg H p.1 -
              if H.adj p.1 z ∧ H.adj p.1 v then 1 else 0)) ∧
  -- (15) Target BT/K4TriangleFreeMiracle: girth-6 all-acyclic unique spanning arborescence
  (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe H 6 →
      (∀ x : Fin N, DATG.Core.InCyclePacking.AcyclicOn H
        (DATG.Core.SPaths.outNeighbors H x)) →
      ∃ (f : Fin N → Fin N) (C : Fin N → List (Fin N)),
        (∀ y : Fin N, DATG.Core.SPaths.IsInducedDirCycle H (C y) ∧
          (C y).length = 6 ∧ ∀ u ∈ C y, H.adj u y) ∧
        (∀ x : Fin N,
          f x ∈ DATG.Core.SPaths.outNeighbors H x ∧
          (∀ w ∈ DATG.Core.SPaths.outNeighbors H x, ¬ H.adj w (f x)) ∧
          (∀ s ∈ DATG.Core.SPaths.outNeighbors H x,
            (∀ w ∈ DATG.Core.SPaths.outNeighbors H x, ¬ H.adj w s) → s = f x) ∧
          ∀ y ∈ DATG.Core.SPaths.outNeighbors H x, x ∈ C y ↔ y ≠ f x) ∧
        (∀ x y : Fin N, H.adj x y → y ≠ f x →
          ∃ p₀ ∈ C y,
            DATG.Core.SPaths.inNeighbors H x ∩
              DATG.Core.SPaths.inNeighbors H y = {p₀}) ∧
        (∀ z : Fin N,
          ∃ hfz : f z ∈ DATG.Core.SPaths.outNeighbors H z,
            let Tz := DATG.Targets.BT.K4TriangleFreeMiracle.selectedSubdigraph H f z
            DATG.Targets.BT.K4TriangleFreeMiracle.IsSpanningArborescence Tz ⟨f z, hfz⟩ ∧
            (DATG.Core.DirectedConnectivity.arcFinset Tz).card = 6 ∧
            Disjoint (DATG.Core.SPaths.outNeighbors H z)
              (DATG.Core.SPaths.inNeighbors H (f z)) ∧
            DATG.Core.SPaths.inNeighbors H z ∩
              DATG.Core.SPaths.inNeighbors H (f z) ⊆ (C (f z)).toFinset ∧
            1 ≤ (DATG.Core.SPaths.inNeighbors H z ∩
              DATG.Core.SPaths.inNeighbors H (f z)).card ∧
            (DATG.Core.SPaths.inNeighbors H z ∩
              DATG.Core.SPaths.inNeighbors H (f z)).card ≤ 6))

theorem datg_bundle_v61_pure_analytic_bt_and_four_reg :
    V61PureAnalyticBTAndFourRegSpec.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ _ D hori hdom hreg
    exact DATG.Core.FourRegArcDom.three_disjoint_cycles_of_four_outRegular_arcDominated hori hdom hreg
  · intro V _ _ _ D hori hdom hdeg hhall
    exact DATG.Core.FourRegArcDom.three_disjoint_cycles_of_arcDominated_hall_highs
      hori hdom hdeg hhall
  · intro V _ _ _ D hori hreg hinc hnotri
    exact DATG.Core.FourRegArcDom.three_disjoint_cycles_of_four_outRegular_inCycle_no_inTriangle
      hori hreg hinc hnotri
  · intro V _ _ _ D hdeg hpure
    exact DATG.Core.IntercyclicClassification.two_disjoint_cycles_of_pureInCycle_minOutDeg_two
      D hdeg hpure
  · intro V _ _ _ D hori hdeg hinc
    exact DATG.Core.IntercyclicClassification.two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle
      D hori hdeg hinc
  · intro V _ _ _ D hdeg hpure hnu
    exact DATG.Core.IntercyclicClassification.isOriented_of_minOutDeg_four_pureInCycle_nu_le_two
      hdeg hpure hnu
  · intro V _ _ _ D hori hdeg hinc A hA
    exact DATG.Core.IntercyclicClassification.hasDisjointDirCycles_two_after_delete_two_of_inCycle_degFour
      hori hdeg hinc hA
  · intro V _ _ _ D hdeg hexc
    exact DATG.Core.IntercyclicClassification.three_disjoint_cycles_of_minOutDeg_four_at_most_two_exceptions
      D hdeg hexc
  · exact ⟨fun D hdeg hexc =>
        DATG.Targets.BT.K4FourExceptions.bermond_thomassen_k3_four_exceptions D hdeg hexc,
      DATG.Targets.BT.K4FourExceptions.oriented_30_five_exceptions_no_three⟩
  · intro V _ _ _ D hdeg hno4 a b c htri
    exact DATG.Targets.BT.K4FourExceptions.univPreds_triangle_ge_five_of_minOutDeg_seven_no_four
      D hdeg hno4 htri
  · constructor
    · intro V _ _ _ D hdeg hno4 A hA
      exact DATG.Targets.BT.K4FourExceptions.induced_cycle_four_hit_or_five_three_hitters
        D hdeg hno4 hA
    · intro V _ _ D hori hdom hdeg hno4 A B hA hB hAB hWne
      exact DATG.Targets.BT.K4FourExceptions.two_cycle_inCycle_test
        D hori hdom hdeg hno4 hA hB hAB hWne
  · constructor
    · intro N H hCE U V hUY hU4 hV4 hUV
      exact DATG.Targets.BT.K4TriangleExchange.minCEK4_no_K44_on_Y hCE hUY hU4 hV4 hUV
    · intro N H hCE a₁ b₁ c₁ a₂ b₂ c₂ ht₁ ht₂ hdisj
      exact DATG.Targets.BT.K4TriangleExchange.minCEK4_double_dominator_in_Y_and_card_le_three
        hCE ht₁ ht₂ hdisj
  · intro N H hCE s₀ hs₀
    exact DATG.Targets.BT.K4TriangleExchange.minCEK4_nuTriThree_reaches_331_only_sink_triple
      hCE hs₀
  · intro V _ _ H hori htf z hout3 hincyc
    exact DATG.Targets.BT.K4TriangleFreeMiracle.exists_magic_contraction_of_triangleFree_outDeg_three
      hori htf hout3 hincyc
  · intro N H hCE hg6 hacyc
    exact DATG.Targets.BT.K4TriangleFreeMiracle.minCEK4_girth6_all_acyclic_unique_spanning_arborescence
      hCE hg6 hacyc

/-- **DATG v6.1 Modular Master Showcase**: unified conjunction of `datg_v60_modular_showcase`
with Bundle 21 (`599` flagship theorems across `21` named domain bundles, all `71` Sovereign Core
engines, and all `7` Target pillars). -/
theorem datg_v61_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} ∧
    NibbleTournamentAsymFivePlanarSpec.{u, v} ∧
    DischargingFrontierBTAndRoundingSpec.{u, v} ∧
    V41ModularEnginesAndFrontierSpec.{u, v} ∧
    V50ClosingEnginesAndFrontierSpec.{u, v} ∧
    V60ModularEnginesAndFrontierSpec.{u} ∧
    V61PureAnalyticBTAndFourRegSpec.{u} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction,
   datg_bundle_nibble_tournament_asymfive_planar,
   datg_bundle_discharging_frontier_bt_and_rounding,
   datg_bundle_v41_modular_engines_and_frontier,
   datg_bundle_v50_closing_engines_and_frontier,
   datg_bundle_v60_modular_engines_and_frontier,
   datg_bundle_v61_pure_analytic_bt_and_four_reg⟩

/-- **Bundle 22 (`v6.2` Core Stew Engines `#72`–`#82` & Cross-Target Closures):**
30 headline kernel-verified theorems spanning all 11 new Sovereign Core Engines `#72`–`#82`
(`DirectedTransversals`, `LasserreConditioning`, `MultidigraphFasd`, `DigonComplementDuality`,
`OrientedPackingDrops`, `RelationTransversals`, `SymplecticChannels`, `DistanceChannel`,
`FeedbackEntrances`, `EndpointAssignment` + `ArcDomRepair`, `SelectedCycleRotation`) and all 5 new
Target modules (`NL/DirectedReedDichoosability`, `Tuza/ConeALevelTwoSeparation`,
`Woodall/FaceSimpleDegFour`, `CH/DistanceChannelCriterion`, `BT/K4Rotation`). -/
abbrev V62CoreStewEnginesAndClosuresSpec : Prop :=
  -- (1) Engine #72 DirectedTransversals: degree-sum directed Haxell theorem
  (∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
      (D : DATG.Core.HoleRotation.Digraph V) (part : V → I),
      (∀ (A₀ : Finset I), A₀.Nonempty →
        ∀ (M X : Finset V), M.card + 1 = A₀.card → X.card + 1 ≤ A₀.card →
          (∀ x ∈ X, ∃ u ∈ M, D.adj x u) → (∀ u ∈ M, ∃ x ∈ X, D.adj x u) →
          (∑ u ∈ M, D.inDeg u) + (∑ x ∈ X, D.outDeg x) <
            ∑ i ∈ A₀, (DATG.Core.HypergraphTransversals.partBlock part i).card) →
      DATG.Core.DirectedTransversals.HasAcyclicTransversal D part) ∧
  -- (2) Engine #72 DirectedTransversals: Half-Haxell with 1 singleton block
  (∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
      (D : DATG.Core.HoleRotation.Digraph V) (part : V → I) (dPlus dMinus : ℕ),
      (∀ v : V, D.outDeg v ≤ dPlus) → (∀ v : V, D.inDeg v ≤ dMinus) →
      ∀ (i₀ : I), 1 ≤ (DATG.Core.HypergraphTransversals.partBlock part i₀).card →
      (∀ i : I, i ≠ i₀ →
        max 1 (dPlus + dMinus) ≤ (DATG.Core.HypergraphTransversals.partBlock part i).card) →
      DATG.Core.DirectedTransversals.HasAcyclicTransversal D part) ∧
  -- (3) Engine #72 DirectedTransversals: t pairwise disjoint acyclic transversals
  (∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
      (D : DATG.Core.HoleRotation.Digraph V) (part : V → I) (dPlus dMinus t : ℕ),
      (∀ v : V, D.outDeg v ≤ dPlus) → (∀ v : V, D.inDeg v ≤ dMinus) →
      ∀ (i₀ : I), t ≤ (DATG.Core.HypergraphTransversals.partBlock part i₀).card →
      (∀ i : I, i ≠ i₀ →
        max 1 (dPlus + dMinus) + t - 1 ≤
          (DATG.Core.HypergraphTransversals.partBlock part i).card) →
      ∃ Ts : Fin t → Finset V,
        (∀ k : Fin t, DATG.Core.DirectedTransversals.IsAcyclicTransversal D part (Ts k)) ∧
        (∀ k₁ k₂ : Fin t, k₁ ≠ k₂ → Disjoint (Ts k₁) (Ts k₂))) ∧
  -- (4) Target NL/DirectedReedDichoosability: unbounded-Δ local-color-degree list dichoosability
  (∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [DecidableEq C]
      (D : DATG.Core.HoleRotation.Digraph V) (L : V → Finset C) (dPlus dMinus : ℕ) (v₀ : V),
      1 ≤ (L v₀).card →
      (∀ v : V, v ≠ v₀ → max 1 (dPlus + dMinus) ≤ (L v).card) →
      (∀ v : V, ∀ c ∈ L v, (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus) →
      (∀ v : V, ∀ c ∈ L v, (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus) →
      DATG.Core.ListColoring.HasAcyclicListColoring D L) ∧
  -- (5) Target NL/DirectedReedDichoosability: 36-vertex sharpness & 3^m-regular tower sandwich
  ((Fintype.card (DATG.Core.DirectedTransversals.TowerVertex 1) = 36 ∧
    Fintype.card (DATG.Core.DirectedTransversals.TowerBlock 1) = 9 ∧
    (DATG.Core.DirectedTransversals.towerDigraph 1).IsOriented ∧
    (∀ v : DATG.Core.DirectedTransversals.TowerVertex 1,
      (DATG.Core.DirectedTransversals.towerDigraph 1).outDeg v = 3 ∧
      (DATG.Core.DirectedTransversals.towerDigraph 1).inDeg v = 3) ∧
    (∀ i : DATG.Core.DirectedTransversals.TowerBlock 1,
      (DATG.Core.HypergraphTransversals.partBlock
        (Prod.fst : DATG.Core.DirectedTransversals.TowerVertex 1 →
          DATG.Core.DirectedTransversals.TowerBlock 1) i).card = 4) ∧
    ¬ DATG.Core.DirectedTransversals.HasAcyclicTransversal
        (DATG.Core.DirectedTransversals.towerDigraph 1) Prod.fst) ∧
    ∀ m : ℕ,
      (∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (_ : DecidableEq V) (_ : DecidableEq I)
        (D : DATG.Core.HoleRotation.Digraph V) (part : V → I),
        Fintype.card I = 3 ^ (m + 1) ∧
        D.IsOriented ∧
        (∀ v : V, D.outDeg v = 3 ^ m ∧ D.inDeg v = 3 ^ m) ∧
        (∀ i : I, (DATG.Core.HypergraphTransversals.partBlock part i).card =
          (3 ^ (m + 1) - 1) / 2) ∧
        ¬ DATG.Core.DirectedTransversals.HasAcyclicTransversal D part) ∧
      (((3 ^ (m + 1) - 1) / 2 : ℕ) : ℝ) =
        (3 / 4 : ℝ) * (((3 ^ m + 3 ^ m : ℕ) : ℝ)) - 1 / 2) ∧
  -- (6) Engine #73 LasserreConditioning: universal neighborhood conditioning (las_t & las_t⁺)
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) {t : ℕ}, 2 ≤ t →
      DATG.Core.LasserreHierarchy.lasserreIndepOpt G t ≤
        1 + Finset.univ.sup' Finset.univ_nonempty
          (fun v : V => DATG.Core.LasserreHierarchy.lasserreIndepOpt
            (G.induce (DATG.Core.LasserreConditioning.nonClosedNbr G v)) (t - 1)) ∧
      DATG.Core.LasserreHierarchy.lasserreNNIndepOpt G t ≤
        1 + Finset.univ.sup' Finset.univ_nonempty
          (fun v : V => DATG.Core.LasserreHierarchy.lasserreNNIndepOpt
            (G.induce (DATG.Core.LasserreConditioning.nonClosedNbr G v)) (t - 1))) ∧
  -- (7) Engine #73 LasserreConditioning: exact all-odd-cycle C_{2k+1} level-2 collapse & separation
  (∀ k : ℕ, 2 ≤ k →
      (DATG.Core.IndependentSets.indepNum (DATG.Core.LasserreConditioning.oddCycleGraph k) : ℝ) =
        (k : ℝ) ∧
      DATG.Core.LasserreHierarchy.lasserreNNIndepOpt
        (DATG.Core.LasserreConditioning.oddCycleGraph k) 2 = (k : ℝ) ∧
      DATG.Core.LasserreHierarchy.lasserreIndepOpt
        (DATG.Core.LasserreConditioning.oddCycleGraph k) 2 = (k : ℝ) ∧
      DATG.Core.LasserreHierarchy.lasserreIndepOpt
        (DATG.Core.LasserreConditioning.oddCycleGraph k) 2 <
        DATG.Core.LovaszTheta.lovaszTheta (DATG.Core.LasserreConditioning.oddCycleGraph k) ∧
      DATG.Core.LovaszTheta.lovaszTheta (DATG.Core.LasserreConditioning.oddCycleGraph k) =
        DATG.Core.LasserreHierarchy.lasserreIndepOpt
          (DATG.Core.LasserreConditioning.oddCycleGraph k) 1) ∧
  -- (8) Engine #73 LasserreConditioning: almost-bipartite odd line-graph level-t bound & K₅ sharpness
  ((∀ {t : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {k : ℕ},
      Fintype.card V = 2 * k + 1 →
      DATG.Core.LasserreConditioning.IsAlmostBipartite H → 1 ≤ t → t ≤ k →
      DATG.Core.LasserreHierarchy.lasserreIndepOpt
        (DATG.Core.LasserreConditioning.lineGraph H) t ≤
        (k : ℝ) + 1 / 2 - 1 / (2 * ((2 * k + 3 - 2 * t : ℕ) : ℝ))) ∧
    (DATG.Core.LovaszTheta.schrijverTheta
        (DATG.Core.LasserreConditioning.lineGraph (⊤ : SimpleGraph (Fin 5))) = 5 / 2 ∧
      DATG.Core.LovaszTheta.lovaszTheta
        (DATG.Core.LasserreConditioning.lineGraph (⊤ : SimpleGraph (Fin 5))) = 5 / 2 ∧
      (2 : ℝ) + 1 / 2 - 1 / (2 * ((2 * 2 + 3 - 2 * 1 : ℕ) : ℝ)) <
        DATG.Core.LovaszTheta.lovaszTheta
          (DATG.Core.LasserreConditioning.lineGraph (⊤ : SimpleGraph (Fin 5))))) ∧
  -- (9) Engine #73 LasserreConditioning: unconditional level-k matching collapse on all odd graphs
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {k : ℕ},
      Fintype.card V = 2 * k + 1 → 1 ≤ k →
      DATG.Core.LasserreHierarchy.lasserreIndepOpt
        (DATG.Core.LasserreConditioning.lineGraph H) k =
        (DATG.Core.BlossomMatching.matchingNumber H : ℝ) ∧
      DATG.Core.LasserreHierarchy.lasserreNNIndepOpt
        (DATG.Core.LasserreConditioning.lineGraph H) k =
        (DATG.Core.BlossomMatching.matchingNumber H : ℝ) ∧
      DATG.Core.LasserreHierarchy.lasserreIndepOpt
        (DATG.Core.LasserreConditioning.lineGraph H) k ≤ (k : ℝ)) ∧
  -- (10) Target Tuza/ConeALevelTwoSeparation: order-9 triangle-free cap & strict 3-way Cone(A) separation
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V},
      Fintype.card V = 9 → H.CliqueFree 3 →
      DATG.Core.LasserreHierarchy.lasserreIndepOpt
        (DATG.Core.LasserreConditioning.lineGraph H) 2 ≤ 87 / 20) ∧
    ((4 : ℝ) ≤ DATG.Core.LasserreHierarchy.lasserreNNIndepOpt
        (DATG.Core.LasserreConditioning.lineGraph
          DATG.Targets.Tuza.ConeALevelTwoSeparation.coneAGraph) 2 ∧
      DATG.Core.LasserreHierarchy.lasserreNNIndepOpt
        (DATG.Core.LasserreConditioning.lineGraph
          DATG.Targets.Tuza.ConeALevelTwoSeparation.coneAGraph) 2 ≤
        DATG.Core.LasserreHierarchy.lasserreIndepOpt
          (DATG.Core.LasserreConditioning.lineGraph
            DATG.Targets.Tuza.ConeALevelTwoSeparation.coneAGraph) 2 ∧
      DATG.Core.LasserreHierarchy.lasserreIndepOpt
        (DATG.Core.LasserreConditioning.lineGraph
          DATG.Targets.Tuza.ConeALevelTwoSeparation.coneAGraph) 2 ≤ 87 / 20 ∧
      (87 / 20 : ℝ) < 83 / 19 ∧
      (83 / 19 : ℝ) ≤ DATG.Core.LovaszTheta.schrijverTheta
        (DATG.Core.LasserreConditioning.lineGraph
          DATG.Targets.Tuza.ConeALevelTwoSeparation.coneAGraph) ∧
      DATG.Core.LovaszTheta.schrijverTheta
        (DATG.Core.LasserreConditioning.lineGraph
          DATG.Targets.Tuza.ConeALevelTwoSeparation.coneAGraph) ≤ 559 / 125 ∧
      (559 / 125 : ℝ) < 9 / 2 ∧
      DATG.Core.LovaszTheta.lovaszTheta
        (DATG.Core.LasserreConditioning.lineGraph
          DATG.Targets.Tuza.ConeALevelTwoSeparation.coneAGraph) = 9 / 2)) ∧
  -- (11) Engine #74 MultidigraphFasd: parallel-arc multiplicity lift of degree-4 FASD
  (∀ {V : Type u} {A : Type v} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (M : DATG.Core.CutFlow.MultiDigraph V A),
      DATG.Core.MultidigraphFasd.IsMultiDigonFree M →
      DATG.Core.BoundedDegreeFasd.maxTotalDegLe
        (DATG.Core.MultidigraphFasd.underlyingSimpleDigraph M) 4 →
      (∃ (col : A → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
        (∀ (i : Fin 3) (a : A),
          if col a = i then (ord i (M.tgt a)).1 < (ord i (M.src a)).1
          else (ord i (M.src a)).1 < (ord i (M.tgt a)).1) ∧
        (∀ a : A,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M.src a)).1 < (ord i (M.tgt a)).1).card = 2)) ∧
      DATG.Core.MultidigraphFasd.HasMultiFASDecomposition M 3 ∧
      ∀ w : A → ℕ, ∃ F : Finset A,
        DATG.Core.MultidigraphFasd.IsMultiFAS M F ∧
        DATG.Core.MultidigraphFasd.IsMultiAcyclicAfter M F ∧
        3 * (∑ a ∈ F, w a) ≤ ∑ a : A, w a) ∧
  -- (12) Target Woodall/FaceSimpleDegFour: unconditional planar Woodall k = 3 for face-simple-deg ≤ 4
  (∀ {D : Type u} [Fintype D] [DecidableEq D]
      (G : DATG.Core.PlanarDuality.OrientedCombMap D),
      G.numComps = 1 → G.IsPlanarMap →
      ∀ (hG_loop : ∀ e : G.FwdDarts, G.src e ≠ G.tgt e),
      (∀ U : Finset G.Vertex,
        DATG.Core.CutFlow.IsDicutShore (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) U →
        3 ≤ (DATG.Core.CutFlow.outArcs
          (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) U).card) →
      (∀ f : G.Face, DATG.Targets.Woodall.FaceSimpleDegFour.faceSimpleDeg G.toCombMap f ≤ 4) →
      DATG.Targets.Woodall.Rank4And5.HasThreeStrongFlips
        (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) ∧
      DATG.Core.CutFlow.HasDijoinPacking
        (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) (fun _ => 1) 3 ∧
      (∃ F : Fin 3 → Finset (DATG.Targets.Woodall.FaceSimpleDegFour.invDualOrientedMap G).FwdDarts,
        (∀ i, (DATG.Targets.Woodall.FaceSimpleDegFour.invDualOrientedMap G).IsFeedbackArcSet (F i)) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
      (DATG.Core.CutFlow.HasDicut (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) →
        3 ≤ DATG.Core.CutFlow.nuDJ (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) (fun _ => 1)) ∧
      (DATG.Core.CutFlow.HasDicut (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) →
        DATG.Core.CutFlow.tauDC (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) (fun _ => 1) = 3 →
        DATG.Core.CutFlow.nuDJ (DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph G hG_loop) (fun _ => 1) = 3)) ∧
  -- (13) Engine #75 DigonComplementDuality: KP ↔ acyclic duality, reciprocity, Δ⁻_asym ≤ 2 & C₄
  ((∀ {V : Type u} [DecidableEq V] (H : DATG.Core.HoleRotation.Digraph V),
      H.IsOriented → ∀ S : Finset V,
      (DATG.Core.DigonComplementDuality.digonComplement H).IsKernelPerfect S ↔ H.IsAcyclic S) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (H : DATG.Core.HoleRotation.Digraph V), H.IsOriented →
      DATG.Core.DigonComplementDuality.gammaKP
        (DATG.Core.DigonComplementDuality.digonComplement H) =
        1 / (DATG.Core.Bridges.hrToCov H).vecChiF) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.HoleRotation.Digraph V),
      (∀ v : V, D.asym.inDeg v ≤ 2) →
      (1 / 2 : ℝ) ≤ DATG.Core.DigonComplementDuality.gammaKP D) ∧
    (¬ ∃ K : Finset (Fin 4),
      (DATG.Core.DigonComplementDuality.digonComplement
        DATG.Core.DigonComplementDuality.dirC4).IsKernel K)) ∧
  -- (14) Engine #76 OrientedPackingDrops: 4-case directed pentagon rigidity
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      D.IsOriented → ∀ {M : Finset (DATG.Core.OrientedPackingDrops.DirTri D)},
      DATG.Core.OrientedPackingDrops.IsMaxTriPacking D M →
      ∀ {I₁ I₂ P₁ P₂ : DATG.Core.OrientedPackingDrops.DirTri D}, I₁ ≠ I₂ →
      DATG.Core.OrientedPackingDrops.IsPrivateComp D M I₁ P₁ →
      DATG.Core.OrientedPackingDrops.IsPrivateComp D M I₂ P₂ →
      ((DATG.Core.OrientedPackingDrops.postPrivArc D M I₁).1.2 =
          (DATG.Core.OrientedPackingDrops.postPrivArc D M I₂).1.1 →
        Disjoint (DATG.Core.OrientedPackingDrops.triArcs D P₁)
          (DATG.Core.OrientedPackingDrops.triArcs D P₂)) ∧
      ((DATG.Core.OrientedPackingDrops.prePrivArc D M I₁).1.2 =
          (DATG.Core.OrientedPackingDrops.prePrivArc D M I₂).1.1 →
        Disjoint (DATG.Core.OrientedPackingDrops.triArcs D P₁)
          (DATG.Core.OrientedPackingDrops.triArcs D P₂)) ∧
      ((DATG.Core.OrientedPackingDrops.prePrivArc D M I₁).1.2 =
          (DATG.Core.OrientedPackingDrops.postPrivArc D M I₂).1.1 →
        Disjoint (DATG.Core.OrientedPackingDrops.triArcs D P₁)
          (DATG.Core.OrientedPackingDrops.triArcs D P₂)) ∧
      (∀ T : DATG.Core.OrientedPackingDrops.DirTri D,
        DATG.Core.OrientedPackingDrops.postPrivArc D M I₁ ∈
          DATG.Core.OrientedPackingDrops.triArcs D T →
        DATG.Core.OrientedPackingDrops.prePrivArc D M I₂ ∈
          DATG.Core.OrientedPackingDrops.triArcs D T →
        (DATG.Core.OrientedPackingDrops.postPrivArc D M I₁).1.2 =
          (DATG.Core.OrientedPackingDrops.prePrivArc D M I₂).1.1 →
        ¬ Disjoint (DATG.Core.OrientedPackingDrops.triArcs D P₁)
            (DATG.Core.OrientedPackingDrops.triArcs D P₂) →
        DATG.Core.OrientedPackingDrops.HasRegFiveTour D)) ∧
  -- (15) Engine #76 OrientedPackingDrops: monotone drop, bipartite cut drop, 2-colorable & 12/5 cover
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      D.IsOriented → ∀ {M : Finset (DATG.Core.OrientedPackingDrops.DirTri D)},
      DATG.Core.OrientedPackingDrops.IsMaxTriPacking D M →
      (DATG.Core.OrientedPackingDrops.IsTriCover D
          (DATG.Core.OrientedPackingDrops.allDirTris D)
          (DATG.Core.OrientedPackingDrops.packArcs D M \
            DATG.Core.OrientedPackingDrops.postPrivDropSet D M) ∧
        (DATG.Core.OrientedPackingDrops.packArcs D M \
          DATG.Core.OrientedPackingDrops.postPrivDropSet D M).card =
          2 * (DATG.Core.OrientedPackingDrops.privCenters D M).card +
          3 * (DATG.Core.OrientedPackingDrops.freeCenters D M).card) ∧
      (∃ C ⊆ DATG.Core.OrientedPackingDrops.packArcs D M,
        DATG.Core.OrientedPackingDrops.IsTriCover D
          (DATG.Core.OrientedPackingDrops.allDirTris D) C ∧
        4 * C.card ≤
          10 * (DATG.Core.OrientedPackingDrops.privCenters D M).card +
          9 * (DATG.Core.OrientedPackingDrops.freeCenters D M).card) ∧
      (∃ C ⊆ DATG.Core.OrientedPackingDrops.packArcs D M,
        DATG.Core.OrientedPackingDrops.IsTriCover D
          (DATG.Core.OrientedPackingDrops.allDirTris D) C ∧
        5 * C.card ≤ 12 * M.card)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V}
      {M : Finset (DATG.Core.OrientedPackingDrops.DirTri D)},
      DATG.Core.OrientedPackingDrops.IsMaxTriPacking D M →
      DATG.Core.OrientedPackingDrops.privCenters D M = ∅ →
      ∀ b : V → Bool,
      (∀ I ∈ M, ∃ u ∈ DATG.Core.OrientedPackingDrops.triVerts D I,
        ∃ v ∈ DATG.Core.OrientedPackingDrops.triVerts D I, b u ≠ b v) →
      DATG.Core.OrientedPackingDrops.cutDropCover D M b ⊆
        DATG.Core.OrientedPackingDrops.packArcs D M ∧
      DATG.Core.OrientedPackingDrops.IsTriCover D
        (DATG.Core.OrientedPackingDrops.allDirTris D)
        (DATG.Core.OrientedPackingDrops.cutDropCover D M b) ∧
      (DATG.Core.OrientedPackingDrops.cutDropCover D M b).card = 2 * M.card)) ∧
  -- (16) Engine #77 RelationTransversals: simultaneous two-sided weighted Hall theorem
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (A B : V → V → Prop) (w : V → ℝ),
      (∀ v, 0 ≤ w v) → (∀ v, A v v) → (∀ v, B v v) →
      (∀ u v, A u v → B v u → u = v) →
      ∃ i : V, ∀ (X Y : Finset V),
        X ⊆ DATG.Core.RelationTransversals.relOffRow A i →
        Y ⊆ DATG.Core.RelationTransversals.relOffRow B i →
        (∑ x ∈ X, w x) + (∑ y ∈ Y, w y) ≤
          ∑ z ∈ DATG.Core.RelationTransversals.relImg B X ∪
                DATG.Core.RelationTransversals.relImg A Y, w z) ∧
  -- (17) Engine #77 RelationTransversals: general-radius forward/backward distance-interval witnesses
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : DATG.Core.Coverage.Digraph V) {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      DATG.Core.GaloisResidual.QFree D (a + b) → ∀ {w : V → ℝ}, (∀ v, 0 ≤ w v) →
      (∃ i : V,
        DATG.Core.LayeredGirth.wSet w (DATG.Core.LayeredGirth.outBall D i a \ {i}) ≤
          DATG.Core.LayeredGirth.wSet w
            (DATG.Core.LayeredGirth.outBall D i (a + b) \ DATG.Core.LayeredGirth.outBall D i b)) ∧
      (∃ j : V,
        DATG.Core.LayeredGirth.wSet w (DATG.Core.LayeredGirth.inBall D j a \ {j}) ≤
          DATG.Core.LayeredGirth.wSet w
            (DATG.Core.LayeredGirth.outBall D j (a + b) \ DATG.Core.LayeredGirth.outBall D j b))) ∧
  -- (18) Engine #77 RelationTransversals: fixed-order product deficit-1 & vanishing common-shell ratio
  ((∀ {q : ℕ}, 3 ≤ q →
      DATG.Core.GaloisResidual.QFree (DATG.Core.RelationTransversals.dirCycleDigraph q) q ∧
      (∀ c : Fin q, ∀ i : Fin (q + 1), DATG.Core.RelationTransversals.fixedOrderRel q c i i) ∧
      (∀ i : Fin (q + 1), 0 < DATG.Core.RelationTransversals.fixedOrderWeight q i) ∧
      ∀ i : Fin (q + 1),
        (∑ j ∈ DATG.Core.RelationTransversals.relOffRow
          (DATG.Core.RelationTransversals.orderedRelProd
            (DATG.Core.RelationTransversals.fixedOrderRel q)) i,
          DATG.Core.RelationTransversals.fixedOrderWeight q j) + 1 =
          ∑ c : Fin q, ∑ j ∈ DATG.Core.RelationTransversals.relOffRow
            (DATG.Core.RelationTransversals.fixedOrderRel q c) i,
            DATG.Core.RelationTransversals.fixedOrderWeight q j) ∧
    (∀ {q : ℕ}, 3 ≤ q → ∀ {ε : ℝ}, 0 < ε →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
        (D : DATG.Core.Coverage.Digraph V) (w : V → ℝ),
        DATG.Core.GaloisResidual.QFree D q ∧ (∀ v, 0 < w v) ∧
        ∀ v, ∃ j : ℕ, 2 ≤ j ∧ j ≤ q ∧
          DATG.Core.LayeredGirth.wSet w (DATG.Core.LayeredGirth.outLayer D v j) <
            ε * DATG.Core.LayeredGirth.wSet w (DATG.Core.LayeredGirth.outLayer D v 1))) ∧
  -- (19) Engine #78 SymplecticChannels: multichannel trace-symplectic defect identity
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {F : Type v} [Field F] {r s : ℕ}
      (Z : Fin s → Submodule F (Matrix V V F))
      (X : Submodule F (DATG.Core.SymplecticChannels.ChanVec V r F))
      (P E : Fin s → DATG.Core.SymplecticChannels.ChanVec V r F),
      DATG.Core.SymplecticChannels.IsIsotropic X →
      (∀ a b : Fin s, DATG.Core.SymplecticChannels.chanBracket (P a) (E b) = 0) →
      (∀ a : Fin s, ∀ x ∈ X, DATG.Core.SymplecticChannels.chanBracket (P a) x ∈ Z a) →
      ∀ (hXE : ∀ a : Fin s, ∀ x ∈ X, DATG.Core.SymplecticChannels.chanBracket x (E a) ∈ Z a),
      let L := DATG.Core.SymplecticChannels.channelL Z P
      let T := DATG.Core.SymplecticChannels.channelT Z E
      let Φ := DATG.Core.SymplecticChannels.channelPhi Z X E hXE
      let K := DATG.Core.SymplecticChannels.channelKer X E
      let H := X ⊓ LinearMap.range L
      let W := X ⊔ LinearMap.range L
      let dimKH := Module.finrank F (K ⧸ H.comap K.subtype)
      let codimPhi := Module.finrank F ((∀ a : Fin s, Z a) ⧸ LinearMap.range Φ)
      H ≤ K ∧
      (2 * dimKH + 2 * s * (Fintype.card V) ^ 2 +
        DATG.Core.SymplecticChannels.sympRank (DATG.Core.SymplecticChannels.sympOrth W) =
        2 * r * (Fintype.card V) ^ 2 + 2 * Module.finrank F (LinearMap.ker L) +
          2 * codimPhi + DATG.Core.SymplecticChannels.sympRank (LinearMap.range L)) ∧
      ((2 : ℤ) * (dimKH : ℤ) =
        2 * ((r : ℤ) - (s : ℤ)) * ((Fintype.card V : ℤ) ^ 2) +
          2 * (Module.finrank F (LinearMap.ker L) : ℤ) +
          2 * (codimPhi : ℤ) +
          ((DATG.Core.SymplecticChannels.sympRank (LinearMap.range L) : ℤ) -
            (DATG.Core.SymplecticChannels.sympRank (DATG.Core.SymplecticChannels.sympOrth W) : ℤ))) ∧
      (2 * dimKH + 2 * s * (Fintype.card V) ^ 2 +
        DATG.Core.SymplecticChannels.sympRank (LinearMap.range T) ≤
        2 * r * (Fintype.card V) ^ 2 + 2 * Module.finrank F (LinearMap.ker L) +
          2 * codimPhi + DATG.Core.SymplecticChannels.sympRank (LinearMap.range L))) ∧
  -- (20) Engine #78 SymplecticChannels: cyclic-support bound & (16, 14) trace-rank separation
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {r : ℕ} {F : Type v} [Field F] [Infinite F]
      (Zpat : Fin r → V → V → Prop)
      (X : Submodule F (DATG.Core.SymplecticChannels.ChanVec V r F))
      (P₀ E : Fin r → DATG.Core.SymplecticChannels.ChanVec V r F)
      (J : Finset (Fin r)),
      DATG.Core.SymplecticChannels.IsIsotropic X →
      (∀ i : V, ∀ x ∈ X, DATG.Core.SymplecticChannels.rowProjChan i x ∈ X) →
      (∀ x ∈ X, ∀ h : Fin r, ∀ i : V, (x h).1 i i = 0) →
      (∀ a b : Fin r, DATG.Core.SymplecticChannels.chanBracket (P₀ a) (E b) = 0) →
      (∀ a : Fin r, ∀ x ∈ X,
        DATG.Core.SymplecticChannels.chanBracket (P₀ a) x ∈
          DATG.Core.SymplecticChannels.coordMatSubspace F (Zpat a)) →
      ∀ (hXE : ∀ a : Fin r, ∀ x ∈ X,
        DATG.Core.SymplecticChannels.chanBracket x (E a) ∈
          DATG.Core.SymplecticChannels.coordMatSubspace F (Zpat a)),
      (∀ a ∈ J, ∀ k ∈ DATG.Core.SymplecticChannels.channelKer X E, ∀ x ∈ X,
        DATG.Core.SymplecticChannels.chanBracket k x ∈
          DATG.Core.SymplecticChannels.coordMatSubspace F (Zpat a)) →
      (∀ a h : Fin r, ∀ i j : V, i ≠ j → ¬ Zpat a i j → (P₀ a h).1 i j = 0) →
      (∀ a ∈ J, ∀ k ∈ DATG.Core.SymplecticChannels.channelKer X E, ∀ h : Fin r, ∀ i j : V,
        i ≠ j → ¬ Zpat a i j → (k h).1 i j = 0) →
      IsUnit (DATG.Core.SymplecticChannels.oddStack P₀) →
      (∀ i : V, IsUnit (DATG.Core.SymplecticChannels.diagVertexBlock P₀ i)) →
      let Z : Fin r → Submodule F (Matrix V V F) :=
        fun a => DATG.Core.SymplecticChannels.coordMatSubspace F (Zpat a)
      let K := DATG.Core.SymplecticChannels.channelKer X E
      let Φ := DATG.Core.SymplecticChannels.channelPhi Z X E hXE
      let T := DATG.Core.SymplecticChannels.channelT Z E
      let C := DATG.Core.SymplecticChannels.cyclicVerts
        (DATG.Core.SymplecticChannels.normSupportAdj P₀ J K)
      ∃ P : Fin r → DATG.Core.SymplecticChannels.ChanVec V r F,
        DATG.Core.SymplecticChannels.IsAllowedUpdate P₀ J K P ∧
        IsUnit (DATG.Core.SymplecticChannels.oddStack P) ∧
        C.card ≤ Module.finrank F
          (K ⧸ (X ⊓ LinearMap.range (DATG.Core.SymplecticChannels.channelL Z P)).comap K.subtype) ∧
        2 * C.card + DATG.Core.SymplecticChannels.sympRank (LinearMap.range T) ≤
          2 * Module.finrank F ((∀ a : Fin r, Z a) ⧸ LinearMap.range Φ) +
            DATG.Core.SymplecticChannels.sympRank
              (LinearMap.range (DATG.Core.SymplecticChannels.channelL Z P))) ∧
    (∀ (F : Type v) [Field F],
      let Z := DATG.Core.SymplecticChannels.sepZ F
      let ZT := DATG.Core.SymplecticChannels.sepZT F
      let D := DATG.Core.SymplecticChannels.sepWitness F
      let DT : Fin 2 → DATG.Core.SymplecticChannels.ChanVec (Fin 4) 2 F :=
        fun h => DATG.Core.SymplecticChannels.transposeChan (D h)
      DATG.Core.SymplecticChannels.IsSepSupported D ∧
      DATG.Core.SymplecticChannels.sympRank
        (LinearMap.range (DATG.Core.SymplecticChannels.channelL Z D)) = 16 ∧
      DATG.Core.SymplecticChannels.sympRank
        (LinearMap.range (DATG.Core.SymplecticChannels.channelT Z D)) = 14 ∧
      DATG.Core.SymplecticChannels.sympRank
        (LinearMap.range (DATG.Core.SymplecticChannels.channelL ZT DT)) = 14 ∧
      DATG.Core.SymplecticChannels.sympRank
        (LinearMap.range (DATG.Core.SymplecticChannels.channelT ZT DT)) = 16 ∧
      (∀ D' : Fin 2 → DATG.Core.SymplecticChannels.ChanVec (Fin 4) 2 F,
        DATG.Core.SymplecticChannels.IsSepSupported D' →
        DATG.Core.SymplecticChannels.sympRank
          (LinearMap.range (DATG.Core.SymplecticChannels.channelL Z D')) ≤ 16 ∧
        DATG.Core.SymplecticChannels.sympRank
          (LinearMap.range (DATG.Core.SymplecticChannels.channelT Z D')) ≤ 14))) ∧
  -- (21) Engine #79 DistanceChannel: general-q CH distance-channel isotropic excess identity
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V} {q : ℕ},
      3 ≤ q → DATG.Core.GaloisResidual.QFree D q → ∀ (F : Type v) [Field F],
      DATG.Core.SymplecticChannels.IsIsotropic (DATG.Core.DistanceChannel.distChanX D q F) ∧
      (∀ P : Fin (q - 1) → DATG.Core.SymplecticChannels.ChanVec V (q - 1) F,
        DATG.Core.DistanceChannel.IsDistChanPESupported D q P →
        ∀ a : Fin (q - 1), ∀ x ∈ DATG.Core.DistanceChannel.distChanX D q F,
          DATG.Core.SymplecticChannels.chanBracket (P a) x ∈
            DATG.Core.DistanceChannel.distChanZ D q F a) ∧
      (∀ E : Fin (q - 1) → DATG.Core.SymplecticChannels.ChanVec V (q - 1) F,
        DATG.Core.DistanceChannel.IsDistChanPESupported D q E →
        ∀ a : Fin (q - 1), ∀ x ∈ DATG.Core.DistanceChannel.distChanX D q F,
          DATG.Core.SymplecticChannels.chanBracket x (E a) ∈
            DATG.Core.DistanceChannel.distChanZ D q F a) ∧
      ∀ i : V,
        Module.finrank F
            (DATG.Core.DistanceChannel.rowChanSubspace
              (DATG.Core.DistanceChannel.distChanX D q F) i) +
          (DATG.Core.LayeredGirth.outBall D i q \ {i}).card =
          (∑ a : Fin (q - 1),
            Module.finrank F
              (DATG.Core.DistanceChannel.rowMatSubspace
                (DATG.Core.DistanceChannel.distChanZ D q F a) i)) +
          q * (D.outN {i}).card) ∧
  -- (22) Engine #79 DistanceChannel: minimal-shell generic surjectivity & tight-circulant obstruction
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V} {q : ℕ},
      3 ≤ q → ∀ (hQ : DATG.Core.GaloisResidual.QFree D q),
      (∀ i : V, (DATG.Core.LayeredGirth.outBall D i q \ {i}).card < q * (D.outN {i}).card) →
      (∀ D' : DATG.Core.Coverage.Digraph V,
        DATG.Core.GaloisResidual.Subdigraph D' D → D' ≠ D →
        ∃ i : V, q * (D'.outN {i}).card ≤ (DATG.Core.LayeredGirth.outBall D' i q \ {i}).card) →
      ∀ (F : Type v) [Field F] [Infinite F],
      (∀ i : V, ∀ S : Finset V, S ⊂ D.outN {i} →
        q * S.card ≤ (S.biUnion fun u => DATG.Core.LayeredGirth.outBall D u (q - 1)).card) ∧
      (∃ p : MvPolynomial (DATG.Core.DistanceChannel.EFreeIdx D q) F, p ≠ 0 ∧
        ∀ f : DATG.Core.DistanceChannel.EFreeIdx D q → F, MvPolynomial.eval f p ≠ 0 →
          Function.Surjective
            (DATG.Core.SymplecticChannels.channelPhi
              (DATG.Core.DistanceChannel.distChanZ D q F)
              (DATG.Core.DistanceChannel.distChanX D q F)
              (DATG.Core.DistanceChannel.EOfFree D q f)
              (fun a _ hx => DATG.Core.DistanceChannel.distChan_bracket_X_E hQ
                (DATG.Core.DistanceChannel.EOfFree_supported D q f) a hx))) ∧
      (∃ (E : Fin (q - 1) → DATG.Core.SymplecticChannels.ChanVec V (q - 1) F)
        (hE : DATG.Core.DistanceChannel.IsDistChanPESupported D q E),
        Function.Surjective
          (DATG.Core.SymplecticChannels.channelPhi
            (DATG.Core.DistanceChannel.distChanZ D q F)
            (DATG.Core.DistanceChannel.distChanX D q F) E
            (fun a _ hx => DATG.Core.DistanceChannel.distChan_bracket_X_E hQ hE a hx)))) ∧
    (∀ {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) (F : Type v) [Field F],
      let D := DATG.Core.DistanceChannel.intervalCirculant q d
      let E := DATG.Core.DistanceChannel.intervalE q d hq F
      let hQ := DATG.Core.DistanceChannel.intervalCirculant_qFree q d
      let hE := DATG.Core.DistanceChannel.intervalE_supported hq hd F
      DATG.Core.GaloisResidual.QFree D q ∧
      DATG.Core.DistanceChannel.IsDistChanPESupported D q E ∧
      Function.Bijective
        (DATG.Core.SymplecticChannels.channelPhi
          (DATG.Core.DistanceChannel.distChanZ D q F)
          (DATG.Core.DistanceChannel.distChanX D q F) E
          (fun a _ hx => DATG.Core.DistanceChannel.distChan_bracket_X_E hQ hE a hx)) ∧
      ∀ P₁ : DATG.Core.SymplecticChannels.ChanVec (ZMod (q * d + 1)) (q - 1) F,
        DATG.Core.DistanceChannel.IsDistChanTupleSupported D q ⟨0, by omega⟩ P₁ →
        (∀ a : Fin (q - 1), DATG.Core.SymplecticChannels.chanBracket P₁ (E a) = 0) →
        P₁ = 0)) ∧
  -- (23) Target CH/DistanceChannelCriterion: general-q CH criterion & tight-cycle load positivity
  ((∀ {V : Type u} {F : Type v} [Fintype V] [DecidableEq V] [Nonempty V] [Field F] [Infinite F]
      (D : DATG.Core.Coverage.Digraph V) {q : ℕ} (hq : 3 ≤ q)
      (hQ : DATG.Core.GaloisResidual.QFree D q)
      (P₀ E : Fin (q - 1) → DATG.Core.SymplecticChannels.ChanVec V (q - 1) F),
      DATG.Core.DistanceChannel.IsDistChanPESupported D q P₀ →
      ∀ (hE : DATG.Core.DistanceChannel.IsDistChanPESupported D q E),
      (∀ a b : Fin (q - 1), DATG.Core.SymplecticChannels.chanBracket (P₀ a) (E b) = 0) →
      IsUnit (DATG.Core.SymplecticChannels.oddStack P₀) →
      (∀ i : V, IsUnit (DATG.Core.SymplecticChannels.diagVertexBlock P₀ i)) →
      Function.Surjective
        (DATG.Core.SymplecticChannels.channelPhi
          (DATG.Core.DistanceChannel.distChanZ D q F)
          (DATG.Core.DistanceChannel.distChanX D q F) E
          (fun a _ hx => DATG.Core.DistanceChannel.distChan_bracket_X_E hQ hE a hx)) →
      (∀ P : Fin (q - 1) → DATG.Core.SymplecticChannels.ChanVec V (q - 1) F,
        DATG.Core.SymplecticChannels.IsAllowedUpdate P₀ {⟨q - 2, by omega⟩}
          (DATG.Core.SymplecticChannels.channelKer
            (DATG.Core.DistanceChannel.distChanX D q F) E) P →
        IsUnit (DATG.Core.SymplecticChannels.oddStack P) →
        DATG.Core.SymplecticChannels.sympRank
          (LinearMap.range (DATG.Core.SymplecticChannels.channelL
            (DATG.Core.DistanceChannel.distChanZ D q F) P)) ≤
          DATG.Core.SymplecticChannels.sympRank
            (LinearMap.range (DATG.Core.SymplecticChannels.channelT
              (DATG.Core.DistanceChannel.distChanZ D q F) E))) →
      (∀ i : V, ∀ x ∈ DATG.Core.DistanceChannel.rowChanSubspace
          (DATG.Core.DistanceChannel.distChanX D q F) i,
        (∀ a : Fin (q - 1), DATG.Core.SymplecticChannels.chanBracket x (E a) = 0) →
        (∀ j : V, (DATG.Core.SymplecticChannels.oddBlocks x *
          (DATG.Core.SymplecticChannels.oddStack P₀)⁻¹) i (⟨q - 2, by omega⟩, j) = 0) →
        x = 0) →
      ∃ i : V,
        q * (D.outN {i}).card ≤ (DATG.Core.LayeredGirth.outBall D i q \ {i}).card ∧
        1 + q * (D.outN {i}).card ≤ Fintype.card V) ∧
    (∀ {q : ℕ} (hq : 3 ≤ q),
      let D := DATG.Targets.CH.DistanceChannelCriterion.tightCycle q hq
      let M : Matrix (ZMod (q + 1)) (ZMod (q + 1)) ℝ :=
        DATG.Core.StationaryQuadratic.loadMatrix D (q : ℝ) - Matrix.of (fun _ _ => (1 : ℝ))
      let w : ZMod (q + 1) → ℝ := fun i =>
        1 + (if i = 0 then (1 : ℝ) else 0) + (if i = 1 then (1 : ℝ) else 0)
      DATG.Core.GaloisResidual.QFree D q ∧
      (∀ i, 0 < w i) ∧
      (∀ i, ∑ j : ZMod (q + 1), M i j = 0) ∧
      (∀ j, ∑ i : ZMod (q + 1), M i j = 0) ∧
      dotProduct w (M *ᵥ w) = (q : ℝ) - 2 ∧
      0 < dotProduct w (M *ᵥ w))) ∧
  -- (24) Engine #80 FeedbackEntrances: common-feedback first-exit & common-inNbr non-FVS
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D → ∀ {t d : ℕ}, 1 ≤ t → 1 ≤ d →
      (∀ v : V, d ≤ DATG.Core.DirectedConnectivity.inDeg D v) →
      ¬ DATG.Core.InCyclePacking.HasDirBiclique D d (t + 1) →
      (∀ v : V, 1 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ∀ {X W : Finset V}, DATG.Core.InCyclePacking.IsFeedbackVertexSet D X →
      W.card = t → (∀ x ∈ X, ∀ w ∈ W, D.adj x w) →
      X = DATG.Core.InCyclePacking.univPreds D W ∧
      (∀ v : V, v ∉ X → (∀ u : V, u ∉ X → ¬ D.adj u v) → v ∈ W) ∧
      ∃ a : V, a ∉ W ∧ a ∉ X ∧ (∃ w ∈ W, D.adj w a) ∧
        DATG.Core.SPaths.inNeighbors D a ⊆ X ∪ W ∧
        1 ≤ (DATG.Core.SPaths.inNeighbors D a ∩ W).card ∧
        d ≤ DATG.Core.DirectedConnectivity.inDeg D a ∧
        DATG.Core.DirectedConnectivity.inDeg D a ≤ d - 1 + t ∧
        ((∀ c : List V, DATG.Core.DirectedConnectivity.IsDirCycle D c → d ≤ c.length) →
          DATG.Core.InCyclePacking.AcyclicOn D (DATG.Core.SPaths.inNeighbors D a))) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D → DATG.Core.SPaths.IsArcDominated D →
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles D 3 →
      ∀ {u v : V}, u ≠ v →
      ∃ c : List V, DATG.Core.DirectedConnectivity.IsDirCycle D c ∧
        ∀ z ∈ c, z ∉ DATG.Core.SPaths.inNeighbors D u ∩ DATG.Core.SPaths.inNeighbors D v)) ∧
  -- (25) Engine #80 FeedbackEntrances: return-path 1-separator & b-token DAG marked paths
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V} {k : ℕ}
      {C : Fin k → List V},
      (∀ i : Fin k, DATG.Core.DirectedConnectivity.IsDirCycle D (C i)) →
      (∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j) →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles D (k + 1) →
      ∀ (i₀ : Fin k) {Q : Finset V}, Q ⊆ (C i₀).toFinset →
      let X : Finset V := Finset.univ.biUnion fun i => (C i).toFinset
      let R : Finset V := Finset.univ \ X
      ∃ Z : Finset V, Z ⊆ Q ∪ R ∧ Z.card ≤ 1 ∧
        ∀ p : List V, ∀ hne : p ≠ [],
          p.Nodup → DATG.Core.DirectedConnectivity.IsDirWalk D p → p.head hne ∈ Q →
          (∀ u ∈ p.tail, u ∈ R) → p.getLast hne ∈ R ∩ DATG.Core.InCyclePacking.univPreds D Q →
          ∃ z ∈ p, z ∈ Z) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      (∀ c : List V, ¬ DATG.Core.DirectedConnectivity.IsDirCycle D c) →
      ∀ {b : ℕ} (start : Fin b → V), Function.Injective start →
      ∀ (M E : Fin b → Finset V), (∀ i : Fin b, start i ∈ M i) →
      (∀ i : Fin b, ∀ v ∈ M i \ E i, b ≤ ((M i).filter fun u => D.adj v u).card) →
      ∃ P : Fin b → List V,
        (∀ i : Fin b, ∃ hne : P i ≠ [],
          (P i).Nodup ∧ DATG.Core.DirectedConnectivity.IsDirWalk D (P i) ∧
          (P i).head hne = start i ∧ (P i).getLast hne ∈ E i ∧ ∀ v ∈ P i, v ∈ M i) ∧
        (∀ i j : Fin b, i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j))) ∧
  -- (26) Engine #81 EndpointAssignment: strict excess-1 assignment & least deletion-closed pruning iff
  ((∀ {S : Type u} {P : Type v} [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P],
      2 ≤ Fintype.card S →
      ∀ (tgt : S → Finset P), (∀ x : S, (tgt x).card = 5) →
      ∀ (Req : Finset (Finset P)), (∀ r ∈ Req, r.card = 2) →
      ∀ (elig : Finset P → Finset S),
      (∀ r ∈ Req, (elig r).Nonempty) →
      (∀ r ∈ Req, ∀ x ∈ elig r, r ⊆ tgt x) →
      Req.card = 2 * Fintype.card S + 1 →
      (∀ Y : Finset S, Y.Nonempty → Y ≠ Finset.univ →
        (Req.filter fun r => elig r ⊆ Y).card ≤ 2 * Y.card - 1) →
      (∃ assign : {r : Finset P // r ∈ Req} → S,
        (∀ r, assign r ∈ elig r.1) ∧
        ∀ x : S, ((Finset.univ.filter fun r => assign r = x).biUnion fun r => r.1).card ≤ 4) ∨
      (∀ x : S, ∃ T : Finset P, T ⊆ tgt x ∧ T.card = 3 ∧
        let c := tgt x \ T
        c ∈ Req ∧ elig c = {x} ∧
        Req.filter (fun r => x ∈ elig r) = insert c (T.powersetCard 2))) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ((∃ D' : DATG.Core.Coverage.Digraph V,
        (∀ u v : V, D'.adj u v → D.adj u v) ∧
        DATG.Core.SPaths.IsArcDominated D' ∧
        ∀ v : V, DATG.Core.DirectedConnectivity.outDeg D' v = 4) ↔
      (∃ L : Finset (V × V), L ⊆ DATG.Core.DirectedConnectivity.arcFinset D ∧
        DATG.Core.EndpointAssignment.IsDeletionClosed D L ∧
        ∀ v : V, (L.filter fun e => e.1 = v).card =
          DATG.Core.DirectedConnectivity.outDeg D v - 4)))) ∧
  -- (27) Engine #81 ArcDomRepair: ordered excess-block 3-cycle repair & 10-/12-vertex witnesses
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented D → DATG.Core.SPaths.IsArcDominated D →
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D v) →
      ∀ {k : ℕ} (block : Fin k → Finset V),
      (∀ i j : Fin k, i ≠ j → Disjoint (block i) (block j)) →
      Finset.univ.biUnion block = DATG.Core.ArcDomRepair.highVerts D →
      (∀ i : Fin k, DATG.Core.ArcDomRepair.IsRepairableBlock D block i) →
      DATG.Core.SPaths.HasDisjointDirCycles D 3) ∧
    (DATG.Core.SPaths.IsOriented DATG.Core.ArcDomRepair.ten10Digraph ∧
      DATG.Core.SPaths.IsArcDominated DATG.Core.ArcDomRepair.ten10Digraph ∧
      DATG.Core.InCyclePacking.IsKStrong DATG.Core.ArcDomRepair.ten10Digraph 3 ∧
      ¬ DATG.Core.InCyclePacking.HasDirBiclique DATG.Core.ArcDomRepair.ten10Digraph 3 3 ∧
      (∀ v : Fin 10, 4 ≤ DATG.Core.DirectedConnectivity.outDeg
        DATG.Core.ArcDomRepair.ten10Digraph v) ∧
      DATG.Core.ArcDomRepair.highVerts DATG.Core.ArcDomRepair.ten10Digraph = {0} ∧
      DATG.Core.DirectedConnectivity.outDeg DATG.Core.ArcDomRepair.ten10Digraph 0 = 5 ∧
      (¬ ∃ D' : DATG.Core.Coverage.Digraph (Fin 10),
        (∀ u v : Fin 10, D'.adj u v → DATG.Core.ArcDomRepair.ten10Digraph.adj u v) ∧
        DATG.Core.SPaths.IsArcDominated D' ∧
        ∀ v : Fin 10, DATG.Core.DirectedConnectivity.outDeg D' v = 4) ∧
      DATG.Core.SPaths.HasDisjointDirCycles DATG.Core.ArcDomRepair.ten10Digraph 3) ∧
    (DATG.Core.SPaths.IsOriented DATG.Core.ArcDomRepair.mixed12Digraph ∧
      DATG.Core.SPaths.IsArcDominated DATG.Core.ArcDomRepair.mixed12Digraph ∧
      DATG.Core.InCyclePacking.IsKStrong DATG.Core.ArcDomRepair.mixed12Digraph 3 ∧
      ¬ DATG.Core.InCyclePacking.HasDirBiclique DATG.Core.ArcDomRepair.mixed12Digraph 3 3 ∧
      (∀ v : Fin 12, 4 ≤ DATG.Core.DirectedConnectivity.outDeg
        DATG.Core.ArcDomRepair.mixed12Digraph v) ∧
      (DATG.Core.ArcDomRepair.highVerts DATG.Core.ArcDomRepair.mixed12Digraph).card = 7 ∧
      (¬ ∃ D' : DATG.Core.Coverage.Digraph (Fin 12),
        (∀ u v : Fin 12, D'.adj u v → DATG.Core.ArcDomRepair.mixed12Digraph.adj u v) ∧
        DATG.Core.SPaths.IsArcDominated D' ∧
        ∀ v : Fin 12, DATG.Core.DirectedConnectivity.outDeg D' v = 4) ∧
      DATG.Core.SPaths.HasDisjointDirCycles DATG.Core.ArcDomRepair.mixed12Digraph 3)) ∧
  -- (28) Engine #82 SelectedCycleRotation: girth-saturation tree, rotation, source-far & Cayley-342
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V} {g : ℕ},
      4 ≤ g → DATG.Core.SPaths.IsOriented D → DATG.Core.SPaths.IsArcDominated D →
      (∀ c : List V, DATG.Core.DirectedConnectivity.IsDirCycle D c → g ≤ c.length) →
      ∀ (C : V → List V), (∀ y : V, DATG.Core.SPaths.IsInducedDirCycle D (C y)) →
      (∀ y : V, ∀ u ∈ C y, D.adj u y) →
      ∀ (f : V → V), (∀ x : V, D.adj x (f x)) →
      (∀ x y : V, D.adj x y → (x ∈ C y ↔ y ≠ f x)) →
      (∀ x w : V, D.adj x w → ¬ D.adj w (f x)) →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles D 4 →
      ∀ {A : List V}, DATG.Core.DirectedConnectivity.IsDirCycle D A →
      (∃ B : List V, DATG.Core.SelectedCycleRotation.IsAdmissibleCycle D g A B) →
      (∃ B : List V, DATG.Core.SelectedCycleRotation.IsAdmissibleCycle D g A B ∧
        DATG.Core.SelectedCycleRotation.unselectedCount f B = 0) ∨
      (∃ B : List V, DATG.Core.SelectedCycleRotation.IsAdmissibleCycle D g A B ∧
        (∀ B', DATG.Core.SelectedCycleRotation.IsAdmissibleCycle D g A B' →
          DATG.Core.SelectedCycleRotation.unselectedCount f B ≤
            DATG.Core.SelectedCycleRotation.unselectedCount f B') ∧
        ∃ x w : V, (x, w) ∈ DATG.Core.SelectedCycleRotation.cycleSteps B ∧ w = f x ∧
          ∃ a ∈ A, ∃ q ∈ C w, D.adj a q) ∨
      ((∀ B', DATG.Core.SelectedCycleRotation.IsAdmissibleCycle D g A B' →
        1 ≤ DATG.Core.SelectedCycleRotation.unselectedCount f B') ∧
        ∃ (p : ℕ), 0 < p ∧ ∃ b : ZMod p → V,
          (∀ i : ZMod p, D.adj (b (i + 1)) (b i) ∧ b i ≠ f (b (i + 1))) ∧
          (∀ i : ZMod p, f (b i) = b (i + ((g - 1 : ℕ) : ZMod p))) ∧
          (∀ i : ZMod p,
            let win : List V := List.ofFn fun t : Fin g =>
              b (i + ((g - 1 - t.1 : ℕ) : ZMod p))
            DATG.Core.SelectedCycleRotation.IsAdmissibleCycle D g A win ∧
            DATG.Core.SelectedCycleRotation.unselectedCount f win = 1) ∧
          (∀ i : ZMod p, ∀ a ∈ A, ¬ D.adj a (b i) ∧ ∀ q ∈ C (b i), ¬ D.adj a q))) ∧
    (Fintype.card DATG.Core.SelectedCycleRotation.G342 = 342 ∧
      DATG.Core.SPaths.IsOriented DATG.Core.SelectedCycleRotation.cayley342Digraph ∧
      DATG.Core.SPaths.IsArcDominated DATG.Core.SelectedCycleRotation.cayley342Digraph ∧
      DATG.Core.SelectedCycleRotation.cayley342Digraph.IsStronglyConnected ∧
      (∀ v : DATG.Core.SelectedCycleRotation.G342,
        DATG.Core.DirectedConnectivity.outDeg
          DATG.Core.SelectedCycleRotation.cayley342Digraph v = 7) ∧
      (∀ x : DATG.Core.SelectedCycleRotation.G342,
        DATG.Core.InCyclePacking.AcyclicOn DATG.Core.SelectedCycleRotation.cayley342Digraph
          (DATG.Core.SPaths.outNeighbors DATG.Core.SelectedCycleRotation.cayley342Digraph x)) ∧
      (∀ c : List DATG.Core.SelectedCycleRotation.G342,
        DATG.Core.DirectedConnectivity.IsDirCycle
          DATG.Core.SelectedCycleRotation.cayley342Digraph c → 6 ≤ c.length) ∧
      (∀ g h : DATG.Core.SelectedCycleRotation.G342, g ≠ h →
        (DATG.Core.SPaths.outNeighbors DATG.Core.SelectedCycleRotation.cayley342Digraph g ∩
          DATG.Core.SPaths.outNeighbors
            DATG.Core.SelectedCycleRotation.cayley342Digraph h).card ≤ 2) ∧
      DATG.Core.SPaths.HasDisjointDirCycles
        DATG.Core.SelectedCycleRotation.cayley342Digraph 19 ∧
      ∃ (f : DATG.Core.SelectedCycleRotation.G342 → DATG.Core.SelectedCycleRotation.G342)
        (C : DATG.Core.SelectedCycleRotation.G342 → List DATG.Core.SelectedCycleRotation.G342),
        (∀ y : DATG.Core.SelectedCycleRotation.G342,
          DATG.Core.SPaths.IsInducedDirCycle
            DATG.Core.SelectedCycleRotation.cayley342Digraph (C y) ∧
          (C y).length = 6 ∧
          ∀ u ∈ C y, DATG.Core.SelectedCycleRotation.cayley342Digraph.adj u y) ∧
        (∀ z : DATG.Core.SelectedCycleRotation.G342,
          ∃ hfz : f z ∈ DATG.Core.SPaths.outNeighbors
            DATG.Core.SelectedCycleRotation.cayley342Digraph z,
            let Tz := DATG.Core.SelectedCycleRotation.selectedOutSubdigraph
              DATG.Core.SelectedCycleRotation.cayley342Digraph f z
            DATG.Core.SelectedCycleRotation.IsRootedArborescence Tz ⟨f z, hfz⟩ ∧
            (DATG.Core.DirectedConnectivity.arcFinset Tz).card = 6))) ∧
  -- (29) Target BT/K4Rotation: (3,3,1) sink-type return-gate separation
  (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      ∀ {s : DATG.Targets.BT.K4TriangleExchange.LabTriTriple N},
      DATG.Targets.BT.K4TriangleExchange.IsLabDisjTriple H s →
      (∀ v : Fin N, v ∉ DATG.Targets.BT.K4TriangleExchange.tripleVerts s →
        (∀ u : Fin N, u ∉ DATG.Targets.BT.K4TriangleExchange.tripleVerts s → ¬ H.adj v u) →
        DATG.Targets.BT.K4TriangleExchange.IsSink331 H s v) →
      let R : Finset (Fin N) := Finset.univ \ DATG.Targets.BT.K4TriangleExchange.tripleVerts s
      ∃ Z : Fin 3 → Finset (Fin N),
        (∀ i : Fin 3, Z i ⊆ DATG.Targets.BT.K4TriangleExchange.triVerts s i ∪ R ∧
          (Z i).card ≤ 1 ∧
          ∀ p : List (Fin N), ∀ hne : p ≠ [],
            p.Nodup → DATG.Core.DirectedConnectivity.IsDirWalk H p →
            p.head hne ∈ DATG.Targets.BT.K4TriangleExchange.triVerts s i →
            (∀ u ∈ p.tail, u ∈ R) →
            p.getLast hne ∈ R ∩ DATG.Core.InCyclePacking.univPreds H
              (DATG.Targets.BT.K4TriangleExchange.triVerts s i) →
            ∃ z ∈ p, z ∈ Z i) ∧
        let Q : Finset (Fin N) := Z 0 ∪ Z 1 ∪ Z 2
        let M : Finset (Fin N) := (R \ Q).filter fun v =>
          ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
            (∃ t₁ : Fin N,
              DATG.Targets.BT.K4Rotation.IsSurvivingSinkType H s Q i₁ t₁ ∧
              DATG.Targets.BT.K4Rotation.ReachesInSet H (R \ Q) v t₁) ∧
            (∃ t₂ : Fin N,
              DATG.Targets.BT.K4Rotation.IsSurvivingSinkType H s Q i₂ t₂ ∧
              DATG.Targets.BT.K4Rotation.ReachesInSet H (R \ Q) v t₂)
        let B : Finset (Fin N) := Finset.univ \ (M ∪ Q)
        M = ∅ ∨
        (Q.card = 3 ∧
          (∀ i : Fin 3, (Z i).card = 1) ∧
          (∀ i j : Fin 3, i ≠ j → Disjoint (Z i) (Z j)) ∧
          (∃ q₁ q₂ q₃ : Fin N, DATG.Core.InCyclePacking.IsDirTriangle H q₁ q₂ q₃ ∧
            Q = {q₁, q₂, q₃}) ∧
          M.Nonempty ∧ B.Nonempty ∧
          DATG.Core.InCyclePacking.AcyclicOn H M ∧
          (∀ b ∈ B, ∀ m ∈ M, ¬ H.adj b m) ∧
          (∀ q ∈ Q, ∀ m ∈ M, H.adj q m) ∧
          (∀ m ∈ M, ¬ DATG.Targets.BT.K4InCycleStructure.OnTriangle H m) ∧
          (∀ m ∈ M, ∀ b ∈ B, H.adj m b → ∀ q ∈ Q, ¬ H.adj b q) ∧
          DATG.Core.SPaths.IsOriented (H.induce B) ∧
          (∀ b : {v : Fin N // v ∈ B}, 4 ≤ DATG.Core.DirectedConnectivity.outDeg (H.induce B) b) ∧
          DATG.Core.InCyclePacking.InCycleAtDeg (H.induce B) 4 ∧
          ¬ DATG.Targets.BT.HasKDisjointDirCycles (H.induce B) 3)) ∧
  -- (30) Target BT/K4Rotation: exact girth-6 rotation trichotomy with C₁₁(1, 2) classification
  (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      (∀ c : List (Fin N), DATG.Core.DirectedConnectivity.IsDirCycle H c → 6 ≤ c.length) →
      (∀ x : Fin N, DATG.Core.InCyclePacking.AcyclicOn H (DATG.Core.SPaths.outNeighbors H x)) →
      ∀ {A : List (Fin N)}, DATG.Core.DirectedConnectivity.IsDirCycle H A →
      (∃ B : List (Fin N), DATG.Core.SelectedCycleRotation.IsAdmissibleCycle H 6 A B) →
      ∃ (f : Fin N → Fin N) (C : Fin N → List (Fin N)),
        (∀ y : Fin N, DATG.Core.SPaths.IsInducedDirCycle H (C y) ∧ (C y).length = 6 ∧
          ∀ u ∈ C y, H.adj u y) ∧
        (∀ x : Fin N, f x ∈ DATG.Core.SPaths.outNeighbors H x ∧
          (∀ w ∈ DATG.Core.SPaths.outNeighbors H x, ¬ H.adj w (f x)) ∧
          ∀ y ∈ DATG.Core.SPaths.outNeighbors H x, x ∈ C y ↔ y ≠ f x) ∧
        ((∃ B : List (Fin N), DATG.Core.SelectedCycleRotation.IsAdmissibleCycle H 6 A B ∧
            DATG.Core.SelectedCycleRotation.unselectedCount f B = 0) ∨
         (∃ B : List (Fin N), DATG.Core.SelectedCycleRotation.IsAdmissibleCycle H 6 A B ∧
           (∀ B', DATG.Core.SelectedCycleRotation.IsAdmissibleCycle H 6 A B' →
             DATG.Core.SelectedCycleRotation.unselectedCount f B ≤
               DATG.Core.SelectedCycleRotation.unselectedCount f B') ∧
           ∃ x w : Fin N, (x, w) ∈ DATG.Core.SelectedCycleRotation.cycleSteps B ∧
             w = f x ∧ ∃ a ∈ A, ∃ q ∈ C w, H.adj a q) ∨
         (∃ u : ZMod 11 ↪ Fin N,
           (∀ i : ZMod 11, f (u i) = u (i + 1)) ∧
           (∀ i j : ZMod 11, H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2))))

/-- Proof of **Bundle 22 (`DATG` v6.2 Core Stew Engines `#72`–`#82` & Cross-Target Closures)**. -/
theorem datg_bundle_v62_core_stew_engines_and_closures :
    V62CoreStewEnginesAndClosuresSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V I _ _ _ _ D part hsum
    exact DATG.Core.DirectedTransversals.directed_haxell_degree_sum D part hsum
  · intro V I _ _ _ _ D part dPlus dMinus hOut hIn i₀ hi₀ hblk
    exact DATG.Core.DirectedTransversals.directed_haxell_half_singleton
      D part dPlus dMinus hOut hIn i₀ hi₀ hblk
  · intro V I _ _ _ _ D part dPlus dMinus t hOut hIn i₀ hi₀ hblk
    exact DATG.Core.DirectedTransversals.directed_haxell_disjoint_transversals
      D part dPlus dMinus t hOut hIn i₀ hi₀ hblk
  · intro V C _ _ _ D L dPlus dMinus v₀ hv₀ hL hOut hIn
    exact DATG.Targets.NL.DirectedReedDichoosability.directed_reed_dichoosable_of_local_color_degree
      D L dPlus dMinus v₀ hv₀ hL hOut hIn
  · exact ⟨DATG.Targets.NL.DirectedReedDichoosability.oriented_d3_b4_thirtySix_vertex_sharpness,
      DATG.Targets.NL.DirectedReedDichoosability.oriented_acyclic_transversal_constant_sandwich⟩
  · intro V _ _ _ G t ht
    exact ⟨DATG.Core.LasserreConditioning.lasserreIndepOpt_le_one_add_max_nonNbr G ht,
      DATG.Core.LasserreConditioning.lasserreNNIndepOpt_le_one_add_max_nonNbr G ht⟩
  · intro k hk
    exact DATG.Core.LasserreConditioning.lasserre_oddCycle_strict_level2_separation k hk
  · exact ⟨fun H _ hcard hab ht1 htk =>
        DATG.Core.LasserreConditioning.lasserre_oddLineGraph_level_t_bound H hcard hab ht1 htk,
      DATG.Core.LasserreConditioning.lovaszTheta_lineGraph_K5_eq_five_halves⟩
  · intro V _ _ H k hcard hk
    exact DATG.Core.LasserreConditioning.lasserre_oddLineGraph_level_k_eq_matchingNumber H hcard hk
  · exact ⟨fun hcard htf =>
        DATG.Targets.Tuza.ConeALevelTwoSeparation.triangleFree_card9_lasserre_level2_le_87_20
          hcard htf,
      DATG.Targets.Tuza.ConeALevelTwoSeparation.coneA_strict_three_way_hierarchy_separation⟩
  · intro V A _ _ _ _ M hnd hΔ
    exact ⟨DATG.Core.MultidigraphFasd.exists_exact_three_orders_of_simpleMaxDeg_le_four M hnd hΔ,
      DATG.Core.MultidigraphFasd.exists_three_disjoint_fas_of_simpleMaxDeg_le_four M hnd hΔ,
      fun w => DATG.Core.MultidigraphFasd.exists_multi_fas_weight_le_third_of_simpleMaxDeg_le_four
        M hnd hΔ w⟩
  · intro D _ _ G hconn hP hloop hmin hface
    exact DATG.Targets.Woodall.FaceSimpleDegFour.planar_woodall_k3_of_faceSimpleDeg_le_four
      G hconn hP hloop hmin hface
  · exact ⟨fun H hOr S =>
        DATG.Core.DigonComplementDuality.isKernelPerfect_digonComplement_iff_isAcyclic H hOr S,
      fun H hOr => DATG.Core.DigonComplementDuality.gammaKP_digonComplement_eq_inv_vecChiF H hOr,
      fun D hΔ => DATG.Core.DigonComplementDuality.half_le_gammaKP_of_asymInDeg_le_two D hΔ,
      DATG.Core.DigonComplementDuality.digonComplement_C4_no_kernel⟩
  · intro V _ _ D hOr M hM I₁ I₂ P₁ P₂ hne h1 h2
    exact DATG.Core.OrientedPackingDrops.directed_pentagon_rigidity_four_cases hOr hM hne h1 h2
  · exact ⟨fun hOr _ hM =>
        ⟨DATG.Core.OrientedPackingDrops.oriented_monotone_drop_post_cover hOr hM,
         DATG.Core.OrientedPackingDrops.oriented_bipartite_cut_drop_cover hOr hM,
         DATG.Core.OrientedPackingDrops.oriented_subpacking_twelve_fifths_cover hOr hM⟩,
      fun hM hpriv b h2col =>
        DATG.Core.OrientedPackingDrops.oriented_twoColorable_free_exact_two_cover hM hpriv b h2col⟩
  · intro V _ _ _ A B w hw hA hB hCompat
    exact DATG.Core.RelationTransversals.exists_joint_hall_row A B w hw hA hB hCompat
  · intro V _ _ _ D a b ha hb hQ w hw
    exact DATG.Core.RelationTransversals.distance_interval_witnesses D ha hb hQ hw
  · exact ⟨fun hq => DATG.Core.RelationTransversals.fixed_order_product_deficit_one hq,
      fun hq _ hε => DATG.Core.RelationTransversals.common_shell_ratio_vanishes hq hε⟩
  · intro V _ _ F _ r s Z X P E hIso hPE hPX hXE
    exact DATG.Core.SymplecticChannels.channel_defect_identity Z X P E hIso hPE hPX hXE
  · exact ⟨fun Zpat X P₀ E J hIso hRowX hDiagX hPE hP₀X hXE hKX hP₀_odd hK_odd hB₀ hDiagP₀ =>
        DATG.Core.SymplecticChannels.cyclic_support_card_le Zpat X P₀ E J
          hIso hRowX hDiagX hPE hP₀X hXE hKX hP₀_odd hK_odd hB₀ hDiagP₀,
      fun F => DATG.Core.SymplecticChannels.left_right_trace_rank_separation_16_14 F⟩
  · intro V _ _ D q hq hQ F _
    exact DATG.Core.DistanceChannel.distance_channel_excess hq hQ F
  · exact ⟨fun hq hQ hfail hmin F =>
        DATG.Core.DistanceChannel.minimal_shell_generic_surjective hq hQ hfail hmin F,
      fun hq hd F => DATG.Core.DistanceChannel.interval_first_channel_injective hq hd F⟩
  · exact ⟨fun D q hq hQ P₀ E hP₀ hE hPE hB₀ hDiagP₀ hPhiSurj hRankLe hRowInj =>
        DATG.Targets.CH.DistanceChannelCriterion.ch_of_distance_channel_certificate
          D hq hQ P₀ E hP₀ hE hPE hB₀ hDiagP₀ hPhiSurj hRankLe hRowInj,
      fun hq => DATG.Targets.CH.DistanceChannelCriterion.tight_cycle_quadratic_load_pos hq⟩
  · exact ⟨fun hori _ _ ht hd hmin_in hnok hmin_out _ _ hX hW hXW =>
        DATG.Core.FeedbackEntrances.common_feedback_first_exit
          hori ht hd hmin_in hnok hmin_out hX hW hXW,
      fun hori hdom hdeg hnu _ _ huv =>
        DATG.Core.FeedbackEntrances.arcDominated_degFour_delete_common_inNbr_has_cycle
          hori hdom hdeg hnu huv⟩
  · exact ⟨fun hC_cyc hC_disj hno i₀ _ hQT =>
        DATG.Core.FeedbackEntrances.return_paths_separator hC_cyc hC_disj hno i₀ hQT,
      fun D hacyc _ start hinj M E hstart hstep =>
        DATG.Core.FeedbackEntrances.dag_marked_paths D hacyc start hinj M E hstart hstep⟩
  · exact ⟨fun hm tgt htgt Req hreq2 elig helig_ne helig_sub hcard hslack =>
        DATG.Core.EndpointAssignment.strict_excess_one_assignment
          hm tgt htgt Req hreq2 elig helig_ne helig_sub hcard hslack,
      fun hdeg => DATG.Core.EndpointAssignment.exists_four_outRegular_arcDominated_pruning_iff hdeg⟩
  · exact ⟨fun hori hdom hdeg _ block hdisj hcov hblocks =>
        DATG.Core.ArcDomRepair.three_cycles_of_ordered_excess_blocks
          hori hdom hdeg block hdisj hcov hblocks,
      DATG.Core.ArcDomRepair.sharp_excess_one_ten_vertex_witness,
      DATG.Core.ArcDomRepair.sharp_mixed_twelve_vertex_no_pruning⟩
  · exact ⟨fun hg4 hori hdom hgirth C hC_ind hC_in f hf_adj hf_sel hf_nb hnu3 _ hA hex =>
        DATG.Core.SelectedCycleRotation.minimum_unselected_rotation
          hg4 hori hdom hgirth C hC_ind hC_in f hf_adj hf_sel hf_nb hnu3 hA hex,
      DATG.Core.SelectedCycleRotation.cayley_342_girth6_local_arborescence_model⟩
  · intro N H hCE s hs h331
    exact DATG.Targets.BT.K4Rotation.minCEK4_sink_gates hCE hs h331
  · intro N H hCE hg6 hacyc A hA hex
    exact DATG.Targets.BT.K4Rotation.minCEK4_girth6_rotation_trichotomy hCE hg6 hacyc hA hex

/-- **DATG v6.2 Modular Master Showcase**: unified conjunction of `datg_v61_modular_showcase`
with Bundle 22 (`629` flagship theorems across `22` named domain bundles, all `82` Sovereign Core
engines, and all `7` Target pillars). -/
theorem datg_v62_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} ∧
    NibbleTournamentAsymFivePlanarSpec.{u, v} ∧
    DischargingFrontierBTAndRoundingSpec.{u, v} ∧
    V41ModularEnginesAndFrontierSpec.{u, v} ∧
    V50ClosingEnginesAndFrontierSpec.{u, v} ∧
    V60ModularEnginesAndFrontierSpec.{u} ∧
    V61PureAnalyticBTAndFourRegSpec.{u} ∧
    V62CoreStewEnginesAndClosuresSpec.{u, v} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction,
   datg_bundle_nibble_tournament_asymfive_planar,
   datg_bundle_discharging_frontier_bt_and_rounding,
   datg_bundle_v41_modular_engines_and_frontier,
   datg_bundle_v50_closing_engines_and_frontier,
   datg_bundle_v60_modular_engines_and_frontier,
   datg_bundle_v61_pure_analytic_bt_and_four_reg,
   datg_bundle_v62_core_stew_engines_and_closures⟩

/-- **Bundle 23 Spec (`V63IntersectingTrianglesAndGirthSixCollapseSpec`)**: DATG v6.3 Sovereign
Core Engine `#83` (`IntersectingTriangles`: universal all-`N` `ν_Δ ≤ 1 ⇒ τ_Δ ≤ 2` + exact 4-way
classification + Paley-7 control) and BT `k = 4` Wall-1 & Wall-2 all-`N` breakthroughs
(`K4GirthSixCollapse` universal `C₁₁(1, 2)` collapse + rotation dichotomy + girths 4–6;
`K4BoundedDamage` bounded-damage master suite + budgeted Hall + `H_30` + `ν_Δ = 2, 3` exchange
and `(3, 3, 1)` gate collapse) (`14` flagship theorems). -/
abbrev V63IntersectingTrianglesAndGirthSixCollapseSpec : Prop :=
  -- (1) Engine #83 IntersectingTriangles: 7-vertex hypergraph kernel & Fin 7 refutation cert
  ((∀ {V : Type u} [DecidableEq V] {H : Finset (Finset V)},
      DATG.Core.IntersectingTriangles.IsThreeUniform H →
      DATG.Core.IntersectingTriangles.IsIntersecting H →
      DATG.Core.IntersectingTriangles.HasNoTwoTransversal H →
      ∃ H₀ : Finset (Finset V),
        H₀ ⊆ H ∧ DATG.Core.IntersectingTriangles.IsIntersecting H₀ ∧
        DATG.Core.IntersectingTriangles.HasNoTwoTransversal H₀ ∧
        (H₀.biUnion id).card ≤ 7) ∧
    (∀ (D : DATG.Core.Coverage.Digraph (Fin 7)),
      D.IsOriented →
      (∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 7,
        DATG.Core.InCyclePacking.IsDirTriangle D a₁ b₁ c₁ →
        DATG.Core.InCyclePacking.IsDirTriangle D a₂ b₂ c₂ →
        ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin 7)) {a₂, b₂, c₂}) →
      (∀ x y : Fin 7, ∃ a b c : Fin 7,
        DATG.Core.InCyclePacking.IsDirTriangle D a b c ∧
        a ∉ ({x, y} : Finset (Fin 7)) ∧ b ∉ ({x, y} : Finset (Fin 7)) ∧
        c ∉ ({x, y} : Finset (Fin 7))) →
      False)) ∧
  -- (2) Engine #83 IntersectingTriangles: universal all-N ν_Δ ≤ 1 ⇒ τ_Δ ≤ 2
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.IsOriented →
      (∀ a₁ b₁ c₁ a₂ b₂ c₂ : V,
        DATG.Core.InCyclePacking.IsDirTriangle D a₁ b₁ c₁ →
        DATG.Core.InCyclePacking.IsDirTriangle D a₂ b₂ c₂ →
        ¬ Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂}) →
      ∃ S : Finset V, S.card ≤ 2 ∧
        ∀ a b c : V, DATG.Core.InCyclePacking.IsDirTriangle D a b c →
          a ∈ S ∨ b ∈ S ∨ c ∈ S) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : DATG.Core.Coverage.Digraph V),
      D.IsOriented →
      (∀ a₁ b₁ c₁ a₂ b₂ c₂ : V,
        DATG.Core.InCyclePacking.IsDirTriangle D a₁ b₁ c₁ →
        DATG.Core.InCyclePacking.IsDirTriangle D a₂ b₂ c₂ →
        ¬ Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂}) →
      ∃ x y : V,
        ∀ a b c : V, DATG.Core.InCyclePacking.IsDirTriangle D a b c →
          a ∈ ({x, y} : Finset V) ∨ b ∈ ({x, y} : Finset V) ∨ c ∈ ({x, y} : Finset V))) ∧
  -- (3) Engine #83 IntersectingTriangles: 4-way τ_Δ = 2 classification & Paley-7 Fano control
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      (∀ a₁ b₁ c₁ a₂ b₂ c₂ : V,
        DATG.Core.InCyclePacking.IsDirTriangle D a₁ b₁ c₁ →
        DATG.Core.InCyclePacking.IsDirTriangle D a₂ b₂ c₂ →
        ¬ Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂}) →
      ∀ {x y : V},
      (∀ a b c : V, DATG.Core.InCyclePacking.IsDirTriangle D a b c →
        a ∈ ({x, y} : Finset V) ∨ b ∈ ({x, y} : Finset V) ∨ c ∈ ({x, y} : Finset V)) →
      (DATG.Core.IntersectingTriangles.avoidingTriangleSets D y).Nonempty →
      (DATG.Core.IntersectingTriangles.avoidingTriangleSets D x).Nonempty →
      (∃ z : V, z ∉ ({x, y} : Finset V) ∧
        ∀ a b c : V, DATG.Core.InCyclePacking.IsDirTriangle D a b c →
          2 ≤ (({a, b, c} : Finset V) ∩ {x, y, z}).card) ∨
      ((DATG.Core.IntersectingTriangles.avoidingTriangleSets D y).card = 1 ∨
       (DATG.Core.IntersectingTriangles.avoidingTriangleSets D x).card = 1) ∨
      ((∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
          DATG.Core.IntersectingTriangles.linkGraph D x y = {{a, b}, {a, c}} ∧
          ∀ e ∈ DATG.Core.IntersectingTriangles.linkGraph D y x, a ∈ e ∨ e = {b, c}) ∨
       (∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
          DATG.Core.IntersectingTriangles.linkGraph D y x = {{a, b}, {a, c}} ∧
          ∀ e ∈ DATG.Core.IntersectingTriangles.linkGraph D x y, a ∈ e ∨ e = {b, c})) ∨
      (((DATG.Core.IntersectingTriangles.linkGraph D x y).biUnion id ∪
        (DATG.Core.IntersectingTriangles.linkGraph D y x).biUnion id).card ≤ 4 ∧
        ∀ T ∈ DATG.Core.IntersectingTriangles.avoidingTriangleSets D y ∪
              DATG.Core.IntersectingTriangles.avoidingTriangleSets D x,
          T ⊆ ({x, y} : Finset V) ∪
            ((DATG.Core.IntersectingTriangles.linkGraph D x y).biUnion id ∪
             (DATG.Core.IntersectingTriangles.linkGraph D y x).biUnion id))) ∧
    (DATG.Core.IntersectingTriangles.paley7.IsOriented ∧
      DATG.Core.IntersectingTriangles.fanoSubfamily ⊆
        DATG.Core.IntersectingTriangles.triangleHypergraph DATG.Core.IntersectingTriangles.paley7 ∧
      DATG.Core.IntersectingTriangles.fanoSubfamily.card = 7 ∧
      DATG.Core.IntersectingTriangles.IsThreeUniform DATG.Core.IntersectingTriangles.fanoSubfamily ∧
      DATG.Core.IntersectingTriangles.IsIntersecting DATG.Core.IntersectingTriangles.fanoSubfamily ∧
      DATG.Core.IntersectingTriangles.HasNoTwoTransversal
        DATG.Core.IntersectingTriangles.fanoSubfamily ∧
      DATG.Core.InCyclePacking.IsDirTriangle DATG.Core.IntersectingTriangles.paley7 0 1 3 ∧
      DATG.Core.InCyclePacking.IsDirTriangle DATG.Core.IntersectingTriangles.paley7 2 4 5 ∧
      Disjoint ({0, 1, 3} : Finset (Fin 7)) {2, 4, 5})) ∧
  -- (4) Target BT/K4GirthSixCollapse: universal C₁₁(1, 2) collapse at girth ≥ 6 & 56-vtx sharpness
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {D : DATG.Core.Coverage.Digraph V},
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe D 6 →
      ∀ (w : ZMod 11 → V) (s : ZMod 11 → Fin 5 → V),
      (∀ i : ZMod 11, D.adj (w i) (w (i + 1)) ∧ D.adj (w i) (w (i + 2))) →
      (∀ i : ZMod 11, D.adj (w (i - 2)) (s i 0)) →
      (∀ i : ZMod 11,
        D.adj (s i 0) (s i 1) ∧ D.adj (s i 1) (s i 2) ∧
        D.adj (s i 2) (s i 3) ∧ D.adj (s i 3) (s i 4)) →
      (∀ i : ZMod 11, D.adj (s i 4) (w (i - 2))) →
      (∀ i : ZMod 11, ∀ k : Fin 5, D.adj (s i k) (w i)) →
      (∀ i j : ZMod 11, j ≠ i → j ≠ i + 1 → j ≠ i - 1 →
        ∃ k₁ k₂ : Fin 5, s i k₁ = s j k₂) →
      Function.Injective w ∧
      (∀ i : ZMod 11, s i 4 = s (i - 2) 4) ∧
      ∃ pStar : V, (∀ i : ZMod 11, s i 4 = pStar) ∧
        (∀ i : ZMod 11, D.adj pStar (w i)) ∧
        11 ≤ DATG.Core.DirectedConnectivity.outDeg D pStar) ∧
    (∃ (D : DATG.Core.Coverage.Digraph (Fin 56)) (w : ZMod 11 → Fin 56)
        (s : ZMod 11 → Fin 5 → Fin 56) (pStar : Fin 56),
      DATG.Core.SPaths.IsOriented D ∧
      DATG.Targets.BT.K4TriangleFreeMiracle.HasDirectedGirth D 6 ∧
      (∀ i : ZMod 11, D.adj (w i) (w (i + 1)) ∧ D.adj (w i) (w (i + 2))) ∧
      (∀ i : ZMod 11, D.adj (w (i - 2)) (s i 0)) ∧
      (∀ i : ZMod 11,
        D.adj (s i 0) (s i 1) ∧ D.adj (s i 1) (s i 2) ∧
        D.adj (s i 2) (s i 3) ∧ D.adj (s i 3) (s i 4)) ∧
      (∀ i : ZMod 11, D.adj (s i 4) (w (i - 2))) ∧
      (∀ i : ZMod 11, ∀ k : Fin 5, D.adj (s i k) (w i)) ∧
      (∀ i j : ZMod 11, j ≠ i → j ≠ i + 1 → j ≠ i - 1 →
        ∃ k₁ k₂ : Fin 5, s i k₁ = s j k₂) ∧
      (∀ i : ZMod 11, s i 4 = pStar) ∧
      DATG.Core.DirectedConnectivity.outDeg D pStar = 11)) ∧
  -- (5) Target BT/K4GirthSixCollapse: all-N elimination of K4Rotation Alternative 3 (dichotomy)
  (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe H 6 →
      (∀ x : Fin N, DATG.Core.InCyclePacking.AcyclicOn H (DATG.Core.SPaths.outNeighbors H x)) →
      ∀ {A : List (Fin N)}, DATG.Core.DirectedConnectivity.IsDirCycle H A →
      (∃ B : List (Fin N), DATG.Core.SelectedCycleRotation.IsAdmissibleCycle H 6 A B) →
      ∃ (f : Fin N → Fin N) (C : Fin N → List (Fin N)),
        (∀ y : Fin N, DATG.Core.SPaths.IsInducedDirCycle H (C y) ∧ (C y).length = 6 ∧
          ∀ u ∈ C y, H.adj u y) ∧
        (∀ x : Fin N, f x ∈ DATG.Core.SPaths.outNeighbors H x ∧
          (∀ w ∈ DATG.Core.SPaths.outNeighbors H x, ¬ H.adj w (f x)) ∧
          ∀ y ∈ DATG.Core.SPaths.outNeighbors H x, x ∈ C y ↔ y ≠ f x) ∧
        ((∃ B : List (Fin N), DATG.Core.SelectedCycleRotation.IsAdmissibleCycle H 6 A B ∧
            DATG.Core.SelectedCycleRotation.unselectedCount f B = 0) ∨
         (∃ B : List (Fin N), DATG.Core.SelectedCycleRotation.IsAdmissibleCycle H 6 A B ∧
           (∀ B', DATG.Core.SelectedCycleRotation.IsAdmissibleCycle H 6 A B' →
             DATG.Core.SelectedCycleRotation.unselectedCount f B ≤
               DATG.Core.SelectedCycleRotation.unselectedCount f B') ∧
           ∃ x w : Fin N, (x, w) ∈ DATG.Core.SelectedCycleRotation.cycleSteps B ∧
             w = f x ∧ ∃ a ∈ A, ∃ q ∈ C w, H.adj a q))) ∧
  -- (6) Target BT/K4GirthSixCollapse: girth-6 high-hitter budgets (m = 0, 1) & girth-drop law
  ((∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe H 6 →
      (∀ x : Fin N, DATG.Core.InCyclePacking.AcyclicOn H (DATG.Core.SPaths.outNeighbors H x)) →
      ∀ (f : Fin N → Fin N),
      (∀ x : Fin N, f x ∈ DATG.Core.SPaths.outNeighbors H x ∧
        ∀ w ∈ DATG.Core.SPaths.outNeighbors H x, ¬ H.adj w (f x)) →
      ∀ {B : List (Fin N)}, DATG.Core.DirectedConnectivity.IsDirCycle H B → B.length = 6 →
      DATG.Core.SelectedCycleRotation.unselectedCount f B = 0 →
      let S5 : Finset (Fin N) := (Finset.univ \ B.toFinset).filter fun z =>
        (DATG.Core.SPaths.outNeighbors H z ∩ B.toFinset).card = 5
      let S4 : Finset (Fin N) := (Finset.univ \ B.toFinset).filter fun z =>
        (DATG.Core.SPaths.outNeighbors H z ∩ B.toFinset).card = 4
      (∀ z : Fin N, (DATG.Core.SPaths.outNeighbors H z ∩ B.toFinset).card ≤ 5) ∧
      4 * S5.card + 2 * S4.card ≤ 6) ∧
    (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe H 6 →
      (∀ x : Fin N, DATG.Core.InCyclePacking.AcyclicOn H (DATG.Core.SPaths.outNeighbors H x)) →
      ∀ (f : Fin N → Fin N),
      (∀ x : Fin N, f x ∈ DATG.Core.SPaths.outNeighbors H x ∧
        ∀ w ∈ DATG.Core.SPaths.outNeighbors H x, ¬ H.adj w (f x)) →
      ∀ {B : List (Fin N)}, DATG.Core.DirectedConnectivity.IsDirCycle H B → B.length = 6 →
      DATG.Core.SelectedCycleRotation.unselectedCount f B = 1 →
      let S5 : Finset (Fin N) := (Finset.univ \ B.toFinset).filter fun z =>
        (DATG.Core.SPaths.outNeighbors H z ∩ B.toFinset).card = 5
      let S4 : Finset (Fin N) := (Finset.univ \ B.toFinset).filter fun z =>
        (DATG.Core.SPaths.outNeighbors H z ∩ B.toFinset).card = 4
      3 * S5.card + S4.card ≤ 5) ∧
    (∀ {V : Type u} {H : DATG.Core.Coverage.Digraph V} {g : ℕ},
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe H g →
      ∀ {z v : V}, H.adj z v →
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe
        (DATG.Core.SPaths.contractArcOutPruned H z v) (g - 1))) ∧
  -- (7) Target BT/K4GirthSixCollapse: girth-5 zero-entrance-to-I_D(z) miracle & 2-step contraction
  ((∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe H 5 →
      ∀ {C : List (Fin N)}, DATG.Core.DirectedConnectivity.IsDirCycle H C → C.length = 5 →
      let S : Finset (Fin N) := C.toFinset
      let R : Finset (Fin N) := Finset.univ \ S
      let U5 : Finset (Fin N) := R.filter fun z =>
        (DATG.Core.SPaths.outNeighbors H z ∩ S).card = 5
      let U4 : Finset (Fin N) := R.filter fun z =>
        (DATG.Core.SPaths.outNeighbors H z ∩ S).card = 4
      U5.card ≤ 3 ∧
      DATG.Core.InCyclePacking.AcyclicOn H U5 ∧
      5 * U5.card + U4.card ≤ 15 ∧
      U4.card ≤ 15 - 5 * U5.card ∧
      (∀ z ∈ U4 ∪ U5, ∀ a ∈ C, ∀ p ∈ DATG.Core.SPaths.inNeighbors H z, ¬ H.adj a p) ∧
      (∀ z ∈ U5, ∀ x : Fin N, (x ∈ C ∨ x ∈ DATG.Core.SPaths.outNeighbors H z \ S) →
        (∀ p ∈ DATG.Core.SPaths.inNeighbors H z, ¬ H.adj x p) ∧
        (∀ Cz : List (Fin N), (∀ p ∈ Cz, H.adj p z) →
          ∀ w : Fin N, (∃ p ∈ Cz, H.adj w p) → ¬ H.adj x w)) ∧
      (∀ z ∈ U4 ∪ U5, ∀ v ∈ DATG.Core.SPaths.outNeighbors H z \ S,
        ((DATG.Core.SPaths.inNeighbors H z ∩ DATG.Core.SPaths.inNeighbors H v ∩ R).filter
          fun p => (DATG.Core.SPaths.outNeighbors H p ∩ S).card = 4).card ≤ 5 ∧
        ((DATG.Core.SPaths.inNeighbors H z ∩ DATG.Core.SPaths.inNeighbors H v ∩ R).filter
          fun p => (DATG.Core.SPaths.outNeighbors H p ∩ S).card = 3).card ≤ 10)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {H : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented H →
      DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe H 5 →
      ∀ {z₁ z₂ : V} (hne12 : z₁ ≠ z₂),
      (DATG.Core.DirectedConnectivity.outDeg H z₁ = 2 ∨
        DATG.Core.DirectedConnectivity.outDeg H z₁ = 3) →
      (DATG.Core.DirectedConnectivity.outDeg H z₂ = 2 ∨
        DATG.Core.DirectedConnectivity.outDeg H z₂ = 3) →
      DATG.Core.InCyclePacking.HasInCycle H z₁ → DATG.Core.InCyclePacking.HasInCycle H z₂ →
      ¬ H.adj z₂ z₁ →
      ∃ v₁ : V, H.adj z₁ v₁ ∧
        let H₁ := DATG.Core.SPaths.contractArcOutPruned H z₁ v₁
        DATG.Core.SPaths.IsOriented H₁ ∧
        DATG.Targets.BT.K4TriangleFreeMiracle.MinCycleLenGe H₁ 4 ∧
        (∀ k : ℕ, DATG.Core.SPaths.HasDisjointDirCycles H₁ k →
          DATG.Core.SPaths.HasDisjointDirCycles H k) ∧
        (∀ q : {w : V // w ≠ z₁}, DATG.Core.InCyclePacking.HasInCycle H q.1 →
          DATG.Core.InCyclePacking.HasInCycle H₁ q) ∧
        (v₁ ≠ z₂ →
          let z₂' : {w : V // w ≠ z₁} := ⟨z₂, hne12.symm⟩
          ∃ v₂ : {w : V // w ≠ z₁}, H₁.adj z₂' v₂ ∧
            let H₂ := DATG.Core.SPaths.contractArcOutPruned H₁ z₂' v₂
            DATG.Core.SPaths.IsOriented H₂ ∧
            (∀ k : ℕ, DATG.Core.SPaths.HasDisjointDirCycles H₂ k →
              DATG.Core.SPaths.HasDisjointDirCycles H k) ∧
            (∀ q : {w : {x : V // x ≠ z₁} // w ≠ z₂'},
              DATG.Core.InCyclePacking.HasInCycle H q.1.1 →
              DATG.Core.InCyclePacking.HasInCycle H₂ q)))) ∧
  -- (8) Target BT/K4GirthSixCollapse: girth-4 exact 2-step magic contraction & triangle-rescue
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {H : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented H → DATG.Core.InCyclePacking.IsTriangleFree H →
      ∀ {z₁ z₂ : V} (hne12 : z₁ ≠ z₂),
      DATG.Core.DirectedConnectivity.outDeg H z₂ = 3 →
      DATG.Core.InCyclePacking.HasInCycle H z₁ → DATG.Core.InCyclePacking.HasInCycle H z₂ →
      ¬ H.adj z₂ z₁ →
      ∀ {v₁ : V}, H.adj z₁ v₁ →
      (∀ q : {w : V // w ≠ z₁}, DATG.Core.InCyclePacking.HasInCycle H q.1 →
        DATG.Core.InCyclePacking.HasInCycle (DATG.Core.SPaths.contractArcOutPruned H z₁ v₁) q) →
      let H₁ := DATG.Core.SPaths.contractArcOutPruned H z₁ v₁
      let z₂' : {w : V // w ≠ z₁} := ⟨z₂, hne12.symm⟩
      (v₁ = z₂ →
        DATG.Core.DirectedConnectivity.outDeg H₁ z₂' = 3 ∧
        DATG.Core.InCyclePacking.AcyclicOn H₁ (DATG.Core.SPaths.outNeighbors H₁ z₂') ∧
        ∀ v₂ : {w : V // w ≠ z₁}, H₁.adj z₂' v₂ →
          (DATG.Core.SPaths.IsOriented (DATG.Core.SPaths.contractArcOutPruned H₁ z₂' v₂) ↔
            ¬ ∃ q : V, H.adj z₂ v₂.1 ∧ H.adj v₂.1 q ∧ H.adj q z₁ ∧ H.adj z₁ z₂)) ∧
      (H.adj z₂ v₁ →
        (∀ u : {w : V // w ≠ z₁}, H₁.adj z₂' u →
          DATG.Core.SPaths.IsOriented (DATG.Core.SPaths.contractArcOutPruned H₁ z₂' u)) ∧
        ∃ v₂ : {w : V // w ≠ z₁}, H₁.adj z₂' v₂ ∧
          let H₂ := DATG.Core.SPaths.contractArcOutPruned H₁ z₂' v₂
          DATG.Core.SPaths.IsOriented H₂ ∧
          (∀ k : ℕ, DATG.Core.SPaths.HasDisjointDirCycles H₂ k →
            DATG.Core.SPaths.HasDisjointDirCycles H k) ∧
          (∀ q : {w : {x : V // x ≠ z₁} // w ≠ z₂'},
            DATG.Core.InCyclePacking.HasInCycle H q.1.1 →
            DATG.Core.InCyclePacking.HasInCycle H₂ q)) ∧
      (v₁ ≠ z₂ → ¬ H.adj z₂ v₁ →
        DATG.Core.DirectedConnectivity.outDeg H₁ z₂' = 3 ∧
        DATG.Core.InCyclePacking.AcyclicOn H₁ (DATG.Core.SPaths.outNeighbors H₁ z₂') ∧
        ∃ v₂ : {w : V // w ≠ z₁}, H₁.adj z₂' v₂ ∧
          let H₂ := DATG.Core.SPaths.contractArcOutPruned H₁ z₂' v₂
          (DATG.Core.SPaths.IsOriented H₂ ↔
            ¬ (H.adj z₂ v₂.1 ∧ H.adj v₂.1 z₁ ∧ H.adj z₁ v₁ ∧ H.adj v₁ z₂)) ∧
          (¬ (H.adj z₂ v₂.1 ∧ H.adj v₂.1 z₁ ∧ H.adj z₁ v₁ ∧ H.adj v₁ z₂) →
            DATG.Core.SPaths.IsOriented H₂ ∧
            (∀ k : ℕ, DATG.Core.SPaths.HasDisjointDirCycles H₂ k →
              DATG.Core.SPaths.HasDisjointDirCycles H k) ∧
            (∀ q : {w : {x : V // x ≠ z₁} // w ≠ z₂'},
              DATG.Core.InCyclePacking.HasInCycle H q.1.1 →
              DATG.Core.InCyclePacking.HasInCycle H₂ q)))) ∧
  -- (9) Target BT/K4BoundedDamage: bounded-damage triangle deletion & triangle-free double-count
  ((∀ {N : ℕ} {D : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N D →
      ∀ {t₀ t₁ t₂ : Fin N}, DATG.Core.InCyclePacking.IsDirTriangle D t₀ t₁ t₂ →
      let T : Finset (Fin N) := {t₀, t₁, t₂}
      let R : Finset (Fin N) := Finset.univ \ T
      let H : DATG.Core.Coverage.Digraph {v : Fin N // v ∈ R} := D.induce R
      let B : Finset {v : Fin N // v ∈ R} := Finset.univ.filter fun v => ∃ t ∈ T, D.adj t v.1
      let r : {v : Fin N // v ∈ R} → ℕ := fun v => (T.filter fun t => D.adj t v.1).card
      Nonempty {v : Fin N // v ∈ R} ∧
      DATG.Targets.BT.K4BoundedDamage.IsBoundedDamage H B r ∧
      ¬ DATG.Core.SPaths.HasDisjointDirCycles H 3 ∧
      ∑ v ∈ B, r v = 18 ∧
      B.card ≤ 18) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {H : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented H → DATG.Core.InCyclePacking.IsTriangleFree H →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles H 3 →
      ∀ {B : Finset V},
      (∀ v : V, v ∉ B → 1 ≤ DATG.Core.DirectedConnectivity.outDeg H v) →
      (∀ u v : V, H.adj u v → (u ∉ B ∨ v ∉ B) → ∃ p : V, H.adj p u ∧ H.adj p v) →
      ∀ (C : V → List V),
      (∀ y : V, y ∉ B → DATG.Core.SPaths.IsInducedDirCycle H (C y) ∧ ∀ x ∈ C y, H.adj x y) →
      let U : Finset V := Finset.univ \ B
      let U₀ : Finset V := U.filter fun v => ∀ x ∈ C v, x ∉ B
      let U₁ : Finset V := U \ U₀
      let eU₁B : ℕ := ∑ z ∈ U₁, (B.filter fun w => H.adj z w).card
      let S : ℕ := ∑ y ∈ U₁, ((C y).toFinset ∩ B).card
      5 * U.card + eU₁B ≤ (∑ z ∈ U, DATG.Core.DirectedConnectivity.outDeg H z) + U₁.card + S ∧
      U₁.card + S ≤ 2 * S ∧
      2 * S ≤ 2 * ∑ w ∈ B, (U.filter fun u => H.adj w u).card ∧
      (∑ z ∈ U, ((5 : ℤ) - (DATG.Core.DirectedConnectivity.outDeg H z : ℤ))) + (eU₁B : ℤ) ≤
        (U₁.card : ℤ) + (S : ℤ))) ∧
  -- (10) Target BT/K4BoundedDamage: zero-exception ≤7-to-5, budgeted Hall 2Δ ≤ |L|, & H_30 witness
  ((∀ {S : Type u} {P : Type v} [Fintype S] [DecidableEq S] [DecidableEq P],
      2 ≤ Fintype.card S →
      ∀ (tgt : S → Finset P) (x₀ : S), (tgt x₀).card ≤ 7 →
      ∀ (Req : Finset (Finset P)), (∀ r ∈ Req, r.card = 2) →
      ∀ (elig : Finset P → Finset S),
      (∀ r ∈ Req, (elig r).Nonempty) →
      (∀ r ∈ Req, ∀ x ∈ elig r, r ⊆ tgt x) →
      Req.card = 2 * Fintype.card S + 1 →
      (∀ Y : Finset S, Y.Nonempty → Y ≠ Finset.univ →
        (Req.filter fun r => elig r ⊆ Y).card ≤ 2 * Y.card - 1) →
      ∃ assign : {r : Finset P // r ∈ Req} → S,
        (∀ r, assign r ∈ elig r.1) ∧
        ∀ x : S, ((Finset.univ.filter fun r => assign r = x).biUnion fun r => r.1).card ≤ 5) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {H : DATG.Core.Coverage.Digraph V},
      DATG.Core.SPaths.IsOriented H → DATG.Core.SPaths.IsArcDominated H →
      DATG.Core.InCyclePacking.IsTriangleFree H →
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg H v) →
      ∀ {Δ : ℕ},
      (∀ S : Finset V, S ⊆ (Finset.univ.filter fun v : V =>
          6 ≤ DATG.Core.DirectedConnectivity.outDeg H v) →
        ((DATG.Core.DirectedConnectivity.arcFinset H).filter fun e =>
          DATG.Core.SPaths.inNeighbors H e.1 ∩ DATG.Core.SPaths.inNeighbors H e.2 ⊆ S).card ≤
          2 * S.card + Δ) →
      1 ≤ (Finset.univ.filter fun v : V => DATG.Core.DirectedConnectivity.outDeg H v = 4).card →
      2 * Δ ≤ (Finset.univ.filter fun v : V => DATG.Core.DirectedConnectivity.outDeg H v = 4).card →
      DATG.Core.SPaths.HasDisjointDirCycles H 3) ∧
    (DATG.Core.SPaths.IsOriented DATG.Targets.BT.K4BoundedDamage.h30Digraph ∧
      DATG.Core.InCyclePacking.IsTriangleFree DATG.Targets.BT.K4BoundedDamage.h30Digraph ∧
      DATG.Core.SPaths.IsArcDominated DATG.Targets.BT.K4BoundedDamage.h30Digraph ∧
      DATG.Core.InCyclePacking.IsKStrong DATG.Targets.BT.K4BoundedDamage.h30Digraph 3 ∧
      ¬ DATG.Core.InCyclePacking.HasDirBiclique DATG.Targets.BT.K4BoundedDamage.h30Digraph 3 3 ∧
      (∀ v : Fin 30, 4 ≤ DATG.Core.DirectedConnectivity.outDeg
        DATG.Targets.BT.K4BoundedDamage.h30Digraph v) ∧
      (Finset.univ.filter fun v : Fin 30 =>
        DATG.Core.DirectedConnectivity.outDeg
          DATG.Targets.BT.K4BoundedDamage.h30Digraph v = 4).card = 5 ∧
      ∑ v : Fin 30, DATG.Core.DirectedConnectivity.outDeg
        DATG.Targets.BT.K4BoundedDamage.h30Digraph v = 190 ∧
      (∀ u v : Fin 30, DATG.Targets.BT.K4BoundedDamage.h30Digraph.adj u v →
        ∃ z : Fin 30,
          DATG.Core.DirectedConnectivity.outDeg
            (DATG.Core.EndpointAssignment.prunedDigraph
              DATG.Targets.BT.K4BoundedDamage.h30Digraph
              (DATG.Core.EndpointAssignment.least_closed_deletions
                DATG.Targets.BT.K4BoundedDamage.h30Digraph {(u, v)})) z < 4) ∧
      (¬ ∃ D' : DATG.Core.Coverage.Digraph (Fin 30),
        (∀ u v : Fin 30, D'.adj u v → DATG.Targets.BT.K4BoundedDamage.h30Digraph.adj u v) ∧
        DATG.Core.SPaths.IsArcDominated D' ∧
        (∀ v : Fin 30, 4 ≤ DATG.Core.DirectedConnectivity.outDeg D' v) ∧
        ∑ v : Fin 30, DATG.Core.DirectedConnectivity.outDeg D' v < 5 * 30) ∧
      DATG.Core.SPaths.HasDisjointDirCycles DATG.Targets.BT.K4BoundedDamage.h30Digraph 3)) ∧
  -- (11) Target BT/K4BoundedDamage: ν_Δ = 2 bad-row cap & (3, 2) exchange dichotomy
  ((∀ {N : ℕ} {D : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N D →
      ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : Fin N},
      DATG.Core.InCyclePacking.IsDirTriangle D a₁ a₂ a₃ →
      DATG.Core.InCyclePacking.IsDirTriangle D b₁ b₂ b₃ →
      Disjoint ({a₁, a₂, a₃} : Finset (Fin N)) {b₁, b₂, b₃} →
      let A : Finset (Fin N) := {a₁, a₂, a₃}
      let B : Finset (Fin N) := {b₁, b₂, b₃}
      let P : Finset (Fin N) := A ∪ B
      let R : Finset (Fin N) := Finset.univ \ P
      let K : DATG.Core.Coverage.Digraph {v : Fin N // v ∈ R} := D.induce R
      let W : Finset (Fin N) :=
        DATG.Core.InCyclePacking.univPreds D A ∩ DATG.Core.InCyclePacking.univPreds D B
      let S_of : Fin N → Finset (Fin N) := fun p =>
        R.filter fun v => (P.filter fun x => D.adj v x) = P.erase p ∧ D.adj p v
      let S_A : Finset (Fin N) := A.biUnion S_of
      let S_B : Finset (Fin N) := B.biUnion S_of
      let S_bad : Finset (Fin N) := S_A ∪ S_B
      (∀ v : {x : Fin N // x ∈ R},
        1 ≤ DATG.Core.DirectedConnectivity.outDeg K v ∧
        (DATG.Core.DirectedConnectivity.outDeg K v = 1 ↔ v.1 ∈ W)) ∧
      (∀ v ∈ W ∪ S_bad, DATG.Targets.BT.K4InCycleStructure.OnTriangle D v) ∧
      (∀ v : {x : Fin N // x ∈ R}, v.1 ∉ W ∪ S_bad →
        3 ≤ DATG.Core.DirectedConnectivity.outDeg K v ∨
        (DATG.Core.DirectedConnectivity.outDeg K v = 2 ∧
          DATG.Core.InCyclePacking.HasInCycle K v)) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → W.card + (S_of p).card + (S_of q).card ≤ 3) ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → W.card + (S_of p).card + (S_of q).card ≤ 3) ∧
      2 * S_A.card + 3 * W.card ≤ 9 ∧
      2 * S_B.card + 3 * W.card ≤ 9 ∧
      (W.card = 3 → S_bad = ∅)) ∧
    (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      ∀ {s₀ : DATG.Targets.BT.K4BoundedDamage.LabTriPair N},
      DATG.Targets.BT.K4BoundedDamage.IsLabDisjPair H s₀ →
      (∃ s : DATG.Targets.BT.K4BoundedDamage.LabTriPair N,
        Relation.ReflTransGen (DATG.Targets.BT.K4BoundedDamage.SwapPair32 H) s₀ s ∧
        DATG.Targets.BT.K4BoundedDamage.IsLabDisjPair H s ∧
        (∀ (i : Fin 2) (j : Fin 3) (v : Fin N),
          ¬ DATG.Targets.BT.K4BoundedDamage.IsBadRow2 H s i j v) ∧
        1 ≤ (DATG.Core.InCyclePacking.univPreds H (DATG.Targets.BT.K4BoundedDamage.pairTriVerts s 0) ∩
             DATG.Core.InCyclePacking.univPreds H
               (DATG.Targets.BT.K4BoundedDamage.pairTriVerts s 1)).card ∧
        (DATG.Core.InCyclePacking.univPreds H (DATG.Targets.BT.K4BoundedDamage.pairTriVerts s 0) ∩
         DATG.Core.InCyclePacking.univPreds H
           (DATG.Targets.BT.K4BoundedDamage.pairTriVerts s 1)).card ≤ 3) ∨
      (∃ C : Finset (DATG.Targets.BT.K4BoundedDamage.LabTriPair N),
        DATG.Targets.BT.K4BoundedDamage.IsTerminalPairExchangeSCC H C ∧
        (∃ s ∈ C, Relation.ReflTransGen (DATG.Targets.BT.K4BoundedDamage.SwapPair32 H) s₀ s) ∧
        (∀ p ∈ DATG.Targets.BT.K4BoundedDamage.pairChangePos C,
          ∃ c : List (Fin N), DATG.Core.DirectedConnectivity.IsDirCycle H c ∧
            ∀ v ∈ c, v ∈ DATG.Targets.BT.K4BoundedDamage.pairOccSet C p) ∧
        (∀ w ∈ DATG.Targets.BT.K4BoundedDamage.pairChangeVerts C,
          (DATG.Core.SPaths.inNeighbors H w ∩
            DATG.Targets.BT.K4BoundedDamage.pairFixedVerts C).card ≤ 1) ∧
        (∀ (i : Fin 2) (j : Fin 3) (f : Fin N), (∀ s ∈ C, s i j = f) →
          ((i, j + 1) ∈ DATG.Targets.BT.K4BoundedDamage.pairFixedPos C →
            DATG.Core.SPaths.outNeighbors H f ∩
              DATG.Targets.BT.K4BoundedDamage.pairChangeVerts C = ∅) ∧
          ((i, j + 1) ∈ DATG.Targets.BT.K4BoundedDamage.pairChangePos C →
            DATG.Core.SPaths.outNeighbors H f ∩
              DATG.Targets.BT.K4BoundedDamage.pairChangeVerts C =
              DATG.Targets.BT.K4BoundedDamage.pairOccSet C (i, j + 1)))))) ∧
  -- (12) Target BT/K4BoundedDamage: ν_Δ = 3 extended Move-1+2 profile massacre & max-1 no-R-exit
  ((∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      ∀ {C : Finset (DATG.Targets.BT.K4TriangleExchange.LabTriTriple N)},
      DATG.Targets.BT.K4BoundedDamage.IsTerminalExtExchangeSCC H C →
      ((DATG.Targets.BT.K4TriangleExchange.fixedVerts C).card ≤ 4 →
        ∀ i : Fin 3, (Finset.univ.filter fun j : Fin 3 =>
          (i, j) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C).card ≤ 1) ∧
      (∀ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
        (∀ j : Fin 3, (i₁, j) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C) →
        (∀ j : Fin 3, (i₂, j) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C) →
        (∀ j : Fin 3, (i₀, j) ∈ DATG.Targets.BT.K4TriangleExchange.changePos C) → False) ∧
      (∀ i₀ i₁ i₂ j₀ : Fin 3, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
        (∀ j : Fin 3, (i₁, j) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C) →
        (∀ j : Fin 3, (i₂, j) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C) →
        (i₀, j₀) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C →
        (i₀, j₀ + 1) ∈ DATG.Targets.BT.K4TriangleExchange.changePos C →
        (i₀, j₀ + 2) ∈ DATG.Targets.BT.K4TriangleExchange.changePos C → False) ∧
      (∀ i₀ i₁ i₂ j₁ : Fin 3, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
        (∀ j : Fin 3, (i₀, j) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C) →
        (i₁, j₁) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C →
        (i₁, j₁ + 1) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C →
        (i₁, j₁ + 2) ∈ DATG.Targets.BT.K4TriangleExchange.changePos C →
        (∀ j : Fin 3, (i₂, j) ∈ DATG.Targets.BT.K4TriangleExchange.changePos C) → False) ∧
      (∀ i₀ i₁ i₂ j₀ : Fin 3, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
        (∀ j : Fin 3, (i₁, j) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C) →
        (∀ j : Fin 3, (i₂, j) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C) →
        (i₀, j₀) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C →
        (i₀, j₀ + 1) ∈ DATG.Targets.BT.K4TriangleExchange.fixedPos C →
        (i₀, j₀ + 2) ∈ DATG.Targets.BT.K4TriangleExchange.changePos C →
        DATG.Core.InCyclePacking.AcyclicOn H (DATG.Targets.BT.K4TriangleExchange.changeVerts C) ∧
        (∃ wstar ∈ DATG.Targets.BT.K4TriangleExchange.changeVerts C,
          ∃ s ∈ C, DATG.Targets.BT.K4BoundedDamage.IsMove2Sink H s i₀ (j₀ + 1) wstar) ∧
        (DATG.Targets.BT.K4TriangleExchange.changeVerts C).card ≤ 5 ∧
        ((∀ w ∈ DATG.Targets.BT.K4TriangleExchange.changeVerts C,
            ∃ s ∈ C, DATG.Targets.BT.K4BoundedDamage.IsMove2Sink H s i₀ (j₀ + 1) w) →
          (DATG.Targets.BT.K4TriangleExchange.changeVerts C).card ≤ 3))) ∧
    (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      ∀ {s : DATG.Targets.BT.K4TriangleExchange.LabTriTriple N},
      DATG.Targets.BT.K4TriangleExchange.IsLabDisjTriple H s →
      ∀ i : Fin 3,
      ((DATG.Targets.BT.K4TriangleExchange.triVerts s i).filter fun x =>
        ∀ v : Fin N, v ∉ DATG.Targets.BT.K4TriangleExchange.tripleVerts s → ¬ H.adj x v).card ≤ 1)) ∧
  -- (13) Target BT/K4BoundedDamage: ν_Δ = 3 (3, 3, 1) surviving-basin gate collapse
  (∀ {N : ℕ} {H : DATG.Core.Coverage.Digraph (Fin N)},
      DATG.Targets.BT.AllKSevenAndHighGirth.MinCEK4 N H →
      ∀ {s : DATG.Targets.BT.K4TriangleExchange.LabTriTriple N},
      DATG.Targets.BT.K4TriangleExchange.IsLabDisjTriple H s →
      (∀ v : Fin N, v ∉ DATG.Targets.BT.K4TriangleExchange.tripleVerts s →
        (∀ u : Fin N, u ∉ DATG.Targets.BT.K4TriangleExchange.tripleVerts s → ¬ H.adj v u) →
        DATG.Targets.BT.K4TriangleExchange.IsSink331 H s v) →
      let R : Finset (Fin N) := Finset.univ \ DATG.Targets.BT.K4TriangleExchange.tripleVerts s
      let K₀ : Finset (Fin N) := R.filter fun v => ∀ u ∈ R, ¬ H.adj v u
      ∃ Z : Fin 3 → Finset (Fin N),
        (∀ i : Fin 3, Z i ⊆ DATG.Targets.BT.K4TriangleExchange.triVerts s i ∪ R ∧
          (Z i).card ≤ 1 ∧
          ∀ p : List (Fin N), ∀ hne : p ≠ [],
            p.Nodup → DATG.Core.DirectedConnectivity.IsDirWalk H p →
            p.head hne ∈ DATG.Targets.BT.K4TriangleExchange.triVerts s i →
            (∀ u ∈ p.tail, u ∈ R) →
            p.getLast hne ∈ R ∩ DATG.Core.InCyclePacking.univPreds H
              (DATG.Targets.BT.K4TriangleExchange.triVerts s i) →
            ∃ z ∈ p, z ∈ Z i) ∧
        let Q : Finset (Fin N) := Z 0 ∪ Z 1 ∪ Z 2
        let M : Finset (Fin N) := (R \ Q).filter fun v =>
          ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
            (∃ t₁ : Fin N,
              DATG.Targets.BT.K4Rotation.IsSurvivingSinkType H s Q i₁ t₁ ∧
              DATG.Targets.BT.K4Rotation.ReachesInSet H (R \ Q) v t₁) ∧
            (∃ t₂ : Fin N,
              DATG.Targets.BT.K4Rotation.IsSurvivingSinkType H s Q i₂ t₂ ∧
              DATG.Targets.BT.K4Rotation.ReachesInSet H (R \ Q) v t₂)
        let B : Finset (Fin N) := Finset.univ \ (M ∪ Q)
        (M.Nonempty →
          Disjoint M K₀ ∧
          (∀ mstar ∈ M, (∀ m ∈ M, ¬ H.adj mstar m) →
            (∃ b₁ ∈ B ∩ R, ∃ b₂ ∈ B ∩ R, b₁ ≠ b₂ ∧ H.adj mstar b₁ ∧ H.adj mstar b₂ ∧
              ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
                (∃ t₁ : Fin N,
                  DATG.Targets.BT.K4Rotation.IsSurvivingSinkType H s Q i₁ t₁ ∧
                  DATG.Targets.BT.K4Rotation.ReachesInSet H (R \ Q) b₁ t₁) ∧
                (∃ t₂ : Fin N,
                  DATG.Targets.BT.K4Rotation.IsSurvivingSinkType H s Q i₂ t₂ ∧
                  DATG.Targets.BT.K4Rotation.ReachesInSet H (R \ Q) b₂ t₂)) ∧
            (Q ⊆ DATG.Targets.BT.K4TriangleExchange.tripleVerts s →
              (∀ v ∈ K₀, ¬ H.adj mstar v) ∧
              4 ≤ ((B ∩ R).filter fun b => H.adj mstar b).card)) ∧
          let Bdmg : Finset {v : Fin N // v ∈ B} :=
            Finset.univ.filter fun b => ∃ x ∈ Q ∪ M, H.adj x b.1
          let rB : {v : Fin N // v ∈ B} → ℕ := fun b =>
            if ∃ m ∈ M, H.adj m b.1 then 3 else (Q.filter fun q => H.adj q b.1).card
          DATG.Targets.BT.K4BoundedDamage.IsBoundedDamage (H.induce B) Bdmg rB ∧
          (∀ b : {v : Fin N // v ∈ B}, (∃ m ∈ M, H.adj m b.1) →
            DATG.Core.DirectedConnectivity.outDeg (H.induce B) b = 7)) ∧
        (∀ i₀ : Fin 3,
          (∀ v ∈ K₀, DATG.Targets.BT.K4TriangleExchange.triHitCount H s v i₀ = 1 ∧
            ∀ j : Fin 3, j ≠ i₀ → DATG.Targets.BT.K4TriangleExchange.triHitCount H s v j = 3) →
          ∀ j : Fin 3, j ≠ i₀ → (Z j).card = 1 ∧ Z j ⊆ R) ∧
        (∀ i₀ j₁ j₂ : Fin 3, i₀ ≠ j₁ → i₀ ≠ j₂ → j₁ ≠ j₂ →
          M = ∅ →
          Disjoint Q (DATG.Targets.BT.K4TriangleExchange.triVerts s j₁ ∪
            DATG.Targets.BT.K4TriangleExchange.triVerts s j₂) →
          let Asurv : Finset (Fin N) := (R \ Q).filter fun v =>
            ∃ t : Fin N, DATG.Targets.BT.K4Rotation.IsSurvivingSinkType H s Q i₀ t ∧
              DATG.Targets.BT.K4Rotation.ReachesInSet H (R \ Q) v t
          (∀ v ∈ Asurv, ∃ t ∈ DATG.Targets.BT.K4TriangleExchange.triVerts s i₀, H.adj t v) ∧
          Asurv.card ≤ 18 ∧
          (∀ (j : Fin 3) (sv : Fin N), sv ∈ R \ Q →
            DATG.Targets.BT.K4BoundedDamage.IsMove2Sink H s i₀ j sv →
            ∀ u ∈ DATG.Core.InCyclePacking.univPreds H {s i₀ (j + 2), s i₀ j, sv} \ Q,
              u ∈ Asurv ∧ H.adj (s i₀ (j + 1)) u ∧
              DATG.Core.InCyclePacking.IsDirTriangle H (s i₀ j) (s i₀ (j + 1)) u) ∧
          (∀ (j₀ : Fin 3) (v : Fin N),
            DATG.Targets.BT.K4Rotation.IsSurvivingSinkType H s Q i₀ v →
            H.adj v (s i₀ j₀) → ¬ H.adj (s i₀ (j₀ + 1)) v →
            ∃ Cv : List (Fin N), DATG.Core.SPaths.IsInducedDirCycle H Cv ∧
              (∀ x ∈ Cv, H.adj x v) ∧
              Cv.toFinset ∩ DATG.Targets.BT.K4TriangleExchange.tripleVerts s = {s i₀ (j₀ + 2)} ∧
              ((∃ t ∈ DATG.Targets.BT.K4TriangleExchange.triVerts s j₁ ∪
                    DATG.Targets.BT.K4TriangleExchange.triVerts s j₂, H.adj t (s i₀ (j₀ + 2))) ∨
               (∃ z ∈ Z j₁ ∪ Z j₂, z ∈ Cv ∧ H.adj z v)))) ∧
        ((∀ (i : Fin 3) (b : Fin N), b ∈ Z i → b ∈ K₀ →
          ∀ p : List (Fin N), ∀ hne : p ≠ [],
            p.Nodup → DATG.Core.DirectedConnectivity.IsDirWalk H p →
            p.head hne ∈ DATG.Targets.BT.K4TriangleExchange.triVerts s i →
            (∀ u ∈ p.tail, u ∈ R) →
            p.getLast hne ∈
              (R ∩ DATG.Core.InCyclePacking.univPreds H
                (DATG.Targets.BT.K4TriangleExchange.triVerts s i)).erase b → False) ∧
         (∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
          2 ≤ max (R ∩ DATG.Core.InCyclePacking.univPreds H
              (DATG.Targets.BT.K4TriangleExchange.triVerts s j₁)).card
            (R ∩ DATG.Core.InCyclePacking.univPreds H
              (DATG.Targets.BT.K4TriangleExchange.triVerts s j₂)).card))) ∧
  -- (14) Target BT/K4BoundedDamage: bounded-damage inclusion in k = 3 In-Cycle & cut classification
  ((∀ {V : Type u} [Fintype V] [DecidableEq V] {H : DATG.Core.Coverage.Digraph V}
      {B : Finset V} {r : V → ℕ},
      DATG.Targets.BT.K4BoundedDamage.IsBoundedDamage H B r →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles H 3 →
      DATG.Core.SPaths.IsOriented H ∧
      (∀ v : V, 4 ≤ DATG.Core.DirectedConnectivity.outDeg H v) ∧
      DATG.Core.InCyclePacking.InCycleAtDeg H 4 ∧
      ¬ DATG.Core.SPaths.HasDisjointDirCycles H 3 ∧
      (∀ v ∈ B, 5 ≤ DATG.Core.DirectedConnectivity.outDeg H v) ∧
      (Finset.univ.filter fun w : V => DATG.Core.DirectedConnectivity.outDeg H w = 4) ⊆
        Finset.univ \ B) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {H : DATG.Core.Coverage.Digraph V}
      {B : Finset V} {r : V → ℕ},
      DATG.Targets.BT.K4BoundedDamage.IsBoundedDamage H B r →
      ¬ DATG.Core.SPaths.HasDisjointDirCycles H 3 →
      (∀ u₀ : V, H.IsOutClosed (DATG.Core.DirectedConnectivity.scc H u₀) →
        DATG.Core.InCyclePacking.AcyclicOn H (Finset.univ \ DATG.Core.DirectedConnectivity.scc H u₀) ∧
        ∀ a ∈ Finset.univ \ DATG.Core.DirectedConnectivity.scc H u₀,
          (∀ u ∈ Finset.univ \ DATG.Core.DirectedConnectivity.scc H u₀, ¬ H.adj u a) → a ∈ B) ∧
      (∀ (q : V) (X Y : Finset V), X.Nonempty → Y.Nonempty →
        Disjoint X Y → q ∉ X → q ∉ Y → insert q (X ∪ Y) = Finset.univ →
        (∀ y ∈ Y, ∀ x ∈ X, ¬ H.adj y x) →
        DATG.Core.InCyclePacking.AcyclicOn H X ∧
        ∀ a ∈ X, (∀ u ∈ X, ¬ H.adj u a) → a ∈ B) ∧
      (∀ (Q X Y : Finset V), Q.card = 2 → X.Nonempty → Y.Nonempty →
        Disjoint X Y → Disjoint Q X → Disjoint Q Y → Q ∪ X ∪ Y = Finset.univ →
        (∀ y ∈ Y, ∀ x ∈ X, ¬ H.adj y x) →
        (DATG.Core.InCyclePacking.AcyclicOn H X ∧
          ∀ a ∈ X, (∀ u ∈ X, ¬ H.adj u a) → a ∈ B) ∨
        ((∀ K : List V, DATG.Core.SPaths.IsInducedDirCycle H K →
            (∀ v ∈ K, v ∈ X) → ∃ v ∈ K, v ∈ B) ∧
         3 ≤ (Y.filter fun w => DATG.Core.DirectedConnectivity.outDeg H w = 4 ∧ w ∉ B ∧
            Q ⊆ DATG.Core.SPaths.outNeighbors H w).card ∧
         ∃ w ∈ Y, DATG.Core.DirectedConnectivity.outDeg H w = 4 ∧ w ∉ B ∧
           Q ⊆ DATG.Core.SPaths.outNeighbors H w ∧
           ∃ cw : List V, DATG.Core.DirectedConnectivity.IsDirCycle H cw ∧
             (∀ v ∈ cw, H.adj v w) ∧ (∀ v ∈ cw, v ∈ X)))))

/-- Proof of **Bundle 23 (`DATG` v6.3 Intersecting Triangles Engine `#83` & Wall-1/Wall-2 All-`N`
BT Closures)**. -/
theorem datg_bundle_v63_intersecting_triangles_and_girth6_collapse :
    V63IntersectingTrianglesAndGirthSixCollapseSpec.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun hunif hint hno2 =>
        DATG.Core.IntersectingTriangles.intersecting_threeUniform_tau_three_kernel_le_seven
          hunif hint hno2,
      fun D hori hint hno2 =>
        DATG.Core.IntersectingTriangles.no_fin7_intersecting_orientation_tau_ge_three
          D hori hint hno2⟩
  · exact ⟨fun D hori hint =>
        DATG.Core.IntersectingTriangles.exists_finset_card_le_two_triangle_transversal_of_intersecting
          D hori hint,
      fun D hori hint =>
        DATG.Core.IntersectingTriangles.exists_two_vertex_triangle_transversal_of_intersecting
          D hori hint⟩
  · exact ⟨fun D hint _ _ hhit hTx hTy =>
        DATG.Core.IntersectingTriangles.intersecting_tau_two_four_way_classification
          D hint hhit hTx hTy,
      DATG.Core.IntersectingTriangles.paley7_fano_subfamily_control⟩
  · exact ⟨fun hg6 w s hring henter hstep hexit hin hinter =>
        DATG.Targets.BT.K4GirthSixCollapse.c11_one_two_universal_collapse_girth6
          hg6 w s hring henter hstep hexit hin hinter,
      DATG.Targets.BT.K4GirthSixCollapse.sharp_56_vertex_c11_girth6_witness⟩
  · intro N H hCE hg6 hacyc A hA hex
    exact DATG.Targets.BT.K4GirthSixCollapse.minCEK4_girth6_rotation_dichotomy
      hCE hg6 hacyc hA hex
  · exact ⟨fun hCE hg6 hacyc f hf _ hB hB6 hm0 =>
        DATG.Targets.BT.K4GirthSixCollapse.minCEK4_girth6_high_hitter_budget_m0
          hCE hg6 hacyc f hf hB hB6 hm0,
      fun hCE hg6 hacyc f hf _ hB hB6 hm1 =>
        DATG.Targets.BT.K4GirthSixCollapse.minCEK4_girth6_high_hitter_budget_m1
          hCE hg6 hacyc f hf hB hB6 hm1,
      fun hg _ _ hzv =>
        DATG.Targets.BT.K4GirthSixCollapse.contractArcOutPruned_girth_ge_sub_one hg hzv⟩
  · exact ⟨fun hCE hg5 _ hC hC5 =>
        DATG.Targets.BT.K4GirthSixCollapse.minCEK4_girth5_zero_entrance_to_inNeighbors
          hCE hg5 hC hC5,
      fun hori hg5 _ _ hne12 hd1 hd2 hinc1 hinc2 hno21 =>
        DATG.Targets.BT.K4GirthSixCollapse.minCEK4_girth5_two_step_magic_contraction
          hori hg5 hne12 hd1 hd2 hinc1 hinc2 hno21⟩
  · intro V _ _ H hori htf z₁ z₂ hne12 hd2 hinc1 hinc2 hno21 v₁ hz1v1 hinc_step1
    exact DATG.Targets.BT.K4GirthSixCollapse.two_step_magic_contraction_dichotomy_and_rescue
      hori htf hne12 hd2 hinc1 hinc2 hno21 hz1v1 hinc_step1
  · exact ⟨fun hCE _ _ _ htri =>
        DATG.Targets.BT.K4BoundedDamage.minCEK4_delete_triangle_isBoundedDamage hCE htri,
      fun hori htf hnu _ hdegU hdom_offB C hC_ind =>
        DATG.Targets.BT.K4BoundedDamage.bounded_damage_triangleFree_master_double_count
          hori htf hnu hdegU hdom_offB C hC_ind⟩
  · exact ⟨fun hm tgt x₀ hx₀ Req hreq2 elig helig_ne helig_sub hcard hslack =>
        DATG.Targets.BT.K4BoundedDamage.zero_exception_le7_to_5_assignment
          hm tgt x₀ hx₀ Req hreq2 elig helig_ne helig_sub hcard hslack,
      fun hori hdom htf hdeg _ hdefect hLpos hbudget =>
        DATG.Targets.BT.K4BoundedDamage.triangleFree_arcDominated_budgeted_hall_three_cycles
          hori hdom htf hdeg hdefect hLpos hbudget,
      DATG.Targets.BT.K4BoundedDamage.sharp_triangleFree_30_no_pruning⟩
  · exact ⟨fun hCE _ _ _ _ _ _ htA htB hdisj =>
        DATG.Targets.BT.K4BoundedDamage.minCEK4_nuTriTwo_bad_row_cap hCE htA htB hdisj,
      fun hCE _ hs₀ =>
        DATG.Targets.BT.K4BoundedDamage.minCEK4_nuTriTwo_exchange_dichotomy hCE hs₀⟩
  · exact ⟨fun hCE _ hC =>
        DATG.Targets.BT.K4BoundedDamage.minCEK4_nuTriThree_extended_profile_massacre hCE hC,
      fun hCE _ hs i =>
        DATG.Targets.BT.K4BoundedDamage.minCEK4_at_most_one_no_R_exit_in_triangle hCE hs i⟩
  · intro N H hCE s hs h331
    exact DATG.Targets.BT.K4BoundedDamage.minCEK4_sink331_gate_collapse hCE hs h331
  · exact ⟨fun hBD hnu =>
        DATG.Targets.BT.K4BoundedDamage.bounded_damage_nu_le_two_is_k3_incycle_ce hBD hnu,
      fun hBD hnu =>
        DATG.Targets.BT.K4BoundedDamage.bounded_damage_cut_classification hBD hnu⟩

/-- **DATG v6.3 Modular Master Showcase**: unified conjunction of `datg_v62_modular_showcase`
with Bundle 23 (`643` flagship theorems across `23` named domain bundles, all `83` Sovereign Core
engines, and all `7` Target pillars). -/
theorem datg_v63_modular_showcase :
    MinimaxCoverageSpec.{u, v, w} ∧ TUCutFlowMatroidsSpec.{u, v} ∧
    PlanarMatchingTreewidthSpec.{u, v} ∧ SpectralTracialRegularitySpec.{u, v} ∧
    TargetTuzaNLSpec.{u} ∧ TargetESQKSpec.{u, v} ∧ TargetSNCSpec.{u} ∧
    TargetWoodallSpec.{u, v} ∧ TargetCHSpec.{u, v} ∧ UpperHalfPlaneSpec.{u} ∧
    SignedTraversalMarkedMapsSpec.{u, v, w} ∧
    MultiGroupTransshipmentRootedSpec.{u, v, w} ∧
    ProfileSchurTuzaFrontierSpec.{u, v, w} ∧
    CoupledPivotInactiveTuzaSpec.{u, v, w} ∧
    TensorTypesContractionSpec.{u, v, w} ∧
    NibbleTournamentAsymFivePlanarSpec.{u, v} ∧
    DischargingFrontierBTAndRoundingSpec.{u, v} ∧
    V41ModularEnginesAndFrontierSpec.{u, v} ∧
    V50ClosingEnginesAndFrontierSpec.{u, v} ∧
    V60ModularEnginesAndFrontierSpec.{u} ∧
    V61PureAnalyticBTAndFourRegSpec.{u} ∧
    V62CoreStewEnginesAndClosuresSpec.{u, v} ∧
    V63IntersectingTrianglesAndGirthSixCollapseSpec.{u, v} :=
  ⟨datg_bundle_minimax_coverage, datg_bundle_tu_cutflow_matroids,
   datg_bundle_planar_matching_treewidth, datg_bundle_spectral_tracial_regularity,
   datg_bundle_target_tuza_nl, datg_bundle_target_es_qk, datg_bundle_target_snc,
   datg_bundle_target_woodall, datg_bundle_target_ch, datg_bundle_upper_half_plane,
   datg_bundle_signed_traversal_marked_maps,
   datg_bundle_multi_group_transshipment_rooted,
   datg_bundle_profile_schur_tuza_frontier,
   datg_bundle_coupled_pivot_inactive_tuza,
   datg_bundle_tensor_types_contraction,
   datg_bundle_nibble_tournament_asymfive_planar,
   datg_bundle_discharging_frontier_bt_and_rounding,
   datg_bundle_v41_modular_engines_and_frontier,
   datg_bundle_v50_closing_engines_and_frontier,
   datg_bundle_v60_modular_engines_and_frontier,
   datg_bundle_v61_pure_analytic_bt_and_four_reg,
   datg_bundle_v62_core_stew_engines_and_closures,
   datg_bundle_v63_intersecting_triangles_and_girth6_collapse⟩

end ModularV35Bundles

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

/-- Verification sentinel confirming `DATG.Core` (48 engines) and all seven populated `DATG.Targets`
pillars (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `BT`) load in `DATG` v4.0. -/
theorem datg_v40_seven_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready,
   DATG.Targets.SNC.snc_pillar_ready,
   (fun _ => trivial) (@DATG.Targets.BT.bermond_thomassen_k2.{0})⟩

/-- Verification sentinel confirming `DATG.Core` (55 engines) and all seven populated `DATG.Targets`
pillars (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `BT`) load in `DATG` v4.1. -/
theorem datg_v41_seven_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready,
   DATG.Targets.SNC.snc_pillar_ready,
   (fun _ => trivial) (@DATG.Targets.BT.ExactK3.bermond_thomassen_k3.{0})⟩

/-- Verification sentinel confirming `DATG.Core` (58 engines) and all seven populated `DATG.Targets`
pillars (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `BT`) load in `DATG` v5.0. -/
theorem datg_v50_seven_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready,
   DATG.Targets.SNC.snc_pillar_ready,
   (fun _ => trivial) (@DATG.Targets.BT.AllKSevenAndHighGirth.bermond_thomassen_k4_of_has_digon.{0})⟩

/-- Verification sentinel confirming `DATG.Core` (69 engines) and all seven populated `DATG.Targets`
pillars (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `BT`) load in `DATG` v6.0. -/
theorem datg_v60_seven_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready,
   DATG.Targets.SNC.snc_pillar_ready,
   (fun _ => trivial) (@DATG.Core.SymplecticTwoRelation.twoRelationIneq_proved.{0})⟩

/-- Verification sentinel confirming `DATG.Core` (71 engines) and all seven populated `DATG.Targets`
pillars (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `BT`) load in `DATG` v6.1. -/
theorem datg_v61_seven_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready,
   DATG.Targets.SNC.snc_pillar_ready,
   (fun _ => trivial) (@DATG.Core.FourRegArcDom.three_disjoint_cycles_of_four_outRegular_arcDominated.{0})⟩

/-- Verification sentinel confirming `DATG.Core` (82 engines) and all seven populated `DATG.Targets`
pillars (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `BT`) load in `DATG` v6.2. -/
theorem datg_v62_seven_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready,
   DATG.Targets.SNC.snc_pillar_ready,
   (fun _ => trivial) (@DATG.Core.RelationTransversals.exists_joint_hall_row.{0})⟩

/-- Verification sentinel confirming `DATG.Core` (83 engines) and all seven populated `DATG.Targets`
pillars (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `BT`) load in `DATG` v6.3. -/
theorem datg_v63_seven_pillars_loaded :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨DATG.Core.core_engines_loaded,
   DATG.Targets.CH.ch_skeleton_ready,
   DATG.Targets.ES.es_skeleton_ready,
   DATG.Targets.Woodall.woodall_skeleton_ready,
   DATG.Targets.NL.nl_skeleton_ready,
   DATG.Targets.Tuza.tuza_skeleton_ready,
   DATG.Targets.SNC.snc_pillar_ready,
   (fun _ => trivial) (@DATG.Core.IntersectingTriangles.exists_two_vertex_triangle_transversal_of_intersecting.{0})⟩

end DATG.Capstone
