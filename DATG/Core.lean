import DATG.Core.DPCG
import DATG.Core.GaloisResidual
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.CutFlow
import DATG.Core.TotalUnimodularity
import DATG.Core.TracialSOS
import DATG.Core.Bridges

/-!
# DATG.Core — Sovereign Directed Arithmetic Tensor Geometry Kernel (7 Purified Engines + Bridges)

Unified root aggregator importing all seven maximum-generality `DATG.Core` engines plus the
canonical `Bridges` unification layer (`0` warnings under `-DwarningAsError=true`, zero proof
holes, `Lean.collectAxioms` strictly in `[propext, Classical.choice, Quot.sound]`).

All conjecture-specific specializations (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`) live in
`DATG.Targets.*`, keeping `DATG.Core` strictly at its widest natural level of abstraction:

1. `DATG.Core.DPCG`: Finite von Neumann minimax, complementary slackness, Fulkerson/reciprocal
   packing–covering duality, universal support-dependent bypass operadic substitution,
   minimal-failure strong-connectivity & primality metatheorem, & Weighted-Lorentzian =
   `ℓ_∞`–Burg zero-gap minimax + `Test LBW`.
2. `DATG.Core.GaloisResidual`: Weighted closure-boundary submodularity, all-`q` `k`-step
   Left-Galois Residual `QFree(q)` preservation (`H ↦ (G \ H)^+` universal `Ext_q(G)`
   endomorphism), full weighted saturation-contraction `Φ_w(G \ H) ≤ Φ_w(H)`, & all-`q`
   weighted Seacrest–DATG `SubsetDeficit` + shell-contraction reduction.
3. `DATG.Core.HoleRotation`: Richardson asymmetric-DAG kernel theorem, universal hole-rotation &
   cyclic lap-rotation dynamics, zero-exception all-`k` asymmetric hole-rotation `k`-coloring,
   Lovász `4/5`-Brooks, Independent Support Principle, deficiency matching & all-`t` localized
   trimming, and `HasFracAcyclicCover`.
4. `DATG.Core.Coverage`: Chvátal–Lovász quasi-kernel existence, Bilinear Energy Polarization &
   universal independent-set floor, Landau's King theorem, blow-up renormalization sandwich,
   localized trimming, hereditary renormalization bridge, & Quadruple Strong-Prime Equivalence.
5. `DATG.Core.CutFlow`: Birkhoff dicut indicator modularity, tight-dicut & `k`-arc splitting,
   bipartite dicut–independent-set duality, `st`-series–parallel `(min, +)` semiring laws,
   denominator-killing homogenization, Robbins (1939) strong orientation, integral flow rounding,
   reversal duality, modular peeling, Gupta bipartite cover-index, Edmonds (1973) disjoint
   spanning out-arborescence packing, exact-ceiling circular `r`-flow `⌈τ/r⌉` packer, & general
   clutter Period-`Q` Ehrhart dilation + Sylvester–Frobenius collapse.
6. `DATG.Core.TotalUnimodularity`: Full Ghouila–Houri equitable-row-signing iff, TU integral
   box-polytope optimality, Hahn–Banach strong LP duality, quadruple integral packing–covering
   minimax (`τ = τ* = ν* = ν`), laminar cut TU, cross-free dicut TU, & concrete rooted directed
   tree network-matrix TU.
7. `DATG.Core.TracialSOS`: Pure Hermitian/PSD spectral Jensen compression, exact symmetric
   cancellation `Esym`, exact rank-2 Grassmann-angle Loewner inequality, unconditional cubic
   PSD (`x³`) and indefinite-Hermitian quartic (`x⁴`) tracial SOS (+ block-diagonal equality),
   & exact block-diagonal `FENCHEL-EXACT` convex splitting + `(x)_+²` closure.
8. `DATG.Core.Bridges`: Lossless canonical bijections (`dpcgEquivHR`, `dpcgEquivCov`,
   `hrEquivCov`), exact invariant preservation, & pure minimax–coverage equalities.
-/

namespace DATG.Core

/-- Confirmation sentinel witnessing that all seven purified `DATG.Core` engines are loaded. -/
theorem core_engines_loaded : True := trivial

end DATG.Core
