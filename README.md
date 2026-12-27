# Directed Arithmetic Tensor Geometry (DATG)

A unified algebraic, analytic, and formal (**Lean 4.35.0** + exact-rational Python) research program developing **Directed Arithmetic Tensor Geometry (DATG)** as a sovereign mathematical framework for extremal directed combinatorics, asymmetric packing–covering games, discrete convexity, and non-normal operator inequalities.

Originating inside [`brielms/caccetta-haggkvist-lean`](https://github.com/brielms/caccetta-haggkvist-lean) (`DATG` branch), this repository strictly separates a **purified, maximum-generality formal core (`DATG.Core` — 14 general engines + `Bridges`, `53,427` LoC, `1,433` kernel theorems)** from an **extensible roster of target specializations (`DATG.Targets.*` — 6 populated pillars, `20,259` LoC, `215` theorems; `1,650` total verified theorems across `74,165` LoC)**, alongside the evolving **Universal DATG Treatise (`treatise/datg.pdf`, `303` pp.)**, three submission-ready standalone manuscripts (`papers/`), and zero-float exact-arithmetic verification suites (`studies/`).

---

## Purified `DATG.Core` — 14 Maximum-Generality Engines (`53,427` LoC · `1,433` Theorems)

Every `DATG.Core` module compiles under `-DwarningAsError=true` with `0` `sorry`, `0` `admit`, `0` `native_decide`, and `Lean.collectAxioms` strictly inside `[propext, Classical.choice, Quot.sound]` (`bad = 0`):

1. **[`DATG.Core.DPCG`](DATG/Core/DPCG.lean) (`4,077` LoC · `207` thms):** Finite von Neumann minimax, complementary slackness, Fulkerson/reciprocal packing–covering duality, Axiom `(OB)` bypass operadic substitution, minimal-failure strong-connectivity & primality metatheorem, and Weighted-Lorentzian = $\ell_\infty$–Burg zero-gap minimax + `Test LBW`.
2. **[`DATG.Core.GaloisResidual`](DATG/Core/GaloisResidual.lean) (`2,234` LoC · `71` thms):** Weighted closure-boundary submodularity, all-$q$ $k$-step Left-Galois Residual `QFree(q)` preservation ($H \mapsto (G \backslash H)^+$ universal $\mathrm{Ext}_q(G)$ endomorphism), full weighted saturation-contraction $\Phi_w(G \backslash H) \le \Phi_w(H)$, core integer- & real-weighted oriented second-neighborhood expansion, and all-$q$ weighted Seacrest–DATG `SubsetDeficit` + shell-contraction reduction.
3. **[`DATG.Core.HoleRotation`](DATG/Core/HoleRotation.lean) (`3,470` LoC · `132` thms):** Richardson asymmetric-DAG kernel theorem, universal hole-rotation & cyclic lap-rotation dynamics, zero-exception All-$k$ Asymmetric Hole-Rotation $k$-Coloring, Lovász $\frac45$-Brooks, Independent Support Principle, deficiency matching & all-$t$ localized trimming, and `HasFracAcyclicCover`.
4. **[`DATG.Core.Coverage`](DATG/Core/Coverage.lean) (`4,240` LoC · `107` thms):** Chvátal–Lovász quasi-kernel existence (1974), Landau's King theorem (1953) via Bilinear Energy Polarization, universal independent-set coverage floor, blow-up renormalization sandwich, localized trimming, hereditary renormalization bridge, and Quadruple Universal Strong-Prime Equivalence.
5. **[`DATG.Core.CutFlow`](DATG/Core/CutFlow.lean) (`5,519` LoC · `160` thms):** Birkhoff dicut indicator modularity, **Robbins (1939) Strong Orientation**, **Edmonds (1973) Disjoint Spanning Out-Arborescences** (self-contained via Lovász peeling), integral flow rounding, reversal duality, modular peeling, Gupta bipartite cover-index, tight-dicut & $k$-arc splitting, exact-ceiling circular $r$-flow $\lceil \tau/r \rceil$, and general clutter Period-$Q$ Ehrhart dilation + Sylvester–Frobenius collapse.
6. **[`DATG.Core.TotalUnimodularity`](DATG/Core/TotalUnimodularity.lean) (`2,037` LoC · `39` thms):** Full **Ghouila–Houri (1962)** equitable-row-signing iff, TU integral box-polytope optimality, Hahn–Banach strong LP duality, exact quadruple integral minimax ($\tau = \tau^* = \nu^* = \nu$), laminar cut TU, cross-free dicut TU, and concrete rooted directed tree **Tutte Network-Matrix TU**.
7. **[`DATG.Core.LucchesiYounger`](DATG/Core/LucchesiYounger.lean) (`2,470` LoC · `52` thms):** Cross-free uncrossing (real compactness & pure-`ℕ`), cross-free signed-cut TU, **Edmonds–Giles** submodular/supermodular flow integrality, **Frank** crossing-supermodular dual rounding, **Full Capacitated & Unweighted Lucchesi–Younger Min-Max Theorem (1978)** ($\tau_{\mathrm{dj}} = \nu_{\mathrm{dc}}$), unconditional fractional Woodall ($\nu^*_{\mathrm{dj}} = \tau_{\mathrm{dc}}$), and non-tight cross-free peeling.
8. **[`DATG.Core.CombinatorialNullstellensatz`](DATG/Core/CombinatorialNullstellensatz.lean) (`1,384` LoC · `35` thms):** **Alon's Combinatorial Nullstellensatz (1999)** (Theorems I & II over arbitrary integral domains), Permanent Nonvanishing, Cauchy–Davenport, and **Alon–Tarsi (1992)** Eulerian-subgraph list-coloring theorem.
9. **[`DATG.Core.CyclePacking`](DATG/Core/CyclePacking.lean) (`7,083` LoC · `39` thms):** Self-contained **Directed Vertex Menger (Göring 2000)**, **Ai–Yi (Dec 2026)** sharp fractional directed-cycle packing ($\nu_{\mathrm{cyc}}^* = \tau_{\mathrm{fvs}}^* \ge (\delta^+ + 1)/2$), **`20×` sharpened non-uniform Lemma 4.1 ($\kappa = \frac{1}{100}$ via weighted-SNC peeling)**, **`480×` self-bootstrapped 1-vertex kernel ($\kappa(q) \to 0.24$, universal $25qr \le 38|V|$)**, golden-ratio $\vec C_3$-free bound, **Karp's Minimum Cycle Mean Tropical Duality (1978)**, and **Gallai–Milgram (1960)** (+ Rédei & Dilworth).
10. **[`DATG.Core.AdditiveStructure`](DATG/Core/AdditiveStructure.lean) (`2,560` LoC · `97` thms):** **Hamidoune's Isoperimetric Atom Method** (fragment uncrossing, $1$-atom disjointness dichotomy, VT atom partition, non-Abelian **Cayley Atom Subgroup Theorem**, & unconditional **Hamidoune 1981 VT & Cayley Girth–Out-Degree**), **Petridis–Plünnecke–Ruzsa** (+ Ruzsa triangle & Cayley reachBall bridge), and full **Kneser's Addition Theorem (1953)** (+ $h$-fold Kneser & Cauchy–Davenport).
11. **[`DATG.Core.SpectralPerron`](DATG/Core/SpectralPerron.lean) (`3,222` LoC · `100` thms):** **Perron–Frobenius** (irreducible & primitive, complex dominance, strict monotonicity, & Dobrushin rank-1 power convergence), exact **Collatz–Wielandt Minimax**, **Birkhoff–von Neumann** (+ extreme points & permanent positivity), **Sinkhorn–Knopp** total-support doubly-stochastic scaling & Schrödinger-bridge relative-entropy optimality, and `Coverage`/`TracialSOS`/`DPCG` bridges.
12. **[`DATG.Core.MatroidIntersection`](DATG/Core/MatroidIntersection.lean) (`3,478` LoC · `111` thms):** Finite matroids & polymatroids, **Edmonds's Matroid Intersection (1970)** (+ Kőnig, Spanning Arborescence, & Rado), **Edmonds's Matroid Union / Covering / Base-Packing (1965)** (+ Tutte–Nash-Williams tree packing), **Polymatroid Greedy & Integer/Real Polymatroid Intersection**, and `GaloisResidual`/`CutFlow`/`LucchesiYounger` bridges.
13. **[`DATG.Core.EntropicLLL`](DATG/Core/EntropicLLL.lean) (`2,640` LoC · `101` thms):** Finite **Asymmetric Lopsided Lovász Local Lemma** (+ sharp & `e·p·(d+1)≤1` symmetric LLL), **Shearer's Exact Independence-Polynomial Criterion (1985)** (both sufficiency & hard-core Möbius-inversion necessity), finite **Shannon Entropy** (chain rule, strong subadditivity, `DPCG` KL-divergence bridge, & `RealPolymatroid` submodularity), **Shearer's Entropy Lemma (1986)**, **Shearer Projection Counting**, and **Loomis–Whitney**.
14. **[`DATG.Core.TracialSOS`](DATG/Core/TracialSOS.lean) + [`TracialSOSSextic`](DATG/Core/TracialSOSSextic.lean) (`8,413` LoC · `148` thms):** Pure Hermitian/PSD spectral Jensen compression, exact symmetric cancellation, Rank-2 Grassmann-angle Loewner inequality, Cubic PSD ($x^3$), **Indefinite-Hermitian Quartic ($x^4$) & Zero-Diagonal Indefinite Sextic ($x^6$) Complex Frobenius-SOS** (exact equality rigidity), and block-diagonal + complex off-diagonal (`Loewner-Extractable` & `Schur-Decoupled`) `FENCHEL-EXACT` *(zero digraph assumptions)*.
15. **[`DATG.Core.Bridges`](DATG/Core/Bridges.lean) (`600` LoC · `33` thms):** Lossless canonical bijections (`dpcgEquivHR`, `dpcgEquivCov`, `hrEquivCov`), exact invariant preservation, and pure minimax–coverage equalities.

See [`DATG/CATALOG.md`](DATG/CATALOG.md) and [`DATG/Capstone.lean`](DATG/Capstone.lean) (`datg_core_master_showcase`) for the full verified manifest.

---

## Populated Target Pillars (`DATG.Targets.*` — `20,259` LoC · `215` Theorems)

| Target | Problem / Landmark | Lean Module(s) | LoC / Thms | Studies |
| :--- | :--- | :--- | ---: | :--- |
| **All-$q$ CH** | Caccetta–Häggkvist Conjecture (1978) *(open)* | [`DATG.Targets.CH`](DATG/Targets/CH.lean) + [`V2Strike`](DATG/Targets/CH/V2Strike.lean) | `1,489` / `43` | `studies/targets/ch/` |
| **ES-QK** | Erdős–Székely Small Quasi-Kernels (1976) *(open)* | [`DATG.Targets.ES`](DATG/Targets/ES.lean) + [`RenormalizationClosures`](DATG/Targets/ES/RenormalizationClosures.lean) + [`TotalBipartite`](DATG/Targets/ES/TotalBipartite.lean) + [`IndegreeFive`](DATG/Targets/ES/IndegreeFive.lean) | `15,146` / `110` | `studies/targets/es/` |
| **Woodall** | Woodall's Dicut–Dijoin Conjecture (1978) *(open)* | [`DATG.Targets.Woodall`](DATG/Targets/Woodall.lean) | `319` / `13` | `studies/targets/woodall/` |
| **Neumann-Lara** | Neumann-Lara Planar Dichromatic Conjecture (1985) *(open)* | [`DATG.Targets.NL`](DATG/Targets/NL.lean) | `1,476` / `2` | `studies/targets/nl/` |
| **Tuza** | Tuza's Triangle Packing–Covering Conjecture (1981) *(open)* | [`DATG.Targets.Tuza`](DATG/Targets/Tuza.lean) | `1,688` / `42` | `studies/targets/tuza/` |
| **SNC (Benchmark)** | Real-Weighted Seymour's Second Neighborhood Theorem *(solved 2026; zero-blowup DATG benchmark)* | [`DATG.Targets.SNC`](DATG/Targets/SNC.lean) | `141` / `5` | `studies/targets/snc/` |

---

## Manuscripts & Audits (`treatise/` & `papers/`)

- **[`papers/snc/galois_residuals_and_weighted_snc.pdf`](papers/snc/galois_residuals_and_weighted_snc.pdf) (`18` pp., `amsart`, 100% Lean-4.35-certified, submission-ready):** All-$q$ Left-Galois Residuals, Weighted Submodular-Hall Saturation, and a Zero-Blowup Formal Proof of Real-Weighted SNC.
- **[`papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf`](papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf) (`20` pp., `amsart`, submission-ready):** Planar Oriented $\vec{C}_3$-TU, Zero-4CT Weighted Undirected Planar Tuza, and Planar/Treewidth Neumann-Lara Bounds.
- **[`papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf`](papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf) (`19` pp., `amsart`, Lean-4.35-certified core + $\Delta^- \le 5$, $v_{\mathrm{QK}} \le \frac{19}{30}$, all-$c$ strong-prime, & $\Omega(n/(d^{1/3}\log(2d)))$, submission-ready):** Strong-Prime Renormalization, Low-Indegree Half-Bounds, and Total-Bipartite Slot-Burning for Erdős–Székely.
- **[`treatise/datg.pdf`](treatise/datg.pdf) (`303` pp., Parts I–IX):** Universal DATG Treatise (synced to all 14 purified DATG v2.0 engines, 6 target pillars, and late-2026 literature).
- Full 2026 literature novelty & referee triage: [`studies/core/neon25_literature_referee_audit/audit_report.md`](studies/core/neon25_literature_referee_audit/audit_report.md).

---

## Verification & Manual CI

- **Manual-only CI:** `.github/workflows/datg-ci.yml` runs **only on demand** via `workflow_dispatch` (`gh workflow run datg-ci.yml -f run_lean=true -f run_python=true -f run_paper=true`), never automatically on push.
- **Lean 4.35.0:** `3,419` build jobs, `0` warnings (`-DwarningAsError=true`), `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms; `Lean.collectAxioms` strictly in `[propext, Classical.choice, Quot.sound]` (`1,650` theorems, `bad=0`).
- **Exact-Arithmetic Replay (`tools/audit_zero_float.py`):** Python stdlib only (`int`, `fractions.Fraction`, `math`), AST-verified `0` floats, `0` complex literals, `0` raw `/` operators, `0` warnings (`-W error`), `0` `__pycache__` (`-B`).
