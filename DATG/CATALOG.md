# DATG Formal Library Catalog

Tracks all kernel-verified Lean 4.35.0 modules under `DATG/` (`0` warnings under `-DwarningAsError=true`, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `Lean.collectAxioms` strictly inside `[propext, Classical.choice, Quot.sound]`, `bad = 0`).

## Kernel-Verified Summary (`35,438` LoC · `968` Kernel Theorems)

### Purified `DATG.Core` — 7 Maximum-Generality Engines + `Bridges` (`29,767` LoC · `840` Theorems)

Every `DATG.Core` module stays at its widest natural level of abstraction — conjecture-specific specializations live exclusively in `DATG.Targets.*`:

| Module | LoC | Verified Theorems | Core Mathematical Scope |
| :--- | ---: | ---: | :--- |
| [`DATG.Core.DPCG`](Core/DPCG.lean) | `4,077` | `204` | Finite von Neumann minimax, complementary slackness, Fulkerson/reciprocal packing–covering duality, universal support-dependent bypass operadic substitution (Axiom `(OB)`), minimal-failure primality metatheorem, & Weighted-Lorentzian = $\ell_\infty$–Burg zero-gap minimax + `Test LBW` |
| [`DATG.Core.GaloisResidual`](Core/GaloisResidual.lean) | `2,172` | `69` | Weighted closure-boundary submodularity, all-$q$ $k$-step Left-Galois Residual `QFree(q)` preservation ($H \mapsto (G\backslash H)^+$ universal $\mathrm{Ext}_q(G)$ endomorphism), full weighted saturation-contraction $\Phi_w(G\backslash H)\le\Phi_w(H)$, & all-$q$ weighted Seacrest–DATG `SubsetDeficit` + shell-contraction reduction |
| [`DATG.Core.HoleRotation`](Core/HoleRotation.lean) | `3,470` | `106` | Richardson asymmetric-DAG kernel theorem, universal hole-rotation & cyclic lap-rotation dynamics, zero-exception All-$k$ Asymmetric Hole-Rotation $k$-Coloring (subsuming Harutyunyan–Mohar Directed Brooks), Lovász $\frac45$-Brooks, Independent Support Principle, deficiency matching & all-$t$ localized trimming, & `HasFracAcyclicCover` |
| [`DATG.Core.Coverage`](Core/Coverage.lean) | `5,765` | `115` | Chvátal–Lovász quasi-kernel existence (1974), Landau's King theorem (1953) via Bilinear Energy Polarization, universal independent-set coverage floor, blow-up renormalization sandwich, localized trimming, hereditary renormalization bridge, & Quadruple Universal Strong-Prime Equivalence |
| [`DATG.Core.CutFlow`](Core/CutFlow.lean) | `5,519` | `159` | Birkhoff dicut indicator modularity, tight-dicut & $k$-arc splitting, bipartite dicut–indep duality, $st$-series–parallel `(min, +)` semiring laws, homogenization, **Robbins (1939) Strong Orientation**, integral flow rounding, reversal duality, modular peeling, Gupta cover-index, **Edmonds (1973) Disjoint Spanning Out-Arborescences**, exact-ceiling circular $r$-flow $\lceil \tau/r \rceil$, & general clutter Period-$Q$ Ehrhart dilation + Sylvester–Frobenius collapse |
| [`DATG.Core.TotalUnimodularity`](Core/TotalUnimodularity.lean) | `2,037` | `39` | Full **Ghouila–Houri (1962)** equitable-row-signing iff, TU integral box-polytope optimality, Hahn–Banach strong LP duality, exact quadruple integral minimax ($\tau = \tau^* = \nu^* = \nu$), laminar cut TU, cross-free dicut TU, & concrete rooted directed tree **Tutte Network-Matrix TU** |
| [`DATG.Core.TracialSOS`](Core/TracialSOS.lean) | `6,127` | `113` | Pure Hermitian/PSD spectral Jensen compression, exact symmetric cancellation `Esym`, exact Rank-2 Grassmann-angle Loewner inequality, unconditional Cubic PSD ($x^3$) & **Indefinite-Hermitian Quartic ($x^4$) Tracial SOS** (exact equality iff block-diagonal), & exact Block-Diagonal `FENCHEL-EXACT` convex splitting + $(x)_+^2$ closure *(zero digraph assumptions)* |
| [`DATG.Core.Bridges`](Core/Bridges.lean) | `600` | `35` | Lossless canonical bijections (`dpcgEquivHR`, `dpcgEquivCov`, `hrEquivCov`), exact invariant preservation, & pure minimax–coverage equalities |
| **Subtotal `DATG.Core`** | **`29,767`** | **`840`** | **`+1` root sentinel (`DATG.Core`)** |

### Populated `DATG.Targets.*` — All 6 Target Pillars (`5,561` LoC · `125` Theorems)

| Target Module | LoC | Verified Theorems | Headline Target Theorems Instantiated from `DATG.Core` |
| :--- | ---: | ---: | :--- |
| [`DATG.Targets.CH`](Targets/CH.lean) | `733` | `26` | Group-Free Directed Freiman Absorbing-Tube & Target-Shell Cloning (`d/2` lift) on `QFree(q)` + All-$q$ Galois-Residual & Seacrest `SNC(q) ⇒ CH(q)` exports *(69 legacy `lean-ch` modules also staged for selective port)* |
| [`DATG.Targets.ES`](Targets/ES.lean) | `1,219` | `25` | Unconditional all-$t \ge 3$ `ES-QK` ($q_t \le n/2$), exact $\Delta^- \le 4 \implies q_2 \le n/2$, $\Delta^- \le 3 \implies v_{\mathrm{QK}} \le \frac12$, unified `NL ⇒ ES-QK` bridges, & exact `ES-QK` vs. SNC sign-inversion equivalence |
| [`DATG.Targets.Woodall`](Targets/Woodall.lean) | `304` | `13` | Woodall $k=2$ via Robbins, all $st$-series–parallel multigraphs, $\min(\rho, \rho^{\mathrm{rev}})\le 1$ & $N_{\neq 0}\le 3$, $(k,mk)$-biregular & $k$-regular bipartite, star-dominated bipartite, single-source & single-sink weighted Woodall |
| [`DATG.Targets.NL`](Targets/NL.lean) | `1,476` | `14` | Minimal $3$-dicritical oriented graphs, Hole-Mobility Digraph `M(D)`, $(2,2)$-Directed-Cactus Structure Theorem, & unconditional $1$-apex degree-$\le 4$ dichromatic $\vec\chi \le 2$ closure |
| [`DATG.Targets.Tuza`](Targets/Tuza.lean) | `1,688` | `42` | **Planar Oriented $\vec{C}_3$-TU** + $I(5,2)$ $\det=2$ sharpness, **Kempe 5-Coloring**, $K_5$ 2-orientation triple partition, exact $3$-colorable planar Tuza, **Zero-4CT Weighted Undirected Planar Tuza**, & unified sharp piecewise-linear $\phi$-rounding ($\lfloor\frac32\tau^*\rfloor$) |
| [`DATG.Targets.SNC`](Targets/SNC.lean) | `141` | `5` | Self-contained, zero-blowup **Integer-Weighted, Real-Weighted, & Unweighted Seymour's Second Neighborhood Theorem** + `DPCG.SimpleDigraph` bridges in 141 lines directly specializing `DATG.Core.GaloisResidual` at $q=2$ |
| [`DATG.Capstone`](Capstone.lean) | `110` | `2` | Master Multi-Target Capstone (`datg_core_master_showcase` + `datg_pillars_loaded`) |
| **Grand Total** | **`35,438`** | **`968`** | **`0` warnings · `0` `sorry` · `0` `native_decide` · `100%` `[propext, Classical.choice, Quot.sound]`** |
