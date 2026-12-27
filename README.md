# Directed Arithmetic Tensor Geometry (DATG)

A unified algebraic, analytic, and formal (**Lean 4.35.0** + exact-rational Python) mathematical framework for extremal directed combinatorics, asymmetric packing–covering games, discrete convexity, and non-normal operator inequalities.

The repository is structured in **three crisp layers**:
1. **[Sovereign General `DATG.Core`](#1-sovereign-general-datgcore--20-engines--bridges)** — **20 purified, maximum-generality Lean 4.35 engines + `Bridges`** (`82,966` proof LoC · `2,053` kernel theorems · zero conjecture-specific assumptions).
2. **[Papers & Universal Treatise](#2-manuscripts--universal-treatise)** — three submission-ready standalone `amsart` manuscripts (`papers/`) and the **`307`-page Universal DATG Treatise** (`treatise/datg.pdf`).
3. **[Applications of Our General Theorems](#3-applications-of-our-general-theorems-datgtargets--studies)** — six modular target pillars (`DATG.Targets.*`: `52,253` proof LoC · `401` kernel theorems) + exact-rational zero-float replay suites (`studies/`).

> **Kernel Audit (`Lean 4.35.0`):** `43` modules · `136,352` total LoC (`136,153` proof LoC) · **`2,456` kernel-verified theorems** · `98` live conjuncts in [`DATG.Capstone`](DATG/Capstone.lean) · `3,697` build jobs · `0` warnings (`-DwarningAsError=true`) · `0` `sorry` / `admit` / `native_decide` / custom axioms · `Lean.collectAxioms` strictly inside `[propext, Classical.choice, Quot.sound]` (`bad = 0`).

---

## 1. Sovereign General `DATG.Core` — 20 Engines + `Bridges`

Every theorem in [`DATG.Core`](DATG/Core.lean) lives at its **widest natural mathematical generality**; all conjecture-specific specializations belong exclusively to `DATG.Targets.*`.

### Minimax, Discrete Convexity & Galois Closures
- **[`DATG.Core.DPCG`](DATG/Core/DPCG.lean)** (`4,077` LoC · `204` thms) — Finite von Neumann minimax, complementary slackness, Fulkerson/reciprocal packing–covering duality, Axiom `(OB)` bypass operadic substitution, minimal-failure strong-connectivity & primality metatheorem, and Weighted-Lorentzian = $\ell_\infty$–Burg zero-gap minimax.
- **[`DATG.Core.GaloisResidual`](DATG/Core/GaloisResidual.lean)** (`2,234` LoC · `71` thms) — Weighted closure-boundary submodularity, all-$q$ $k$-step Left-Galois Residual `QFree(q)` preservation ($H \mapsto (G \backslash H)^+$ universal $\mathrm{Ext}_q(G)$ endomorphism), weighted saturation-contraction $\Phi_w(G \backslash H) \le \Phi_w(H)$, and all-$q$ weighted shell-contraction reductions.
- **[`DATG.Core.DiscreteConvexity`](DATG/Core/DiscreteConvexity.lean)** (`2,660` LoC · `81` thms) — **Lovász Extension & Lovász's Theorem (1983)** (convexity iff submodularity, Edmonds base-polyhedron support formula, submodular minimization duality), **Murota–Fujishige $L^\natural$-Convexity**, **Murota–Shioura $M^\natural$-Convexity**, **Frank's Discrete Separation (1982)**, and **Murota Exact Integer Discrete Fenchel Duality (1998)**.

### Flows, Cuts, Matroids & Matchings
- **[`DATG.Core.CutFlow`](DATG/Core/CutFlow.lean)** (`5,519` LoC · `159` thms) — Birkhoff dicut modularity, **Robbins (1939) Strong Orientation**, **Edmonds (1973) Disjoint Spanning Out-Arborescences**, integral flow rounding, modular peeling, Gupta cover-index, exact-ceiling circular $r$-flow $\lceil \tau/r \rceil$, and general clutter Period-$Q$ Ehrhart dilation.
- **[`DATG.Core.TotalUnimodularity`](DATG/Core/TotalUnimodularity.lean)** (`2,037` LoC · `39` thms) — Full **Ghouila–Houri (1962)** equitable-row-signing iff, TU integral box-polytope optimality, Hahn–Banach strong LP duality, quadruple integral minimax ($\tau = \tau^* = \nu^* = \nu$), laminar/cross-free dicut TU, and rooted-tree **Tutte Network-Matrix TU**.
- **[`DATG.Core.LucchesiYounger`](DATG/Core/LucchesiYounger.lean)** (`2,470` LoC · `52` thms) — Cross-free uncrossing, **Edmonds–Giles** submodular/supermodular flow integrality, **Frank** crossing-supermodular dual rounding, **Full Capacitated & Unweighted Lucchesi–Younger Min-Max (1978)** ($\tau_{\mathrm{dj}} = \nu_{\mathrm{dc}}$), unconditional fractional Woodall, and non-tight cross-free peeling.
- **[`DATG.Core.MatroidIntersection`](DATG/Core/MatroidIntersection.lean)** (`3,478` LoC · `111` thms) — Self-contained finite matroids & polymatroids, **Edmonds Matroid Intersection (1970)** (+ Kőnig, Arborescence, Rado), **Edmonds Matroid Union / Covering / Base-Packing (1965)** (+ Tutte–Nash-Williams), and **Polymatroid Greedy & Intersection**.
- **[`DATG.Core.BlossomMatching`](DATG/Core/BlossomMatching.lean)** (`11,135` LoC · `138` thms) — **Berge (1957)**, **Tutte–Berge Min-Max (1958)**, **Tutte 1-Factor (1947)**, **Gallai–Edmonds Structure (1964/65)**, **Balinski Half-Integrality (1965)** & sharp $\frac32$ gap, **Edmonds's Matching Polytope & Weighted Blossom Strong Duality (1965)**, capacitated $b$-matching odd-cut polytope, and **Tutte's Capacitated $b$-Factor Theorem (1952)**.

### Spectral, Non-Normal Operator, Algebraic & Flag-SOS Engines
- **[`DATG.Core.TracialSOS`](DATG/Core/TracialSOS.lean) + [`TracialSOSSextic`](DATG/Core/TracialSOSSextic.lean)** (`8,413` LoC · `148` thms) — Hermitian/PSD spectral Jensen, Rank-2 Grassmann-angle Loewner, Cubic PSD ($x^3$), **Indefinite-Hermitian Quartic ($x^4$) & Zero-Diagonal Sextic ($x^6$) Complex Frobenius-SOS** (+ exact rigidity), and `FENCHEL-EXACT` splitting.
- **[`DATG.Core.SpectralPerron`](DATG/Core/SpectralPerron.lean)** (`3,222` LoC · `100` thms) — **Perron–Frobenius** (Wielandt compact-cone, complex dominance, Dobrushin rank-1 convergence), exact **Collatz–Wielandt Minimax**, **Birkhoff–von Neumann**, and **Sinkhorn–Knopp** scaling + Schrödinger-bridge relative-entropy optimality.
- **[`DATG.Core.SpectralGap`](DATG/Core/SpectralGap.lean)** (`3,090` LoC · `138` thms) — Rayleigh/Weyl & spectral-gap bilinear bounds, **Hoffman Ratio & Chromatic Bounds (1970)**, **Symmetric & Non-Normal Directed SVD Expander Mixing Lemma**, sharp $\sigma_2$ trace floor, **Two-Sided Undirected Cheeger**, and **Two-Sided Chung (2005) Directed Cheeger** bridged to `SpectralPerron`.
- **[`DATG.Core.FlagSOS`](DATG/Core/FlagSOS.lean)** (`4,867` LoC · `149` thms) — Finite induced-subdigraph & rooted flag densities, lifting chain rule, exact finite **Razborov Flag-Product Formula** with explicit $O(1/n)$ overlap bound, ordered-ring/field Gram / $LDL^{\mathsf T}$ / Schur PSD engine, multi-type `FlagSOSCert K M` verifier, and certified Goodman, Mantel, out-cherry, & tournament benchmarks.
- **[`DATG.Core.CombinatorialNullstellensatz`](DATG/Core/CombinatorialNullstellensatz.lean)** (`1,384` LoC · `35` thms) — **Alon's Combinatorial Nullstellensatz (1999)** (Theorems I & II), Permanent Nonvanishing, Cauchy–Davenport, and **Alon–Tarsi (1992)** list coloring.
- **[`DATG.Core.AdditiveStructure`](DATG/Core/AdditiveStructure.lean)** (`2,560` LoC · `97` thms) — **Hamidoune Isoperimetric Atom Method** (non-Abelian Cayley Atom Subgroup Theorem, VT & Cayley girth–out-degree), **Petridis–Plünnecke–Ruzsa**, and **Kneser's Addition Theorem (1953)**.

### Topological Maps, Directed Dynamics, Treewidth & Probabilistic Engines
- **[`DATG.Core.PlanarDuality`](DATG/Core/PlanarDuality.lean)** (`4,794` LoC · `117` thms) — Finite combinatorial maps / rotation systems, **Euler–Poincaré Formula ($V - E + F = 2C - 2g$)**, girth-$g$ planar bounds ($E \le 3V-6$, $E \le 2V-4$), $5$-degeneracy, universal Euler discharging ledgers, **Planar 6-Colorability**, involutive **$90^\circ$-CW Dual Map**, exact genus-0 primal-FAS $\leftrightarrow$ dual-dijoin bijection, and **Planar Younger's Theorem** via `LucchesiYounger`.
- **[`DATG.Core.DirectedTreewidth`](DATG/Core/DirectedTreewidth.lean)** (`2,993` LoC · `28` thms) — Inductive $k$-trees, tree decompositions, chordality, 2-tree Markov random forest gluing, finite clique-extension `(p, b)`-dicoloring automaton, and cut-vertex DAG coupling.
- **[`DATG.Core.CyclePacking`](DATG/Core/CyclePacking.lean)** (`7,083` LoC · `38` thms) — Directed Vertex Menger (Göring 2000), Ai–Yi (Dec 2026) fractional cycle packing, `20×` sharpened non-uniform Lemma 4.1 ($\kappa = \frac{1}{100}$), `480×` self-bootstrapped kernel ($25qr \le 38|V|$), **Karp's Minimum Cycle Mean Tropical Duality (1978)**, and **Gallai–Milgram (1960)**.
- **[`DATG.Core.HoleRotation`](DATG/Core/HoleRotation.lean)** (`3,470` LoC · `106` thms) — Richardson asymmetric-DAG kernels, universal hole-rotation & cyclic lap-rotation dynamics, all-$k$ asymmetric hole-rotation $k$-coloring, Lovász $\frac45$-Brooks, and `HasFracAcyclicCover`.
- **[`DATG.Core.Coverage`](DATG/Core/Coverage.lean)** (`4,240` LoC · `105` thms) — Chvátal–Lovász quasi-kernels (1974), Landau's King theorem (1953), Bilinear Energy Polarization, blow-up renormalization sandwich, and Quadruple Universal Strong-Prime Equivalence.
- **[`DATG.Core.EntropicLLL`](DATG/Core/EntropicLLL.lean)** (`2,640` LoC · `101` thms) — Finite **Asymmetric Lopsided LLL**, **Shearer's Exact Independence-Polynomial Criterion (1985)** (sufficiency & Möbius necessity), finite **Shannon Entropy**, **Shearer's Entropy Lemma (1986)**, and **Loomis–Whitney**.
- **[`DATG.Core.Bridges`](DATG/Core/Bridges.lean)** (`600` LoC · `35` thms) — Lossless canonical equivalences across `DPCG`, `HoleRotation`, and `Coverage`.

Full per-module breakdown: **[`DATG/CATALOG.md`](DATG/CATALOG.md)** · Master bundle: **[`DATG/Capstone.lean`](DATG/Capstone.lean)**.

---

## 2. Manuscripts & Universal Treatise

Clean `amsart` manuscripts (`0` TeX errors, `0` overfulls, `0` undefined refs):

| Manuscript | Pages | Lean Status | Core Results |
| :--- | ---: | :--- | :--- |
| **[Universal DATG Treatise](treatise/datg.pdf)** (`treatise/datg.tex`) | `307` pp. | Synced to all 20 Core engines | Unified Parts I–IX monograph: cones/cocycles, meta-calculus, all 20 sovereign engines, and all 6 target pillars |
| **[Paper 1 — Planar Tuza & Neumann-Lara](papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf)** | `21` pp. | **Lean 4.35 certified** (all flagship polyhedral, treewidth, partial-4-tree $\frac73$, $\mathrm{MAD}\le 5$, 3-col planar $\frac{12}{5}$, weighted private-arc & mult-$\le 2$ oriented Tuza $\frac32$, & Staton $\frac5{14}$) | Planar oriented $\vec C_3$-TU, zero-4CT weighted planar Tuza, partial 4-tree $\vec\chi_f \le \frac73$ breaking Borodin's $\frac52$ wall, 3-col planar $\frac{12}{5}$, & oriented $\vec C_3$-Tuza $\frac32$ |
| **[Paper 2 — Erdős–Székely Quasi-Kernels](papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf)** | `20` pp. | **100% Lean 4.35 certified** (`8` modules, `31,134` LoC, `603` thms) | Strong-prime renormalization, exact $\Delta^- \le 5 \Rightarrow q_2 \le \lfloor n/2 \rfloor$, exact $\Delta^- \le 8$ ($\Delta^-_{\mathrm{asym}} \le 5$) closure, $\Delta^- \le 4 \Rightarrow v_{\mathrm{QK}} \le \frac{19}{30}$, & $\Omega(n/(d^{1/3}\ln(2d)))$ savings |
| **[Paper 3 — Left-Galois Residuals & Weighted SNC](papers/snc/galois_residuals_and_weighted_snc.pdf)** | `18` pp. | **100% Lean 4.35 certified** | All-$q$ Left-Galois Residuals, weighted submodular-Hall saturation, and a zero-blowup formal proof of Real-Weighted Seymour's Second Neighborhood Theorem |

See [`papers/README.md`](papers/README.md) and [`treatise/README.md`](treatise/README.md) for local build instructions and [`studies/core/neon25_literature_referee_audit/audit_report.md`](studies/core/neon25_literature_referee_audit/audit_report.md) for the full literature novelty audit.

---

## 3. Applications of Our General Theorems (`DATG.Targets.*` & `studies/`)

Every target pillar below instantiates general theorems from `DATG.Core` without contaminating the Core with conjecture-specific hypotheses:

| Target Pillar | Core Engines Used | Lean Modules | LoC / Thms | Headline Kernel-Verified Applications | Zero-Float Studies |
| :--- | :--- | :--- | ---: | :--- | :--- |
| **All-$q$ CH** *(open)* | `FlagSOS`, `SpectralGap`, `CyclePacking`, `AdditiveStructure`, `GaloisResidual`, `TracialSOS` | [`CH`](DATG/Targets/CH.lean) · [`V2Strike`](DATG/Targets/CH/V2Strike.lean) · [`BallGrowthAndSpectral`](DATG/Targets/CH/BallGrowthAndSpectral.lean) | `5,187` / `69` | Pure-kernel `FlagSOSCert ℚ 4` + blow-up **`2500r ≤ 897\|V\|`** (`0.3588`) & zero-gap **`3(3k)r ≤ 4\|V\|`**; ball-growth `10000qr ≤ 13863\|V\|` (`3qr ≤ 4\|V\|` for $q \le 17$); **non-normal SVD $\sigma_2 \le \frac12 d \Rightarrow$ exact `CH(q)`**; VT & non-Abelian Cayley `CH(q)` | [`studies/targets/ch/`](studies/targets/ch/) *(incl. exact-rational `69/200`, zero-gap `3qr ≤ 4\|V\|`, & `25qr ≤ 32\|V\|`)* |
| **ES-QK** *(open)* | `Coverage`, `HoleRotation`, `DPCG`, `Bridges` | [`ES`](DATG/Targets/ES.lean) · [`RenormalizationClosures`](DATG/Targets/ES/RenormalizationClosures.lean) · [`TotalBipartite`](DATG/Targets/ES/TotalBipartite.lean) · [`IndegreeFive`](DATG/Targets/ES/IndegreeFive.lean) · [`AsymmetricIndegreeEight`](DATG/Targets/ES/AsymmetricIndegreeEight.lean) | `18,840` / `154` | Exact $\Delta^- \le 5 \Rightarrow q_2 \le \lfloor n/2 \rfloor$; **exact $\Delta^- \le 8, \Delta^-_{\mathrm{asym}} \le 5 \Rightarrow q_2 \le \lfloor n/2 \rfloor$**; $\Delta^- \le 4 \Rightarrow v_{\mathrm{QK}} \le \frac{19}{30}$; $\Delta^- \le 2 \Rightarrow \gamma_{\mathrm{cov}} \ge \frac12$; all-$c$ $(2n+6)$ strong-prime reduction; subcubic savings; semicomplete multipartite & round digraphs | [`studies/targets/es/`](studies/targets/es/) |
| **Woodall** *(open)* | `PlanarDuality`, `LucchesiYounger`, `CutFlow`, `MatroidIntersection`, `DirectedTreewidth` | [`Woodall`](DATG/Targets/Woodall.lean) · [`ExactK3`](DATG/Targets/Woodall/ExactK3.lean) | `7,024` / `56` | $3$-degenerate $\Pi$-embedding 3-FAS + **triangle-free planar $90^\circ$-CW dual Woodall $k=3$**; partial $3$-trees; $\tau_{\mathrm{fv}} \le 2$; **exact $\le 2$ bridge-component $(1,2)$-peel Woodall $k=3$** (ADN §5); planar `bc=0` induced-acyclic-partition equivalence; Universal Rank-2 Matroid Gluing; all-$k$ non-tight cross-free | [`studies/targets/woodall/`](studies/targets/woodall/) *(incl. Rank-4 exact + Rank-5 graphic/cographic Thm 4.1)* |
| **Neumann-Lara** *(open)* | `DirectedTreewidth`, `HoleRotation`, `PlanarDuality` | [`NL`](DATG/Targets/NL.lean) · [`PartialFourTrees`](DATG/Targets/NL/PartialFourTrees.lean) · [`Cert`](DATG/Targets/NL/PartialFourTreesCert.lean) · [`ThreeColorPlanar`](DATG/Targets/NL/ThreeColorPlanar.lean) | `9,113` / `53` | **All oriented partial 4-trees $\vec\chi_f \le \frac73$** (pure-kernel 211-state automaton breaking Borodin's $\frac52$ wall); **all 3-colorable planar orientations $\vec\chi_f \le \frac{12}{5}$** ($\le 2$ without bichromatic $\vec C_4$); 3-apex ($\frac73, \frac{39}{16}, \frac{349}{146}$); $\mathrm{MAD}\le 5 \Rightarrow \frac{42}{17}$; 4-col no-$\vec C_4 \Rightarrow \frac{12}{5}$; $1$-apex deg-$\le 4 \Rightarrow \vec\chi \le 2$ | [`studies/targets/nl/`](studies/targets/nl/) |
| **Tuza** *(open)* | `TotalUnimodularity`, `BlossomMatching`, `PlanarDuality`, `DPCG` | [`Tuza`](DATG/Targets/Tuza.lean) · [`OrientedTuzaThreeHalves`](DATG/Targets/Tuza/OrientedTuzaThreeHalves.lean) | `11,948` / `64` | **Planar Oriented $\vec C_3$-TU** ($I(5,2)$ $\det=2$ sharp); Kempe 5-coloring; **Zero-4CT Weighted Undirected Planar Tuza**; sharp $\lfloor\frac32 \tau^*\rfloor$ $\phi$-rounding; **weighted private-arc oriented $\vec C_3$-Tuza $\frac32$**; self-contained **Staton $\frac5{14}$** + **zero-private-arc mult-$\le 2$ oriented $\vec C_3$-Tuza ($\tau \le \frac32\nu$, $\tau^* \le \frac75\nu$)**; 3-piece hybrid shared-arc gluing | [`studies/targets/tuza/`](studies/targets/tuza/) |
| **SNC** *(benchmark)* | `GaloisResidual`, `DPCG` | [`SNC`](DATG/Targets/SNC.lean) | `141` / `5` | Zero-blowup **Real-Weighted, Integer-Weighted, & Unweighted Seymour's Second Neighborhood Theorem** in 141 lines directly specializing `GaloisResidual` at $q=2$ | [`studies/targets/snc/`](studies/targets/snc/) |

---

## Verification & Manual CI

- **Manual-only CI:** [`.github/workflows/datg-ci.yml`](.github/workflows/datg-ci.yml) runs **only on demand** via `workflow_dispatch` (never automatically on push):
  ```bash
  gh workflow run datg-ci.yml -f run_lean=true -f run_python=true -f run_paper=true
  ```
- **Lean 4.35.0 verification:** `bash tools/audit_lean_axioms.sh` + `lake build` (`0` warnings under `-DwarningAsError=true`, `0` proof holes, `0` `native_decide`, `Lean.collectAxioms` strictly in `[propext, Classical.choice, Quot.sound]`).
- **Zero-float Python replay:** `python3 -u -B -W error tools/audit_zero_float.py studies/` (pure Python stdlib `int` / `fractions.Fraction` / `math`, AST-verified `0` floats, `0` raw `/`, `0` warnings, `0` `__pycache__`).
