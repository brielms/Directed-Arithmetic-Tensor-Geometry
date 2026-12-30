# Directed Arithmetic Tensor Geometry (DATG)

A formally verified **Lean 4.35** library, companion research papers, and exact-rational Python verification suite for extremal directed combinatorics, graph theory, discrete convexity, and spectral/LP duality.

Every theorem in the library compiles with **zero `sorry`**, **zero `native_decide`**, **zero warnings**, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## Start Here (For Readers Walking In Cold)

If you want to inspect what is actually proved here without reading the entire repository:

1. **Read [`Challenge.lean`](Challenge.lean)** — **44 headline theorems** stated in plain Mathlib with **zero imports from `DATG`**, so every definition and statement can be audited directly against textbook mathematics.
2. **Run the independent kernel checker** (`tools/verify_comparator.lean`) — replays the compiled proofs from [`DATG/ChallengeSolutions.lean`](DATG/ChallengeSolutions.lean) in a fresh Lean kernel, confirms `ChallengeSolutions` never imports `Challenge`, and checks that all 44 statements match verbatim.
3. **Browse the papers** in [`papers/`](papers/README.md) — six self-contained `amsart` manuscripts presenting the main results in standard mathematical prose.

### At a Glance

- **Lean 4.35 library:** 135 files · **7,927** public kernel-verified theorems (**48,525** total incl. private) · **58** general mathematical modules in `DATG/Core/` · **7** problem domains in `DATG/Targets/`.
- **External audit harness:** 44/44 standalone Mathlib statements verified via fresh-kernel replay (`540,012` replayed constants, 106 verified definitions, standard axioms only).
- **Exact-rational scripts:** All computational witnesses and certificates under [`studies/`](studies/README.md) use exact `int` / `fractions.Fraction` arithmetic (AST-audited for zero floating-point operations).

---

## Status & Headline Verified Results

> **Honesty note:** **None of the open conjectures below is solved in full by this repository.** Classical Seymour's Second Neighborhood Conjecture was settled externally in late 2026; every other target conjecture remains **open globally**.
>
> To make it clear what is actually new versus what extends or reproves existing mathematics, every item below is explicitly tagged:
> - **`[New Result]`** — New theorem, new open subclass closure, or sharper bound than prior literature (checked against our [literature audit](studies/core/neon25_literature_referee_audit/audit_report.md)).
> - **`[Advancement]`** — Strengthens a published theorem (e.g., removes the Four-Color Theorem or Borodin's 5-coloring, drops regularity or total-degree assumptions, upgrades unweighted bounds to continuous real weights, or adds exact rigidity/obstructions).
> - **`[DATG Reproof]`** — New, shorter, unified, or formally verified proof of a previously known theorem within the DATG framework.

### 1. Caccetta–Häggkvist Conjecture *(OPEN)* — [`DATG/Targets/CH/`](DATG/Targets/CH.lean)
- **`[Advancement]`** **Upper half-plane and first subdiagonal (1 ≤ d ≤ q + 1, all q ≥ 1) + continuous real-weighted upgrade:** Short, table-free proof that every finite nonempty q-cycle-free digraph with minimum out-degree d ∈ [1, q + 1] satisfies |V| ≥ qd + 1, upgraded to arbitrary real vertex weights $w_v \ge 1$ (unbounded max weight): $W \ge q\delta + (\sum w_v^2)/W$ for all $0 \lt \delta \le q$, and $W \ge q\delta + 1$ unconditionally for all $0 \lt \delta \le q + 1$ ([`UpperHalfPlane.lean`](DATG/Targets/CH/UpperHalfPlane.lean)).
- **`[New Result]` / `[Advancement]`** **Universal real-weighted global bounds for all q ≥ 2:** Certified finite-recurrence and analytic-tail bounds holding for arbitrary nonnegative vertex weights $w_v \ge 0$ with total weight $W \gt 0$: $100 q \delta \le 127 W$ for all $q \ge 2$, sharpening to $4 q \delta \le 5 W$ for $q \ge 27$, $5 q \delta \le 6 W$ for $q \ge 116$, and $(q - \sqrt{8q} + 10)\delta \le W$ for $q \ge 116$, alongside pure-kernel flag-algebra bounds $200r \le 69|V|$ (0.345 |V|) at q = 3 (compare Shen 2002's 0.3542 and Hladký–Král'–Norin 2017's 0.3465) ([`IrregularFibersAndRecurrence.lean`](DATG/Targets/CH/IrregularFibersAndRecurrence.lean)).
- **`[New Result]`** **Signed-inverse equivalence, irregular-fiber stationary closure & structural rigidity:** Exact equivalence between Caccetta–Häggkvist and nonexistence of entrywise nonnegative $(I + qA - J)^{-1} \ge 0$, arbitrary-depth irregular-fiber stationary closure for q = 3 (zero regularity assumptions), unconditional weighted CH(3) and strict C < 1 on dense 3-block bridges, plus second-subdiagonal trap classification, out-module quotient contraction, and an all-q (q ≥ 2) unweighted out-prime obstruction family ([`DenseBridgeRigidity.lean`](DATG/Targets/CH/DenseBridgeRigidity.lean), [`SecondSubdiagonalOutModules.lean`](DATG/Targets/CH/SecondSubdiagonalOutModules.lean), [`IrregularFibersAndRecurrence.lean`](DATG/Targets/CH/IrregularFibersAndRecurrence.lean)).
- **`[New Result]`** **Parallel-nonadjacent CH(3) & global weighted feedback-arc (CSS) bounds:** Every finite nonempty triangle-free oriented digraph whose parallel square-middles are nonadjacent satisfies $3\delta^+ + 1 \le \lvert V \rvert$; arbitrary nonnegative vertex weights satisfy global unconditional $15\beta_w \le 11\gamma_w$, $Q\mathrm{Free}(4)$ $2\beta_w \le (3 - \sqrt{5})\gamma_w$, and correlated pivot $2\beta_w \le \gamma_w$ (under `ParallelNoShortPath` or `UniqueSquare`, with an order-15 strict-separation witness), plus unique-square load rigidity and non-edge Lovász $\vartheta$ stationary bounds ([`IncidenceMoments.lean`](DATG/Core/IncidenceMoments.lean)).

### 2. Tuza's Conjecture — Oriented & Undirected *(OPEN)* — [`DATG/Targets/Tuza/`](DATG/Targets/Tuza.lean)
- **`[New Result]`** **Global unconditional K₄-free undirected Tuza:** Every finite K₄-free simple graph satisfies $59\tau \le 153\nu$ ($\approx 2.5932\,\nu$), sharpened to $22\tau \le 57\nu$ ($\approx 2.5909\,\nu$) for (K₄, W₅)-free graphs ([`K4FreeGlobalFiftyNine.lean`](DATG/Targets/Tuza/K4FreeGlobalFiftyNine.lean)).
- **`[New Result]`** **Unconditional cap-3 K₄-free Tuza & exact K₄-free integrality gap:** Every cap-3 triangle family in a K₄-free simple graph satisfies $19\tau \le 41\nu$ (and LP-optimal $4976\tau \le 10725\nu$, zero degeneracy assumptions; $19\tau \le 40\nu$ for exact-3-regular families; $16\tau \le 41\nu$ for strict 2-colorable families; $5\tau \le 12\nu$ via Staton subcubic link-peeling), together with a girth-7 link-product family proving $\sup \tau / \tau^\ast = 2$ on K₄-free graphs ([`UndirectedCapThreeAndRounding.lean`](DATG/Targets/Tuza/UndirectedCapThreeAndRounding.lean)).
- **`[New Result]`** **Oriented fractional rounding beating 9/5 & interface-coupled nibble:** For every finite oriented graph and any family of directed triangles, $25\tau \le 42\tau^\ast$ ($\tau \le 1.68\,\tau^\ast$, improving Cooper–Grzesik–Kabela–Kráľ 2019's 9/5), yielding $\tau \le \frac{43}{25}\nu + \eta|V|^2$, a uniform gap $\tau \le (2 - \varepsilon(\alpha))\nu$ across all orders whenever $\nu \ge \alpha|V|^2$, interface packing-gain closures, and a universal $3/2$ Mantel floor on all finite-alphabet vertex-labeling rounding schemes ([`PotentialRoundingFortyTwo.lean`](DATG/Targets/Tuza/PotentialRoundingFortyTwo.lean), [`InterfaceCoupledNibble.lean`](DATG/Targets/Tuza/InterfaceCoupledNibble.lean)).
- **`[New Result]`** **Universal tournament gap below 2ν:** There exists a universal constant ε > 0 such that every finite tournament satisfies $\tau \le (2 - \varepsilon)\nu$ (compare McDonald–Puleo–Tennenhouse 2020's $\tau \le 2\nu - 1$ for general directed multigraphs) ([`FractionalAndTournamentGap.lean`](DATG/Targets/Tuza/FractionalAndTournamentGap.lean)).
- **`[New Result]`** **Global fractional bound 5ν* ≤ 8ν, positive-support 5τ ≤ 12ν & sharp claw-free SDPs:** Universal two-round exchange yields $20Y + Z \le 32\nu$ and $5\nu^\ast \le 8\nu$ (improving $3\nu^\ast \le 5\nu$) for every selected triangle family in every finite K₄-free simple graph and every finite oriented graph, plus positive-support / heavy-free / edge-transitive K₄-free $5\tau \le 12\nu$, sharp weighted claw-free SDP constants ($9/8$ and $\sqrt{5}/2$), Paley $QR_{11}$ projector $P^2 = 55P$ ($\nu = 17$, $\vartheta' = \vartheta = \nu^\ast = 55/3$, $\tau = 20$), and `Cone(A)` strict SDP separation ($\vartheta = 9/2 \gt 4472/1000 \ge \vartheta'$) ([`FractionalEightFifths.lean`](DATG/Targets/Tuza/FractionalEightFifths.lean)).
- **`[New Result]`** **Multiplicity-capped fractional refinements:** $(3d - 2)\nu^\ast \le (5d - 4)\nu$ and exact K₄-free W₅-rigidity.
- **`[New Result]`** **Oriented bounded-width and bounded-multiplicity closures:** Sharp hereditary $3\tau \le 4\nu$ on oriented partial 3-trees, $23\tau \le 45\nu$ when every arc lies in at most 3 directed triangles, $50\tau \le 93\nu$ for exact-3-regular families, and sharp minimum size ≥ 27 for nonempty exact-3-regular families.
- **`[New Result]`** **Undirected K₄-free degeneracy frontier:** Hereditary $\tau \le 2\nu$ for all **8-degenerate K₄-free graphs** and all **9-degenerate cap-3 K₄-free graphs** (extending Puleo 2015's K₄-free MAD < 7), plus 4-degenerate / partial 4-tree hereditary $\tau \le 2\nu$ and cap-2 (K₄, W₅)-free $7\tau \le 10\nu$ ([`UndirectedFrontier.lean`](DATG/Targets/Tuza/UndirectedFrontier.lean)).
- **`[New Result]` / `[Advancement]`** **Planar Tuza:** **`[New Result]`** Unconditional oriented planar C₃ total unimodularity ($\tau = \nu$, laminar network matrix) and 3-colorable planar $\tau = \nu$; **`[Advancement]`** Zero-4CT proof of weighted undirected planar Tuza $\tau \le 2\nu$ (removing the Four-Color Theorem from Chapuy et al. 2014 / Tuza 1990).

### 3. Erdős–Székely Small Quasi-Kernels *(OPEN)* — [`DATG/Targets/ES/`](DATG/Targets/ES.lean)
- **`[New Result]`** **Full closure for in-degree ≤ 6 (arbitrary digons, unbounded out-degree):** Every finite loopless sink-free digraph with maximum in-degree $\Delta^- \le 6$ (counting incoming arcs of digons) has a 2-quasi-kernel of size at most $\lvert V \rvert / 2$, via iterative mixed-heavy cycle peeling, three-level prioritized acyclic exchange, rescued 3:4 KP sampling floors, pointwise second-hit bounds, and blended compression discharging — with zero `pOrd` assumptions and an explicit dissolution certificate for the 8-vertex 2-in-regular obstruction ([`DeltaSixExactHalf.lean`](DATG/Targets/ES/DeltaSixExactHalf.lean)).
- **`[New Result]`** **Unrestricted asymmetric in-degree ≤ 5:** Every finite sink-free digraph with asymmetric in-degree ≤ 5 (arbitrary digons, no cap on total in-degree or out-degree) has a 2-quasi-kernel of size at most |V|/2 ([`AsymFiveAndWeightedDAG.lean`](DATG/Targets/ES/AsymFiveAndWeightedDAG.lean)).
- **`[New Result]`** **Unconditional bounded in-degree bounds (digons allowed) & all-t (t ≥ 3) horizon:** Rescued 6-color saddles and global reselection yield $1184\,q_2 \le 657\,|V|$ ($\approx 0.5549\,|V|$) for $\Delta^- \le 7$, non-planar fractional bounds $v_{\mathrm{QK}} \le 53/105$ ($\Delta^- \le 3$) and $v_{\mathrm{QK}} \le 79/130$ ($\Delta^- \le 4$) ([`RescuedSixColorAndGlobalSix.lean`](DATG/Targets/ES/RescuedSixColorAndGlobalSix.lean)), and unconditional $q_3 \le (|V| - \mathrm{def})/2 \le |V|/2$ (sharpening Huang–Yang 2026's q₄ ≤ |V|/2).
- **`[New Result]`** **Partial 3-trees & strong-prime renormalization:** Exact $2q_2 \le |V|$ on all partial 3-trees (digons allowed); strong-prime renormalization fixed point collapsing ES-QK onto strongly connected module-prime digraphs (building on Ai–Gutin–Liu–Meng 2026), plus Singer and Kautz closures.
- **`[Advancement]`** **Global zero-4CT planar H_{7,3} (bipartite ≥ 3/7, unconditional 7 q₂ ≤ 4|V|):** Direct zero-4CT homomorphism from every finite planar combinatorial map to the 280-vertex target graph $H_{7,3}$ (beating $KG(9, 2)$'s exact $5/12$ wall) via closed-form $(3:2)$ star extension and precolored-triangle discharging yields unconditional $\gamma_{\mathrm{bip}} \ge 3/7$, $7q_2 \le 4\lvert V \rvert$, and weighted $7\sum_{v\in Q} w_v \le 4\sum_v w_v$ (arbitrary digons, unbounded $\Delta^-$, zero 4CT), alongside arithmetic optimality of $(7, 3)$, girth-5/6 digon half-bounds, and certified $K_2$ and $C_7$ refutations of $3q_2 \le \lvert V \rvert$ at girth ≥ 6 ([`ZeroFourCTPlanarThreeSevenths.lean`](DATG/Targets/ES/ZeroFourCTPlanarThreeSevenths.lean)). Earlier 2-fold 9-color local threshold laws also sharpen planar $\Delta^- \le 3$ to $v_{\mathrm{QK}} \le 6356/12475$ ($\approx 0.5095$), $\Delta^- \le 2$ to $1/2$, and extend $v_{\mathrm{QK}} \lt 7/12$ to unbounded $\Delta^-$ on restricted high-indegree cores ([`TwoFoldThresholdPlanar.lean`](DATG/Targets/ES/TwoFoldThresholdPlanar.lean)) (note that unweighted planar $2q_2 \le |V|$ follows from 4CT via Kostochka–Luo–Shan 2022; our proofs use no 4CT).

### 4. Neumann–Lara Dichromatic Conjecture *(OPEN)* — [`DATG/Targets/NL/`](DATG/Targets/NL.lean)
- **`[New Result]`** **Orientation-aware fractional dichromatic bounds:** $\vec\chi_f \le 7/3$ for all oriented partial 4-trees, $\vec\chi_f \le 3/2$ for K₄-minor-free orientations, sharp small-order rigidity (n ≤ 5 implies 7/4; order-6 Paley tournament rigidity), and Singer projective-plane refutation of 2-stable dichromatic boundedness.
- **`[Advancement]`** **Zero-Borodin and tight-core bounds below 5/2:** Unconditional **non-planar** $\Delta \le 5 \implies \vec\chi_f \le 12/5$ (eliminating both planarity and Borodin's acyclic 5-coloring), $\overline d \lt 120/23 \implies \alpha_{\mathrm{acyc}} \gt \frac{2}{5}|V|$, and tight-core convex-mixture closures $\vec\chi_f \lt 5/2$ on dense planar classes with MAD ∈ [36/7, 6) ([`TightCoreAndOrderBounds.lean`](DATG/Targets/NL/TightCoreAndOrderBounds.lean)).
- **`[New Result]` / `[Advancement]`** **Doubled-slack Law B, maximum-degree ≤ 6 below 5/2 & planar acyclic k = 7 discharging leap:** 60 two-color forest augmentations sharpen convex mixing to $30/13$–$162/65$ across tight-core regimes; two-sided weight binning gives $\vec\chi_f \le 13545/5419 \lt 5/2$ for all oriented $\Delta(D) \le 6$ (conditioned on a proper dir-acyclic 5-coloring — supplied for planar graphs by Borodin's theorem, not formalized here — and the $4/9$ induced-acyclic hypothesis on the degree-6 core) and $\vec\chi_f \le 31570/12629 \lt 5/2$ for nonplanar $\Delta(D) \le 6$ with $\chi_a \le 5$; planar Abel-summation gives min-weight $\le 3\sum w$; pure-kernel discharging narrows planar acyclic k = 7 from 18 to 13 bad orbits (with all d ≥ 8 slot-shift pass and a certified 27-vertex planar girth-4 witness $KM_{27}$ of $\chi_a = 5$) ([`DeltaSixBelowFiveHalvesAndAcyclicSeven.lean`](DATG/Targets/NL/DeltaSixBelowFiveHalvesAndAcyclicSeven.lean)).
- **`[DATG Reproof]` / `[Advancement]`** **Acyclic coloring, Harutyunyan–Mohar Δ ≤ 4 & 2-dicoloring:** Formalized unconditional Harutyunyan–Mohar 2-dichoosability for every oriented graph with $\Delta(D) \le 4$ ([`DeltaSixBelowFiveHalvesAndAcyclicSeven.lean`](DATG/Targets/NL/DeltaSixBelowFiveHalvesAndAcyclicSeven.lean)), $\vec\chi \le 2$ for oriented partial 3-trees, planar acyclic 8-coloring (yielding $\vec\chi \le 4$ on every oriented planar map) and sparse MAD acyclic 3/4-coloring (planar girth $\ge 6 \implies \vec\chi \le 2$, girth $\ge 8 \implies \vec\chi_f \le 3/2$, [`AcyclicPlanarColoring.lean`](DATG/Core/AcyclicPlanarColoring.lean)) (`[DATG Reproof]`), plus marked-face and rooted-triangle planar extensions (`[Advancement]`). (Note: planar C₄-free $\vec\chi \le 2$ is already a one-line consequence of Raspaud–Wang 2008's undirected vertex-arboricity theorem a(G) ≤ 2; our planar C₄-free results are orientation-native / fractional alternative proofs.)

### 5. Woodall's Dicut–Dijoin Packing Conjecture *(OPEN)* — [`DATG/Targets/Woodall/`](DATG/Targets/Woodall.lean)
- **`[New Result]`** **Exact k = 3 structural closures:** Every digraph with minimum dicut ≥ 3 packs 3 disjoint dijoins when the dicut system has rank ≤ 4 (globally or per 2-connected block), on triangle-free planar digraphs, under ≤ 2 bridge-component peeling, and on planar digraphs with up to 8 defective faces or neutral cluster-tree transshipment — plus rank-5 tight-split reductions and refutations ([`ExactK3.lean`](DATG/Targets/Woodall/ExactK3.lean), [`Rank4And5.lean`](DATG/Targets/Woodall/Rank4And5.lean)).
- **`[DATG Reproof]`** **Foundational minimax:** Full capacitated Lucchesi–Younger minimax ($\tau_{\mathrm{dj}} = \nu_{\mathrm{dc}}$) and unconditional fractional Woodall ($\nu^\ast_{\mathrm{dj}} = \tau_{\mathrm{dc}}$).

### 6. Bermond–Thomassen Conjecture *(OPEN for 4 ≤ k < 10⁹⁰⁰⁰, Ai–Yi Dec 2026)* — [`DATG/Targets/BT.lean`](DATG/Targets/BT.lean)
- **`[New Result]`** **All-k sparse, topological & minor closures, k = 4 digon closure & high-girth equivalence:** Pure-ℕ Erdős–Gallai bound yields unconditional all-k BT (arbitrary digons) whenever every nonempty induced shadow has $\lvert E \rvert \lt 7\lvert V \rvert$, covering **MAD < 14**, **Euler genus ≤ 21 / orientable genus ≤ 10**, **partial 9-trees**, **order ≤ 2k + 6**, and **elementary K₆-minor-free** digraphs; plus **k = 4 BT with any single digon** ($\delta^+ \ge 7$ + digon $\implies 4$ disjoint directed cycles), sharp toroidal $\delta^+ \ge 5$ three-digon theorem, and a root-layer routing lift preserving six invariants identically — establishing exact high-girth oriented BT equivalence (threshold 5 at k = 3, ≥ 7 at k = 4) ([`AllKSevenAndHighGirth.lean`](DATG/Targets/BT/AllKSevenAndHighGirth.lean)).
- **`[New Result]`** **Fractional gap rigidity & exact integral rounding:** Explicit degree-only threshold $\eta_d$ such that $2\nu_{\mathrm{cyc}}^\ast \le d + 1 + \eta_d$ with $\delta^+ \ge d \ge 2$ forces $2\nu_{\mathrm{cyc}}^\ast = d + 1$, unique binary optimal price $1_W$, exact integral rounding $\nu_{\mathrm{cyc}} = \lfloor(d+1)/2\rfloor$ and $\tau_{\mathrm{fvs}} = d$ (closing odd-degree BT across the entire fractional band), SDP equality via $L(K_{d+1})$, and 2-vertex-strong complete bidirected rigidity ([`FractionalGapRigidity.lean`](DATG/Targets/BT/FractionalGapRigidity.lean)).
- **`[New Result]`** **Planar six-digon theorem & surface/minor closures:** Sharp planar $\delta^+ \ge 5 \implies 6$ vertex-disjoint directed cycles (tight on the bidirected icosahedron); unconditional all-k ($\delta^+ \ge 2k - 1 \implies k$ vertex-disjoint directed cycles, digons allowed) for toroidal (genus ≤ 1), K₅-minor-free, partial 3-tree, and oriented partial 5-tree digraphs (alongside planar); plus an Eulerian planar octahedron witness achieving an exact 2× fractional-to-integral gap.
- **`[DATG Reproof]`** **General k = 2 (Thomassen 1983) & General k = 3 (Lichiardopol–Pór–Sereni 2009):** Self-contained Lean 4.35 proofs that every finite nonempty digraph (digons allowed) with $\delta^+ \ge 3$ packs 2 vertex-disjoint directed cycles ([`BT.lean`](DATG/Targets/BT.lean)) and with $\delta^+ \ge 5$ packs 3 vertex-disjoint directed cycles, together with the $k = 2$ two-exception refinement and sharp bidirected $K_5$ certificate ([`ExactK3.lean`](DATG/Targets/BT/ExactK3.lean)).

### 7. Seymour's Second Neighborhood *(settled externally, 2026)* & Sullivan's Conjecture *(OPEN; Dec 2026 preprint under review)* — [`DATG/Targets/SNC/`](DATG/Targets/SNC.lean)
- **`[Advancement]` / `[DATG Reproof]`** **Zero-blowup real-weighted SNC:** Direct submodular proof of real-weighted Seymour's Second Neighborhood Theorem via left-Galois residuals without vertex blowups (extending Bourneuf–Charbit–Coulomb–Thomassé 2026; classical SNC was settled in 2026) ([`SNC.lean`](DATG/Targets/SNC.lean)).
- **`[New Result]` / `[Advancement]`** **Two-Seymour-Vertices & Sullivan's Conjecture:** Note that Chang–Feng–Zhao posted a December 2026 preprint (`arXiv:2612.38920`, *"A two-relation inequality and Sullivan's second neighbourhood conjecture"*) proving Sullivan's conjecture via a weighted two-relation inequality; independently formalized here are quantifier-swapped `WeightedRectangles` duality (extracting attachment-independent `RespectsCuts` from `TwoRelationIneq`, exact $3^k$ minimum-support growth at orders $6^k$ and unit-weight $45^k$, unconditional skew-symmetric equilibrium duality, regular-top-SCC and small-core $\lvert S_1 \rvert \le 5$ split dominance, and tight-vertex second-witness perturbation, [`WeightedRectangles.lean`](DATG/Core/WeightedRectangles.lean)), Two-Seymour-Vertices for sink-free planar (≥ 6 at δ⁺ = 2), K₅-minor-free, partial 3-tree, and multi-terminal-SCC orientations, all-degree real-weighted Eulerian Sullivan, Perron-spectral SNC, and oriented split Sullivan for tournament cores |Y| ≤ 3 with a 12-vertex refutation of tournament-core localization at |Y| = 4 ([`TwoSeymourAndSullivan.lean`](DATG/Targets/SNC/TwoSeymourAndSullivan.lean)).

---

## Repository Layout

| Path | What lives here |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) | 44 standalone flagship theorems stated in pure Mathlib (zero `DATG` imports) |
| [`DATG/Core/`](DATG/Core.lean) | 58 general-purpose Lean 4.35 libraries (never import `DATG/Targets/`) |
| [`DATG/Targets/`](DATG/Targets.lean) | Applications to the 7 conjectures (`CH`, `Tuza`, `ES`, `NL`, `Woodall`, `BT`, `SNC`) |
| [`DATG/CATALOG.md`](DATG/CATALOG.md) | Complete module-by-module index and theorem counts for all 135 Lean files |
| [`papers/`](papers/README.md) | Six standalone `amsart` manuscripts (TeX + compiled PDFs) |
| [`treatise/`](treatise/README.md) | Expository monograph (`datg.pdf`, 314 pp.) |
| [`studies/`](studies/README.md) | Research notes and exact-rational zero-float Python verification scripts |
| [`tools/`](tools/) | Lean axiom/hygiene auditors, standalone comparator, and zero-float AST checker |

---

## Core Mathematical Library (`DATG/Core/`)

`DATG/Core/` is strictly separated from the target conjectures: every module proves general theorems at their natural level of abstraction. It combines **`[DATG Reproof]`** formalizations of classical foundations (von Neumann, Tutte–Berge, Edmonds, Perron–Frobenius, Lovász $\vartheta(C_5) = \sqrt{5}$ and strong SDP duality, Thomassen planar 5-choosability, Galvin / Dinitz, Gallai A-paths & Mader S-paths, Chudnovsky–Seymour–Sullivan, Szemerédi Regularity, Shearer LLL, Alon–Tarsi, Staton, etc.) with **`[New Result]`** reusable engines developed for this project (continuous backward-separator weight transfer, left-Galois residuals, inhomogeneous Schur rewards, geometric-reset variance damping, variable-toll distance balls, asymmetric acyclic exchange & two-count second-hit bonuses, second-factorial incidence moments & harmonic bounds, weighted-rectangle tournament boundary duality, pure-kernel discharging compiler, linear triple nibble & neighborhood packing).

See [`DATG/CATALOG.md`](DATG/CATALOG.md) for the complete 58-module reference.

| Area | Key Formalized Tools & Classical Foundations |
| :--- | :--- |
| **Minimax, Convexity, SDP & Signed Matrices** | Von Neumann minimax, equivariant averaging, Lovász extension & discrete Fenchel duality (Frank / Murota L♮, M♮), Lovász ϑ-function strong SDP duality, Lovász Sandwich ($\alpha \le \vartheta \le \bar\chi_f \le \bar\chi$), Shannon capacity $\Theta(C_5) = \vartheta(C_5) = \sqrt{5}$ & Schrijver $\vartheta'$, Galois closure submodularity, weighted-rectangle tournament boundary duality & substitution support growth (`WeightedRectangles`), Schur complements, Fiedler–Pták M-matrices, Berman–Plemmons splittings, inhomogeneous Schur rewards & Kac–Poisson potentials. |
| **Flows, Cuts, Matroids, Paths & Matchings** | Robbins strong orientation, Edmonds arborescence packing, Ghouila–Houri total unimodularity, Lucchesi–Younger minimax, Edmonds matroid/polymatroid intersection & union, Tutte–Berge, Gallai–Edmonds, Edmonds matching polytope, Tutte b-factors, Gallai A-paths & Mader S-paths min-max, Chudnovsky–Seymour–Sullivan ($\beta \lt \gamma$), weighted feedback arc deficit, common-index second factorial moments & opposite-diagonal harmonic incidence bounds (`IncidenceMoments`), Staton's 5/14 independent-set theorem, Mader directed splitting-off, linear triple neighborhood packing. |
| **Spectral, Operator & Algebraic** | Wielandt Perron–Frobenius, Birkhoff–von Neumann, Sinkhorn–Knopp, unitary Complex Schur triangularization, Hoffman bounds, non-normal directed SVD expander mixing, undirected & Chung directed Cheeger inequalities, geometric-reset Markov variance damping & irregular-fiber concentration, tracial quartic/sextic SOS, Razborov flag algebras, Alon's Combinatorial Nullstellensatz, Alon–Tarsi list coloring, Hamidoune atoms, Petridis–Plünnecke–Ruzsa, Kneser's theorem. |
| **Planar Maps, List Coloring & Discharging** | Combinatorial maps / rotation systems, Euler–Poincaré formula, deletion–contraction duality, involutive 90° dual maps, Heawood planar 5-coloring, Thomassen planar 5-choosability, Galvin's theorem ($\chi'_\ell = \Delta$) & Dinitz's conjecture, Gale–Shapley stable matching, planar acyclic 8-coloring & sparse MAD acyclic 3/4-coloring, planar Younger's theorem, signed traversals & dual transshipment, and a 3-layer pure-kernel discharging compiler (`ChargeLedger`, `RingWordAutomaton`, `PlanarReducibility`). |
| **Directed Dynamics, Girth & Treewidth** | Chvátal–Lovász quasi-kernels, Landau's King theorem, Brooks's theorem, hole rotation, asymmetric acyclic exchange, path compression & pointwise two-count second-hit bonuses (`AcyclicExchange`), Karp minimum cycle mean, Gallai–Milgram, k-trees & K₄-minor equivalence, boolean & tropical treewidth profile automata, backward-separator weight transfer, light-cycle charging, and variable-toll distance balls (`1/5` price-variance inequality & $(g - 4\sqrt{g})\delta$ toll contraction). |
| **Probabilistic & Regularity** | Lopsided Lovász Local Lemma, Shearer's exact LLL criterion, finite Shannon entropy & Shearer's entropy lemma, Loomis–Whitney, Tao's tensor-power trick & method of types, finite linear 3-uniform Rödl nibble, directed Szemerédi regularity & cycle removal, Andrásfai–Erdős–Sós. |

---

## Papers & Monograph

All manuscripts compile cleanly with zero LaTeX errors or unresolved references (see [`papers/README.md`](papers/README.md) and [`treatise/README.md`](treatise/README.md) for details and build instructions):

| Document | Pages | Topic |
| :--- | ---: | :--- |
| **[Caccetta–Häggkvist Upper Half-Plane & First Subdiagonal](papers/upper_half_plane/ch_upper_half_plane_datg.pdf)** | 19 | Short self-contained proof for all q ≥ 1, d ≤ q + 1 (unweighted and continuous real-weighted) via backward separators and weight transfer |
| **[Planar Tuza & Neumann–Lara](papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf)** | 22 | Unconditional planar directed-C₃ TU, weighted planar Tuza without 4CT, exact-2-regular bounds, and partial-4-tree fractional dichromatic bound 7/3 |
| **[Erdős–Székely Quasi-Kernels](papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf)** | 20 | Strong-prime renormalization, coupled-polytope substitution, low-indegree half-bounds, Singer/Kautz constructions, and spectral/LLL bounds |
| **[Left-Galois Residuals & Weighted SNC](papers/snc/galois_residuals_and_weighted_snc.pdf)** | 19 | All-q Galois residual submodularity, explicit k-step Lovász extensions, and a direct real-weighted proof of Seymour's Second Neighborhood Theorem |
| **[All-q Caccetta–Häggkvist](papers/allq_ch/allq_caccetta_haggkvist_flag_svd_signed_inverse.pdf)** | 25 | Certified Flag-SOS bounds, non-normal SVD inequalities, signed-inverse minimax duality, and cyclic-interval stability |
| **[Exact Woodall k = 3](papers/woodall/exact_woodall_k3_matroids_and_planar_duality.pdf)** | 20 | Weighted polymatroid intersection, planar 90°-dual dijoin packing, bridge-component peeling, and rank ≤ 4 / rank-5 structural theorems |
| **[Universal DATG Treatise](treatise/datg.pdf)** | 314 | Unified monograph introducing the general framework and core engines (synchronized with an earlier 28-engine snapshot of the library) |

---

## Verifying Everything Locally

### 1. Build the Lean 4.35 library and audit axioms
```bash
lake exe cache get          # Fetch prebuilt Mathlib .oleans (first time only)
bash tools/audit_lean_axioms.sh
lake build
```

### 2. Run the standalone pure-Mathlib comparator (44 headline theorems)
```bash
lake build DATG && lake build Challenge
lake env lean --run tools/verify_comparator.lean
```
This replays all compiled proofs into a fresh Lean kernel, confirms `DATG.ChallengeSolutions` never imports `Challenge`, verifies exact syntactic equality of all 44 theorem statements and 106 `Challenge.*` definitions, and checks that only `[propext, Classical.choice, Quot.sound]` are used.

### 3. Replay all exact-rational Python verifiers
```bash
python3 -u -B -W error tools/audit_zero_float.py studies/
```

### 4. Manual GitHub Actions CI
CI ([`.github/workflows/datg-ci.yml`](.github/workflows/datg-ci.yml)) is manually dispatched rather than triggered on every push:
```bash
gh workflow run datg-ci.yml -f run_lean=true -f run_python=true -f run_paper=true
```
