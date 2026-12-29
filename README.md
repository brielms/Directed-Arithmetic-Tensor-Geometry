# Directed Arithmetic Tensor Geometry (DATG)

A formally verified **Lean 4.35** library, companion research papers, and exact-rational Python verification suite for extremal directed combinatorics, graph theory, discrete convexity, and spectral/LP duality.

Every theorem in the library compiles with **zero `sorry`**, **zero `native_decide`**, **zero warnings**, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## Start Here (For Readers Walking In Cold)

If you want to verify what is actually proved here without reading the whole codebase:

1. **Read [`Challenge.lean`](Challenge.lean)** — **28 headline theorems** stated in plain Mathlib with **zero imports from `DATG`**. You can read every statement directly and verify that the definitions match textbook mathematics.
2. **Run the independent kernel checker** (`tools/verify_comparator.lean`) — replays the compiled proofs from [`DATG/ChallengeSolutions.lean`](DATG/ChallengeSolutions.lean) in a fresh Lean kernel, checks that `ChallengeSolutions` never imports `Challenge`, and confirms all 28 statements match verbatim.
3. **Browse the papers** in [`papers/`](papers/README.md) — six self-contained `amsart` manuscripts covering the main results in standard mathematical prose.

### At a Glance

- **Lean 4.35 library:** 112 files · **6,412** public kernel-verified theorems · **48** general mathematical modules in `DATG/Core/` · **7** problem domains in `DATG/Targets/`.
- **External audit harness:** 28/28 standalone Mathlib statements verified via fresh-kernel replay (`523,359` replayed constants, standard axioms only).
- **Exact-rational scripts:** All computational witnesses and certificates under [`studies/`](studies/README.md) use exact `int` / `fractions.Fraction` arithmetic (AST-audited for zero floating-point operations).

---

## Headline Verified Theorems

All results below are proved in Lean 4.35 with no unverified assumptions (in particular, **none** of the planar theorems assume the Four-Color Theorem).

### 1. Caccetta–Häggkvist Conjecture (`DATG/Targets/CH/`)
- **Full upper half-plane and first subdiagonal (all $q \ge 1$):** Every finite nonempty $q$-cycle-free digraph with minimum out-degree $d \in [1, q+1]$ satisfies $|V| \ge qd + 1$ ([`UpperHalfPlane.lean`](DATG/Targets/CH/UpperHalfPlane.lean)).
- **Continuous real-weighted generalization:** For arbitrary real vertex weights $w_v \ge 1$ (unbounded $w_{\max}$) and weighted out-degree $\ge \delta$:
  - $W \ge q\delta + (\sum w_v^2)/W$ for all $0 < \delta \le q$;
  - $W \ge q\delta + 1$ unconditionally for all $0 < \delta \le q + 1$.
- **Global bounds for all $(q, d)$:** Pure-kernel flag-algebra and cycle-packing bounds $200r \le 69|V|$ at $q = 3$, universal $3qr \le 4|V|$ for all $q \ge 2$, and $25qr \le 32|V|$ for large $q$.
- **Algebraic and structural results:** Exact equivalence between Caccetta–Häggkvist and nonexistence of entrywise nonnegative inverses $(I + qA - J)^{-1} \ge 0$, dense $3$-block weighted `CH(3)` closure, and second-subdiagonal out-module reductions.

### 2. Tuza's Conjecture — Oriented & Undirected (`DATG/Targets/Tuza/`)
- **Oriented fractional rounding (beating $9/5$):** For every finite oriented graph and any family of directed triangles, $25\tau \le 42\tau^*$ ($\tau \le 1.68\,\tau^*$, improving Cooper–Grzesik–Kabela–Kráľ's $9/5$), yielding $\tau \le \frac{43}{25}\nu + \eta|V|^2$ and a uniform gap $\tau \le (2 - \varepsilon(\alpha))\nu$ whenever $\nu \ge \alpha|V|^2$ ([`PotentialRoundingFortyTwo.lean`](DATG/Targets/Tuza/PotentialRoundingFortyTwo.lean)).
- **Universal tournament gap:** There exists a universal constant $\varepsilon > 0$ such that every finite tournament satisfies $\tau \le (2 - \varepsilon)\nu$ ([`FractionalAndTournamentGap.lean`](DATG/Targets/Tuza/FractionalAndTournamentGap.lean)).
- **Global fractional bounds:** $3\tau^* = 3\nu^* \le 5\nu$ for **all** finite oriented graphs and **all** finite $K_4$-free undirected graphs, plus multiplicity-capped refinements $(3d - 2)\nu^* \le (5d - 4)\nu$.
- **Oriented bounded-width and bounded-multiplicity:** Sharp hereditary $3\tau \le 4\nu$ on oriented partial $3$-trees, $23\tau \le 45\nu$ when every arc lies in at most $3$ directed triangles, $50\tau \le 93\nu$ for exact-3-regular families, and sharp minimum size $\ge 27$ for nonempty exact-3-regular oriented families.
- **Undirected $K_4$-free graphs:** Hereditary $\tau \le 2\nu$ for all $4$-degenerate graphs (including partial $4$-trees), all **$8$-degenerate $K_4$-free graphs**, and all **$9$-degenerate cap-$3$ $K_4$-free graphs**, plus $W_5$-rigidity and cap-$2$ bounds ($2\tau \le 3\nu$, and $7\tau \le 10\nu$ when $W_5$-free) ([`UndirectedFrontier.lean`](DATG/Targets/Tuza/UndirectedFrontier.lean)).
- **Planar graphs:** Unconditional oriented planar total unimodularity ($\tau = \nu$) and weighted undirected planar Tuza ($\tau \le 2\nu$) without the Four-Color Theorem.

### 3. Erdős–Székely Small Quasi-Kernels (`DATG/Targets/ES/`)
- **Unrestricted asymmetric in-degree $\le 5$:** Every finite sink-free digraph (digons allowed, no cap on total in-degree) with asymmetric in-degree $\le 5$ has a $2$-quasi-kernel of size at most $|V|/2$ ([`AsymFiveAndWeightedDAG.lean`](DATG/Targets/ES/AsymFiveAndWeightedDAG.lean)).
- **Unconditional bounded in-degree (digons allowed):** $1785\,q_2 \le 926\,|V|$ ($\approx 0.5188\,|V|$) for $\Delta^- \le 6$, and $9071\,q_2 \le 5040\,|V|$ ($\approx 0.5556\,|V|$) for $\Delta^- \le 7$ ([`UnconditionalSixReselection.lean`](DATG/Targets/ES/UnconditionalSixReselection.lean)).
- **Bounded treewidth and planar digraphs:** Exact $2q_2 \le |V|$ for all partial $3$-trees (digons allowed); zero-4CT $2$-fold $9$-coloring of planar maps giving unconditional planar $12q_2 \le 7|V|$ and fractional load $v_{\mathrm{QK}} \le 7/12$ (sharpened to $34/63$ at $\Delta^- \le 3$ and $1/2$ at $\Delta^- \le 2$).

### 4. Neumann–Lara Dichromatic Conjecture (`DATG/Targets/NL/`)
- **Acyclic $2$-coloring:** Every oriented partial $3$-tree is acyclically $2$-colorable; planar orientations with bounded defective faces or rooted marked subgraphs are acyclically $2$-colorable.
- **Fractional dichromatic number:** $\vec\chi_f \le 7/3$ for all oriented partial $4$-trees; unconditional (non-planar) $\vec\chi_f \le 12/5$ for all oriented graphs with maximum degree $\Delta \le 5$; $\vec\chi_f < 5/2$ for $C_4$-free planar graphs ($84/37$), $\mathrm{MAD} < 36/7$, and dense planar graphs with structured tight cores ([`TightCoreAndOrderBounds.lean`](DATG/Targets/NL/TightCoreAndOrderBounds.lean)).

### 5. Woodall's Dicut–Dijoin Packing Conjecture (`DATG/Targets/Woodall/`)
- **Exact $k = 3$ closures:** Every digraph with minimum dicut $\ge 3$ packs $3$ disjoint dijoins when the dicut system has rank $\le 4$ (globally or per $2$-connected block), on triangle-free planar digraphs, on partial $3$-trees, and on planar digraphs with up to $8$ defective faces ([`ExactK3.lean`](DATG/Targets/Woodall/ExactK3.lean), [`Rank4And5.lean`](DATG/Targets/Woodall/Rank4And5.lean)).

### 6. Bermond–Thomassen Conjecture (`DATG/Targets/BT.lean`)
- **General $k = 2$:** Short proof that every finite nonempty digraph with $\delta^+ \ge 3$ contains $2$ vertex-disjoint directed cycles.
- **All-$k$ sparse and surface classes:** Unconditional all-$k$ ($\delta^+ \ge 2k - 1 \implies k$ vertex-disjoint directed cycles, digons allowed) for all **planar**, **toroidal ($\mathrm{genus} \le 1$)**, **$K_5$-minor-free**, and **partial $3$-tree** digraphs, plus a sharp planar $\delta^+ \ge 5$ six-digon theorem with tight icosahedron and octahedron witnesses ([`BT.lean`](DATG/Targets/BT.lean)).

### 7. Seymour's Second Neighborhood & Sullivan's Conjectures (`DATG/Targets/SNC/`)
- **Real-weighted Seymour's Second Neighborhood Theorem:** Direct proof via Galois residual submodularity without blowups ([`SNC.lean`](DATG/Targets/SNC.lean)).
- **Two-Seymour-Vertices & Sullivan's Conjecture:** At least two Seymour vertices in every sink-free planar, $K_5$-minor-free, partial $3$-tree, or multi-terminal-SCC orientation ($\ge 6$ at $\delta^+ = 2$); all-degree real-weighted Eulerian Sullivan; Perron-spectral SNC; and oriented split Sullivan for tournament cores of size $\le 3$ with a $12$-vertex refutation of core localization at $|Y| = 4$ ([`TwoSeymourAndSullivan.lean`](DATG/Targets/SNC/TwoSeymourAndSullivan.lean)).

---

## Repository Layout

| Path | What lives here |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) | 28 standalone flagship theorems stated in pure Mathlib (zero `DATG` imports) |
| [`DATG/Core/`](DATG/Core.lean) | 48 general-purpose Lean 4.35 libraries (never import `DATG/Targets/`) |
| [`DATG/Targets/`](DATG/Targets.lean) | Applications to the 7 conjectures (`CH`, `Tuza`, `ES`, `NL`, `Woodall`, `BT`, `SNC`) |
| [`DATG/CATALOG.md`](DATG/CATALOG.md) | Complete module-by-module index and theorem counts for all 112 Lean files |
| [`papers/`](papers/README.md) | Six standalone submission-ready `amsart` manuscripts (TeX + compiled PDFs) |
| [`treatise/`](treatise/README.md) | Expository monograph (`datg.pdf`, 314 pp.) |
| [`studies/`](studies/README.md) | Research notes and exact-rational zero-float Python verification scripts |
| [`tools/`](tools/) | Lean axiom/hygiene auditors, standalone comparator, and zero-float AST checker |

---

## Core Mathematical Library (`DATG/Core/`)

`DATG/Core/` is strictly separated from the target conjectures: every module proves general theorems at their natural level of abstraction. Below is a high-level map; see [`DATG/CATALOG.md`](DATG/CATALOG.md) for the complete 48-module reference.

| Area | Key Formalized Tools & Classical Foundations |
| :--- | :--- |
| **Minimax, Convexity & Signed Matrices** | Von Neumann minimax, equivariant averaging, Lovász extension & discrete Fenchel duality (Frank / Murota $L^\natural, M^\natural$), Galois closure submodularity, Schur complements, Fiedler–Pták $M$-matrices, Berman–Plemmons splittings, inhomogeneous Schur rewards & Kac–Poisson potentials. |
| **Flows, Cuts, Matroids & Matchings** | Robbins strong orientation, Edmonds arborescence packing, Ghouila–Houri total unimodularity, Lucchesi–Younger minimax, Edmonds matroid/polymatroid intersection & union, Tutte–Berge, Gallai–Edmonds, Edmonds matching polytope, Tutte $b$-factors, Staton's $\frac{5}{14}$ independent-set theorem, Mader directed splitting-off, linear triple neighborhood packing. |
| **Spectral, Operator & Algebraic** | Wielandt Perron–Frobenius, Birkhoff–von Neumann, Sinkhorn–Knopp, unitary Complex Schur triangularization, Hoffman bounds, non-normal directed SVD expander mixing, undirected & Chung directed Cheeger inequalities, tracial quartic/sextic SOS, Razborov flag algebras, Alon's Combinatorial Nullstellensatz, Alon–Tarsi list coloring, Hamidoune atoms, Petridis–Plünnecke–Ruzsa, Kneser's theorem. |
| **Planar Maps & Discharging** | Combinatorial maps / rotation systems, Euler–Poincaré formula, deletion–contraction duality, involutive $90^\circ$ dual maps, Heawood planar $5$-coloring, planar Younger's theorem, signed traversals & dual transshipment, and a 3-layer pure-kernel discharging compiler (`ChargeLedger`, `RingWordAutomaton`, `PlanarReducibility`). |
| **Directed Dynamics, Girth & Treewidth** | Chvátal–Lovász quasi-kernels, Landau's King theorem, Brooks's theorem, hole rotation, Karp minimum cycle mean, Gallai–Milgram, $k$-trees & $K_4$-minor equivalence, boolean & tropical treewidth profile automata, backward-separator weight transfer & light-cycle charging. |
| **Probabilistic & Regularity** | Lopsided Lovász Local Lemma, Shearer's exact LLL criterion, finite Shannon entropy & Shearer's entropy lemma, Loomis–Whitney, Tao's tensor-power trick & method of types, finite linear $3$-uniform Rödl nibble, directed Szemerédi regularity & cycle removal, Andrásfai–Erdős–Sós. |

---

## Papers & Monograph

All manuscripts compile cleanly with zero LaTeX errors or unresolved references (see [`papers/README.md`](papers/README.md) and [`treatise/README.md`](treatise/README.md) for details and build instructions):

| Document | Pages | Topic |
| :--- | ---: | :--- |
| **[Caccetta–Häggkvist Upper Half-Plane & First Subdiagonal](papers/upper_half_plane/ch_upper_half_plane_datg.pdf)** | 19 | Short self-contained proof for all $q \ge 1, d \le q+1$ (unweighted and continuous real-weighted) via backward separators and weight transfer |
| **[Planar Tuza & Neumann–Lara](papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf)** | 22 | Unconditional planar $\vec C_3$-TU, weighted planar Tuza without 4CT, exact-$2$-regular bounds, and partial-$4$-tree $\vec\chi_f \le 7/3$ |
| **[Erdős–Székely Quasi-Kernels](papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf)** | 20 | Strong-prime renormalization, coupled-polytope substitution, low-indegree half-bounds, Singer/Kautz constructions, and spectral/LLL bounds |
| **[Left-Galois Residuals & Weighted SNC](papers/snc/galois_residuals_and_weighted_snc.pdf)** | 19 | All-$q$ Galois residual submodularity, explicit $k$-step Lovász extensions, and a direct real-weighted proof of Seymour's Second Neighborhood Theorem |
| **[All-$q$ Caccetta–Häggkvist](papers/allq_ch/allq_caccetta_haggkvist_flag_svd_signed_inverse.pdf)** | 25 | Certified Flag-SOS bounds, non-normal SVD inequalities, signed-inverse minimax duality, and cyclic-interval stability |
| **[Exact Woodall $k = 3$](papers/woodall/exact_woodall_k3_matroids_and_planar_duality.pdf)** | 20 | Weighted polymatroid intersection, planar $90^\circ$-dual dijoin packing, bridge-component peeling, and rank-$\le 4$ / rank-$5$ structural theorems |
| **[Universal DATG Treatise](treatise/datg.pdf)** | 314 | Unified monograph introducing the general framework and core engines (synchronized with an earlier 28-engine snapshot of the library) |

---

## Verifying Everything Locally

### 1. Build the Lean 4.35 library and audit axioms
```bash
lake exe cache get          # Fetch prebuilt Mathlib .oleans (first time only)
bash tools/audit_lean_axioms.sh
lake build
```

### 2. Run the standalone pure-Mathlib comparator (28 headline theorems)
```bash
lake build DATG && lake build Challenge
lake env lean --run tools/verify_comparator.lean
```
This replays all compiled proofs into a fresh Lean kernel, confirms `DATG.ChallengeSolutions` never imports `Challenge`, verifies exact syntactic equality of all 28 theorem statements and 40 `Challenge.*` definitions, and checks that only `[propext, Classical.choice, Quot.sound]` are used.

### 3. Replay all exact-rational Python verifiers
```bash
python3 -u -B -W error tools/audit_zero_float.py studies/
```

### 4. Manual GitHub Actions CI
CI ([`.github/workflows/datg-ci.yml`](.github/workflows/datg-ci.yml)) is manually dispatched rather than triggered on every push:
```bash
gh workflow run datg-ci.yml -f run_lean=true -f run_python=true -f run_paper=true
```
