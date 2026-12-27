# Directed Arithmetic Tensor Geometry (DATG)

A unified algebraic, analytic, and formal (**Lean 4.35.0** + exact-rational Python) research program developing **Directed Arithmetic Tensor Geometry (DATG)** as a sovereign mathematical framework for extremal directed combinatorics, asymmetric packing–covering games, discrete convexity, and non-normal operator inequalities.

Originating inside [`brielms/caccetta-haggkvist-lean`](https://github.com/brielms/caccetta-haggkvist-lean) (`DATG` branch), this repository strictly separates a **purified, maximum-generality formal core (`DATG.Core` — 7 general engines + `Bridges`, `29,767` LoC, `840` kernel theorems)** from an **extensible roster of target specializations (`DATG.Targets.*` — 6 populated pillars, `5,561` LoC, `125` theorems; `968` total verified theorems across `35,438` LoC)**, alongside the evolving **Universal DATG Treatise (`treatise/datg.pdf`, `295` pp.)**, standalone spin-off drafts (`papers/`), and zero-float exact-arithmetic verification suites (`studies/`).

---

## Purified `DATG.Core` — 7 Maximum-Generality Engines (`29,767` LoC · `840` Theorems)

Every `DATG.Core` module compiles under `-DwarningAsError=true` with `0` `sorry`, `0` `admit`, `0` `native_decide`, and `Lean.collectAxioms` strictly inside `[propext, Classical.choice, Quot.sound]`:

1. **[`DATG.Core.DPCG`](DATG/Core/DPCG.lean) (`4,077` LoC · `204` theorems):** Self-contained finite von Neumann minimax, complementary slackness, Fulkerson/reciprocal packing–covering duality, universal support-dependent bypass operadic substitution (Axiom `(OB)`), minimal-failure strong-connectivity & primality metatheorem, and Weighted-Lorentzian = $\ell_\infty$–Burg zero-gap minimax + `Test LBW`.
2. **[`DATG.Core.GaloisResidual`](DATG/Core/GaloisResidual.lean) (`2,172` LoC · `69` theorems):** Weighted closure-boundary submodularity, all-$q$ $k$-step Left-Galois Residual `QFree(q)` preservation ($H \mapsto (G \backslash H)^+$ universal $\mathrm{Ext}_q(G)$ endomorphism), full weighted saturation-contraction $\Phi_w(G \backslash H) \le \Phi_w(H)$, and all-$q$ weighted Seacrest–DATG `SubsetDeficit` + shell-contraction reduction.
3. **[`DATG.Core.HoleRotation`](DATG/Core/HoleRotation.lean) (`3,470` LoC · `106` theorems):** Richardson asymmetric-DAG kernel theorem, universal hole-rotation & cyclic lap-rotation dynamics, zero-exception All-$k$ Asymmetric Hole-Rotation $k$-Coloring (subsuming Harutyunyan–Mohar Directed Brooks), Lovász $\frac45$-Brooks, Independent Support Principle, deficiency matching & all-$t$ localized trimming, and `HasFracAcyclicCover`.
4. **[`DATG.Core.Coverage`](DATG/Core/Coverage.lean) (`5,765` LoC · `115` theorems):** Chvátal–Lovász quasi-kernel existence (1974), Landau's King theorem (1953) via Bilinear Energy Polarization, universal independent-set coverage floor, blow-up renormalization sandwich, localized trimming, hereditary renormalization bridge, and Quadruple Universal Strong-Prime Equivalence.
5. **[`DATG.Core.CutFlow`](DATG/Core/CutFlow.lean) (`5,519` LoC · `159` theorems):** Birkhoff dicut indicator modularity, **Robbins (1939) Strong Orientation**, **Edmonds (1973) Disjoint Spanning Out-Arborescences** (self-contained via Lovász peeling), integral flow rounding, reversal duality, modular peeling, Gupta bipartite cover-index, tight-dicut & $k$-arc splitting, exact-ceiling circular $r$-flow $\lceil \tau/r \rceil$, and general clutter Period-$Q$ Ehrhart dilation + Sylvester–Frobenius collapse.
6. **[`DATG.Core.TotalUnimodularity`](DATG/Core/TotalUnimodularity.lean) (`2,037` LoC · `39` theorems):** Full **Ghouila–Houri (1962)** equitable-row-signing iff, TU integral box-polytope optimality, Hahn–Banach strong LP duality, exact quadruple integral minimax ($\tau = \tau^* = \nu^* = \nu$), laminar cut TU, cross-free dicut TU, and concrete rooted directed tree **Tutte Network-Matrix TU**.
7. **[`DATG.Core.TracialSOS`](DATG/Core/TracialSOS.lean) (`6,127` LoC · `113` theorems):** Pure Hermitian/PSD spectral Jensen compression, exact symmetric cancellation, exact Rank-2 Grassmann-angle Loewner inequality, unconditional Cubic PSD ($x^3$) & **Indefinite-Hermitian Quartic ($x^4$) Tracial SOS** (exact equality iff block-diagonal), and exact Block-Diagonal `FENCHEL-EXACT` convex splitting + $(x)_+^2$ closure *(zero digraph assumptions)*.
8. **[`DATG.Core.Bridges`](DATG/Core/Bridges.lean) (`600` LoC · `35` theorems):** Lossless canonical bijections (`dpcgEquivHR`, `dpcgEquivCov`, `hrEquivCov`), exact invariant preservation, and pure minimax–coverage equalities.

See [`DATG/CATALOG.md`](DATG/CATALOG.md) and [`DATG/Capstone.lean`](DATG/Capstone.lean) (`datg_core_master_showcase`) for the full verified manifest.

---

## Populated Target Pillars (`DATG.Targets.*` — `5,561` LoC · `125` Theorems)

| Target | Problem / Landmark | Lean Module | LoC / Thms | Studies |
| :--- | :--- | :--- | ---: | :--- |
| **All-$q$ CH** | Caccetta–Häggkvist Conjecture (1978) *(open)* | [`DATG.Targets.CH`](DATG/Targets/CH.lean) | `733` / `26` | `studies/targets/ch/` |
| **ES-QK** | Erdős–Székely Small Quasi-Kernels (1976) *(open)* | [`DATG.Targets.ES`](DATG/Targets/ES.lean) | `1,219` / `25` | `studies/targets/es/` |
| **Woodall** | Woodall's Dicut–Dijoin Conjecture (1978) *(open)* | [`DATG.Targets.Woodall`](DATG/Targets/Woodall.lean) | `304` / `13` | `studies/targets/woodall/` |
| **Neumann-Lara** | Neumann-Lara Planar Dichromatic Conjecture (1985) *(open)* | [`DATG.Targets.NL`](DATG/Targets/NL.lean) | `1,476` / `14` | `studies/targets/nl/` |
| **Tuza** | Tuza's Triangle Packing–Covering Conjecture (1981) *(open)* | [`DATG.Targets.Tuza`](DATG/Targets/Tuza.lean) | `1,688` / `42` | `studies/targets/tuza/` |
| **SNC (Benchmark)** | Real-Weighted Seymour's Second Neighborhood Theorem *(solved 2026; zero-blowup DATG benchmark)* | [`DATG.Targets.SNC`](DATG/Targets/SNC.lean) | `141` / `5` | `studies/targets/snc/` |

---

## Architecture & Extensibility

```text
DATG.lean                 # Root Lean 4.35 library
DATG/
  Core.lean               # Imports all 7 purified DATG.Core engines + Bridges
  Core/{DPCG,GaloisResidual,HoleRotation,Coverage,CutFlow,TotalUnimodularity,TracialSOS,Bridges}.lean
  Targets.lean            # Plug-in registry of active target domains
  Targets/{CH,ES,Woodall,NL,Tuza,SNC}.lean
  Capstone.lean           # Master curated showcase & live closure gates
  CATALOG.md              # Module registry & full-kernel audit ledger
treatise/                 # Universal DATG Treatise (datg.tex, sections/, datg.pdf — 295 pp)
papers/                   # Standalone arXiv-ready spin-off manuscripts (one folder per paper/target)
studies/
  core/                   # Cross-cutting DATG core studies & verify_*.py suites
  targets/<name>/         # Target-specific research reports & verify_*.py suites
tools/                    # Zero-float AST auditor, Lean hygiene & kernel axiom checker
.github/workflows/        # Manual-trigger-only CI (workflow_dispatch; never runs automatically on push)
```

---

## Verification & Manual CI

- **Manual-only CI:** `.github/workflows/datg-ci.yml` runs **only on demand** via `workflow_dispatch` (`gh workflow run datg-ci.yml -f run_lean=true -f run_python=true -f run_paper=true`), never automatically on push.
- **Lean 4.35.0:** Zero warnings (`-DwarningAsError=true`), zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; `Lean.collectAxioms` strictly in `[propext, Classical.choice, Quot.sound]` (`968` theorems, `bad=0`).
- **Exact-Arithmetic Replay (`tools/audit_zero_float.py`):** Python stdlib only (`int`, `fractions.Fraction`, `math`), AST-verified `0` floats, `0` complex literals, `0` raw `/` operators, `0` warnings (`-W error`), `0` `__pycache__` (`-B`).
