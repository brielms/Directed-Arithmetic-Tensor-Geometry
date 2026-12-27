# Directed Arithmetic Tensor Geometry (DATG)

A unified algebraic, analytic, and formal (**Lean 4.35.0** + exact-rational Python) research program developing **Directed Arithmetic Tensor Geometry (DATG)** as a sovereign mathematical framework for extremal directed combinatorics, asymmetric packing–covering games, discrete convexity, and non-normal operator inequalities.

Originating inside [`brielms/caccetta-haggkvist-lean`](https://github.com/brielms/caccetta-haggkvist-lean) (`DATG` branch), this repository separates the **kernel-verified sovereign field core (`DATG.Core` — `21,440` LoC, `621` theorems, `0` warnings, `0` `sorry`)** from an **extensible roster of target domains (`DATG.Targets.*`)**, alongside the evolving **Universal DATG Treatise (`treatise/`)**, standalone spin-off manuscripts (`papers/`), and zero-float exact-arithmetic verification suites (`studies/`).

---

## Kernel-Verified `DATG.Core` (`21,440` LoC · `621` Lean 4.35 Theorems)

Every `DATG.Core` module compiles under `-DwarningAsError=true` with `0` `sorry`, `0` `native_decide`, and `Lean.collectAxioms` strictly inside `[propext, Classical.choice, Quot.sound]`:

1. **[`DATG.Core.DPCG`](DATG/Core/DPCG.lean) (`4,077` LoC · `204` theorems):** Self-contained finite von Neumann minimax, complementary slackness, Fulkerson/reciprocal packing–covering duality, 5-conjecture DPCG instantiations, universal support-dependent bypass operadic substitution (proving all-$t$ QKs satisfy Axiom `(OB)`), minimal-failure strong-connectivity & primality metatheorem, and Weighted-Lorentzian = $\ell_\infty$–Burg zero-gap minimax + `Test LBW`.
2. **[`DATG.Core.HoleRotation`](DATG/Core/HoleRotation.lean) (`5,839` LoC · `131` theorems):** Richardson asymmetric-DAG kernel theorem, zero-exception All-$k$ Asymmetric Hole-Rotation $k$-Coloring (subsuming Harutyunyan–Mohar Directed Brooks), Lovász $\frac45$-Brooks, $(2,2)$-Directed-Cactus structure theorem + $1$-apex $\Delta \le 4$ closure, unconditional all-$t \ge 3$ `ES-QK` closure, $\Delta^- \le 4 \implies q_2 \le n/2$, $\Delta^- \le 3 \implies v_{\mathrm{QK}} \le \frac12$, and the `NL => ES-QK` bridge.
3. **[`DATG.Core.Coverage`](DATG/Core/Coverage.lean) (`5,765` LoC · `115` theorems):** Chvátal–Lovász quasi-kernel existence (1974), Landau's King theorem (1953) via Bilinear Energy Polarization, HAQT / semicomplete $r$-partite / $4$-colorable / all-round $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac12$ closures, blow-up renormalization sandwich, localized trimming, hereditary renormalization bridge, and the **Quadruple Universal Strong-Prime Equivalence of Erdős–Székely**.
4. **[`DATG.Core.CutFlow`](DATG/Core/CutFlow.lean) (`5,759` LoC · `171` theorems):** Birkhoff dicut indicator modularity, **self-contained unconditional Edmonds (1973) Disjoint Spanning Out-Arborescence Theorem** & **Robbins (1939) Strong Orientation Theorem**, Woodall $k=2$, integral flow rounding, Gupta bipartite cover-index, tight-dicut splitting, $st$-series–parallel Woodall, denominator-killing homogenization, $\min(\rho, \rho^{\mathrm{rev}}) \le 1$ modular peeling, exact-ceiling circular $r$-flow $\lceil \tau/r \rceil$ packer, and general clutter Period-$Q$ Ehrhart dilation + Sylvester–Frobenius collapse.

See [`DATG/CATALOG.md`](DATG/CATALOG.md) and [`DATG/Capstone.lean`](DATG/Capstone.lean) (`datg_core_master_showcase`) for the full verified manifest.

---

## Architecture: Core Field + Extensible Targets

```text
DATG.lean                 # Root Lean 4.35 library
DATG/
  Core.lean               # Imports all 4 kernel-verified DATG.Core engines
  Core/{DPCG,HoleRotation,Coverage,CutFlow}.lean
  Targets.lean            # Plug-in registry of active target domains
  Targets/<Name>/         # Any conjecture or theorem family (starts with CH, ES, Woodall, NL, Tuza)
  Capstone.lean           # Master curated showcase & live closure gates
  CATALOG.md              # Module registry & kernel audit ledger
treatise/                 # Universal DATG Treatise (datg.tex, sections/, datg.pdf — 270+ pp)
papers/                   # Standalone arXiv-ready spin-off manuscripts (one folder per paper/target)
studies/
  core/                   # Cross-cutting DATG core studies & verify_*.py suites
  targets/<name>/         # Target-specific research reports & verify_*.py suites
tools/                    # Zero-float AST auditor, Lean hygiene & kernel axiom checker
.github/workflows/        # Manual-trigger-only CI (workflow_dispatch; never runs automatically on push)
```

### Adding Any New Target Domain
1. Add `DATG/Targets/<Name>.lean` (and optional `DATG/Targets/<Name>/` submodules) and register it in `DATG/Targets.lean` + `DATG/Capstone.lean`.
2. Add `studies/targets/<name>/` for reports and zero-float `verify_*.py` scripts.
3. Add a new `\datgpart` in `treatise/datg.tex` and (when ready) a standalone manuscript in `papers/<name>/`.

---

## Initial Active Targets

*(Calibrated to late-2026 literature; Seymour's Second Neighborhood Conjecture [Sept 2026] and large-$k$ Bermond–Thomassen [Dec 2026] are excluded as resolved.)*

| Target | Problem | Lean Namespace | Studies |
| :--- | :--- | :--- | :--- |
| **All-$q$ CH** | Caccetta–Häggkvist Conjecture (1978) | `DATG.Targets.CH` | `studies/targets/ch/` |
| **ES-QK** | Erdős–Székely Small Quasi-Kernels (1976) | `DATG.Targets.ES` | `studies/targets/es/` |
| **Woodall** | Woodall's Dicut–Dijoin Packing Conjecture (1978) | `DATG.Targets.Woodall` | `studies/targets/woodall/` |
| **Neumann-Lara** | Neumann-Lara Planar Dichromatic Conjecture (1985) | `DATG.Targets.NL` | `studies/targets/nl/` |
| **Tuza** | Tuza's Triangle Packing–Covering Conjecture (1981) | `DATG.Targets.Tuza` | `studies/targets/tuza/` |

---

## Verification & Manual CI

- **Manual-only CI:** `.github/workflows/datg-ci.yml` runs **only on demand** via `workflow_dispatch` (`gh workflow run datg-ci.yml -f run_lean=true -f run_python=true -f run_paper=true`), never automatically on push.
- **Lean 4.35.0:** Zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; `Lean.collectAxioms` strictly in `[propext, Classical.choice, Quot.sound]`.
- **Exact-Arithmetic Replay (`tools/audit_zero_float.py`):** Python stdlib only (`int`, `fractions.Fraction`, `math`), AST-verified `0` floats, `0` complex literals, `0` raw `/` operators, `0` warnings (`-W error`), `0` `__pycache__` (`-B`).
