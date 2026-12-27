# Directed Arithmetic Tensor Geometry (DATG)

A unified algebraic, analytic, and formal (**Lean 4.35.0** + exact-rational Python) research program developing **Directed Arithmetic Tensor Geometry (DATG)** as a single cohesive theory for extremal directed graph theory, asymmetric packing–covering games, and discrete convexity.

Originating inside [`brielms/caccetta-haggkvist-lean`](https://github.com/brielms/caccetta-haggkvist-lean) (`DATG` branch), this repository houses the sovereign multi-conjecture DATG framework, its modular Lean 4 library, the evolving treatise, standalone spin-off manuscripts, and zero-float exact-arithmetic verification suites.

---

## Core Unified Calculus

DATG treats asymmetric extremal combinatorics through four interlocking engines:

1. **Asymmetric Packing–Covering Operads (`DATG/Core`):** Support-dependent lexicographic substitution laws, renormalization fixed points (e.g., $v_q$ for `CH(q)` and $\gamma_{\mathrm{cov}}^{(1/2)}$ for Erdős–Székely), and minimal-failure primality reductions.
2. **Hole-Rotation & Slot-Burning Dynamics (`DATG/Core`):** All-$k$ asymmetric hole-rotation coloring (zero Brooks exceptions), $(2,2)$-directed-cactus rigidity, and $r$-slot-burning matching-orientation duals.
3. **Weighted-Lorentzian = $\ell_\infty$–Burg Minimax & Operator Convexity (`DATG/Core`):** Universal zero-gap minimax (`Test LBW`), directed Lorentzianity & $M/M_2$-convexity, Boolean Fourier–Walsh spectra, and tracial sum-of-squares compression.
4. **Periodic Ehrhart Dilation & Cut–Flow Integrality (`DATG/Core`):** Box-TDI submodular flows, circular $r$-flow Edmonds arborescence packing, and period-$Q$ dilation-loss bridges across ideal and non-ideal clutters.

## Flagship Open Conjectures Targeted

*(Calibrated to late-2026 literature; Seymour's Second Neighborhood Conjecture [solved Sept 2026] and large-$k$ Bermond–Thomassen [Dec 2026] are excluded as resolved.)*

| Pillar | Flagship Conjecture | Lean Namespace | Studies |
| :--- | :--- | :--- | :--- |
| **All-$q$ CH** | Caccetta–Häggkvist Conjecture (1978) | `DATG.CH` | `studies/ch/` |
| **ES-QK** | Erdős–Székely Small Quasi-Kernels (1976) | `DATG.ES` | `studies/es/` |
| **Woodall** | Woodall's Dicut–Dijoin Packing Conjecture (1978) | `DATG.Woodall` | `studies/woodall/` |
| **Neumann-Lara** | Neumann-Lara Planar Dichromatic Conjecture (1985) | `DATG.NL` | `studies/nl/` |
| **Tuza** | Tuza's Triangle Packing–Covering Conjecture (1981) | `DATG.Tuza` | `studies/tuza/` |

---

## Repository Structure

```text
DATG.lean            # Root Lean 4.35 library entry point
DATG/
  Core/              # Unified DATG meta-calculus
  CH/                # All-q Caccetta–Häggkvist pillar
  ES/                # Erdős–Székely small quasi-kernels pillar
  Woodall/           # Cut–flow integrality & dicut packing pillar
  NL/                # Neumann-Lara dichromatic & stability pillar
  Tuza/              # Oriented C3-Tuza & undirected K3-Tuza pillar
  Capstone.lean      # Master multi-conjecture DATG capstone
  CATALOG.md         # Module registry & kernel audit ledger
treatise/            # Universal DATG Treatise (LaTeX + PDF)
papers/              # Standalone arXiv-ready spin-off papers
studies/             # Audited research reports + zero-float verify_*.py suites
tools/               # Zero-float AST auditor & Lean kernel axiom checker
.github/workflows/   # CI: zero-float Python suite + Lean 4.35 DAG build + nanoda
```

## Verification Standards

- **Lean 4.35.0:** Zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; `#print axioms` strictly contained in `[propext, Classical.choice, Quot.sound]`.
- **Computational Replay (`tools/audit_zero_float.py`):** Python standard library only (`int`, `fractions.Fraction`, `math`), AST-verified **0 floats**, **0 complex literals**, **0 raw `/` float-division operators**, **0 warnings** (`-W error`), **0 `__pycache__`** (`-B`).
