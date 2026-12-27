# Directed Arithmetic Tensor Geometry (DATG)

A unified algebraic, analytic, and formal (**Lean 4.35.0** + exact-rational Python) research program developing **Directed Arithmetic Tensor Geometry (DATG)** as a sovereign mathematical framework for extremal directed combinatorics, asymmetric packing–covering games, discrete convexity, and non-normal operator inequalities.

Originating inside [`brielms/caccetta-haggkvist-lean`](https://github.com/brielms/caccetta-haggkvist-lean) (`DATG` branch), this repository separates the **sovereign field core (`DATG.Core`)** from an **extensible roster of target domains (`DATG.Targets.*`)**, alongside the evolving **Universal DATG Treatise (`treatise/`)**, standalone spin-off manuscripts (`papers/`), and zero-float exact-arithmetic verification suites (`studies/`).

---

## Architecture: Core Field + Extensible Targets

```text
DATG.lean                 # Root Lean 4.35 library
DATG/
  Core/                   # Sovereign DATG theory (operads, hole-rotation, LBW minimax, Ehrhart dilation)
  Targets.lean            # Plug-in registry of active target domains
  Targets/<Name>/         # Any conjecture or theorem family (starts with CH, ES, Woodall, NL, Tuza)
  Capstone.lean           # Master curated theorems & live closure gates
  CATALOG.md              # Module registry & kernel audit ledger
treatise/                 # Universal DATG Treatise (datg.tex, sections/, datg.pdf — 270+ pp)
papers/                   # Standalone arXiv-ready spin-off manuscripts (one folder per paper/target)
studies/
  core/                   # Cross-cutting DATG core studies & verify_*.py suites
  targets/<name>/         # Target-specific research reports & verify_*.py suites
tools/                    # Zero-float AST auditor & Lean kernel hygiene checker
.github/workflows/        # Manual-trigger-only CI (workflow_dispatch; never runs automatically on push)
```

### Adding Any New Target Domain
DATG is built to absorb new conjectures and theorem families without restructuring:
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

- **Manual-only CI:** `.github/workflows/datg-ci.yml` runs **only on demand** via `workflow_dispatch` (GitHub Actions UI or `gh workflow run datg-ci.yml -f run_lean=true -f run_python=true -f run_paper=true`), never automatically on push.
- **Lean 4.35.0:** Zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.
- **Exact-Arithmetic Replay (`tools/audit_zero_float.py`):** Python standard library only (`int`, `fractions.Fraction`, `math`), AST-verified **0 floats**, **0 complex literals**, **0 raw `/` operators**, **0 warnings** (`-W error`), **0 `__pycache__`** (`-B`).
