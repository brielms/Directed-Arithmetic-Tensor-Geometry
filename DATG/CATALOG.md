# DATG Formal Library Catalog

Tracks all kernel-verified Lean 4.35.0 modules under `DATG/` (`0` warnings under `-DwarningAsError=true`, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `Lean.collectAxioms` strictly in `[propext, Classical.choice, Quot.sound]`).

## Kernel-Verified Summary (`DATG.Core` Complete: `21,440` LoC · `621` Theorems)

| Module | LoC | Verified Theorems | Classical Foundations Absorbed | DATG Frontier Theorems |
| :--- | ---: | ---: | :--- | :--- |
| [`DATG.Core.DPCG`](Core/DPCG.lean) | `4,077` | `204` | Finite von Neumann minimax, complementary slackness, Fulkerson/reciprocal packing–covering duality, Gibbs' inequality | 5-conjecture DPCG instantiations, Axiom `(OB)` bypass substitution (`Neon #8`, `Neon #5`), minimal-failure primality metatheorem, Weighted-Lorentzian = $\ell_\infty$–Burg zero-gap minimax + `Test LBW` |
| [`DATG.Core.HoleRotation`](Core/HoleRotation.lean) | `5,839` | `131` | Richardson asymmetric-DAG kernel theorem, Harutyunyan–Mohar Directed Brooks (subsumed w/ zero exceptions), Lovász $\frac45$-Brooks | All-$k$ Hole-Rotation (`Neon #8 Thm 2.1`), $(2,2)$-Directed-Cactus & $1$-apex $\Delta\le 4$ (`Neon #7 Thms 1.1–1.3`), `Astra #114` ($\Delta^-\le 4 \implies q_2\le n/2$, $\Delta^-\le 3 \implies v_{\mathrm{QK}}\le \frac12$), all-$t\ge 3$ `ES-QK` closure, `NL => ES-QK` bridge |
| [`DATG.Core.Coverage`](Core/Coverage.lean) | `5,765` | `115` | Chvátal–Lovász quasi-kernel existence (1974), Landau's King theorem (1953) | Bilinear Energy Polarization (`Neon #5 Thms 2.1(3), 3.1`), HAQT/semicomplete $r$-partite/$4$-colorable/all-round $\gamma_{\mathrm{cov}}^{(1/2)}\ge\frac12$ (`Neon #9 Thm 1.2`), blow-up renormalization sandwich, localized trimming, hereditary bridge, & **Quadruple Universal Strong-Prime Equivalence of Erdős–Székely** (`Neon #5 Thm 2.3`) |
| [`DATG.Core.CutFlow`](Core/CutFlow.lean) | `5,759` | `171` | **Edmonds (1973) Disjoint Spanning Out-Arborescences** (self-contained via Lovász peeling), **Robbins (1939) Strong Orientation**, Woodall $k=2$, Birkhoff dicut modularity, integral flow rounding, Gupta cover-index, Sylvester–Frobenius | Tight-dicut splitting, internal $k$-arc splitting, $st$-series–parallel Woodall, denominator-killing homogenization, reversal duality + $\min(\rho,\rho^{\mathrm{rev}})\le 1$ peeling, exact-ceiling circular $r$-flow $\lceil \tau/r \rceil$ (incl. Eulerian $\lceil \tau/2 \rceil$), & general clutter Period-$Q$ Ehrhart dilation + Frobenius collapse (`Neon #6`, `Neon #12`) |
| **Total `DATG.Core`** | **`21,440`** | **`621`** | **`0` warnings · `0` `sorry` · `0` `native_decide`** | **`100%` `[propext, Classical.choice, Quot.sound]`** |

## Extensible Target Pillars (`DATG.Targets.*`)

| Namespace | Role | Status |
| :--- | :--- | :--- |
| `DATG.Targets.CH` | All-$q$ Caccetta–Häggkvist (69 zero-warning modules ready from `lean-ch` `Stage §5.37`) | Ready for migration |
| `DATG.Targets.ES` | Erdős–Székely Small Quasi-Kernels | Fed by `DATG.Core.{DPCG,HoleRotation,Coverage}` |
| `DATG.Targets.Woodall` | Cut–Flow Integrality & Dicut–Dijoin Packing | Fed by `DATG.Core.{DPCG,CutFlow}` |
| `DATG.Targets.NL` | Neumann-Lara Planar Dichromatic & Stability | Fed by `DATG.Core.{DPCG,HoleRotation}` |
| `DATG.Targets.Tuza` | Oriented $\vec{C}_3$-Tuza & Undirected $K_3$-Tuza | Fed by `DATG.Core.{DPCG,CutFlow}` |
| `DATG.Targets.<Next>` | Plug-in slot for any future conjecture / theorem family | Extensible |
| `DATG.Capstone` | Master Multi-Target Capstone (`datg_core_master_showcase`) | Verified & live |
