# DATG Formal Library Catalog

Tracks all kernel-verified Lean 4.35.0 modules under `DATG/` (`0` warnings, `0` `sorry`, `0` `native_decide`, axioms strictly in `[propext, Classical.choice, Quot.sound]`).

## Top-Level Architecture

| Namespace | Role | Status |
| :--- | :--- | :--- |
| `DATG.Core` | Sovereign field kernel (foundational engines + classical corollaries + meta-theorems) | Planned for Wave #3 (`4` Neon XHigh modules below) |
| `DATG.Targets.CH` | All-$q$ Caccetta–Häggkvist (69 zero-warning modules ready from `lean-ch` `Stage §5.37`) | Ready for migration |
| `DATG.Targets.ES` | Erdős–Székely Small Quasi-Kernels | Fed by `DATG.Core.{DPCG,HoleRotation,Coverage}` |
| `DATG.Targets.Woodall` | Cut–Flow Integrality & Dicut–Dijoin Packing | Fed by `DATG.Core.{DPCG,CutFlow}` |
| `DATG.Targets.NL` | Neumann-Lara Planar Dichromatic & Stability | Fed by `DATG.Core.{DPCG,HoleRotation}` |
| `DATG.Targets.Tuza` | Oriented $\vec{C}_3$-Tuza & Undirected $K_3$-Tuza | Fed by `DATG.Core.{DPCG,PackingCovering}` |
| `DATG.Targets.<Next>` | Plug-in slot for any future conjecture / theorem family | Extensible |
| `DATG.Capstone` | Master Multi-Target Capstone & Curated Live Gates | Skeleton ready |

---

## Wave #3 Queued Blueprint — `DATG.Core` Foundational Formalization (`4x Gemini Neon XHigh`)

Each module formalizes reusable classical foundations directly in DATG's unified language AND proves our new cross-target frontier theorems as clean corollaries:

1. **`DATG.Core.DPCG` (Minimax, Blocking & Operads):**
   - *Classical foundations:* Finite von Neumann / LP minimax duality, Fulkerson blocking duality, complementary slackness.
   - *DATG unification:* Universal DPCG functor (`CH`, `ES-QK`, `Woodall`, `NL`, `Tuza`), support-dependent bypass substitution (`Neon #8 Thm 1`), minimal-failure primality metatheorem, Weighted-Lorentzian = $\ell_\infty$–Burg duality (`Neon #8 Thm 3`).
2. **`DATG.Core.HoleRotation` (All-$k$ Hole-Rotation, Directed Brooks & Slot-Burning):**
   - *Classical foundations:* Directed Brooks (Harutyunyan–Mohar, zero exceptions via `Neon #8 Thm 2.1`), Richardson's Kernel Theorem for asymmetric-acyclic digraphs.
   - *DATG frontier corollaries:* `Astra #114` ($\Delta^- \le 4 \implies q_2 \le n/2$), `Neon #8 Thm 2.3` (all-$t \ge 3$ `ES-QK` unconditional closure + `NL => ES-QK` bridge $\gamma_{\mathrm{cov}} \ge \vec\chi_f^{-1}$), `Neon #7 Thm 1.3` ($(2,2)$-Directed-Cactus structure theorem).
3. **`DATG.Core.Coverage` (Chvátal–Lovász, Landau's King & Strong-Prime Renormalization):**
   - *Classical foundations:* Chvátal–Lovász quasi-kernel existence, Landau's King Theorem (as a corollary of Bilinear Energy Polarization).
   - *DATG frontier corollaries:* `Neon #5` $\gamma_{\mathrm{cov}} \ge \frac12 + \frac{1}{2n}$ and $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac12$ on all tournaments, semicomplete, quasi-transitive, and substitution towers; blow-up renormalization limit (`Neon #5 Thm 2.2`); **Quadruple Universal Strong-Prime Equivalence** (`Neon #5 Thm 2.3`).
4. **`DATG.Core.CutFlow` (Dicut Lattice, Robbins $k=2$, Lucchesi–Younger & Edmonds Arborescences):**
   - *Classical foundations:* Birkhoff dicut indicator modularity, Robbins $k=2$ Woodall, Gupta's bipartite cover-index, Edmonds disjoint spanning arborescences / Lucchesi–Younger duals.
   - *DATG frontier corollaries:* `Neon #6` lossless $K_{k+1,k+1}-e$ bipartite reduction, tight-dicut splitting & $(\min,+)$ series–parallel semiring, cross-free TU packing, $\rho \le 1$ modular peeling & reversal duality, and exact-ceiling circular $r$-flow $\implies \lceil \tau/r \rceil$ packer.
