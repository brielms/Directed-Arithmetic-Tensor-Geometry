# DATG Formal Library Catalog

Tracks all kernel-verified Lean 4.35.0 modules under `DATG/` (`0` warnings, `0` `sorry`, `0` `native_decide`, axioms strictly in `[propext, Classical.choice, Quot.sound]`).

| Namespace | Role | Status |
| :--- | :--- | :--- |
| `DATG.Core` | Sovereign field kernel (DPCG operads, All-$k$ Hole-Rotation, `Test LBW`, Ehrhart dilation) | Skeleton ready (`Stage §5.38` pending) |
| `DATG.Targets.CH` | All-$q$ Caccetta–Häggkvist (69 zero-warning modules ready from `lean-ch` `Stage §5.37`) | Ready for migration |
| `DATG.Targets.ES` | Erdős–Székely Small Quasi-Kernels ($\Delta^- \le 4$, $t \ge 3$, $\gamma_{\mathrm{cov}}^{(1/2)}$) | Skeleton ready (`Stage §5.38` pending) |
| `DATG.Targets.Woodall` | Cut–Flow Integrality, $M_2$-convexity, Circular $r$-Flow Packer | Skeleton ready |
| `DATG.Targets.NL` | Neumann-Lara Planar Dichromatic, $(2,2)$-Directed-Cactus, Singer Refutation | Skeleton ready |
| `DATG.Targets.Tuza` | Oriented $\vec{C}_3$-Tuza & Undirected $K_3$-Tuza Packing–Covering | Skeleton ready |
| `DATG.Targets.<Next>` | Plug-in slot for any future conjecture / theorem family | Extensible |
| `DATG.Capstone` | Master Multi-Target Capstone & Curated Live Gates | Skeleton ready |
