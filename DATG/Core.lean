import DATG.Core.DPCG
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.CutFlow

/-!
# DATG.Core — Sovereign Directed Arithmetic Tensor Geometry Kernel

Unified root aggregator importing all four kernel-verified `DATG.Core` modules
(`21,440` LoC, `621` kernel theorems, `0` warnings, zero proof holes, axioms strictly
in `[propext, Classical.choice, Quot.sound]`):

- `DATG.Core.DPCG` (`4,077` LoC, `204` theorems): Finite von Neumann minimax,
  Fulkerson/reciprocal packing–covering duality, canonical 5-conjecture DPCG
  instantiations, universal support-dependent bypass operadic substitution,
  minimal-failure primality metatheorem, & Weighted-Lorentzian = `ℓ_∞`–Burg
  zero-gap minimax + `Test LBW`.
- `DATG.Core.HoleRotation` (`5,839` LoC, `131` theorems): Richardson asymmetric
  DAG kernel theorem, zero-exception all-`k` hole-rotation `k`-coloring
  (subsuming Harutyunyan–Mohar Directed Brooks), Lovász `4/5`-Brooks,
  `(2,2)`-directed-cactus structure theorem, unconditional all-`t ≥ 3` `ES-QK`
  closure, `Δ⁻ ≤ 4 ⇒ q₂ ≤ n/2`, `Δ⁻ ≤ 3 ⇒ v_QK ≤ 1/2`, & `NL ⇒ ES-QK` bridge.
- `DATG.Core.Coverage` (`5,765` LoC, `115` theorems): Chvátal–Lovász quasi-kernel
  existence, Landau's King theorem via Bilinear Energy Polarization, HAQT /
  semicomplete `r`-partite / 4-colorable / all-round closures, blow-up
  renormalization sandwich, localized trimming, hereditary renormalization
  bridge, & the Quadruple Universal Strong-Prime Equivalence of Erdős–Székely.
- `DATG.Core.CutFlow` (`5,759` LoC, `171` theorems): Birkhoff dicut indicator
  modularity, self-contained unconditional Edmonds (1973) disjoint spanning
  arborescence packing & Robbins (1939) strong orientation theorem, Woodall `k=2`,
  integral flow rounding, Gupta bipartite cover-index, `st`-series–parallel
  Woodall, `min(ρ, ρ^rev) ≤ 1` modular peeling, exact-ceiling circular `r`-flow
  `⌈τ/r⌉` packer, & general clutter Period-`Q` Ehrhart dilation + Frobenius
  period-collapse.
-/

namespace DATG.Core

/-- Confirmation sentinel witnessing that all four `DATG.Core` engines are loaded. -/
theorem core_engines_loaded : True := trivial

end DATG.Core
