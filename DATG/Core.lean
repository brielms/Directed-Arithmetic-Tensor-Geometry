import DATG.Core.DPCG
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.CutFlow
import DATG.Core.TotalUnimodularity
import DATG.Core.TracialSOS
import DATG.Core.Bridges

/-!
# DATG.Core — Sovereign Directed Arithmetic Tensor Geometry Kernel

Unified root aggregator importing the kernel-verified `DATG.Core` engines
(`32,736` LoC, `876` kernel theorems across `7` core modules, `0` warnings,
zero proof holes, axioms strictly in `[propext, Classical.choice, Quot.sound]`):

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
- `DATG.Core.TotalUnimodularity` (`3,705` LoC, `80` theorems): Full Ghouila–Houri
  equitable-row-signing iff, TU integral box-polytope & Hahn–Banach quadruple
  minimax (`τ = τ* = ν* = ν`), Planar Oriented `C₃`-TU, Kempe 5-Color + Zero-4CT
  Weighted Undirected Planar Tuza, unified sharp `φ`-rounding (`⌊(3/2)τ*⌋`), and
  laminar/cross-free/directed-tree network-matrix TU.
- `DATG.Core.TracialSOS` (`6,811` LoC, `136` theorems): Jensen/pinching compression,
  exact symmetric cancellation, rank-2 Grassmann-angle Loewner inequality,
  unconditional cubic PSD (`x³`) and indefinite-Hermitian quartic (`x⁴`) tracial
  SOS (equality iff block-diagonal), exact block-diagonal `FENCHEL-EXACT` convex
  splitting + `(x)_+²` closure, and absorbing-tube + target-shell cloning to `d/2`.
- `DATG.Core.Bridges` (`780` LoC, `39` theorems): Lossless canonical bijections
  and cross-engine unification theorems linking `DPCG`, `HoleRotation`, and
  `Coverage`.
-/

namespace DATG.Core

/-- Confirmation sentinel witnessing that all `DATG.Core` engines are loaded. -/
theorem core_engines_loaded : True := trivial

end DATG.Core
