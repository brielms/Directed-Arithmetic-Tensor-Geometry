# DATG Active Research & Formalization Roadmap

> **Live Baseline:** Sovereign multi-conjecture **Directed Arithmetic Tensor Geometry (`DATG`)** in Lean 4.35.0 + exact-rational zero-float Python (`studies/`) + 5 standalone `amsart` manuscripts (`papers/`) + Universal DATG Treatise (`treatise/datg.pdf`).
> For live per-module Lean counts and theorem manifests, see [`../README.md`](../README.md) and [`../DATG/CATALOG.md`](../DATG/CATALOG.md).
> For the frozen historical ledger of the legacy 69-module `LeanCH` corpus & Waves #1–#5 (through 2026-12-26), see [`./LEADS_LEDGER.md`](./LEADS_LEDGER.md).

---

## Core Architectural Principles

1. **Three-Layer Sovereign Separation:**
   - **Layer 1 (`DATG.Core`):** Maximum-generality Lean 4.35 engines + canonical `Bridges` (**strictly zero conjecture names, zero `DATG.Targets` imports, zero internal jargon**).
   - **Layer 2 (`papers/` & `treatise/`):** Standalone submission-ready `amsart` manuscripts + Universal Treatise (`0` TeX errors, `0` overfulls, honest Verification Audit tables synced to kernel counts).
   - **Layer 3 (`DATG.Targets.*` & `studies/`):** Six modular target pillars (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`) + pure-stdlib AST-verified zero-float Python verifiers.
2. **Strict Verification Standards:** `0` warnings under `-DwarningAsError=true`, `0` `sorry` / `admit` / `native_decide` / `unsafe` / custom axioms, full-library `Lean.collectAxioms` strictly inside `[propext, Classical.choice, Quot.sound]` (`bad = 0`), enforced in manual CI (`.github/workflows/datg-ci.yml`).
3. **No Zeno:** Prioritize structural closures, general Core engines, and exact equivalences over marginal epsilon-chiseling.

---

## Active Open-Problem Frontiers

### 1. All-$q$ Caccetta–Häggkvist Conjecture (`CH(q)`) — `DATG.Targets.CH`
- **Primary Live Route (`CH(3)`):** Stationary quadratic criterion $C = m^\top M m \le 1$, exact exponent-$1$ score identity Eq. (13) $\mathcal S_D(x)/\Lambda = 1 - C + \mathcal E$ ($\mathcal E \ge 0$), and remaining inequality Eq. (16) $C - 1 \le \mathcal E$ (in at least one orientation on the reduced class) on the second stationary chain $L = (I + 3A)\,\mathrm{diag}(x)$, where $C \le 1 \implies \mathcal S^{(\beta)} \ge 0\ (\forall \beta \in [0, 2]) \implies \mathrm{CH}(3)$.
  - Closed unconditionally: shortcut-free / undirected girth $> q$ (all $q \ge 2$; $\vec C_{q+1}$ rigidity $q \ge 3$), $K_4$-minor-free / partial 2-trees (all $q$), 3-vertex-connected underlying reduction (`CH(3)`), regular fibers over shortcut-free bases, all biregular 2-block `QFree(3)` digraphs (zero group structure), and all 2-orbit Abelian `QFree(3)` digraphs.
  - Open frontier: kill-test / prove $C \le 1$ (or Eq. (16) $C - 1 \le \mathcal E$ directly) on 3+-block high-shortcut digraphs and continuous $\mathrm{QFree}(3)$ digraphons; extend the stationary quadratic framework to general $q \ge 4$.
- **All-$q$ Quantitative Frontier:** Exact-rational Flag-SOS (`CERT_MIX_43` universal zero-gap `3qr ≤ 4|V|` for all $q \ge 2$; `CERT_CH3_M5` `69/200` at $q=3$; `CERT_MIX_128` `25qr ≤ 32|V|` for $q \ge 5800$), non-normal SVD closure ($\sigma_2 \le \frac12 d$), and signed-inverse / bordered-Schur minimal-failure anatomy.

### 2. Erdős–Székely Small Quasi-Kernels (`ES-QK`) — `DATG.Targets.ES`
- **Closed:** Quadruple Universal Strong-Prime Equivalence + all-$c \in (0, \frac12]$ prime extension; exact $\Delta^- \le 5 \Rightarrow q_2 \le \lfloor n/2\rfloor$; exact $\Delta^- \le d \in \{5,6,7,8\}, \Delta^-_{\mathrm{asym}} \le 5$ with no all-$5$ asymmetric cycle of length $\ell$ ($2\ell < d + 1$) $\Rightarrow q_2 \le \lfloor n/2\rfloor$; $\Delta^- \le 4 \Rightarrow v_{\mathrm{QK}} \le \frac{19}{30}$; $\Delta^- \le 2 \Rightarrow \gamma_{\mathrm{cov}} \ge \frac12$; universal $(d+7)q_2 \le (d+3)n$ & explicit $2^{-601} n / (d^{1/3}\ln(2d))$ savings; semicomplete multipartite, round, Kautz $K(d,k)$, Singer $\mathrm{Sin}(q)$; spectral regular $q_2 \le \frac{\sigma_2}{d+\sigma_2}n$; and `NL ⇒ ES-QK` lifts (partial 2-trees $\gamma_{\mathrm{cov}} \ge \frac23$, partial 4-trees $q_2 \le \frac47 n$, 3-colorable planar $q_2 \le \frac7{12}n$, no-bichromatic-$\vec C_4$ exact $q_2 \le \lfloor n/2\rfloor$).
- **Open frontier:** $\Delta^- \le 6$ exact $q_2 \le \lfloor n/2\rfloor$, weighted $\Delta^- \le 4 \Rightarrow v_{\mathrm{QK}} \le \frac12$, unrestricted planar / 4-colorable $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac12$, and universal linear $q_2 \le cn$ ($c < 1$).

### 3. Woodall's Dicut–Dijoin Packing Conjecture — `DATG.Targets.Woodall`
- **Closed:** Unconditional fractional Woodall & capacitated Lucchesi–Younger; weighted Edmonds polymatroid intersection + weight-splitting duality; all-$j$ crossing-base integer decomposition; `CutFlow` exact denominator gcd spectrum, dyadic/base-$b$ criterion, & `< max 1 |E|` basic-solution rounding; $k=2$; exact-ceiling $\lceil \tau/r\rceil$ circular flows; triangle-free planar $90^\circ$-CW dual Woodall $k=3$ & $3$-degenerate 3-FAS; exact $\le 2$ bridge-component $(1,2)$-peel Woodall $k=3$; Universal Rank-2 Gluing; Rank-$\le 4$ Removable-Basis Theorem & exact Woodall $k=3$ for global and 2-connected block-local $\min(\rho, \rho^{\mathrm{rev}}) \le 4$; Rank-5 tight-split reduction + graphic/cographic Theorem 4.1 + incidence-preserving $G_{012}\text{Map} \simeq G_{012}$.
- **Open frontier:** General unweighted Woodall $k = 3$ (especially planar $\tau_{\mathrm{fv}}(D^*) = 2$, Rank-$\ge 5$ non-split matroids, and $\min(\rho, \rho^{\mathrm{rev}}) \ge 5$).

### 4. Neumann-Lara Planar Dichromatic Conjecture — `DATG.Targets.NL`
- **Closed:** Hole-mobility $(2,2)$-directed-cactus rigidity; all oriented partial 4-trees $\vec\chi_f \le \frac73$ (211-state automaton breaking Borodin's $\frac52$ wall); all 3-colorable simple planar orientations $\vec\chi_f \le \frac{12}{5}$ ($\le 2$ without bichromatic $\vec C_4$); planar 3-apex $K_4$-minor-free $\frac{39}{16}$; $\mathrm{MAD} \le 5 \Rightarrow \frac{42}{17}$; $\nu_{\vec C_3} \le 3 \Rightarrow \frac{119}{48}$; exact planar $3$-tree supremum $\sup \vec\chi_f = 2$; and the Singer $2$-stable refutation.
- **Open frontier:** Global planar $\vec\chi_f < \frac52$ (without 3-colorability or treewidth bounds) and planar $\vec\chi \le 2$.

### 5. Tuza's Triangle Packing–Covering Conjecture — `DATG.Targets.Tuza`
- **Closed:** Unconditional planar oriented $\vec C_3$-TU & algebraic zero-4CT weighted planar undirected Tuza directly on arbitrary simple planar `CombMap`s (discharging `PlanarTriangleSystem` & `hPlanarPullback` via odd global mincut TU); sharp piecewise-linear $\phi$-rounding ($\lfloor \frac32 \tau^*\rfloor$); weighted private-arc Tuza $\frac32$; mult-$\le 2$ ($\frac32, \frac75$); **unconditional exact-2-regular Tuza $5\tau \le 7\nu$** (no bridgelessness/orientation hyp.); & **Pentagon Theorem $7\tau \le 10\nu + t$** ($C_5$-free $\Rightarrow 7\tau \le 10\nu$).
- **Open frontier:** General undirected $\tau_\triangle \le 2\nu_\triangle$ and general oriented $\tau_{\vec C_3} \le \frac32\nu_{\vec C_3}$.

### 6. Seymour's Second Neighborhood Theorem (`SNC`, Settled Benchmark) — `DATG.Targets.SNC`
- Complete `1,531`-line (`25` public theorems) zero-blowup formal proof of real-weighted, integer-weighted, and unweighted SNC directly specializing `DATG.Core.GaloisResidual`, plus universal small-order survival ($n \le 3$ unrestricted, $n = 4$ weakly connected, $n \le 4$ global $\Phi_1$-minimizers) and pure-kernel $4$--$5$--$6$ threshold & $\vec C_7 + (0,5)$ witnesses.
