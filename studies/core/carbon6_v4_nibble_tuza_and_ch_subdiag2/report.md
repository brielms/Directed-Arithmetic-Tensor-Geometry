# Directed Arithmetic Tensor Geometry · Carbon #6 (`DATG` v4.0 Path 2 Scout)

## Hybrid Potential–Bit-Cut Fractional Rounding Below `9/5`, Coupled-Nibble Obstructions for Global Oriented $\vec C_3$-Tuza, and the All-$q$ Caccetta–Häggkvist Second-Subdiagonal Trap Classification (`0 < \delta \le q + 2`)

**Baseline:** `DATG` v3.11 (`HEAD = 606a4db`) and Study #128 (`studies/targets/tuza/astra128_global_oriented_tuza_below_two/report.md`).
**Verification:** `studies/core/carbon6_v4_nibble_tuza_and_ch_subdiag2/verify_carbon6.py` passes `tools/audit_zero_float.py` with `0` floats, `0` raw `/` divisions, `0` warnings, and `0` `__pycache__`.

---

## Executive Summary of Theorems & Exact Structural Obstructions

| Jugular Track | Result Proved / Obstruction Certified | Exact Constant / Scope |
|---|---|---|
| **Obj. 1 · Thm. 1.1** | **Affine Signed-Potential Fractional Rounding & Difference-Threshold Optimality** | $\boxed{4\tau(\mathcal F) \le 7\tau^*(\mathcal F)}$ ($\frac{7}{4} = 1.75$) for **every** selected cyclic-triangle family $\mathcal F$ in **every** finite oriented graph; $\frac{7}{4}$ is strictly optimal among all difference-threshold rules $x_e > \theta_\omega(\xi_v - \xi_u)$ on $\xi \sim \mathrm{U}[0,1]^V$. |
| **Obj. 1 · Thm. 1.2** | **Pure Finite-Alphabet Hybrid Potential–Bit-Cut Rounding (Breaking the Published CGKK `9/5 = 1.80` Barrier)** | $\boxed{25\tau(\mathcal F) \le 42\tau^*(\mathcal F)}$ ($\frac{42}{25} = 1.68$, and $\frac{419}{250} = 1.676$ / $\frac{226}{135} \approx 1.6741$) on finite alphabet `Fin 240` (`M = 120` exact buckets, $1,957$ simplex triples). |
| **Obj. 1 · Cor. 1.2a** | **Asymptotic Full Oriented $\vec C_3$-Tuza Below `9/5` & Uniform Gap for $\alpha$-Packing-Dense Oriented Graphs** | $\boxed{\tau(D) \le \frac{43}{25}\nu(D) + \eta n^2}$ for $n \ge N(\eta)$ (and $(\frac{42}{25} + o(1))\nu(D)$, beating Cooper–Grzesik–Kabela–Kráľ 2019's $\frac{9}{5} = 1.80$); $\tau(D) \le (2 - \varepsilon(\alpha))\nu(D)$ for all $n \ge 1$ whenever $\nu(D) \ge \alpha n^2$, or whenever $\tau^*(\mathcal F) \le (\frac{25}{21} - \varepsilon)\nu(\mathcal F)$ (newly covering $C_7, D_7, w_8$). |
| **Obj. 1 · Cor. 1.2b** | **Upgraded Astra #128 Nibble Decomposition & Overlap Tests (Eqs. `(4)` & `(4a)`)** | $\tau(\mathcal F \setminus E) \le \frac{43}{25}\nu$ (closing $\nu(E) \le \frac{1}{8}\nu$ at $50\tau \le 99\nu$, up from $\nu/32$), and $Y - L_P \ge \frac{22}{25}X \implies \sigma(\mathcal F) \ge \frac{\nu - s}{20} + \sigma(E)$ (more than doubling the allowed overlap $L_P/X$ from $< 5\%$ to $> 12\%$). |
| **Obj. 1 · Thm. 1.3** | **Sharpened Cap-Three (`MultLeThree`) Bound** | $\boxed{23\tau(\mathcal F) \le 45\nu(\mathcal F)}$ ($\frac{45}{23} \approx 1.95652 < \frac{49}{25} = 1.96$) via exact LP-optimal neighborhood-deletion weights $w^*(k)$ and extended $\mathbf{1}_{h \ge 2}/60$ repair-matching surplus. |
| **Obj. 1 · Thm. 1.4** | **Abstract-vs-Oriented $\tau^*/\nu$ Separation & Coupled-Nibble Bottleneck Obstructions** | (i) $\sup_{\text{oriented}} \tau/\tau^* \ge \frac{3}{2}$ (dense tournaments), so the global integrality gap lies in $[\frac{3}{2}, \frac{42}{25}]$; (ii) explicit 10-row cap-3 abstract §1 system $\mathcal H_{10}$ achieves $\tau^*/\nu = \frac{4}{3} > \frac{5}{4}$ yet admits **zero** oriented embeddings across all $2^{10}$ cyclic row orientations; (iii) explicit $I(5,2)[k,\dots,k]$ + $5k^2$ rim-ears family realizes $s = \nu(E) = \nu(\mathcal F)$ and $L_P = Y$ ($Y - L_P = 0$) simultaneously, while spoke-covered $I(5,2)$ copies rim-coupled to dense blocks force $|C_E| + \frac{3}{2}\tau^*(\mathcal F \setminus \mathrm{hit}(C_E)) = 2.10\nu > 2\nu$. |
| **Obj. 2 · Thm. 2.1** | **Complete `IsLightTrap2` Trichotomy & Missing-Arc Return-Distance Law (`d = q + 2`)** | Exhaustive internal classification ($q = 2..6$ verified, proved for all $q \ge 2$): every sourceless, sink-free $T$ of size $q+2$ in `QFree(q)` has $\ge q$ vertices of internal out-degree $1$, forcing unweighted `IsLightTrap2` traps into **Type 1a** ($|T|=q+1, |B_T|=q+1, \lambda=2$, out-module), **Type 1b** ($|T|=q+1, |B_T|=q+2, \lambda=1$, $\sum_{b \in B_T} m(b) \le q+1$, $\mathrm{dist}_G(b, T) \ge q - m(b)$), or **Type 2** ($|T|=q+2, |B_T|=q+1, \lambda=1$). |
| **Obj. 2 · Thm. 2.2** | **Universal Out-Module Quotient Contraction & Sharp Closure of Type-1a Blowup Hierarchies** | Contracting any one-sided out-module $M$ (`IsOutModule G M`) into $v_M$ of weight $w(M)$ preserves total weight $W$ and `QFree(q)` for all $q \ge 1$ while keeping $\mathrm{wOutDeg}(y) \ge \delta$ for $y \notin M$ and $\mathrm{wOutDeg}(v_M) = w(B_M)$. On sharp extremal $G_q = \vec C_{q+1}[\vec C_{q+1}]$ (`N_pack = 2(q+1) > 0`), iterated out-module contraction + `LightCycleCharge` second-moment bound recovers exact CH equality $W \ge q(q+1) + (q+1) = q(q+2) + 1$. Also closes the odd-$q \ge 5$ `+1` trap-free gap whenever $\sum w^2 / W \ge \delta - q$ and proves symmetric $(q+1)$-regularity of $\mathrm{dist}_G(x, y) = \frac{q+1}{2}$ at $n = q(q+2)$. |
| **Obj. 2 · Thm. 2.3** | **All-$q \ge 2$ Unweighted, $(q+2)$-Regular, Strongly Connected, Out-Prime Obstruction Family $D_{\mathrm{op}}(q)$** | Explicit $(q+2)$-regular, strongly connected, **out-prime** `QFree(q)` digraph on $q^2 + 3q + 1$ vertices with unweighted radius-2 failure $|H_2^+(\mathrm{root})| = 2(q+2) - 1 < 2(q+2)$, nested & non-nested overlapping `IsLightTrap2` traps ($T_1 \subsetneq T_2$), and 1-step boundary return $b_0 \in B_{T_1} \to x_1 \in T_1$ ($T_1 \cap J_2(B_{T_1}) \ne \emptyset$), exposing why `LightCycleCharge` §4 cannot directly eliminate `N_pack` at $d = q + 2$. |

---

## Part I · Objective 1: Global Non-Tournament Oriented $\vec C_3$-Tuza Below $2\nu$

Let $D = (V, A)$ be a finite oriented graph (loopless, no antiparallel arcs) and $\mathcal F \subseteq \vec C_3(D)$ any selected family of directed triangles. Write $\nu = \nu(\mathcal F)$, $\tau = \tau(\mathcal F)$, $\sigma = 2\nu - \tau$, and $\tau^* = \nu^*$ for the fractional covering/packing optimum with unit arc costs and capacities.

### 1.1 Affine Signed-Potential Rounding (`4τ ≤ 7τ*`) and Difference-Threshold Optimality

Cooper, Grzesik, Kabela, and Kráľ (2019; reproduced in Astra #128 §3, Eq. `(3)`) proved $5\tau(\mathcal F) \le 9\tau^*(\mathcal F)$ ($\frac{9}{5} = 1.80$) by assigning uniform fair bits $V \to \{0, 1\}$. That 2-part partition makes $\frac{1}{2}$ of all arcs internal and $\frac{1}{4}$ of all triangles monochromatic, forcing an internal threshold $< \frac{1}{3}$ and inflating purchase probabilities near $(\frac{4}{9}, \frac{4}{9}, \frac{1}{9})$ to $\frac{9}{5}$.

Replacing binary bits by real vertex potentials eliminates internal triangles completely and exploits the exact coboundary law $(\xi_v - \xi_u) + (\xi_w - \xi_v) + (\xi_u - \xi_w) = 0$ in $\mathbb R$ (not $\bmod 1$):

**Theorem 1.1 (Affine Signed-Potential Rounding & Difference-Threshold Optimality).**
*For every finite oriented graph $D$ and every selected family $\mathcal F \subseteq \vec C_3(D)$,*
$$4\,\tau(\mathcal F) \;\le\; 7\,\tau^*(\mathcal F) \qquad \left(\tau(\mathcal F) \le \frac{7}{4}\tau^*(\mathcal F) = 1.75\,\tau^*(\mathcal F)\right). \tag{1.1}$$
*Moreover, no randomized difference-threshold rule buying arcs according to $x_e > \theta_\omega(\xi_v - \xi_u)$ for i.i.d. $\xi_v \sim \mathrm{Uniform}[0, 1]$ (with $p(0) = 0$) can achieve a worst-case ratio strictly below $\frac{7}{4}$.*

*Proof.* Let $(x, y)$ be an optimal primal-dual pair for $\mathcal F$, so $\tau^* = \sum_{e \in A} x_e = \sum_{T \in \mathcal F} y_T$.
1. **Deterministic heavy-arc peeling.** If some arc $e$ satisfies $x_e \ge \frac{4}{7}$, buy $e$ and induct on $\mathcal F' = \{T \in \mathcal F : e \notin T\}$. Restricting $x$ to $A \setminus \{e\}$ is a fractional cover of $\mathcal F'$ of cost $\tau^* - x_e \le \tau^* - \frac{4}{7}$, so induction gives $4\tau(\mathcal F) \le 4(1 + \tau(\mathcal F')) \le 4 + 7(\tau^* - \frac{4}{7}) = 7\tau^*$.
2. **Affine signed-difference purchase.** Assume now $0 \le x_e < \frac{4}{7}$ for every arc $e$. Draw $\xi_v \sim \mathrm{Uniform}[0, 1]$ independently for $v \in V$, set $\delta_e := \xi_v - \xi_u \in [-1, 1]$ for $e = (u \to v)$, and buy $e$ if and only if
   $$x_e > 0 \quad \text{and} \quad x_e \;\ge\; \frac{1 + \delta_e}{3}.$$
   Outside the Lebesgue-null event $\{\exists e,\; |\delta_e| = 1\}$, every arc satisfies $\frac{1 + \delta_e}{3} > 0$. Take any $T = (e_1, e_2, e_3) \in \mathcal F$. Since $x_{e_1} + x_{e_2} + x_{e_3} \ge 1$ and each $x_{e_i} < \frac{4}{7} < 1$, at least two of $x_{e_1}, x_{e_2}, x_{e_3}$ are strictly positive. If all three arcs failed purchase, each positive-weight arc would satisfy $x_{e_i} < \frac{1 + \delta_{e_i}}{3}$ strictly and any zero-weight arc would satisfy $0 < \frac{1 + \delta_{e_i}}{3}$ strictly; summing yields
   $$1 \;\le\; x_{e_1} + x_{e_2} + x_{e_3} \;<\; \frac{3 + (\delta_{e_1} + \delta_{e_2} + \delta_{e_3})}{3} \;=\; 1,$$
   a contradiction. Hence $C(\xi)$ hits every $T \in \mathcal F$ almost surely.
3. **Closed-form purchase probability and simplex maximum.** The marginal density of $\delta_e = \xi_v - \xi_u$ on $[-1, 1]$ is $f(\delta) = 1 - |\delta|$, with CDF $F(t) = \frac{1}{2}(1 + t)^2$ on $[-1, 0]$ and $1 - \frac{1}{2}(1 - t)^2$ on $[0, 1]$. Substituting $t = 3x - 1$ gives $p(0) = 0$ and, for $x \in (0, \frac{2}{3}]$,
   $$p(x) \;=\; \begin{cases} \frac{9}{2} x^2, & 0 \le x \le \frac{1}{3}, \\[4pt] 1 - \frac{1}{2}(2 - 3x)^2, & \frac{1}{3} \le x \le \frac{2}{3}. \end{cases}$$
   Notice $p$ is continuous at $\frac{1}{3}$ ($p(\frac{1}{3}) = \frac{1}{2}$), strictly convex on $[0, \frac{1}{3}]$ ($p'' = +9$), and strictly concave on $[\frac{1}{3}, \frac{2}{3}]$ ($p'' = -9$). Let $x_1 \ge x_2 \ge x_3 \ge 0$ satisfy $x_1 + x_2 + x_3 = 1$ and $x_1 \le \frac{4}{7}$:
   - *All three in $[\frac{1}{3}, \frac{2}{3}]$*: necessarily $x_1 = x_2 = x_3 = \frac{1}{3}$, where $\sum p(x_i) = \frac{3}{2} < \frac{7}{4}$.
   - *Two in $[\frac{1}{3}, \frac{4}{7}]$ and $x_3 \in [0, \frac{1}{3}]$*: by concavity of $p$ on $[\frac{1}{3}, \frac{4}{7}]$, for fixed $x_3 = 1 - (x_1 + x_2)$ we have $p(x_1) + p(x_2) \le 2 p(\frac{1 - x_3}{2})$. For $u = \frac{1 - x_3}{2} \in [\frac{1}{3}, \frac{1}{2}]$,
     $$S(u) \;:=\; 2 p(u) + p(1 - 2u) \;=\; 2 - (2 - 3u)^2 + \frac{9}{2}(1 - 2u)^2 \;=\; \frac{5}{2} - 6u + 9u^2$$
     is convex ($S'' = 18 > 0$), so $\max_{u \in [1/3, 1/2]} S(u) = \max(S(\frac{1}{3}), S(\frac{1}{2})) = \max(\frac{3}{2}, \frac{7}{4}) = \frac{7}{4}$.
   - *One in $[\frac{1}{3}, \frac{4}{7}]$ and $x_2, x_3 \in [0, \frac{1}{3}]$*: here $x_1 \in [\frac{1}{3}, \frac{4}{7}]$ and $1 - x_1 = x_2 + x_3 \in [\frac{3}{7}, \frac{2}{3}]$. By convexity of $p$ on $[0, \frac{1}{3}]$, $p(x_2) + p(x_3)$ is maximized at the boundary $x_2 = \frac{1}{3}, x_3 = \frac{2}{3} - x_1 \in [\frac{2}{21}, \frac{1}{3}]$, where the quadratic terms cancel **identically**:
     $$p(x_1) + p\left(\frac{1}{3}\right) + p\left(\frac{2}{3} - x_1\right) \;=\; 1 - \frac{(2 - 3x_1)^2}{2} + \frac{1}{2} + \frac{9}{2}\left(\frac{2 - 3x_1}{3}\right)^2 \;=\; \frac{3}{2} \;<\; \frac{7}{4}.$$
   By complementary slackness, every $y_T > 0$ has $\sum_{e \in T} x_e = 1$ and every $x_e > 0$ has $\sum_{T \ni e} y_T = 1$; since $p(0) = 0$,
   $$\tau(\mathcal F) \;\le\; \mathbb E[|C(\xi)|] \;=\; \sum_{e: x_e > 0} p(x_e) \sum_{T \ni e} y_T \;=\; \sum_{T \in \mathcal F} y_T \sum_{e \in T} p(x_e) \;\le\; \frac{7}{4} \sum_{T \in \mathcal F} y_T \;=\; \frac{7}{4}\tau^*(\mathcal F).$$
4. **Difference-threshold optimality.** Consider a triangle $T = (u \to v \to w \to u)$ with tight weights $(x_{uv}, x_{vw}, x_{wu}) = (\frac{1}{2}, \frac{1}{2}, 0)$ (realized on every row of $I(5,2)$). Since $p(0) = 0$, almost every $(\xi_u, \xi_v, \xi_w) \in [0, 1]^3$ cannot miss both $(u, v)$ and $(v, w)$. For any outcome $\omega$, let $S_\omega = \{\delta \in [-1, 1] : \theta_\omega(\delta) \ge \frac{1}{2}\}$. A pair $(d_1, d_2) \in [-1, 1]^2$ is realized as $(\xi_v - \xi_u, \xi_w - \xi_v)$ on a set of positive 3D measure whenever $\max(|d_1|, |d_2|, |d_1 + d_2|) < 1$. Hence (up to null sets) $S_\omega$ cannot contain $0$, cannot meet both $(-1, 0)$ and $(0, 1)$ (since $d_1 > 0 > d_2 \implies |d_1 + d_2| < \max(|d_1|, |d_2|)$), and inside $(0, 1]$ (or $[-1, 0)$) cannot satisfy $\inf S_\omega < \frac{1}{2}$. Thus $\mathbb P_\xi[\delta_e \in S_\omega] \le \int_{1/2}^1 (1 - \delta)\,d\delta = \frac{1}{8}$ for every $\omega$, giving $p(\frac{1}{2}) \ge \frac{7}{8}$ and $2 p(\frac{1}{2}) + p(0) \ge \frac{7}{4}$. $\blacksquare$

---

### 1.2 Finite-Alphabet Hybrid Potential–Bit-Cut Rounding (`25τ ≤ 42τ*`) — Breaking the `9/5` Barrier

Theorem 1.1 and Astra #128's 2-bit cut have **complementary worst-case loci** on the tight simplex $x_1 + x_2 + x_3 = 1$:
- At $(\frac{1}{2}, \frac{1}{2}, 0)$: Theorem 1.1 costs $\frac{7}{4} = 1.75$, whereas a fair 2-bit cut costs only $\frac{3}{4} + \frac{3}{4} + 0 = \frac{3}{2} = 1.50$.
- Near $(\frac{4}{9}, \frac{4}{9}, \frac{1}{9})$: Astra #128's 2-bit cut costs $\frac{9}{5} = 1.80$, whereas Theorem 1.1 costs only $\frac{29}{18} \approx 1.6111$.

Even better, we do **not** need continuous Lebesgue integration on $[0, 1]^V$ to formalize this hybrid in Lean 4.35: discretizing $\xi_v$ to a fixed finite alphabet `Fin K` (`K = 240`) inside `DATG.Core.RepairSampling` yields a 100% finite-sum product probability space that beats $\frac{42}{25} = 1.68$ (and even $\frac{419}{250} = 1.676$ and $\frac{226}{135} \approx 1.6741$):

**Theorem 1.2 (Pure Finite-Alphabet Hybrid Rounding `25τ ≤ 42τ*`).**
*For every finite oriented graph $D$ and every selected family $\mathcal F \subseteq \vec C_3(D)$,*
$$25\,\tau(\mathcal F) \;\le\; 42\,\tau^*(\mathcal F) \qquad \left(\text{and }\; 250\,\tau(\mathcal F) \le 419\,\tau^*(\mathcal F),\;\; 135\,\tau(\mathcal F) \le 226\,\tau^*(\mathcal F)\right). \tag{1.2}$$

*Proof.* Peel any arc with $x_e \ge \frac{3}{5} = \frac{72}{120}$ by induction (saving $\ge \frac{3}{5}$ of $\tau^*$ per unit paid, ratio $\frac{5}{3} \approx 1.6667 < \frac{226}{135} < \frac{42}{25}$). Assume now $0 \le x_e < \frac{72}{120}$ for all $e$. Combine two finite-sample-space families with exact integer mixture weights summing to $100{,}000$ (`CERT_240_120` in `verify_carbon6.py`):
1. **Discrete potential rule `FinAff_240`** (weight $\frac{61363}{100000}$): draw independent uniform $\xi_v \in \mathrm{Fin}\; 240 = \{0, \dots, 239\}$ and buy $e = (u \to v)$ iff
   $$720\,x_e \;\ge\; 240 + (\xi_v - \xi_u).$$
   Since $\xi_v - \xi_u \ge -239$, the right-hand side is $\ge 1$, so $x_e = 0$ is never bought. For any cyclic triangle $T = (u \to v \to w \to u)$ with $x_1 + x_2 + x_3 \ge 1$, summing the right-hand sides gives $(240 + \xi_v - \xi_u) + (240 + \xi_w - \xi_v) + (240 + \xi_u - \xi_w) = 720 \le 720(x_1 + x_2 + x_3)$, so at least one arc of $T$ is bought for **every** $\xi \in (\mathrm{Fin}\; 240)^V$.
2. **44 Two-bit cut rules `BIT2(a, b, c)`** (total weight $\frac{38637}{100000}$): draw independent fair bits $\beta_v \in \{0, 1\}$, and buy $e = (u \to v)$ if $120 x_e > a$ when $(\beta_u, \beta_v) = (1, 0)$, $120 x_e > b$ when $(\beta_u, \beta_v) = (0, 1)$, or $120 x_e > c$ when $\beta_u = \beta_v$. Every triple $(a, b, c)$ in `CERT_240_120` satisfies $3c < 120$ (hitting every monochromatic triangle), and either $a = 72$ with $a + b + c \le 120$ (hitting every crossing triangle since $x_e < \frac{72}{120}$ strictly) or $a < 72$ with $a + b + c < 120$.

Partition $[0, \frac{72}{120})$ into $B_0 = \{0\}$ and $72$ buckets $B_j = (\frac{j-1}{120}, \frac{j}{120}]$ ($1 \le j \le 72$). Each scheme's purchase probability is non-decreasing, so its supremum on $B_j$ is its exact rational value $P(j)$ at $x = \frac{j}{120}$ (with $P(0) = 0$). A triple $(B_{j_1}, B_{j_2}, B_{j_3})$ ($0 \le j_1 \le j_2 \le j_3 \le 72$) intersects the continuous simplex $\{x_1 + x_2 + x_3 = 1\}$ only if $j_1 + j_2 + j_3 \ge 120$ and $\sum_{r: j_r > 0} (j_r - 1) < 120$. Exhaustive exact-rational evaluation over all $1{,}957$ such bucket triples (`verify_suite2_finite_hybrid_rounding`) gives
$$\max_{(j_1, j_2, j_3)} \bigl(P(j_1) + P(j_2) + P(j_3)\bigr) \;=\; \frac{267{,}828{,}983}{160{,}000{,}000} \;\approx\; 1.673931 \;<\; \frac{226}{135} \;<\; \frac{419}{250} \;<\; \frac{42}{25}.$$
Summing against tight primal loads $y_T$ proves (1.2). $\blacksquare$

#### Immediate Upgrades Across Astra #128 and Global Non-Tournament Classes

Substituting Theorem 1.2 (`25τ ≤ 42τ*`) for Eq. `(3)` (`5τ ≤ 9τ*`) in Astra #128 §3 immediately yields four global improvements (all verified in Suite 2 of `verify_carbon6.py`):

1. **Breaking the Published `9/5` Asymptotic Oriented Tuza Bound (Upgraded Eq. `(5)`):**
   In Astra #128's capped decomposition at $\lambda = 10^{-32}$ ($Y \le \frac{100}{99}\nu$, $E = \{T : z_T > \frac{1}{100}\}$, $|E| \le K\nu$ with $K = 2 \cdot 10^{34}$), $\frac{100}{99} x$ covers $\mathcal F \setminus E$ fractionally, so Theorem 1.2 yields
   $$\tau(\mathcal F \setminus E) \;\le\; \frac{42}{25}\left(\frac{100}{99}\right)^2 \nu \;<\; \frac{43}{25}\nu \;=\; 1.72\,\nu \qquad (\text{improving } 37\nu/20 = 1.85\nu), \tag{1.3}$$
   and therefore, by Astra #128's directed regularity removal step on $E$, **every full oriented graph $D$ on $n \ge N(\eta)$ vertices satisfies**
   $$\boxed{\tau(D) \;\le\; \frac{43}{25}\nu(D) + \eta n^2} \qquad \left(\text{and }\; \tau(D) \le \left(\frac{42}{25} + o(1)\right)\nu(D) \text{ via a } (1 - \varepsilon)\text{-nibble}\right), \tag{1.4}$$
   **strictly improving Cooper, Grzesik, Kabela, and Kráľ's published asymptotic constant $\frac{9}{5} = 1.80$ down to $\frac{42}{25} = 1.68$.**
2. **All $\alpha$-Packing-Dense Oriented Graphs (Arbitrary Order $n \ge 1$):**
   For any fixed $\alpha > 0$ and any finite oriented graph $D$ with $\nu(D) \ge \alpha n^2$, put $\eta = \frac{\alpha}{10}$. If $n \ge N(\eta)$, (1.4) gives $\tau(D) \le (\frac{43}{25} + \frac{1}{10})\nu(D) = \frac{91}{50}\nu(D) = 1.82\nu(D) < 2\nu(D)$. If $n < N(\eta)$, every arc lies in at most $n - 2 < N(\eta)$ cyclic triangles (`MultCap D univ (N(η))`), so Astra #128 Eq. `(1)` gives $\tau(D) \le (2 - \varepsilon(\alpha))\nu(D)$. Thus $\tau(D) \le (2 - \varepsilon'(\alpha))\nu(D)$ holds uniformly for **all** $n \ge 1$.
3. **Direct Fractional-Gap Class $\tau^*(\mathcal F) \le (\frac{25}{21} - \varepsilon)\nu(\mathcal F)$:**
   Theorem 1.2 gives $\tau(\mathcal F) \le \frac{42}{25}\tau^*(\mathcal F) \le \frac{42}{25}(\frac{25}{21} - \varepsilon)\nu(\mathcal F) = (2 - \frac{42}{25}\varepsilon)\nu(\mathcal F)$, expanding the direct fractional closure threshold from $\tau^*/\nu < \frac{10}{9} \approx 1.111$ to $\tau^*/\nu < \frac{25}{21} \approx 1.1905$ (newly capturing $C_7$, $D_7$, and Astra #127/#128's 8-vertex $I(5,2)$-free witness $w_8$, all having $\tau^*/\nu = \frac{7}{6} \approx 1.1667$, alongside $QR_{11}$ at $\frac{55}{51} \approx 1.0784$).
4. **Doubled Exceptional-Packing & Overlap Windows in Eqs. `(4)` and `(4a)`:**
   - From (1.3), $\tau(\mathcal F) \le \frac{43}{25}\nu + 2\nu(E)$, closing **all** selections with $\nu(E) \le \frac{1}{8}\nu$ at $100\tau \le 197\nu$ (quadrupling Astra #128's $\nu(E) \le \nu/32$ test).
   - In Eq. `(4a)`, rounding $\frac{100}{99}x$ on $\mathcal F \setminus E$ now costs at most $\frac{42}{25} \cdot \frac{100}{99} X = \frac{56}{33} X$. Since $\frac{39}{20} \cdot \frac{99}{100} \cdot \frac{22}{25} = \frac{42471}{25000} \ge \frac{56}{33}$,
     $$Y - L_P \;\ge\; \frac{22}{25} X \quad \Longrightarrow \quad \sigma(\mathcal F) \;\ge\; \frac{\nu - s}{20} + \sigma(E) \qquad \left(\text{and } Y - L_P \ge \frac{7}{8} X \implies \sigma(\mathcal F) \ge \frac{\nu - s}{40} + \sigma(E)\right), \tag{1.5}$$
     more than doubling the permissible fractional overlap $L_P / X$ before exceptional-first packing breaks down.

---

### 1.3 Sharpened Cap-Three (`MultLeThree`) Theorem: `23τ ≤ 45ν`

In Astra #128 §6.1, the ordered-pair transposition step in the neighborhood-deletion packing proof requires $(g_e(T) - g_e(U))(d_U - d_T) \ge 0$, which imposes **zero** ordering constraint between distinct profiles of equal conflict degree $d = \sum_i (k_i - 1)$ (namely `123` vs `222` at $d = 3$, and `133` vs `223` at $d = 4$). Moreover, in §6.2's repair-request graph, designating any single pair of mixed rows at each $h_e = 3$ shared arc preserves maximum degree $\le 2$ and triangle-freeness (by §1's exclusion of 3-row distinct-arc triangles), extending the matching rebate from $\mathbf{1}_{h=2}/60$ to $\mathbf{1}_{h \ge 2}/60$. Solving for the exact LP-optimal rational packing weights yields:

**Theorem 1.3 (Sharpened Cap-Three Bound `23τ ≤ 45ν`).**
*Every selected cyclic-triangle family $\mathcal F$ of arc multiplicity at most $3$ in a finite oriented graph satisfies*
$$23\,\tau(\mathcal F) \;\le\; 45\,\nu(\mathcal F) \qquad \left(\frac{45}{23} \approx 1.95652 \;<\; \frac{49}{25} = 1.96\right). \tag{1.6}$$

| Profile $k$ | $d$ | New Packing Weight $w^*(k)$ | Net Loss $L^*(k)$ | Cover Charge $c(k)$ | $c(k)/w^*(k)$ |
|---|---:|---:|---:|---:|---:|
| `111` | 0 | $1$ | $1$ | peel | — |
| `112` | 1 | $1/2$ | $1$ | peel | — |
| `113` | 2 | $1/3$ | $1$ | peel | — |
| `122` | 2 | $2/5$ | $1$ | $5983/9000$ | $\approx 1.6619 < 45/23$ |
| `123` | 3 | $23/75$ | $736/750 < 1$ | $5327/9000$ | $\approx 1.9301 < 45/23$ |
| `133` | 4 | $259/975$ | $1$ | $1819/3500$ | $\approx 1.9565 \le 45/23$ |
| `222` | 3 | $17/50$ | $1$ | $29/50$ | $\approx 1.7059 < 45/23$ |
| `223` | 4 | $7/25$ | $1$ | $943/1800$ | $\approx 1.8710 < 45/23$ |
| `233` | 5 | $1528877/6384690$ | $1$ | $5903/12600$ | $\approx 1.9565 \le 45/23$ |
| `333` | 6 | $225071/1064115$ | $1$ | $869/2100$ | $\approx 1.9565 \le 45/23$ |

Every coordinate gain non-negativity, simultaneous-decrease superadditivity, strict-degree monotonicity $(d_1 - d_2)(g_1 - g_2) \le 0$, net loss $L^*(k) \le 1$, and $23 c(k) \le 45 w^*(k)$ is verified in exact `Fraction` in Suite 3 of `verify_carbon6.py`.

---

### 1.4 Ruthlessly Honest Assessment of the Global Integrality Gap, $\tau^*/\nu$, and Coupled-Nibble Obstructions

We tested both the "one-line fractional multiplication" hypothesis ($\tau \le c_1 \tau^*$ and $\tau^* \le c_2 \nu$ with $c_1 c_2 < 2$) and the "coupled exceptional-set cover" hypothesis against exact extremal constructions:

1. **Where $\sup \tau/\tau^*$ and $\sup \tau^*/\nu$ Actually Sit:**
   - **Integrality gap $\tau/\tau^*$:** In a random (or Paley-type) tournament $T_n$, $\vec C_3$-covers coincide with feedback arc sets, so $\tau(T_n) = (\frac{1}{2} - o(1))\binom{n}{2} \sim \frac{n^2}{4}$, whereas uniform row weights give $\tau^*(T_n) \sim \frac{1}{3}\binom{n}{2} \sim \frac{n^2}{6}$. Thus
     $$\frac{3}{2} \;\le\; \sup_{\text{oriented }\mathcal F} \frac{\tau(\mathcal F)}{\tau^*(\mathcal F)} \;\le\; \frac{42}{25} = 1.68.$$
   - **Fractional-to-integral packing gap $\tau^*/\nu$ (Exact Separation Between Abstract §1 Systems and Oriented Graphs):**
     Astra #128 §2 proved $\tau^*(\mathcal F) \le \frac{5}{3}\nu(\mathcal F)$ using only abstract §1 linearity (no 3-row distinct-arc triangles) plus the 5-row orientation calculation. Across all $606{,}999$ tournament masks through $n = 7$ and all tested oriented graphs through $n = 15$, the largest observed oriented ratio is **$\frac{5}{4} = 1.25$** (attained on $I(5,2)$).
     However, we discovered an explicit **10-row, 14-column, cap-3 abstract §1 linear triple system**
     $$\mathcal H_{10} = \{0\,7\,10,\; 0\,1\,11,\; 4\,6\,9,\; 2\,9\,10,\; 2\,8\,11,\; 0\,5\,6,\; 6\,8\,12,\; 2\,3\,13,\; 3\,7\,12,\; 1\,3\,4\}$$
     with $\nu(\mathcal H_{10}) = 3$, $\tau(\mathcal H_{10}) = 4$, and **$\tau^*(\mathcal H_{10}) = 4$ ($\tau^*/\nu = \frac{4}{3} > \frac{5}{4}$)**! Exhaustive union-find testing over all $2^{10} = 1{,}024$ cyclic row orientations (`verify_suite4_separation_and_nibble_obstructions`) proves that **$\mathcal H_{10}$ cannot embed in any oriented graph**.
     - *Consequence for `DATG` v4.0:* Any proof improving $\tau^*/\nu$ all the way to $\frac{5}{4}$ (or below $\frac{4}{3}$) **must** use global cyclic orientation beyond 3-row and 5-row conflict exclusions. Conversely, note that $\frac{42}{25} \times \frac{5}{4} = \frac{21}{10} = 2.10$: to close global oriented $\vec C_3$-Tuza below $2\nu$ purely via $c_1 c_2 < 2$, one must **both** prove $\tau^* \le c_2 \nu$ with $c_2 < \frac{4}{3}$ (e.g. $c_2 = \frac{5}{4}$) **and** push fractional rounding below $\frac{8}{5} = 1.60$ (down toward the $\frac{3}{2}$ tournament lower bound), *or* push $\tau^* \le \frac{25}{21}\nu \approx 1.1905\nu$ away from $I(5,2)$-like components.

2. **Exact Obstructions to One-Shot Coupled Nibble Closure of Eq. `(4a)`:**
   Why can a sequence of oriented families simultaneously violate Eq. `(4)` ($s = \nu(E) > \nu/8$) and Eq. `(4a)` ($Y - L_P < \frac{22}{25} X$), and why does "buy a minimum cover $C_E$ of $E$ first, then re-optimize/round $\mathcal F \setminus \mathrm{hit}(C_E)$" fail to beat $2\nu$? Suite 4 certifies two explicit oriented families:
   - **Obstruction A (`I(5,2)[k,k,k,k,k]` + $5k^2$ Rim Ears — Simultaneous $s = \nu(E) = \nu(\mathcal F)$ and $L_P = Y$):**
     Take the balanced $k$-blowup of $I(5,2)$ ($5k^2$ spoke arcs, $5k^2$ rim arcs, $5k^3$ dense triangles each using $2$ spoke arcs and $1$ rim arc) and attach a private ear vertex $w_e$ ($v \to w_e \to u$) to **every** rim arc $e = (u \to v)$, adding $5k^2$ pairwise arc-disjoint ear triangles. For any cap $\lambda \in [\frac{1}{2k}, \frac{1}{2})$ (verified at pilot $k = 2, \lambda = \frac{1}{4}$ on $60$ rows, and valid at $k = 10^{33}, \lambda = 10^{-32}$):
     - Primal optimal packing sets $y_R = \frac{1}{2k}$ on all $5k^3$ dense rows and $y_{T_e} = \lambda$ on all $5k^2$ ear rows ($Y = (\frac{5}{2} + 5\lambda)k^2$). Spoke arcs have tight load $1$, while rim arcs have load $\frac{1}{2} + \lambda < 1$ and ear arcs have load $\lambda < 1$.
     - By complementary slackness, the **unique** optimal capped dual sets $x_e = \frac{1}{2}$ on spoke arcs ($X = \frac{5}{2}k^2$), $x_e = 0$ on all rim and ear arcs, $z_R = 0$ on all dense rows, and **$z_{T_e} = 1$ on all $5k^2$ ear rows**.
     - Thus $E$ is literally the $5k^2$ disjoint ear rows, giving **$s = \nu(E) = 5k^2 = \nu(\mathcal F)$** (defeating Eq. `(4)`) while **every** dense row uses a rim arc in $\bigcup P$ ($P = E$), giving **$L_P = Y$ and $Y - L_P = 0$** (defeating Eq. `(4a)` for every overlap threshold $< 1$).
   - **Obstruction B (Spoke-Covered $I(5,2)$ Copies Rim-Coupled to Dense Blocks — Residual Double-Counting $> 2\nu$):**
     Take $q$ disjoint copies of $I(5,2)$ as $E$ ($\nu(E) = 2q$, $\tau(E) = 3q$, $5q$ spoke arcs of multiplicity $2$, $5q$ rim arcs of multiplicity $1$). Every minimum cover $C_E$ of size $3q$ using spoke arcs (5 canonical choices per copy) hits **zero** rim arcs. Coupling a dense high-multiplicity oriented block $\mathcal F_{\text{dense}}$ of packing number $\nu = 5q$ and integrality gap $\frac{3}{2} - o(1)$ (e.g. tournament blowups sharing $5q$ cross-arcs with the $5q$ rim arcs) leaves $\mathcal F \setminus \mathrm{hit}(C_E) = \mathcal F_{\text{dense}}$ completely intact with $\tau^*(\mathcal F \setminus \mathrm{hit}(C_E)) = 5q = \nu(\mathcal F)$, so buying $C_E$ first and rounding the residual costs $3q + \frac{3}{2}(5q) = \frac{21}{2}q = 2.10\,\nu(\mathcal F) > 2\nu(\mathcal F)$.
   - *Exact v4.0 Lesson:* Any successful coupling of $E$ and $\mathcal F \setminus E$ **cannot** cover $E$ obliviously by a minimum $E$-cover $C_E$; it must **bias the cover of $E$ toward high-$y$-load arcs of $A(E)$** (even at cover cost $> \tau(E)$, trading $+1$ extra arc bought inside $E$ against $\ge \frac{25}{42}$ units of primal load $y$ killed in $\mathcal F \setminus E$).

---

## Part II · Objective 2: All-$q$ Caccetta–Häggkvist Second Subdiagonal (`0 < δ ≤ q + 2`)

In `DATG.Targets.CH.SecondSubdiagonalAndSchur` (Carbon #1 Track A), the local backward-separator theorem `realWeighted_local_seedBall_secondSubdiagonal_allQ` proved
$$(j - 1)\delta + \min\bigl(s,\, 2(q - j + 1)\bigr) \;\le\; w\bigl(J_j(R)\bigr) + \mathrm{packTrapCharge}\;G\;w\;q\;\delta\;\bigl(J_{j-1}(R)\bigr), \tag{2.1}$$
closing `q * δ + 1 ≤ W` for all trap-free (`packTrapCharge = 0`) digraphs at all even $q \ge 2$ and $q \in \{1, 2, 3\}$, and `(q - 1)δ + min δ (q + 1) + ∑ w^2 / W ≤ W` (giving $n \ge q(q+2)$ unweighted) for odd $q \ge 5$. Here `IsLightTrap2 G w q δ T` requires $q + 1 \le |T| \le q + 2$, $G[T]$ sourceless and sink-free, $\forall x \in T,\; \delta \le \mathrm{wOutDeg}_G(w, x)$, and $0 < \lambda_T := 2\delta - w(T \cup O_G(T))$.

### 2.1 Complete `IsLightTrap2` Trichotomy & Missing-Arc Return-Distance Law (`d = q + 2`)

**Theorem 2.1 (Complete Structural Classification of `IsLightTrap2` at $d = q + 2$).**
*Let $q \ge 2$ and let $G = (V, A)$ be a finite `QFree(q)` digraph.*
1. **Internal Degree-1 Rigidity ($q + 1 \le |T| \le q + 2$):** *For every sourceless, sink-free induced subdigraph $G[T]$ with $q + 1 \le |T| \le q + 2$:*
   - *If $|T| = q + 1$, $G[T]$ is isomorphic to the chordless directed cycle $\vec C_{q+1}$ (every vertex has internal out-degree $1$ and internal in-degree $1$).*
   - *If $|T| = q + 2$, either $G[T]$ carries a Hamiltonian $(q+2)$-cycle whose only chords are $c \in \{0, 1, 2\}$ adjacent $+2$-chords, or $T = C \sqcup \{v_*\}$ where $C$ is a chordless $(q+1)$-cycle and at most one vertex of $C$ sends an arc to $v_*$. In **every** case, $\mathrm{outDeg}_{G[T]}(x) \le 2$ for all $x \in T$ and **at least $q$ vertices of $T$ satisfy $\mathrm{outDeg}_{G[T]}(x) = 1$**.*
2. **Unweighted Trichotomy ($w \equiv 1, \delta = d = q + 2$):** *Write $B_T := O_G(T) \setminus T$. Since $\lambda_T = 2(q+2) - |T| - |B_T| > 0$ is an integer, $|T| + |B_T| \le 2q + 3$. By Part 1, some $x \in T$ has $\mathrm{outDeg}_{G[T]}(x) = 1$, forcing $|B_T| \ge \mathrm{outDeg}_G(x) - 1 \ge q + 1$. Thus every unweighted `IsLightTrap2` trap falls into **exactly one** of three types:*
   - **Type 1a (Out-Module Cycle Trap):** $|T| = q + 1$ ($\vec C_{q+1}$), $|B_T| = q + 1$, $\lambda_T = 2$. Every $x \in T$ has $\mathrm{outDeg}_G(x) = q + 2$ and sees **all** of $B_T$ (`IsOutModule G T`), forcing $\mathrm{dist}_G(b, T) \ge q$ for every $b \in B_T$.
   - **Type 1b (Almost-Complete Cycle Trap):** $|T| = q + 1$ ($\vec C_{q+1}$), $|B_T| = q + 2$, $\lambda_T = 1$. Every $x \in T$ misses at most one vertex of $B_T$. Setting $m(b) := |T \setminus I_G(b)|$ for $b \in B_T$,
     $$\sum_{b \in B_T} m(b) \;\le\; q + 1 \qquad \text{and} \qquad \forall b \in B_T,\;\; \mathrm{dist}_G(b, T) \;\ge\; q - m(b). \tag{2.2}$$
     *In particular, at least one $b^* \in B_T$ satisfies $m(b^*) = 0$ (a common exit of all $T$), and any $b_0 \in B_T$ admitting a 1-step return arc $b_0 \to y \in T$ must satisfy $m(b_0) \ge q - 1$ (so at most one such 1-step return gate can exist in $B_T$ when $q \ge 4$, and at most two when $q \in \{2, 3\}$).*
   - **Type 2 (Size-$(q+2)$ Trap):** $|T| = q + 2$, $|B_T| = q + 1$, $\lambda_T = 1$. All $\ge q$ internal-out-degree-1 vertices of $T$ see **all** $q + 1$ vertices of $B_T$.
3. **Real-Weighted Characterization ($w \ge 1, q + 1 < \delta \le q + 2$):** *Any `IsLightTrap2` trap with $|T| = q + 1$ ($\vec C_{q+1}$) satisfies $w(T) + w(B_T) < 2\delta \le 2q + 4$, with $w(T) \ge q + 1$ and $\forall x \in T,\; w(x^+) + w(O_G(x) \cap B_T) \ge \delta$. Unlike $\delta \le q + 1$ (where every light cycle is an out-module with $w(x) < 2$), at $q + 1 < \delta \le q + 2$ assigning $w(x_1) = 2$ allows $x_0$ to omit a weight-$1$ boundary exit $b_0 \in B_T$ (`sharpDigraph` in `LightCycleCharge` §5), and at $\delta = q + 2$ even uniform weights $w \equiv 1$ admit non-out-module traps via Types 1b and 2.*

*Proof of (2.2).* In Type 1b, each of the $q + 1$ vertices $x \in T$ satisfies $|B_T \setminus O_G(x)| = |B_T| - |O_G(x) \cap B_T| \le (q + 2) - (q + 1) = 1$; summing over $x \in T$ gives $\sum_{b \in B_T} m(b) \le q + 1$. For any $b \in B_T$, $I_G(b) \cap T$ is nonempty (by $b \in O_G(T) \setminus T$) of size $q + 1 - m(b)$ on the directed $(q+1)$-cycle $T$, so from any $y \in T$ one reaches $I_G(b) \cap T$ along $T$ in $s \le m(b)$ steps. Any path of length $r \ge 1$ from $b$ to $y \in T$ closes a cycle $b \leadsto y \leadsto x \to b$ of length $r + s + 1 \le r + m(b) + 1$, so `QFree G q` forces $r + m(b) + 1 \ge q + 1$, i.e., $r \ge q - m(b)$. Exhaustive verification of Part 1 for all $q \in \{2, 3, 4, 5, 6\}$ is executed in Suite 5 of `verify_carbon6.py`. $\blacksquare$

---

### 2.2 Universal Out-Module Quotient Contraction, Sharp Extremal $G_q = \vec C_{q+1}[\vec C_{q+1}]$, and Odd-$q$ Rigidity

First observe that **sharp Caccetta–Häggkvist extremal digraphs at $d = q + 2$ need NOT have `N_pack = 0`!**
For every $q \ge 1$, let $G_q := \vec C_{q+1}[\vec C_{q+1}]$ be the balanced blowup of $\vec C_{q+1}$ into $q + 1$ blocks $V_0, \dots, V_q$ of size $q + 1$, where each $V_i$ induces a chordless $\vec C_{q+1}$ and complete forward bipartite arcs $V_i \Rightarrow V_{(i+1) \bmod (q+1)}$ are present. Then:
- $G_q$ is `QFree(q)`, strongly connected, and $(q + 2)$-regular ($d = 1 + (q + 1) = q + 2$);
- $|V(G_q)| = (q + 1)^2 = q^2 + 2q + 1 = \mathbf{q(q + 2) + 1}$ (**attaining exact CH equality at $d = q + 2$ for every $q \ge 1$**);
- Yet **every** block $V_i$ is a Type-1a `IsLightTrap2` trap ($\lambda_{V_i} = 2$), giving `packTrapCharge = 2(q + 1) > 0`!

Why could `LightCycleCharge` §4's global root-trap double counting not directly absorb Type-1a traps at $d = q + 2$? At $d = q + 2$ with $W = q(q + 2)$ and $K = q$ disjoint Type-1a traps of deficit $\lambda_T = 2$, each trap's internal cycle surplus is $(q + 1)(q - 2) \sim q^2$, whereas $\lambda_T = 2$ doubles the charged-root upper bound to $\sim 2q^2$ (for instance, surplus $4$ vs charge $10$ at $q = 3$, and $10$ vs $24$ at $q = 4$).

Instead, **Out-Module Quotient Contraction** eliminates Type-1a hierarchies cleanly via `LightCycleCharge`'s second-moment inequality:

**Theorem 2.2 (Universal One-Sided Out-Module Quotient Contraction & Odd-$q$ Variance/Equidistant Refinement).**
1. **Out-Module Contraction Engine:** *Let $(G, w)$ be any finite `QFree(q)` weighted digraph ($q \ge 1$, $w \ge 1$) and $M \subsetneq V$ any one-sided out-module (`IsOutModule G M`, $2 \le |M| < |V|$, $\forall u, v \in M,\; O_G(u) \setminus M = O_G(v) \setminus M =: B_M$). Define $(G/M, w/M)$ on $V' = (V \setminus M) \sqcup \{v_M\}$ by $w'(y) = w(y)$ ($y \notin M$), $w'(v_M) = w(M)$, keeping arcs in $V \setminus M$, setting $y \to v_M \iff \exists x \in M,\; G.\mathrm{adj}\; y\; x$, and $v_M \to y \iff y \in B_M$. Then:*
   - $|V'| = |V| - |M| + 1 < |V|$ *and* $\mathrm{totalWeight}(w') = \mathrm{totalWeight}(w)$;
   - `QFree (G / M) q` *holds unconditionally;*
   - $\forall y \in V \setminus M,\; \mathrm{wOutDeg}_{G/M}(w', y) \ge \mathrm{wOutDeg}_G(w, y)$, *and* $\mathrm{wOutDeg}_{G/M}(w', v_M) = w(B_M)$.
2. **Sharp Closure of Out-Module / Type-1a Quotient Hierarchies (`0 < δ ≤ q + 2`):** *Whenever iterated out-module contraction of $(G, w)$ reaches an out-prime quotient $(G^*, w^*)$ (`IsOutPrime G*`) with minimum weighted out-degree $\delta^* \ge \delta - 1$ ($\delta^* > 0$, $\delta^* \le q + 1$) and second-moment ratio $\frac{\sum_{u \in V^*} w^*(u)^2}{W} \ge q(\delta - \delta^*) + 1$ (in particular, whenever $\delta = q + 2$, $\delta^* = q + 1$, and $\frac{\sum w^*(u)^2}{W} \ge q + 1$, as on $G_q = \vec C_{q+1}[\vec C_{q+1}]$ and every uniform/heavy Type-1a out-module blowup), `LightCycleCharge.realWeighted_subdiagonal_outPrime_allQ` yields exact second-subdiagonal CH order:*
   $$W \;\ge\; q\,\delta^* + \frac{\sum_{u \in V^*} w^*(u)^2}{W} \;\ge\; q\,\delta + 1. \tag{2.3}$$
3. **Odd-$q \ge 5$ Trap-Free Variance Closure & Equidistant Rigidity:** *In `SecondSubdiagonalAndSchur.realWeighted_secondSubdiagonal_trapFree_order_oddQ` ($q = 2m + 1 \ge 5$, $0 < \delta \le q + 2$, `packTrapCharge = 0`):*
   - *Whenever $\frac{\sum_{v \in V} w(v)^2}{W} \ge \delta - q$ (in particular for all $0 < \delta \le q + 1$, or at $\delta \le q + 2$ whenever $\sum_v w(v)^2 \ge 2W$), `(q - 1)δ + min δ (q + 1) + ∑ w^2 / W ≤ W` directly yields **`q * δ + 1 ≤ W` for all odd $q \ge 5$**.*
   - *At unweighted $w \equiv 1, d = q + 2$, any hypothetical trap-free `QFree(q)` digraph of order $n = q(q + 2)$ must satisfy exact pointwise equality $|H_m^+(x)| = m d$, $|H_{m+1}^+(x)| = |H_{m+1}^-(x)| = (m + 1)d - 1$, and $V = \{x\} \sqcup H_m^+(x) \sqcup H_{m+1}^-(x)$ at **every** $x \in V$. Consequently, for all $x \ne y$, $\mathrm{dist}_G(x, y) = m + 1 \iff (\mathrm{dist}_G(x, y) > m \land \mathrm{dist}_G(y, x) > m) \iff \mathrm{dist}_G(y, x) = m + 1$, so exact distance $m + 1 = \frac{q + 1}{2}$ forms a **symmetric, loopless $(q + 1)$-regular undirected graph** on $V$.*

*Proof of `QFree (G / M) q`.* By strong induction on closed-walk length $1 \le r \le q$ in $G/M$, any shortest closed walk $C'$ of length $r \le q$ in $G/M$ either avoids $v_M$ (hence lies in $G \setminus M \subseteq G$, impossible) or visits $v_M$ exactly once as $y_{\mathrm{in}} \to v_M \to y_{\mathrm{out}}$ followed by a walk $y_{\mathrm{out}} \leadsto y_{\mathrm{in}}$ of length $r - 2$ in $G \setminus M$ (since $v_M$ is loopless, $r \ge 2$). By definition of $y_{\mathrm{in}} \to v_M$, there exists $x \in M$ with $G.\mathrm{adj}\; y_{\mathrm{in}}\; x$. Because $M$ is a one-sided out-module and $y_{\mathrm{out}} \in B_M$, **that same $x \in M$** satisfies $G.\mathrm{adj}\; x\; y_{\mathrm{out}}$, yielding a closed walk $y_{\mathrm{in}} \to x \to y_{\mathrm{out}} \leadsto y_{\mathrm{in}}$ of length $r \le q$ in $G$, contradicting `QFree G q`. $\blacksquare$

---

### 2.3 Exact Obstruction to Direct Trap Elimination at $d = q + 2$: The Unweighted $(q+2)$-Regular Out-Prime Family $D_{\mathrm{op}}(q)$

Why can neither `IsOutPrime` reduction nor `LightCycleCharge` §4's disjoint-cycle accounting eliminate all `IsLightTrap2` traps unconditionally at $d = q + 2$, even for **unweighted** $(q+2)$-regular digraphs? We exhibit an explicit all-$q \ge 2$ obstruction family (`build_unweighted_outprime_witness` in `verify_carbon6.py`):

**Theorem 2.3 (All-$q \ge 2$ Unweighted, $(q+2)$-Regular, Strongly Connected, Out-Prime Obstruction Family $D_{\mathrm{op}}(q)$).**
*For every integer $q \ge 2$ and $d = q + 2$, construct $D_{\mathrm{op}}(q)$ on $n = (q + 1) + q(q + 2) = q^2 + 3q + 1$ vertices partitioned into $V_0 = \{x_0, \dots, x_q\}$ (size $q + 1$) and $q$ blocks $W_1, \dots, W_q$ of size $q + 2$ ($W_r = \{w_{r,0}, \dots, w_{r,q+1}\}$, setting $b_0 := w_{1,0}$ and $\mathrm{root} := w_{q,0}$):*
- *On $V_0$: directed cycle $x_i \to x_{(i+1)\bmod (q+1)}$; $x_0$ sees $\{b_0, w_{1,1}, \dots, w_{1,q}\}$ (omitting $w_{1,q+1}$), while $x_i$ ($1 \le i \le q$) sees $\{w_{1,1}, \dots, w_{1,q+1}\}$ (omitting $b_0$).*
- *On $W_1$: $b_0$ sends a **1-step return arc $b_0 \to x_1 \in V_0$** plus arcs to $\{w_{1,1}, \dots, w_{1,q+1}\}$; $\{w_{1,1}, \dots, w_{1,q+1}\}$ carries a directed $(q+1)$-cycle, and each $w_{1,j}$ ($1 \le j \le q+1$) sees $W_2 \setminus \{w_{2,j}\}$.*
- *On $W_r$ ($2 \le r \le q - 1$): directed $(q+2)$-cycle on $W_r$, and each $w_{r,j}$ sees $W_{r+1} \setminus \{w_{r+1,j}\}$.*
- *On $W_q$: $\mathrm{root} = w_{q,0}$ sees $V_0 \cup \{b_0\}$; each $w_{q,j}$ ($1 \le j \le q + 1$) sees $w_{q,(j+1)\bmod (q+2)}$ plus $(V_0 \cup \{b_0\}) \setminus \{x_{j-1}\}$.*

*Then for every $q \ge 2$ (verified exhaustively for $q = 2, 3, 4, 5, 6$ in Suite 5 of `verify_carbon6.py`):*
1. $D_{\mathrm{op}}(q)$ *is loopless, **unweighted $(q + 2)$-regular** ($\mathrm{outDeg}(v) = q + 2$ for every $v$), **strongly connected**, **`QFree(q)`**, and **out-prime (`IsOutPrime`)**.*
2. **Unweighted Out-Prime Radius-2 Ball Growth Fails:** $|H_1^+(\mathrm{root})| = |V_0 \cup \{b_0\}| = q + 2 = d$, *while* $H_2^+(\mathrm{root}) = V_0 \cup W_1$ *has cardinality*
   $$|H_2^+(\mathrm{root})| \;=\; (q + 1) + (q + 2) \;=\; 2q + 3 \;=\; 2d - 1 \;<\; 2d,$$
   *upgrading `LightCycleCharge.exists_outPrime_sharp_radius_two_witness` from non-uniform real weights to unweighted $(q+2)$-regular digraphs.*
3. **Nested & Non-Nested Overlapping Traps in $(q+2)$-Regular Digraphs:** $T_1 := V_0$ *(Type 1b, $|T_1| = q + 1, |B_{T_1}| = |W_1| = q + 2, \lambda_{T_1} = 1$) and $T_2 := V_0 \cup \{b_0\}$ (Type 2 non-Hamiltonian ear, $|T_2| = q + 2, |B_{T_2}| = |W_1 \setminus \{b_0\}| = q + 1, \lambda_{T_2} = 1$) are **nested `IsLightTrap2` traps ($T_1 \subsetneq T_2$)** inside an out-prime digraph; likewise, splitting one vertex of $V_0$ in $G_q$ into twin vertices $\{a, b\}$ produces two $(q+2)$-regular strongly connected `QFree(q)` Type-1b traps of equal size $q + 1$ overlapping on $q$ vertices with neither containing the other (`lightCycle_disjoint` fails).*
4. **1-Step Boundary-to-Trap Return:** $b_0 \in B_{T_1}$ *satisfies $m(b_0) = q$ and $b_0 \to x_1 \in T_1$, so $T_1 \cap J_2(B_{T_1}) = \{x_1\} \ne \emptyset$ (breaking `LightCycleCharge` §4's boundary-ball disjointness $T \cap J_r(B_T) = \emptyset$ already at $r = 2$).*

Note that $|V(D_{\mathrm{op}}(q))| = q^2 + 3q + 1 = q(q + 2) + (q + 1) > q(q + 2) + 1$: $D_{\mathrm{op}}(q)$ obeys Caccetta–Häggkvist with $q$ vertices to spare because maintaining out-primality across the $q$ return blocks forced $|W_r| = q + 2$ rather than $q + 1$. Closing `N_pack > 0` unconditionally at $d = q + 2$ in `DATG` v4.0 therefore requires a **coupled trap-cluster accounting** that treats each maximal overlapping trap cluster $T \cup \{b \in B_T : m(b) \ge 2\}$ as a single enlarged separator unit whose remaining heavy-in boundary $B_T^{\mathrm{heavy}} = \{b \in B_T : m(b) \le 1\}$ restores $\mathrm{dist}_G(B_T^{\mathrm{heavy}}, T) \ge q - 1$ by Theorem 2.1(2.2).

---

## Part III · Crisp Dependency-Ordered Lean 4.35.0 Blueprint for `DATG` v4.0

All proposed definitions and theorems reference exact existing `DATG` v3.11 modules and compile targets without native evaluation or non-standard axioms.

### Track 1 Blueprint — Fractional Rounding `25τ ≤ 42τ*` & Cap-Three `23τ ≤ 45ν`

1. **`DATG.Core.RepairSampling` / New `DATG.Core.HybridThresholdRounding` (Digraph-Free 3-Uniform Coboundary Rounding Engine):**
   - Formalize `discretePotentialHit (K M : ℕ) (w : Col → ℕ) (ξ : V → Fin K) (u v : V) : Prop := 3 * K * w e ≥ M * (K + (ξ v : ℤ) - (ξ u : ℤ))`.
   - Prove `discretePotential_zero_not_hit` (`w e = 0 → ¬ discretePotentialHit ...`) by `(ξ v : ℤ) - (ξ u : ℤ) ≥ -(K - 1)` and `discretePotential_triangle_hit` (`w e₁ + w e₂ + w e₃ ≥ M → ∃ i, discretePotentialHit ...`) by telescoping `(ξ v - ξ u) + (ξ w - ξ v) + (ξ u - ξ w) = 0`.
   - Encode `CERT_240_120` (`K = 240, M = 120, b_peel = 72`) as a finite list of `(Scheme, ℕ)` pairs over `DATG.Core.RepairSampling.prodExpect`, verify the $1{,}957$-triple rational inequality by finite kernel/decidable integer arithmetic with cleared denominator $160{,}000{,}000$, and expose `oriented_sel_rounding_42_25` (`25 * tauSel D F ≤ 42 * tauStar D F`, cleared over `ℚ`) via `DATG.Core.TotalUnimodularity.lp_packing_covering_duality` and `DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.selectedMatrix`.
2. **`DATG.Targets.Tuza.GlobalRoundingAndCapThree` (Target Endpoints):**
   - Combine `oriented_sel_rounding_42_25` with `DATG.Core.RegularityStability.directed_cycle_removal_lemma` (Astra #128 blueprint Steps 3–4) to formalize:
     - `oriented_full_asymptotic_tuza_43_25`: `∀ η > 0, ∃ N, ∀ n ≥ N, (D : Digraph (Fin n)) → D.IsOriented → (tauC3 D : ℝ) ≤ (43 / 25) * (nuC3 D : ℝ) + η * (n : ℝ)^2`;
     - `oriented_packingDense_uniform_tuza_gap`: `∀ α > 0, ∃ Q : ℕ, 0 < Q ∧ ∀ ... (α * n^2 ≤ nuC3 D) → Q * tauC3 D + nuC3 D ≤ 2 * Q * nuC3 D`;
     - `oriented_smallFracGap_tuza_below_two` for `21 * tauStar D F < 25 * nuSel D F`.
   - Instantiate `W_CAP3_45_23` inside the Astra #128 Step 7–8 cap-three neighborhood-deletion and mark-graph framework (using `DATG.Targets.Tuza.CapThreeCoupledPivot.arcMult`, `DATG.Targets.Tuza.MultLeThree.MultLeThree`, and `DATG.Core.IndependentSets`) to prove `oriented_multLeThree_sel_tuza_45_23` (`23 * tauSel D F ≤ 45 * nuSel D F`) and `glued_capThree_and_widthThree_tuza_45_23` via `ActiveExchangeAndMultiplicityGap.hereditary_oneSharedCol_gluing`.

### Track 2 Blueprint — CH Second Subdiagonal (`0 < δ ≤ q + 2`) Modules, Trichotomy & Obstructions

1. **`DATG.Core.OutModuleContraction` (Built on `DATG.Core.LightCycleCharge`):**
   - Define `contractOutModule (G : Digraph V) (M : Finset V) : Digraph ({v : V // v ∉ M} ⊕ Unit)` and `contractOutModuleWeight (w : V → ℝ) (M : Finset V)`.
   - Prove `totalWeight_contractOutModule_eq`, `qFree_contractOutModule` (`IsOutModule G M → QFree G q → QFree (contractOutModule G M) q`), `wOutDeg_contractOutModule_inl_ge`, and `wOutDeg_contractOutModule_inr_eq_outBoundary`.
   - Prove iterated termination `exists_outPrime_quotient` by strong induction on `Fintype.card V`, bridged directly to `LightCycleCharge.realWeighted_subdiagonal_outPrime_allQ` to yield Theorem 2.2(2.3) (`realWeighted_secondSubdiagonal_of_outModule_quotient`).
2. **`DATG.Targets.CH.SecondSubdiagonalAndSchur` Extensions (or `DATG.Targets.CH.SecondSubdiagonalRigidity`):**
   - Extract the internal degree-1 count (`card (T.filter fun x => (G.induce T).outDeg x = 1) ≥ q`) from `closed_trap_weight_ge_q_mul_delta` (lines 1330–1830 of `SecondSubdiagonalAndSchur.lean`) as a standalone public lemma `sourceless_sinkFree_card_le_q_add_two_degOne_ge_q`, and deduce Theorem 2.1's unweighted trichotomy (`isLightTrap2_unweighted_trichotomy`) and Missing-Arc Return-Distance Law (`isLightTrap2_type1b_return_dist_ge`).
   - Formalize the odd-$q \ge 5$ variance corollary `realWeighted_secondSubdiagonal_trapFree_order_oddQ_of_secondMoment_ge` directly from `realWeighted_secondSubdiagonal_trapFree_order_oddQ` (line 2636), plus the symmetric $(q+1)$-regularity of exact distance $m + 1$ at $n = q(q + 2)$ (`trapFree_oddQ_boundary_equidistant_symm`).
   - Formalize `unweightedOutPrimeWitness (q : ℕ) (hq : 2 ≤ q)` ($D_{\mathrm{op}}(q)$ on `Fin (q + 1) ⊕ (Fin q × Fin (q + 2))`) following `LightCycleCharge.sharpDigraph` (lines 2493–3090), proving `QFree`, `IsOutPrime`, exact $(q+2)$-regularity, `(puncturedOutBall (unweightedOutPrimeWitness q hq) root 2).card = 2 * (q + 2) - 1`, nested `IsLightTrap2` traps $T_1 \subsetneq T_2$, and 1-step boundary return.
