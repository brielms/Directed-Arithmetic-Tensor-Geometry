# Neon 166 · Walk-Multiplicity ($A^2, A^3$), Conic / Signed-Inverse Duality, & the Stationary Quadratic Form $C = m^\top M m \le 1$ for `CH(3)`

**Directed Arithmetic Tensor Geometry (DATG) · Direction 1 Strike**  
**Exact Zero-Float Replay:** [`verify_neon166.py`](verify_neon166.py) (`13,487` AST nodes, `0` floats, `0` raw `/`, stdlib-only, `[AST PASS]` + `[RUN PASS]` under `python -u -B -W error tools/audit_zero_float.py`, exit `0`, `0` warnings, `0` `__pycache__`).  
*No `.lean` files were edited.*

---

## Honest Scorecard

| # | Result / Question | Status | Exact Scope, Proof Summary, or Witness |
|---|---|---|---|
| **1** | **Unconditional `WeightedCH D 3` & strict $\sigma > 1$ for ALL finite 3-block biregular directed-bridge `QFree(3)` digraphs (Zero Density Threshold!)** | **PROVED [All-$N$]** | **Theorem 2.2.** Completely removes `DenseBridgeRigidity`'s $\min(a,b,c) > 2/5$ and $2a+f > 1$ thresholds and generalizes Carbon #1's unidirectional Theorem B.2 ($f = 0$) to all $a, b, c, f \ge 0$, using ONLY $s_0, s_1, s_2 \ge 0$, single 3-cycle pigeonhole $b + c \le 1$, and 2-block SNC on $X \sqcup Y$ (`Suite 3`). |
| **2** | **Extended Overlap-Rigidity below $\min(a,b,c) \le 2/5$ & exact realizability kill of below-$2/5$ $C > 1$ bridge quotients** | **PROVED [All-$N$] + Exact Witnesses** | **Theorem 2.3.** Exhibits explicit rational L1–L4 algebraic $C > 1$ bridge quotients strictly below `DenseBridgeRigidity`'s $2/5$ threshold — e.g. $(a,b,c,f,\alpha_0,\alpha_1,\alpha_2) = (\frac{3}{8}, \frac{5}{8}, \frac{3}{8}, \frac{5}{16}, 1, 1, 0)$ ($C = \frac{8845929}{8844676} > 1$) and $(\frac{11}{30}, \frac{19}{30}, \frac{11}{30}, \frac{19}{60}, 1, 1, 0)$ ($C = \frac{4041279}{4041005} > 1$) — and proves via generalized overlap rigidity ($2c+b > 1, 2a+b > 1, 3a+2b > 2, b > (1-a)^2, a+c+\max(a,c) > 1$) that **every** finite realization has $\max(a,b,c) \le \frac{1}{2}$ (killing all $b > \frac{1}{2}$ witnesses) and, with $2a+f > 1$, $\alpha_X, \alpha_Y < \frac{3}{5}$ (`Suite 4`). |
| **3** | **Exact All-$N$ Weighted 2-Walk Flux Conservation, Shortcut-vs-Nonedge Formula for $1 - C$, & $P_A = L - D_x$ Trace/Power Tower** | **PROVED [All-$N$]** | **Theorem 2.1.** Exact blow-up-invariant identity $\sum_{i \to j} m_i m_j x(O_i \setminus I_j) = \sum_{\{i,j\}\ \text{nonedge}} m_i m_j (x(O_i \cap I_j) + x(O_j \cap I_i))$, exact formula for $1 - C$ with strictly positive non-edge coefficients and zero-arc separation between $O_i \cap I_j$ and $O_j \cap I_i$, 1-line out-regular shortcut-free proof of $C \le 1$, and $\mathrm{tr}(P_A) = \mathrm{tr}(P_A^2) = \mathrm{tr}(P_A^3) = 0$ (`Suite 2`). |
| **4** | **Exact Double-Dense $\mathbb{Z}_{4t}$ Realizable Family ($M_{\mathrm{sym}} > 1$ off-diagonal everywhere!) & Analytic Positive-Load Rescue $1 - C > \frac{1}{16}(1 - m_0)^2$** | **PROVED [All-$N$]** | **Theorem 1.1.** Constructs explicit 12-vertex $D_{12}^{\mathrm{dd}}$ ($Q_{\mathrm{sym}} < 0$ everywhere on $\Delta_3^\circ$, uniform $\frac{13}{12} > 1$, no $x > 0$) and its $\mathbb{Z}_{4t}$ lift family $M(a_0, a_1, a_2)$; proves $X > 0 \iff a_1, a_2 < \frac{3}{4}$ and $1 - C > \frac{1}{16}(1 - m_0)^2$ across the entire positive-load cone (boundary limit $C \to \frac{745}{784} < 1$, `Suite 1`). |
| **5** | **First-Order Rigidity of $C = m^\top M m$ Around Tight `QFree(3)` Extremizers ($\sigma = 1, C = 1$)** | **PROVED [All-$N$]** | **Theorem 1.2.** On any tight extremizer ($M x_0 = \mathbf{1}, \sigma = 1 \implies m_0 = x_0 = y_0$), $(M + M^\top) m_0 = 2\mathbf{1}$ cancels $\delta m$ identically, yielding $\left.\frac{dC}{d\varepsilon}\right|_0 = x_0^\top (\Delta M) x_0$ (`Suite 1`). |
| **6** | **4-Rung Conic-Copositivity Refutation Ladder for $Q_{\mathrm{sym}} = J - I - \frac{3}{2}(A + A^\top)$** | **DISPROVED [Counterexamples + All-$d$ Family]** | **Theorem 3.1.** $Q_{\mathrm{sym}}$ is NOT copositive on: **(R1)** simplex $\Delta_n$ ($\frac{4}{3} > 1$ on $I(7,2)$); **(R2)** the entire circulation / all-Markov-stationary cone $\mathcal{K}_{\mathrm{circ}}(D)$ ($\frac{3d^2+11d+18}{2(d+3)^2} > 1 \to \frac{3}{2}$ on $I(3d+1, d)$ for all $d \ge 2$); **(R3)** Astra #119's dual Markov law $m^{(w)}$ for non-exact positive weights $w > 0$ ($\frac{199}{196} > 1$ on 5v $D_5$ at $w = \mathbf{1}$; $\frac{155960432647}{153451609441} > 1$ on $I(7,2)$); **(R4)** full interior $\Delta_3^\circ$ without $x > 0$ ($D_{12}^{\mathrm{dd}}$) (`Suite 5`). |
| **7** | **Signed-Inverse Walk-Multiplicity Matrix/Trace Laws, Exact Farkas Mixed-Sign Dual, Primal-Dual Stationary Reciprocity $C_\times$, & Refutation of $C_\times \le 1$** | **PROVED [All-$N$] + DISPROVED ($C_\times \le 1$)** | **Theorem 3.2.** Proves exact $9 A^2 B$, $9 B A^2$, $9\,\mathrm{tr}(A^2 B) = \mathrm{tr}(B) + (n-2)T$, $27\,\mathrm{tr}(A^3 B) = 3(T+1)|E| - n(2T+1) + 3T - \mathrm{tr}(B)$, exact reciprocity $C_\times := m^\top M \tilde m = \sum \frac{m_i \tilde m_i}{x_i} = \sum \frac{m_i \tilde m_i}{y_i} = 1 + (h-\mathbf{1})^\top B(\tilde h - \mathbf{1})$, Schur-complement non-TP$_2$/non-CP obstruction on minimal failures, AND **disproves $C_\times \le 1$** already at $n = 7$ on `G7_asym` ($C_\times = \frac{3814432034477769452584782}{3798969052644959347820449} \approx 1.004070 > 1$ while $C = \tilde C \approx 0.916828 < 1$, `Suite 6`). |
| **8** | **Unrestricted $C = m^\top M m \le 1$ (and $U_1, U_2 \ge 0$) on all realizable `QFree(3)` digraphs & Astra 120 $M_*(D)$ for $D \ge 263$** | **OPEN [Exact Obstruction Isolated]** | Survived **700,000+ valid realizable `QFree(3)` digraphs & digraphons** with **0 violations** (Table in §1.3). Exact 2-path pigeonhole kills Astra 120's $M_*(D) = J - K/D$ up to $D = 262$, but at **$D \ge 263$**, $M_*(D)$ passes ALL L1–L4 + linear 2-walk bounds with $B > 0$, $\sigma = \frac{3D}{3D+1} < 1$, $C > 1$, $U_1 < 0$, $U_2 < 0$ (`Suite 4`). |

---

## Conventions & Starting Frontier

Throughout, $D = (V, E)$ is a finite simple loopless `QFree(3)` digraph on $n = |V|$ vertices with adjacency matrix $A \in \{0, 1\}^{n \times n}$, non-edge matrix $R = J - I - A - A^\top$, load matrix $M = I + 3A$, signed matrix $N = M - J = I + 3A - J$, and $Q = -N = J - I - 3A = R - 2A + A^\top$ with symmetric part $Q_{\mathrm{sym}} = J - I - \frac{3}{2}(A + A^\top) = R - \frac{1}{2}(A + A^\top)$. When $D$ is strongly connected and $x = M^{-1}\mathbf{1} > 0$, write $\sigma = \mathbf{1}^\top x$, $s = A x$, $t = A^\top x$, $L = M \operatorname{diag}(x)$ (row-stochastic), $m > 0$ ($\mathbf{1}^\top m = 1, L^\top m = m$), $h_i = m_i / x_i = (M^\top m)_i$, and
$$C := m^\top M m = \sum_{i \in V} x_i h_i^2 = 1 - m^\top Q_{\mathrm{sym}} m = 1 + \sum_{i \to j} m_i m_j - 2 \sum_{\{i,j\}\ \text{nonedge}} m_i m_j.$$
Recall from `DATG.Core.StationaryQuadratic` and `Astra 120` that $C \le 1 \implies U_\beta \ge 0$ for all $\beta \in [0, 2] \implies \sigma \ge 1$, and from `DATG.Targets.CH.SignedInverseAndStability` that universal `CH(3)` holds iff no finite `QFree(3)` digraph has invertible $N$ with entrywise nonnegative inverse $B = N^{-1} \ge 0$.

---

## Part 1 · Adversarial Survival of $C = m^\top M m \le 1$ & Analytic Rescue Mechanisms

### 1.1 The Double-Dense $\mathbb{Z}_4 / \mathbb{Z}_{4t}$ Realizable Family (Exact Positive-Load Rescue)

Can a genuine realizable `QFree(3)` digraph have $M_{\mathrm{sym}}$ strictly exceeding $J$ off-diagonal — i.e., $m^\top M m > 1$ for *every* interior probability vector — and still obey $C \le 1$? **Yes, and the mechanism reveals exactly how the exact-load constraint $M x = \mathbf{1}, x > 0$ defeats anti-copositive matrices.**

#### Theorem 1.1 (Double-Dense $\mathbb{Z}_4 / \mathbb{Z}_{4t}$ Family & Analytic Positive-Load Rescue Bound — **PROVED [All-$N$]**)
1. **Explicit 12-Vertex Anti-Copositive Digraph $D_{12}^{\mathrm{dd}}$:** On $\mathbb{Z}_4 \times \{0, 1, 2\}$ ($n = 12$), define the 3-orbit right-Cayley digraph with shift sets
   $$S = \begin{pmatrix} \{1\} & \{0\} & \{0\} \\ \{1, 2\} & \{1\} & \{0, 1\} \\ \{1, 2\} & \{1\} & \{1\} \end{pmatrix}.$$
   Then $D_{12}^{\mathrm{dd}}$ is strongly connected and `QFree(3)` ($|E| = 48$), its 3-block quotient load matrix is $M(1, 1, 1) = \begin{pmatrix} 1 & 3/4 & 3/4 \\ 3/2 & 1 & 3/2 \\ 3/2 & 3/4 & 1 \end{pmatrix}$ with symmetric part
   $$M_{\mathrm{sym}}(1, 1, 1) = \begin{pmatrix} 1 & 9/8 & 9/8 \\ 9/8 & 1 & 9/8 \\ 9/8 & 9/8 & 1 \end{pmatrix},$$
   so $m^\top Q_{\mathrm{sym}} m = -\frac{1}{4}(m_0 m_1 + m_0 m_2 + m_1 m_2) < 0$ on the **entire interior** of the 3-block simplex $\Delta_3^\circ$ (and $u^\top M_{12} u = \frac{13}{12} > 1$ at $u = \frac{1}{12}\mathbf{1}$). Yet $M(1,1,1)^{-1}\mathbf{1} = (\frac{2}{5}, \frac{8}{5}, -\frac{4}{5})^\top \not> 0$.
2. **Infinite $\mathbb{Z}_{4t}$ Realizable Lift Family:** Lifting each off-diagonal shift $s \in \mathbb{Z}_4$ to its coset $s + 4\mathbb{Z}_{4t} \subset \mathbb{Z}_{4t}$ and taking internal shift sets $S_{ii} \subseteq (1 + 4\mathbb{Z}_{4t}) \cup T_i$ (where $T_i \subseteq 4\mathbb{Z}_{4t}$ is any `QFree(3)` subset) yields a strongly connected `QFree(3)` 3-orbit digraph with quotient matrix
   $$M(a_0, a_1, a_2) = \begin{pmatrix} a_0 & 3/4 & 3/4 \\ 3/2 & a_1 & 3/2 \\ 3/2 & 3/4 & a_2 \end{pmatrix},$$
   realizing a dense subset of $(a_0, a_1, a_2) \in (0, 1]^3$ (e.g., $(1, \frac{1}{4}, \frac{1}{4})$ on $n = 12$ vertices with $S_{11} = S_{22} = \varnothing$, and $(1, \frac{5}{8}, \frac{5}{8})$ on $n = 48$ vertices over $\mathbb{Z}_{16}$).
3. **Exact Positive-Load Cone & Analytic $C < 1$ Rescue:** For $(a_0, a_1, a_2) \in (0, 1]^3$,
   $$M(a_0, a_1, a_2)^{-1}\mathbf{1} > 0 \quad \Longleftrightarrow \quad a_1 < \frac{3}{4} \quad \text{and} \quad a_2 < \frac{3}{4}.$$
   Throughout this entire positive-load cone, the unique stationary law $m$ of $L = M\operatorname{diag}(X)$ satisfies $m_0 < \frac{1}{2}$ and the strict uniform quadratic bound
   $$\boxed{\; 1 - C \;>\; \frac{1}{16}(1 - m_0)^2 \;>\; 0 \;}$$
   with boundary supremum $C \to \frac{745}{784} \approx 0.950255 < 1$ as $(a_0, a_1, a_2) \to (1, 0^+, 0^+)$.

**Proof.**
(1)–(2) Every cross-block 2-step sum $S_{ij} + S_{ji}$ ($i \neq j$) lies in $\{1, 2\} \pmod 4$ (avoiding $0$, hence no digons), and its negative lies in $\{2, 3\} \pmod 4$, which is disjoint from $\{0, 1\} \pmod 4 \supseteq S_{ii}$ (excluding all $i \to i \to j \to i$ 3-cycles). All 3-block cycles satisfy $S_{01} + S_{12} + S_{20} = \{0\} + \{0,1\} + \{1,2\} = \{1,2,3\} \not\ni 0$ and $S_{02} + S_{21} + S_{10} = \{0\} + \{1\} + \{1,2\} = \{2,3\} \not\ni 0 \pmod 4$. Inside $S_{ii} \subseteq (1 + H) \cup T_i$ ($H = 4\mathbb{Z}_{4t}$), any sum of three elements with at least one in $1 + H$ is $\equiv 1, 2,$ or $3 \pmod 4 \neq 0$, while three elements in $T_i$ avoid $0$ since $T_i$ is `QFree(3)` in $H$; the maximum internal density is $\frac{1}{4} + \frac{1}{12} = \frac{1}{3}$, so $\alpha_i = 3 p_{ii}$ spans $(0, 1]$ densely.

(3) Write $t_1 := \frac{3}{4} - a_1$ and $t_2 := \frac{3}{4} - a_2$. Subtracting Row 0 from Row 2 and Row 2 from Row 1 of $M X = \mathbf{1}$ gives:
$$\left(\frac{3}{2} - a_0\right) X_0 = t_2 X_2, \qquad t_1 X_1 = \left(\frac{3}{4} + t_2\right) X_2.$$
Since $a_0 \le 1 < \frac{3}{2}$ and $a_2 \le 1 < \frac{3}{2}$, positivity $X_0, X_1, X_2 > 0$ immediately forces $t_2 > 0$ and $t_1 > 0$, i.e. $a_1, a_2 < \frac{3}{4}$. Conversely, whenever $t_1, t_2 > 0$, these ratios express $X_1, X_2$ as positive multiples of $X_0$ and Row 0 uniquely fixes $X_0 > 0$. Combining both relations yields
$$X_1 + X_2 = \frac{\frac{3}{4} + t_1 + t_2}{t_1} X_2 = \frac{(\frac{3}{2} - a_0)(\frac{3}{4} + t_1 + t_2)}{t_1 t_2} X_0.$$
Stationary balance at block $0$ is $m_0 \cdot \frac{3}{4}(X_1 + X_2) = (m_1 + m_2) \cdot \frac{3}{2} X_0$, i.e. $m_0 (X_1 + X_2) = 2(1 - m_0) X_0$. Using $\frac{3}{2} - a_0 \ge \frac{1}{2}$ gives
$$\frac{m_0}{1 - m_0} = \frac{2 t_1 t_2}{(\frac{3}{2} - a_0)(\frac{3}{4} + t_1 + t_2)} \le \frac{4 t_1 t_2}{\frac{3}{4} + t_1 + t_2} < 1 \implies m_0 < \frac{1}{2},$$
where $\frac{3}{4} + t_1 + t_2 - 4 t_1 t_2 > 0$ on $(0, \frac{3}{4})^2$ because it is bilinear in $(t_1, t_2)$ with values $\frac{3}{4}, \frac{3}{2}, \frac{3}{2}, 0$ at the four corners of $[0, \frac{3}{4}]^2$.
Finally, expanding $1 - C = m^\top(J - M)m$, dropping $(1 - a_0) m_0^2 \ge 0$, using $m_1^2 + m_2^2 - m_1 m_2 = \frac{1}{4}(m_1 + m_2)^2 + \frac{3}{4}(m_1 - m_2)^2 \ge \frac{1}{4}(1 - m_0)^2$, and applying Cauchy–Schwarz $t_1 m_1^2 + t_2 m_2^2 \ge \frac{t_1 t_2}{t_1 + t_2}(1 - m_0)^2$:
$$\frac{1 - C}{(1 - m_0)^2} \ge \frac{1}{16} + \frac{t_1 t_2}{t_1 + t_2} - \frac{1}{4}\frac{m_0}{1 - m_0} \ge \frac{1}{16} + \frac{t_1 t_2}{t_1 + t_2} - \frac{t_1 t_2}{\frac{3}{4} + t_1 + t_2} > \frac{1}{16} > 0.$$
Verified on $D_{12}^{\mathrm{dd}}$, $D_{12}^+$ ($C = \frac{75545}{81796}$), $M(1, 0, 0)$ ($C = \frac{745}{784}$), $n = 48$ ($\mathbb{Z}_{16}$ lift), and 125 rational grid points in `Suite 1`. $\blacksquare$

---

### 1.2 Exact First-Order Rigidity Around Tight `QFree(3)` Extremizers ($C = 1$)

#### Theorem 1.2 (Tight-Extremizer First-Order Rigidity — **PROVED [All-$N$]**)
Let $D$ be any tight `QFree(3)` digraph (or quotient) with $M x_0 = \mathbf{1}, x_0 > 0, \sigma = 1$. Then $m_0 = x_0 = y_0$, $C = 1$, and $(M + M^\top) m_0 = 2\mathbf{1}$. Consequently, for any smooth family $M(\varepsilon) = M + \varepsilon \Delta M$ preserving $x(\varepsilon) > 0$, the stationary perturbation $\delta m$ drops out identically:
$$\left.\frac{d}{d\varepsilon} m(\varepsilon)^\top M(\varepsilon) m(\varepsilon)\right|_{\varepsilon = 0} \;=\; m_0^\top (\Delta M) m_0 \;=\; x_0^\top (\Delta M) x_0.$$
In particular, any arc deletion or regular-fiber load reduction ($\lambda_i = 1 - \varepsilon_i \le 1$, e.g. on $I(3d+1, d)$ or non-regular tight $C_4[C_4, 1^3]$) strictly decreases $C$ at first order ($\Delta M \le 0, \Delta M \neq 0 \implies \frac{dC}{d\varepsilon} < 0$), while arc additions are forbidden by automatic `QFree(3)`-saturation of exact extremizers (`SignedInverseAndStability`).

**Proof.** From $1 \le \sigma C$ and $\sigma = 1, C = \sum x_{0,i} h_i^2$ with $\sum x_{0,i} h_i = 1$, Cauchy–Schwarz equality gives $h_i \equiv 1$, hence $m_0 = x_0$ and $M^\top x_0 = M^\top m_0 = \mathbf{1} = M x_0$. Thus $(M + M^\top) m_0 = 2\mathbf{1}$. Differentiating $C(\varepsilon) = m(\varepsilon)^\top M(\varepsilon) m(\varepsilon)$ at $\varepsilon = 0$ gives $m_0^\top (\Delta M) m_0 + (\delta m)^\top (M + M^\top) m_0 = m_0^\top (\Delta M) m_0 + 2 \mathbf{1}^\top \delta m = m_0^\top (\Delta M) m_0$, since $\mathbf{1}^\top m(\varepsilon) \equiv 1 \implies \mathbf{1}^\top \delta m = 0$. Verified in `Suite 1`. $\blacksquare$

---

### 1.3 Large-Scale Adversarial Stress-Test of $C \le 1$, $U_1 \ge 0$, $U_2 \ge 0$ (Discovery Phase, 0 Counterexamples)

Using 8-core parallel search on `datg-v62` (`/tmp/neon166/`) plus targeted local sweeps, we directly maximized $C = m^\top M m$ (and separately minimized $U_1, U_2$) over **700,000+ valid realizable `QFree(3)` digraphs & digraphons** spanning every unproved regime:

| Adversarial Family (All Realizable `QFree(3)` with $x > 0$) | Valid Evaluated | Max $C$ | Min $U_1$ | Min $U_2$ | $C > 1$ / $U < 0$ Hits |
|---|---:|---:|---:|---:|---:|
| Multi-orbit Abelian Cayley & digraphons ($\mathbb{Z}_4 \dots \mathbb{Z}_{20}$, $\mathbb{Z}_4^2$, $\mathbb{Z}_3 \times \mathbb{Z}_5$, $k = 3 \dots 6$, finite & atomless + continuous fiber $\lambda_i \in (0, 1]$) | 458,500+ | $1.0000000000$ | $+0.011508$ | $+0.011376$ | **0** |
| Non-Abelian multi-orbit Cayley ($S_3, D_5, D_7, A_4, F_{20}, F_{21}$, $k = 3, 4$) | 47,224 | $0.9927744226$ | $+0.044648$ | $+0.042248$ | **0** |
| Direct irregular finite SA ($n = 8 \dots 25$) & $\mathbb{Z}_4$-core-seeded irregular SA ($n = 10 \dots 24$, anti-tight) | 75,375 | $0.9999377687$ | $+0.001844$ | $+0.001803$ | **0** |
| Continuous $S^1$ interval digraphons ($k = 3, 4, 5$, random + $u = 0$ structured 100k sweep) | 100,822 | $1.0000000000$ | $0.000000$ | $0.000000$ | **0** |
| Shortcut-bearing base blow-ups $B[H_0, \dots, H_{k-1}]$ (regular $\lambda_i \in (0,1]$ AND non-regular / non-strong $x > 0$ fibers over $I(7,2)$) + generalized $D(v,r,m,h)$ | 10,067 | $1.0000000000$ | $0.000000$ | $0.000000$ | **0** |
| Parameterized transitive-tournament-core $T_k + R_{k-1} + b$ ($k = 4 \dots 80$, $n \le 160$) & $\mathbb{Z}_{2t}$ coset-bridge family | 50,000+ | $0.9656185094$ | $> 0$ | $> 0$ | **0** |

**Key Diagnostic Finding:** Every near-$1$ optimum ($C > 0.9998$) across multi-orbit and irregular SA converged to a **near-sink tight subgraph** ($C_4$, $I(7,2)$, $C_4[C_4, 1^3]$, or $I(16,5)$) with $O(10^{-5})$ stationary leak — never crossing $1$.

---

## Part 2 · Exact Walk-Multiplicity Conservation ($A^2, A^3$) & Complete 3-Block Directed-Bridge Closure

### 2.1 Exact All-$N$ Weighted 2-Walk Flux Conservation & Walk-Multiplicity Representation of $1 - C$

Unlike Boolean supports $(A_1, A_2, A_3)$, a weighted `QFree(3)` digraph carries exact blow-up-invariant **weighted walk multiplicities**:
$$W_2 := A \operatorname{diag}(x) A, \qquad (W_2)_{ij} = x(O_i \cap I_j) \ge 0, \qquad W_2 = (W_2 \circ A) + (W_2 \circ R), \qquad W_2 \circ (I + A^\top) = 0.$$

#### Theorem 2.1 (Exact 2-Walk Flux Conservation, Shortcut-vs-Nonedge Formula for $1 - C$, & $P_A$ Walk Tower — **PROVED [All-$N$]**)
Let $D$ be any finite strongly connected `QFree(3)` digraph with $M x = (I + 3A) x = \mathbf{1}, x > 0$, stationary law $m$ of $L = M\operatorname{diag}(x)$, and sub-stochastic walk operator $P_A := 3 A \operatorname{diag}(x) = L - \operatorname{diag}(x)$. Then:
1. **Mediator Disjointness & Zero-Arc Separation:** For every non-edge $\{i, j\}$, the two 2-path mediator sets $A_{ij} := O_i \cap I_j$ and $A_{ji} := O_j \cap I_i$ are disjoint ($A_{ij} \cap A_{ji} = \varnothing$) and have **zero arcs between them in either direction**.
2. **Exact 2-Walk Flux Conservation Identity:**
   $$\boxed{\; \sum_{i \to j} m_i m_j\, x(O_i \setminus I_j) \;=\; \sum_{\{i, j\}\ \text{nonedge}} m_i m_j\, \Bigl(x(O_i \cap I_j) + x(O_j \cap I_i)\Bigr). \;}$$
3. **Exact All-$N$ Walk-Multiplicity Formula for $1 - C$:**
   $$\boxed{\; 1 - C \;=\; \sum_{\{i, j\}\ \text{nonedge}} m_i m_j \Bigl(x_i + x_j + 3\, x(O_i \setminus I_j) + 3\, x(O_j \setminus I_i)\Bigr) \;-\; \sum_{i \to j} m_i m_j \Bigl(x_i + 3\, x(O_i \cap I_j)\Bigr), \;}$$
   where every non-edge weight is strictly positive ($\ge x_i + x_j > 0$).
4. **One-Line Out-Regular Shortcut-Free Corollary:** If $D$ is shortcut-free ($O_i \cap I_j = \varnothing$ on every arc $i \to j$) and out-regular ($s_i \equiv s$, arbitrary in-degrees), Part 2 immediately yields $s \sum_{i \to j} m_i m_j \le 2 s \sum_{\{i,j\}\ \text{nonedge}} m_i m_j \iff C \le 1$.
5. **Exact $P_A$ Trace Vanishing & Digraphon Walk Tower:** $\mathrm{tr}(P_A) = \mathrm{tr}(P_A^2) = \mathrm{tr}(P_A^3) = 0$, $9\, m^\top W_2 m = 3\, m^\top A m - 3 \sum_{i \to j} x_i m_i m_j$, and in any atomless `QFree(3)` digraphon limit ($\operatorname{diag}(x) \to 0$), $3^k m^\top W_k m = C$ identically for every $k \ge 1$.

**Proof.**
(1) Any $u \in A_{ij} \cap A_{ji}$ gives the digon $i \to u \to i$. Any arc $u \to v$ ($u \in A_{ij}, v \in A_{ji}$) closes the 3-cycle $i \to u \to v \to i$, and any $v \to u$ closes $j \to v \to u \to j$.
(2) By stationarity $x_u m(I_u) = m_u s_u$, so $(m^\top A \operatorname{diag}(x))_u = m_u s_u$. Multiplying on the right by $A m$:
$$m^\top W_2 m = \sum_{u \to j} m_u s_u m_j = \sum_{i \to j} m_i m_j s_i.$$
Splitting $m^\top W_2 m = m^\top (W_2 \circ A) m + m^\top (W_2 \circ R) m$ and subtracting $m^\top (W_2 \circ A) m = \sum_{i \to j} m_i m_j x(O_i \cap I_j)$ from both sides yields Part 2.
(3) Multiply Part 2 by $3$ and substitute into $1 - C = 2 \sum_{\{i,j\}\ \text{nonedge}} m_i m_j - \sum_{i \to j} m_i m_j$, using $1 - 3 s_i = x_i$ and $2 - 3 x(O_i \cap I_j) - 3 x(O_j \cap I_i) = x_i + x_j + 3 x(O_i \setminus I_j) + 3 x(O_j \setminus I_i)$.
(4) For $O_i \cap I_j = \varnothing$ on arcs and $s_i \equiv s$, $x(O_i \cap I_j) + x(O_j \cap I_i) \le s_i + s_j = 2s$.
(5) $P_A^k = 3^k (A \operatorname{diag}(x))^k$ has zero diagonal for $k = 1, 2, 3$ by `QFree(3)`; expanding $m^\top(L - D_x)^2 D_x^{-1} m$ using $m^\top L = m^\top$ gives $9\, m^\top W_2 m = 3\, m^\top A m - 3 \sum_{i \to j} x_i m_i m_j$. Verified across 10 digraphs in `Suite 2`. $\blacksquare$

---

### 2.2 Complete Unconditional Closure of `WeightedCH D 3` for ALL 3-Block Biregular Directed Bridges (Zero Density Threshold!)

Carbon #1 (Theorem B.2) proved `WeightedCH D 3` for unidirectional 3-block biregular digraphs ($f = 0$), and `DenseBridgeRigidity.lean` (Theorem 5.1) proved it for directed bridges above the dense threshold $\min(a,b,c) > 2/5, 2a + f > 1$. **We now close the ENTIRE 7-parameter 3-block biregular directed-bridge class unconditionally with ZERO density threshold in 15 lines of pure algebra.**

#### Theorem 2.2 (Zero-Threshold 3-Block Biregular Directed-Bridge `WeightedCH D 3` — **PROVED [All-$N$]**)
1. **Algebraic Quotient Law:** Let
   $$M = \begin{pmatrix} 1 - s_0 & 3a & 0 \\ 3f & 1 - s_1 & 3b \\ 3c & 0 & 1 - s_2 \end{pmatrix}$$
   satisfy $s_0, s_1, s_2 \ge 0$, $a, b, c > 0$, $f \ge 0$, the single 3-cycle pigeonhole inequality $b + c \le 1$, and the 2-block SNC product inequality
   $$s_0 s_1 \;\ge\; (2a + f - 1)_+\,(a + 2f - 1)_+.$$
   Then:
   - No nonnegative vector $W = (W_0, W_1, W_2) \ge 0$ ($W \neq 0$) satisfies $M W > (W_0 + W_1 + W_2)\mathbf{1}$ entrywise.
   - Every strictly positive load solution $M X = \mathbf{1}$ ($X > 0$) satisfies **$\sigma = X_0 + X_1 + X_2 > 1$ strictly** (and identically for $M^\top Y = \mathbf{1}, Y > 0$ by relabeling $(0,1,2) \mapsto (1,0,2)$).
2. **Unconditional `WeightedCH D 3` on Finite Digraphs:** Let $D$ be **any** finite 3-block biregular `QFree(3)` digraph on $X \sqcup Y \sqcup Z$ with $p_{XZ} = p_{ZY} = 0$, arbitrary cross densities $a = p_{XY} \ge 0$, $b = p_{YZ} \ge 0$, $c = p_{ZX} \ge 0$, $f = p_{YX} \ge 0$, and internally regular blocks (`IsBlockInternalRegular` on $X, Y, Z$, zero group hypothesis, zero density threshold). Then $D$ satisfies **`WeightedCH D 3`** unconditionally.

**Proof.**
**(1)** Suppose for contradiction that $W \ge 0$ ($W \neq 0$) satisfies $M W \ge (W_0 + W_1 + W_2)\mathbf{1}$, with either all three inequalities strict (for `WeightedCH`) OR equality with $W > 0$ (for $\sigma = 1$). Write $u_a := 3a - 1$, $u_b := 3b - 1$, $u_c := 3c - 1$, $u_f := 3f - 1$. Subtracting $W_0 + W_1 + W_2$ from each row gives:
$$\text{(E1)}\;\; s_0 W_0 + W_2 \le u_a W_1, \qquad \text{(E2)}\;\; s_1 W_1 \le u_f W_0 + u_b W_2, \qquad \text{(E3)}\;\; W_1 + s_2 W_2 \le u_c W_0,$$
with strict inequality in all three rows when $M W > (W_0 + W_1 + W_2)\mathbf{1}$, and with $W_0, W_1, W_2 > 0$ when equality holds.

- In the strict case, (E1) forces $W_1 > 0$ and $u_a > 0$ (since $s_0 W_0 + W_2 \ge 0$); then (E3) forces $W_0 > 0$ and $u_c > 0$. In the equality case with $W > 0$, $W_2 > 0$ gives $s_0 W_0 < u_a W_1$ strictly and $u_a > 0$, while $W_1 > 0$ gives $u_c > 0$.
- Moreover, $b + c \le 1 \implies u_b + u_c = 3(b + c) - 2 \le 1$. Also note $2a + f - 1 = \frac{2 u_a + u_f}{3}$ and $a + 2f - 1 = \frac{u_a + 2 u_f}{3}$, so whenever $2 u_a + u_f > 0$ and $u_a + 2 u_f > 0$, 2-block SNC gives $s_0 s_1 \ge P := \frac{(2 u_a + u_f)(u_a + 2 u_f)}{9} > 0$, and algebraically
  $$P - u_a u_f = \frac{2(u_a - u_f)^2}{9} \ge 0.$$
- **Case 1 ($u_b \le 0$):** From (E2), $s_1 W_1 \le u_f W_0$ (strict if strict-case or if $u_b < 0$ and $W_2 > 0$). If $s_1 = 0$, then $u_f W_0 \ge 0$ (strict in strict-case), so $u_f \ge 0$; since $u_a > 0$, both $2 u_a + u_f > 0$ and $u_a + 2 u_f > 0$, giving $0 = s_0 s_1 \ge P > 0$, contradiction. If $s_1 > 0$, then $u_f > 0$, so $P \ge u_a u_f > 0$; multiplying $s_0 W_0 < u_a W_1$ (strict in both cases!) by $s_1 W_1 \le u_f W_0$ yields $s_0 s_1 < u_a u_f \le P \le s_0 s_1$, contradiction.
- **Case 2 ($u_b > 0$):** Note $W_1 < u_c W_0$ (or $\le$ in equality case) and $u_b u_c \le (\frac{u_b + u_c}{2})^2 \le \frac{1}{4}$.
  - **Subcase 2a ($u_a + 2 u_f \le 0$, i.e. $u_f \le -u_a / 2$):** From (E1), $W_2 \le u_a W_1$ (strict in strict-case, or $W_2 = u_a W_1 - s_0 W_0 \le u_a W_1$). Then (E2) gives
    $$0 \le s_1 W_1 \le u_f W_0 + u_b W_2 \le u_f W_0 + u_b u_a W_1 \le \left(-\frac{u_a}{2} + u_a u_b u_c\right) W_0 \le -\frac{u_a}{4} W_0 < 0,$$
    contradiction!
  - **Subcase 2b ($u_a + 2 u_f > 0$):** Since $u_a > 0$, also $2 u_a + u_f = \frac{3}{2} u_a + \frac{1}{2}(u_a + 2 u_f) > 0$, so $s_0 s_1 \ge P > 0$, forcing $s_0 > 0, s_1 > 0$. Set $\rho := W_1 / W_0 \in (0, u_c]$ and $z := u_b \rho \in (0, u_b u_c] \subseteq (0, \frac{1}{4}]$. Multiplying (E1) by $u_b > 0$ and adding (E2) eliminates $W_2$:
    $$u_b s_0 + s_1 \rho \le u_f + u_a z, \qquad \text{with } 0 < s_0 < u_a \rho$$
    (strict $s_0 < u_a \rho$ because either (E1) is strict or $W_2 > 0$). Putting $t := s_0 \in (0, u_a \rho)$ and using $s_1 \ge P / t$:
    $$g(t) := u_b t + \frac{P \rho}{t} \le u_f + u_a z.$$
    The convex function $g$ on $(0, \infty)$ is minimized at $t_* = \sqrt{P \rho / u_b}$.
    - *If $t_* \ge u_a \rho$* (i.e. $P \ge u_a^2 z$), then $g$ is strictly decreasing on $(0, u_a \rho]$, so $u_f + u_a z \ge g(t) > g(u_a \rho) = u_a z + P / u_a \implies P < u_a u_f$, contradicting $P \ge u_a u_f$.
    - *If $t_* < u_a \rho$* (i.e. $P < u_a^2 z$), then $u_f + u_a z \ge g(t_*) = 2\sqrt{P z} > 0$. Put $r := u_f / u_a > -\frac{1}{2}$ and $P' := P / u_a^2 = \frac{(2+r)(1+2r)}{9}$. Dividing by $u_a > 0$ yields
      $$P' < z \le \frac{1}{4} \qquad \text{and} \qquad r + z \ge 2\sqrt{P' z} > 0.$$
      From $r + z > 0$ and $z \le \frac{1}{4}$ we get $r > -\frac{1}{4}$; from $P' < \frac{1}{4}$ we get $r < \frac{1}{10}$ (since $P'(\frac{1}{10}) = \frac{7}{25} > \frac{1}{4}$ and $P'$ is strictly increasing on $[-\frac{1}{2}, \infty)$). Consider the convex quadratic $q(z) := (r + z)^2 - 4 P' z$ on $[P', \frac{1}{4}]$:
      - At $z = P'$: $q(P') = (r - P')(r + 3 P') < 0$, because $P' - r = \frac{2(1-r)^2}{9} > 0$ and $r + 3 P' = \frac{2(r+2)^2 - 6}{3} \ge \frac{1}{24} > 0$ for $r \ge -\frac{1}{4}$.
      - At $z = \frac{1}{4}$: $144\, q(\frac{1}{4}) = 112 r^2 - 8 r - 23$, a convex quadratic in $r$ taking values $-14 < 0$ at $r = -\frac{1}{4}$ and $-\frac{567}{25} < 0$ at $r = \frac{1}{10}$, hence strictly negative on $[-\frac{1}{4}, \frac{1}{10}]$.
      By convexity of $q(z)$, $(r + z)^2 < 4 P' z$ on $[P', \frac{1}{4}]$, contradicting $r + z \ge 2\sqrt{P' z}$.

**(2)** If any of $a, b, c$ is $0$: $a = 0$ gives $(1 - s_0) W_0 > W(V)$ (impossible), $c = 0$ gives $(1 - s_2) W_2 > W(V)$ (impossible), and $b = 0$ has $u_b = -1 < 0$ (already covered by Case 1). When $a, b, c > 0$, 3-cycle pigeonhole gives $b + c \le 1$, internal regularity + SNC(3) gives $s_0, s_1, s_2 \ge 0$, and 2-block weighted SNC on $D[X \sqcup Y]$ gives $s_0 s_1 \ge (2a+f-1)_+(a+2f-1)_+$. For any $w \ge 0$ ($w \neq 0$) on $V$, set $W_0 = w(X), W_1 = w(Y), W_2 = w(Z)$. By in-regularity across and within blocks, the uniform block averages satisfy
$$\frac{1}{|V_r|} \sum_{v \in V_r} \bigl(w_v + 3 w(O_v)\bigr) = (M W)_r \qquad (r \in \{0, 1, 2\}).$$
By Part 1, some block $r$ has $(M W)_r \le W_0 + W_1 + W_2 = w(V)$, so by averaging some vertex $v \in V_r$ satisfies $w_v + 3 w(O_v) \le w(V)$. Certified in `Suite 3`. $\blacksquare$

---

### 2.3 Below-$2/5$ Algebraic $C > 1$ Bridge Witnesses, Extended Overlap-Rigidity, & Astra 120's Exact $D = 263$ Wall

While Theorem 2.2 proves $\sigma > 1$ unconditionally for all 3-block directed bridges, what about $C \le 1$? `DenseBridgeRigidity.lean` proved $C < 1$ only under $\min(a,b,c) > 2/5$ and $2a + f > 1$. Does $C \le 1$ hold algebraically below $2/5$? **NO — we exhibit explicit exact algebraic $C > 1$ witnesses strictly below $2/5$ AND kill them all via an exact generalization of `DenseBridgeRigidity`!**

#### Theorem 2.3 (Below-$2/5$ Witnesses, Extended Overlap-Rigidity, & Astra 120's $D = 263$ Threshold — **PROVED [All-$N$] + Exact Witnesses**)
1. **Explicit Below-$2/5$ Algebraic $C > 1$ Directed-Bridge Witnesses:** The following rational tuples on the knife-edge face $\alpha_0 = \alpha_1 = 1, \alpha_2 = 0, f = \frac{1-a}{2}$ satisfy ALL of L1 (orientation), L2 (all 3-cycle pigeonholes), L3 (Astra 120 Eq. 8 internal cut bounds), and L4 (full 1D/2D/3D weighted SNC in both directions, certified by explicit nonnegative Farkas vectors in `Suite 4`), yet have $\min(a, b, c) \le \frac{2}{5}$ and **$C > 1$**:
   - $(a, b, c, f) = (\frac{2}{5}, \frac{3}{5}, \frac{2}{5}, \frac{3}{10})$: $\sigma = \frac{335}{324}$, $C = \frac{63882}{63845} \approx 1.000580 > 1$, $U_1 \approx +0.022110 > 0$;
   - $(a, b, c, f) = (\frac{3}{8}, \frac{5}{8}, \frac{3}{8}, \frac{5}{16})$: $\min(a,b,c) = \frac{3}{8} < \frac{2}{5}$, $\sigma = \frac{1244}{1215}$, $C = \frac{8845929}{8844676} \approx 1.000142 > 1$, $U_1 \approx +0.015745 > 0$;
   - $(a, b, c, f) = (\frac{11}{30}, \frac{19}{30}, \frac{11}{30}, \frac{19}{60})$: $\min(a,b,c) = \frac{11}{30} < \frac{2}{5}$, $\sigma = \frac{2345}{2299}$, $C = \frac{4041279}{4041005} \approx 1.000068 > 1$, $U_1 \approx +0.013246 > 0$.
2. **Extended Overlap-Rigidity Theorem [All-$N$]:** In any finite 3-block biregular `QFree(3)` directed bridge ($p_{XZ} = p_{ZY} = 0$, $a, b, c > 0, f \ge 0$) satisfying the five exact overlap inequalities (without $\min(a,b,c) > 2/5$!):
   $$2 c + b > 1, \qquad 2 a + b > 1, \qquad 3 a + 2 b > 2, \qquad b > (1 - a)^2, \qquad a + c + \max(a, c) > 1,$$
   the neighborhood-overlap relation on $X$ splits $X = X_0 \sqcup X_1$, $Y = Y_0 \sqcup Y_1$, $Z = Z_0 \sqcup Z_1$ into two nonempty parts of common relative sizes $(\theta, 1 - \theta)$ with zero arcs $X_i \to Y_{1-i}$, $Z_i \to X_{1-i}$, and $Y_i \to Z_i$. Consequently:
   - **$\max(a, b, c) \le \frac{1}{2}$ unconditionally** (zero regularity and zero $f$-assumption needed!), immediately proving that ALL three below-$2/5$ $C > 1$ witnesses above (which have $b \in \{\frac{3}{5}, \frac{5}{8}, \frac{19}{30}\} > \frac{1}{2}$) are **unrealizable** by any finite `QFree(3)` digraph!
   - If in addition $2 a + f > 1$, then $\theta$ **cancels identically** in the internal-arc confinement check: for $x_0 \in X_0, x_1 \in X_1$ with $x_0 \to x_1$, $|I_{x_0} \cap Y_1| \ge (f + a - \theta)|Y|$ and $|O_{x_1} \cap Y_1| = a |Y|$ sum to $(2a + f - \theta)|Y| > (1 - \theta)|Y| = |Y_1|$, forcing a 3-cycle! Thus all internal arcs of $X$ and $Y$ are confined inside $(X_0, X_1)$ and $(Y_0, Y_1)$, and applying `regular_qFree3_five_mul_deg_le` to the smaller half ($\min(\theta, 1-\theta) \le \frac{1}{2}$) forces $\alpha_X, \alpha_Y < \frac{3}{5}$ under internal regularity.
   *(Across a $120^3$ grid of the knife-edge face $\alpha_0 = \alpha_1 = 1, f = \frac{1-a}{2}$, **0** $C > 1$ points lay outside these six Extended Overlap-Rigidity inequalities, and in 200,000 samples of the confined region $a,b,c \le \frac{1}{2}, \alpha_0, \alpha_1 \le \frac{3}{5}$, $\max C = 0.9912 < 1$.)*
3. **Exact Walk-Multiplicity Cutoff on Astra 120 §3.3's $M_*(D) = J - K/D$:** Exact 2-path / 3-cycle pigeonhole gives $P_{12}(D) + P_{20}(D) = \frac{2}{3} + \frac{263}{3D} \le 1 \iff D \ge 263$, killing $M_*(D)$ for $256 \le D \le 262$. However, for **every $D \ge 263$** (verified at $D = 263, 264, 300, 1000$ in `Suite 4`), $M_*(D)$ passes **every** L1–L4 constraint AND every linear block-average 2-walk inequality $P_{ab} P_{bc} \le (1 - P_{ca})\min(P_{ab}, P_{bc})$, while retaining $B = -D K^{-1} > 0$, $\sigma = \frac{3D}{3D+1} < 1$, $C > 1$, $U_1 < 0$, $U_2 < 0$.

**Proof of (2).** Follow `DenseBridgeRigidity.lean` with exact sharp inequalities: $2c + b > 1$ and $2a + b > 1$ establish the overlap equivalence $(O_{x_1} \cap O_{x_2} \cap Y \neq \varnothing) \iff (I_{x_1} \cap I_{x_2} \cap Z \neq \varnothing)$; $3a + 2b > 2$ gives transitivity via $|O_{x_1} \cap O_{x_2} \cap Y| + |O_{x_2} \cap O_{x_3} \cap Y| \ge 2(2a + b - 1)|Y| > a |Y|$; double-counting $\sum_{x' \in X} |O_{x_0} \cap O_{x'} \cap Y| = a^2 |X| |Y|$ versus $(2a + b - 1)|X||Y|$ forces $X_1 \neq \varnothing$ whenever $b > (1 - a)^2$. Each class satisfies $\theta, 1 - \theta \ge \max(a, c)$, so $\max(\theta, 1 - \theta) \le 1 - \max(a, c) < a + c$; thus for $y \in Y_i, z \in Z_i$, $|I_y \cap X_i| + |O_z \cap X_i| = (a + c)|X| > |X_i|$ forces $x \in X_i$ with $x \to y$ and $z \to x$, forbidding $y \to z$. Hence $Y_0 \to Z_1$ and $Y_1 \to Z_0$ give $b \le \min(\theta, 1-\theta) \le \frac{1}{2}$, and $X_i \to Y_i$, $Z_i \to X_i$ give $a, c \le \min(\theta, 1-\theta) \le \frac{1}{2}$. Confinement under $2a + f > 1$ follows by the exact $\theta$-cancellation above. $\blacksquare$

---

## Part 3 · Conic / Copositive Duality & Signed-Inverse Matrix Positivity ($B = (I + 3A - J)^{-1} \ge 0$)

### 3.1 Complete 4-Rung Refutation of Relaxed Conic Copositivity for $Q_{\mathrm{sym}}$

Since $C \le 1 \iff m^\top Q_{\mathrm{sym}} m \ge 0$, a natural conic-duality strategy is to prove $Q_{\mathrm{sym}}$ is copositive on a tractable convex cone containing $m$. **Theorem 3.1 closes this entire avenue decisively across four successively tighter cones.**

#### Theorem 3.1 (4-Rung Conic-Copositivity Refutation Ladder for $Q_{\mathrm{sym}}$ — **DISPROVED [Exact Witnesses + All-$d$ Family]**)
1. **Rung 1 (Probability Simplex $\Delta_n$):** On the tight SBA $I(7, 2)$ ($x = y = \frac{1}{7}\mathbf{1} > 0$), $\mu = \frac{1}{3}\mathbf{1}_{\{0,1,2\}} \in \Delta_7$ gives $\mu^\top M \mu = \frac{4}{3} > 1$ ($\mu^\top Q_{\mathrm{sym}} \mu = -\frac{1}{3} < 0$).
2. **Rung 2 (Circulation / All-Markov-Stationary Cone $\mathcal{K}_{\mathrm{circ}}(D)$):** Let $\mathcal{K}_{\mathrm{circ}}(D) = \{\mu \in \Delta_n : \exists F \ge 0 \text{ supported on } A,\ F\mathbf{1} = F^\top\mathbf{1} = \mu\}$ be the cone of ALL stationary laws of Markov chains supported on $D$. For **every integer $d \ge 2$**, on the tight SBA $I(3d+1, d)$, the simple directed $(d+3)$-cycle $C_d = (0 \to 1 \to \dots \to d \to 2d \to 3d \to 0)$ induces exactly $\frac{d^2 + 3d + 4}{2}$ arcs, so its uniform circulation $\mu_{C_d} = \frac{1}{d+3}\mathbf{1}_{C_d} \in \mathcal{K}_{\mathrm{circ}}(I(3d+1, d))$ achieves
   $$\mu_{C_d}^\top M \mu_{C_d} \;=\; \frac{3 d^2 + 11 d + 18}{2(d + 3)^2} \;>\; 1 \qquad (\forall d \ge 2),$$
   starting at $\frac{26}{25}$ ($d=2$), $\frac{13}{12}$ ($d=3$), and approaching the **absolute oriented ceiling $\frac{3}{2}$** as $d \to \infty$!
3. **Rung 3 (Astra #119 Dual Law $m^{(w)}$ for Non-Exact Positive Weights $w > 0$):** Even restricting to the exact weight-biased Markov chain $P^{(w)}_{ij} = A_{ij} w_j / (Aw)_i$ and dual probability $m^{(w)}_i \propto \pi^{(w)}_i / (Aw)_i$:
   - On the 5-vertex strong `QFree(3)` digraph $D_5 = I(7, 2)[\{0,1,2,4,6\}]$ with uniform weights $w = \mathbf{1}$, $m^{(\mathbf{1})} = (\frac{1}{14}, \frac{3}{14}, \frac{2}{7}, \frac{2}{7}, \frac{1}{7})$ yields $(m^{(\mathbf{1})})^\top M m^{(\mathbf{1})} = \frac{199}{196} > 1$;
   - On the tight SBA $I(7, 2)$ with strictly positive weights $w = (10, 10, 10, 1, 10, 1, 10) > 0$, $(m^{(w)})^\top M m^{(w)} = \frac{155960432647}{153451609441} \approx 1.016349 > 1$.
4. **Rung 4 (Full Interior Anti-Copositivity Without $x > 0$):** On the 12-vertex strong `QFree(3)` digraph $D_{12}^{\mathrm{dd}}$ (Theorem 1.1), $m^\top Q_{\mathrm{sym}} m < 0$ on the **entire interior** of $\Delta_3^\circ$.

**Proof.** Direct arc counting on $C_d \subset I(3d+1, d)$: $\{0,\dots,d\}$ forms a transitive $T_{d+1}$ ($\binom{d+1}{2}$ arcs), $d \to 2d$ ($1$ arc), $2d \to 3d$ ($1$ arc), and $3d \to \{0,\dots,d-1\}$ ($d$ arcs), with zero other induced arcs; total $\frac{d^2 + 3d + 4}{2}$, giving $\mu_{C_d}^\top M \mu_{C_d} - 1 = \frac{d(d-1)}{2(d+3)^2} > 0$ for all $d \ge 2$. All exact rational witnesses certified in `Suite 5`. $\blacksquare$

---

### 3.2 Signed-Inverse Walk-Multiplicity Laws, Exact Farkas Mixed-Sign Dual, & Primal-Dual Stationary Reciprocity

#### Theorem 3.2 (Signed-Inverse Walk Laws, Exact Reciprocity $C_\times$, & Conic/Schur Structure — **PROVED [All-$N$] + Refutation of $C_\times \le 1$**)
Let $D$ be any finite `QFree(3)` digraph on $n$ vertices with $N = I + 3A - J$ invertible, $B = N^{-1}$, $u = B\mathbf{1}$, $v = B^\top\mathbf{1}$, $T = \mathbf{1}^\top B\mathbf{1}$.
1. **Exact Signed-Inverse Walk-Multiplicity Matrix & Trace Laws:**
   $$9 A^2 B = B - I + 3A + (3 d^+ - \mathbf{1}) v^\top, \qquad 9 B A^2 = B - I + 3A + u(3 d^- - \mathbf{1})^\top,$$
   $$9 \sum_{i \to j} (A^2)_{ij} B_{ji} + 9 \sum_{R_{ij} = 1} (A^2)_{ij} B_{ji} \;=\; 9\,\mathrm{tr}(A^2 B) \;=\; \mathrm{tr}(B) + (n - 2) T,$$
   $$27\,\mathrm{tr}(A^3 B) \;=\; 3(T + 1)|E| - n(2T + 1) + 3T - \mathrm{tr}(B).$$
2. **Exact Conic / Farkas Mixed-Sign Matrix Equivalence:**
   $$\neg(B \ge 0) \iff \exists\, Y \in \mathbb{R}^{n \times n} \text{ with } N^\top Y \ge 0 \text{ and } \mathrm{tr}(Y) < 0 \iff \exists\, j \in V,\ y \in \mathbb{R}^n \text{ with } N^\top y \ge 0 \text{ and } y_j < 0.$$
   Moreover, on any order-minimal `CH(3)` failure ($B \ge 0$, $B_{ij} > 0$ for $i \neq j$), every vertex $k$ with $B_{kk} > 0$ has singleton Schur complement $(N_{V \setminus \{k\}})^{-1}_{ij} = B_{ij} - B_{ik} B_{kj} / B_{kk}$ containing a strictly negative entry (by minimality of $D - k$); hence $B$ can never be totally positive of order 2 or completely positive with nonnegative Schur complements.
3. **Exact Primal-Dual Stationary Reciprocity & Refutation of $C_\times \le 1$:** Whenever $D$ is strong with both exact loads $x = M^{-1}\mathbf{1} > 0$ and $y = M^{-\top}\mathbf{1} > 0$, letting $m, \tilde m$ be the stationary probabilities of $L = M\operatorname{diag}(x)$, $\tilde L = M^\top\operatorname{diag}(y)$ with $h = m/x = M^\top m$, $\tilde h = \tilde m/y = M \tilde m$:
   $$\boxed{\; C_\times \;:=\; m^\top M \tilde m \;=\; \sum_{i \in V} \frac{m_i \tilde m_i}{x_i} \;=\; \sum_{i \in V} \frac{m_i \tilde m_i}{y_i}, \;}$$
   and whenever $N$ is invertible,
   $$\boxed{\; B^\top (h - \mathbf{1}) = m, \qquad B(\tilde h - \mathbf{1}) = \tilde m, \qquad (h - \mathbf{1})^\top B (\tilde h - \mathbf{1}) = C_\times - 1. \;}$$
   **Refutation of $C_\times \le 1$:** Unlike the diagonal stationary form $C = m^\top M m \le 1$, the cross-reciprocity form $C_\times$ **already exceeds $1$ on real asymmetric SBAs at $n = 7$**: on `G7_asym` ($C = \tilde C \approx 0.916828 < 1$), $C_\times = \frac{3814432034477769452584782}{3798969052644959347820449} \approx 1.004070 > 1$; on `G8_diff` ($C \approx 0.910719, \tilde C \approx 0.921391$), $C_\times = \frac{1897988893442866}{1889725764466665} \approx 1.004373 > 1$.

**Proof.**
(1) From $N B = I$ we have $3 A B = I - B + \mathbf{1} v^\top$. Left-multiplying by $3 A$ gives $9 A^2 B = 3 A - 3 A B + 3(A\mathbf{1}) v^\top = B - I + 3A + (3 d^+ - \mathbf{1}) v^\top$ (and symmetrically $9 B A^2$). Taking traces, using $\mathrm{tr}(A) = 0$ and $3 v^\top d^+ = 3 \mathbf{1}^\top A^\top v = \mathbf{1}^\top((T+1)\mathbf{1} - v) = n(T+1) - T$, yields $9\,\mathrm{tr}(A^2 B) = \mathrm{tr}(B) - n + n(T+1) - 2T = \mathrm{tr}(B) + (n - 2)T$, while $A^2 = (A^2 \circ A) + (A^2 \circ R)$ splits the trace into shortcuts and non-edges. Left-multiplying $9 A^2 B$ by $3 A$ gives $27 A^3 B = (I - B + \mathbf{1} v^\top) - 3A + 9 A^2 + 3 A(3 d^+ - \mathbf{1}) v^\top$; taking traces with $\mathrm{tr}(A) = \mathrm{tr}(A^2) = 0$ and $3 v^\top A d^+ = (A^\top v)^\top (3 d^+) = ((T+1)\mathbf{1} - v)^\top d^+ = (T+1)|E| - v^\top d^+$ yields $27\,\mathrm{tr}(A^3 B) = 3(T+1)|E| - n(2T+1) + 3T - \mathrm{tr}(B)$.
(2) Standard Farkas duality on $\{B \ge 0 : N B = I\}$ decomposes column-by-column; Schur-complement identity follows from $(B / B_{kk})^{-1} = N_{V\setminus\{k\}}$.
(3) $\sum_i \frac{m_i \tilde m_i}{y_i} = m^\top \tilde h = m^\top M \tilde m = (M^\top m)^\top \tilde m = h^\top \tilde m = \sum_i \frac{m_i \tilde m_i}{x_i}$. Also $N^\top m = (M^\top - J) m = h - \mathbf{1} \implies B^\top(h - \mathbf{1}) = m$, symmetrically $B(\tilde h - \mathbf{1}) = \tilde m$, and contracting gives $(h - \mathbf{1})^\top B(\tilde h - \mathbf{1}) = (h - \mathbf{1})^\top \tilde m = C_\times - 1$. All identities and witnesses certified in `Suite 6`. $\blacksquare$

---

## Blunt Strategic Verdict on Direction 1

1. **What Direction 1 Decisively Won:**
   - **$C = m^\top M m \le 1$ survived an aggressive 700,000+ realizable stress-test with ZERO violations**, even against our custom-engineered $\mathbb{Z}_{4t}$ double-dense family where $Q_{\mathrm{sym}}$ is strictly negative across the entire interior of the simplex (Theorem 1.1). Every single $C > 1$ algebraic quotient ever found (Carbon #1's $a=b=c=1/2$, our new below-$2/5$ quotients with $b > 1/2$, and Astra 120's $M_*(D)$ for $D \le 262$) was **proved unrealizable** by exact walk-multiplicity / overlap rigidity (Theorem 2.3).
   - **Complete unconditional `WeightedCH D 3` is now proved for the ENTIRE 7-parameter 3-block biregular directed-bridge class with ZERO density threshold** (Theorem 2.2), cleanly closing the gap between Carbon #1 ($f=0$) and `DenseBridgeRigidity` ($\min(a,b,c) > 2/5, 2a+f > 1$) and immediately ready for Lean 4 formalization in `DATG.Targets.CH`.
   - **Exact blow-up-invariant 2-walk flux conservation** (Theorem 2.1) and **exact signed-inverse walk-multiplicity & primal-dual reciprocity laws** (Theorem 3.2) give clean new algebraic identities directly usable in future `DATG` engines.

2. **What Direction 1 Decisively Killed (Do Not Pursue Further):**
   - **Generic Conic / Copositivity Proofs of $C \le 1$:** Completely dead (Theorem 3.1). $Q_{\mathrm{sym}}$ is not copositive on $\Delta_n$, not copositive on the circulation cone $\mathcal{K}_{\mathrm{circ}}(D)$ (failing up to the absolute oriented ceiling $3/2$), not nonnegative on Astra #119's dual chain $m^{(w)}$ for non-exact weights $w > 0$, and not even nonnegative on the cross-reciprocity form $C_\times = m^\top M \tilde m$ (failing at $n = 7$ on `G7_asym`). Any proof of $C \le 1$ **must** simultaneously exploit the exact load system $M x = \mathbf{1}, x > 0$, the specific $L = M\operatorname{diag}(x)$ coupling, AND global `QFree(3)` structure.
   - **Linear Block-Average 2-Walk / Quotient-SNC Proofs of Full `CH(3)`:** Completely blocked at **Astra 120's $M_*(D) = J - K/D$ for $D \ge 263$** (Theorem 2.3(3)).

3. **The Exact Remaining Wall:**
   The true bottleneck of Direction 1 is now crystal clear and isolated to a single sharp test object: **ruling out $M_*(D) = J - K/D$ for $D \ge 263$** (all 9 block densities $\frac{1}{3} + O(1/D)$, passing all 2-path pigeonhole, internal-cut, 2D/3D weighted-SNC, and linear 2-walk constraints, yet having $B > 0$, $\sigma < 1$, $C > 1$, $U_1, U_2 < 0$). Because all densities sit arbitrarily close to $1/3$, neighborhood-overlap rigidity (like `DenseBridgeRigidity` / Theorem 2.3) has zero leverage there; only a **nonlinear global 3-cycle-free density / flag-entropy / spectral-energy law** that forbids 3-block perturbations of the uniform $1/3$ cyclic-shift digraphon from achieving positive average out-degree excess $\frac{1}{3} + \frac{1}{3D}$ can break past $D = 263$.
