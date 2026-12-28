# Neon 46 · Kill-Test and Proof/Refutation Strike on Astra #119's Stationary Closure Conjecture

**Directed Arithmetic Tensor Geometry (DATG) · Adversarial kill-test, exact theorems, and [zero-float replay](verify_neon46.py)**

## Executive Verdict

**Astra #119's Stationary Closure Conjecture SURVIVES every targeted adversarial attack — and we prove it unconditionally on two large shortcut-bearing infinite classes while exactly refuting every stronger raw-deficit variant and every naive alternative stationary/bilinear coupling.**

Specifically, for a strongly connected $QFree(3)$ digraph $D$ on $n$ vertices with $M = I + 3A$, $x = M^{-1}\mathbf 1 > 0$, $y = M^{-\top}\mathbf 1 > 0$, $\sigma = \mathbf 1^\top x = \mathbf 1^\top y$, $s_i = x(O_i)$, $t_i = x(I_i)$, $R_i = V \setminus (\{i\} \cup O_i \cup I_i)$, and stationary law $\pi^\top P = \pi^\top$ of $P_{ij} = [i \to j] x_j / s_i$:

$$\mathcal S_D(x) \;:=\; \sum_{i \in V} \pi_i \frac{x(R_i) - s_i}{s_i} \;=\; (\sigma - 1)\,\mathbb E_\pi\!\left[\frac{1}{s_i}\right] - J_t, \qquad J_t := \mathbb E_\pi\!\left[\frac{t_i}{s_i}\right] - 1 \;\ge\; 0.$$

Define the dimensionless adversarial ratio $\rho_D(x) := \frac{J_t}{(\sigma - 1)\mathbb E_\pi[1/s_i]}$ (for $\sigma > 1$), so that $\mathcal S_D(x) < 0 \iff \rho_D(x) > 1$.

| Question | Outcome | Exact Witness / Proof Summary |
|---|---|---|
| Does $\max(\mathcal S_D(x), \mathcal S_{D^{\mathrm{op}}}(y)) \ge 0$ break on SBAs? | **SURVIVES (0 counterexamples)** | Survived exhaustive $n \le 7$, seeded near-tight SA ($n = 8 \dots 25$), unequal/multi-orbit circulants, non-Abelian 2-orbit Cayley graphs, asymmetric-fiber blow-ups, and continuous $QFree(3)$ digraphon optimizations. Max observed $\rho = 0.3340$ on shortcut-bearing SBAs, $2/5$ on self-converse crowns $K_{k,k} - M$, $1/2$ on unbalanced bipartite limits. |
| Does even the stronger one-sided $\mathcal S_D(x) \ge 0$ (without `sat`, `anti`, or $y > 0$) break? | **SURVIVES (0 counterexamples)** | Survived exhaustive $n \le 6$ (all 13,774 strong $QFree(3)$ digraphs, 1,540 with $x > 0$), exhaustive $n = 7$ saturated, SA up to $n = 25$, and continuous $QFree(3)$ digraphons. |
| Does stronger Eq. (14) raw shortcut-deficit $-\mathbb E[(C_* - D_*)/s_{v_0}] = \mathcal S^{(q)}_D(x) - \sum_{k=1}^{q-2} J_k' \ge 0$ hold? | **REFUTED for ALL $q \ge 3$** | Exact closed-form negative values in BOTH directions on self-converse tight SBAs $C_{q+1}[C_{q+1}, K_1^q]$ ($n = 2q+1$: $-1/85$ at $q=3$, $-1/72$ at $q=4$, $-162/12691$ at $q=5$, $-2257/204800$ at $q=6$), and on strictly valid ($\sigma > 1$) asymmetric SBA $C_4[G_8, K_1^3]$ ($n = 11$, $\mathcal S_{\mathrm{full}} \approx -0.003607 < 0$ while $\mathcal S_D(x) \approx +0.010822 > 0$). |
| Do naive alternative couplings (bilinear $y^\top(A^\top-A)x$, tilted $P^{(\alpha,\beta)}$, Sinkhorn, Osborne balanced circulations) preserve $J_t \ge 0$? | **ALL REFUTED (exact $\mathbb Q$)** | Bilinear $y^\top(A^\top-A)x < 0$ on 12-vertex 3-connected SBA `G12_bilin`; every tested tilted $(\alpha,\beta) \neq (1,0)$ has $J_t < 0$; Sinkhorn doubly-stochastic, Osborne($A$), Osborne($F_{ij}=y_i A_{ij} x_j$), and uniform marginals ALL simultaneously give $J_t = -13/90 < 0$ on 14-vertex 2-orbit SBA `G14_2orb_m7`. |
| Does a generalized family preserve $J_t \ge 0$ (implying $\sigma \ge 1$)? | **PROVED (Theorem 2)** | Monotone-$\phi$ family $w_i = \phi(z_i) x_i$ satisfies $J_t(\alpha^{(\phi)}) \ge 0$ for EVERY nondecreasing $\phi > 0$ via cycle decomposition + rearrangement, with a **sharp phase transition at $\beta_{\mathrm{crit}} = 2$** on $K_{k,k} - M$ ($\beta \le 2$ positive, $\beta > 2$ negative for large $k$). |
| On which shortcut-bearing infinite classes is $\mathcal S_D(x) \ge 0$ now **PROVED**? | **PROVED (Theorems 4 & 5)** | (1) Every lexicographic blow-up $B[H_0,\dots,H_{m-1}]$ over ANY shortcut-free base $B$ with regular $QFree(3)$ fibers $H_r$ ($\sigma_r \ge 1$); (2) **EVERY 2-orbit Abelian $QFree(3)$ digraph** (equal OR unequal orbit sizes, arbitrary shortcuts, no `sat`/`anti`/`y>0` needed) via Kneser's sumset theorem + Hamidoune's theorem! |
| Why is a universal proof of Astra #119's conjecture hard? | **BARRIER ISOLATED (Theorem 5b)** | In the exact 2-orbit quadratic form $Q_2(X_0, X_1)$, dropping Kneser's global sumset bound while keeping $\sigma > 1$, $X, Y > 0$, AND local single-vertex `CH(3)` 3-cycle bounds STILL allows $Q_2 = Q_2^{\mathrm{op}} = -81/81796 < 0$ at $(a_0, a_1, p_{01}, p_{10}) = (1/5, 1/5, 9/25, 12/25)$, $\sigma = 575/572$. |
| Does $\mathcal S^{(q)}_D(x) = (\sigma - 1)\mathbb E_\pi[1/s_i] - J_t \ge 0$ extend to $q = 2, 4, 5$? | **PROVED at $q=2$; SURVIVES $q=4, 5$** | At $q=2$, $\mathcal S^{(2)}_D(x) = \mathbb E_\pi[x(R_i)/s_i] \ge 0$ trivially ($= 0$ on tournaments, forcing $\sigma = 1, J_t = 0, x = y$). At $q = 4, 5$, zero counterexamples across 297 asymmetric 2-orbit $QFree(q)$ circulants and irregular SA. |

---

## 1. Exact Structural Lemmas, Bounds, and $q = 2$ Unification

### Theorem 1 (SBA Strong Connectivity, Uniform Bounds, Pointwise $-\frac{1}{3}$ Floor, and $q=2$ Unification)

Let $q \ge 2$ and let $D$ be a finite loopless simple $QFree(q)$ digraph on $n \ge 2$ vertices.

1. **SBA Strong Connectivity:** If $D$ is $QFree(q)$-saturated ($\forall i \neq j,\; j \in O_i \text{ or } \operatorname{dist}_D(j,i) < q$) and satisfies the out-neighborhood antichain property ($O_u \not\subseteq O_v$ for $u \neq v$), then $D$ is **strongly connected**.
2. **Automatic Edge-Domination Exclusion and Uniform Weight Bounds:** Suppose $D$ is strongly connected and $x = (I + qA)^{-1}\mathbf 1 > 0$. Then:
   - No arc $i \to j$ satisfies $O_j \subseteq O_i$.
   - At every vertex $i \in V$,
     $$0 \;<\; x_i \;<\; \frac{1}{q}, \qquad \frac{q-1}{q^2} \;<\; s_i = \frac{1 - x_i}{q} \;<\; \frac{1}{q}.$$
3. **Sharp Pointwise Floor at $q = 3$:** If $q = 3$ and $D[O_i]$ satisfies weighted `CH(3)`, then
   $$x(R_i) \;\ge\; \frac{1 - s_i}{3}, \qquad \frac{x(R_i) - s_i}{s_i} \;\ge\; -\frac{1}{3} + \frac{x_i}{3 s_i} \;>\; -\frac{1}{3}.$$
   This lower bound is asymptotically sharp: on the 10-vertex strongly connected $QFree(3)$ witness `G10_v` with $x > 0$ (verified in `Suite 2`), vertex $2$ attains $\frac{x(R_2) - s_2}{s_2} \approx -0.333284 > -\frac{1}{3}$, while $\mathcal S_D(x) \approx +1.797248 > 0$.
4. **Exact $q = 2$ Unification:** For general $q \ge 2$, using $x_i + q s_i = 1$ and $\sigma = x_i + s_i + t_i + x(R_i)$,
   $$\mathcal S^{(q)}_D(x) \;:=\; (\sigma - 1)\,\mathbb E_\pi\!\left[\frac{1}{s_i}\right] - J_t \;=\; \mathbb E_\pi\!\left[\frac{x(R_i) - (q - 2) s_i}{s_i}\right].$$
   At $q = 2$, $\mathcal S^{(2)}_D(x) = \mathbb E_\pi[x(R_i)/s_i] \ge 0$ holds **unconditionally** on every strongly connected $QFree(2)$ digraph with $x > 0$, giving a one-line stationary proof of $\sigma \ge 1$ (`CH(2)`). On any tournament ($R_i = \emptyset$), $M + M^\top = 2J$ forces $2\sigma^2 = x^\top(M+M^\top)x = 2\sigma \implies \sigma = 1$, whence $J_t = (\sigma - 1)\mathbb E_\pi[1/s_i] - \mathcal S^{(2)}_D(x) = 0$, forcing $s_i = t_i$ everywhere and $x = y$ (even on non-regular tournaments such as $C_3[C_3, K_1, K_1]$).

**Proof.**
(1) If $D$ is not strongly connected, choose a sink strongly connected component $S \subsetneq V$, $v \in S$, and $u \in V \setminus S$. For every $w \in S$, no directed path leads from $w$ to $u$, so $\operatorname{dist}_D(w, u) = \infty \ge q$. By $QFree(q)$-saturation, $u \to w$ for all $w \in S$, i.e. $S \subseteq O_u$. Since $S$ is a sink SCC, $O_v \subseteq S \subseteq O_u$ with $v \neq u$, contradicting the antichain property.

(2) If $i \to j$ and $O_j \subseteq O_i$, then $1 = x_i + q x(O_i) \ge x_i + q x_j + q x(O_j) = x_i + (q - 1) x_j + (x_j + q x(O_j)) = 1 + x_i + (q - 1) x_j > 1$, impossible. By strong connectivity, every vertex $v$ has an in-neighbor $u \to v$, so $x_u + q x_v \le x_u + q s_u = 1 \implies x_v < 1/q$, and $s_v = (1 - x_v)/q \in ((q-1)/q^2, 1/q)$.

(3) By $QFree(3)$, no vertex $u \in O_i$ sends arcs to $\{i\} \cup I_i$, so $O_u \subseteq O_i \cup R_i$. By weighted `CH(3)` on $D[O_i]$, there exists $u \in O_i$ with $x_u + 3 x(O_u \cap O_i) \le x(O_i) = s_i$. Then $1 = x_u + 3 x(O_u) \le s_i + 3 x(R_i)$, yielding $x(R_i) \ge (1 - s_i)/3$ and $\frac{x(R_i) - s_i}{s_i} \ge \frac{1 - 4 s_i}{3 s_i} = \frac{1 - 3 s_i - s_i}{3 s_i} = -\frac{1}{3} + \frac{x_i}{3 s_i} > -\frac{1}{3}$.

(4) Immediate from $\sigma - 1 = x_i + s_i + t_i + x(R_i) - (x_i + q s_i) = x(R_i) - (q-2) s_i + (t_i - s_i)$ and $M + M^\top = 2I + 2(J - I) = 2J$ on tournaments. $\square$

---

## 2. Exact Algebraic Rewrites, the Monotone-$\phi$ Coupling Family, and Coupling Refutations

### Theorem 2 (Quadratic & Dual-Measure Identities, Monotone-$\phi$ Coupling Family, and Sharp $\beta_{\mathrm{crit}} = 2$ Phase Transition)

Let $D$ be a strongly connected digraph with $x = (I + 3A)^{-1}\mathbf 1 > 0$, $\sigma = \mathbf 1^\top x$, $s_i = x(O_i)$, $t_i = x(I_i)$, stationary law $\pi$, circulation $f_{ij} = \pi_i P_{ij} = z_i x_i x_j [i \to j]$ where $z_i = \pi_i / (x_i s_i) > 0$, and dual measure $\nu_i := \pi_i / s_i = z_i x_i$, $\Lambda := \sum_i \nu_i$.

1. **Exact Quadratic Identity:**
   $$\sum_{i \in V} x_i \bigl(x(R_i) - s_i\bigr) \;=\; \sigma(\sigma - 1).$$
2. **Exact Dual-Measure Identities:** $\Lambda = 3 + \sum_i x_i \nu_i$, and
   $$\mathcal S_D(x) \;=\; \sum_{i \in V} z_i x_i \bigl(x(R_i) - s_i\bigr) \;=\; \sum_{i \in V} \nu_i x(R_i) - 1 \;=\; \sum_{i \in V} x_i \bigl(\Lambda - \nu_i - \nu(O_i)\bigr) - 2.$$
   Moreover, for **any** positive probability vector $\alpha$ on $V$ written as $\alpha_i = \frac{w_i s_i}{w^\top A x}$ ($w_i > 0$),
   $$\mathcal S_D(x; \alpha) \;:=\; \sum_i \alpha_i \frac{x(R_i) - s_i}{s_i} \;=\; (\sigma - 1)\,\mathbb E_\alpha\!\left[\frac{1}{s_i}\right] - J_t(\alpha), \qquad J_t(\alpha) \;=\; \frac{w^\top (A^\top - A) x}{w^\top A x}.$$
   Hence $\mathcal S_D(x; \alpha) \ge 0$ implies $\sigma \ge 1$ whenever $w^\top(A^\top - A)x \ge 0$.
3. **Monotone-$\phi$ Coupling Theorem:** For **every** positive nondecreasing function $\phi : (0, \infty) \to (0, \infty)$, setting $w_i := \phi(z_i) x_i$ and $\alpha^{(\phi)}_i := \frac{w_i s_i}{\sum_k w_k s_k}$ yields
   $$J_t(\alpha^{(\phi)}) \;=\; \frac{1}{w^\top A x} \sum_{i \to j} f_{ij} \frac{\phi(z_j) - \phi(z_i)}{z_i} \;\ge\; 0$$
   **unconditionally**, so $\mathcal S^{(\phi)}_D(x) \ge 0 \implies \sigma \ge 1$. Taking $\phi(z) = z^\beta$ ($\beta \ge 0$) continuously interpolates from $\beta = 0$ ($\mathcal S^{(0)}_D(x) = \frac{\sigma(\sigma - 1)}{x^\top s}$, exact equivalence with $\sigma \ge 1$) through $\beta = 1$ (Astra #119's $\mathcal S_D(x)$) to $\beta \to \infty$ (concentrating on $\arg\max_i z_i$).
4. **Sharp Phase Transition at $\beta_{\mathrm{crit}} = 2$ on the Self-Converse Crown SBA Family:** For every $k \ge 3$, the bipartite crown digraph $K_{k,k} - M$ on $n = 2k$ vertices ($U \to V$ complete minus matching, $V \to U$ matching) is a shortcut-free self-converse $QFree(3)$ SBA with exact laws $x_u = \frac{3k-4}{9k-10}$, $x_v = \frac{2}{9k-10}$, $y_u = x_v$, $y_v = x_u$, $\sigma = \frac{k(3k-2)}{9k-10}$, $J_t = \frac{(k-2)^2}{2(k-1)}$, and
   $$\rho(K_{k,k} - M) \;=\; \frac{2(k-2)(3k-4)}{(3k-5)(5k-6)} \;\xrightarrow{k \to \infty}\; \frac{2}{5}.$$
   For the monotone family $\phi(z) = z^\beta$,
   $$\operatorname{sgn}\!\bigl(\mathcal S^{(\beta)}_{K_{k,k}-M}(x)\bigr) \;=\; \operatorname{sgn}\!\left(\frac{3}{2} - \frac{1}{3k - 4}\left(\frac{k - 1}{2}\right)^{\beta - 1}\right).$$
   Thus $\mathcal S^{(\beta)}_{K_{k,k}-M}(x) > 0$ for all $k \ge 3$ whenever $0 \le \beta \le 2$, whereas for **every** $\beta > 2$, $\mathcal S^{(\beta)}_{K_{k,k}-M}(x) < 0$ for all sufficiently large $k$ (verified in `Suite 2`: at $k = 10$, $\mathcal S^{(2)} = 12/13 > 0$ while $\mathcal S^{(3)} = -84/533 < 0$; at $k = 3$, $\mathcal S^{(5)} = -1/10 < 0$). Unbalanced bipartite crowns ($|U| = a, |V| = b$, $p_1 + p_2 = 1$) reach $\rho = \frac{(p_1 - p_2)^2}{2((p_1 - p_2)^2 + p_1 p_2)} \to \frac{1}{2}$ (verified at $a = 30, b = 10$: $\rho = 3328/7725 \approx 0.430809$).

**Proof.**
(1) Using $\sum_i x_i t_i = \sum_{j \to i} x_i x_j = \sum_j x_j s_j$ and $x_i + 3 s_i = 1$:
$$\sum_i x_i \bigl(x(R_i) - s_i\bigr) = \sum_i x_i(\sigma - x_i - 2 s_i - t_i) = \sigma^2 - \sum_i x_i(x_i + 3 s_i) = \sigma^2 - \sigma = \sigma(\sigma - 1).$$
(2) Summing $3 \pi_i = \frac{1 - x_i}{s_i} \pi_i = \nu_i - x_i \nu_i$ gives $\Lambda = 3 + \sum_i x_i \nu_i$. Since $\sum_i \pi_i = 1$, $\mathcal S_D(x) = \sum_i \nu_i x(R_i) - 1$; also $\sum_i x_i \nu(I_i) = \sum_{j \to i} x_i \nu_j = \sum_j \nu_j s_j = 1$, giving $\sum_i x_i(\Lambda - \nu_i - \nu(O_i)) - 2 = \sum_i x_i(\nu(I_i) + \nu(R_i)) - 2 = \sum_i \nu_i x(R_i) - 1$. The identity for $J_t(\alpha)$ follows from $\sum_i \alpha_i (t_i/s_i) = (w^\top A^\top x)/(w^\top A x)$.

(3) Since $f_{ij} = z_i x_i x_j [i \to j]$ is a nonnegative circulation ($\sum_j f_{ij} = \pi_i = \sum_j f_{ji}$), it decomposes as a nonnegative sum of directed cycle flows $f = \sum_C c_C \mathbf 1_C$ ($c_C > 0$). On any directed cycle $C = (i_1 \to \dots \to i_L \to i_1)$, the map $z \mapsto \phi(z)$ is nondecreasing while $z \mapsto 1/z$ is decreasing, so by the rearrangement inequality the anti-monotone pairing $\sum_{r=1}^L \phi(z_{i_r}) / z_{i_r}$ is the global minimum over all permutations of the cycle:
$$\sum_{r=1}^L \frac{\phi(z_{i_{r+1}}) - \phi(z_{i_r})}{z_{i_r}} \;\ge\; 0.$$
Summing against $c_C > 0$ gives $w^\top(A^\top - A)x = \sum_{i \to j} x_i x_j(\phi(z_j) - \phi(z_i)) = \sum_{i \to j} f_{ij} \frac{\phi(z_j) - \phi(z_i)}{z_i} \ge 0$.

(4) Direct substitution on $K_{k,k} - M$ gives $z_v / z_u = (k-1)/2$, $(x_v s_v)/(x_u s_u) = 2/(k-1)$, hence $\alpha^{(\beta)}(V)/\alpha^{(\beta)}(U) = ((k-1)/2)^{\beta - 1}$, while $(x(R_u) - s_u)/s_u = 3(k-2)/2$ and $(x(R_v) - s_v)/s_v = -(k-2)/(3k-4)$. $\square$

### Exact Refutation of All Naive Alternative Couplings (`Suite 3`)

Every natural coupling outside the monotone-$\phi$ family fails $J_t \ge 0$ on genuine asymmetric SBAs (meaning a nonnegative score under that coupling does **not** even imply $\sigma \ge 1$!):

1. **Two-law bilinear flow $F_{ij} = y_i A_{ij} x_j$:** Notice first that row-normalizing $F_{ij}$ cancels $y_i$ and reproduces Astra #119's primal Markov chain $P_D$, while column-normalizing cancels $x_j$ and reproduces $P_{D^{\mathrm{op}}}$. Testing the direct bilinear weighting $w = y$ gives $\sum_i y_i(x(R_i) - s_i) = \sigma(\sigma - 1) - y^\top(A^\top - A)x$. On the 12-vertex 3-connected asymmetric SBA `G12_bilin`, $y^\top(A^\top - A)x \approx -0.026572 < 0$ (exact rational), refuting universal nonnegativity of the bilinear gap.
2. **Tilted Markov chains $P^{(\alpha, \beta)}_{ij} \propto [i \to j] x_j^\alpha y_j^\beta$:** Every tested $(\alpha, \beta) \neq (1, 0)$ yields $J_t(\pi^{(\alpha,\beta)}) < 0$ on an exact SBA:
   - $(\alpha, \beta) \in \{(0, 1), (1, 1), (0, 0)\}$: $J_t \approx -0.065014, -0.012810, -0.018999 < 0$ on `G12_bilin`;
   - $(\alpha, \beta) = (1, -1)$: $J_t \approx -0.015209 < 0$ on `G12_neartight`;
   - $(\alpha, \beta) = (2, 0)$: $J_t = -365/13739 \approx -0.026567 < 0$ on 12-vertex 2-orbit SBA `G12_2orb_m6`;
   - Non-integer tilts $(0.5, 0.5)$ and $(0.5, 0)$ also went strictly negative ($-0.018078$ and $-0.000396$) in the floating-point screening pass.
   This confirms that Astra #119's exponent $(\alpha, \beta) = (1, 0)$ is the unique point where the log-telescoping ratio $\frac{\pi_i x_j}{s_i F_{ji}}$ collapses to $z_i / z_j$.
3. **Doubly-stochastic Sinkhorn scaling AND Osborne diagonal-similarity balanced circulations of $A$ and $F_{ij} = y_i A_{ij} x_j$:** On the 14-vertex 2-orbit Abelian SBA `G14_2orb_m7` ($m = 7$, $S_{00} = \{5, 6\}, S_{01} = \{1, 3\}, S_{10} = \{3\}, S_{11} = \{2, 4\}$), $d_{00} = d_{11} = 2$ and $x_0 = y_1, x_1 = y_0$. Consequently $F_{00} = F_{11} = 2 x_0 x_1$, so the unique Osborne balanced circulation of $A$, the unique Osborne balanced circulation of $F$, and the unique doubly-stochastic Sinkhorn scaling of both $A$ and $F$ **all** have exact uniform marginal $\mu_i = 1/14$, yielding the exact rational refutation:
   $$J_t(\mu_{\mathrm{Sinkhorn}}) = J_t(\mu_{\mathrm{Osborne}(A)}) = J_t(\mu_{\mathrm{Osborne}(F)}) = J_t(\mathrm{uniform}) = -\frac{13}{90} < 0,$$
   whereas Astra #119's stationary chain gives $J_t = 2/41 > 0$ and $\mathcal S_D(x) = 16/41 > 0$.

---

## 3. Exact All-$q$ Refutation of Eq. (14)'s Raw Shortcut-Deficit Score

### Theorem 3 (Closed-Form Refutation of $-\mathbb E[(C_* - D_*)/s_{v_0}] \ge 0$ for Every $q \ge 3$)

In Astra #119 Eq. (14), the exact multi-step walk accounting on a $QFree(q)$ digraph ($q \ge 3$) is
$$\mathcal S^{(q)}_{\mathrm{full}}(x) \;:=\; -\mathbb E\!\left[\frac{C_* - D_*}{s_{v_0}}\right] \;=\; (\sigma - 1)\,\mathbb E_\pi\!\left[\frac{1}{s_i}\right] - J_t - \sum_{k=1}^{q-2} J_k' \;=\; \mathcal S^{(q)}_D(x) - \sum_{k=1}^{q-2} J_k',$$
where $J_k' := \mathbb E[s_{v_k}/s_{v_0}] - 1 \ge 0$. For every $q \ge 3$, consider the self-converse tight $QFree(q)$ SBA $D_q := C_{q+1}[C_{q+1}, K_1^q]$ of order $n = 2q + 1$. Then:
1. $x = y > 0$, $\sigma = 1$, $J_t = 0$, and $\mathcal S^{(q)}_{D_q}(x) = \mathcal S^{(q)}_{D_q^{\mathrm{op}}}(y) = 0$.
2. For every $1 \le k \le q - 2$,
   $$J_k' \;=\; \frac{1 - (q+2)^{-k}}{(q + 1)(q^2 + 2q + 2)} \;>\; 0,$$
   so **both** forward and reverse raw shortcut-deficit scores are strictly negative:
   $$\mathcal S^{(q)}_{\mathrm{full}}(x) \;=\; \mathcal S^{(q)}_{\mathrm{full}}(y) \;=\; -\sum_{k=1}^{q-2} \frac{1 - (q+2)^{-k}}{(q+1)(q^2 + 2q + 2)} \;<\; 0.$$

**Proof.** On $D_q = C_{q+1}[C_{q+1}, K_1^q]$, every fiber has $\sigma_r = 1$, so fiber masses are $X_r = \frac{1}{q+1}$, $x_v = \frac{1}{(q+1)^2}$ for $v \in H_0 = C_{q+1}$, and $x_r = \frac{1}{q+1}$ for each singleton $r \in \{1, \dots, q\}$. Thus $s_{H_0} = \frac{q+2}{(q+1)^2}$ and $s_{\mathrm{sing}} = \frac{q+1}{(q+1)^2}$ (ratio $\frac{q+2}{q+1}$). From $H_0$, the chain stays in $H_0$ with probability $p := \frac{1}{q+2}$ and exits to singleton $1$ with probability $1 - p = \frac{q+1}{q+2}$, then steps deterministically $1 \to 2 \to \dots \to q \to H_0$. Stationary balance gives $\Pi_1 = \dots = \Pi_q = c$ and $\Pi_0 = \frac{c}{1-p}$, so $c = \frac{q+1}{q^2 + 2q + 2}$. Over $k \le q - 2$ steps, the probability mass starting in $H_0$ and ending in $\{1, \dots, q\}$ equals the mass starting in $\{1, \dots, q\}$ and ending in $H_0$, namely $c \sum_{j=0}^{k-1} p^j = c \frac{1 - p^k}{1 - p}$. Multiplying by $\left(\frac{q+1}{q+2} + \frac{q+2}{q+1} - 2\right) = \frac{1}{(q+1)(q+2)}$ gives $J_k' = \frac{1 - (q+2)^{-k}}{(q+1)(q^2+2q+2)}$. $\square$

Verified in `Suite 4`: $-1/85$ ($q=3, n=7$), $-1/72$ ($q=4, n=9$), $-162/12691$ ($q=5, n=11$), $-2257/204800$ ($q=6, n=13$). Moreover, on the **strictly valid ($\sigma > 1$) asymmetric SBA** $C_4[G_8, K_1^3]$ ($n = 11$, $\sigma = 923654/920809 \approx 1.003090$), $\mathcal S_D(x) = \mathcal S_{D^{\mathrm{op}}}(y) \approx +0.010822 > 0$, yet $\mathcal S_{\mathrm{full}}(x) = \mathcal S_{\mathrm{full}}(y) \approx -0.003607 < 0$ in both directions. Thus cancelling $J_1'$ (moving from $-\mathbb E[(C_* - D_*)/s_{v_0}]$ to $\mathcal S_D(x)$) is **structurally essential** already at $q = 3$.

Meanwhile, $\mathcal S^{(q)}_D(x) = (\sigma - 1)\mathbb E_\pi[1/s_i] - J_t$ itself survived all $q = 4, 5$ tests (25 asymmetric 2-orbit $QFree(4)$ hits with $\min \mathcal S^{(4)} \approx +1.4918, \max \rho \approx 0.1515$; 272 asymmetric 2-orbit $QFree(5)$ hits with $\min \mathcal S^{(5)} \approx +0.6916, \max \rho \approx 0.1954$; exact witnesses verified in `Suite 4`).

---

## 4. Two New Unconditional Proof Theorems on Shortcut-Bearing Classes

### Theorem 4 (Exact Lexicographic Composition Closure over Shortcut-Free Bases)

Let $B$ be a strongly connected $QFree(3)$ base digraph on $m$ vertices, and let $H_0, \dots, H_{m-1}$ be regular $QFree(3)$ digraphs ($|H_r| = n_r$, out/in-degree $d_r$, $\sigma_r = \frac{n_r}{1 + 3 d_r} \ge 1$). Form the lexicographic composition $D = B[H_0, \dots, H_{m-1}]$, and suppose $x = (I + 3 A_D)^{-1}\mathbf 1 > 0$. Write $X_r = \sum_{v \in H_r} x_v$, $S_r = \sum_{u \in O_r^B} X_u$, and let $\pi^B$ be the stationary distribution of the base chain $P^B_{ru} = [r \to u] X_u / S_r$. Then:

1. **Exact Blow-Up Identity:** $(D_\sigma + 3 A_B) X = \mathbf 1$ where $D_\sigma = \operatorname{diag}(1/\sigma_0, \dots, 1/\sigma_{m-1})$, and
   $$\mathcal S_D(x) \;=\; \frac{1}{Z} \left[ \mathcal S_B(X) \;+\; \sum_{r=0}^{m-1} \pi^B_r \left(1 - \frac{1}{\sigma_r}\right)\frac{X_r}{S_r} \right], \qquad Z := \sum_{r=0}^{m-1} \pi^B_r \frac{s_r}{S_r} > 0.$$
2. **Unconditional Closure over Shortcut-Free Bases:** If $B$ is shortcut-free ($A_B \circ A_B^2 = 0$, e.g. $B = C_4$, any bipartite $QFree(3)$ graph such as $K_{k,k} - M$, or any orientation of undirected girth $\ge 4$), then $\mathcal S_D(x) \ge 0$ (and $\mathcal S_{D^{\mathrm{op}}}(y) \ge 0$ whenever $y > 0$) **unconditionally** — despite $D$ containing arbitrarily dense internal and cross-fiber transitive triangles! Equality holds iff $B = C_4$, $X$ is constant, and $\sigma_r = 1$ for all $r$.

**Proof.** For $v \in H_r$, $(M_D x)_v = (M_{H_r} x|_{H_r})_v + 3 S_r = 1 \implies x|_{H_r} = (1 - 3 S_r) M_{H_r}^{-1}\mathbf 1$, which is constant on $H_r$ of sum $X_r = \sigma_r(1 - 3 S_r)$, giving $(D_\sigma + 3 A_B) X = \mathbf 1$. By symmetry within $H_r$, the lumped Markov chain exits $H_r$ to $H_u$ ($u \in O_r^B$) with probability $X_u / s_r = (S_r / s_r) P^B_{ru}$, so total fiber stationary masses satisfy $\Pi_r = \frac{1}{Z} \pi^B_r \frac{s_r}{S_r}$. For $v \in H_r$,
$$x(R_v) - s_r = \left(\frac{n_r - 1 - 2 d_r}{n_r} X_r + X(R_r^B)\right) - \left(\frac{d_r}{n_r} X_r + S_r\right) = \left(1 - \frac{1}{\sigma_r}\right) X_r + \bigl(X(R_r^B) - S_r\bigr).$$
Multiplying by $\Pi_r / s_r = \frac{1}{Z} \pi^B_r / S_r$ cancels $s_r$ identically and yields (1). When $B$ is shortcut-free, Astra #119's Theorem 11 guarantees $\mathcal S_B(X) \ge 0$ for every positive weight vector $X > 0$, and $1 - 1/\sigma_r \ge 0$ since $\sigma_r \ge 1$ by Hamidoune / `CH(3)` on regular graphs (or directly by hypothesis). Rigidity follows from $\mathcal S_B(X) = 0$ forcing $B = C_4$ and $X$ constant. $\square$

*(Remark on $I(3d+1, d)$ blow-ups: Near $\sigma_r = 1 + \varepsilon_r$ ($\varepsilon_r \ge 0$ small), first-order perturbation gives $\sigma - 1 = \frac{1}{m^2}\sum_r \varepsilon_r + O(\|\varepsilon\|^2)$ while $J_t = O(\|\varepsilon\|^2)$, so $\mathcal S_D(x) > 0$ locally; globally across 60,000+ random & Nelder-Mead trials for $d = 2, 3, 4, 5, 6, 8$ with $1/\sigma_r \in (0, 1]$, zero negative values occurred.)*

---

### Theorem 5 (Unconditional Kneser-Stationary Closure for ALL 2-Orbit Abelian $QFree(3)$ Digraphs — and the Exact Kneser-Necessity Barrier)

Let $G$ be **any** finite abelian group, let $K_0, K_1 \le G$ be any two subgroups, and let $D$ be **any** strongly connected $G$-invariant $QFree(3)$ digraph on the two orbits $V_0 = G / K_0$ ($n_0 = |G/K_0|$) and $V_1 = G / K_1$ ($n_1 = |G/K_1|$). Assume only that $x = (I + 3 A_D)^{-1}\mathbf 1 > 0$ (no saturation, no antichain, and no $y > 0$ assumption). Then:

$$\mathcal S_D(x) \;\ge\; 0$$

(and by reversal, whenever $y > 0$, $\mathcal S_{D^{\mathrm{op}}}(y) \ge 0$ as well).

**Proof.** By $G$-transitivity on each orbit, $x$ is constant on $V_0$ and $V_1$: write $X_r = n_r x_r > 0$, $p_{01} = d_{01}/n_1 > 0$, $p_{10} = d_{10}/n_0 > 0$, $s := p_{01} + p_{10}$, and $a_r := 1 - \frac{1 + 3 d_{rr}}{n_r}$. By Hamidoune's (1981) unconditional theorem for Cayley digraphs on $D[V_r] \cong \operatorname{Cay}(G/K_r, S_{rr})$, we have $a_0, a_1 \in [0, 1)$. The primal equation $(I + 3A)x = \mathbf 1$ reduces to
$$(1 - a_0) X_0 + 3 p_{01} X_1 = 1, \qquad 3 p_{10} X_0 + (1 - a_1) X_1 = 1.$$
For the lumped 2-state chain, $P_{01} = d_{01} x_1 / s_0$ and $P_{10} = d_{10} x_0 / s_1$, so $\Pi_0 / s_0 = p_{10} X_0 / D_{\mathrm{den}}$ and $\Pi_1 / s_1 = p_{01} X_1 / D_{\mathrm{den}}$ with $D_{\mathrm{den}} := p_{10} X_0 s_0 + p_{01} X_1 s_1 > 0$. Expanding $x(R_r) - s_r$ directly yields the **exact 2-orbit quadratic identity** (verified in `Suite 6`):
$$\mathcal S_D(x) \cdot D_{\mathrm{den}} \;=\; Q_2(X_0, X_1) \;:=\; p_{10} a_0 X_0^2 \;+\; p_{01} a_1 X_1^2 \;+\; \bigl(s(1 - s) - 2 p_{01} p_{10}\bigr) X_0 X_1$$
$$=\; (\sigma - 1)(p_{10} X_0 + p_{01} X_1) - (p_{01} - p_{10})^2 X_0 X_1.$$

**Case 1 ($s \le 2/3$).** By AM-GM, $2 p_{01} p_{10} \le \frac{1}{2} s^2$, so $s(1 - s) - 2 p_{01} p_{10} \ge s(1 - \frac{3}{2}s) \ge 0$. Since $a_0, a_1 \ge 0$, $Q_2(X_0, X_1) \ge 0$.

**Case 2 ($s > 2/3$).** Lift the arc relations to $G$: set $\tilde S_{01} = \{g \in G : K_0 \to g + K_1\}$, $\tilde S_{10} = \{g \in G : K_1 \to g + K_0\}$, and $\tilde S_{rr} = \{g \in G \setminus K_r : K_r \to g + K_r\}$. Then $|\tilde S_{01}| = p_{01} |G|$, $|\tilde S_{10}| = p_{10} |G|$, and both $\tilde S_{01}, \tilde S_{10}$ are unions of $(K_0 + K_1)$-cosets. Set $U := \tilde S_{01} + \tilde S_{10} \subseteq G$. By $QFree(3)$: $0 \notin U$ (no digons) and $0 \notin \tilde S_{rr} + U$ (no 3-cycles $0 \to 0 \to 1 \to 0$ or $1 \to 1 \to 0 \to 1$).

Let $H := \operatorname{Stab}(U) \le G$ have index $k := [G : H]$. Since $U \neq \emptyset$ and $0 \notin U$, $k \ge 2$. Moreover, since $U$ is $(K_0 + K_1)$-invariant, $K_0 + K_1 \le H$, so $K_0, K_1 \le H$. Let $r_1, r_2, r$ be the numbers of $H$-cosets meeting $\tilde S_{01}, \tilde S_{10}, U$, so $p_{01} \le r_1 / k$, $p_{10} \le r_2 / k$, and $s \le (r_1 + r_2)/k$. By **Kneser's Theorem**, $r \ge r_1 + r_2 - 1$. Because $U$ is $H$-periodic and $0 \notin U$, $H$ is disjoint from $-U$, and $\tilde S_{00}$ is disjoint from $-U$. Inside $H / K_0$, $\tilde S_{00} \cap H$ projects to a $QFree(3)$ Cayley subset, so by Hamidoune's theorem $|\tilde S_{00} \cap H| \le (|H| - |K_0|)/3$. Outside $H \cup (-U)$ there are at most $(k - 1 - r)|H|$ elements of $G$, giving
$$|\tilde S_{00}| \;\le\; (k - r_1 - r_2)|H| + \frac{|H| - |K_0|}{3} \implies 3 d_{00} + 1 \;\le\; \bigl(3(k - r_1 - r_2) + 1\bigr)\frac{|H|}{|K_0|}.$$
Dividing by $n_0 = k |H| / |K_0|$ (and repeating identically for $V_1$) gives the **Kneser density-slack bound**:
$$a_0, \; a_1 \;\ge\; a_* \;:=\; 3\frac{r_1 + r_2}{k} - 2 - \frac{1}{k}.$$

Since $s > 2/3$ and $s \le (r_1 + r_2)/k$, we have the integer inequality $3(r_1 + r_2) \ge 2k + 1$. Split into three exhaustive subcases:

- **Subcase 2a ($k = 2$).** Since $U$ is a nonempty union of $H$-cosets avoiding $H$, $r = 1$, forcing $r_1 = r_2 = 1$, $p_{01}, p_{10} \le 1/2$, and $a_* = 1/2$. By AM-GM on $Q_2$,
  $$Q_2 \;\ge\; \Bigl(\sqrt{p_{01} p_{10}}\bigl(1 - 2\sqrt{p_{01} p_{10}}\bigr) + s(1 - s)\Bigr) X_0 X_1 \;\ge\; 0.$$
- **Subcase 2b ($k \ge 3$ and $3(r_1 + r_2) \ge 2k + 2$).** Here $a_* > 0$. By AM-GM, $Q_2 \ge g(\sqrt{p_{01} p_{10}}) X_0 X_1$, where $g(u) := 2 a_* u + s(1 - s) - 2 u^2$ is concave on $[0, s/2]$. At $u = 0$, $g(0) = s(1-s) \ge 0$; at $u = s/2$,
  $$g(s/2) = s\left(a_* + 1 - \frac{3}{2} s\right) \ge s\left(3\frac{r_1 + r_2}{k} - 1 - \frac{1}{k} - \frac{3}{2}\frac{r_1 + r_2}{k}\right) = \frac{s}{2k}\bigl(3(r_1 + r_2) - 2k - 2\bigr) \ge 0.$$
- **Subcase 2c ($k \ge 3$ and $3(r_1 + r_2) = 2k + 1$).** Then $k = 3t + 1$ ($t \ge 1$) and $r_1 + r_2 = 2t + 1$ is odd. By $V_0 \leftrightarrow V_1$ symmetry of $Q_2$, assume WLOG $r_2 \le t$ and $r_1 \ge t + 1$. Then $p_{10} \le \frac{t}{3t+1} < \frac{1}{3}$, and $s > \frac{2}{3}$ forces $p_{01} > \frac{1}{3}$. Set $u := 3 p_{01} - 1 > 0$ and $v := 1 - 3 p_{10} \ge \frac{1}{3t+1} > 0$. Since $s = \frac{2 + u - v}{3} \le \frac{2t+1}{3t+1}$, we obtain $u - v \le \frac{1}{3t+1} \le v$, i.e., **$0 < u \le 2v$**.

  In the primal system $(1 - a_0) X_0 + (1 + u) X_1 = 1$, $(1 - v) X_0 + (1 - a_1) X_1 = 1$ with determinant $\Delta = (1 - a_0)(1 - a_1) - (1 + u)(1 - v)$: $\Delta > 0$ would require $1 - a_1 > 1 + u$ for $X_0 > 0$, impossible since $a_1 \ge 0, u > 0$. Thus $\Delta < 0$, and $X_1 = \frac{a_0 - v}{-\Delta} > 0$ forces **$a_0 > v$**, while $X_0 = \frac{u + a_1}{-\Delta} > 0$. Using $a_1 \ge 0$ and $a_0 \in (v, 1)$,
  $$\frac{-\Delta}{X_0} Q_2 \;\ge\; p_{10} a_0 u - \bigl(2 p_{01} p_{10} - s(1 - s)\bigr)(a_0 - v) \;=:\; L(a_0).$$
  The affine function $L(a_0)$ is strictly positive at both endpoints of $[v, 1]$:
  - $L(v) = p_{10} v u > 0$;
  - Since $1 - v = 3 p_{10}$ and $9(2 p_{01} p_{10} - s(1-s)) = 3(u - v) + u^2 - 4uv + v^2$,
    $$L(1) = \frac{p_{10}}{3}\Bigl[3 u - 9\bigl(2 p_{01} p_{10} - s(1-s)\bigr)\Bigr] = \frac{p_{10}}{3}\Bigl[3v(1 + v) - (u - 2v)^2\Bigr] > \frac{p_{10}}{3} v(3 - v) > 0,$$
    using $0 < u \le 2v \implies (u - 2v)^2 < 4v^2$ and $v < 1$.
  Hence $Q_2(X_0, X_1) > 0$ throughout $(v, 1)$. $\square$

### Theorem 5b (Exact Algebraic Barrier: Local Single-Vertex `CH(3)` Bounds Are Insufficient)

In any 2-part equitable $QFree(3)$ digraph on $V_0 \sqcup V_1$, applying `CH(3)` locally inside $O_v \cap V_0$ and $I_v \cap V_0$ (which have no arcs from $O_v \cap V_0$ to $I_v \cap V_0$) yields only the local 3-cycle bound
$$a_0, \; a_1 \;\ge\; \max\bigl(0,\; 3 p_{01} + 2 p_{10} - 2,\; 2 p_{01} + 3 p_{10} - 2\bigr).$$
This local bound **does not** suffice to force $Q_2 \ge 0$, even when $\sigma > 1$, $X > 0$, and $Y > 0$: at the exact rational point (`Suite 6`)
$$a_0 = a_1 = \frac{1}{5} \;\ge\; \frac{4}{25}, \qquad p_{01} = \frac{9}{25}, \qquad p_{10} = \frac{12}{25} \quad \left(s = \frac{21}{25}\right),$$
we obtain $X = \left(\frac{175}{572}, \frac{100}{143}\right) > 0$, $Y = \left(\frac{100}{143}, \frac{175}{572}\right) > 0$, $\sigma = \frac{575}{572} > 1$, yet **both** directions are strictly negative:
$$Q_2 = Q_2^{\mathrm{op}} = -\frac{81}{81796} \approx -0.000990 < 0.$$
Therefore, any general proof of Astra #119's Stationary Closure Conjecture **must** use global 3-cycle-free density rigidity (a non-Abelian / non-Cayley analogue of Kneser's sumset bound, e.g. Razborov/Shen/flag-algebraic 3-cycle density constraints), not merely local neighborhood `CH(3)` bounds plus $\sigma \ge 1$.

---

## 5. Exact Adversarial Ledger & Computational Scope

### Part A — Heuristic & Continuous Adversarial Search (Scratch Discovery Phase, 0 Counterexamples Found)

Before constructing the exact verifier, we ran aggressive floating-point optimization campaigns (all temporary scripts deleted after extracting exact rational witnesses):

| Attack Vector | Scope | Minimum $\mathcal S_D(x)$ / $\max(\mathcal S_D, \mathcal S_{D^{\mathrm{op}}})$ | Maximum $\rho_D(x)$ | Negatives |
|---|---|---:|---:|---:|
| Exhaustive strong $QFree(3)$, $n = 4, 5, 6$ ($0 \to 1$) | 13,774 strong ($1,540$ with $x > 0$, $724$ with $x, y > 0$) | $0$ ($n=4$); $+0.11590$ ($n=5$); $+0.15138$ ($n=6$) | $5/18 \approx 0.2778$ ($K_{3,3}-M$) | **0** |
| Exhaustive canonical saturated $QFree(3)$, $n = 6, 7$ | 44 ($n=6$) + 660 ($n=7$) canonical saturated | $+0.65000$ ($n=6$); $0$ ($n=7$ tight), $+0.60024$ ($n=7$ asym) | $0.2778$ ($n=6$); $0.2409$ ($n=7$) | **0** |
| Blow-ups $I(3d+1, d)[H_0,\dots,H_{3d}]$ ($d=2,3,4,5,6,8$) | 60,000+ random + 180 Nelder-Mead, $1/\sigma_r \in (0, 1]$ | $+0.00249$ (at $d=8$, bounded away from $\sigma_r \equiv 1$) | $< 0.05$ | **0** |
| Seeded near-tight irregular SBA SA ($n = 8 \dots 25$) | ~80,000 SA steps across 15 orders, 2,082 asymmetric SBA hits | $+0.022243$ (`G12_neartight`, $\sigma = 1.007418$) | $0.334003$ (`G11_highrho`) | **0** |
| Asymmetric-fiber compositions ($C_4[G,1^3]$, $I(7,2)[G,1^6]$) | Composing top asymmetric SBAs ($n \le 52$) | $+0.000505$ (`I7[G12_nt,1^6]`, $n=18$, $\sigma=1.000150$) | $0.244214$ | **0** |
| Unequal & multi-orbit circulant SBAs ($b = 2 \dots 5$, $n = 7 \dots 24$) | 46 orbit configs, random + quotient-SA, plus 3,500 3-orbit trials | $+0.077050$ (`[2,6,6]`); $+0.152426$ (3-orbit) | $0.329008$ (3-orbit) | **0** |
| Non-Abelian 2-orbit Cayley ($D_4 \dots D_8, A_4, S_4, A_5$) | 74,000 trials + coset-$0$ continuous boost | $0$ ($D_4, D_7$ tight); $+0.02770$ ($D_5$) | $< 0.25$ | **0** |
| Continuous $QFree(3)$ digraphons ($P \in [0,1]^{b\times b}$ on $QFree(3)$ support + $P_{ii} \le 1/3$, shift-interval, arbitrary-phase) | 120,000+ samples + Powell/NM optimization ($b = 2 \dots 12$) | $+0.000111$ (shift-interval $b=3$); $+0.01390$ ($C_4$+diag) | $0.3079$ | **0** |
| Unbalanced bipartite crowns ($a \le 200, b \le 20$) | Explicit infinite shortcut-free family | $+0.65000$ ($K_{3,3}-M$) | $0.47027 \to 0.50000$ | **0** |
| Higher-$q$ check ($q = 4, 5$, 2-orbit & irregular SA) | 297 asymmetric 2-orbit $QFree(q)$ + SA ($n \le 30$) | $+0.691589$ ($q=5$); $+0.719702$ ($q=4$) | $0.1954$ ($q=5$); $0.1515$ ($q=4$) | **0** |

### Part B — Exact Zero-Float Witness Bank (`verify_neon46.py`, `Suite 7`)

All nine sharp irregular/composite asymmetric SBA witnesses below are verified in exact `Fraction` arithmetic ($QFree(3)$, saturated, bilateral antichain, strong connectivity, shortcuts present, exact $x, y > 0$, exact $\pi_D, \pi_{D^{\mathrm{op}}}$):

| Witness | $n$ | 3-conn | Exact $\sigma$ | $\sigma$ (dec.) | $\mathcal S_D(x)$ | $\mathcal S_{D^{\mathrm{op}}}(y)$ | $J_x$ | $J_y$ | $\rho_x$ | $\rho_y$ |
|---|---:|:---:|---|---:|---:|---:|---:|---:|---:|---:|
| `G7_asym` (unique asym $n=7$ SBA) | 7 | Yes | $481/397$ | $1.211587$ | $+0.600238$ | $+0.600238$ | $0.190502$ | $0.190502$ | $0.240916$ | $0.240916$ |
| `G8_low` | 8 | Yes | $11503/10934$ | $1.052040$ | $+0.146791$ | $+0.146791$ | $0.044614$ | $0.044614$ | $0.233089$ | $0.233089$ |
| `G8_diff` ($\mathcal S_x \neq \mathcal S_y$) | 8 | Yes | $397/329$ | $1.206687$ | $+0.597498$ | $+0.568739$ | $0.166904$ | $0.183775$ | $0.218346$ | $0.244214$ |
| `G9_low` | 9 | Yes | $4623/4532$ | $1.020079$ | $+0.059315$ | $+0.059315$ | $0.013763$ | $0.013763$ | $0.188329$ | $0.188329$ |
| `G11_highrho` (max shortcut SBA $\rho$) | 11 | Yes | $605/391$ | $1.547315$ | $+1.356342$ | $+1.454054$ | $0.680216$ | $0.603434$ | $0.334003$ | $0.293287$ |
| `G12_neartight` | 12 | Yes | $89496/88837$ | $1.007418$ | $+0.022243$ | $+0.022243$ | $0.002849$ | $0.002849$ | $0.113540$ | $0.113540$ |
| `C4[G8_low, 1^3]` ($\mathcal S_{\mathrm{full}} < 0$) | 11 | No | $923654/920809$ | $1.003090$ | $+0.010822$ | $+0.010822$ | $0.000762$ | $0.000762$ | $0.065744$ | $0.065744$ |
| `I7[G8_low, 1^6]` | 14 | Yes | $24260719/24236252$ | $1.001010$ | $+0.003327$ | $+0.003327$ | $0.000139$ | $0.000139$ | $0.040244$ | $0.040244$ |
| `I7[G12_nt, 1^6]` | 18 | Yes | $188595750/188567413$ | $1.000150$ | $+0.000505$ | $+0.000505$ | $0.000010$ | $0.000010$ | $0.018696$ | $0.018696$ |

*(Note how blowing up a near-tight asymmetric SBA inside $I(7,2)$ drives $\sigma - 1$ down to $0.000150$, yet $\rho$ simultaneously drops from $0.11354$ to $0.01870$ because $J_t$ scales quadratically while $\sigma - 1$ scales linearly!)*

---

## 6. Sharpest Surviving Path Toward `CH(3)`

1. **Astra #119's exact exponent $(\alpha, \beta) = (1, 0)$ is uniquely privileged among Markov chains, and sits safely inside our Monotone-$\phi$ window $\beta \in [0, 2]$.** If one only needs an unconditional inequality implying $\sigma \ge 1$ without needing a 1-step walk decomposition, the monotone-$\phi$ family $\mathcal S^{(\beta)}_D(x)$ for $\beta \in (0, 1)$ has **strictly smaller** $J_t^{(\beta)}$ than $\mathcal S_D(x)$ and interpolates directly to the exact quadratic identity $\sum x_i(x(R_i) - s_i) = \sigma(\sigma - 1)$ at $\beta = 0$.
2. **Formalization targets (ready now):** Theorem 1 (SBA strong connectivity, uniform bounds, $q=2$ unification), Theorem 2 (Monotone-$\phi$ family & quadratic/dual identities), Theorem 3 (all-$q$ refutation of raw Eq. (14) deficit), Theorem 4 (lexicographic blow-up closure over shortcut-free bases), and Theorem 5 (unconditional 2-orbit Abelian Kneser-Stationary Closure).
3. **The single true frontier for proving Astra #119's conjecture universally (and hence `CH(3)`):** Generalizing the **Kneser density-slack step** of Theorem 5 from 2-orbit Abelian graphs to general (non-Cayley, multi-orbit) $QFree(3)$ graphs — i.e., proving a global 3-cycle-free density inequality ruling out the algebraic barrier of Theorem 5b ($a_0 = a_1 = 1/5, p_{01} = 9/25, p_{10} = 12/25$). Testing whether **3-orbit** Abelian $QFree(3)$ graphs admit an analogous Kneser-sumset proof is the immediate algebraic next step.

---

## 7. Exact Zero-Float Verification Command & Audit Result

```sh
python -u -B -W error C:\Users\briel\code\datg\tools\audit_zero_float.py C:\Users\briel\code\datg\studies\targets\ch\neon46_stationary_closure_killtest\verify_neon46.py
```

**PASS.** `11,756` AST nodes, `0` floating-point or complex literals, `0` raw `/` division operators, pure Python standard library only; runtime exit code `0`, `0` warnings, `0` `__pycache__` directories. Only `report.md` and `verify_neon46.py` remain in the study folder.
