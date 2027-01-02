# Neon 181 · 2D Dense-Core ($|E| > a^2/3$, $K_4$-Containing) Attack on `3 P(q) ≤ h` & Astra 176 Eq. (15)

**Directed Arithmetic Tensor Geometry (DATG) · Dense-Core 2D Strike**  
**Exact Zero-Float Replay:** [`verify_neon181.py`](verify_neon181.py) (`8,183` AST nodes, `0` floats, `0` raw `/`, stdlib-only, `[AST PASS]` + `[RUN PASS]` under `python -u -B -W error tools/audit_zero_float.py`, exit `0`, `0` warnings, `0` `__pycache__`).  
**Frontier Baseline:** [Astra 176](../astra176_ch3_quantile_transport_and_ghost_push/report.md) · [Neon 177](../neon177_ch3_three_P_le_h_and_ghost/report.md) · [Neon 170](../neon170_ch3_tau_backbone_ordering/report.md).  
*No `.lean` files or `git` state were touched.*

---

## Honest Scorecard

Every mathematical claim below is strictly classified as **PROVED [All-$N$]**, **DISPROVED [Exact Witness]**, or **OPEN [Exact Barrier]**.

| # | Result / Mechanism | Front | Status | Exact Scope, Proof Summary, or Witness |
|---|---|---|---|---|
| **1.1** | **Targeted Dense-Core Adversarial Truth-Test ($|E| > a^2/3$, $K_4$-Containing, Strong)** | Front 1 | **0 Counterexamples** | Stress-tested strictly inside Neon 177's open core: $I(3d+1, d)[T_w]$ ($d \in \{1,2,3,4,5,7,10\}$, 3,000 skewed + hill-climb each), Two-TT ($3\times 3$ to $8\times 8$ + smooth/SA $(\phi,\psi)$ curves), Three-TT ($2^3$ to $5^3$), fractional/mixed kernels ($n \le 14$), circulants (`Circ11/13/14/16/17`), circular-arc maps $W_f$ ($N \le 24$ + smooth sine perturbations), and general dense SA ($n \le 16$). **0 violations**; hard ceiling $3 P(q)/h = 1$ attained on ALL $I(3d+1,d)[T_1]$ ($|E|/a^2 = \frac{1}{3} + \frac{1}{6(3d+1)}$), ALL $C_4^{(k)}[T_1]$, and non-regular `C_4[C_4, 1^3][T_x]` ($|E|/a^2 = \frac{47}{128} > \frac{1}{3}$). Targeted CP-SAT search for asymmetric $\sigma = 1$ witnesses certifies **INFEASIBLE** for non-Eulerian $d$-out-regular $Q\mathrm{Free}(3)$ on $n = 3d+1$ at $d = 4$ ($n=13$, `0.11s`) and $d = 5$ ($n=16$, `4.48s`), and weighted asymmetric $\sigma = 1$ at $n = 5, 6$. |
| **1.2** | **Refutation of Degree-Coupled Relaxation ($W(x,y) > 0 \implies d^-(x) + d^+(y) \le a$) & Two-TT $L^1$-Envelope Relaxation** | Front 1–2 | **DISPROVED [Exact Witness]** | (i) The $Q\mathrm{Free}(3)$ consequence $W(x,y) > 0 \implies d^-(x) + d^+(y) \le a$ does **not** imply `3 P(q) <= h`: the forward semicircle $W_{1/2}$ ($d^+ \equiv d^- \equiv \frac{1}{2}$) satisfies $d^- + d^+ \equiv 1$ everywhere yet has $P = \frac{1}{8}, h = 0$, and $\frac{9}{10} C_3[T_1]$ has $P = \frac{243}{400}, h = \frac{3}{10}$ (`Suite 4`). (ii) The Two-TT $L^1$ envelope $3 P(x + \min(\psi, G_\phi), u + \min(\phi, G_\psi)) \le \max(\|\psi - G_\phi\|_1, \|\phi - G_\psi\|_1)$ fails minimally at $N = 4$, $a = \frac{19}{10}, b = \frac{1}{10}$, $\phi = (0, \frac{1}{2}, \frac{7}{10}, \frac{19}{10})$, $\psi = (\frac{1}{40}, \frac{3}{40}, \frac{3}{50}, \frac{3}{40})$ with ratio $\mathbf{\frac{45}{19} > 2.368}$ while $P_{\mathrm{true}} = 0$ (`Suite 4`). |
| **2.1** | **Exact All-$d$ Fourier PSD Theorem for $I(3d+1, d)[T_w]$ & $C_4^{(k)}[T_w]$ in the Central Cone $\mathcal{C}_d$** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.1.** For every $d$-regular $Q\mathrm{Free}(3)$ digraph $G$ on $n = 3d + 1$ vertices, throughout the full-dimensional central simplex cone $\mathcal{C}_G = \{w \ge 0 : \max_i d_i \le \frac{W}{3} \le \min_i(d_i + w_i)\}$, $h(G[T_w]) - 3 P(G[T_w]) = w^\top M_G w$ with $M_G = \frac{1}{2} R + \frac{3}{2} A^\top A - \frac{d}{2} J$. For **$G = I(3d+1, d)$ (ALL $d \ge 1$)**, the exact Fourier eigenvalues of $M_G$ are $\lambda_0 = 0$ and $\lambda_k = \frac{1}{2} X_k(3 X_k - 1) > 0$ for all $k \in \{1, \dots, 3d\}$ (via the triple-angle identity $\sin(3\alpha) = 3\sin\alpha - 4\sin^3\alpha$), with exact spectral gap $\lambda_{\min}^+ = \frac{2\sin^2(\pi/(3d+1))}{(3 - 4\sin^2(\pi/(3d+1)))^2} \sim \frac{2\pi^2}{9(3d+1)^2}$ and $Q_1(w) = \frac{1}{2}\sum_{i \in \mathbb{Z}_4}(w_i - w_{i+1})^2$ at $d = 1$. For **ALL $C_4^{(k)}$ ($k \ge 1$)**, $M_{C_4^{(k)}} \succeq 0$ with $\lambda_{\min}^+ = 1$. Exact rational $LDL^\top$ PD certificates for $I(3d+1, d)$ ($d=1\dots 6$), $C_4[C_4]$, $C_4[I(7,2)]$, and $I(7,2)[C_4]$ (`Suite 2`). |
| **2.2** | **Universal Exact Cut-Excess Identity, FAS Bound $P(q) \le \beta(W)$, & CSS $\implies 2 P(q) \le h$ (+ Exact $\frac{2}{3}$ Barrier)** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.2.** On **every** kernel $W$ (mass $a$): (i) $\int_0^v (q(u) - u)\,du = \min_{|X| = v}(e(X \to \bar X) - h(X)) = e(L_v \to U_v) - h(L_v)$ (plus multi-bump cut law); (ii) for every linear ordering $\pi$, $d^+(\pi(x)) = x + b_\pi(x) - b_\pi^-(x) - u_\pi(x)$, giving **$P(q) \le \beta(W)$**. Hence every CSS-satisfying $Q\mathrm{Free}(3)$ kernel ($\beta \le \frac{1}{2} h$, including all of Neon 170's $\mathcal{C}_{\mathrm{CSS}}$!) obeys **$2 P(q) \le h$**. **Exact $\frac{2}{3}$ Barrier:** CSS alone cannot yield `3 P(q) <= h`, because on $C_4[T_1]$ and $C_4^{(k)}[T_1] \to C_4^\infty$, $\beta = \frac{1}{2} h$ is tight while $P = \frac{2}{3}\beta = \frac{1}{3} h$, whereas on $W_{1/3}$, $P = \beta = \frac{1}{3} h$ (`Suite 3`). |
| **2.3** | **Universal Monotonicity, Canonical $(\phi, \psi)$-Reduction for ALL Two-TT ($\chi(R) \le 2$) Kernels, & Binary Tail Vanishing** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.3.** (i) Adding arcs $W' \ge W$ to any kernel increases $3 P - h$ by at least $|E'| - |E|$. (ii) Every Two-TT $Q\mathrm{Free}(3)$ kernel on $T_a \sqcup T_b$ (including arbitrary fractional cross-kernels) is dominated in $3 P - h$ by a canonical $0/1$ $(\phi, \psi)$-kernel $P = \mathbf{1}_{x \ge \phi(u), u \le \psi(x)}$, $Q = \mathbf{1}_{x \le \phi(u), u \ge \psi(x)}$ with $h = \mathrm{Area}(R_{00}) + \mathrm{Area}(R_{11})$ and $\Omega_{00} = \{(x,u) : x + u < \min(d^+(x), d^+(u))\} \subseteq R_{00}$ (100% tight on $C_4[T_1]$). (iii) For every measurable binary interleaving $(A_+, B_+)$ ($\phi \in \{0, a\}, \psi \in \{0, b\}$), $y - F_A(y) - F_B(y) \le 0$ for all $y \ge \min(a, b)$ (`Suite 4`). |
| **2.4** | **Circular-Arc $W_f$ 3-Partite Zero-Leakage Reduction, Tight Composition Bound, & Tail-CDF Theorem $F(y) \ge y$ on $[\sqrt{2}-1, 1]$** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.4.** Every circular-arc $Q\mathrm{Free}(3)$ kernel $W_f$ ($f^-(f^-(f(x))) \le x + 1$, encompassing ALL $I(3d+1,d)[T_w]$, ALL $C_m[T_w]$, and ALL non-uniform $S^1$ circle measures) decomposes from any $x_0 \in S^1$ into a zero-leakage 3-partite cyclic transitive kernel $T_a \to T_b \to T_c \to T_a$ with nondecreasing $(p_A, p_B, p_C)$ obeying $p_C^-(p_B^-(p_A(x))) \le x$ and $h \ge \int_0^a p_B^-(p_A) + \int_0^b p_C^-(p_B) + \int_0^c p_A^-(p_C)$ (**100% exact equality** on $W_{1/3}$ and ALL $I(3d+1, d)[T_1]$!). Moreover, for **every** $W_f$, $F(y) \ge y$ on $[\frac{1}{2}, 1]$ (5-line single-gap proof), $F(y) \ge \frac{3y - 1}{1 - y} \ge y$ on $[\sqrt{2}-1, \frac{1}{2}]$ (disjoint orbit-gap proof), and $F(y) \ge \frac{1}{3}$ on $(\frac{1}{3}, \sqrt{2}-1)$ (`Suite 5`). |
| **3.1** | **Zero-Gap Bridge: `3 P(q) ≤ h` Directly Implies FULL `WeightedCH(G, 3)` & Unconditional `CH(3)`** | Front 3 | **PROVED [All-$N$]** | **Theorem 3.1.** (i) On any kernel $W$ of mass $a$ with $\delta = q(0)$, `3 P(q) <= h` directly forces $\delta \le a/3$ in 3 lines (NO Eq. (15) needed!). (ii) On any finite $G \in Q\mathrm{Free}(3)$ and $w \in \mathbb{R}_{\ge 0}^V$ ($W = \sum w_i$), if $w_i + 3 w(O_i) \ge W + \varepsilon$ ($\varepsilon \ge 0$) for all $i$, then **$3 P(G[T_w]) - h(G[T_w]) \ge \frac{4\varepsilon W + \varepsilon^2}{6}$**. Hence `3 P(G[T_w]) <= h(G[T_w])` implies **FULL `WeightedCH(G, 3)`** ($\min_i(w_i + 3 w(O_i)) \le W$) and exact finite `CH(3)` ($1 + 3\delta^+(G) \le n$) with **ZERO gap** (`Suite 1`). |
| **3.2** | **Exact Saturation Identity & First-Variation Eulerian Rigidity ($A^\top x = A x$)** | Front 3 | **PROVED [All-$N$]** | **Theorem 3.2.** Whenever $G \in Q\mathrm{Free}(3)$ satisfies $(I + 3 A) x = W \mathbf{1}$ ($x > 0, \sum x_i = W$), $3 P(G[T_x]) = h(G[T_x]) = \frac{W^2 - \|x\|_2^2}{6}$ identically, and $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}(3 P(G[T_{x+\varepsilon u}]) - h(G[T_{x+\varepsilon u}])) = 2\,u^\top (A^\top - A) x$ for $\mathbf{1}^\top u = 0$. Hence `3 P(q) <= h` **forces Eulerian balance $A^\top x = A x$ on every weighted-CH-tight $Q\mathrm{Free}(3)$ digraph** (proved directly for $d$-out-regular on $n = 3d+1$ for $d \le 3$ and certified via CP-SAT for $d = 4, 5$, `Suite 1`). |
| **3.3** | **Exact Astra 176 Eq. (15)/(17a) Root Accounting on $W_{1/3}$, $C_4^\infty$, & $I(3d+1, d)[W_{1/3}]$** | Front 3 | **PROVED [All-$N$]** | **Theorem 3.3.** Applying `3 P <= h` only *inside* the $3d$ sectors of Astra 176 Eq. (15) reduces it to $N g + F \le 6 L$ (forcing exact circle rigidity at $L = 0$, but leaving slack $6 L - F$ whenever $L > 0$). At every root $v$: $W_{1/3}$ hits exact $0 \le 0$; **$C_4^{(K)}[W_{1/3}] \to C_4^\infty$** has $H = \frac{1}{18}(1 - 16^{-K}), 3P = \frac{1}{45}(1 - 16^{-K}), L = \frac{2}{45}(1 - 16^{-K})$; and **$I(3d+1, d)[W_{1/3}]$** ($d \ge 1$) has $H = \frac{5d}{6}, 3P = \frac{d}{3}, L = \frac{2d}{3}$ — hitting the **exact universal ratio $\frac{\frac{3}{2}(H - 3P)}{6 L} = \frac{3}{16}$** across both families (`Suite 6`). |
| **O.1** | **Global `3 P(q) ≤ h` Outside $\mathcal{C}_d$ on $I(3d+1, d)[T_w]$, General $(\phi,\psi)$ Two-TT, Circular-Arc $F(y) \ge y$ on $(\frac{1}{3}, \sqrt{2}-1)$, & Unrestricted Dense $Q\mathrm{Free}(3)$** | Front 1–2 | **OPEN [Exact Barrier]** | Four sharply isolated frontiers: (i) extending Theorem 2.1's exact PSD proof outside $\mathcal{C}_d$ for $I(3d+1, d)[T_w]$ ($d \ge 2$); (ii) closing general $(\phi, \psi)$ Two-TT (and binary interleaving $P(A_+, B_+) \le P(C_4[T_w])$, where single adjacent swaps can decrease $P$ on intermediate bumps); (iii) closing circular-arc $F(y) \ge y$ on the narrow band $(\frac{1}{3}, \sqrt{2}-1)$ (verified via CP-SAT through $N = 28$ and 100k $k$-gap trials); (iv) unrestricted dense $K_4$-containing $Q\mathrm{Free}(3)$ kernels (strictly equivalent to or stronger than full `WeightedCH(G, 3)` by Theorem 3.1). |

---

## Front 1 · Dense-Core Truth-Test & Extremal Anatomy ($|E| > a^2/3$, $K_4$-Containing, Strong)

### 1.1 Adversarial Search Strictly Inside the Open Dense Core (`0` Violations)

Neon 177 reduced the open frontier of `3 P(q) <= h` strictly to strongly connected, $K_4$-containing, dense ($|E| > a^2/3$) $Q\mathrm{Free}(3)$ kernels. We hammered this exact core across seven distinct families before proving theorems:

1. **Unequal-Weight Dense Circulant Blowups $I(3d+1, d)[T_w]$ ($d \in \{1, 2, 3, 4, 5, 7, 10\}$):** Every $I(3d+1, d)[T_1]$ sits strictly in the dense core ($|E|/a^2 = \frac{1}{3} + \frac{1}{6(3d+1)} > \frac{1}{3}$) and contains $K_\infty$ transitive blocks. Across 3,000 heavily skewed Dirichlet/exponential/bimodal trials plus 1,500-step coordinate hill-climbing per $d$: **0 violations**, hard ceiling $3 P(q)/h = 1.0000000000$ uniquely at uniform weights.
2. **Complement-Bipartite (Two-TT, $\chi(R) \le 2$) Kernels:** Random greedy $3\times 3$ through $8\times 8$ cross matrices (pure and fractional, 4,500 weighted trials each + hill-climb), smooth decreasing curves $\phi, \psi$ on $[0, 1]^2$, and 2,500-step SA over arbitrary measurable $(\phi, \psi)$ on $N = 24$ with unequal $(a, b)$: **0 violations**, hard ceiling $3 P/h = 1.0000000000$. Exhaustive enumeration of $3\times 3$ and $4\times 4$ canonical $(\phi, \psi)$ finds 2 (on $3\times 3$) and 60 (on $4\times 4$) strongly connected edge-maximal non-$C_4$ Two-TT digraphs (e.g. $3\times 3$ `phi=(2,3,0), psi=(3,0,1)` with $P = \frac{3}{4}, h = 4, 3P/h = \frac{9}{16}$).
3. **Three-TT ($\chi(R) \le 3$) Dense Kernels:** $(2,2,2)$ through $(5,5,5)$ transitive-block kernels (2,000 trials each): **0 violations**, max $3 P/h = 1.0000000000$.
4. **General Dense SA ($n \in \{6, 8, 10, 12, 16\}$), Fractional/Mixed Kernels ($n \in \{6, 8, 10, 14\}$), & Circulants (`Circ11/13/14/16/17`):** **0 violations**; dense SA converges to $C_4[T_w]$-type density $|E|/a^2 = \frac{3}{8}$ with $\max 3 P/h = 0.9999968$.
5. **General Circular-Arc $Q\mathrm{Free}(3)$ Maps $W_f$ ($f^-(f^-(f(x))) \le x + 1$):** Smooth sine perturbations $f(x) = x + \frac{1}{3} + a\sin(2\pi x) - c$ ($N = 120$) and 2,000-step SA on $N \in \{10, 16, 24\}$: **0 violations**, max $3 P/h = 1.0000000000$.
6. **Targeted CP-SAT Hunt for First-Variation Counterexamples (Theorem 3.2):** By Theorem 3.2 below, *any* $Q\mathrm{Free}(3)$ digraph with $(I + 3 A) x = W \mathbf{1}$ ($x > 0, \sum x_i = W$) and $A^\top x \neq A x$ yields an immediate counterexample to `3 P(q) <= h`. OR-Tools CP-SAT certifies **INFEASIBLE** for non-in-regular $d$-out-regular $Q\mathrm{Free}(3)$ digraphs on $n = 3d + 1$ vertices at **$d = 4$ ($n = 13$, `0.11s`)** and **$d = 5$ ($n = 16$, `4.48s`)** (while $d = 1, 2, 3$ are excluded by a 3-line sink pigeonhole proof in Theorem 3.2), and **INFEASIBLE** for weighted asymmetric $\sigma = 1$ digraphs at $n = 5, 6$ ($w_i \in \{1 \dots 7\}$).

### 1.2 Exact Refutations of Two Natural 2D Relaxations (**DISPROVED [Exact Witness]**)

To ensure we never chase dead-end relaxations, we certify two exact counterexamples in `Suite 4`:
1. **Degree-Coupled Relaxation ($W(x, y) > 0 \implies d^-(x) + d^+(y) \le a$):** Every $Q\mathrm{Free}(3)$ kernel obeys $O_y \cap I_x = \varnothing$ whenever $W(x, y) > 0$, hence $d^-(x) + d^+(y) \le a$ (which immediately kills Neon 177's 1D witness $t = \frac{1}{7}, c_0 = \frac{2}{9}, c_1 = \frac{2}{5}$ where $d^- + d^+ = \frac{53}{45} > 1$). However, this degree-coupled condition alone does **not** imply `3 P(q) <= h`: the forward semicircle $W_{1/2}(x, y) = \mathbf{1}_{0 < (y - x)\bmod 1 < 1/2}$ has $d^+(x) \equiv d^-(x) \equiv \frac{1}{2}$, hence $d^-(x) + d^+(y) \equiv 1 = a$, yet $h = 0$ and $P(q) = \frac{1}{8} > 0$ ($3 P/h = \infty$). Similarly, $\frac{9}{10} C_3[T_1]$ has $P = \frac{243}{400}, h = \frac{3}{10}$ ($3 P/h = \frac{243}{40} > 1$).
2. **Two-TT $L^1$-Envelope Relaxation:** In a canonical Two-TT $(\phi, \psi)$-kernel (Theorem 2.3), $p(x) \le p^*(x) := \min(\psi(x), G_\phi(x))$, $q(u) \le q^*(u) := \min(\phi(u), G_\psi(u))$, and $h \ge \max(\|\psi - G_\phi\|_1, \|\phi - G_\psi\|_1)$ — both 100% tight on $C_4[T_1]$. Yet the decoupled bound $3 P(x + p^*, u + q^*) \le \max(L^1_A, L^1_B)$ is **FALSE**: on $N = 4$ uniform bins with $a = \frac{19}{10}, b = \frac{1}{10}$, $\phi = (0, \frac{1}{2}, \frac{7}{10}, \frac{19}{10})$, $\psi = (\frac{1}{40}, \frac{3}{40}, \frac{3}{50}, \frac{3}{40})$, we have $P^* = \frac{9}{1600}$, $L^1_A = \frac{57}{8000}$, $L^1_B = \frac{11}{1600}$, so **$3 P^* / \max(L^1_A, L^1_B) = \frac{45}{19} > 2.368$**, whereas the true $(\phi, \psi)$-kernel has $P_{\mathrm{true}} = 0$ (`Suite 4`).

---

## Front 2 · Genuine 2D $Q\mathrm{Free}(3)$ Proof Mechanisms in the Dense Core

### 2.1 Theorem 2.1 — Exact All-$d$ Fourier PSD Theorem for $I(3d+1, d)[T_w]$ & $C_4^{(k)}[T_w]$ (**PROVED [All-$N$]**)

#### Theorem 2.1
Let $G = (V, A)$ be any $d$-regular $Q\mathrm{Free}(3)$ digraph on $n = 3d + 1$ vertices with non-edge matrix $R = J - I - A - A^\top$, and define the real symmetric matrix
$$M_G \;:=\; \frac{1}{2} R + \frac{3}{2} A^\top A - \frac{d}{2} J \qquad (M_G \mathbf{1} = 0). \tag{1}$$
1. **Exact Central-Cone Identity:** For every weight vector $w \in \mathbb{R}_{\ge 0}^V$ ($W = \sum_i w_i$, $d_i = (A w)_i$) lying in the full-dimensional central cone
   $$\mathcal{C}_G \;:=\; \left\{w \in \mathbb{R}_{\ge 0}^V \;:\; \max_{i \in V} d_i \;\le\; \frac{W}{3} \;\le\; \min_{i \in V}(d_i + w_i)\right\},$$
   we have **exact algebraic equality**:
   $$\boxed{\; h\big(G[T_w]\big) - 3\,P\big(G[T_w]\big) \;=\; w^\top M_G w. \;} \tag{2}$$
   In particular, local validity of `3 P(G[T_w]) <= h(G[T_w])` around uniform weights is **equivalent** to $M_G \succeq 0$; when $A$ is normal, this is equivalent to $|\mu - \frac{1}{3}| \ge \frac{2}{3}$ for every non-trivial eigenvalue $\mu$ of $A$.
2. **All-$d$ Unconditional Positivity on $I(3d+1, d)[T_w]$ ($d \ge 1$):** For **every** $d \ge 1$ and $G = I(3d+1, d)$, the eigenvalues of $M_{I(3d+1, d)}$ are $\lambda_0 = 0$ and, for every $k \in \{1, \dots, 3d\}$ with $\theta_k = \frac{\pi k}{3d+1}$,
   $$\boxed{\; \lambda_k \;=\; \frac{1}{2}\,X_k\bigl(3 X_k - 1\bigr) \;>\; 0, \qquad X_k \;:=\; (-1)^{k-1}\frac{\sin(d\theta_k)}{\sin\theta_k}. \;} \tag{3}$$
   Thus **$3 P(I(3d+1, d)[T_w]) \le h(I(3d+1, d)[T_w])$ holds unconditionally for ALL $d \ge 1$ and ALL $w \in \mathcal{C}_d$**, with equality iff $w$ is uniform, exact minimum nonzero eigenvalue $\lambda_{\min}^+(Q_d) = \frac{2\sin^2(\pi/(3d+1))}{(3 - 4\sin^2(\pi/(3d+1)))^2} \sim \frac{2\pi^2}{9(3d+1)^2}$, and exact SOS $Q_1(w) = \frac{1}{2}\sum_{i \in \mathbb{Z}_4}(w_i - w_{i+1})^2$ at $d = 1$.
3. **All-$k$ Positivity on $C_4^{(k)}[T_w]$ ($k \ge 1$):** For every $k \ge 1$, $M_{C_4^{(k)}} \succeq 0$ with exact spectral gap $\lambda_{\min}^+ = 1$ (independent of $k$).

**Proof.**
**(1)** For $w \in \mathcal{C}_G$, every block degree interval $[d_i, d_i + w_i]$ contains $\frac{W}{3}$, so on $[0, \frac{W}{3}]$ no ramp flattens: $F(y) = \sum_{i=1}^n (y - d_i)_+$ is convex, and $F(\frac{W}{3}) = \sum_i (\frac{W}{3} - d_i) = \frac{n}{3} W - d W = \frac{W}{3}$ (since $A^\top \mathbf{1} = d\mathbf{1}$ and $n = 3d + 1$). Thus $y - F(y) \ge 0$ on $[0, \frac{W}{3}]$. For $y = \frac{W}{3} + t$ ($t > 0$), $F(\frac{W}{3} + t) = \frac{W}{3} + \sum_i \min(d_i + w_i - \frac{W}{3}, t)$: if any block has $d_i + w_i - \frac{W}{3} \ge t$, then $F(\frac{W}{3} + t) \ge \frac{W}{3} + t = y$; otherwise every block has flattened, so $F(\frac{W}{3} + t) = W \ge y$. Hence $P(G[T_w]) = \int_0^{W/3} (y - F(y))\,dy = \frac{W^2}{18} - \frac{1}{2}\sum_i (\frac{W}{3} - d_i)^2 = \frac{W^2}{18} - \frac{n}{18} W^2 + \frac{d}{3} W^2 - \frac{1}{2} w^\top A^\top A w = \frac{d}{6} W^2 - \frac{1}{2} w^\top A^\top A w$. Subtracting $3 P$ from $h(G[T_w]) = \frac{1}{2} w^\top R w$ gives (2). When $A$ is normal with eigenvalue $\mu$ on $\mathbf{1}^\perp$, $\lambda(M_G) = \frac{1}{2}(-1 - 2\operatorname{Re}\mu + 3|\mu|^2) = \frac{3}{2}(|\mu - \frac{1}{3}|^2 - \frac{4}{9}) \ge 0 \iff |\mu - \frac{1}{3}| \ge \frac{2}{3}$.

**(2)** For $G = I(3d+1, d)$ ($n = 3d + 1$), the $k$-th circulant eigenvalue of $A$ ($1 \le k \le 3d$) is $S_k = \sum_{s=1}^d e^{2 i s \theta_k} = e^{i(d+1)\theta_k}\frac{\sin(d\theta_k)}{\sin\theta_k}$, so $|S_k|^2 = \frac{\sin^2(d\theta_k)}{\sin^2\theta_k}$ and $1 + 2\operatorname{Re}(S_k) = \frac{\sin((2d+1)\theta_k)}{\sin\theta_k}$. Since $(2d + 1)\theta_k = \pi k - d\theta_k$, we have $\sin((2d + 1)\theta_k) = (-1)^{k-1}\sin(d\theta_k)$, giving $\lambda_k = \frac{1}{2}(3|S_k|^2 - (1 + 2\operatorname{Re}S_k)) = \frac{1}{2} X_k(3 X_k - 1)$ with $X_k = (-1)^{k-1}\frac{\sin(d\theta_k)}{\sin\theta_k}$. We prove $X_k \notin [0, \frac{1}{3}]$ for all $k \in \{1, \dots, 3d\}$:
- **$k = 3m$ ($1 \le m \le d$):** $d\theta_k = m\pi - \alpha$ with $\alpha := \frac{m\pi}{n} \in (0, \frac{\pi}{3})$, so $(-1)^{k-1}\sin(d\theta_k) = +\sin\alpha > 0$ while $\sin\theta_k = \sin(3\alpha) = \sin\alpha(3 - 4\sin^2\alpha) > 0$, giving $X_{3m} = \frac{1}{3 - 4\sin^2\alpha} > \frac{1}{3}$!
- **$k = 3m + 1$ ($0 \le m \le d - 1$):** Set $\alpha := \frac{(d - m)\pi}{n} \in (0, \frac{\pi}{3})$. Then $d\theta_k = m\pi + \alpha$ gives $(-1)^{k-1}\sin(d\theta_k) = +\sin\alpha > 0$, while $\theta_k = \pi - 3\alpha$ gives $\sin\theta_k = \sin(3\alpha) = \sin\alpha(3 - 4\sin^2\alpha) > 0$, so again $X_{3m+1} = \frac{1}{3 - 4\sin^2\alpha} > \frac{1}{3}$!
- **$k = 3m + 2$ ($0 \le m \le d - 1$):** $d\theta_k = (m + 1)\pi - \frac{(d + m + 1)\pi}{n}$ with $0 < d + m + 1 < n$, so $(-1)^{k-1}\sin(d\theta_k) = -\sin\frac{(d + m + 1)\pi}{n} < 0$, hence $X_{3m+2} < 0$!

Thus $\lambda_k > 0$ for **all** $k \in \{1, \dots, 3d\}$, with minimum over $\alpha = \frac{\pi}{n}$ ($k = 3, 3d - 2$).

**(3)** By induction on $k$, the non-trivial eigenvalues of $A(C_4^{(k)}) = A(C_4) \otimes J_{4^{k-1}} + I_4 \otimes A(C_4^{(k-1)})$ are either inherited from $C_4^{(k-1)}$ or equal to $4^{k-1}\lambda + \frac{4^{k-1}-1}{3}$ for $\lambda \in \{-1, i, -i\}$; every such eigenvalue obeys $|\mu - \frac{1}{3}| \ge \frac{2}{3}$ with $\min \lambda(M_{C_4^{(k)}}) = 1$ (from $\mu = \pm i$). Certified by exact rational $LDL^\top$ on $\mathbf{1}^\perp$ in `Suite 2`. $\blacksquare$

---

### 2.2 Theorem 2.2 — Universal Cut-Excess Identity, FAS Bound $P(q) \le \beta(W)$, & Exact $\frac{2}{3}$ CSS Barrier (**PROVED [All-$N$]**)

#### Theorem 2.2
Let $W$ be **any** oriented kernel on $[0, a)$ ($0 \le W \le 1$, $W + W^\top \le 1$).
1. **Exact Cut-Excess Identity:** For every $v \in [0, a]$, letting $L_v$ be the bottom-$v$ vertices by out-degree and $U_v = V \setminus L_v$,
   $$\boxed{\; \int_0^v \bigl(q(u) - u\bigr)\,du \;=\; e(L_v \to U_v) - h(L_v) \;=\; \min_{|X| = v}\Bigl(e(X \to \bar X) - h(X)\Bigr). \;} \tag{4}$$
   More generally, on any positive bump $(a_k, b_k)$ of $q(u) - u$ (with $A_k = L_{a_k}$, $X_k = L_{b_k} \setminus L_{a_k}$, $C_k = U_{b_k}$), $\int_{a_k}^{b_k}(q(u) - u)\,du = e(X_k \to C_k) - e(A_k \to X_k) - h(X_k) - m(A_k, X_k)$.
2. **Universal Ordering Identity & FAS Bound:** For every measure-preserving ordering $\pi$ of $[0, a)$ (forward = higher to lower rank), letting $b_\pi(x) = \int_x^a W(\pi(x), \pi(y))\,dy$, $b_\pi^-(x) = \int_0^x W(\pi(y), \pi(x))\,dy$, and $u_\pi(x) = \int_0^x U(\pi(x), \pi(y))\,dy$:
   $$d^+(\pi(x)) \;=\; x + b_\pi(x) - b_\pi^-(x) - u_\pi(x) \quad\Longrightarrow\quad \boxed{\; P(q) \;\le\; \beta(W). \;} \tag{5}$$
3. **CSS Consequence & Exact $\frac{2}{3}$ Barrier:** Every $Q\mathrm{Free}(3)$ kernel obeying Chudnovsky–Seymour–Sullivan ($\beta(W) \le \frac{1}{2} h(W)$, including Neon 170's entire iterated blowup closure $\mathcal{C}_{\mathrm{CSS}}$) unconditionally satisfies **$2 P(q) \le h(W)$**. However, CSS alone cannot close `3 P(q) <= h`:

| Extremizer | $P(q) / h$ | $\beta(W) / h$ | $P(q) / \beta(W)$ | Mechanism Tight? |
|---|---:|---:|---:|---|
| $W_{1/3}$ | $1/3$ | $1/3$ | $1$ | $P = \beta = h/3$ |
| $I(3d+1, d)[T_1]$ ($d \ge 1$) | $1/3$ | $\frac{d+1}{3d+1}$ | $\frac{3d+1}{3(d+1)}$ | Approaches $1$ as $d \to \infty$ |
| $C_4[T_1]$ & $C_4^{(k)}[T_1] \to C_4^\infty$ | $1/3$ | $1/2$ | $2/3$ | CSS tight ($\beta = h/2$), $P = \frac{2}{3}\beta$ |

**Proof.**
**(1)** Because $q$ is the nondecreasing rearrangement of $d^+$, $\int_0^v q(u)\,du = \min_{|X|=v}\int_X d^+(x)\,dx$, attained at $X = L_v$. For any $X$ of mass $v$, $\int_X d^+(x)\,dx = |E(X)| + e(X \to \bar X) = (\frac{v^2}{2} - h(X)) + e(X \to \bar X)$; subtracting $\frac{v^2}{2}$ gives (4). Subtracting (4) at $a_k$ from $b_k$ yields the multi-bump identity.
**(2)** For $y < x$, $W(\pi(x), \pi(y)) + W(\pi(y), \pi(x)) + U(\pi(x), \pi(y)) = 1$; integrating over $y \in [0, x)$ gives $f_\pi(x) + b_\pi^-(x) + u_\pi(x) = x$, so $d^+(\pi(x)) - x = b_\pi(x) - b_\pi^-(x) - u_\pi(x) \le b_\pi(x)$. By two-point exchange optimality of sorting for $\int (d(\pi(x)) - x)_+\,dx$, $P(q) \le \int_0^a (d^+(\pi(x)) - x)_+\,dx \le \int_0^a b_\pi(x)\,dx = \beta(\pi)$. Taking $\inf_\pi$ proves (5). Certified in `Suite 3`. $\blacksquare$

---

### 2.3 Theorem 2.3 — Universal Monotonicity, Canonical $(\phi, \psi)$-Reduction for ALL Two-TT Kernels, & Binary Tail Vanishing (**PROVED [All-$N$]**)

#### Theorem 2.3
1. **Universal Monotonicity Lemma:** For any two oriented kernels $W' \ge W$ on $[0, a)$ with added edge mass $E_+ = |E(W')| - |E(W)| \ge 0$, we have $3 P(q') - h(W') \ge 3 P(q) - h(W) + E_+$.
2. **Canonical $(\phi, \psi)$-Reduction for ALL Two-TT ($\chi(R) \le 2$) Kernels:** Let $W$ be **any** $Q\mathrm{Free}(3)$ kernel on $V = A \sqcup B$ where $A = T_a = [0, a)$ and $B = T_b = [0, b)$ are continuous transitive tournaments ($x_1 \to x_2$ for $x_1 > x_2$, $u_1 \to u_2$ for $u_1 > u_2$), with arbitrary measurable fractional cross-kernels $P(x, u) = W(x \to u)$ and $Q(u, x) = W(u \to x)$. Define
   $$\phi(u) := \operatorname{ess\,sup}\{x \in [0, a) : Q(u, x) > 0\}, \qquad \psi(x) := \operatorname{ess\,sup}\{u \in [0, b) : P(x, u) > 0\}.$$
   Then $W$ is dominated pointwise (hence with $\ge 3 P - h$) by the canonical $0/1$ $Q\mathrm{Free}(3)$ kernel
   $$\boxed{\; \widetilde P(x, u) = \mathbf{1}_{x \ge \phi(u),\ u \le \psi(x)}, \qquad \widetilde Q(u, x) = \mathbf{1}_{x \le \phi(u),\ u \ge \psi(x)}, \;} \tag{6}$$
   whose missing-pair set is $R_{00} \sqcup R_{11} = \{x < \phi(u), u < \psi(x)\} \sqcup \{x > \phi(u), u > \psi(x)\}$, satisfying the exact degree-detected lower bound $\Omega_{00} := \{(x, u) : x + u < \min(d^+(x), d^+(u))\} \subseteq R_{00}$ (100% tight on $C_4[T_1]$).
3. **Binary Two-TT Interleaving Tail Vanishing:** Whenever $\phi(u) \in \{0, a\}$ ($B_+ = \{\phi = a\}$ of mass $w_3$, $B_0$ of mass $w_2$) and $\psi(x) \in \{0, b\}$ ($A_+ = \{\psi = b\}$ of mass $w_1$, $A_0$ of mass $w_0$), we have $h = w_0 w_2 + w_1 w_3$ and **$y - F_A(y) - F_B(y) \le 0$ for all $y \ge \min(a, b)$**.

**Proof.**
**(1)** $W' \ge W \implies d'(x) \ge d(x) \implies q'(v) \ge q(v) \implies P(q') \ge P(q)$, while $h(W') = h(W) - E_+$.
**(2)** If $x < \phi(u)$, positive measure of $x_1 > x$ obeys $Q(u, x_1) > 0$; since $x_1 \to x$ in $A$, $Q\mathrm{Free}(3)$ forces $P(x, u) = 0$ a.e. If $x > \phi(u)$, $Q(u, x) = 0$ a.e. by definition of $\phi$. Symmetrically $u < \psi(x) \implies Q(u, x) = 0$ a.e. and $u > \psi(x) \implies P(x, u) = 0$ a.e. Conversely, $\widetilde P, \widetilde Q$ satisfy both triangle-exclusion rules ($Q(u, x_1) > 0 \implies x_1 \le \phi(u) \implies \forall x_2 < x_1,\ x_2 < \phi(u) \implies \widetilde P(x_2, u) = 0$, and symmetrically), so $\widetilde W$ is $Q\mathrm{Free}(3)$ and $\widetilde W \ge W$. For $(x, u) \in \Omega_{00}$, $x + u < d^+(x) \le x + \psi(x) \implies u < \psi(x)$ and $x + u < d^+(u) \le u + \phi(u) \implies x < \phi(u)$, so $(x, u) \in R_{00}$.
**(3)** For binary $(A_+, B_+)$, $F_A(y) = \min(y, a) - m_A(y)$ where $m_A(y) := \mu(A_+ \cap [(y - w_2)_+, y)) \le \min(w_1, w_2, (a + w_2 - y)_+)$, and $F_B(y) = \min(y, b) - m_B(y)$ where $m_B(y) \le \min(w_3, w_0, (b + w_0 - y)_+)$. For $a \le y \le b$: $y - F_A - F_B = m_A + m_B - a \le w_1 + w_0 - a = 0$ (and symmetrically for $b \le y \le a$). For $y \ge \max(a, b)$: if $y < a + w_2$ and $y < b + w_0$, then $m_A + m_B + y - a - b \le (a + w_2 - y) + w_3 + y - a - b = 0$; if $y \ge a + w_2$, then $m_A = 0$ and $m_B + y - a - b \le (b + w_0 - y)_+ + y - a - b \le 0$ (since $y \le a + b$ and $w_0 \le a$). Certified in `Suite 4`. $\blacksquare$

---

### 2.4 Theorem 2.4 — Circular-Arc 3-Partite Zero-Leakage Reduction & Tail-CDF Bounds (**PROVED [All-$N$]**)

Let $W_f$ be **any** circular-arc $Q\mathrm{Free}(3)$ kernel on $S^1 = \mathbb{R}/\mathbb{Z}$ (after reparametrizing by the vertex probability measure $\mu$): $W_f(x, y) = \mathbf{1}_{x < y < f(x)}$ (mod 1), where $f : \mathbb{R} \to \mathbb{R}$ is nondecreasing, $f(x + 1) = f(x) + 1$, $f(x) \ge x$, and $f^-(f^-(f(x))) \le x + 1$ ($f^-$ left-continuous). This class strictly contains ALL $I(3d+1, d)[T_w]$ ($d \ge 1$, arbitrary unequal $w \ge 0$), ALL $C_m[T_w]$ ($m \ge 4$), and ALL non-uniform probability measures on $S^1$ with $W_{1/3}$.

#### Theorem 2.4
1. **3-Partite Zero-Leakage Cyclic Reduction & Tight Composition Bound:** From any starting point $x_0 \in \mathbb{R}$, set $x_1 = f(x_0), x_2 = f^-(x_1)$, partitioning $S^1$ into $A = [x_0, x_1), B = [x_1, x_2), C = [x_2, x_0 + 1)$ of masses $a, b, c$. Then $W_f(A \to C) = W_f(B \to A) = W_f(C \to B) = 0$ (zero leakage), $A = T_a, B = T_b$, and filling any missing internal arcs of the DAG $C$ to $T_c$ preserves $Q\mathrm{Free}(3)$ and increases $3 P - h$. Writing $p_A : [0, a) \to [0, b]$, $p_B : [0, b) \to [0, c]$, $p_C : [0, c) \to [0, a]$ for the nondecreasing cross-degree functions, $Q\mathrm{Free}(3)$ is equivalent to $p_C^-(p_B^-(p_A(x))) \le x$, and
   $$\boxed{\; h \;=\; \int_0^a p_C^{-1} + \int_0^b p_A^{-1} + \int_0^c p_B^{-1} \;\ge\; \int_0^a p_B^-(p_A(x))\,dx + \int_0^b p_C^-(p_B(u))\,du + \int_0^c p_A^-(p_C(z))\,dz, \;} \tag{7}$$
   with **100% exact equality** on $W_{1/3}$ and ALL $I(3d+1, d)[T_1]$ ($d \ge 1$).
2. **Tail-CDF Theorem:** For $d(x) = f(x) - x$ and $F(y) = \mu(\{x \in [0, 1) : d(x) < y\})$:
   - **$y \in (\frac{1}{2}, 1]$:** $L_y = \{d(x) < y\}$ contains a single open gap of length $\ge y$, hence **$F(y) \ge y$**.
   - **$y \in [\sqrt{2} - 1, \frac{1}{2}]$:** **$F(y) \ge \frac{3y - 1}{1 - y} \ge y$**.
   - **$y \in (\frac{1}{3}, \sqrt{2} - 1)$:** **$F(y) \ge \frac{1}{3}$** (while CP-SAT through $N = 28$ and 100,000 continuous $k$-gap trials support $F(y) \ge y$ throughout $(\frac{1}{3}, 1]$).

**Proof.**
**(1)** Monotonicity of $f$ gives $f(x) \le f^-(x_1) = x_2$ on $A$, $f(x) \le f^-(x_2) \le x_0 + 1$ on $B$, and $f(x) \le f(x_0 + 1) = x_1 + 1$ on $C$, proving zero leakage. Filling $C$ to $T_c$ cannot create a $C_3$ because $A \to C$ and $C \to B$ are empty. Since $p_C^-(p_B^-(p_A(x))) \le x \iff p_B^-(p_A(x)) \le p_C^{-1}(x)$ (and cyclically), integrating yields (7).
**(2)** Let $S_y = \{x \in \mathbb{R} : f(x) - x \ge y\}$ and $L_y = \mathbb{R} \setminus S_y$.
- *For $y > \frac{1}{2}$:* If $S_y \neq \varnothing$, pick $x_0 \in S_y$. For every $t \in (x_0 + 1 - y, x_0 + y)$, $t < x_0 + y \le f(x_0) \implies f(t) \le f^-(f(x_0)) \le x_0 + 1 < t + y$, so $t \notin S_y$. Put $w_{\max} = \sup(S_y \cap [x_0, x_0 + 1 - y])$ and $z_{\min} = \inf(S_y \cap [x_0 + y, x_0 + 1))$ (or $x_0 + 1$ if empty). If $z_{\min} - w_{\max} < y$, choose $w \in S_y \cap [x_0, w_{\max}]$ and $z \in S_y \cap [z_{\min}, x_0 + 1)$ with $z - w < y$ (necessarily $w > x_0$). Then $w < x_0 + y \le f(x_0) \implies f^-(f(x_0)) \ge f(w) \ge w + y > z$, so $f^-(f^-(f(x_0))) \ge f(z) \ge z + y \ge x_0 + 2y > x_0 + 1$, contradiction. Thus $(w_{\max}, z_{\min}) \subseteq L_y$ has length $\ge y$, proving $F(y) \ge y$.
- *For $y \in (\frac{1}{3}, \frac{1}{2}]$:* Let $S = \overline{S_y}$ and $L = \mathbb{R} \setminus S$. If $L$ has a gap of length $\ge y$, then $F(y) \ge y$. Otherwise every gap of $L$ has length $< y$. Set $g(x) := \sup\{t + y : t \le x, t \in S_y\} \le f(x)$, pick $t_0 \in S$, and define $t_{k+1} := \sup(S \cap (-\infty, t_k + y])$. Then $t_k < t_{k+1} \le t_k + y$, the open gaps $G_{k+1} = (t_{k+1}, t_k + y) \subseteq L$ satisfy $t_{k+1} \ge t_{k-1} + y$ (since $t_{k+1} \in S$ cannot enter $G_k$), so all $G_k$ are **pairwise disjoint** subsets of $L$. By $g^-(g^-(g^+(t_k))) \le t_k + 1$, we have $t_{k+2} + y \le t_k + 1 \implies t_{k+2} - t_k \le 1 - y$. Summing over $k = 1, \dots, 2N$: $\sum_{k=1}^{2N} |G_k| = 2 N y - (t_{2N} - t_0)$ with $N y \le t_{2N} - t_0 \le N(1 - y)$. By 1-periodicity of $L$, $F(y) \ge \liminf_{N\to\infty}\frac{2 N y - (t_{2N} - t_0)}{t_{2N} - t_0} \ge \frac{2y}{1 - y} - 1 = \frac{3y - 1}{1 - y}$, which is $\ge y$ iff $y^2 + 2y - 1 \ge 0 \iff y \ge \sqrt{2} - 1$.
- *For $y > \frac{1}{3}$:* If $x, (x + y)^-, (x + 2y)^- \in S_y$, monotonicity gives $f^-(f^-(f(x))) \ge x + 3y > x + 1$, contradiction; integrating $\mathbf{1}_{S_y}(x) + \mathbf{1}_{S_y}(x+y) + \mathbf{1}_{S_y}(x+2y) \le 2$ over $S^1$ yields $F(y) \ge \frac{1}{3}$. Certified in `Suite 5`. $\blacksquare$

---

## Front 3 · Exact Bridge from `3 P(q) ≤ h` + Astra 176 Eq. (15) to Unconditional `CH(3)`

### 3.1 Theorem 3.1 — Zero-Gap Equivalence to FULL `WeightedCH(G, 3)` & Unconditional `CH(3)` (**PROVED [All-$N$]**)

#### Theorem 3.1
1. **Direct Continuous `CH(3)` (3-Line Proof, Zero Gap):** On **every** $Q\mathrm{Free}(3)$ kernel $W$ of mass $a$ with essential minimum out-degree $\delta := q(0)$, `3 P(q) <= h` directly implies $\delta \le a/3$ — **without invoking Astra 176 Eq. (15)**.
2. **Direct FULL `WeightedCH(G, 3)` with Explicit Quantitative Gap:** On **every** finite $Q\mathrm{Free}(3)$ digraph $G = (V, A)$ and **every** weight vector $w \in \mathbb{R}_{\ge 0}^V$ ($W = \sum_i w_i$), if $w_i + 3 w(O_i) \ge W + \varepsilon$ for all $i \in V$ (with $\varepsilon \ge 0$), then on the transitive-cell kernel $G[T_w]$,
   $$\boxed{\; 3\,P\big(G[T_w]\big) - h\big(G[T_w]\big) \;\ge\; \frac{4\varepsilon W + \varepsilon^2}{6}. \;} \tag{8}$$
   Consequently, `3 P(G[T_w]) <= h(G[T_w])` **unconditionally implies FULL `WeightedCH(G, 3)`** ($\min_i(w_i + 3 w(O_i)) \le W$) and, at $w = \mathbf{1}$, **exact finite `CH(3)`** ($1 + 3\delta^+(G) \le n$).

**Proof.**
**(1)** Since $q(v) \ge \delta$ for all $v \in [0, a)$, we have $h = \frac{a^2}{2} - \int_0^a q \le \frac{a^2}{2} - a\delta$ and $P(q) \ge \int_0^\delta (\delta - v)\,dv = \frac{\delta^2}{2}$. Hence $3 P(q) \le h \implies \frac{3}{2}\delta^2 \le \frac{a^2}{2} - a\delta \iff (3\delta - a)(\delta + a) \le 0 \implies \delta \le \frac{a}{3}$.
**(2)** Set $d_i := w(O_i) \ge \frac{W + \varepsilon - w_i}{3}$. Then
$$h\big(G[T_w]\big) = \frac{W^2 - \sum w_i^2}{2} - \sum w_i d_i \;\le\; \frac{W^2 - \sum w_i^2}{6} - \frac{\varepsilon W}{3}.$$
On $[0, \frac{W + \varepsilon}{3}]$, each block $i$ contributes $(y - d_i)_+ \le (y - \frac{W + \varepsilon - w_i}{3})_+$ to $F(y)$, so $\int_0^{(W+\varepsilon)/3} F(y)\,dy \le \sum_i \frac{1}{2}(\frac{w_i}{3})^2 = \frac{\sum w_i^2}{18}$. Hence
$$P\big(G[T_w]\big) \;\ge\; \int_0^{(W+\varepsilon)/3} \bigl(y - F(y)\bigr)\,dy \;\ge\; \frac{(W + \varepsilon)^2 - \sum w_i^2}{18}.$$
Multiplying by $3$ and subtracting the $h$-bound cancels $-\frac{\sum w_i^2}{6}$ identically, yielding (8). Certified in `Suite 1`. $\blacksquare$

---

### 3.2 Theorem 3.2 — Exact Saturation Identity & First-Variation Eulerian Rigidity (**PROVED [All-$N$]**)

#### Theorem 3.2
Let $G = (V, A) \in Q\mathrm{Free}(3)$ admit positive weights $x > 0$ ($\sum_i x_i = W$) satisfying $(I + 3 A) x = W \mathbf{1}$ (exact `WeightedCH(G, 3)` saturation). Then:
1. **Exact Saturation:** $3 P(G[T_x]) = h(G[T_x]) = \frac{W^2 - \|x\|_2^2}{6}$ identically (covering ALL $I(3d+1, d)[T_1]$, ALL $C_4^{(k)}[T_1]$, and non-regular `C_4[C_4, 1^3][T_x]` with $|E|/a^2 = \frac{47}{128} > \frac{1}{3}$).
2. **Exact First Variation & Eulerian Rigidity:** For any $u \in \mathbb{R}^V$ with $\mathbf{1}^\top u = 0$,
   $$\boxed{\; \left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \Bigl(3\,P\big(G[T_{x + \varepsilon u}]\big) - h\big(G[T_{x + \varepsilon u}]\big)\Bigr) \;=\; 2\,u^\top\bigl(A^\top - A\bigr) x. \;} \tag{9}$$
   Hence `3 P(q) <= h` **forces Eulerian balance $A^\top x = A x$ on every weighted-CH-tight $Q\mathrm{Free}(3)$ digraph** (and in particular forces every $d$-out-regular $Q\mathrm{Free}(3)$ digraph on $n = 3d + 1$ vertices to be $d$-in-regular — proved unconditionally for $d \in \{1, 2, 3\}$ since $|O_v| = d \le 3$ forces a sink $s \in O_v$ with $d \le |R_v| = 2d - d^-(v) \implies d^-(v) \le d$, and verified via CP-SAT for $d = 4, 5$).

**Proof.**
**(1)** Setting $\varepsilon = 0$ in Theorem 3.1 gives $h(G[T_x]) = \frac{W^2 - \|x\|_2^2}{6}$, $y - F(y) \ge 0$ on $[0, \frac{W}{3}]$ (by convexity of $F$ with $F(0) = 0, F(\frac{W}{3}) = \frac{W}{3}$), and $F(\frac{W}{3} + t) = \frac{W}{3} + \sum_i \min(\frac{2}{3} x_i, t) \ge \frac{W}{3} + t$ for all $t \in [0, \frac{2}{3} W]$, so $P(G[T_x]) = \frac{W^2 - \|x\|_2^2}{18}$.
**(2)** Scale to $W = 1$. Since $x > 0$, every interval $[d_i, d_i + x_i] = [\frac{1 - x_i}{3}, \frac{1 + 2 x_i}{3}]$ strictly contains $y_* = \frac{1}{3}$ and $F'(\frac{1}{3}^-) = n \ge 4 > 1$. For small $|\varepsilon|$, $y_*(\varepsilon)$ is the unique crossing near $\frac{1}{3}$ and $P(w) = \frac{y_*^2}{2} - \frac{1}{2}\sum_i (y_* - d_i)^2$. By the envelope theorem, $\frac{\partial P}{\partial d_i} = y_* - d_i = \frac{x_i}{3}$, so $3\,dP = x^\top A u = (A^\top x)^\top u$. Meanwhile $h(w) = \frac{1}{2} - \frac{1}{2}\|w\|_2^2 - w^\top A w$ has $dh = -(x + A x + A^\top x)^\top u$. Using $x + 3 A x = \mathbf{1}$ and $\mathbf{1}^\top u = 0$, $3\,dP - dh = (x + A x + 2 A^\top x)^\top u = (\mathbf{1} + 2(A^\top - A) x)^\top u = 2\,u^\top(A^\top - A) x$. Certified in `Suite 1`. $\blacksquare$

---

### 3.3 Theorem 3.3 — Exact Astra 176 Eq. (15) & Eq. (17a) Accounting: Why Global `3 P ≤ h` Beats Sector-Only Eq. (15) (**PROVED [All-$N$]**)

Suppose `3 P(q) <= h` holds on all $Q\mathrm{Free}(3)$ kernels. Contrast the two ways of deploying it:
- **Global deployment (Theorem 3.1):** Directly proves unconditional `CH(3)` and FULL `WeightedCH(G, 3)` with **ZERO gap** (bypassing Eq. (15) altogether).
- **Sector-only deployment inside Astra 176 Eq. (15) ($N g + F + \frac{3}{2}(H - 3 P) \le 6 L$):** Makes $H - 3 P \ge 0$ unconditionally, leaving $N g + F \le 6 L$. This immediately closes `CH(3)` whenever $6 L \le F$ (including exact circle rigidity at $L = 0$), **but** leaves a strict positive leakage slack on every non-circle extremizer under the root partition $(O_v, R_v, I_v)$ (`Suite 6`):

| Extremizer (at every root $v$, $g = 0, B_0 = 0$) | $H(v)$ | $3 P(v)$ | $H(v) - 3 P(v)$ | $L(v)$ | $\frac{3}{2}(H - 3 P)$ | $6 L(v)$ | Exact Ratio $\frac{\frac{3}{2}(H - 3P)}{6 L}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $W_{1/3}$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | Tight ($0 = 0$) |
| $C_4^{(K)}[W_{1/3}]$ ($K \ge 1$) | $\frac{1 - 16^{-K}}{18}$ | $\frac{1 - 16^{-K}}{45}$ | $\frac{1 - 16^{-K}}{30}$ | $\frac{2(1 - 16^{-K})}{45}$ | $\frac{1 - 16^{-K}}{20}$ | $\frac{4(1 - 16^{-K})}{15}$ | **$\mathbf{\frac{3}{16}}$** |
| $C_4^\infty$ ($K \to \infty$) | $\frac{1}{18}$ | $\frac{1}{45}$ | $\frac{1}{30}$ | $\frac{2}{45}$ | $\frac{1}{20}$ | $\frac{4}{15}$ | **$\mathbf{\frac{3}{16}}$** |
| $I(3d+1, d)[W_{1/3}]$ (all $d \ge 1$, mass $3d+1$) | $\frac{5d}{6}$ | $\frac{d}{3}$ | $\frac{d}{2}$ | $\frac{2d}{3}$ | $\frac{3d}{4}$ | $4d$ | **$\mathbf{\frac{3}{16}}$** |

In both $C_4^\infty$ and every $I(3d+1, d)[W_{1/3}]$, $O_v$ and $I_v$ are complete transitive chains attaining $h = 3 P$, while $R_v$ has $P(R_v) = 0$ identically, producing the exact universal ratio $\frac{3}{16}$ and strict leakage slack $6 L - \frac{3}{2}(H - 3 P) > 0$.

---

## Reproduction

From `C:\Users\briel\code\datg`:
```bash
python -u -B -W error tools/audit_zero_float.py studies/targets/ch/neon181_ch3_2d_dense_core_3P_le_h/verify_neon181.py
```
Expected output: `[AST PASS]` (`8,183` AST nodes, `0` floats, `0` `/`, stdlib-only), all 6 suites pass, `[RUN PASS]` (`exit 0`, `0` warnings, `0` `__pycache__`).
