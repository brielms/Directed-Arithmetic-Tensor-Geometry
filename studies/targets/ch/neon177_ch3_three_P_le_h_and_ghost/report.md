# Neon 177 · Quantile-Area Inequality `3 P(q) ≤ h` (Sharp Discrete Refutation, Universal & Cycle-Blowup Proofs, $\mathcal{L}_{\mathrm{sink}}$-Tail Barrier) & Astra 120 Ghost Rigidity Past $D = 1052$

**Directed Arithmetic Tensor Geometry (DATG) · Strike 1**  
**Exact Zero-Float Replay:** [`verify_neon177.py`](verify_neon177.py) (`7,351` AST nodes, `0` floats, `0` raw `/`, stdlib-only, `[AST PASS]` + `[RUN PASS]` under `python -u -B -W error tools/audit_zero_float.py`, exit `0`, `0` warnings, `0` `__pycache__`).  
**Frontier Baseline:** [Astra 176](../astra176_ch3_quantile_transport_and_ghost_push/report.md) · [Neon 170](../neon170_ch3_tau_backbone_ordering/report.md) · [Neon 172](../neon172_ch3_coupled_outnbhd_hereditary/report.md).  
*No `.lean` files were edited.*

---

## Honest Scorecard

Every result below is strictly classified as **PROVED [All-$N$]**, **DISPROVED [Counterexample]**, or **OPEN [Exact Barrier]**.

| # | Result / Mechanism | Front | Status | Exact Scope, Proof Summary, or Witness |
|---|---|---|---|---|
| **1.1** | **Naive Uncentered Discrete Form $3 \sum_{k=0}^{n-1} (d_{(k)} - k)_+ \le \binom{n}{2} - |E|$** | Front 1 | **DISPROVED [Counterexample]** | Fails minimally at **$n = 4$** on $C_4$ ($P_{\mathrm{disc}} = 1,\ h_f = 2,\ h_f / P_{\mathrm{disc}} = 2 < 3$), on $C_4[T_2]$ ($n = 8,\ 3/8$), and on every $C_4[T_k]$ with $k \not\equiv 0 \pmod 3$. Sharp discrete ratio $h_f / P_{\mathrm{disc}} = 2$ is attained by every transitive chain of $m$ copies of $C_4$ ($n = 4m$, `Suite 1`). The exact continuous-kernel inequality `3 P(q) <= h` implies both the transitive-cell bound $3 P_{\mathrm{trans}}(G) \le h_f(G)$ and the centered discrete bound $3 \sum_{d_{(k)} > k}(d_{(k)} - k - \tfrac{1}{2}) \le h_f(G)$, which survive all `31,109` $Q\mathrm{Free}(3)$ digraphs ($n \le 5$), unequal-weight blowups, fractional kernels ($n \le 8$), non-uniform $S^1$ measures, and SA sweeps through $n = 28$ with **0 violations**. |
| **1.2** | **Universal Quantile-Mean Inequality $P(q) \le \bar d^2 / 2$, Density Threshold $\bar d \le a/3$, All Shortcut-Free Kernels, & All Weighted $K_4$-Free Digraphs (incl. Weighted $I(7,2)$)** | Front 1 | **PROVED [All-$N$]** | **Theorem 1.2.** For *every* nondecreasing $q : [0, a) \to [0, a]$ with mean $\bar d = \frac{1}{a}\int_0^a q$: $P(q) \le \bar d^2 / 2$ (10-line 2-level extreme-point proof). Consequently: (i) *every* kernel with $|E| \le \frac{1}{3} a^2$ ($\bar d \le a/3,\ h \ge a^2/6$) obeys $3 P(q) \le h$; (ii) **all shortcut-free $Q\mathrm{Free}(3)$ kernels** obey $8 P(q) \le 3 h$ (via Mantel/Turán $|E| \le a^2/4$); (iii) **all $K_4$-free weighted $Q\mathrm{Free}(3)$ digraphs** (independent cells, arbitrary weights $w \ge 0$, covering all weighted $I(7, 2)$) obey $3 P(q) \le h$ via Motzkin–Straus $|E|_w \le W^2/3$ (`Suite 2`). |
| **1.3** | **Subadditivity Under Lexicographic Substitution & Unconditional SCC Reduction** | Front 1 | **PROVED [All-$N$]** | **Theorem 1.3.** For any base kernel $B$ with block masses $w_0, \dots, w_{m-1}$ and any internal kernels $K_0, \dots, K_{m-1}$: $h(B[K]) = h(B[T_w]) + \sum_i h(K_i)$ and $P(B[K]) \le P(B[T_w]) + \sum_i P(K_i)$ (4-line quantile-coupling proof). Hence $\mathcal{C}_{3P \le h}$ is closed under arbitrary iterated lexicographic blowups, and reduces unconditionally to **strongly connected** kernels ($P(B[T_w]) = 0$ for every DAG $B$). |
| **1.4** | **Exact `3 P(q) ≤ h` for ALL Unequal-Fiber Cycle Blowups $C_m[K_0, \dots, K_{m-1}]$ ($m \ge 4$)** | Front 1 | **PROVED [All-$N$]** | **Theorem 1.4.** Via dual CDF integration $P(q) = \int_0^a (y - F(y))_+\,dy$ and an 8-line arc-telescoping lemma ($F(y) \ge y$ for all $y \ge m_1 + m_2$): (i) for **$m = 4$**, exact closed form $P(C_4[T_w]) = m_1 m_2 - \frac{1}{4}(m_1+m_2-m_3)_+^2 - \frac{1}{12}(m_1+m_2+m_3-2m_4)_+^2$ and exact SOS slack $m_1 m_4 + m_2 m_3 - 3 P = b^2 + bc + c^2 + cd + d^2 \ge 0$ in Regime 3 (zero-slack iff $w_0=w_1=w_2=w_3$); (ii) for **all $m \ge 5$**, $3 P(C_m[T_w]) \le 3 m_1 m_2 \le 3 m_2^2 \le h(C_m[T_w])$. Coupled with Theorem 1.3, this proves `3 P(q) <= h` for all unequal-weight $C_m[K_0, \dots, K_{m-1}]$ ($m \ge 4$, $K_i \in \mathcal{C}_{3P \le h}$), including all 16 mixed `C`/`T` interiors of $C_4$ and all $C_4^{(k)} \to C_4^\infty$ (`Suite 3`). |
| **1.5** | **Refutation of Abstract $\mathcal{L}_{\mathrm{sink}}$-Tail Relaxation of `3 P(q) ≤ h`** | Front 1 | **DISPROVED [Counterexample]** | Extending Astra 176 §1.3: every locally acyclic $Q\mathrm{Free}(3)$ kernel obeys the hereditary $\mathcal{L}_{\mathrm{sink}}$ upper-tail bound $(a - v)(q(v) - v)_+ \le 2\min(h, H(v))$ for all $v \in [0, a)$. Yet the exact 2-step rational profile $t = \frac{1}{7},\ c_0 = \frac{2}{9},\ c_1 = \frac{2}{5}$ on $[0, 1)$ satisfies this stronger tail bound everywhere ($H(0) = \frac{79}{630},\ H(t) = \frac{36}{245},\ \frac{2}{9} < \frac{79}{315},\ \frac{54}{245} < \frac{79}{315}$) plus all Astra 176 (16) constraints, while $P(q) = \frac{86}{1575}$ and **$3 P(q) - H(0) = +\frac{121}{3150} > 0$** (`Suite 4`). |
| **2.1** | **Symmetric Bilinear Variance: Pushing $Z$- and $Y$-Disjointness to $D = 1410$ and $D = 1258$** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.1.** Using both RLT corners of $\iint_R K_1 K_2 \ge \frac{\alpha^2 \gamma^2}{1 - \beta}$ on Astra 120's $M_*(D)$ forces positive disjoint-row measure simultaneously on $X$ for $263 \le D \le 1451$ (Astra 176), on **$Z$ for $263 \le D \le 1410$** ($+256$ past Branch 1's $1154$), and on **$Y$ for $263 \le D \le 1258$** ($+169$ past Branch 1's $1089$). All three non-overlap graphs $G_\perp^{(X)}, G_\perp^{(Y)}, G_\perp^{(Z)}$ are unconditionally **triangle-free** for all $D \ge 263$ (`Suite 5`). |
| **2.2** | **9-Block Simultaneous Disjointness (6-Way on $G_\perp^{(X)}$, 5-Way on $G_\perp^{(Z)}$) & Induced $Y$-Missing-Pair Rectangles** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.2.** Complete census of all 5 positive-excess 3-cycles and all 54 forward/backward overlap rules shows: every $(x, x') \in G_\perp^{(X)}$ is **6-way disjoint** ($O_Y, I_Z, I_Y, I_X, O_Z$ disjoint and $x \not\sim_X x'$); every $(z, z') \in G_\perp^{(Z)}$ is **5-way disjoint** ($I_Y, O_X, O_Y, I_X$ disjoint and $z \not\sim_Z z'$) and forces an empty internal-$Y$ rectangle $(B_z \cap O_Y(z')) \times (B_{z'} \cap O_Y(z))$ of sides $\ge \frac{177}{3D}$ and side-sum $\ge \frac{D + 124}{3D}$ (`Suite 5`). |
| **2.3** | **$D \ge 1052$ Residual-Strip Checkerboard Rigidity & Multi-Cycle Propagation** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.3.** Past $D = 1052 = 4 \times 263$ ($a + b = \frac{3}{4}$), every unrelated $(x, x') \in G_\perp^{(X)}$ forces disjoint cross columns $(z_1, z_2) \in V_x \times V_{x'}$ ($1052 \le D \le 1451$; propagation holds to $1728$) yielding: (i) a **100% 5-way disjoint rectangle** $V_{x,1} \times V_{x',1} \subseteq G_\perp^{(Z)}$ through **$D = 1429$** ($t < 3\rho$); (ii) **complete off-diagonal overlap** $(V_{x,1} \times V_{x',2}) \sqcup (V_{x,2} \times V_{x',1})$ through **$D = 1240$** ($2t < 5\rho$); (iii) a **second nonempty disjoint checkerboard block** $Z_1^{\mathrm{pure}} \times Z_3^{\mathrm{pure}} \subseteq G_\perp^{(Z)}$ through **$D = 1059$**; (iv) **$Y$-disjointness propagation** $A_1 \times A_2 \to G_\perp^{(Y)}$ through **$D = 1069$**, locking at $D = 1052$ the exact 6-atom $Y$-partition $(789, 411, 789, 411, 378, 378)/(3D)$, balance laws $|u_2 - v_2| \le \frac{49}{3D}$, $|s_2 - t_2| \le \frac{82}{3D}$, and 3-part $X = W_1 \sqcup W_2 \sqcup W_0$ with disjoint cores $|W_{01}|, |W_{02}| \ge \frac{280}{3D}$ (`Suite 5`). |
| **2.4** | **Exact Barrier Certification at $D = 1052$ (Why 1-Pair Strip & 5-Kernel Pairwise Moment Arguments Stall at $D = 1052$)** | Front 2 | **OPEN [Exact Barrier]** | Global biregular nonrealizability of $M_*(D)$ for $D \ge 1052$ remains **OPEN**, and we certify the exact barrier: (i) the full 5-kernel RLT+PSD pairwise moment SDP on $R^{(X)}$ hits the exact same sharp bound as Astra 176 Eq. (20) ($r_X \le 0.840392$ at $D=1052$, $0.999723$ at $D=1451$); (ii) at $D = 1052$, the full coupled 5×6×5 checkerboard LP (32 exact biregularity eqs, 29 forced 0/1 blocks, all 150 linear triangle-free bounds $A_{ij} + B_{jk} + C_{ki} \le 2$, all 5 disjoint-support constraints $A_{i,4} + A_{i,5} \le 1$, and all 4 overlap floors $\tau, \sigma$) admits an **explicit exact rational feasible vertex** certified in `Suite 6`. |
| **O.1** | **Unrestricted `3 P(q) ≤ h` for Dense High-Density ($\bar d > a/3$) $Q\mathrm{Free}(3)$ Kernels** | Front 1 | **OPEN [Exact Barrier]** | Survived every adversarial test (exhaustive $n \le 5$, all 16 mixed $C_4$, mixed $I(7,2)$, Two-TT, fractional SA $n \le 8$, non-uniform $S^1$ up to $M = 90$, weighted SA up to $n = 28$, split-$C_4$ + auxiliary layer $Z$ 40k hill-climb) with **0 violations**. By Theorem 1.2, any counterexample must have high edge density $|E| > a^2/3$; by Theorem 1.5, any general proof must transcend 1D upper-tail projections and import 2D cut/triangle-free geometry. |

---

## Front 1 · Testing, Proving, and Isolating the Barrier for `3 P(q) ≤ h`

### 1.1 Conventions, Dual CDF Identity, and the Exact Discrete vs Continuous Dichotomy

For a $Q\mathrm{Free}(3)$ kernel $W \ge 0$ ($W + W^\top \le 1$, zero directed triangle integral) on a standard atomless space of mass $a$, let $d(x) = \int_0^a W(x, y)\,dy$, let $q = Q_d$ be its right-continuous nondecreasing quantile on $[0, a)$, and write
$$P(q) := \int_0^a \big(q(v) - v\big)_+\,dv, \qquad h := \frac{a^2}{2} - \int_0^a q(v)\,dv.$$
Let $F(y) := \operatorname{meas}\{x : d(x) < y\}$ be the cumulative distribution function (CDF) of $d$. By Fubini's theorem on the 2D region $\Omega = \{(v, y) \in [0, a)^2 : v < y < q(v)\} = \{(v, y) : F(y) < v < y\}$:
$$\boxed{\; P(q) \;=\; \int_0^a \big(y - F(y)\big)_+\,dy. \;} \tag{1}$$

For a finite unweighted $Q\mathrm{Free}(3)$ digraph $G = (V, E)$ on $n$ vertices with sorted out-degrees $d_{(0)} \le \dots \le d_{(n-1)}$ and missing-pair count $h_f(G) := \binom{n}{2} - |E|$, there are four distinct finite realizations of $P$ and $h$:
1. **Naive uncentered discrete:** $P_{\mathrm{disc}}(G) := \sum_{k=0}^{n-1} (d_{(k)} - k)_+$ vs $h_f(G)$.
2. **Independent-cell kernel ($W_G^{\mathrm{ind}}$, mass $n$):** $q(v) = d_{(k)}$ on $[k, k+1)$, giving
   $$P_{\mathrm{ind}}(G) = \sum_{d_{(k)} > k}\!\left(d_{(k)} - k - \frac{1}{2}\right), \qquad h_{\mathrm{ind}}(G) = \frac{n^2}{2} - |E| = h_f(G) + \frac{n}{2}.$$
3. **Transitive-cell kernel ($W_G^{\mathrm{trans}} = G[T_1, \dots, T_1]$, mass $n$):** each vertex $i$ is replaced by a continuous transitive tournament $T_1$ of mass $1$, so degrees on cell $i$ are uniform on $[d_i, d_i + 1]$. Since $q_{\mathrm{trans}}(v) \ge q_{\mathrm{ind}}(v)$ pointwise while each $T_1$ has zero internal missing area,
   $$P_{\mathrm{ind}}(G) \;\le\; P_{\mathrm{trans}}(G), \qquad h_{\mathrm{trans}}(G) \;=\; \frac{n^2}{2} - \sum_{i=1}^n\left(d_i + \frac{1}{2}\right) \;=\; \binom{n}{2} - |E| \;=\; h_f(G). \tag{2}$$
   Thus the continuous kernel inequality `3 P(q) <= h` **directly implies** both $3 P_{\mathrm{trans}}(G) \le h_f(G)$ and the centered discrete bound $3 P_{\mathrm{ind}}(G) \le h_f(G)$ (which is strictly stronger than $3 P_{\mathrm{ind}}(G) \le h_{\mathrm{ind}}(G)$ and implies $\frac{3}{2} P_{\mathrm{disc}}(G) \le h_f(G)$).
4. **Circle-cell kernel ($W_G^{\mathrm{circ}}(w)$):** cell $i$ of mass $w_i$ contains a forward circle of relative width $1/3$, giving constant degree $d_i^{\mathrm{ext}} + w_i/3$ and internal missing area $w_i^2/6$.

#### Proposition 1.1 (Exact Refutation of Naive Discrete `3 P_disc <= h_f` — **DISPROVED [Exact Minimal Witness]**)
The uncentered discrete inequality $3 \sum_{k=0}^{n-1} (d_{(k)} - k)_+ \le \binom{n}{2} - |E|$ is **FALSE**.
- **Minimal witness ($n = 4$):** On $C_4$, $d = (1, 1, 1, 1)$, $h_f = 6 - 4 = 2$, $P_{\mathrm{disc}} = (1 - 0) = 1$, so $3 P_{\mathrm{disc}} = 3 > 2 = h_f$ ($h_f / P_{\mathrm{disc}} = 2$).
- **Infinite family hitting $h_f / P_{\mathrm{disc}} = 2$:** A transitive chain of $m$ copies of $C_4$ ($n = 4m$, complete arcs from block $r$ to block $s$ for $r > s$) has $h_f = 2m$ and sorted degrees $(4r + 1)^4$ for $r = 0, \dots, m - 1$, giving $P_{\mathrm{disc}} = m$ and $h_f / P_{\mathrm{disc}} = 2$ for every $m \ge 1$. On $C_4[T_k]$ ($n = 4k$, $h_f = 2k^2$), $3 P_{\mathrm{disc}} = h_f$ when $3 \mid k$ and $3 P_{\mathrm{disc}} > h_f$ whenever $3 \nmid k$ (e.g. $C_4[T_2]$ has $P_{\mathrm{disc}} = 3,\ h_f = 8$).
- **Why it fails while `3 P(q) <= h` survives:** $(d_{(k)} - k)_+$ omits the $-\frac{1}{2}$ cell-midpoint discretization triangle. Exhaustive enumeration of all $31,109$ labeled $Q\mathrm{Free}(3)$ oriented graphs on $n \in \{3, 4, 5\}$ confirms $\min h_f / P_{\mathrm{disc}} = 2$ while $3 P_{\mathrm{ind}} \le 3 P_{\mathrm{trans}} \le h_f$ and $3 P_{\mathrm{circ}} \le h_{\mathrm{circ}}$ hold with **0 violations** (`Suite 1`).

#### Adversarial Stress-Test Summary for Continuous `3 P(q) <= h` (0 Violations)
Before proving theorems, we ruthlessly attempted to break continuous `3 P(q) <= h` across all requested regimes:
- **Exhaustive $n \le 5$** (`31,109` labeled $Q\mathrm{Free}(3)$ oriented graphs): $\min h_{\mathrm{circ}}/P_{\mathrm{circ}} = 3$, $\min h_f/P_{\mathrm{trans}} = 3$, $\min h_f/P_{\mathrm{ind}} = 4$ (`Suite 1`).
- **All 16 mixed circle/transitive (`C`/`T`) interiors of $C_4$** (25,000 skewed random weights + 20,000 local perturbations around uniform per pattern): every pattern achieves exact $h/P = 3$ at $(1,1,1,1)$ and strict $h/P > 3$ elsewhere.
- **$I(7,2)$ with mixed `C`/`T` interiors & wildly skewed weights** (15,000 trials per pattern) and **$I(3d+1, d)$ ($d \le 4$, 20,000 trials each)**: hard floor $h/P = 3.000000$.
- **Non-uniform probability measures on $S^1$** with the circle kernel $\mathbf{1}_{0 < (y-x)\bmod 1 < 1/3}$ ($M \in \{12, 30, 60, 90\}$, hill-climbed): $\min h/P = 3.00000021$.
- **Fractional $Q\mathrm{Free}(3)$ kernels** ($W_{ij} + W_{ji} \le 1$, digons allowed, $n \in \{4, 5, 6, 7, 8, 10\}$, 18,000 random + 60,000 SA steps per $n$): hard floor $h/P = 3.000000$.
- **Complement-bipartite (Two-TT) random kernels** ($4 \times 4$ through $8 \times 8$, 20,000 trials) and **split-$C_4$ + auxiliary layer $Z$** (12-block weighted SA, 40,000 hill-climb steps): $\min h/P = 3.000120$.
- **Large-$n$ SA minimizing $h/P$** ($n \in \{6, 8, 10, 14, 20, 28\}$ across `trans`, `circ`, `ind_hf`): $\min h/P = 3.000000$ (`trans`), $3.000000$ (`circ`), $3.343284$ (`ind_hf` at $n = 28$).
- **First-order vertex addition to $C_4[T_1]$** (discretized $N = 48$, 5,000 subsets $(O_z, I_z)$): $\max(3\,dP/dx - dh/dx) = 0$.

---

### 1.2 Theorem 1.2 — Universal Quantile-Mean Inequality & Density / Shortcut-Free / $K_4$-Free Closure (**PROVED [All-$N$]**)

#### Theorem 1.2
Let $q : [0, a) \to [0, a]$ be **any** nondecreasing measurable function with mean $\bar d := \frac{1}{a}\int_0^a q(v)\,dv$. Then
$$\boxed{\; P(q) \;=\; \int_0^a (q(v) - v)_+\,dv \;\le\; \frac{\bar d^2}{2}. \;} \tag{3}$$
Equality holds iff $q(v) \equiv \bar d$ or $q(v) = a\,\mathbf{1}_{[a - \bar d, a)}(v)$ (almost everywhere).

**Proof.**
Fix $a > 0$ and $\bar d \in [0, a]$. The set $\mathcal{K} = \{q : [0, a) \to [0, a] \text{ nondecreasing},\ \int_0^a q = a\bar d\}$ is weak-$*$ compact and convex in $L^\infty([0, a))$, and $q \mapsto P(q) = \int_0^a (q(v) - v)_+\,dv$ is continuous and convex. Every extreme point of the cone of nondecreasing functions $[0, a) \to [0, a]$ is a single step $a\,\mathbf{1}_{[t, a)}$; imposing one linear equality constraint $\int_0^a q = a\bar d$ forces every extreme point of $\mathcal{K}$ to be a convex combination of at most two steps, i.e., a 2-level function
$$q(v) = \begin{cases} 0 & v \in [0, t_1), \\ c & v \in [t_1, t_2), \\ a & v \in [t_2, a), \end{cases}$$
with $0 \le t_1 \le t_2 \le a$, $0 \le c \le a$. Write $x := t_2 - t_1 \ge 0$ and $y := a - t_2 \ge 0$, so $t_1 = a - x - y \ge 0$ and $a\bar d = c x + a y$. We check $a^2(2 P(q)) \le (c x + a y)^2$ in all three regimes:
1. **$c \le t_1$:** $2 P(q) = y^2$. Since $a y \le c x + a y = a\bar d$, we have $2 P(q) = y^2 \le \bar d^2$.
2. **$t_1 < c \le t_2 = a - y$:** $2 P(q) = (c - t_1)^2 + y^2$. Then
   $$g(c) \;:=\; (c x + a y)^2 - a^2\big((c - t_1)^2 + y^2\big) \;=\; c^2 x^2 + 2 a c x y - a^2 (c - t_1)^2.$$
   Since $g''(c) = 2(x^2 - a^2) \le 0$, $g$ is concave on $[t_1, a - y]$, so $g(c) \ge \min(g(t_1), g(a - y))$. Both endpoints are nonnegative:
   $$g(t_1) = t_1^2 x^2 + 2 a t_1 x y \ge 0, \qquad g(a - y) = x y\big(2 a t_1 + x y\big) \ge 0$$
   (using $a - y - t_1 = x$ in the second identity). Hence $g(c) \ge 0$ throughout $[t_1, a - y]$.
3. **$c > t_2 = a - y$:** $2 P(q) = 2 x(c - t_1) - x^2 + y^2 = (x + y)^2 - 2 x(a - c)$. Since $c x + a y = a(x + y) - x(a - c)$,
   $$(c x + a y)^2 - a^2(2 P(q)) \;=\; 2 a x(a - c)(a - x - y) + x^2(a - c)^2 \;=\; 2 a x(a - c) t_1 + x^2(a - c)^2 \;\ge\; 0.$$
Every extreme point satisfies $2 P(q) \le \bar d^2$; by Krein–Milman and convexity, (3) holds on all of $\mathcal{K}$. Verified algebraically on 810 rational extreme points in `Suite 2`. $\blacksquare$

#### Immediate Corollaries of Theorem 1.2 (**PROVED [All-$N$]**)
- **Corollary 1.2a (Universal Edge-Density Threshold):** For *any* kernel $W$ of mass $a$ (not even requiring $Q\mathrm{Free}(3)$!) with edge mass $|E| = a\bar d \le \frac{1}{3} a^2$ (equivalently $h \ge \frac{1}{6} a^2$),
  $$h - 3 P(q) \;\ge\; \frac{a^2}{2} - a\bar d - \frac{3}{2}\bar d^2 \;=\; \frac{1}{2}(a - 3\bar d)(a + \bar d) \;\ge\; 0.$$
  Thus `3 P(q) <= h` is **only nontrivial** in the high-density regime $|E| > \frac{1}{3} a^2$ ($h < \frac{1}{6} a^2$).
- **Corollary 1.2b (All Shortcut-Free $Q\mathrm{Free}(3)$ Kernels):** Any shortcut-free (underlying triangle-free) kernel satisfies Mantel/Turán $|E| \le \frac{1}{4} a^2$, so $\bar d \le a/4$, $h \ge a^2/4$, and $P(q) \le a^2/32$, yielding **$8 P(q) \le 3 h$** (strictly stronger than $3 P(q) \le h$).
- **Corollary 1.2c (All $K_4$-Free Weighted $Q\mathrm{Free}(3)$ Digraphs, Independent Cells — incl. ALL Weighted $I(7, 2)$):** If the underlying undirected graph $G$ has clique number $\omega(G) \le 3$ (e.g., $I(7, 2)$, whose cliques are transitive tournaments fitting in an arc of length $2$, so $\omega = 3$), Motzkin–Straus gives $|E|_w = \frac{1}{2} w^\top (A + A^\top) w \le \frac{1}{2}(1 - \frac{1}{\omega}) W^2 \le \frac{1}{3} W^2$ for **every** $w \in \mathbb{R}_{\ge 0}^V$, hence `3 P(q) <= h` holds unconditionally (`Suite 2`).

---

### 1.3 Theorem 1.3 — Lexicographic Subadditivity & Unconditional SCC Reduction (**PROVED [All-$N$]**)

#### Theorem 1.3
Let $B$ be any $m$-block base kernel with vertex masses $w_0, \dots, w_{m-1} \ge 0$ (total $W = \sum_i w_i$), and let $K_0, \dots, K_{m-1}$ be arbitrary internal kernels of masses $w_0, \dots, w_{m-1}$. Denote by $B[K]$ the lexicographic substitution of $K_i$ into block $i$, and by $B[T_w]$ the substitution of continuous transitive tournaments $T_{w_i}$ into block $i$. Then:
$$\boxed{\; h\big(B[K]\big) \;=\; h\big(B[T_w]\big) + \sum_{i=0}^{m-1} h(K_i), \qquad P\big(B[K]\big) \;\le\; P\big(B[T_w]\big) + \sum_{i=0}^{m-1} P(K_i). \;} \tag{4}$$

**Proof.**
Since each $T_{w_i}$ has zero internal missing area, $h(B[T_w])$ is the exact cross-block missing area of $B$, so the $h$-identity is immediate. For $P$, let $d_i^{\mathrm{ext}} = \sum_j B_{ij} w_j$. In $B[T_w]$, the point at internal rank $r \in [0, w_i)$ of block $i$ has out-degree $d_i^{\mathrm{ext}} + r$; let $v_i(r) \in [0, W)$ be its rank in the sorted rearrangement of $B[T_w]$. In $B[K]$, place the point at internal quantile rank $r \in [0, w_i)$ of $K_i$ (whose out-degree is $d_i^{\mathrm{ext}} + q_{K_i}(r)$) at that exact same global rank $v_i(r)$. By the rearrangement optimality of sorting for $\int (d(\pi(v)) - v)_+\,dv$ (two-point exchange) and subadditivity of $(\cdot)_+$:
$$P\big(B[K]\big) \;\le\; \sum_{i=0}^{m-1} \int_0^{w_i} \big(d_i^{\mathrm{ext}} + q_{K_i}(r) - v_i(r)\big)_+\,dr \;\le\; \sum_{i=0}^{m-1}\int_0^{w_i}\big(d_i^{\mathrm{ext}} + r - v_i(r)\big)_+\,dr + \sum_{i=0}^{m-1}\int_0^{w_i}\big(q_{K_i}(r) - r\big)_+\,dr,$$
which is exactly $P(B[T_w]) + \sum_i P(K_i)$. $\blacksquare$

#### Corollaries of Theorem 1.3 (**PROVED [All-$N$]**)
1. **Iterated Blowup Closure:** If $3 P(B[T_w]) \le h(B[T_w])$ and every $K_i$ obeys $3 P(K_i) \le h(K_i)$, then $3 P(B[K]) \le h(B[K])$.
2. **Unconditional SCC Reduction:** If $B$ is any acyclic digraph (DAG), a topological ordering of $B[T_w]$ has out-degree $\le$ rank everywhere, so $P(B[T_w]) = 0$ and $h(B[T_w]) \ge 0$. Hence `3 P(q) <= h` holds on any kernel with an SCC condensation whenever it holds on each strongly connected component.

---

### 1.4 Theorem 1.4 — Exact `3 P(q) ≤ h` for ALL Unequal-Fiber Cycle Blowups $C_m[K_0, \dots, K_{m-1}]$ ($m \ge 4$) (**PROVED [All-$N$]**)

#### Theorem 1.4
Let $m \ge 4$, let $w_0, \dots, w_{m-1} \ge 0$ be arbitrary unequal block masses with sorted order $0 \le m_1 \le m_2 \le \dots \le m_m$, and let $K_0, \dots, K_{m-1}$ be arbitrary internal kernels satisfying $3 P(K_i) \le h(K_i)$. Then:
1. **Arc-Telescoping Tail Vanishing (all $m \ge 4$):** For $C_m[T_w]$, the out-degree CDF is $F(y) = \sum_{i \in \mathbb{Z}_m} \min\big(w_i,\ (y - w_{i+1})_+\big)$, and **$F(y) \ge y$ for every $y \ge m_1 + m_2$**.
2. **Exact Closed Form & SOS Slack for $C_4[T_w]$ ($m = 4$):**
   $$\boxed{\; P\big(C_4[T_w]\big) \;=\; m_1 m_2 - \frac{1}{4}(m_1 + m_2 - m_3)_+^2 - \frac{1}{12}(m_1 + m_2 + m_3 - 2 m_4)_+^2. \;} \tag{5}$$
   Writing $a = m_1,\ b = m_2 - m_1,\ c = m_3 - m_2,\ d = m_4 - m_3 \ge 0$ and $h_{\min} := m_1 m_4 + m_2 m_3 \le w_0 w_2 + w_1 w_3 = h(C_4[T_w])$,
   $$h_{\min} - 3 P\big(C_4[T_w]\big) \;\ge\; \begin{cases} (m_2 - m_1)^2 + m_1 m_2 & \text{if } m_3 \ge m_1 + m_2, \\ \frac{1}{4}(a^2 + 4b^2 + 4bc + 3c^2) & \text{if } m_3 < m_1 + m_2 \le 2m_4 - m_3, \\ b^2 + bc + c^2 + cd + d^2 \text{ (exact equality)} & \text{if } 2 m_4 < m_1 + m_2 + m_3. \end{cases} \tag{6}$$
   Hence $3 P(C_4[T_w]) \le h(C_4[T_w])$, with equality iff $w_0 = w_1 = w_2 = w_3$.
3. **All Longer Cycles ($m \ge 5$):** $3 P(C_m[T_w]) \le 3 m_1 m_2 \le 3 m_2^2 \le h(C_m[T_w])$.
4. **Full Blowup Closure:** By Theorem 1.3, **$3 P(C_m[K_0, \dots, K_{m-1}]) \le h(C_m[K_0, \dots, K_{m-1}])$** for all $m \ge 4$, all $w \ge 0$, and all $K_i \in \mathcal{C}_{3P \le h}$ (covering all 16 mixed `C`/`T` interiors of $C_4$ and all iterated $C_4^{(k)} \to C_4^\infty$).

**Proof.**
**(1) Arc-Telescoping:** Because $w_i$ and $w_{i+1}$ are distinct weights, $w_i + w_{i+1} \ge m_1 + m_2$ for every $i \in \mathbb{Z}_m$. Thus no ramp $\min(w_i, (y - w_{i+1})_+)$ flattens on $[0, m_1 + m_2]$, so $F(y) = \sum_{k=1}^m (y - m_k)_+$ on $[0, m_1 + m_2]$ and $F(m_1 + m_2) \ge m_2 + m_1 = m_1 + m_2$. Since $y - F(y)$ is continuous piecewise linear, any local maximum on $(m_1 + m_2, \infty)$ must satisfy $F'(y^-) \le 1 \le F'(y^+)$, hence occurs at some ramp start $y = w_r > m_1 + m_2$. Let $S := \{j \in \mathbb{Z}_m : w_j < y\}$ ($|S| \ge 2$, $S \neq \mathbb{Z}_m$). Decompose $S$ into maximal contiguous cyclic arcs of $C_m$. Each maximal arc $A = (s, s+1, \dots, s+\ell-1)$ is preceded by $w_{s-1} \ge y$, so ramp $s - 1$ contributes $y - w_s$. Walking along $A$: if any ramp $j \in \{s, \dots, s+\ell-2\}$ flattens ($w_j \le y - w_{j+1}$), let $j$ be the first such index; then ramps $s - 1, \dots, j$ already contribute $(y - w_s) + \dots + (y - w_j) + w_j \ge y$, so $F(y) \ge y$. Otherwise no ramp along $A$ flattens, so every index $u \in A$ contributes $y - w_u > 0$. Now locate the two indices $p, q \in S$ attaining $m_1, m_2$:
- If $p, q$ lie in distinct maximal arcs $A, B$ (with no flattening in either), $F(y) \ge (y - m_1) + (y - m_2) = 2 y - (m_1 + m_2) > y$.
- If $p, q$ lie in the same maximal arc $A$ (with no flattening up to $\max(p, q)$), $F(y)$ again includes both terms $(y - m_1) + (y - m_2) > y$.
Thus $F(y) \ge y$ for all $y \ge m_1 + m_2$.

**(2) Exact Formula & SOS for $m = 4$:** By (1) and (1'), $P(C_4[T_w]) = \int_0^{m_1 + m_2} (y - \sum_{k=1}^4 (y - m_k)_+)_+\,dy$. Direct integration of the piecewise-linear profile (slopes $+1, 0, -1, -2, -3$ starting at $0, m_1, m_2, m_3, m_4$) yields (5) identically: on $[0, m_1 + m_2]$ the base trapezoid up to slope $-1$ has area $m_1 m_2$; bending from slope $-1$ to $-2$ at height $h_3 = (m_1 + m_2 - m_3)_+$ removes $\frac{1}{2} h_3^2 - \frac{1}{4} h_3^2 = \frac{1}{4} h_3^2$; bending from slope $-2$ to $-3$ at height $h_4 = (m_1 + m_2 + m_3 - 2 m_4)_+$ removes $\frac{1}{4} h_4^2 - \frac{1}{6} h_4^2 = \frac{1}{12} h_4^2$. Rearrangement gives $w_0 w_2 + w_1 w_3 \ge m_1 m_4 + m_2 m_3 = h_{\min}$. Checking the three regimes in nonnegative differences $a = m_1, b = m_2 - m_1, c = m_3 - m_2, d = m_4 - m_3$:
- If $m_3 \ge m_1 + m_2$: $h_{\min} - 3 m_1 m_2 \ge m_1(m_1 + m_2) + m_2(m_1 + m_2) - 3 m_1 m_2 = (m_2 - m_1)^2 + m_1 m_2 \ge 0$.
- If $m_3 < m_1 + m_2$ and $2 m_4 \ge m_1 + m_2 + m_3$: substituting $2 m_4 \ge m_1 + m_2 + m_3$ into $4(h_{\min} - 3 P)$ gives $2 m_1(m_1 + m_2 + m_3) + 4 m_2 m_3 - 12 m_1 m_2 + 3(m_1 + m_2 - m_3)^2 = a^2 + 4b^2 + 4bc + 3c^2 \ge 0$.
- If $2 m_4 < m_1 + m_2 + m_3$: adding $4 m_1(m_4 - \frac{m_1+m_2+m_3}{2}) + (m_1+m_2+m_3 - 2 m_4)^2 = -2a(a - c - 2d) + (a - c - 2d)^2$ to the previous expression yields $(c + 2d)^2 + 4b^2 + 4bc + 3c^2 = 4(b^2 + bc + c^2 + cd + d^2)$. Dividing by $4$ gives exact equality $h_{\min} - 3 P = b^2 + bc + c^2 + cd + d^2 \ge 0$, vanishing iff $b = c = d = 0$.

**(3) All $m \ge 5$:** Dropping ramps $m_3, \dots, m_m$ on $[0, m_1 + m_2]$ gives $P(C_m[T_w]) \le m_1 m_2$. Choose four vertices $\{i_2, i_3, i_4, i_5\}$ of weights $\ge m_2$. Since $C_m$ ($m \ge 5$) contains neither $C_3$ nor $C_4$, the induced subgraph on those four vertices is a forest, hence has at most $3$ edges and at least $\binom{4}{2} - 3 = 3$ non-edges. Each contributes $\ge m_2^2$ to $h(C_m[T_w])$, giving $h(C_m[T_w]) \ge 3 m_2^2 \ge 3 m_1 m_2 \ge 3 P(C_m[T_w])$. Certified in `Suite 3`. $\blacksquare$

---

### 1.5 Proposition 1.5 — Exact Abstract Barrier to the $\mathcal{L}_{\mathrm{sink}}$-Tail Relaxation of `3 P(q) ≤ h` (**DISPROVED [Counterexample]**)

In any locally acyclic (hereditarily $\mathcal{L}_{\mathrm{sink}}$) $Q\mathrm{Free}(3)$ kernel $W$ of mass $a$, every vertex $x$ in an upper-rank subkernel $U_v$ (mass $a - v$) has a sink $\sigma_v(x) \in O_x \cap U_v$ obeying $O_{\sigma_v(x)} \cap U_v \subseteq R_x \cap U_v$ (Neon 170 Thm 1.1(2)), so $m_{U_v}(x) \ge \delta^+(U_v) \ge (q(v) - v)_+$. Integrating over $U_v$ gives
$$(a - v)\,(q(v) - v)_+ \;\le\; 2\,h(U_v) \;\le\; 2\,\min\big(h,\; H(v)\big) \qquad (\forall v \in [0, a)), \tag{7}$$
where $H(v) := \int_v^a (u - q(u))\,du$ and $h = H(0)$ (using both $h(U_v) = h - h(L_v) - m(L_v, U_v) \le h$ and Astra 176's $h(U_v) = H(v) - B(v) \le H(v)$). Inequality (7) is strictly stronger than Astra 176's hereditary CH bound $q(v) - v \le (a - v)/3$ (combining (7) with $H(v) + (a - v)(q(v) - v) \le (a - v)^2/2$ immediately recovers $3(q(v) - v) \le a - v$).

**Exact Counterexample (`Suite 4`).** Take $a = 1$ and the 2-step nondecreasing profile $q(v) = \frac{2}{9}$ on $[0, \frac{1}{7})$, $q(v) = \frac{2}{5}$ on $[\frac{1}{7}, 1)$. Then:
- $H(0) = \frac{79}{630}$, $H(\frac{1}{7}) = \frac{36}{245} > H(0)$, and $H'(v) = q(v) - v > 0$ on $[0, \frac{2}{5})$, while $(1 - v)(q(v) - v)$ decreases on each step.
- Checking the two left endpoints certifies (7) for **all** $v \in [0, 1)$: at $v = 0$, $c_0 = \frac{2}{9} = \frac{70}{315} < \frac{79}{315} = 2 H(0)$; at $v = \frac{1}{7}$, $(1 - \frac{1}{7})(\frac{2}{5} - \frac{1}{7}) = \frac{54}{245} = \frac{486}{2205} < \frac{553}{2205} = 2 H(0)$. It also obeys hereditary CH ($q(v) \le \frac{1 + 2v}{3}$) and SNC on every tail ($P \le H$).
- Yet $P(q) = \frac{86}{1575}$, so **$3 P(q) - H(0) = \frac{258}{1575} - \frac{79}{630} = +\frac{121}{3150} > 0$**.

Thus, **even the sharpened $\mathcal{L}_{\mathrm{sink}}$ upper-tail envelope (7) does not imply `3 P(q) <= h` for abstract monotone laws**; any general proof of `3 P(q) <= h` must use 2D cut/triangle-free structure (as in Theorems 1.2 and 1.4) rather than 1D upper-tail projections alone.

---

## Front 2 · Astra 120's $M_*(D)$ Ghost Past $D = 1052$: Multi-Cycle Disjointness, Checkerboard Rigidity, & Exact $D = 1052$ Barrier

Recall Astra 120's $3 \times 3$ biregular block densities on $(Z, X, Y) = (0, 1, 2)$:
$$3 D\,P = D J - K, \qquad K = \begin{pmatrix} 12 & -66 & 53 \\ 135 & 12 & -148 \\ -115 & 98 & 16 \end{pmatrix},$$
with forward cycle $X \to Y \to Z \to X$ densities $a = \frac{D+148}{3D},\ b = \frac{D+115}{3D},\ c = \frac{D+66}{3D}$, diagonal densities $p_X = p_Z = \frac{D-12}{3D},\ p_Y = \frac{D-16}{3D}$, reverse densities $e = P_{XZ} = \frac{D-135}{3D},\ f = P_{YX} = \frac{D-98}{3D},\ g = P_{ZY} = \frac{D-53}{3D}$, and overlap thresholds $\tau = 2a + b - 1 = \frac{411}{3D}$, $\sigma = 2c + b - 1 = \frac{247}{3D}$, $\rho = 2b + a - 1 = \frac{378}{3D}$.

### 2.1 Theorem 2.1 — Symmetric Bilinear Variance & 3-Type Disjointness Extension (**PROVED [All-$N$]**)

For any cyclic rotation $(A \to B \to C \to A)$ of $(X \to Y \to Z \to X)$ with densities $(\alpha, \beta, \gamma)$, let $R^{(A)}$ be the positive-overlap relation on $A \times A$ (measure $r_A = 1 - d_{0, A}$), and let $K_1(u, w) = |O_B(u) \cap O_B(w)| \in [L_1, \alpha]$ ($L_1 = 2\alpha + \beta - 1$) and $K_2(u, w) = |I_C(u) \cap I_C(w)| \in [L_2, \gamma]$ ($L_2 = 2\gamma + \beta - 1$) on $R^{(A)}$. Both Fubini directions yield the symmetric Cauchy–Schwarz bound
$$\iint_{R^{(A)}} K_1(u, w)\,K_2(u, w)\,du\,dw \;\ge\; \frac{\alpha^2 \gamma^2}{1 - \beta}. \tag{8}$$
Using **both** RLT box corners $(K_1 - L_1)(\gamma - K_2) \ge 0$ (Branch 1, Astra 176 Eq. (20)) and $(\alpha - K_1)(K_2 - L_2) \ge 0$ (Branch 2, **new**):
$$\frac{\alpha^2 \gamma^2}{1 - \beta} \;\le\; \min\Big(\gamma \alpha^2 + L_1 \gamma^2 - \gamma L_1 r_A,\;\; \alpha \gamma^2 + L_2 \alpha^2 - \alpha L_2 r_A\Big). \tag{9}$$
Setting $r_A = 1$ proves $d_{0, A} > 0$ unconditionally across all three types (`Suite 5`):
- **$X$ ($1 \to 2 \to 0$):** $d_{0, X} > 0$ for **$263 \le D \le 1451$** (Branch 1; Branch 2 gives $1027$).
- **$Z$ ($0 \to 1 \to 2$):** $d_{0, Z} > 0$ for **$263 \le D \le 1410$** (**Branch 2**, pushing $+256$ past Branch 1's $1154$!).
- **$Y$ ($2 \to 0 \to 1$):** $d_{0, Y} > 0$ for **$263 \le D \le 1258$** (**Branch 2**, pushing $+169$ past Branch 1's $1089$!).

Moreover, because $3a, 3b, 3c > 1$, three pairwise disjoint sets of size $a, b,$ or $c$ cannot fit in a probability space; hence **all three non-overlap graphs $G_\perp^{(X)}, G_\perp^{(Y)}, G_\perp^{(Z)}$ are unconditionally triangle-free for all $D \ge 263$**.

---

### 2.2 Theorem 2.2 — Full 9-Block Simultaneous Disjointness & Induced $Y$-Missing-Pair Rectangles (**PROVED [All-$N$]**)

Exhausting all 27 directed 3-cycles of $(Z, X, Y)$ yields **exactly five** positive-excess 3-cycles ($P_{ij} + P_{jk} + P_{ki} > 1$):
$$Z \to X \to Y \to Z\ \left(+\frac{329}{3D}\right),\quad Z \to Z \to Y \to Z\ \left(+\frac{50}{3D}\right),\quad Z \to Y \to Y \to Z\ \left(+\frac{46}{3D}\right),$$
$$X \to X \to Y \to X\ \left(+\frac{38}{3D}\right),\quad X \to Y \to Y \to X\ \left(+\frac{34}{3D}\right).$$
Applying the triangle-free overlap rule across all 54 forward/backward pairs (`Suite 5`) proves:
1. **6-Way Simultaneous Disjointness on $G_\perp^{(X)}$:** Every unrelated pair $(x, x') \in G_\perp^{(X)}$ ($U_x \cap U_{x'} = \varnothing$, $V_x \cap V_{x'} = \varnothing$) simultaneously obeys:
   - $I_Y(x) \cap I_Y(x') = \varnothing$ (a common $y \to x, x'$ forces $U_x, U_{x'}$ to avoid $I_Y(y)$ of size $p_Y$, giving $|U_x \cap U_{x'}| \ge 2a + p_Y - 1 = \frac{280}{3D} > 0$),
   - $I_X(x) \cap I_X(x') = \varnothing$ (a common $u \to x, x'$ forces $U_x, U_{x'}$ to avoid $I_Y(u)$ of size $f$, giving $|U_x \cap U_{x'}| \ge 2a + f - 1 = \frac{198}{3D} > 0$),
   - $O_Z(x) \cap O_Z(x') = \varnothing$ (a common $x, x' \to z$ forces $V_x, V_{x'}$ to avoid $O_Z(z)$ of size $p_Z$, giving $|V_x \cap V_{x'}| \ge 2c + p_Z - 1 = \frac{120}{3D} > 0$),
   - $x \not\sim_X x'$ (any internal $X$-edge forces $|U_x \cap U_{x'}| \ge 2a + f - 1 = \frac{198}{3D} > 0$).
2. **5-Way Simultaneous Disjointness on $G_\perp^{(Z)}$ & Empty Internal-$Y$ Rectangle:** Every unrelated pair $(z, z') \in G_\perp^{(Z)}$ ($B_z \cap B_{z'} = \varnothing$, $S_z \cap S_{z'} = \varnothing$) simultaneously obeys:
   - $O_Y(z) \cap O_Y(z') = \varnothing$ ($2b + p_Y - 1 = \frac{214}{3D} > 0$),
   - $I_X(z) \cap I_X(z') = \varnothing$ ($2c + p_X - 1 = \frac{120}{3D} > 0$),
   - $z \not\sim_Z z'$ (an edge $z \to z'$ forces $O_Y(z')$ of size $g$ to avoid $B_z \cup B_{z'}$, giving $|B_z \cap B_{z'}| \ge 2b + g - 1 = \frac{177}{3D} > 0$).
   - **Empty $Y$-Rectangle:** Since $B_z \cap O_Y(z) = B_{z'} \cap O_Y(z') = B_z \cap B_{z'} = O_Y(z) \cap O_Y(z') = \varnothing$, the two disjoint intersections $P := B_z \cap O_Y(z')$ and $Q := B_{z'} \cap O_Y(z)$ satisfy $|P| + |Q| \ge 2(b + g) - 1 = \frac{D + 124}{3D}$ and $\min(|P|, |Q|) \ge 2b + g - 1 = \frac{177}{3D} > 0$. For every $(y, y') \in P \times Q$, we have $z \to y' \to z' \to y \to z$, so both $y \to y'$ and $y' \to y$ close a directed triangle $C_3$. Thus **$P \times Q$ is 100% missing pairs inside $Y$**. $\blacksquare$

---

### 2.3 Theorem 2.3 — Exact $D \ge 1052$ Residual-Strip Checkerboard Rigidity & Multi-Cycle Propagation (**PROVED [All-$N$]**)

First observe the algebraic identity explaining why $D = 1052$ is a double threshold:
$$D = 1052 = 4 \times 263 \iff a + b = \frac{3}{4} \iff 2\rho = 1 - 2a \iff 2\tau = 1 - 2b.$$
Let $D \ge 1052$ with $d_{0, X} > 0$ (guaranteed for $1052 \le D \le 1451$), fix a typical unrelated pair $(x, x') \in G_\perp^{(X)}$, let $T := Y \setminus (U_x \cup U_{x'})$ of mass $t = 1 - 2a = 2\rho + \delta$ ($\delta := \frac{D - 1052}{3D} \ge 0$), and write $T_z := B_z \cap T$. Every $z \in V_x$ and $z' \in V_{x'}$ has $|T_z|, |T_{z'}| \ge \rho$ (Astra 176 §3.1).

1. **Forced Disjoint Cross Columns ($1052 \le D \le 1451$; inequality valid to $1728$):** By Astra 176's strip product bound $\iint_{V_x \times V_{x'}} |B_z \cap B_{z'}| \le t b^2 / 4$, the disjoint fraction $q_0$ in $V_x \times V_{x'}$ obeys $q_0 \ge 1 - \frac{t b^2}{4 c^2 \rho} > 0$ (strictly positive through $D = 1728$; reversed strip $4 c^2 \tau > (1 - 2b) a^2$ holds through $D = 1733$). Fix a disjoint cross-column pair $(z_1, z_2) \in V_x \times V_{x'}$, set $A_1 := T_{z_1},\ A_2 := T_{z_2}$ (disjoint, each $\ge \rho$), $R := T \setminus (A_1 \sqcup A_2)$ ($|R| \le \delta$), and partition:
   $$V_x = V_{x,1} \sqcup V_{x,2}\ (\text{masses } u_1 + u_2 = c), \qquad V_{x'} = V_{x',1} \sqcup V_{x',2}\ (\text{masses } v_1 + v_2 = c),$$
   where $V_{x,1} := \{z \in V_x : B_z \cap B_{z_2} = \varnothing\}$ and $V_{x',1} := \{z' \in V_{x'} : B_{z'} \cap B_{z_1} = \varnothing\}$.
   Because $S_{z_1}$ meets $R_{x'}$ in mass $\ge c + 2 p_X - 1 = \frac{42}{3D} > 0$ and each $w \in S_{z_1} \cap R_{x'}$ has $V_w \cap V_{x'} \subseteq V_{x',2}$ of size $\ge \sigma$, we have **$u_2 \ge \sigma$ and $v_2 \ge \sigma$**.
2. **Primary Disjoint Rectangle ($1052 \le D \le 1429$, $t < 3\rho \iff \delta < \rho$):** Every $z \in V_{x,1}$ has $T_z \subseteq A_1 \sqcup R$ and every $z' \in V_{x',1}$ has $T_{z'} \subseteq A_2 \sqcup R$, so $|B_z \cap B_{z'}| = |T_z \cap T_{z'}| \le |R| \le \delta < \rho$. By the overlap dichotomy $|B_z \cap B_{z'}| \in \{0\} \cup [\rho, b]$, **$V_{x,1} \times V_{x',1} \subseteq G_\perp^{(Z)}$ is 100% 5-way disjoint** (zero $Z$-edges, $S_z \cap S_{z'} = \varnothing$).
3. **Complete Off-Diagonal Overlap ($1052 \le D \le 1240$, $2t < 5\rho \iff 2\delta < \rho$):** Every $z \in V_{x,1}$ has $|T_z \cap A_1| \ge \rho - \delta$ and every $z' \in V_{x',2}$ has $|T_{z'} \cap A_1| \ge \rho$, while $|A_1| \le \rho + \delta$; hence $|T_z \cap T_{z'} \cap A_1| \ge \rho - 2\delta > 0$, forcing **100% overlap ($\ge \rho$) on $(V_{x,1} \times V_{x',2}) \sqcup (V_{x,2} \times V_{x',1})$**.
4. **Secondary Disjoint Checkerboard Block ($1052 \le D \le 1059$):** If $z \in V_{x,2}$ and $z' \in V_{x',2}$ overlap ($|T_z \cap T_{z'}| \ge \rho$), then $|T_z \cap A_1| + |T_{z'} \cap A_2| \ge \rho - |R| \ge \rho - \delta$, so either $z \in Z_1^{\mathrm{bad}} := \{z \in V_{x,2} : |T_z \cap A_1| \ge (\rho - \delta)/2\}$ or $z' \in Z_3^{\mathrm{bad}} := \{z' \in V_{x',2} : |T_{z'} \cap A_2| \ge (\rho - \delta)/2\}$. Every bad vertex contributes at least $(\rho - \delta)/2$ excess mass above $\rho$ into $e(T \to V_x \sqcup V_{x'}) \le t b$, while all columns already contribute $\ge 2 c \rho$. Hence
   $$|Z_1^{\mathrm{bad}}| + |Z_3^{\mathrm{bad}}| \;\le\; \frac{2(t b - 2 c \rho)}{\rho - \delta} \;<\; \sigma \qquad (\forall\ 1052 \le D \le 1059),$$
   leaving **nonempty $Z_1^{\mathrm{pure}} \subseteq V_{x,2}$ and $Z_3^{\mathrm{pure}} \subseteq V_{x',2}$ with $Z_1^{\mathrm{pure}} \times Z_3^{\mathrm{pure}} \subseteq G_\perp^{(Z)}$** (a full $2 \times 2$ disjoint/overlapping checkerboard).
5. **$Y$-Disjointness Propagation ($1052 \le D \le 1069$) & Exact $D = 1052$ Rigidity:** On average over $y \in A_1$ and $y' \in A_2$, the disjoint sets $O_Z(y) \cap (V_{x,1} \sqcup V_{x',2})$ and $O_Z(y') \cap (V_{x,2} \sqcup V_{x',1})$ have summed size at least $\frac{2c(\rho - \delta)}{\rho + \delta}$. Whenever $\frac{2c(\rho - \delta)}{\rho + \delta} > 1 - c$ (precisely **$1052 \le D \le 1069$**), $|Z \setminus (O_Z(y) \cup O_Z(y'))| < c$ for a positive-measure set of pairs $(y, y') \in A_1 \times A_2$, forcing **$I_X(y) \cap I_X(y') = \varnothing$ and $(y, y') \in G_\perp^{(Y)}$**. At $D = 1052$ ($\delta = 0$):
   - $Y$ locks into the exact 6-atom partition $(U_x \cap B_{z_2},\ U_x \setminus B_{z_2},\ U_{x'} \cap B_{z_1},\ U_{x'} \setminus B_{z_1},\ A_1,\ A_2)$ of masses $\frac{1}{3D}(789, 411, 789, 411, 378, 378)$.
   - $A_1 \to V_{x,1} \sqcup V_{x',2}$ and $A_2 \to V_{x,2} \sqcup V_{x',1}$ are 100% full, forcing $u_1 + v_2 \le b$ and $u_2 + v_1 \le b$, hence **$|u_2 - v_2| \le b - c = \frac{49}{3D}$**; symmetrically on $S_{z_1} \sqcup S_{z_2}$ vs $U_x \setminus B_{z_2}, U_{x'} \setminus B_{z_1}$, **$|s_2 - t_2| \le a - c = \frac{82}{3D}$** where $s_2 = |S_{z_1} \cap R_{x'}|,\ t_2 = |S_{z_2} \cap R_x|$.
   - $W_1 := \bigcup_{y \in A_1} I_X(y)$ and $W_2 := \bigcup_{y' \in A_2} I_X(y')$ are disjoint subsets of $X$ of mass $\ge a$, leaving $W_0 := X \setminus (W_1 \sqcup W_2)$ of mass $\le t = \frac{756}{3D}$ containing two disjoint overlap cores $W_{01}, W_{02}$ of mass $\ge 2c + a - 1 = \frac{280}{3D}$ each (`Suite 5`). $\blacksquare$

---

### 2.4 Exact Barrier Certification at $D = 1052$ (**OPEN [Exact Barrier]**)

Why do neither multi-kernel pairwise variance nor the 1-pair residual-strip checkerboard geometry close $D \ge 1052$? We certify **two exact obstructions**:

1. **5-Kernel Pairwise Moment SDP Barrier on $R^{(X)}$:** Encoding all 5 kernels supported on $R^{(X)}$ ($K_{O_Y} \in [\tau, a],\ K_{I_Z} \in [\sigma, c],\ K_{I_Y} \in [0, f],\ K_{I_X} \in [0, p_X],\ K_{O_Z} \in [0, e]$) together with all 6 forced Cauchy–Schwarz lower bounds ($\iint K_{O_Y} K_{I_Z} \ge \frac{a^2 c^2}{1 - b}$, $\iint K_{O_Y} K_{I_Y} \ge \frac{a^2 f^2}{1 - p_Y}$, $\iint K_{O_Y} K_{I_X} \ge \frac{a^2 p_X^2}{1 - f}$, $\iint K_{I_Z} K_{O_Z} \ge \frac{c^2 e^2}{1 - p_Z}$, $\iint K_{I_X} K_{O_Z} \ge \frac{p_X^2 e^2}{1 - c}$, $\iint K_{I_Y} K_{O_Z} \ge \frac{f^2 e^2}{1 - g}$), all RLT box inequalities, and the $6 \times 6$ PSD moment matrix yields the **exact same sharp upper bound on $r_X$** as Astra 176 Eq. (20) (`0.840392` at $D=1052$, `0.999723` at $D=1451$, `1.000000` at $D=1452$).
2. **Exact Rational 5×6×5 Checkerboard Fixed Point at $D = 1052$ (`Suite 6`):** At $D = 1052$ with $u_2 = v_2 = \frac{247}{3D}$ and $s_2 = t_2 = \frac{400}{3D}$, the coupled linear system over the 85 block densities $(A_{ij}, B_{jk}, C_{ki}) \in [0, 1]$ on $(X_0, \dots, X_4) \times (Y_0, \dots, Y_5) \times (Z_0, \dots, Z_4)$ enforcing:
   - all 32 exact biregularity row and column sums ($a, b, c$),
   - all 29 forced 0/1 block constraints from the 6-atom $Y$-partition and $V_{x,1} \times V_{x',1}$ disjointness,
   - all 150 block triangle-free inequalities $A_{ij} + B_{jk} + C_{ki} \le 2$,
   - all 5 disjoint-support inequalities $A_{i, 4} + A_{i, 5} \le 1$ (from $W_1 \cap W_2 = \varnothing$), and
   - all 4 overlap-floor inequalities ($\tau, \sigma$)
   admits an **exact rational feasible vertex** verified in `Suite 6` of [`verify_neon177.py`](verify_neon177.py).

**Exact Diagnostic for Future Ghost Strikes:** Pushing global nonrealizability past $D = 1052$ cannot come from 1-pair residual-strip LP inequalities or pairwise $R^{(X)}$ moment relaxations alone; it requires either (a) multi-pair global coupling across the triangle-free non-overlap graphs $G_\perp^{(X)}, G_\perp^{(Y)}, G_\perp^{(Z)}$ (exploiting why every circulant 3-partite realization of $(a, b, c)$ at $D = 1052$ stalls at $r_X \le \frac{3}{5} < 2 p_X = 0.6591$), or (b) coupling the $D \ge 1052$ checkerboard to the 3-block internal $Q\mathrm{Free}(3)$ structure ($p_X, p_Y, p_Z$) beyond linear triangle-free bounds.

---

## Reproduction

From `C:\Users\briel\code\datg`:
```bash
python -u -B -W error tools/audit_zero_float.py studies/targets/ch/neon177_ch3_three_P_le_h_and_ghost/verify_neon177.py
```
Expected output: `[AST PASS]` (`7,351` AST nodes, `0` floats, `0` `/`, stdlib-only), all 6 suites pass, `[RUN PASS]` (exit `0`, `0` warnings, `0` `__pycache__`).
