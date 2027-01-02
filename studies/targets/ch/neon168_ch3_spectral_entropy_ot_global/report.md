# Honest Scorecard

| Status | Result |
|---|---|
| **DISPROVED [Counterexample]** | **Unweighted, Weighted, & Doubly-Stochastic Spectral $CH(3)$ ALL FAIL** (and $(I+3A)$-spectral contraction fails already at minimal order $n=5$): on the $Q\mathrm{Free}(3)$ lexicographic family $C_4[T_k]$ ($n = 4k$), $\rho(A) = (2^{1/k} - 1)^{-1} \sim \frac{n}{4\ln 2} \approx 0.360674\,n > \frac{n}{3}$ for all $k \ge 5$ ($n \ge 20$), with minimum $C_4[T]$ counterexamples at **$n = 19$** ($C_4[T_4, T_5, T_5, T_5]$, $\rho \approx 6.34364 > 19/3$), **$n = 8$** against $\rho \le (n-1)/3$ ($C_4[T_2]$, $\rho = 1 + \sqrt{2} > 7/3$), and exact minimum order **$n = 5$** against $\rho((I+3A)\operatorname{diag}(w)) \le W$ ($C_4[T_2, K_1^3]$, $w = (1,1,2,2,2)$, $W = 8$) — all certified by exact integer Collatz–Wielandt vectors (§1, Theorem 2). |
| **DISPROVED [Counterexample]** | **Parry / Ruelle–Bowen, Sinkhorn-OT, General Stationary Markov, & Uniform Out-Step Random Walk Entropy Bounds ALL FAIL to reach $\log(n/3)$:** on $C_4[T_k]$ ($k \ge 5$), we prove algebraically in $\mathbb{Q}[\rho]/((\rho+1)^k - 2\rho^k)$ that the Parry stationary law is **exact uniform** $\pi_i = 1/n$ ($H(X_0) = \log n$), the Parry kernel **equals the unique doubly-stochastic Sinkhorn scaling** $P_{\mathrm{Parry}} = Q_{\mathrm{Sinkhorn}}$, and yet $H_{\mathrm{Parry}}(X_1 \mid X_0) = \log\rho > \log(n/3)$ with $I(X_0; X_1) \to \log(4\ln 2) \approx 1.01978 < \log 3$. Even the **uniform out-step walk** $P^{\mathrm{unif}}_{ij} = A_{ij}/d^+(i)$ obeys $\pi_j \propto (2k - j)^{-1}$ and breaks $1/3$ across **every** entropy functional: $\mathbb{E}_{\pi^{\mathrm{unif}}}[d^+]/n \to \frac{1}{4\ln 2} \approx 0.36067$ ($k \ge 5$), $\exp(H_{\mathrm{unif}}(X_1 \mid X_0))/n \to \frac{1}{2\sqrt{2}} \approx 0.35355$ ($k \ge 8$), and $\exp(H_{\mathrm{unif}}(X_0, X_1) - \log n)/n \to \frac{\ln 2}{2} \approx 0.34657$ ($k \ge 12$) (§2, Theorem 3). |
| **PROVED [All-N]** | **Exact Weighted Spectral $CH(2)$ ($< W/2$) & Shortcut-Free $Q\mathrm{Free}(3)$ $\frac{1}{4}$-Theorem:** Every $Q\mathrm{Free}(2)$ digraph satisfies $\rho(A\operatorname{diag}(w)) < W/2$ (and $I(X_0; X_1) \ge \log\frac{2}{1 - \|\pi\|_2^2} > \log 2$); every **shortcut-free** ($A \circ A^2 = 0$) $Q\mathrm{Free}(3)$ digraph satisfies $\rho(A\operatorname{diag}(w)) \le W/4$ via weighted Motzkin–Straus (sharp on $C_4$ and balanced bipartite orientations). Transitive triangles alone drive $\rho/n$ from $1/4$ past $1/3$ to $\frac{1}{4\ln 2}$ (§1, Theorem 1). |
| **PROVED [All-N]** | **Unconditional Global Non-Regular Spectral & Parry-Entropy Bound ($\rho(A\operatorname{diag}(w)) < W / 20^{1/4} \approx 0.472871\,W$) & Purely Real Perron-Balanced Hermitian–Skew $\sqrt{5}$ Theorem:** (a) Via an exact $\mathbb{Q}(\sqrt{5})$ disk polynomial identity, **every** (possibly non-regular, non-normal) finite $Q\mathrm{Free}(3)$ digraph and $w \ge 0$ obeys $\sqrt{5}\,\rho(A\operatorname{diag}(w))^2 \le \sum_{i\to j} w_i w_j < W^2/2$, hence $H(X_1 \mid X_0) \le \log\rho(A) \le \frac{1}{2}\log(|E|/\sqrt{5}) < \log(n/20^{1/4})$ for every stationary Markov chain on $D$, and $\sqrt{5}\,d \le n$ ($d/n \le 0.447214$) on every $d$-regular $Q\mathrm{Free}(3)$ digraph (strictly tightening `BallGrowthAndSpectral.lean`'s $30/67 \approx 0.447761$). (b) On the Perron-balanced similarity $B = D_{\sqrt{u/v}} A D_{\sqrt{v/u}} = S + K$, we prove $\|B\|_2 = \rho$ and $\mu_a^2 + \|K e_a\|_2^2 \le \rho^2$ unconditionally without normality, giving a purely real 6-line proof of $\|B\|_F^2 \ge \sqrt{5}\,\rho^2$. Both $\sqrt{5}$ constants are **100% sharp** for the abstract 3-moment relaxations (§3, Theorem 4). |
| **PROVED [All-N]** | **7-Line Real Non-Normal Complement-Eigenvalue Hermitian–Skew Theorem ($5d + 3 \le 2n$) & Sharp Cubic $0.397029$ Wall (Exact Barrier):** For **every** (possibly non-normal) $d$-regular $Q\mathrm{Free}(3)$ digraph ($d \ge 1$), the complement identity $2S_\perp = -I - A_{\overline{G}}|_{V_\perp}$ forces $-\frac{n-2d}{2} \le \mu_a \le \frac{n-2d-2}{2}$, which combined with $\operatorname{tr}(S^3) = 3\operatorname{tr}(K^\top S K)$ proves **$5d + 3 \le 2n$** ($d/n \le 0.4000$, exact equality on $C_4$) in **7 lines of pure real algebra** (crushing `BallGrowthAndSpectral.lean`'s 500-line complex Schur $67d \le 30n$). Adding $\|A\|_2 = d$ yields the exact strict bound $d/n < \frac{1}{2(1 + t_*)} \approx 0.397030$ ($6t_*^3 - t_*^2 - 4t_* + 1 = 0$), and an explicit exact rational witness at $d/n = 25/63 \approx 0.396825$ proves that even adding **Goodman's triangle bound** and **complement-triangle nonnegativity** cannot break below $0.397030 > 1/3$ (§4, Theorem 5). |
| **PROVED [All-N] / OPEN [Exact Obstruction]** | **Eulerian Spectral $CH(3)$ Frontier & Rigidity:** Requiring $d^+(v) = d^-(v)$ kills the $C_4[T_k]$ mechanism: we prove (i) every **2-orbit Abelian Eulerian** $Q\mathrm{Free}(3)$ digraph satisfies $\rho(A) < n/3$ and $|E| < n^2/3$; (ii) inside $I(3d+1, d)[T_\infty]$, Eulerian balance enforces the pointwise degree ceiling $D(x) \le d + \min(x, 1-x)$ (exact integral $d + 1/4$, attained by an explicit $\alpha = 1/2$ band family with $\rho < n/3$); and (iii) **0 counterexamples** appeared across exhaustive $n \le 6$, discrete Eulerian SA ($n \le 24$), 2,500 union-of-cycles weighted Eulerian tests $\rho((I+3B)\operatorname{diag}(p)) \le W$, and fractional Eulerian digraphons ($n \le 28$). **Two exact open problems remain:** (1) proving $\sup_{Q\mathrm{Free}(3)} \rho(A)/n = \frac{1}{4\ln 2}$ (currently bracketed in $[0.360674, 0.472871]$), and (2) **Eulerian Spectral $CH(3)$** ($\rho(A) \le (n-1)/3$ for $d^+ = d^-$, strictly strengthening Regular $CH(3)$) (§5, Theorem 6). |

---

# Directed Arithmetic Tensor Geometry · Neon 168 (Direction 3)

This study executes **Direction 3** of the global $CH(3)$ assault: confronting the exact $1/3$ threshold across (1) unweighted and weighted **Spectral $CH(3)$**, (2) **Parry / Ruelle–Bowen maximal-entropy walks**, uniform random walks, and global **entropy / Sinkhorn / optimal-transport** bounds, and (3) **Perron-balanced Hermitian–Skew decomposition** ($B = S + K$, $\operatorname{tr}(S^3) = 3\operatorname{tr}(K^\top S K)$). Every theorem, counterexample, algebraic identity, and sharp spectral barrier below is verified without floating-point arithmetic in [verify_neon168.py](verify_neon168.py) (passing `tools/audit_zero_float.py` with exit `0`, `0` floats, `0` raw `/`, `0` warnings). No `.lean` files were edited.

---

## 1. Spectral $CH(3)$: Exact Contrast Between $q = 2$, Shortcut-Free $q = 3$, and General $Q\mathrm{Free}(3)$

For a finite loopless digraph $D = (V, A)$ ($|V| = n$) and nonnegative vertex weights $w \in \mathbb{R}_{\ge 0}^V$ with total mass $W = \sum_i w_i > 0$, Collatz–Wielandt yields
$$\min_{i \in V} (A w)_i \;=\; \min_{i \in V} \frac{(A \operatorname{diag}(w)\mathbf{1})_i}{\mathbf{1}_i} \;\le\; \rho\bigl(A \operatorname{diag}(w)\bigr) \;=\; \max_{v > 0} \min_{i \in V} \frac{(A \operatorname{diag}(w) v)_i}{v_i}.$$
Thus **Weighted Spectral $CH(q)$** ($\rho(A\operatorname{diag}(w)) < W/q$) strictly implies weighted $CH(q)$. We first prove that this spectral strengthening **does** hold unconditionally at $q = 2$ and on all shortcut-free $Q\mathrm{Free}(3)$ digraphs, and then **completely refute** it on general $Q\mathrm{Free}(3)$ digraphs.

### Theorem 1 (Weighted Spectral $CH(2)$ & Shortcut-Free $Q\mathrm{Free}(3)$ $\frac{1}{4}$-Theorem)
Let $D = (V, A)$ be a finite loopless digraph and $w \in \mathbb{R}_{\ge 0}^V$ with $W = \sum_{i \in V} w_i > 0$.
1. **Weighted Spectral $CH(2)$:** If $D$ is $Q\mathrm{Free}(2)$ (oriented, $A + A^\top \le J - I$), then
   $$\rho\bigl(A \operatorname{diag}(w)\bigr) \;<\; \frac{W}{2} \qquad \text{(and unweighted } \rho(A) \le \frac{n - 1}{2}\text{, sharp on regular tournaments).}$$
2. **Weighted Shortcut-Free $Q\mathrm{Free}(3)$ $\frac{1}{4}$-Bound:** If $D$ is $Q\mathrm{Free}(3)$ and **shortcut-free** ($A \circ A^2 = 0$, i.e. no transitive triangles), then
   $$\rho\bigl(A \operatorname{diag}(w)\bigr) \;\le\; \frac{W}{4} \qquad \text{(sharp on } C_4 \text{ and balanced bipartite orientations).}$$

**Proof.** By continuity in $w$ and passing to the dominant strongly connected component on $\operatorname{supp}(w)$, assume $w > 0$ and let $v > 0$ satisfy $A \operatorname{diag}(w) v = \rho v$ with $\rho = \rho(A\operatorname{diag}(w)) > 0$. Set $z_i := w_i v_i > 0$. Multiplying on the left by $v^\top \operatorname{diag}(w)$ gives $\rho \sum_i w_i v_i^2 = z^\top A z = \frac{1}{2} z^\top (A + A^\top) z$.
- *(1)* Since $A + A^\top \le J - I$ and $z > 0$, $z^\top(A + A^\top)z \le (\sum_i z_i)^2 - \sum_i z_i^2 < (\sum_i z_i)^2$. By Cauchy–Schwarz, $(\sum_i z_i)^2 = (\sum_i \sqrt{w_i}\cdot \sqrt{w_i}v_i)^2 \le W \sum_i w_i v_i^2$, yielding $\rho < W/2$ (and for $w = \mathbf{1}$, $\|z\|_2^2 \ge \frac{1}{n}(\sum z_i)^2$ gives $\rho \le \frac{n-1}{2}$).
- *(2)* A $Q\mathrm{Free}(3)$ digraph without transitive triangles has a **triangle-free** underlying undirected graph $G_{\mathrm{undir}}$ with adjacency matrix $A + A^\top$. By the Motzkin–Straus theorem ($\omega(G_{\mathrm{undir}}) \le 2$), $z^\top(A + A^\top)z \le \frac{1}{2}(\sum_i z_i)^2$. Dividing by $2$ and applying Cauchy–Schwarz gives $\rho \sum_i w_i v_i^2 \le \frac{1}{4} W \sum_i w_i v_i^2$, hence $\rho \le W/4$. $\square$

### Theorem 2 (Exact Refutation of Unweighted, Weighted, & $(I + 3A)$ Spectral $CH(3)$)
Let $C_m[T_{k_0}, \dots, T_{k_{m-1}}]$ ($m \ge 4$) denote the lexicographic blow-up of the directed $m$-cycle $C_m$ by transitive tournaments $T_{k_b}$ (acyclic on $\{0, \dots, k_b - 1\}$ with $i \to j \iff i < j$). Every such digraph is strongly connected and $Q\mathrm{Free}(3)$.
1. **Exact Closed-Form Weighted Characteristic Equation:** For arbitrary positive vertex weights $w_{b, j} > 0$, the Perron eigenvalue $\rho = \rho(A \operatorname{diag}(w))$ is the unique positive root of
   $$\prod_{b=0}^{m-1} \left[\prod_{j=0}^{k_b - 1} \left(1 + \frac{w_{b, j}}{\rho}\right) - 1\right] \;=\; 1.$$
   In particular, for fixed fiber totals $p_b = \sum_{j=0}^{k_b - 1} w_{b, j}$, $\rho$ is **uniquely maximized** when $w_{b, j} = p_b / k_b$ is uniform within every fiber; for equal fibers $T_k$ ($m = 4, n = 4k$), uniform $w = \mathbf{1}$ is the unique global maximizer on the simplex (by concavity of $x \mapsto \ln((1 + x/k)^k - 1)$), yielding
   $$\rho\bigl(C_4[T_k]\bigr) \;=\; \frac{1}{2^{1/k} - 1}, \qquad \lim_{k \to \infty} \frac{\rho(C_4[T_k])}{4k} \;=\; \frac{1}{4 \ln 2} \;\approx\; 0.36067376 \;>\; \frac{1}{3}.$$
   More generally, for any $d$-regular $Q\mathrm{Free}(3)$ base $G$ of order $m$, $\rho(G[T_k])/(mk) \to \frac{1}{m \ln(1 + 1/d)}$, which is strictly maximized at $G = C_4$ ($d = 1, m = 4$).
2. **Sharp Finite Refutations (`verify_neon168.py`, Suite 2):**
   - **Against $\rho(A) \le (n-1)/3$ ($n = 8$):** $C_4[T_2]$ has $\rho = 1 + \sqrt{2} \approx 2.414214 > 7/3$, certified by $v = (7, 5)^4 \in \mathbb{Z}_{>0}^8$ satisfying $3(Av)_i > 7 v_i$ for all $i$. (Exhaustive checks show $n \le 6$ never breaks $(n-1)/3$.)
   - **Against $\rho(A) < n/3$ ($n = 19$ and $n = 20$):** $C_4[T_4, T_5, T_5, T_5]$ ($n = 19$, smallest order in the $C_4[T]$ family, improving `ch-corpus`'s $n = 20$ `NoThreeSpectralGrowthControl`) has $\rho \approx 6.343640 > 19/3$, certified by an explicit 19-entry integer Collatz–Wielandt witness $v_{19} > 0$ with $\min_i (3(Av_{19})_i - 19 v_{19, i}) = 27 > 0$. On $C_4[T_5]$ ($n = 20$), $v_i = 23^{4-i} 20^i$ satisfies $3(Av)_i = 20 v_i + 36343 > 20 v_i$, and $(1 + \frac{3}{4k})^k > 2 \iff k \ge 5$ proves $\rho(C_4[T_k]) > n/3$ for **all** $k \ge 5$.
   - **Against $(I + 3A)$-spectral contraction $\rho((I + 3A)\operatorname{diag}(w)) \le W$ (exact minimum order $n = 5$):** On $C_4[T_2, K_1, K_1, K_1]$ ($n = 5$), $w = (1, 1, 2, 2, 2)$ ($W = 8$) and $v = (142, 100, 118, 119, 120)$ satisfy $((I+3A)\operatorname{diag}(w)v)_i > 8 v_i$ for all $i$ (shrinking `ch-corpus`'s 11-vertex `SideReviewSpectralRelaxationControl` to the exact minimum $n = 5$; for $n \le 4$, every $Q\mathrm{Free}(3)$ digraph is a subgraph of $C_4$, where AM-GM gives $\prod_{i=0}^3 (W - w_i) \ge (\frac{3}{4}W)^4 \ge 81 \prod w_i$, forcing $\rho((I+3A)\operatorname{diag}(w)) \le W$).
3. **Why $\rho(A\operatorname{diag}(w)) > W/3$ Does NOT Contradict $CH(3)$:** Blowing up a weighted witness $w$ with $\rho(A\operatorname{diag}(w)) > W/3$ merely reproduces an unweighted $Q\mathrm{Free}(3)$ digraph with $\rho(A)/n > 1/3$ (by independent-twin blow-up invariance $\sup_{\text{unweighted}} \rho(A)/n = \sup_{\text{weighted}} \rho(A\operatorname{diag}(w))/W$). It never violates $CH(3)$ because Collatz–Wielandt evaluates at the **non-constant** Perron vector $v$ rather than $\mathbf{1}$: on $C_4[T_k]$, $\delta^+(C_4[T_k]) = k = n/4 < n/3$, while reweighting vertices by $w' = v$ evaluates $(Av)_i = \rho v_i$ against $\frac{1}{3}\sum_j v_j$, and at the sink $i_{\min} = k-1$ we have $v(1)/\int_0^1 v = \ln 2 \implies (Av)(1)/\sum v = \frac{1}{4\ln 2} \cdot \ln 2 = \frac{1}{4} < \frac{1}{3}$! (In fact, $C_4[T_5]$ satisfies $v_4 + 3(Av)_4 < \sum v_j$.)

**Proof of (1).** On fiber $b$, $\rho v_{b, i} = \sum_{j = i+1}^{k_b - 1} w_{b, j} v_{b, j} + S_{b+1}$ where $S_b := \sum_{j=0}^{k_b - 1} w_{b, j} v_{b, j}$. Subtracting row $i+1$ from row $i$ gives $v_{b, i} = (1 + w_{b, i+1}/\rho) v_{b, i+1}$, and $\rho v_{b, k_b - 1} = S_{b+1}$. Telescoping yields
$$S_b = w_{b, 0} v_{b, 0} + \rho(v_{b, 0} - v_{b, k_b - 1}) = \left[\prod_{j=0}^{k_b - 1}\left(1 + \frac{w_{b, j}}{\rho}\right) - 1\right] S_{b+1}.$$
Multiplying over $b = 0, \dots, m - 1$ cancels $\prod S_b > 0$ and gives the exact characteristic equation. AM-GM maximizes $\prod_j (1 + w_{b,j}/\rho)$ at equal $w_{b,j} = p_b/k_b$. $\square$

**Global Extremal Search (Can Anything Beat $\frac{1}{4\ln 2}$?):** Across exhaustive $n \le 6$ ($1{,}227{,}194$ graphs at $n = 6$), multi-start 8-core SA with vertex-cloning moves ($n \in \{12, 16, 18, 19, 20, 24, 32\}$), $T_\infty$-blowups of 8 structured $Q\mathrm{Free}(3)$ bases ($C_4, C_5, I(7,2), I(10,3), I(13,4), \operatorname{Circ}_{11}(1,2,4), \operatorname{Circ}_8(1,2), K_{3,3}-M$ — **all** collapsing onto an induced $C_4$ at $0.36067376$), and continuum mirror-ascent on the circular $1/3$-shift $W_{1/3}$ ($N \in \{31, 61, 91, 180\}$), **nothing ever exceeded $\frac{1}{4\ln 2} \approx 0.36067376$** (every discrete order $n \ge 8$ was matched or unbeaten by $C_4[T_{\lfloor n/4\rfloor}, \dots]$). Note also that at any interior maximizer of $\rho(A\operatorname{diag}(w))$ on the simplex $\Delta_n$, the exact eigenvalue derivative
$$\frac{\partial \rho(A\operatorname{diag}(w))}{\partial w_j} \;=\; \frac{(u^\top A)_j v_j}{u^\top v} \;=\; \rho \cdot \frac{\pi_j}{w_j}$$
forces the Parry stationary law $\pi_j = \frac{u_j v_j}{u^\top v}$ to equal $w_j$ identically!

---

## 2. Parry / Ruelle–Bowen Maximal-Entropy Walks, Uniform Walks, & Optimal-Transport / Entropy Bounds

### Theorem 3 (Complete Refutation of Stationary, Doubly-Stochastic Parry, Sinkhorn-OT, and Uniform-Walk Entropy Bounds at $1/3$)
1. **Exact $Q\mathrm{Free}(2)$ Entropy Proof (Baseline):** For any stationary Markov chain $(X_0, X_1)$ supported on an oriented ($Q\mathrm{Free}(2)$) digraph $D$ with stationary law $\pi$ and edge set $E$, $E \cap E^\top = E \cap \Delta = \varnothing$ gives $(\pi \otimes \pi)(E) \le \frac{1 - \|\pi\|_2^2}{2}$. By the data-processing / log-sum inequality on KL divergence,
   $$I(X_0; X_1) \;=\; D_{\mathrm{KL}}(P_{X_0, X_1} \| \pi \otimes \pi) \;\ge\; \log \frac{1}{(\pi \otimes \pi)(E)} \;\ge\; \log \frac{2}{1 - \|\pi\|_2^2} \;>\; \log 2,$$
   so $H(X_1 \mid X_0) < H(X_0) - \log 2 \le \log(n/2)$ (and $\le \log\frac{n-1}{2}$ for uniform $\pi$).
2. **Total Failure of Stationary, Doubly-Stochastic Parry, & Sinkhorn-OT Bounds at $q = 3$:** On every $C_4[T_k]$ ($k \ge 1$, $n = 4k$), working algebraically in $\mathbb{Q}[\rho]/((\rho+1)^k - 2\rho^k)$, the right and left Perron eigenvectors are
   $$v_{(b, i)} = (\rho + 1)^{k - 1 - i} \rho^i, \qquad u_{(b, i)} = (\rho + 1)^i \rho^{k - 1 - i}, \qquad u_{(b, i)} v_{(b, i)} = \bigl(\rho(\rho + 1)\bigr)^{k - 1} \equiv \text{const}.$$
   Consequently (`verify_neon168.py`, Suite 3):
   - The Parry stationary distribution is **exact uniform**: $\pi_i = \frac{1}{n}$ for all $i \in V$, so $H(X_t) = \log n$ at every step $t \ge 0$.
   - The Parry kernel $P_{\mathrm{Parry}}(i, j) = \frac{A_{ij} v_j}{\rho v_i}$ is **exact doubly stochastic** and is a rank-1 diagonal scaling of $A$; by uniqueness of Sinkhorn scaling, **$P_{\mathrm{Parry}} = Q_{\mathrm{Sinkhorn}}(A)$** (the exact entropy-regularized optimal-transport coupling with uniform marginals and zero cost on $A$, $+\infty$ off $A$).
   - The support of $C_4[T_k]$ partitions $V \times V$ with **zero slack** into $\Delta \sqcup E_1^\top \sqcup (E_1 \cup E_2)$ ($|E_1| = 6k^2 - 2k$, $|E_2| = 10k^2 - 6k$, $|E_1 \cup E_2| = 10k^2 - 2k$; Suite 7), obeying **all** $Q\mathrm{Free}(3)$ multi-step support prohibitions for every horizon $T \ge 1$.
   - Yet for all $k \ge 5$ ($n \ge 20$), the entropy rate and Sinkhorn-OT KL divergence strictly breach the $1/3$ barrier:
     $$H_{\mathrm{Parry}}(X_1 \mid X_0) = \log \rho(C_4[T_k]) > \log(n/3), \qquad I_{\mathrm{Parry}}(X_0; X_1) = D_{\mathrm{KL}}(Q_{\mathrm{Sinkhorn}} \| U \otimes U) = \log(n/\rho) \searrow \log(4\ln 2) \approx 1.01978 < \log 3 \approx 1.09861.$$
   Therefore **no** Shannon, non-Shannon, Shearer, KL-divergence, or multi-marginal optimal-transport inequality on arbitrary (or even uniform-marginal doubly-stochastic!) stationary Markov chains supported on $Q\mathrm{Free}(3)$ digraphs can ever prove $H(X_1 \mid X_0) \le \log(n/3)$ or $I(X_0; X_1) \ge \log 3$.
3. **Total Failure Even for the Uniform Out-Step Random Walk $P^{\mathrm{unif}}_{ij} = A_{ij}/d^+(i)$:** On $C_4[T_k]$, $d^+(b, i) = 2k - 1 - i$, and the exact stationary distribution of $P^{\mathrm{unif}}$ has the closed form (`verify_neon168.py`, Suite 3):
   $$\pi^{\mathrm{unif}}_{(b, j)} \;=\; \frac{1}{4 H_{k, 2k}} \cdot \frac{1}{2k - j}, \qquad H_{k, 2k} := \sum_{j=0}^{k-1} \frac{1}{2k - j} \;\xrightarrow{k \to \infty}\; \ln 2.$$
   Passing to the continuum limit ($s = 2 - u \in [1, 2]$, $\pi(u) = \frac{1}{(2-u)\ln 2}$, $d(u) = \frac{2-u}{4}$) yields exact closed forms strictly exceeding $1/3$ for **all three** natural functionals (each certified on finite $k$ via exact zero-float `Fraction` interval bounds in Suite 3):
   $$\frac{\mathbb{E}_{\pi^{\mathrm{unif}}}[d^+]}{n} \to \frac{1}{4\ln 2} \approx 0.36067 \;(k \ge 5), \qquad \frac{e^{H_{\mathrm{unif}}(X_1 \mid X_0)}}{n} \to \frac{1}{2\sqrt{2}} \approx 0.35355 \;(k \ge 8), \qquad \frac{e^{H_{\mathrm{unif}}(X_0, X_1) - \log n}}{n} \to \frac{\ln 2}{2} \approx 0.34657 \;(k \ge 12).$$

**Proof of (3).** Check stationary balance on one fiber for $q_j \propto (2k - j)^{-1}$: $q_j - q_{j-1} = q_{j-1}/(2k - j) = q_{j-1}/d_{j-1}$ holds identically because $\frac{1}{2k-j} - \frac{1}{2k-j+1} = \frac{1}{(2k-j)(2k-j+1)} = \frac{1}{2k-j+1}\cdot\frac{1}{d_{j-1}}$, and $\sum_{i=0}^{k-1} \frac{1}{(2k-i)(2k-1-i)} = \frac{1}{k} - \frac{1}{2k} = \frac{1}{2k} = (2k - 0)^{-1}$, matching $q_0$. In the continuum limit: $\int_1^2 \frac{\ln s}{s}\,ds = \frac{(\ln 2)^2}{2}$, giving $H_{\mathrm{unif}}(X_1 \mid X_0) - \log n = \frac{1}{\ln 2}\cdot\frac{(\ln 2)^2}{2} - 2\ln 2 = -\frac{3}{2}\ln 2$ and $H_{\mathrm{unif}}(X_0) - \log n = \frac{1}{2}\ln 2 + \ln\ln 2$, whose sum is $\ln\frac{\ln 2}{2}$. $\square$

| $C_4[T_k]$ | $n$ | $\rho / n$ (Parry) | $I_{\mathrm{Parry}}(X_0; X_1)$ | $I_{\mathrm{Parry}}(X_0; X_2)$ | $e^{H_{\mathrm{unif}}(X_1\mid X_0)}/n$ | $e^{H_{\mathrm{unif}}(X_0,X_1)-\ln n}/n$ | $\mathbb{E}_{\pi^{\mathrm{unif}}}[d^+]/n$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $k=4$ | 16 | $0.330326$ | $1.10768$ | $0.72095$ | $0.324278$ | $0.319290$ | $0.331496$ |
| $k=5$ | 20 | **$0.336251$** | **$1.08990$** | $0.69249$ | $0.329927$ | $0.324530$ | **$0.337216$** |
| $k=8$ | 32 | **$0.345274$** | **$1.06342$** | $0.65309$ | **$0.338589$** | $0.332582$ | **$0.345897$** |
| $k=12$ | 48 | **$0.350357$** | **$1.04880$** | $0.63288$ | **$0.343502$** | **$0.337162$** | **$0.350777$** |
| $k=\infty$ | $\infty$ | $\frac{1}{4\ln 2} \approx 0.360674$ | $\ln(4\ln 2) \approx 1.01978$ | — | $\frac{1}{2\sqrt{2}} \approx 0.353553$ | $\frac{\ln 2}{2} \approx 0.346574$ | $\frac{1}{4\ln 2} \approx 0.360674$ |

*(Bold entries breach the $1/3$ / $\ln 3 \approx 1.09861$ threshold.)*

---

## 3. Unconditional Global Non-Regular Spectral & Entropy Bound ($\sqrt{5}$) and Real Perron-Balanced Hermitian–Skew Theorem

While Spectral $CH(3)$ fails at $1/3$, we now prove an **unconditional all-$N$ global upper bound** strictly beating the $Q\mathrm{Free}(2)$ wall $1/2$ for **every** (non-regular, non-normal, weighted) $Q\mathrm{Free}(3)$ digraph, and establish the **exact** power and sharp wall of the Perron-balanced Hermitian–Skew decomposition $B = S + K$.

### Theorem 4 (Sharp $\sqrt{5}$ Schur-Trace Global Bound & Purely Real Perron-Balanced Hermitian–Skew Theorem)
1. **Unconditional Weighted Global Spectral & Parry-Entropy Bound:** For **every** finite $Q\mathrm{Free}(3)$ digraph $D = (V, A)$ and **every** $w \in \mathbb{R}_{\ge 0}^V$ with $W = \sum_i w_i > 0$,
   $$\sqrt{5}\,\rho\bigl(A \operatorname{diag}(w)\bigr)^2 \;\le\; \sum_{i \to j} w_i w_j \;<\; \frac{W^2}{2} \quad\Longrightarrow\quad \rho\bigl(A \operatorname{diag}(w)\bigr) \;<\; \frac{W}{20^{1/4}} \;\approx\; 0.4728708\, W.$$
   In particular, for **every** (possibly non-regular) $Q\mathrm{Free}(3)$ digraph $D$ and **every** stationary Markov chain $(X_0, X_1)$ supported on $D$,
   $$H(X_1 \mid X_0) \;\le\; \log \rho(A) \;\le\; \frac{1}{2}\log\!\left(\frac{|E(D)|}{\sqrt{5}}\right) \;<\; \log\!\left(\frac{n}{20^{1/4}}\right),$$
   and on every **$d$-regular** (possibly non-normal) $Q\mathrm{Free}(3)$ digraph, $\mathbf{\sqrt{5}\,d \le n}$ ($d/n \le 0.4472136$, strictly sharpening `BallGrowthAndSpectral.lean`'s $30/67 \approx 0.4477612$).
2. **Purely Real Perron-Balanced Hermitian–Skew Theorem:** Let $D$ be any strongly connected $Q\mathrm{Free}(3)$ digraph with right/left Perron eigenvectors $A v = \rho v$, $u^\top A = \rho u^\top$ ($u, v > 0$), and form the **Perron-balanced similarity** $B := D_{\sqrt{u/v}} A D_{\sqrt{v/u}} = S + K$ ($S = \frac{1}{2}(B + B^\top)$, $K = \frac{1}{2}(B - B^\top)$) and unit vector $\psi_i := \sqrt{u_i v_i / (u^\top v)}$. Then:
   - $B \psi = B^\top \psi = \rho \psi$, hence $S \psi = \rho \psi$, $K \psi = 0$, and **$\|B\|_2 = \sigma_1(B) = \rho$ identically** (even for non-regular, non-normal $D$!).
   - In an orthonormal eigenbasis $\{e_a\}_{a=1}^{n-1}$ of $S_\perp := S|_{\psi^\perp}$ with $S_\perp e_a = \mu_a e_a$ and $p_a := \|K e_a\|_2^2 \ge 0$, every mode satisfies **$\mu_a^2 + p_a \le \rho^2$** unconditionally without normality.
   - Using zero complex numbers and zero Schur triangularization,
     $$\|B\|_F^2 \;\ge\; \sqrt{5}\,\rho(A)^2.$$
3. **Exact Sharpness Barrier:** The constant $\sqrt{5}$ (i.e. $d/n \le 1/\sqrt{5} \approx 0.447214$) is **100% sharp** for BOTH the complex Schur-trace 3-moment system ($\operatorname{tr}(A^k)=0$ for $k=1,2,3$, $|\lambda_j| \le \rho$, $\sum |\lambda_j|^2 \le \|A\|_F^2$) AND the abstract Hermitian–Skew 3-moment system ($\mu_a^2 + p_a \le \rho^2$, $\operatorname{tr}(S)=0$, $\operatorname{tr}(S^2) = \|K\|_F^2 = \frac{1}{2}\|B\|_F^2$, $\operatorname{tr}(S^3) = 3\operatorname{tr}(K^\top S K)$ — even with $\operatorname{tr}(S^3) \ge \text{Goodman}$!).

**Proof.**
*(1)* Form $M := \operatorname{diag}(\sqrt{w}) A \operatorname{diag}(\sqrt{w})$, which is nonnegative and has the same nonzero eigenvalues $\lambda_0 = \rho, \lambda_1, \dots, \lambda_{n-1}$ as $A\operatorname{diag}(w)$ (so $|\lambda_j| \le \rho$ by Perron–Frobenius), $\operatorname{tr}(M^k) = 0$ for $k = 1, 2, 3$, and $\|M\|_F^2 = \sum_{i \to j} w_i w_j \le \frac{1}{2}(W^2 - \sum w_i^2) < W^2/2$. Normalize $\rho = 1$ (if $\rho = 0$ the claim is trivial) and set $a := \frac{3(\sqrt{5}-1)}{5}$, $b := \frac{2(\sqrt{5}-1)}{5}$ ($a + b = \sqrt{5} - 1$). For any $z = r e^{i\theta}$ with $r \in [0, 1]$ and $t = \cos\theta \in [-1, 1]$,
$$|z|^2 + a \operatorname{Re}(z^2) + b \operatorname{Re}(z^3) \;=\; r^2\bigl(1 + a(2t^2 - 1) + b r (4t^3 - 3t)\bigr).$$
Since this is affine in $r \in [0, 1]$, it suffices to check $r = 0$ and $r = 1$:
- at $r = 0$: $1 + a(2t^2 - 1) \ge 1 - a = \frac{8 - 3\sqrt{5}}{5} > 0$;
- at $r = 1$: exact factorization in $\mathbb{Q}(\sqrt{5})[t]$ (`verify_neon168.py`, Suite 4):
  $$1 + a(2t^2 - 1) + b(4t^3 - 3t) \;=\; \frac{8(\sqrt{5}-1)}{5}\left(t - \frac{\sqrt{5}-1}{4}\right)^2\left(t + \frac{1 + 2\sqrt{5}}{4}\right) \;\ge\; 0 \qquad \forall t \in [-1, 1].$$
Summing over $z = \lambda_j/\rho$ ($j = 1, \dots, n - 1$) and using $\sum_{j=1}^{n-1} \lambda_j^2 = -\rho^2$, $\sum_{j=1}^{n-1} \lambda_j^3 = -\rho^3$ gives $\sum_{j=1}^{n-1} |\lambda_j|^2 \ge (a + b)\rho^2 = (\sqrt{5} - 1)\rho^2$. By Schur's inequality, $\sqrt{5}\rho^2 \le \rho^2 + \sum_{j=1}^{n-1} |\lambda_j|^2 \le \|M\|_F^2$.

*(2)* Since $B \ge 0$ and $(B^\top B)\psi = B^\top(\rho\psi) = \rho^2\psi$ with $\psi > 0$, Perron–Frobenius on the nonnegative symmetric matrix $B^\top B$ forces $\lambda_{\max}(B^\top B) = \rho^2$, i.e. $\|B\|_2 = \rho$. For any unit vector $e$, $\|S e\|_2^2 + \|K e\|_2^2 = \frac{1}{2}(\|B e\|_2^2 + \|B^\top e\|_2^2) \le \|B\|_2^2 = \rho^2$; applying this to $e_a$ gives $\mu_a^2 + p_a \le \rho^2$. Normalize $\rho = 1$ and set $E := \frac{1}{2}\|B\|_F^2 = \|S\|_F^2 = \|K\|_F^2$. On $\psi^\perp$: $\sum (p_a - \mu_a^2) = 1$ and $\sum (3\mu_a p_a - \mu_a^3) = 1$ (from $\operatorname{tr}(B^2) = \operatorname{tr}(B^3) = 0$). Set $c_1 := \frac{2 + 3\sqrt{5}}{10}$ and $c_2 := \frac{\sqrt{5} - 1}{5}$ ($c_1 + c_2 = \frac{\sqrt{5}}{2}$). For every $(\mu, p)$ with $\mu \in [-1, 1]$ and $p \in [0, 1 - \mu^2]$, the affine-in-$p$ expression $\Psi(\mu, p) := (1 - c_1 - 3 c_2 \mu) p + \mu^2(c_1 + c_2 \mu)$ is nonnegative at both endpoints (Suite 4):
- at $p = 0$: $\mu^2(c_1 + c_2 \mu) \ge \mu^2(c_1 - c_2) = \frac{4+\sqrt{5}}{10}\mu^2 \ge 0$;
- at $p = 1 - \mu^2$: $\Psi(\mu, 1 - \mu^2) = \frac{4(\sqrt{5}-1)}{5}\left(\mu - \frac{\sqrt{5}-1}{4}\right)^2\left(\mu + \frac{1+2\sqrt{5}}{4}\right) \ge 0$.
Summing $\Psi(\mu_a, p_a) \ge 0$ gives $E - c_1 - c_2 \ge 0 \implies \frac{1}{2}\|B\|_F^2 \ge \frac{\sqrt{5}}{2}\rho^2$.

*(3)* Equality holds in the limit with weight $w_1 = \sqrt{5} - 1$ at $z = e^{\pm 2\pi i/5}$ (real part $\mu_1 = \frac{\sqrt{5}-1}{4}$, $p_1 = (1 - \mu_1^2) w_1 = \frac{\sqrt{5}}{2}$) plus $L \to \infty$ real atoms at $-\varepsilon$ ($L\varepsilon = 1 + w_1\mu_1$, $p = 0$), which satisfies all moment constraints and Goodman's bound $\operatorname{tr}(S^3) \ge E(2 - E)$ (Suite 4). $\square$

---

## 4. Breaking the Non-Normal Wall to $0.40$ / $0.397030$ — and the Exact Barrier Below $1/3$

On any **$d$-regular** $Q\mathrm{Free}(3)$ digraph ($B = A$, $\rho = d$, $\psi = \frac{1}{\sqrt{n}}\mathbf{1}$), $2S = A + A^\top$ is the $0/1$ adjacency matrix of a $2d$-regular undirected graph $G$ whose complement $\overline{G}$ is $(n - 1 - 2d)$-regular. Injecting this **single** real-matrix fact into the Hermitian–Skew identity crushes the non-normal spectral wall from $0.4478$ (`BallGrowthAndSpectral.lean`) down below $0.40$ in 7 lines — and simultaneously locates the **exact** cubic wall of the entire complement-eigenvalue Hermitian–Skew program.

### Theorem 5 (7-Line Real Non-Normal $5d + 3 \le 2n$ Theorem, Sharp $0.397030$ Cubic Bound, & Exact Barrier)
Let $D$ be **any** (possibly non-normal!) $d$-regular $Q\mathrm{Free}(3)$ digraph on $n$ vertices ($d \ge 1$).
1. **7-Line Non-Normal Bound:** $\mathbf{5 d + 3 \;\le\; 2 n}$ (i.e. $d/n \le 2/5 = 0.4000$, with **exact equality** $5(1) + 3 = 2(4)$ on $C_4$).
2. **Sharp Cubic Refinement with $\|A\|_2 = d$:** Let $t_* \approx 0.2593514$ be the unique root in $(0, 1/3)$ of $6 t^3 - t^2 - 4 t + 1 = 0$. Then
   $$\frac{d}{n} \;<\; \frac{1}{2(1 + t_*)} \;\approx\; 0.3970298.$$
3. **Exact Spectral Barrier (Cannot Reach $1/3$):** The constant $\frac{1}{2(1 + t_*)} \approx 0.397030$ is **sharp** for the entire complement-eigenvalue Hermitian–Skew 3-moment system, **even when augmented simultaneously with $\|A\|_2 = d$, Goodman's triangle lower bound $\operatorname{tr}(S^3) \ge \frac{nd(4d - n)}{8}$, and complement-triangle nonnegativity $\operatorname{tr}(A_{\overline{G}}^3) \ge 0$**: an explicit 4-atom exact rational feasible witness exists at $t = 13/50$ ($d/n = 25/63 \approx 0.396825 > 1/3$; `verify_neon168.py`, Suite 5).

**Proof.**
Write $A = S + K$ with $S\mathbf{1} = d\mathbf{1}$, $K\mathbf{1} = 0$. On $V_\perp = \mathbf{1}^\perp$, $2S_\perp = -I - A_{\overline{G}}|_{V_\perp}$. Since $A_{\overline{G}}$ is symmetric, nonnegative, and $(n - 1 - 2d)$-regular ($n - 1 - 2d \ge 0$ by $Q\mathrm{Free}(2)$), every eigenvalue of $A_{\overline{G}}$ lies in $[-(n-1-2d), n-1-2d]$, forcing every eigenvalue $\mu_a$ of $S_\perp$ to obey
$$-\frac{n - 2d}{2} \;\le\; \mu_a \;\le\; \frac{n - 2d - 2}{2} \;<\; \frac{n - 2d}{2}.$$
Also $\sum_{a=1}^{n-1} \mu_a^2 = \frac{nd}{2} - d^2 = \frac{d(n-2d)}{2}$, $\sum_{a=1}^{n-1} p_a = \|K_\perp\|_F^2 = \frac{nd}{2}$, and $\operatorname{tr}(A^3) = 0$ gives $d^3 + \sum_{a=1}^{n-1} \mu_a^3 = 3 \sum_{a=1}^{n-1} \mu_a p_a$.

*(1)* Bound the LHS below via $\mu_a \ge -\frac{n-2d}{2}$ and the RHS above via $\mu_a \le \frac{n-2d-2}{2}$:
$$d^3 - \frac{d(n - 2d)^2}{4} \;\le\; d^3 + \sum_{a=1}^{n-1} \mu_a^3 \;=\; 3 \sum_{a=1}^{n-1} \mu_a p_a \;\le\; \frac{3 n d (n - 2d - 2)}{4}.$$
Multiplying by $4/d$ gives $4 d^2 - (n - 2d)^2 \le 3n(n - 2d - 2) \iff 10 n d \le 4 n^2 - 6n \iff 5 d + 3 \le 2 n$.

*(2)* Normalize by $d$: set $E := \frac{n}{2d} = 1 + t$ ($t > 0$), $\tilde\mu_a := \mu_a/d \in [-t, t)$, $\tilde p_a := p_a/d^2 \in [0, 1 - \tilde\mu_a^2]$. Consider
$$\Phi_t(\tilde\mu, \tilde p) \;:=\; \tilde p - t(\tilde p - \tilde\mu^2) - (3\tilde\mu \tilde p - \tilde\mu^3) \;=\; (1 - t - 3\tilde\mu)\tilde p + \tilde\mu^2(t + \tilde\mu).$$
Summing over $a = 1, \dots, n - 1$ telescopes identically to $\sum_a \Phi_t(\tilde\mu_a, \tilde p_a) = E - t\cdot 1 - 1 = 0$. Suppose for contradiction that $t \le t_*$ (so $t < 1/3$ and $P(t) := 6t^3 - t^2 - 4t + 1 \ge 0$). Since $\Phi_t$ is affine in $\tilde p \in [0, 1 - \tilde\mu^2]$, check both endpoints on $[-t, t)$:
- at $\tilde p = 0$: $\Phi_t(\tilde\mu, 0) = \tilde\mu^2(t + \tilde\mu) \ge 0$;
- at $\tilde p = 1 - \tilde\mu^2$: exact bivariate polynomial identity (`verify_neon168.py`, Suite 5):
  $$\Phi_t(\tilde\mu, 1 - \tilde\mu^2) \;=\; (t - \tilde\mu)\bigl(3 + t - 6t^2 - (6t - 1)\tilde\mu - 4\tilde\mu^2\bigr) + \bigl(6t^3 - t^2 - 4t + 1\bigr).$$
  The concave quadratic $q_t(\tilde\mu) = 3 + t - 6t^2 - (6t-1)\tilde\mu - 4\tilde\mu^2$ takes values $q_t(t) = 3 + 2t - 16t^2 > 1$ and $q_t(-t) = 3 - 4t^2 > 2$ for all $t \in [0, 1/3]$, so $q_t(\tilde\mu) > 1$ on $[-t, t]$. Because $\tilde\mu_a < t$ strictly on the right endpoint, $\Phi_t(\tilde\mu_a, 1 - \tilde\mu_a^2) > 0$ strictly for every $a$, hence $\Phi_t(\tilde\mu_a, \tilde p_a) > 0$ whenever $\tilde p_a > 0$. Since $\sum_a \tilde p_a = E > 0$, we obtain $0 = \sum_a \Phi_t(\tilde\mu_a, \tilde p_a) > 0$, contradiction! Thus $t > t_*$.

*(3)* Verified directly in exact `Fraction` arithmetic at $t = 13/50$ (`verify_neon168.py`, Suite 5D) with atoms $\mu \in \{+13/50, -1/4, -1/100, -1/200\}$ ($p_1 = E = 63/50$, $p_2 = p_3 = p_4 = 0$). $\square$

---

## 5. The Surviving Spectral Frontier: Eulerian $Q\mathrm{Free}(3)$ Rigidity

Why did $C_4[T_k]$ break Spectral $CH(3)$? Exclusively through extreme **out-degree vs. in-degree asymmetry** inside $T_k$ ($d^+ - d^- = (k - 1) - 2i$), which makes $C_4[T_k]$ strongly non-Eulerian. What happens if we restrict to **Eulerian** $Q\mathrm{Free}(3)$ digraphs ($d^+(v) = d^-(v)$ for all $v$, or weighted $A w = A^\top w$)?

### Theorem 6 (Eulerian Spectral $CH(3)$ Rigidity on Two Infinite Non-Regular Classes)
1. **Unconditional 2-Orbit Abelian Eulerian Closure:** Let $G$ be any finite abelian group and $D$ any strongly connected $G$-invariant **Eulerian** $Q\mathrm{Free}(3)$ digraph on two orbits $V_0 = G/K_0$, $V_1 = G/K_1$ (unequal sizes $n_0, n_1$ allowed, hence non-regular!). Then $\mathbf{\rho(A) < n/3}$ and $\mathbf{|E(D)| < n^2/3}$.
2. **Transitive-Tournament Eulerian Rigidity ($I(3d+1, d)[T_\infty]$):** Any Eulerian fractional subgraph $W$ ($0 \le W \le A$, $W \mathbf{1} = W^\top \mathbf{1}$) of the maximal non-Eulerian spectral host $I(3d+1, d)[T_\infty]$ ($m = 3d + 1$) obeys the pointwise fiber degree ceiling
   $$D(x) \;\le\; d - 1 + \min(1 + x,\; 2 - x) \;=\; d + \min(x,\; 1 - x) \qquad \forall x \in [0, 1],$$
   locking its average degree strictly below $\frac{d + 1/4}{3d + 1} = \frac{1}{3} - \frac{1}{12(3d+1)} < \frac{1}{3}$. This pointwise cap is attained by the explicit non-regular Eulerian $\alpha = 1/2$ band family ($f_{ij} = \mathbf{1}[0 < j - i \le r]$ internally, $g_{ij} = 1 - \mathbf{1}[i < r \le j,\; j - i \ge r]$ at distance $d$ on $k = 2r$), whose quotient $M$-matrix certifies $\rho(A) < n/3$ (`verify_neon168.py`, Suite 6).
3. **Adversarial Survival:** Across exhaustive $n \le 6$, 8-core discrete Eulerian SA ($n \le 24$), 2,500 union-of-cycles graphs tested for the weighted Eulerian blow-up criterion $\rho((I + 3B)\operatorname{diag}(p)) \le W$ ($B p = B^\top p$), high-variance Eulerian gadgets (windmills, $C_4[I_7, K_1, I_7, K_1]$), and 8-core Frank-Wolfe fractional Eulerian digraphons ($n \le 28$), **zero counterexamples** to $\rho(A) \le (n-1)/3$ or $|E| \le n(n-1)/3$ appeared.

**Proof.**
*(1)* Write $\alpha = n_0/n, \beta = n_1/n$ ($\alpha + \beta = 1$). Eulerian balance forces $n_0(p_{01} n_1) = n_1(p_{10} n_0) \implies p_{01} = p_{10} =: p \in [0, 1/2]$, and internal densities $d_0, d_1 < 1/3$ by Hamidoune's theorem. The quotient matrix is $M = \begin{pmatrix} \alpha d_0 & \beta p \\ \alpha p & \beta d_1 \end{pmatrix}$. If $p \le 1/3$, $M < \frac{1}{3}\begin{pmatrix} \alpha & \beta \\ \alpha & \beta \end{pmatrix} \implies \rho(M) < 1/3$ and $|E|/n^2 < 1/3$. If $p \in (1/3, 1/2]$, Kneser's theorem (as in `Neon 46`, Theorem 5, with $s = 2p > 2/3$) gives $d_0, d_1 < 1 - 2p =: c \in [0, 1/3)$, so $\det M < \alpha\beta(c^2 - p^2) < 0$, and $\rho(M) < \frac{c + \sqrt{c^2 + 4\alpha\beta(p^2 - c^2)}}{2}$ is maximized at $\alpha = \beta = 1/2$, where $\rho(M) < \frac{c + p}{2} = \frac{1 - p}{2} < \frac{1}{3}$; likewise $|E|/n^2 < c(\alpha^2 + \beta^2) + 2p\alpha\beta = c + 2(p - c)\alpha\beta \le \frac{c + p}{2} < \frac{1}{3}$.

*(2)* At any $x \in [0, 1]$, internal out-degree $r_f(x) \le 1 - x$, internal in-degree $c_f(x) \le x$, and distance-$d$ degrees satisfy $r_g(x), c_g(x) \le 1$. Eulerian balance $r_f(x) + r_g(x) = c_f(x) + c_g(x) =: \tilde D(x)$ therefore yields $\tilde D(x) \le \min((1 - x) + 1,\; x + 1) = \min(2 - x, 1 + x)$, whose integral over $[0, 1]$ is $5/4$. $\square$

---

## 6. Adversarial Computational Ledger (Discovery Phase on `datg-v62` & Local)

| Experiment / Attack Vector | Scope | Best Observed Value | Comparison to Threshold |
|---|---|---|---|
| Exhaustive $Q\mathrm{Free}(3)$, $n = 4, 5, 6$ | $549$ ($n=4$), $30{,}535$ ($n=5$), $1{,}227{,}194$ ($n=6$, $0\to 1$) | $\max \rho = 1,\; 1.29065,\; 1.61803$; Eulerian $\max \rho = 1, 1, \sqrt{2}$ | All $< (n-1)/3$ for $n \le 6$ |
| Exact $C_4[T_a, T_b, T_c, T_d]$ sweep ($n \le 20$) | All cyclic partitions of $n = 4 \dots 20$ | $\rho > (n-1)/3$ at **$n = 8$** ($C_4[T_2]$); $\rho > n/3$ at **$n = 19$** ($C_4[T_4,T_5^3]$) | **REFUTES** Spectral $CH(3)$ |
| 8-core general $Q\mathrm{Free}(3)$ SA + cloning | $n \in \{12, 16, 18, 19, 20, 24, 32\}$ (64 runs) | Every $n$ matched $C_4[T_{\lfloor n/4\rfloor}, \dots]$; $0.345274$ at $n=32$ | Never beat $\frac{1}{4\ln 2} = 0.360674$ |
| $T_\infty$-blowups of 8 $Q\mathrm{Free}(3)$ bases + $W_{1/3}$ ($N=180$) | 8 bases $\times 25$ NM restarts; mirror ascent on $\mathbb{Z}_{31}, \mathbb{Z}_{61}, \mathbb{Z}_{91}, \mathbb{Z}_{180}$ | Every base collapsed to $0.36067376$; $W_{1/3}$ peaked at $0.352406$ ($C_4[T_{15}]$) | Never beat $\frac{1}{4\ln 2} = 0.360674$ |
| 8-core Eulerian $Q\mathrm{Free}(3)$ SA & fractional digraphons | Discrete $n \le 24$; fractional LP/Frank-Wolfe $n \le 28$; 2,500 cycle unions | Max $\rho(W)/n = 0.3125$ ($n=16$); max $\rho((I+3B)D_p)/W = 1.000000$ | **0 counterexamples** to Eulerian $CH(3)$ |
| Exact LP moment barriers (Schur & Hermitian–Skew) | 201–401 grid + exact $\mathbb{Q}(\sqrt{5})$ / $\mathbb{Q}$ duals | Schur & HS($\|B\|_2\le\rho$): $\frac{1}{\sqrt{5}} = 0.447214$; HS+CompEig+Goodman: $0.397030$ | Hard spectral wall $> 1/3$ |

---

## 7. Blunt Strategic Verdict on Direction 3

1. **Unconstrained Spectral, Parry-Entropy, Uniform-Walk-Entropy, and Sinkhorn-OT routes to global $CH(3)$ are DEAD at $1/3$.** The single explicit $Q\mathrm{Free}(3)$ family $C_4[T_k]$ simultaneously kills unweighted $\rho(A) < n/3$, weighted $\rho(A\operatorname{diag}(w)) < W/3$, doubly-stochastic uniform-marginal Parry/Sinkhorn entropy bounds ($H_{\mathrm{Parry}} \to \log\frac{n}{4\ln 2} > \log\frac{n}{3}$), and every uniform-walk entropy functional ($H_{\mathrm{unif}}(X_1\mid X_0)$, $H_{\mathrm{unif}}(X_0, X_1) - \log n$, $\mathbb{E}_\pi[d^+]$). Any global information-theoretic or optimal-transport attack on $CH(3)$ **must** encode the minimum out-degree condition $A\mathbf{1} \ge r\mathbf{1}$ directly (not spectral growth or stationary chain entropy), or else restrict to Eulerian/regular digraphs.
2. **Pure 3-moment Hermitian–Skew spectral methods are ALSO structurally capped above $1/3$ — yet produced a dramatic simplification and strengthening of `DATG.Targets.CH.BallGrowthAndSpectral`.** Our 7-line real complement-eigenvalue proof of **$5d + 3 \le 2n$** ($0.4000$, exact on $C_4$) and its sharp **$0.397030$** cubic bound strictly beat `BallGrowthAndSpectral.lean`'s 500-line complex Schur bound $67d \le 30n$ ($0.4478$) while removing all complex numbers and Schur triangularization — **and** our exact rational barrier witness at $25/63 \approx 0.396825$ proves that adding Goodman and complement-triangle inequalities still cannot move past $0.397030$. Pushing spectral methods past $0.3970$ to $1/3$ requires **higher-order graph structure** (4-paths / $A^2 \circ A^\top = 0$ entrywise positivity, not trace moments of $S, K$ alone).
3. **Only TWO genuine research targets survive out of Direction 3:**
   - *(Ready for Lean formalization now)* Theorems 1, 2, 4, and 5 (especially the 7-line real non-normal proof of $5d + 3 \le 2n$, the global non-regular bound $\rho(A\operatorname{diag}(w)) < W/20^{1/4}$, and the exact $C_4[T_k]$ refutation package).
   - *(Open mathematical frontier)* **Eulerian Spectral $CH(3)$** ($\rho(A) \le (n-1)/3$ and $|E| \le n(n-1)/3$ for all Eulerian $Q\mathrm{Free}(3)$ digraphs) and the exact spectral Turán constant $\sup_{Q\mathrm{Free}(3)} \rho(A)/n \stackrel{?}{=} \frac{1}{4\ln 2}$.

---

## 8. Exact Zero-Float Verification Command

```sh
python -u -B -W error tools/audit_zero_float.py studies/targets/ch/neon168_ch3_spectral_entropy_ot_global/verify_neon168.py
```
