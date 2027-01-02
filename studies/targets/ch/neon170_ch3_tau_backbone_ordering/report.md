# Neon 170 (Avenue 2) · Arc Heterogeneity ($\tau(e) = (A^2)_{uv}$, Hasse & Co-Hasse Backbones), Weighted CSS Theorems, Induced-$C_4$ Bridge Tower, & Global Ordering / FAS Coupling for `CH(3)`

**Directed Arithmetic Tensor Geometry (DATG) · Constructive Avenue 2 Strike**  
**Exact Zero-Float Replay:** [`verify_neon170.py`](verify_neon170.py) (`14,059` AST nodes, `0` floats, `0` raw `/`, stdlib-only, `[AST PASS]` + `[RUN PASS]` under `python -u -B -W error tools/audit_zero_float.py`, exit `0`, `0` warnings, `0` `__pycache__`).  
*No `.lean` files were edited.*

---

## Honest Scorecard

Every mathematical claim below is strictly classified as **PROVED [All-$N$]**, **DISPROVED [Counterexample]**, or **OPEN [Exact Barrier]**.

| # | Result / Mechanism | Front | Status | Exact Scope, Proof Summary, or Witness |
|---|---|---|---|---|
| **1** | **Triple Triangle-Free Canonical Backbones ($H(D), H^*(D), H_*^-(D)$) & Exact $3 \times 3$ Arc-Partition Law** | Front 1 | **PROVED [All-$N$]** | **Theorem 1.1.** For every $D \in Q\mathrm{Free}(3)$, the Hasse backbone $H(D) = \{e : \tau(e)=0\}$, forward co-Hasse backbone $H^*(D) = \{e : \phi^+(e)=0\}$, and backward co-Hasse backbone $H_*^-(D) = \{e : \phi^-(e)=0\}$ are **all three** shortcut-free $Q\mathrm{Free}(3)$ (triangle-free oriented), simultaneously obeying $\rho(B D_w) \le W/4$, `WeightedCH(B, 3)`, and weighted CSS $\beta_w(B) \le \frac{1}{2}\gamma_w(B)$ (`Suite 1, 4`). |
| **2** | **Co-Hasse / Locally-Sink ($\mathcal{L}_{\mathrm{sink}}$), Co-Hasse 1-Factor Full `WeightedCH(D, 3)`, $\bar\tau(u) \le 1$ Exact $CH(3)$, & Sink-SCC $\theta$-Spectrum** | Front 1 | **PROVED [All-$N$]** | **Theorem 1.2.** (i) On **all** $D \in \mathcal{L}_{\mathrm{sink}}$ ($d^+_{H^*}(u) \ge 1\ \forall u$: all locally acyclic $Q\mathrm{Free}(3)$, all $I(3d+1, d)$, all $C_4[T_k]$, all circular-arc $Q\mathrm{Free}(3)$, `Circ11/13/14/16`, `D12_plus`): **$1 + 2\bar d + \delta^+(D) \le n \implies 1 + 3\delta^+(D) \le n$** and **$3\min_v w(O_v) \le W - \|w\|_2^2/W$** ($\forall w \ge 0$). (ii) Whenever $H^*(D)$ supports a doubly-stochastic matrix $S$ (e.g. a 1-factor: all $I(3d+1,d)$, all vertex-transitive/Cayley/regular $\mathcal{L}_{\mathrm{sink}}$): **FULL `WeightedCH(D, 3)`** in **4 lines**! (iii) Beyond locally-acyclic: **every** $D \in Q\mathrm{Free}(3)$ with $\bar\tau(u) = \frac{|E(D[O_u])|}{|O_u|} \le 1\ \forall u$ (including all $\max_e \tau(e) \le 1$ and non-locally-acyclic $C_4[C_4, 1^3]$ where $d^+_H(6) = d^+_{H^*}(6) = 0$) satisfies **$1 + 3\delta^+(D) \le n$** (6-line proof!). (iv) On every minimal weighted $CH(3)$ failure, sink SCCs $K_u \subseteq O_u$ give **$3\sigma(1-\sigma) \le \sum x_u x(K_u) - \|x\|_2^2$** and **$\sigma \ge 1 - \frac{\theta}{9} + \frac{3+\theta}{9}\frac{\|x\|_2^2}{\sigma}$** (continuously lifting Neon 167's $8/9$ floor at $\theta=1$ to $1$ as $\theta \to 0$, `Suite 1`). |
| **3** | **Full `WeightedCH(D, 3)` & Exact $W/4$ Floor for ALL Complement-Bipartite $Q\mathrm{Free}(3)$ Digraphs ($\chi(R(D)) \le 2$, i.e. $V = T_a \sqcup T_b$)** | Front 1 | **PROVED [All-$N$]** | **Theorem 1.3.** Every $Q\mathrm{Free}(3)$ digraph whose non-edge graph $R(D)$ is bipartite (covering **all** $C_4[T_{k_0}, T_{k_1}, T_{k_2}, T_{k_3}]$, with $|E|/n^2 \to \frac{3}{8}$ and $\rho(A)/n \to \frac{1}{4\ln 2}$) satisfies **$\min_v w(O_v) \le W/4$** AND **FULL `WeightedCH(D, 3)`** ($\min_v(w_v + 3w(O_v)) \le W$) via a 6-line 4-sink-vertex averaging proof over $\{a_*, y_*, b_*, x_*\}$ (sharp on $C_4$ and $C_4[T_k]$, `Suite 2`). |
| **4** | **Exact Chord-to-Mediator Reciprocal Charging Law (Simultaneously Sharp at $1/3$ on BOTH $I(3d+1, d)$ and $C_4^{(k)} \to C_4^\infty$)** | Front 1 | **PROVED [All-$N$]** | **Theorem 1.4.** Charging each chord $u \to v \in A^{(+)}$ by $\frac{w_u w_v w_z}{\tau_w(u,v)}$ to $z \in O_u \cap I_v$ yields $|A^{(0)}|_m + \sum_z c_m(z) - \sum_z r_m(z) - 2\gamma_m^{\mathrm{unbridged}} = C - 1$, hitting **exact vertex-by-vertex equality** $\frac{d}{3d+1} \to \frac{1}{3}$ on ALL $I(3d+1, d)$ AND $\frac{4^k-1}{3\cdot 4^k} \to \frac{1}{3}$ on ALL $C_4^{(k)} \to C_4^\infty$ (`Suite 3`). |
| **5** | **Unconditional Weighted Chudnovsky–Seymour–Sullivan Theorem ($\beta_w(D) \le \frac{1}{2}\gamma_w(D)$) for ALL Shortcut-Free $Q\mathrm{Free}(3)$ Digraphs & Their Entire Iterated Lexicographic Blow-Up Closure $\mathcal{C}_{\mathrm{CSS}}$** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.1.** (i) **Bipartite oriented graphs:** constructive 6-line best-of-4-orderings + AM-GM proof of $\beta_w(H) \le \frac{1}{2}\gamma_w(H)$ ($\forall w \ge 0$, sharp on $C_4$). (ii) **ALL shortcut-free $Q\mathrm{Free}(3)$ digraphs (arbitrary chromatic number $\chi(H)$ — including $C_5$, Petersen, Grötzsch $\chi=4$, & every backbone $H(D), H^*(D), H_*^-(D)$):** 15-line elementary proof via vertex reduction when $2w(N(u)) + w_u \le W$ and max-weight bipartition $V = N(z) \sqcup (V \setminus N(z))$ otherwise! (iii) **Lexicographic closure $\mathcal{C}_{\mathrm{CSS}}$:** closes unconditionally under arbitrary iterated blow-ups $B[H_0, \dots, H_{k-1}]$ (covering ALL $C_4^{(k)}, C_4^\infty, C_4[T_k], C_4[C_4, 1^3], C_5[T_k], \text{Grötzsch}[T_k, C_4, \dots]$, `Suite 4`). |
| **6** | **Universal Induced-$C_4$ Conflict-Graph Disjointness & Sharp $L^1/L^2/L^3$ Non-Edge Bridge Tower (ALL $Q\mathrm{Free}(3)$)** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.2.** On **every** $D \in Q\mathrm{Free}(3)$ and $w \ge 0$: (i) the non-edge $C_4$-conflict graph $\mathcal{G}_4(D)$ is unconditionally **triangle-free**, yielding $w(\text{induced } C_4) \le \frac{1}{4}\gamma_w(D)^2$; (ii) every induced $C_4$ ($e_1 \sim_{\mathcal{G}_4} e_2$) has **100% disjoint mediator sets** $M_{e_1} \cap M_{e_2} = \varnothing$ ($w(M_{e_1}) + w(M_{e_2}) \le W$); (iii) double-counting + Hölder proves $\sum_{\{z,r\}\in R} w_z w_r \cdot 2\sqrt{a_{zr} b_{zr}} \le \frac{W}{2}\gamma_w(D)$, $w(\text{induced } C_4) \le \min(\frac{1}{4}\gamma_w^2, \frac{W^2}{32}\gamma_w)$, and $\sum_R w_z w_r (a_{zr} b_{zr})^{3/2} \le \frac{W^3}{64}\gamma_w(D)$ (all 3 sharp on $C_4$ & $C_4[T_k]$, `Suite 5`). |
| **7** | **Exact FAS–Exact-Load Cut Coupling, Cyclic-Rotation Flux Majorization, & Finite-Order $\sigma$-Bounds** | Front 2 | **PROVED [All-$N$]** | **Theorem 2.3.** Exact all-subset cut law $e_x(S \to \bar S) = \frac{x(S)}{3} - \frac{x(S)^2}{2} + \frac{1}{6}\|x_S\|_2^2 + \gamma_x(S)$, minimum-FAS suffix identity $\beta_x(D) = \frac{T_k}{3} - \frac{T_k^2}{2} + \frac{1}{6}\|x_{S_k}\|_2^2 + \gamma_x(S_k) + \beta_x(S_k) + \beta_x(\bar S_k)$, net-flux majorization $F(k) \ge 0$, and **exact finite-order** $\beta_x \le c\gamma_x \implies \sigma > \frac{1 + \sqrt{1 + 1/c}}{3}$ ($> 0.8047$ via CSS $c=1$; $> 0.8520$ via Benenson $c=173/246$; **$> \frac{1+\sqrt{3}}{3} \approx 0.91068$** unconditionally on all $\mathcal{C}_{\mathrm{CSS}}$ and under CSS $c=1/2$, beating Neon 167's $8/9$, `Suite 6`). |
| **8** | **Exact Closed-Form $\tau$-Stratified FAS Dichotomy Between $I(3d+1, d)$ and $C_4^{(k)} \to C_4^\infty$** | Front 3 | **PROVED [All-$N$]** | **Theorem 3.1.** On $I(3d+1, d)$: $H(D) = C_{3d+1}$ locks the exact global min FAS, stratum $\tau = k$ has exactly $k+1$ backward arcs, $\frac{\beta}{\gamma} = \frac{d+1}{3d+1} \to \frac{1}{3}$, and $\frac{\mathbb{E}_{A_-}[\tau]}{\mathbb{E}_{A_+}[\tau]} = \frac{2(5d+1)}{7d+1} \to \frac{10}{7}$. On $C_4^{(k)}$ (and non-regular $C_4[C_4, 1^3], C_4[C_4, C_4, 1^2]$): every level has backward fraction $\frac{1}{4}$, $\frac{\mathbb{E}_{A_-}[\tau]}{\mathbb{E}_{A_+}[\tau]} = 1$, and exact loads restore exact CSS saturation $\beta_x/\gamma_x = \beta_m/\gamma_m = \frac{1}{2}$ (even when uniform $\beta_u/\gamma_u \in \{\frac{2}{7}, \frac{1}{4}\}$). Across 80 irregular $x>0, y>0$ digraphs, solving FAS on sparse $H(D)$ alone gave median $1.122\times$ of full $\beta_x(D)$ (`Suite 6`). |
| **9** | **Naive Global 2-Path Separation Bound $\min(w(P_{\mathrm{bad}}), w(M_{\mathrm{bad}})) \le \frac{1}{2}\gamma_w$ on Two-TT Digraphs** | Front 2 | **DISPROVED [Exact Witness]** | Refuted at **$n = 7$** ($4 \times 3$ cross-arc matrix $C_{43}$, $w_A = (1,3,3,2), w_B = (2,1,2)$): $\gamma_w = 17$, $w(P_{\mathrm{bad}}) = w(M_{\mathrm{bad}}) = 10$ ($\frac{10}{17} > \frac{1}{2}$), while the monotone lattice path $(a_0, a_1, b_0, b_1, b_2, a_2, a_3)$ achieves exact $\beta_w = 5 < \frac{17}{2}$ (`Suite 6`). |
| **10** | **Three Sharp Constructive Frontiers:** (A) Universal $L^2$ Bridge-Cut Conjecture $\sum_z \frac{w_z}{w(R_z)} E_1(z) E_2(z) \le \frac{W^2}{8}\gamma_w$ (implying weighted CSS on all $D \subset W_{1/3}$); (B) Two-TT Monotone-Lattice-Path CSS $\beta_{\mathrm{path}} \le \frac{1}{2}\gamma_w$; (C) Full `WeightedCH(D, 3)` on non-bijective $\mathcal{L}_{\mathrm{sink}}$ | Front 1–3 | **OPEN [Exact Barriers]** | (A) Survived 12,000+ SA steps ($n \le 12$, $\max \mathrm{EY}_2 = 0.061513 \le \frac{1}{16}$, $\max F_1 = 0.499994 \le \frac{1}{2}$; sharp on $C_4, C_4[T_k]$). (B) Survived 580 extreme/hill-climbed Two-TT tests ($\max = 0.500000$). (C) Exact 8v fractional hub+dust barrier ($w = (\frac{1}{5}^4, \frac{1}{20}^4)$, $\sum w_u w_{\sigma(u)} = \frac{1}{5} > \frac{17}{100} = \|w\|_2^2$) proves 1-step sink inequality alone requires extra $Q\mathrm{Free}(3)$ input without a co-Hasse 1-factor (`Suite 1`). |

---

## Conventions & Notation

Throughout, $D = (V, A)$ is a finite simple loopless $Q\mathrm{Free}(3)$ digraph on $n = |V|$ vertices ($A \in \{0, 1\}^{n \times n}$, $A + A^\top \le J - I$, $A^2 \circ A^\top = 0$), with non-edge matrix $R = J - I - A - A^\top$, out-neighborhood $O_u$, in-neighborhood $I_u$, non-neighborhood $R_u = V \setminus (\{u\} \sqcup O_u \sqcup I_u)$, undirected neighborhood $N(u) = I_u \sqcup O_u$, load matrix $M = I + 3A$, exact loads $x = M^{-1}\mathbf{1}$, $y = M^{-\top}\mathbf{1}$, $\sigma = \mathbf{1}^\top x = \mathbf{1}^\top y$, stationary law $m$ of $L = M\operatorname{diag}(x)$, and $C = m^\top M m$.

For nonnegative vertex weights $w \in \mathbb{R}_{\ge 0}^V$ with $W = \sum_v w_v$:
- $|E(D)|_w := \sum_{u \to v} w_u w_v$, $\gamma_w(D) := \sum_{\{u, v\} \in R} w_u w_v = \frac{1}{2} w^\top R w$, and $\beta_w(D) := \min_{\pi \in S_V} \sum_{v_j \to v_i,\ j > i} w_{v_i} w_{v_j}$.
- For every arc $u \to v \in A$, we track its **three transitive-triangle multiplicities**:
  $$\tau_w(u, v) := w(O_u \cap I_v), \qquad \phi^+_w(u, v) := w(O_u \cap O_v), \qquad \phi^-_w(u, v) := w(I_u \cap I_v),$$
  with unweighted integer versions $\tau(u, v) = (A^2)_{uv}$, $\phi^+(u, v) = (A A^\top)_{uv}$, $\phi^-(u, v) = (A^\top A)_{uv}$. Notice $\tau(u, v) = d^-_{D[O_u]}(v) = d^+_{D[I_v]}(u)$ and $\phi^+(u, v) = d^+_{D[O_u]}(v)$.

---

## Front 1 · Arc Heterogeneity ($\tau(e), \phi^\pm(e)$), Triple Backbones, & Exact `CH(3)` Theorems

### 1.1 Triple Triangle-Free Backbones & the Exact $3 \times 3$ Arc-Partition Law

#### Theorem 1.1 (Triple Triangle-Free Backbones & $3 \times 3$ Arc-Partition Identity — **PROVED [All-$N$]**)
Let $D = (V, A) \in Q\mathrm{Free}(3)$ with weights $w \in \mathbb{R}_{\ge 0}^V$ ($W = \sum_v w_v$).
1. **Triple Shortcut-Free Backbones:** Define the three extremal subdigraphs:
   $$H(D) := \{(u, v) \in A : \tau(u, v) = 0\}, \quad H^*(D) := \{(u, v) \in A : \phi^+(u, v) = 0\}, \quad H_*^-(D) := \{(u, v) \in A : \phi^-(u, v) = 0\}.$$
   **All three** are shortcut-free $Q\mathrm{Free}(3)$ (triangle-free oriented) digraphs. Consequently, every $B \in \{H(D), H^*(D), H_*^-(D)\}$ simultaneously obeys weighted spectral $\frac{1}{4}$ ($\rho(B\operatorname{diag}(w)) \le W/4$, Neon 168 Thm 1), `WeightedCH(B, 3)`, and exact weighted CSS ($\beta_w(B) \le \frac{1}{2}\gamma_w(B)$, Theorem 2.1).
2. **Exact $3 \times 3$ Arc-Partition Identity:** For every arc $u \to v \in A$, $O_v \cap I_u = \varnothing$ (by $Q\mathrm{Free}(3)$), leaving 8 disjoint vertex classes partitioning $V \setminus \{u, v\}$ and yielding the exact identity:
   $$\boxed{\; w_u + w(I_u) + w(O_u) + w(O_v) + w(R_u \cap I_v) + w(R_u \cap R_v) \;=\; W + \phi^+_w(u, v). \;}$$

**Proof.**
(1) Since $D$ is $Q\mathrm{Free}(3)$, any undirected triangle in $B \subseteq A$ is a transitive triangle $a \to b \to c$ with $a \to c$. In $H(D)$, $b \in O_a \cap I_c$ violates $\tau(a, c) = 0$; in $H^*(D)$, $c \in O_a \cap O_b$ violates $\phi^+(a, b) = 0$; in $H_*^-(D)$, $a \in I_b \cap I_c$ violates $\phi^-(b, c) = 0$.
(2) Partition $V = \{u\} \sqcup I_u \sqcup O_u \sqcup R_u$. Since $v \in O_u$ and $O_v \cap (\{u\} \sqcup I_u) = \varnothing$, we have $O_v = (O_v \cap O_u) \sqcup (O_v \cap R_u)$, while $R_u = (R_u \cap O_v) \sqcup (R_u \cap I_v) \sqcup (R_u \cap R_v)$. Subtracting gives $w(R_u) = w(O_v) - \phi^+_w(u, v) + w(R_u \cap I_v) + w(R_u \cap R_v)$, and adding $w_u + w(I_u) + w(O_u)$ yields the identity. Certified in `Suite 1`. $\blacksquare$

**Exact $3 \times 3$ Extremizer Comparison ($W_{1/3}$ at length $t \in (0, 1/3)$ vs. $C_4^\infty$ at level $r$, $q = 4^{-r}$):**

| Cell ($z$ vs $u, v$) | $(I_u, I_v)$ | $(I_u, R_v)$ | $(R_u, O_v)$ | $(O_u, O_v) = \phi^+_w$ | $(O_u, I_v) = \tau_w$ | $(O_u, R_v)$ | $(R_u, I_v)$ | $(R_u, R_v)$ |
|---|---|---|---|---|---|---|---|---|
| **$W_{1/3}$ ($t \in (0, \frac{1}{3})$)** | $\frac{1}{3}-t$ | $t$ | $t$ | $\frac{1}{3}-t$ | $t$ | $0$ | $0$ | $\frac{1}{3}-t$ |
| **$C_4^\infty$ ($q = 4^{-r}$)** | $\frac{1}{3}-q$ | $q$ | $q$ | $\frac{1}{3}-q$ | $\frac{2}{3}q$ | $\frac{1}{3}q$ | $\frac{1}{3}q$ | $\frac{1}{3}-\frac{4}{3}q$ |

Notice the striking duality at the maximal-chord stratum: on $W_{1/3}$ ($t \to \frac{1}{3}^-$), $\phi^+_w = w(R_u \cap I_v) = w(R_u \cap R_v) = 0$; on $C_4^\infty$ ($q = \frac{1}{4}$), $\phi^+_w = w(R_u \cap I_v) = \frac{1}{12}$ and $w(R_u \cap R_v) = 0$, so **$\phi^+_w - w(R_u \cap I_v) - w(R_u \cap R_v) = 0$ identically on BOTH extremizers**!

---

### 1.2 Co-Hasse Structure ($\mathcal{L}_{\mathrm{sink}}$, 1-Factor), Beyond Locally-Acyclic ($\bar\tau \le 1$), & Sink-SCC $\theta$-Spectrum

Define the **locally-sink** class $\mathcal{L}_{\mathrm{sink}} := \{D \in Q\mathrm{Free}(3) : \forall u \in V,\ O_u \neq \varnothing \implies d^+_{H^*}(u) \ge 1\}$ (every nonempty out-neighborhood $D[O_u]$ has a sink). This huge shortcut-rich class contains **all** locally acyclic $Q\mathrm{Free}(3)$ digraphs (no dominated cycle $u \to C_k$), **all** $I(3d+1, d)$ ($d \ge 1$), **all** $C_4[T_k]$, **all** circular-arc $Q\mathrm{Free}(3)$ digraphs, **all** shortcut-free digraphs, `Circ11(1,2,4)`, `Circ13(1,3,4)`, `Circ14(1,2,4)`, `Circ16(1,2,5)`, and `D12_plus`.

#### Theorem 1.2 (Co-Hasse Exact $CH(3)$, 1-Factor Full `WeightedCH(D, 3)`, $\bar\tau(u) \le 1$ Theorem, & Sink-SCC $\theta$-Spectrum — **PROVED [All-$N$]**)
Let $D = (V, A) \in Q\mathrm{Free}(3)$ on $n = |V|$ vertices.
1. **Locally-Sink ($\mathcal{L}_{\mathrm{sink}}$) Exact $CH(3)$ & Weighted Floor:** If $D \in \mathcal{L}_{\mathrm{sink}}$, then:
   - *(Unweighted, 4 lines)* $\mathbf{1 + 2\bar d + \delta^+(D) \le n}$, hence **$\mathbf{1 + 3\delta^+(D) \le n}$** (exact $CH(3)$, sharp on $C_4$ and all $I(3d+1, d)$).
   - *(Weighted, 3 lines)* For **every** $w \in \mathbb{R}_{\ge 0}^V$ with $W = \sum_v w_v > 0$,
     $$\boxed{\; \|w\|_2^2 + 2 |E(D)|_w + W \min_{v \in V} w(O_v) \;\le\; W^2 \quad\Longrightarrow\quad 3 \min_{v \in V} w(O_v) \;\le\; W - \frac{\|w\|_2^2}{W} \;<\; W, \;}$$
     and by LP minimax duality there exists $p \in \Delta(V)$ with $3 p(I_v) \le 1 - \frac{1}{n}$ for all $v \in V$.
2. **Co-Hasse 1-Factor Full `WeightedCH(D, 3)` (4-Line Proof):** If $H^*(D)$ supports a doubly-stochastic matrix $S \ge 0$ ($S\mathbf{1} = S^\top\mathbf{1} = \mathbf{1}$, i.e., $H^*(D)$ contains a spanning cycle cover / 1-factor — automatically satisfied on ALL $I(3d+1, d)$, ALL vertex-transitive / Cayley / regular $D \in \mathcal{L}_{\mathrm{sink}}$, and ALL shortcut-free digraphs with a 1-factor), then $D$ satisfies **FULL `WeightedCH(D, 3)`**:
   $$\forall w \in \mathbb{R}_{\ge 0}^V,\quad \exists u \in V,\quad w_u + 3 w(O_u) \;\le\; W.$$
   More generally, for **any** doubly-stochastic matrix $S \le A$ on **any** $Q\mathrm{Free}(3)$ digraph with $x = M^{-1}\mathbf{1} > 0$,
   $$3\sigma(1 - \sigma) \;\le\; \bigl(x^\top S x - \|x\|_2^2\bigr) + 3 \sum_{u, v} x_u S_{uv}\,\phi^+_x(u, v) \;\le\; 3 \sum_{u, v} x_u S_{uv}\,\phi^+_x(u, v).$$
3. **Beyond Locally-Acyclic — The $\bar\tau(u) \le 1$ Exact $CH(3)$ Theorem (6-Line Proof):** For **every** finite $Q\mathrm{Free}(3)$ digraph $D$,
   $$1 + 2\bar d + \delta^+(D) \;\le\; n + \frac{1}{n}\sum_{u \in V} \delta^+\bigl(D[O_u]\bigr)$$
   (immediately forcing $3\delta^+(D) \le n$ whenever $\delta^+(D[O_u]) \le 1\ \forall u$, e.g. $C_4[C_4]$). Moreover, if every vertex $u$ with $O_u \neq \varnothing$ obeys average transitive multiplicity
   $$\bar\tau(u) \;:=\; \frac{1}{d^+(u)}\sum_{v \in O_u} \tau(u, v) \;=\; \frac{|E(D[O_u])|}{|O_u|} \;\le\; 1$$
   (in particular whenever **$\max_{e \in A} \tau(e) \le 1$**, covering non-locally-acyclic digraphs like $C_4[C_4, 1^3]$ where vertex $6$ has $D[O_6] = C_4$ and $d^+_H(6) = d^+_{H^*}(6) = 0$!), then **$D$ satisfies exact $CH(3)$:** $\mathbf{1 + 3\delta^+(D) \le n}$.
4. **General Sink-SCC $\theta$-Spectrum:** On **every** minimal-support weighted $CH(3)$ failure $D \in Q\mathrm{Free}(3)$ ($M x = \mathbf{1}, x > 0, \sigma = \mathbf{1}^\top x < 1$), letting $K_u \subseteq O_u$ be a minimum-weight sink SCC of $D[O_u]$ and $\theta := \frac{\sum_u x_u x(K_u)}{\sum_u x_u x(O_u)} \in (0, 1]$ (and dually source SCCs $L_u \subseteq I_u$ with $y$):
   $$\boxed{\; 3\sigma(1 - \sigma) \;\le\; \sum_{u \in V} x_u x(K_u) - \|x\|_2^2 \quad\Longrightarrow\quad \sigma \;\ge\; 1 - \frac{\theta}{9} + \frac{3 + \theta}{9}\frac{\|x\|_2^2}{\sigma}. \;}$$

**Proof.**
**(1)** If some $O_u = \varnothing$, both claims are trivial. Otherwise pick $\sigma(u) \in O_u$ with $\phi^+(u, \sigma(u)) = 0$. Theorem 1.1(2) drops $w(R_u \cap (I_{\sigma(u)} \cup R_{\sigma(u)})) \ge 0$ to give $w_u + w(I_u) + w(O_u) + w(O_{\sigma(u)}) \le W$. Setting $w = \mathbf{1}$, replacing $d^+(\sigma(u)) \ge \delta^+(D)$, and averaging over $u \in V$ (using $\sum d^-(u) = \sum d^+(u) = n\bar d$) gives $1 + 2\bar d + \delta^+(D) \le n$. For general $w \ge 0$, replace $w(O_{\sigma(u)}) \ge \min_v w(O_v)$, multiply by $w_u$, and sum over $u \in V$ (using $\sum w_u w(I_u) = \sum w_u w(O_u) = |E|_w$): $\|w\|_2^2 + 2|E|_w + W\min_v w(O_v) \le W^2$. Since $|E|_w \ge W \min_v w(O_v)$, this gives $3 W \min_v w(O_v) \le W^2 - \|w\|_2^2$; minimax duality on $\max_{w \in \Delta_n} \min_v (3 A w)_v \le 1 - \frac{1}{n}$ yields $p \in \Delta_n$ with $3 A^\top p \le (1 - \frac{1}{n})\mathbf{1}$.

**(2)** Suppose for contradiction $w_u + 3 w(O_u) > W$ for all $u \in V$ ($W > 0$). For every $(u, v)$ with $S_{uv} > 0$, we have $\phi^+(u, v) = 0$, so $w_u + w(I_u) + w(O_u) + w(O_v) \le W$. Multiplying by $3 w_u S_{uv}$ and summing over $(u, v)$ (using $S\mathbf{1} = \mathbf{1}$, $3|E|_w > W^2 - \|w\|_2^2$, and $3\sum w_u S_{uv} w(O_v) > W^2 - w^\top S w$) yields $3\|w\|_2^2 + 2(W^2 - \|w\|_2^2) + (W^2 - w^\top S w) < 3 W^2 \iff \|w\|_2^2 < w^\top S w$. Yet for any doubly-stochastic $S$, AM-GM gives $w^\top S w = \sum S_{uv} w_u w_v \le \frac{1}{2}\sum S_{uv}(w_u^2 + w_v^2) = \|w\|_2^2$, contradiction! Carrying $3\sum x_u S_{uv} \phi^+_x(u, v)$ through the identical calculation at $w = x$ ($x_u + 3 x(O_u) = 1$) proves the general doubly-stochastic inequality.

**(3)** For each $u \in V$ (if $\delta^+(D) = 0$ the claim is trivial; if $1 + 3\delta^+(D) > n$, then $d := \delta^+(D) \ge 2$ since $Q\mathrm{Free}(3)$ with $\delta^+ \ge 1$ requires $n \ge 4$), pick $v_u \in O_u$ achieving $d^+_{D[O_u]}(v_u) = \delta^+(D[O_u])$. Theorem 1.1(2) at $w = \mathbf{1}$ gives $1 + d^-(u) + d^+(u) + d^+(v_u) + |R_u \cap I_{v_u}| + |R_u \cap R_{v_u}| = n + \delta^+(D[O_u])$. Summing over $u \in V$ yields $1 + 2\bar d + d \le n + \frac{1}{n}\sum_u \delta^+(D[O_u])$. Now assume $\bar\tau(u) = |E(D[O_u])|/|O_u| \le 1\ \forall u$ and suppose for contradiction $3d \ge n$. Since $\delta^+(D[O_u]) \le \bar\tau(u) \le 1$, we get $3 n d \le 2|E| + n d \le n^2 + \sum_u (\delta^+(D[O_u]) - 1) - \sum_u (|R_u \cap I_{v_u}| + |R_u \cap R_{v_u}|) \le n^2 \le 3 n d$. Hence **every** inequality is tight: $n = 3d$, $D$ is $d$-regular, $\delta^+(D[O_u]) = 1$ for all $u$ — which with $|E(D[O_u])| \le |O_u|$ forces $D[O_u]$ to be **$1$-out-regular for every $u \in V$** — and $|R_u \cap I_v| = |R_u \cap R_v| = 0$, i.e. **$R_u \subseteq O_v$ for every arc $u \to v$**! Fix any $u \in V$, any $v \in O_u$, and let $v'$ be the unique out-neighbor of $v$ inside $O_u$. Since $|O_v| = d$, $|R_u| = n - 1 - 2d = d - 1$, $v' \in O_v \cap O_u$, and $R_u \subseteq O_v$, we have $O_v = \{v'\} \sqcup R_u$. Applying the same inclusion to $u \to v'$ yields $R_u \subseteq O_{v'}$, so $d^+_{D[O_v]}(v') = |R_u| = d - 1$. By $1$-out-regularity of $D[O_v]$, $d - 1 = 1 \implies d = 2$, contradicting $1$-out-regularity of $D[O_u]$ (which forces a directed cycle of length $\ge 4$, hence $d = |O_u| \ge 4$)!

**(4)** Because $K_u \subseteq O_u$ is a sink SCC of $D[O_u]$, $O_u \cap O_v = O_{D[K_u]}(v)$ for every $v \in K_u$. Since $|K_u| < n$, minimality gives $v_u \in K_u$ with $x_{v_u} + 3 x(O_{D[K_u]}(v_u)) \le x(K_u)$. Subtracting from $x_{v_u} + 3 x(O_{v_u}) = 1$ cancels $x_{v_u}$ identically: $3(x(O_{v_u}) - \phi^+_x(u, v_u)) \ge 1 - x(K_u)$. Plugging into Theorem 1.1(2) ($w = x$) yields $3 x_u + 3 x(I_u) + 3 x(O_u) + 1 - x(K_u) \le 3\sigma$. Multiplying by $x_u$ and summing over $u$ (using $3|E|_x = \sigma - \|x\|_2^2$) yields $\|x\|_2^2 + 3\sigma - \sum_u x_u x(K_u) \le 3\sigma^2 \iff 3\sigma(1 - \sigma) \le \sum_u x_u x(K_u) - \|x\|_2^2$; substituting $\sum_u x_u x(K_u) = \theta |E|_x = \frac{\theta}{3}(\sigma - \|x\|_2^2)$ gives $\sigma \ge 1 - \frac{\theta}{9} + \frac{3+\theta}{9}\frac{\|x\|_2^2}{\sigma}$. Certified in `Suite 1`. $\blacksquare$

> **Sharpness & Non-Bijective Barrier (`Suite 1`):** `D12_plus` is in $\mathcal{L}_{\mathrm{sink}}$ yet has **no** co-Hasse 1-factor (proving Theorem 1.2(2)'s 1-factor hypothesis is non-vacuous). Moreover, the 8-vertex fractional hub+dust weights $w = (\frac{1}{5}^4, \frac{1}{20}^4)$ with $\sigma = (1, 2, 3, 0, 0, 1, 2, 3)$ satisfy $\sum w_u w_{\sigma(u)} = \frac{1}{5} > \frac{17}{100} = \|w\|_2^2$, isolating why closing full `WeightedCH(D, 3)` for non-bijective $\mathcal{L}_{\mathrm{sink}}$ requires extra $Q\mathrm{Free}(3)$ structure beyond the 1-step sink inequality.

---

### 1.3 Complement-Bipartite $Q\mathrm{Free}(3)$ Digraphs ($\chi(R(D)) \le 2$, i.e. $V = T_a \sqcup T_b$)

In any $Q\mathrm{Free}(3)$ digraph, an independent set in the non-edge graph $R(D)$ induces a $Q\mathrm{Free}(3)$ tournament, which is automatically a **transitive tournament**. Thus $\chi(R(D)) \le 2 \iff V = A \sqcup B$ where $D[A], D[B]$ are transitive tournaments — a shortcut-dense class containing **all** $C_4[T_{k_0}, T_{k_1}, T_{k_2}, T_{k_3}]$ (which reach $|E|/n^2 \to \frac{3}{8}$ and $\rho(A)/n \to \frac{1}{4\ln 2}$, shattering all spectral, entropy, and density methods!).

#### Theorem 1.3 (Full `WeightedCH(D, 3)` & Exact $W/4$ Out-Degree Bound for $\chi(R(D)) \le 2$ — **PROVED [All-$N$]**)
Let $D = (V, A) \in Q\mathrm{Free}(3)$ have bipartite non-edge graph $R(D)$ ($V = A \sqcup B$ with $D[A], D[B]$ transitive tournaments). Then for **every** $w \in \mathbb{R}_{\ge 0}^V$ with $W = w(A) + w(B) > 0$:
$$\boxed{\; \min_{v \in V} w(O_v) \;\le\; \frac{W}{4} \qquad\text{AND}\qquad \min_{v \in V}\bigl(w_v + 3\, w(O_v)\bigr) \;\le\; W. \;}$$

**Proof (6 lines).**
If $A = \varnothing$ or $B = \varnothing$, the sink $v$ of the transitive tournament has $w(O_v) = 0$ and $w_v \le W$. Otherwise let $a_*$ be the sink of $D[A]$ ($O_{a_*} \subseteq B$, $A \setminus \{a_*\} \subseteq I_{a_*}$) and $b_*$ be the sink of $D[B]$ ($O_{b_*} \subseteq A$, $B \setminus \{b_*\} \subseteq I_{b_*}$). If $O_{a_*} = \varnothing$ or $O_{b_*} = \varnothing$, both bounds hold trivially. Thus assume $O_{a_*}, O_{b_*} \neq \varnothing$.
- Can $b_* \in O_{a_*}$? If $a_* \to b_*$, then for every $a \in A \setminus \{a_*\}$, $a \to a_* \to b_*$ forbids $b_* \to a$, and $a_* \to b_*$ forbids $b_* \to a_*$, forcing $O_{b_*} = \varnothing$, contradiction! Hence $b_* \notin O_{a_*}$ and symmetrically $a_* \notin O_{b_*}$.
- Let $y_*$ be the unique sink of the transitive tournament $D[O_{a_*}] \subseteq B \setminus \{b_*\}$ and $x_*$ the unique sink of $D[O_{b_*}] \subseteq A \setminus \{a_*\}$.
- For every $a \in A \setminus \{a_*\}$, $a \to a_* \to y_*$ forbids $y_* \to a$ (and $a_* \to y_*$ forbids $y_* \to a_*$), so $O_{y_*} \subseteq B$; since $y_*$ is the sink of $D[O_{a_*}]$, $O_{y_*} \cap O_{a_*} = \varnothing$; and since $y_* \in B \setminus \{b_*\}$ and $b_*$ is the sink of $D[B]$, $b_* \in O_{y_*}$.
- Therefore $O_{a_*}$ and $O_{y_*}$ are **disjoint subsets of $B$** with $y_* \in O_{a_*}$ and $b_* \in O_{y_*}$, giving $w(O_{a_*}) + w(O_{y_*}) \le w(B)$ and $w_{y_*} + w_{b_*} \le w(B)$. Symmetrically $O_{b_*}$ and $O_{x_*}$ are disjoint subsets of $A$ with $x_* \in O_{b_*}$ and $a_* \in O_{x_*}$, giving $w(O_{b_*}) + w(O_{x_*}) \le w(A)$ and $w_{x_*} + w_{a_*} \le w(A)$.
- Adding yields $4\min_v w(O_v) \le w(O_{a_*}) + w(O_{y_*}) + w(O_{b_*}) + w(O_{x_*}) \le w(B) + w(A) = W$, AND
  $$\sum_{v \in \{a_*, y_*, b_*, x_*\}} \bigl(w_v + 3 w(O_v)\bigr) = (w_{x_*} + w_{a_*}) + (w_{y_*} + w_{b_*}) + 3\bigl(w(O_{b_*}) + w(O_{x_*})\bigr) + 3\bigl(w(O_{a_*}) + w(O_{y_*})\bigr) \le 4 w(A) + 4 w(B) = 4 W.$$
Dividing by $4$ gives $\min_{v \in \{a_*, y_*, b_*, x_*\}}(w_v + 3 w(O_v)) \le W$. Sharp on $C_4$ and $C_4[T_k]$; certified across 55 digraphs $\times$ 3 weight profiles in `Suite 2`. $\blacksquare$

---

### 1.4 Exact Chord-to-Mediator Reciprocal Charging Law (Simultaneously Sharp on $I(3d+1, d)$ & $C_4^\infty$)

#### Theorem 1.4 (Exact Chord-to-Mediator Reciprocal Charging Law — **PROVED [All-$N$]**)
Let $D = (V, A) \in Q\mathrm{Free}(3)$ have exact loads $x = M^{-1}\mathbf{1} > 0$ and stationary law $m$ of $L = M\operatorname{diag}(x)$. Define at each vertex $z \in V$ the **chord charge** $c_m(z)$ and **bridged non-edge charge** $r_m(z)$:
$$c_m(z) := m_z \sum_{\substack{u \in I_z,\ v \in O_z \\ u \to v}} \frac{m_u m_v}{m(O_u \cap I_v)}, \qquad r_m(z) := m_z \sum_{\substack{u \in I_z,\ v \in O_z \\ \{u, v\} \in R}} \frac{m_u m_v}{m(O_u \cap I_v)}.$$
Then:
1. **Exact Global Conservation:**
   $$\boxed{\; |A^{(0)}|_m + \sum_{z \in V} c_m(z) \;-\; \sum_{z \in V} r_m(z) \;-\; 2\gamma_m^{\mathrm{unbridged}}(D) \;=\; C - 1, \;}$$
   where $2\gamma_m^{\mathrm{unbridged}}(D) = \sum_{(u, v) \in R,\ O_u \cap I_v = \varnothing} m_u m_v$ vanishes identically on every $Q\mathrm{Free}(3)$-saturated digraph.
2. **Simultaneous Pointwise Sharpness at $1/3$ on BOTH Extremizers:** Writing $h_m(z) := \frac{1}{2}(m(O^{(0)}_z) + m(I^{(0)}_z))$, **every** vertex $z \in V$ satisfies exact pointwise equality $h_m(z) + \frac{c_m(z)}{m_z} = \frac{r_m(z)}{m_z}$:
   - on $I(3d+1, d)$ ($d \ge 1$): $h_m(z) = \frac{1}{3d+1}$, $\frac{c_m(z)}{m_z} = \frac{d-1}{3d+1}$, $\frac{r_m(z)}{m_z} = \frac{d}{3d+1} \to \mathbf{\frac{1}{3}}$;
   - on $C_4^{(k)}$ ($k \ge 1$): $h_m(z) = 4^{-k}$, $\frac{c_m(z)}{m_z} = \frac{4^k - 4}{3\cdot 4^k}$, $\frac{r_m(z)}{m_z} = \frac{4^k - 1}{3\cdot 4^k} \to \mathbf{\frac{1}{3}}$.

**Proof.** By $Q\mathrm{Free}(3)$, every pair $(u, v) \in I_z \times O_z$ is either a chord arc $u \to v \in A^{(+)}$ or a bridged ordered non-edge $(u, v) \in R$ with $z \in O_u \cap I_v$. Interchanging sums cancels $m(O_u \cap I_v) = \sum_{z \in O_u \cap I_v} m_z$: $\sum_z c_m(z) = |A^{(+)}|_m$ and $\sum_z r_m(z) = 2\gamma_m(D) - 2\gamma_m^{\mathrm{unbridged}}(D)$. Adding $|A^{(0)}|_m$ and recalling $C - 1 = |E|_m - 2\gamma_m(D)$ gives (1). Vertex-transitivity and $Q\mathrm{Free}(3)$-saturation of $I(3d+1, d)$ and $C_4^{(k)}$ give (2) directly (in the continuum limit $C_4^\infty$, summing over levels $r \ge 1$ with $\tau_m = \frac{2}{3} 4^{-r}$ yields $\frac{c_m(z)}{m_z} = \sum_{r=1}^\infty 2 \cdot \frac{4^{-r}(\frac{1}{3} 4^{-r})}{\frac{2}{3} 4^{-r}} = \sum_{r=1}^\infty 4^{-r} = \frac{1}{3}$). Certified in `Suite 3`. $\blacksquare$

---

## Front 2 · Weighted CSS Theorems, Induced-$C_4$ Bridge Tower, & Exact-Load FAS Coupling

### 2.1 Unconditional Weighted CSS ($\beta_w(D) \le \frac{1}{2}\gamma_w(D)$) for ALL Shortcut-Free $Q\mathrm{Free}(3)$ Digraphs & Their Lexicographic Closure

#### Theorem 2.1 (Unconditional Weighted Chudnovsky–Seymour–Sullivan Theorem on $\mathcal{C}_{\mathrm{CSS}}$ — **PROVED [All-$N$]**)
1. **Bipartite Oriented Graphs (6-Line Best-of-4-Orderings Proof):** For every finite bipartite oriented graph $H = (A \sqcup B, E)$ and every $w \in \mathbb{R}_{\ge 0}^V$, letting $X = w(A), Y = w(B), M_A = \max_{a \in A} w_a, M_B = \max_{b \in B} w_b$, the best of 4 explicit linear orderings around $a_* \in \arg\max_A w_a$ and $b_* \in \arg\max_B w_b$ achieves
   $$\boxed{\; \beta_w(H) \;\le\; \frac{1}{2}\min\bigl(Y(X - M_A),\; X(Y - M_B)\bigr) \;\le\; \frac{1}{2}\gamma_w(H). \;}$$
2. **ALL Shortcut-Free $Q\mathrm{Free}(3)$ Digraphs (Arbitrary Chromatic Number — Including Every Backbone $H(D), H^*(D), H_*^-(D)$):** For **every** finite shortcut-free $Q\mathrm{Free}(3)$ digraph $H$ (equivalently, every finite triangle-free oriented graph, including $C_5$, Petersen, Grötzsch $\chi=4$, and all three backbones of Theorem 1.1) and **every** $w \in \mathbb{R}_{\ge 0}^V$:
   $$\boxed{\; \beta_w(H) \;\le\; \frac{1}{2}\gamma_w(H). \;}$$
3. **Iterated Lexicographic Blow-Up Closure $\mathcal{C}_{\mathrm{CSS}}$:** If $B$ and every $H_i$ satisfy weighted CSS ($\beta_w \le \frac{1}{2}\gamma_w$ for all $w \ge 0$), then $B[H_0, \dots, H_{k-1}]$ also satisfies weighted CSS for all $w \ge 0$. Hence **every** digraph in the recursive closure $\mathcal{C}_{\mathrm{CSS}}$ of all shortcut-free $Q\mathrm{Free}(3)$ digraphs and all acyclic digraphs (including $C_4$, ALL $C_4^{(k)}$, $C_4^\infty$, ALL $C_4[T_{k_0}, \dots, T_{k_3}]$, ALL $C_4[C_4, 1^3]$, ALL $C_5[T_k]$, ALL $\text{Grötzsch}[T_k, C_4, \dots]$) unconditionally satisfies $\beta_w(D) \le \frac{1}{2}\gamma_w(D)$.

**Proof.**
**(1)** If $A = \varnothing$ or $B = \varnothing$, $\beta_w = 0$. Otherwise form $\pi^+_A = (a_*, A \setminus \{a_*\})$ and $\pi^-_A = (A \setminus \{a_*\}, a_*)$, inserting each $b \in B$ independently at its cheapest slot among $\{0, 1, |A|\}$ (for $\pi^+_A$) and $\{0, |A|-1, |A|\}$ (for $\pi^-_A$); since $B$ is independent, vertices of $B$ in the same slot incur $0$ mutual backward weight. Let $r_b = w(I_b)$ and $s_b = w(O_b)$:
- If $a_* \in I_b$: slot $1$ in $\pi^+_A$ costs $r_b - M_A$ and slot $|A|$ in $\pi^-_A$ costs $s_b$, so $c^+_b + c^-_b \le r_b + s_b - M_A$.
- If $a_* \in O_b$: slot $0$ in $\pi^+_A$ costs $r_b$ and slot $|A|-1$ in $\pi^-_A$ costs $s_b - M_A$, so $c^+_b + c^-_b \le r_b + s_b - M_A$.
- If $\{a_*, b\} \in R$: slot $0$ costs $r_b$ and slot $|A|$ costs $s_b$, so $c^+_b + c^-_b \le r_b + s_b$.

In all three cases, $r_b + s_b - M_A\mathbf{1}_{a_* \in I_b \cup O_b} = (X - M_A) - w(R_b \cap (A \setminus \{a_*\})) \le X - M_A$. Averaging $\pi^+_A$ and $\pi^-_A$ and summing against $w_b$ gives $\beta_w(H) \le \frac{1}{2} Y(X - M_A)$, and symmetrically $\beta_w(H) \le \frac{1}{2} X(Y - M_B)$. Meanwhile, $\|w_A\|_2^2 \le M_A X$ and $\|w_B\|_2^2 \le M_B Y$ give
$$\gamma_w(H) \;\ge\; \gamma_w(A) + \gamma_w(B) \;=\; \frac{X^2 - \|w_A\|_2^2}{2} + \frac{Y^2 - \|w_B\|_2^2}{2} \;\ge\; \frac{X(X - M_A) + Y(Y - M_B)}{2}.$$
By AM-GM on $X(X - M_A), Y(Y - M_B) \ge 0$:
$$\beta_w(H) \;\le\; \frac{1}{2}\min\bigl(Y(X - M_A),\; X(Y - M_B)\bigr) \;\le\; \frac{1}{2}\sqrt{X(X - M_A)\cdot Y(Y - M_B)} \;\le\; \frac{X(X - M_A) + Y(Y - M_B)}{4} \;\le\; \frac{1}{2}\gamma_w(H).$$

**(2)** Induct on $n = |V|$ (base $n \le 2$ acyclic; delete any $w_u = 0$ vertex immediately). Assume $w_u > 0$ for all $u \in V$, $W = \sum_v w_v$.
- *Case 1:* Some $u \in V$ satisfies $2 w(N(u)) + w_u \le W$, i.e. $w(N(u)) \le w(R_u)$. By induction, $H - u$ has an ordering $\pi'$ with $\beta_w(\pi') \le \frac{1}{2}\gamma_w(H - u)$. Prepending or appending $u$ to $\pi'$ adds at most $w_u \min(w(I_u), w(O_u)) \le \frac{1}{2} w_u w(N(u)) \le \frac{1}{2} w_u w(R_u) = \frac{1}{2}(\gamma_w(H) - \gamma_w(H - u))$, closing the induction.
- *Case 2:* Every $u \in V$ satisfies $w(N(u)) > \frac{W - w_u}{2}$. Choose $z \in \arg\max_{v \in V} w_v$, and split $V = A \sqcup B$ with $A := N(z)$ and $B := V \setminus N(z) = \{z\} \sqcup R_z$. Since $H$ is triangle-free, $A$ is independent. If $B$ contained an arc between $x, y \in B$, then $x, y \in R_z$ (so $z \notin N(x) \cup N(y)$) and $N(x) \cap N(y) = \varnothing$ (triangle-free!), making $\{z\}, N(x), N(y)$ pairwise disjoint and yielding $W \ge w_z + w(N(x)) + w(N(y)) > W + \frac{(w_z - w_x) + (w_z - w_y)}{2} \ge W$, contradiction! Hence $H = (A \sqcup B, E)$ is **bipartite**, and Part 1 completes the proof.

**(3)** Let $W_i = w(V(H_i))$. Concatenating optimal weighted FAS orderings $\pi_i$ of $H_i$ in an optimal $W$-weighted FAS ordering $\pi_B$ of $B$ yields $\beta_w(D) \le \beta_W(B) + \sum_i \beta_w(H_i) \le \frac{1}{2}\gamma_W(B) + \frac{1}{2}\sum_i \gamma_w(H_i) = \frac{1}{2}\gamma_w(D)$. The full constructive algorithm is implemented and certified in exact `Fraction` arithmetic across 140+ bipartite, non-bipartite TF, backbone, and blow-up instances in `Suite 4`. $\blacksquare$

---

### 2.2 Universal Induced-$C_4$ Conflict-Graph Disjointness & Sharp $L^1/L^2/L^3$ Bridge Tower

#### Theorem 2.2 (Induced-$C_4$ Conflict-Graph Disjointness & Universal $L^1/L^2/L^3$ Non-Edge Bridge Tower — **PROVED [All-$N$]**)
Let $D = (V, A)$ be **any** finite $Q\mathrm{Free}(3)$ digraph and $w \in \mathbb{R}_{\ge 0}^V$ ($W = \sum_v w_v$). For each unordered non-edge $e = \{z, r\} \in R(D)$, let $W_e := w_z w_r$, $a_e := w(O_z \cap I_r)$, $b_e := w(O_r \cap I_z)$, and $M_e := (O_z \cap I_r) \sqcup (O_r \cap I_z)$. Define the auxiliary undirected **induced-$C_4$ conflict graph** $\mathcal{G}_4(D)$ on vertex set $R(D)$ where $e_1 \sim_{\mathcal{G}_4} e_2$ iff $e_1, e_2$ are disjoint and form an induced directed $4$-cycle in $D$. Then:
1. **Unconditional Triangle-Freeness of $\mathcal{G}_4(D)$:** $\mathcal{G}_4(D)$ is triangle-free, forcing $w(\text{induced } C_4) \le \frac{1}{4}\gamma_w(D)^2$.
2. **Exact Mediator-Set Disjointness on Induced $C_4$'s:** Whenever $e_1 \sim_{\mathcal{G}_4} e_2$, **$M_{e_1} \cap M_{e_2} = \varnothing$**, forcing $w(M_{e_1}) + w(M_{e_2}) \le W$.
3. **Sharp Universal $L^1/L^2/L^3$ Bridge Tower (all three attained with exact equality on $C_4$ and $C_4[T_k]$!):**
   $$\boxed{\; \begin{aligned}
   \text{($L^1$)} &\quad \sum_{\{z, r\} \in R} w_z w_r \cdot 2\sqrt{a_{zr}\, b_{zr}} \;\le\; \frac{W}{2}\,\gamma_w(D), \\
   \text{($L^2$)} &\quad w(\text{induced } C_4) \;=\; \frac{1}{2}\sum_{\{z, r\} \in R} w_z w_r\, a_{zr}\, b_{zr} \;\le\; \min\!\left(\frac{1}{4}\gamma_w(D)^2,\; \frac{W^2}{32}\,\gamma_w(D)\right), \\
   \text{($L^3$)} &\quad \sum_{\{z, r\} \in R} w_z w_r\, (a_{zr}\, b_{zr})^{3/2} \;\le\; \frac{W^3}{64}\,\gamma_w(D).
   \end{aligned} \;}$$

**Proof (5 lines).**
**(1)** Suppose $e_1 = \{a_1, b_1\}, e_2 = \{a_2, b_2\}, e_3 = \{a_3, b_3\}$ form a triangle in $\mathcal{G}_4(D)$. Orient labels so $a_1 \to a_2 \to b_1 \to b_2 \to a_1$ and $a_1 \to a_3 \to b_1 \to b_3 \to a_1$. Since $e_2 \sim_{\mathcal{G}_4} e_3$, $a_2$ and $b_3$ must be joined by an arc: $a_2 \to b_3$ closes $a_1 \to a_2 \to b_3 \to a_1$, while $b_3 \to a_2$ closes $b_1 \to b_3 \to a_2 \to b_1$, contradiction! Weighted Motzkin–Straus on $\mathcal{G}_4(D)$ gives $w(\text{induced } C_4) = \sum_{\{e_1, e_2\} \in E(\mathcal{G}_4)} W_{e_1} W_{e_2} \le \frac{1}{4}(\sum_{e \in R} W_e)^2 = \frac{1}{4}\gamma_w(D)^2$.

**(2)** Let $z \to u \to r \to v \to z$ be an induced $C_4$ ($e_1 = \{z, r\}, e_2 = \{u, v\}$). Any $x \in M_{e_1} \cap M_{e_2}$ closes a directed 3-cycle in all four cases: $x \in (O_z \cap I_r) \cap (O_u \cap I_v) \implies x \to v \to z \to x$; $x \in (O_z \cap I_r) \cap (O_v \cap I_u) \implies r \to v \to x \to r$; $x \in (O_r \cap I_z) \cap (O_u \cap I_v) \implies z \to u \to x \to z$; $x \in (O_r \cap I_z) \cap (O_v \cap I_u) \implies u \to r \to x \to u$. Hence $M_{e_1} \cap M_{e_2} = \varnothing$ and $w(M_{e_1}) + w(M_{e_2}) \le W$.

**(3)** Put $X_e := \sqrt{a_e b_e}$, so $2 X_e \le a_e + b_e = w(M_e)$ and $\sum_{e_2 \sim e_1} W_{e_2} = a_{e_1} b_{e_1} = X_{e_1}^2$ (because every pair $(u, v) \in (O_z \cap I_r) \times (O_r \cap I_z)$ is a non-edge in $R$ by Neon 166 Thm 2.1(1) and forms a unique induced $C_4$ with $e_1$!). Multiplying $2 X_{e_1} + 2 X_{e_2} \le W$ by $W_{e_1} W_{e_2}$ and summing over all unordered edges $\{e_1, e_2\} \in E(\mathcal{G}_4)$ yields
$$2 \sum_{e \in R} W_e X_e^3 \;=\; \sum_{\{e_1, e_2\} \in E(\mathcal{G}_4)} W_{e_1} W_{e_2}(2 X_{e_1} + 2 X_{e_2}) \;\le\; W \sum_{\{e_1, e_2\} \in E(\mathcal{G}_4)} W_{e_1} W_{e_2} \;=\; \frac{W}{2} \sum_{e \in R} W_e X_e^2.$$
If $\gamma_w(D) = 0$ all claims hold trivially; otherwise with probability weights $p_e = W_e / \gamma_w(D)$, this reads $\mathbb{E}[X^3] \le \frac{W}{4}\mathbb{E}[X^2]$. Since $\mathbb{E}[X^2] \le \mathbb{E}[X^3]^{2/3}$ (Hölder), $\mathbb{E}[X^3]^{1/3} \le \frac{W}{4}$, and by monotonicity of $L^p$ norms $\mathbb{E}[X] \le \mathbb{E}[X^2]^{1/2} \le \mathbb{E}[X^3]^{1/3} \le \frac{W}{4}$, yielding all three inequalities simultaneously! Certified across 33 digraphs in `Suite 5`. $\blacksquare$

---

### 2.3 Exact FAS–Exact-Load Cut Coupling, Flux Majorization, & Finite-Order $\sigma$-Lower Bounds

#### Theorem 2.3 (Exact FAS–Load Coupling, Cyclic-Rotation Flux Majorization, & Finite-Order $\sigma$-Bounds — **PROVED [All-$N$]**)
Let $D = (V, A) \in Q\mathrm{Free}(3)$ have exact load $x = (I + 3A)^{-1}\mathbf{1} > 0$ ($\sigma = \mathbf{1}^\top x$).
1. **Exact All-Subset Cut Identity:** For **every** subset $S \subseteq V$ with $T = x(S)$ and $Q_S = \sum_{u \in S} x_u^2$,
   $$\boxed{\; e_x(S \to \bar S) \;=\; \frac{T}{3} - \frac{T^2}{2} + \frac{1}{6} Q_S + \gamma_x(S), \qquad\text{and at } S = V:\qquad \gamma_x(D) \;=\; \frac{\sigma^2}{2} - \frac{\sigma}{3} - \frac{1}{6}\|x\|_2^2. \;}$$
2. **Minimum-FAS Suffix Identity & Cyclic-Rotation Flux Majorization:** Let $\pi = (v_1, \dots, v_n)$ be any minimum $x$-weighted FAS ordering of $D$. For every $k \in \{0, \dots, n\}$ with prefix $P_k = \{v_1, \dots, v_k\}$ and suffix $S_k = \{v_{k+1}, \dots, v_n\}$ ($T_k = x(S_k)$):
   $$\beta_x(D) \;=\; \frac{T_k}{3} - \frac{T_k^2}{2} + \frac{1}{6}\|x_{S_k}\|_2^2 + \gamma_x(S_k) + \beta_x(S_k) + \beta_x(P_k),$$
   and cyclic-rotation optimality ($e_x(S_k \to P_k) \le e_x(P_k \to S_k)$) forces the net-flux cumulative sums $F(k) := \sum_{i=1}^k x_{v_i}\bigl(x(O_{v_i}) - x(I_{v_i})\bigr)$ to obey **$F(0) = F(n) = 0$ and $F(k) \ge 0$ for all $k$**.
3. **Exact Finite-Order $\sigma$-Lower Bound (Zero Continuum Approximation):** Letting $k$ be the last index with $T_k \ge \frac{1}{3}$:
   $$\beta_x(D) \;\ge\; \frac{1}{18} - \frac{1}{18} x_{\max}^2 + \min_{j \in \{k, k+1\}}\Bigl(\gamma_x(S_j) + \beta_x(S_j) + \beta_x(P_j)\Bigr).$$
   Consequently, whenever $\beta_x(D) \le c\,\gamma_x(D)$ holds for any constant $c \ge \frac{1}{3}$, the finite-order $\|x\|_2^2$ term has **strictly nonnegative coefficient** $\left(\frac{1}{6} - \frac{1}{18c}\right)\|x\|_2^2 \ge 0$, proving **for every finite $n$**:
   $$\boxed{\; \sigma \;>\; \frac{1 + \sqrt{1 + 1/c}}{3}. \;}$$
   In particular:
   - Unconditionally for all $Q\mathrm{Free}(3)$ via CSS (2008, $c = 1$): $\sigma > \frac{1+\sqrt{2}}{3} \approx 0.804738$;
   - Unconditionally for all $Q\mathrm{Free}(3)$ via Benenson (2025, $c = \frac{173}{246}$): $\sigma > 0.85206$;
   - **Unconditionally for all $D \in \mathcal{C}_{\mathrm{CSS}}$ (via Theorem 2.1, $c = \frac{1}{2}$) and conditionally under CSS ($c = \frac{1}{2}$):** **$\sigma > \frac{1+\sqrt{3}}{3} \approx 0.910684$** (strictly beating Neon 167's global $\frac{8}{9} \approx 0.8889$!).

**Proof.**
**(1)** Summing $x_u + 3 x(O_u) = 1$ weighted by $x_u$ over $S$ gives $|E(S)|_x + e_x(S \to \bar S) = \frac{T - Q_S}{3}$. Orientation gives $|E(S)|_x = \frac{T^2 - Q_S}{2} - \gamma_x(S)$. Subtracting gives the identity; setting $S = V$ ($e_x(V \to \varnothing) = 0$) gives $\gamma_x(D)$.
**(2)** In $\pi$, every arc $S_k \to P_k$ is backward, so $\beta_x(D) = e_x(S_k \to P_k) + \beta_x(S_k) + \beta_x(P_k)$. Rotating $(P_k, S_k) \mapsto (S_k, P_k)$ cannot decrease backward arc weight, forcing $e_x(S_k \to P_k) \le e_x(P_k \to S_k)$; since $e_x(P_k \to S_k) - e_x(S_k \to P_k) = \sum_{u \in P_k} x_u (x(O_u) - x(I_u)) = F(k)$, we get $F(k) \ge 0$ with $F(0) = F(n) = 0$.
**(3)** Write $a := T_k - \frac{1}{3} \ge 0$ and $b := \frac{1}{3} - T_{k+1} > 0$, so $a + b = x_{v_{k+1}} \le x_{\max}$ and $\|x_{S_k}\|_2^2 \ge (a + b)^2$. Comparing $S_k$ ($\frac{1}{18} - \frac{1}{2}a^2 + \frac{1}{6}(a+b)^2$) and $S_{k+1}$ ($\frac{1}{18} - \frac{1}{2}b^2$): their minimum-over-$(a,b)$ maximum occurs at $\frac{1}{6}(a+b)^2 - \frac{1}{2}a^2 = -\frac{1}{2}b^2 \iff a = 2b$, where $b = \frac{a+b}{3} \le \frac{x_{\max}}{3}$ and $-\frac{1}{2}b^2 \ge -\frac{1}{18}x_{\max}^2 \ge -\frac{1}{18}\|x\|_2^2$. Combining with $\beta_x \le c\gamma_x = c(\frac{\sigma^2}{2} - \frac{\sigma}{3} - \frac{1}{6}\|x\|_2^2)$ gives $\frac{\sigma^2}{2} - \frac{\sigma}{3} \ge \frac{1}{18c} + (\frac{1}{6} - \frac{1}{18c})\|x\|_2^2 > \frac{1}{18c}$ (for $c > \frac{1}{3}$), hence $\sigma > \frac{1+\sqrt{1+1/c}}{3}$. Certified via exact Held–Karp DP over `Fraction` in `Suite 6`. $\blacksquare$

---

## Front 3 · Synthesis — $\tau(e)$-Stratified FAS Dichotomy & Sharp Open Frontier

### 3.1 Exact $\tau$-FAS Dichotomy Between the Two Extremizer Geometries

#### Theorem 3.1 (Exact Closed-Form $\tau$-Stratified FAS Dichotomy: $I(3d+1, d)$ vs. $C_4^{(k)} \to C_4^\infty$ — **PROVED [All-$N$]**)
1. **Single-Scale Circular Extremizers $I(3d+1, d)$ ($d \ge 1, n = 3d + 1$):**
   - The Hasse backbone $H(I(3d+1, d)) = C_{3d+1}$ is a single Hamiltonian cycle whose minimum FAS ($= 1$) locks the **exact** global minimum FAS ordering $\pi^* = (0, 1, \dots, 3d)$ of $I(3d+1, d)$.
   - For every stratum $k \in \{0, 1, \dots, d-1\}$, $A^{(k)} = \{e : \tau(e) = k\}$ has $3d + 1$ arcs and **exactly $k + 1$ backward arcs** (strictly linear in $\tau$!), giving $\beta = \frac{d(d+1)}{2}$, $\gamma = \frac{d(3d+1)}{2}$, $\frac{\beta}{\gamma} = \frac{d+1}{3d+1} \searrow \frac{1}{3}$, and exact backward-vs-forward $\tau$-ratio
     $$\frac{\mathbb{E}_{A_-}[\tau]}{\mathbb{E}_{A_+}[\tau]} \;=\; \frac{2(5d + 1)}{7d + 1} \;\xrightarrow{d \to \infty}\; \frac{10}{7} \;\approx\; 1.42857.$$
   - In Theorem 2.3, the suffix floor $\beta_x \to \frac{1}{18}$ is **100% tight** ($\gamma_x(S) = \beta_x(S) = \beta_x(P) = 0$), while CSS has slack $\frac{1}{3} < \frac{1}{2}$.
2. **Multi-Scale Hierarchical Extremizers $C_4^{(k)}$ ($k \ge 1, n = 4^k$) & Non-Regular Tight Blow-Ups:**
   - The Hasse backbone $H(C_4^{(k)})$ fractures into $4^{k-1}$ disjoint $C_4$'s, while the coarsest $\tau$-stratum ($\tau_{\max} = \frac{2(4^{k-1}-1)}{3}$) locks the top-level 4-part cyclic order and lower $\tau$-strata refine it recursively.
   - At every level $r \in \{1, \dots, k\}$, **exactly $\frac{1}{4}$** of the $4^{2k-r}$ arcs are backward, yielding $\frac{\mathbb{E}_{A_-}[\tau]}{\mathbb{E}_{A_+}[\tau]} = 1$ identically.
   - Under exact loads $x$ (and $m$), **$\frac{\beta_x}{\gamma_x} = \frac{\beta_m}{\gamma_m} = \frac{1}{2}$** (exact CSS saturation!) even on non-regular tight blow-ups whose uniform ratios are strictly smaller ($C_4[C_4, 1^3]$: $\frac{\beta_u}{\gamma_u} = \frac{2}{7}$, $\frac{\beta_x}{\gamma_x} = \frac{1}{2}$; $C_4[C_4, C_4, 1^2]$: $\frac{\beta_u}{\gamma_u} = \frac{1}{4}$, $\frac{\beta_x}{\gamma_x} = \frac{1}{2}$), while the recursive internal suffix terms $\gamma_x(S) + \beta_x(S) + \beta_x(P) = \frac{1}{36}$ fill the exact gap from $\frac{1}{18}$ to $\frac{1}{12}$.

**Proof.** Direct exact enumeration on $I(3d+1, d)$ ($\sum_{k=0}^{d-1} k(k+1) = \frac{(d-1)d(d+1)}{3}$, $\sum_{k=0}^{d-1} k(3d-k) = \frac{d(d-1)(7d+1)}{6}$) and level-by-level recursion on $C_4^{(k)}$, plus exact Held–Karp DP over `Fraction` on $C_4[C_4, 1^3]$ and $C_4[C_4, C_4, 1^2]$ in `Suite 6`. $\blacksquare$

### Exact Structural Benchmark Ledger (Exact Zero-Float + 80 Irregular `datg-v62` Bank)

| Digraph | $n$ | $\sigma$ | $C$ | $\mathcal{L}_{\mathrm{sink}}$ | $H^*$ 1-Fac | $\theta$ | $\beta_u/\gamma_u$ | $\beta_x/\gamma_x$ | $\beta_m/\gamma_m$ | $\mathbb{E}_{A_-}[\tau]/\mathbb{E}_{A_+}[\tau]$ |
|---|---:|---:|---:|:---:|:---:|---:|---:|---:|---:|---:|
| $C_4$ | 4 | $1$ | $1$ | Yes | Yes | $1$ | $1/2$ | $1/2$ | $1/2$ | — ($\tau=0$) |
| $I(7,2)$ | 7 | $1$ | $1$ | Yes | Yes | $1/2$ | $3/7$ | $3/7$ | $3/7$ | $22/15 = 1.467$ |
| $I(10,3)$ | 10 | $1$ | $1$ | Yes | Yes | $1/3$ | $2/5$ | $2/5$ | $2/5$ | $16/11 = 1.455$ |
| $I(13,4)$ | 13 | $1$ | $1$ | Yes | Yes | $1/4$ | $5/13$ | $5/13$ | $5/13$ | $42/29 = 1.448$ |
| $C_4[C_4, 1^3]$ | 7 | $1$ | $1$ | **No** ($\bar\tau \le 1$) | No | $16/17$ | $2/7$ | **$1/2$** | **$1/2$** | $3.000$ |
| $C_4[C_4, C_4, 1^2]$ | 10 | $1$ | $1$ | No | No | $8/9$ | $1/4$ | **$1/2$** | **$1/2$** | $1.000$ |
| $C_4[C_4]$ | 16 | $1$ | $1$ | No ($\delta^+_{O_u}=1$) | No | $4/5$ | $1/2$ | **$1/2$** | **$1/2$** | $1.000$ |
| $C_4[T_k]$ ($k \ge 2$) | $4k$ | $x \not> 0$ | — | Yes ($\chi(R)=2$) | No | — | $1/2$ | — | — | $> 1$ |
| `Circ11(1,2,4)` | 11 | $11/10$ | $10/11$ | Yes ($\bar\tau \le 1$) | Yes | $1/3$ | $7/22$ | $7/22$ | $7/22$ | $> 1$ |
| `D12_plus` | 12 | $36/29$ | $0.9236$ | Yes | **No** | — | $7/26$ | $0.1871$ | $0.2772$ | $> 1$ |
| 80 Irregular $x,y > 0$ (`datg-v62`) | $7\text{–}11$ | $\ge 1$ | $\le 1$ | 79/80 | Mixed | — | $\le 0.3125$ | $\le 0.5000$ | $\le 0.5000$ | Hasse FAS med $1.122\times$ |

---

### 3.2 Sharp Open Conjectures & Refuted Shortcut

1. **Refuted Naive Global Two-TT Separation (`Suite 6`):** On $\chi(R(D)) \le 2$ ($V = T_a \sqcup T_b$), every conflict pair $((i, j) \in P, (i', j') \in M)$ ($i' < i, j < j'$) forces **both** $(i', j), (i, j') \in Z$ (zeros = non-edges). However, the naive global bound $\min(w(P_{\mathrm{bad}}), w(M_{\mathrm{bad}})) \le \frac{1}{2}\gamma_w$ **fails** at $n = 7$ on the $4 \times 3$ cross-arc matrix $C_{43}$ with $w_A = (1, 3, 3, 2), w_B = (2, 1, 2)$ ($\gamma_w = 17$, $w(P_{\mathrm{bad}}) = w(M_{\mathrm{bad}}) = 10$, $\frac{10}{17} > \frac{1}{2}$), because two overlapping conflict blocks must be separated by a **monotone lattice path** rather than a single global orientation (indeed $(a_0, a_1, b_0, b_1, b_2, a_2, a_3)$ achieves exact $\beta_w = 5 < \frac{17}{2}$). Across 580 extreme/hill-climbed Two-TT instances, the exact monotone lattice path (equivalently max-flow over induced-$C_4$ conflict pairs) obeyed $\beta_{\mathrm{path}}(D) \le \frac{1}{2}\gamma_w(D)$ with exact ceiling `0.500000` (**OPEN Conjecture B**).
2. **Universal $L^2$ Bridge-Cut Conjecture (OPEN Conjecture A — Implies Weighted CSS on ALL $D \subset W_{1/3}$!):** For $E_1(z) := w(E(O_z \to R_z))$, $E_2(z) := w(E(R_z \to I_z))$, our proved Theorem 2.2 yields $\sum_z w_z \sum_{r \in R_z} w_r \sqrt{a_{zr} b_{zr}} \le \frac{W}{2}\gamma_w(D)$. Across 12,000+ adversarial SA steps ($n = 4 \dots 12$) and 400 hill-climbed $W_{1/3}$ subdigraphs, the strictly stronger vertex-level $L^2$ and $L^1$ inequalities
   $$\sum_{z \in V} \frac{w_z}{w(R_z)}\, E_1(z)\, E_2(z) \;\stackrel{?}{\le}\; \frac{W^2}{8}\,\gamma_w(D) \quad\Longrightarrow\quad \sum_{z \in V} w_z \sqrt{E_1(z)\, E_2(z)} \;\stackrel{?}{\le}\; \frac{W}{2}\,\gamma_w(D)$$
   survived with zero violations ($\max \mathrm{EY}_2 = 0.061513 \le \frac{1}{16}$, $\max F_1 = 0.499994 \le \frac{1}{2}$, sharp on $C_4$ and $C_4[T_k]$). Proving either immediately proves weighted CSS $\beta_w(D) \le \frac{1}{2}\gamma_w(D)$ for **every** finite subdigraph $D \subset W_{1/3}$ (including all $I(3d+1, d)$ with arbitrary weights $w \ge 0$), because $E_1(z) = B(\theta_z + \frac{1}{3})$ and $E_2(z) = B(\theta_z - \frac{1}{3})$ are exact circular-cut backward weights!

---

## Blunt Strategic Verdict on Avenue 2

1. **Ready for Immediate Lean 4 Formalization (Short, Pure-Algebra, Zero-Float Proofs):**
   - **Theorem 1.1 + 1.2** (Triple triangle-free backbones; 4-line $\mathcal{L}_{\mathrm{sink}}$ unweighted & weighted $CH(3)$; 4-line Co-Hasse 1-factor full `WeightedCH(D, 3)`; 6-line $\bar\tau(u) \le 1$ exact $CH(3)$ beyond locally-acyclic; Sink-SCC $\theta$-spectrum lifting Neon 167's $8/9$ floor continuously toward $1$).
   - **Theorem 1.3** (6-line 4-sink full `WeightedCH(D, 3)` + exact $W/4$ out-degree bound for all complement-bipartite $\chi(R(D)) \le 2$ $Q\mathrm{Free}(3)$ digraphs, completely closing the $C_4[T_k]$ family that defeated spectral/entropy routes).
   - **Theorem 2.1** (15-line unconditional proof of the **Weighted Chudnovsky–Seymour–Sullivan Conjecture** $\beta_w(D) \le \frac{1}{2}\gamma_w(D)$ for **all** shortcut-free $Q\mathrm{Free}(3)$ digraphs of arbitrary chromatic number and their entire iterated lexicographic blow-up closure $\mathcal{C}_{\mathrm{CSS}}$).
   - **Theorem 2.2 + 2.3** (5-line triangle-free $\mathcal{G}_4(D)$ + mediator disjointness proving the sharp $L^1/L^2/L^3$ induced-$C_4$ bridge tower; exact finite-order FAS–load coupling proving $\sigma > \frac{1+\sqrt{3}}{3} \approx 0.9107$ on all $\mathcal{C}_{\mathrm{CSS}}$).
2. **Highest-Leverage Next Constructive Targets:**
   - Proving the **Universal $L^2$ Bridge-Cut Conjecture** ($\sum_z \frac{w_z}{w(R_z)} E_1(z) E_2(z) \le \frac{W^2}{8}\gamma_w(D)$) to extend Theorem 2.1's weighted CSS closure from $\mathcal{C}_{\mathrm{CSS}}$ to all $W_{1/3}$ subdigraphs (unifying both extremizer families under proved weighted CSS).
   - Exploiting the exact **complementary FAS–load dichotomy** of Theorem 3.1: every $Q\mathrm{Free}(3)$ digraph with $\sigma < 1$ would simultaneously have to keep suffix internal mass $\gamma_x(S_k) + \beta_x(S_k) + \beta_x(P_k)$ near $0$ (forcing a near-1-cut-FAS / near-Two-DAG geometry) while avoiding the $\frac{1}{3}\gamma_x$ ceiling of circular-interval orderings.

---

## Exact Zero-Float Verification Command

```sh
python -u -B -W error tools/audit_zero_float.py studies/targets/ch/neon170_ch3_tau_backbone_ordering/verify_neon170.py
```
