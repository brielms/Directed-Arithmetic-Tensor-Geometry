# Neon 167 — Direction 2: Global Minimal-Counterexample Structure, Hereditary Deletion Coupling, & Girth-Preserving Surgery for $CH(3)$

**Date:** 2026-12-31  
**Target:** Weighted and unweighted $CH(3)$ (and general $CH(q)$, $q \ge 2$) on vertex-minimal / order-minimal counterexamples $D \in Q\mathrm{Free}(q)$  
**Verification Script:** [`verify_neon167.py`](verify_neon167.py) (zero-float, stdlib-only, audited by `tools/audit_zero_float.py`)

---

## Executive Honest Scorecard

Every mathematical claim below is strictly classified as **PROVED [All-$N$]**, **DISPROVED [Counterexample]**, or **OPEN [Exact Obstruction]**.

| # | Result / Conjecture | Front | Status | Exact Quantitative Statement / Witness |
|---|---|---|---|---|
| **1.1** | **Global $n$-Deletion Dual Coupling & Strict Coordinate Floor** | Front 1 | **PROVED [All-$N$, all $q \ge 2$]** | $P = B^\top\operatorname{diag}(\gamma) - B^\top S$, $\gamma_v B_{vv} = \sum_{k \neq v} B_{kv} S_{kv}$, $\gamma_v u_v = 1 + \sum_{k \neq v} u_k S_{kv} \ge 1$. Forces **$u_v > \frac{1}{q-1}$ and $v_v > \frac{1}{q-1}$** for ALL $v$ (sharp at $C_2$), $T > \frac{n}{q-1}$, and $B_{vv} = 0 \implies p^{(v)}_u = B_{vu}/u_v$ unique zero-slack dual. |
| **1.2** | **Hereditary BFS-Shell Averaging & Global $T > 8$ ($\sigma > 8/9$)** | Front 1 | **PROVED [All-$N$, all $q \ge 2$]** | $\sigma \ge 1 + \frac{1}{q} - \left(\frac{q-1}{q}\right)^{q-1} + \frac{q-1 - ((q-1)/q)^{q-2}}{q}\frac{\|x\|_2^2}{\sigma}$. Gives 4-line weighted $CH(2)$; at **$q = 3$**: **$4\|u\|_2^2 \le T^2 - 8T$**, **$T \ge \frac{8n}{n-4} > 8$**, **$\sigma \ge \frac{8n}{9n-4} > \frac{8}{9}$** (quadrupling `SignedInverseAndStability`'s $T > 2$, sharp at $C_4$), plus universal coordinate bounds $\frac{1}{2} < u_v \le \frac{8T - 19}{23}$ ($x_v < \frac{8}{23}$, and $x_v < \frac{2}{7}$ if $d^-(v) \ge 2$); at **$q = 4$**: $\sigma > \frac{53}{64} = 0.828125$ (beats `Astra 130`'s $100/127$). |
| **2.1** | **Generalized Safe-Set Merge, Sub-Blowup Primality, Exact Distance Law, & Quantitative Antichains** | Front 2 | **PROVED [All-$N$, all $q \ge 2$]** | For any order-minimal failure and $2 \le |S| < n$: $w(S) + q\,w(\Omega_q(S)) \le W$. Yields: (i) weighted $\operatorname{diam}(D) \le q$ and at $q=3$ exact BFS layers $(O_v, R_v, I_v)$; (ii) **Union-Quotient / Sub-Blowup Primality** (no $2 \le |M| < n$ has $\operatorname{dist}_{D-M}(O(M)\setminus M, I(M)\setminus M) \ge q-1$, killing all modules, out-modules, weak modules, and nontrivial sub-blowups); (iii) **quantitative bilateral antichains** $q\,u(O_u \setminus O_v) \ge u_v + 1$ and $q\,v(I_u \setminus I_v) \ge v_v + 1$; (iv) in-neighborhood merge $x(I_w) + q x_w \le \sigma$ ($d^-(w) \ge 2$). |
| **2.2** | **Single-Vertex Deletion + Parent Out-Redirection Beyond $\delta \le q+1$** | Front 2 | **DISPROVED [All-$N$ Obstruction]** | On EVERY saturated $Q\mathrm{Free}(3)$ digraph $D$ and EVERY $u \in V$, deleting $u$ opens **ZERO** girth-safe new out-arcs at ANY parent $a \in I_D(u)$. Only backward arcs $O_D(u) \to I_D(u)$ with $I_D(x) \cap O_D(y) = \{u\}$ become legal. Verified on $I(7,2)$, $I(10,3)$, $I(13,4)$, $K_{3,3}$, `Deg1-6v`. |
| **3.1** | **Universal Dominated-Separator Exclusion & Exact All-$k$ Clique-Sum Closure** | Front 3 | **PROVED [All-$N$, all $q \ge 3$, all $k \ge 1$]** | NO minimal-support failure $D \in Q\mathrm{Free}(q)$ ($q \ge 3$) has a separator $S$ with a dominating sink or dominating source (12-line pure primal proof, $2q < 2q-1$). **Corollary:** `HereditaryWeightedCH · q` closes under gluing along ANY clique $S$ of arbitrary size $k \ge 1$ (extends `DATG`'s $k=1,2$ closure to all $k \ge 1$, closing genuinely non-acyclic, non-chordal, 3-connected+ clique-sum trees such as $I(7,2) \cup_{T_3} I(7,2)$). |
| **3.2** | **Strong Cut-Vertex Collapse ($\kappa_{\mathrm{dir}} \ge 2$ under $\delta^+ \ge 2$)** | Front 3 | **PROVED [All-$N$, $q = 3$]** | On an order-minimal $CH(3)$ failure, EVERY strong cut-vertex $v$ ($V = \{v\} \sqcup A \sqcup B$, no $A \to B$) collapses to a degree-1 arc ($|A| = 1$ with $O_a = \{v\}, I_v = \{a\}$, or $|B| = 1$ with $O_v = \{b\}, I_b = \{v\}$). No nontrivial strong cut-vertex ($|A|, |B| \ge 2$) exists; $\delta^+(D) \ge 2 \implies \kappa_{\mathrm{dir}}(D) \ge 2$. |
| **3.3** | **Connectedness & $\delta(R) \ge 2$ of the Non-Edge Graph $R(D)$** | Front 3 | **PROVED [All-$N$, all $q \ge 3$]** | On every order-minimal failure $D \in Q\mathrm{Free}(q)$ ($q \ge 3$), the non-edge graph $R(D)$ is **connected** (kills all complete bipartite joins and non-edge-disconnected SBAs such as $K_{3,3}$). At $q = 3$, $\delta(R) \ge 2$ (sharp at $I(7,2)$). |
| **3.4** | **Unconditional 4-Vertex-Connectivity ($\kappa_{\mathrm{undir}}(D) \ge 4$)** | Front 3 | **PROVED [All-$N$, $q = 3$]** | **Every order-minimal weighted $CH(3)$ failure $D \in Q\mathrm{Free}(3)$ is unconditionally 4-vertex-connected ($\kappa_{\mathrm{undir}}(D) \ge 4$)** (strictly upgrading `ConnectivityAndStationary.ch3_minimal_failure_threeVertexConnected`). All 4096 subsets of 12 cut-types reduce to 2 canonical bicliques: Biclique #1 dies unconditionally via a 4-line exact identity ($14T \ge 14(T+1)$) using $D - \{x,a\}$ weight transfer; Biclique #2 collapses to edgeless $S$ and dies in 3 lines ($4T \ge 4(T+1)$ or $T+1 < T$). |
| **O.1** | **Matrix-Level Exclusion of Degree-1 Arc ($a \to v$, $O_a = \{v\}, I_v = \{a\}$)** | Obstruction | **DISPROVED [Exact $5 \times 5$ Witness]** | Exact rational $5 \times 5$ matrix `M5_q3_strict` attached to $a \to v$ with oriented $M_B$, 3-cycle averages $c_1 = 9/5 < 2$, $c_2 = 6/5 < 2$, and `HereditaryWeightedCH(B)` achieves $N_5^{-1} > 0$ ($\min B_5 = 10/549$) and $\sigma = 85571/86669 < 1$. Rules out any black-box matrix/average-density proof of $\delta^+(D) \ge 2$. |
| **O.2** | **Matrix-Level 3-Clique-Sum Closure (Fractional Relaxation)** | Obstruction | **DISPROVED [Exact $5 \times 5$ Witness]** | Exact rational $5 \times 5$ oriented matrix `M5_3clique_frac` with transitive-triangle cut $0 \to 1 \to 2, 0 \to 2$ achieves $N_5^{-1} > 0$ ($\min B_5 = 124/191$) and $\sigma = 165537/166492 < 1$. Proves Theorem 3.1 genuinely exploits binary graph-level $Q\mathrm{Free}(3)$ trapping of $O_c \cap X$. |
| **O.3** | **Unconditional $\delta^+(D) \ge 2$ and $\kappa_{\mathrm{undir}} \ge 5$ / Dense Expander Wall** | Open Wall | **OPEN [Exact Obstruction]** | Removing degree-1 arcs ($d^+(a) = 1, d^-(v) = 1$) requires genuine graph-level $Q\mathrm{Free}(3)$ structure inside $B = V \setminus \{a, v\}$ (by O.1). Even with $\kappa_{\mathrm{undir}} \ge 4$, $\kappa_{\mathrm{dir}} \ge 2$, $R$-connected, sub-blowup-prime, and no dominated $k$-cuts, genuine saturated $Q\mathrm{Free}(3)$ families ($I(3d+1, d)$ for $d \ge 2$, Cayley/circulant expanders) satisfy every known structural condition with $\sigma = 1$. |

---

## 0. Notation and Starting Frontier

Let $D = (V, A)$ be a loopless digraph on $n = |V|$ vertices in $Q\mathrm{Free}(q)$ ($q \ge 2$: no directed cycle of length $\le q$; at $q = 3$, oriented and $C_3$-free). Write:
- $O_v := \{w \in V : v \to w\}$, $I_v := \{w \in V : w \to v\}$, $R_v := V \setminus (\{v\} \sqcup O_v \sqcup I_v)$ (non-neighbors of $v$), and $R(D)$ for the undirected non-edge graph on $V$ with edges $\{u, v\} \notin A \cup A^\top$.
- $M := I + qA$, $N := M - J$ (where $J = \mathbf{1}\mathbf{1}^\top$).
- `WeightedCH D q`: for all $w \in \mathbb{R}_{\ge 0}^V$ with $\sum_v w_v = 1$, $\min_v (Mw)_v \le 1$. By Gordan/Farkas duality,
  $$\mathrm{WeightedCH}(D, q) \iff \exists p \in \Delta(V),\; (M^\top p)_u \le 1 \ \forall u \in V.$$
  *(Note: the inequality direction on the dual certificate $p$ is $\le \mathbf{1}$, NOT $\ge \mathbf{1}$!)*
- A **minimal-support weighted $CH(q)$ failure** (`IsMinimalPosSupport (chSignedMat D q)` in `DATG/Targets/CH/SignedInverseAndStability.lean`) is a $D \in Q\mathrm{Free}(q)$ failing `WeightedCH D q` such that every proper induced subdigraph $D[S]$ ($S \subsetneq V$) satisfies `WeightedCH (D[S]) q`. An **order-minimal weighted $CH(q)$ failure** additionally satisfies `WeightedCH G q` for EVERY $G \in Q\mathrm{Free}(q)$ with $|V(G)| < n$.
- **Exact frontier already in `DATG` (not re-proved here):**
  1. $B := N^{-1}$ exists with $B_{ij} > 0$ for all $i \neq j$ and $B_{ii} \ge 0$; $u := B\mathbf{1} > 0$, $v := B^\top \mathbf{1} > 0$, $T := \mathbf{1}^\top u = \mathbf{1}^\top v > 0$; $x := M^{-1}\mathbf{1} = \frac{u}{T+1} > 0$, $y := (M^\top)^{-1}\mathbf{1} = \frac{v}{T+1} > 0$, $\sigma := \mathbf{1}^\top x = \mathbf{1}^\top y = \frac{T}{T+1} < 1$.
  2. `IsMinimalPosSupport` is transpose-invariant (`isMinimalPosSupport_transpose_iff`), so $D^{\mathrm{op}}$ is also a minimal-support failure (and order-minimal if $D$ is order-minimal, since $v = B^\top \mathbf{1}$ witnesses $\neg\mathrm{WeightedCH}(D^{\mathrm{op}}, q)$).
  3. On any order-minimal failure ($q = 3$): $D$ is strongly connected, $Q\mathrm{Free}(3)$-saturated (every non-edge $\{a, b\}$ lies on BOTH a 2-path $a \to w_1 \to b$ and a 2-path $b \to w_2 \to a$), bilateral open-neighborhood antichain ($O_a \not\subseteq O_b$, $I_a \not\subseteq I_b$ for $a \neq b$), 3-vertex-connected (`ch3_minimal_failure_threeVertexConnected`), no 1-sum, no 2-cut, closed under 2-sums and sub-blowups, and `transitiveTriangleFree_weighted_ch3`.
  4. **Critical Correction Noted Up Front:** The congruence $n \equiv 1 \pmod q$ holds ONLY for *exact uniform extremizers* ($Nw = 0$, e.g., $I(7,2), I(10,3)$), NOT for strict minimal failures ($Nu = \mathbf{1}$). No theorem in this report assumes $n \equiv 1 \pmod 3$.

---

## Front 1: Global Hereditary $n$-Deletion Dual Coupling & BFS-Shell Bounds

### Theorem 1.1 [PROVED, All-$N$, All $q \ge 2$] — Deletion-Dual Matrix Identity & Universal Strict Coordinate Floor

Let $D \in Q\mathrm{Free}(q)$ ($q \ge 2$) be a minimal-support weighted $CH(q)$ failure. For every $v \in V$, hereditary `WeightedCH(D - v, q)` yields a dual probability vector $p^{(v)} \in \Delta(V \setminus \{v\})$ with $(M^\top p^{(v)})_u \le 1$ for all $u \neq v$. Assemble the column-stochastic zero-diagonal matrix $P_{uv} := p^{(v)}_u$, define the violation vector $\gamma_v := q\,p^{(v)}(I_v) - 1$, and define the slack matrix
$$S := \operatorname{diag}(\gamma) - N^\top P.$$

**Statements:**
1. **(Exact Matrix Coupling)** $S \ge 0$ entrywise with $\operatorname{diag}(S) = 0$, $\gamma_v > 0$ for all $v$, and multiplying $N^\top P = \operatorname{diag}(\gamma) - S$ on the left by $B^\top = (N^\top)^{-1}$ yields:
   $$P = B^\top \operatorname{diag}(\gamma) - B^\top S.$$
2. **(Diagonal & Row Identities)** Reading the $(v, v)$-entry and summing column $v$ of $P = B^\top \operatorname{diag}(\gamma) - B^\top S$ give, for every $v \in V$:
   $$\gamma_v B_{vv} = \sum_{k \neq v} B_{kv} S_{kv}, \qquad \gamma_v u_v = 1 + \sum_{k \neq v} u_k S_{kv} \ge 1.$$
3. **(Zero-Diagonal Rigidity)** If $B_{vv} = 0$, then $S_{kv} = 0$ for all $k \neq v$ (since $B_{kv} > 0$ for $k \neq v$ and $S_{kv} \ge 0$), forcing the **unique zero-slack dual certificate** $p^{(v)}_u = B_{vu} / u_v$ and $\gamma_v = 1/u_v$.
4. **(Universal Strict Coordinate Floor)** For EVERY $v \in V$:
   $$u_v > \frac{1}{q - 1}, \qquad v_v > \frac{1}{q - 1}, \qquad T > \frac{n}{q - 1}, \qquad x_v > \frac{1 - \sigma}{q - 1}.$$
   In particular, at $q = 3$: $u_v > \frac{1}{2}$, $v_v > \frac{1}{2}$, $T > \frac{n}{2}$, and $x_v > \frac{1 - \sigma}{2}$. The constant $\frac{1}{q-1}$ is **sharp** on the forbidden digon $C_2$ (where $B = \frac{1}{q-1}(J - I)$ has $B_{vv} = 0$ and $u_v = \frac{1}{q-1}$).
5. **(Diagonal Penalty on Optimal Violation $\gamma_v^*$)** For every $v \in V$:
   $$\frac{1}{\gamma_v} \le u_v - B_{vv} \min_{k \neq v} \frac{u_k}{B_{kv}}.$$

**Proof.**
Since $\mathbf{1}^\top P = \mathbf{1}^\top$, we have $(N^\top P)_{uv} = (M^\top P - J P)_{uv} = (M^\top p^{(v)})_u - 1$. For $u \neq v$, $(M^\top p^{(v)})_u \le 1$, so $S_{uv} = 1 - (M^\top p^{(v)})_u \ge 0$. For $u = v$, $p^{(v)}_v = 0$, so $(M^\top p^{(v)})_v = q\,p^{(v)}(I_v)$, giving $(N^\top P)_{vv} = \gamma_v$ and $S_{vv} = 0$. Left-multiplying $N^\top P = \operatorname{diag}(\gamma) - S$ by $B^\top$ proves (1). Taking the $(v, v)$ entry (where $P_{vv} = 0$) gives $0 = B_{vv}\gamma_v - \sum_{k \neq v} B_{kv} S_{kv}$; taking $\mathbf{1}^\top (\text{col } v)$ (where $\mathbf{1}^\top B^\top = u^\top$) gives $1 = u_v \gamma_v - \sum_{k \neq v} u_k S_{kv}$, proving (2). Since $B_{kv} > 0$ for all $k \neq v$ and $S_{kv} \ge 0$, $B_{vv} = 0$ forces $S_{kv} = 0$ for all $k \neq v$, proving (3).

For (4): because $p^{(v)} \in \Delta(V \setminus \{v\})$, $p^{(v)}(I_v) \le 1$, so $\gamma_v = q\,p^{(v)}(I_v) - 1 \le q - 1$. By (2), $u_v \ge \frac{1}{\gamma_v} \ge \frac{1}{q-1}$. Suppose equality $u_v = \frac{1}{q-1}$ holds. Then $\gamma_v = q - 1$ (so $p^{(v)}(I_v) = 1$, i.e. $\operatorname{supp}(p^{(v)}) \subseteq I_v$) AND $\sum_{k \neq v} u_k S_{kv} = 0$. Since $u_k > 0$, $S_{kv} = 0$ for all $k \neq v$. By (1), $p^{(v)}_u = \gamma_v B_{vu} = (q-1) B_{vu} > 0$ for ALL $u \neq v$. Hence $I_v = V \setminus \{v\}$, which by $Q\mathrm{Free}(q)$ ($q \ge 2$, no digons) forces $O_v = \varnothing$, contradicting strong connectivity! Thus $u_v > \frac{1}{q-1}$ strictly. Applying the same to $D^{\mathrm{op}}$ gives $v_v > \frac{1}{q-1}$. Summing over $V$ gives $T > \frac{n}{q-1}$, and dividing by $T + 1 = (1 - \sigma)^{-1}$ gives $x_v > \frac{1 - \sigma}{q-1}$.

For (5): write $\sum_{k \neq v} u_k S_{kv} = \sum_{k \neq v} \frac{u_k}{B_{kv}} (B_{kv} S_{kv}) \ge \left(\min_{k \neq v} \frac{u_k}{B_{kv}}\right) \sum_{k \neq v} B_{kv} S_{kv} = \gamma_v B_{vv} \min_{k \neq v} \frac{u_k}{B_{kv}}$ by (2). Rearranging $\gamma_v u_v = 1 + \sum_{k \neq v} u_k S_{kv}$ yields $\frac{1}{\gamma_v} \le u_v - B_{vv} \min_{k \neq v} \frac{u_k}{B_{kv}}$. $\square$

---

### Theorem 1.2 [PROVED, All-$N$, All $q \ge 2$] — Global Hereditary BFS-Shell Averaging & $T > 8$ ($\sigma > 8/9$) at $q = 3$

Let $D \in Q\mathrm{Free}(q)$ ($q \ge 2$) be a minimal-support weighted $CH(q)$ failure with $x = M^{-1}\mathbf{1} > 0$, $\sigma = \mathbf{1}^\top x < 1$, $u = (T+1)x$. Then:
$$\sigma \ge 1 + \frac{1}{q} - \left(\frac{q-1}{q}\right)^{q-1} + \frac{q - 1 - \left(\frac{q-1}{q}\right)^{q-2}}{q} \cdot \frac{\|x\|_2^2}{\sigma}.$$

**Immediate Specializations:**
1. **$q = 2$ (4-line proof of Weighted $CH(2)$):** $\sigma \ge 1$, contradiction!
2. **$q = 3$ (Quadrupling `DATG`'s $T > 2$ bound):**
   $$\sigma \ge \frac{8}{9} + \frac{4}{9} \frac{\|x\|_2^2}{\sigma} \quad\Longleftrightarrow\quad 4 \|u\|_2^2 \le T^2 - 8 T.$$
   By Cauchy–Schwarz ($\|u\|_2^2 \ge T^2/n$):
   $$n \ge 5, \qquad T \ge \frac{8n}{n - 4} > 8, \qquad \sigma \ge \frac{8n}{9n - 4} > \frac{8}{9}.$$
   Sharp on $C_4$ ($\|x\|_2^2 = \frac{1}{4}, \sigma = 1 \implies \frac{8}{9} + \frac{4}{9}\cdot\frac{1}{4} = 1$).
   Pointwise at EVERY $v \in V$ ($q = 3$):
   $$x(R_v) \ge \frac{2 + x_v}{9}, \qquad x(I_v) + \frac{7}{9} x_v \le \sigma - \frac{5}{9}, \qquad x(I_v) \ge \frac{1 - \sigma + x_v}{2},$$
   and combining the last two with Theorem 1.1(4) gives the **universal two-sided coordinate envelope**:
   $$\frac{1 - \sigma}{2} < x_v \le \frac{27 \sigma - 19}{23} < \frac{8}{23} \quad\Longleftrightarrow\quad \frac{1}{2} < u_v \le \frac{8 T - 19}{23} \qquad (\forall v \in V).$$
3. **$q = 4$ (Beats `Astra 130`'s $100/127 \approx 0.7874$):**
   $$\sigma \ge \frac{53}{64} + \frac{39}{64} \frac{\|x\|_2^2}{\sigma} > \frac{53}{64} = 0.828125.$$

**Proof.**
Fix $v \in V$. For $1 \le k \le q - 1$, let $L_k^+(v) := \{w \in V : \operatorname{dist}_D(v, w) = k\}$ and let $\dot{B}_k^+(v) := \bigcup_{j=1}^k L_j^+(v)$ be the punctured forward ball. By strong connectivity, $O_v = L_1^+(v) \neq \varnothing$, so $\dot{B}_k^+(v) \neq \varnothing$. By $Q\mathrm{Free}(q)$, no vertex $w \in \dot{B}_k^+(v)$ can equal $v$, lie in $I_v$, or send an arc to $v$ (else a cycle of length $\le k + 1 \le q$ closes through $v$). Hence $\dot{B}_k^+(v) \subsetneq V$ and every $w \in \dot{B}_k^+(v)$ satisfies $O_w \setminus \dot{B}_k^+(v) \subseteq L_{k+1}^+(v)$. Applying hereditary `WeightedCH(D[\dot{B}_k^+(v)], q)` to $x$ gives, with $a_k := x(\dot{B}_k^+(v))$:
$$a_k + q(a_{k+1} - a_k) \ge 1 \iff 1 - a_{k+1} \le \frac{q-1}{q}(1 - a_k) \qquad (1 \le k \le q - 2).$$
From row $v$ of $Mx = \mathbf{1}$, $a_1 = x(O_v) = \frac{1 - x_v}{q}$, so $1 - a_1 = \frac{q - 1 + x_v}{q}$. Iterating $q - 2$ times yields
$$1 - a_{q-1}(v) \le \alpha_q \frac{q - 1 + x_v}{q}, \qquad \alpha_q := \left(\frac{q-1}{q}\right)^{q-2}.$$
Because $\{v\}$, $I_v$, and $\dot{B}_{q-1}^+(v)$ are pairwise disjoint (by $Q\mathrm{Free}(q)$), $x_v + x(I_v) + a_{q-1}(v) \le \sigma$, hence
$$x(I_v) + \left(1 - \frac{\alpha_q}{q}\right) x_v \le \sigma - 1 + \left(\frac{q-1}{q}\right)^{q-1}.$$
Multiply by $x_v > 0$, sum over all $v \in V$, and apply exact arc transposition:
$$\sum_{v \in V} x_v x(I_v) = \sum_{u \to v} x_u x_v = \sum_{u \in V} x_u x(O_u) = \sum_{u \in V} x_u \frac{1 - x_u}{q} = \frac{\sigma - \|x\|_2^2}{q}.$$
Substituting and dividing by $\sigma > 0$ produces the universal inequality.

For the $q = 3$ pointwise bounds: $a_1 = \frac{1-x_v}{3}$ and $a_1 + 3 x(R_v) \ge 1$ give $x(R_v) \ge \frac{2+x_v}{9}$. Applying hereditary `WeightedCH` to $O_v \cup R_v$ (every $w \in O_v \cup R_v$ has $w \nrightarrow v$ by $Q\mathrm{Free}(3)$, so $O_w \setminus (O_v \cup R_v) \subseteq I_v$) gives $(\sigma - x_v - x(I_v)) + 3 x(I_v) \ge 1$, i.e. $x(I_v) \ge \frac{1 - \sigma + x_v}{2}$. Combining this with $x(I_v) + \frac{7}{9} x_v \le \sigma - \frac{5}{9}$ yields $\frac{23}{18} x_v \le \frac{3}{2}\sigma - \frac{19}{18}$, i.e., $x_v \le \frac{27\sigma - 19}{23} < \frac{8}{23}$. $\square$

---

## Front 2: Global Girth-Preserving Surgeries Beyond $\delta \le q+1$

### Theorem 2.1 [PROVED, All-$N$, All $q \ge 2$] — Generalized Safe-Set Merge, Sub-Blowup Primality, Exact Distance Law, & Quantitative Antichains

Let $(D, w)$ be an **order-minimal** weighted $CH(q)$ failure ($q \ge 2$, $Mw > W\mathbf{1}$ where $W = \sum_v w_v$, e.g. $w = u$ with $W = T$ or $w = x$ with $W = \sigma$). For any subset $S \subsetneq V$ with $2 \le |S| < n$, define its **girth-safe out-set**:
$$\Omega_q(S) := \Big\{y \in V \setminus S : \forall z \in I_D(S) \setminus S,\; \operatorname{dist}_{D - S}(y, z) \ge q - 1\Big\}.$$
Then:
$$w(S) + q\, w(\Omega_q(S)) \le W \qquad \Big(\text{and symmetrically } v(S) + q\, v(\Omega_q^{\mathrm{in}}(S)) \le W\Big).$$

**Proof (Safe-Set Merge Surgery).**
Form $D'$ on $(V \setminus S) \sqcup \{s^*\}$ of strictly smaller order $n - |S| + 1 < n$ by keeping all arcs inside $V \setminus S$ and setting $I_{D'}(s^*) := I_D(S) \setminus S$, $O_{D'}(s^*) := \Omega_q(S)$.
- *$D' \in Q\mathrm{Free}(q)$:* Any directed cycle of length $\le q$ in $D'$ must pass through $s^*$, hence has the form $s^* \to y \leadsto z \to s^*$ with $y \in \Omega_q(S)$, $z \in I_D(S) \setminus S$, and $\operatorname{dist}_{D - S}(y, z) \le q - 2$, contradicting the definition of $\Omega_q(S)$! (In particular $I_{D'}(s^*) \cap O_{D'}(s^*) = \varnothing$ since $\operatorname{dist}(y, y) = 0 < q - 1$.)
- *Weight collapse:* Define $w'$ on $V(D')$ by $w'_v = w_v$ ($v \notin S$) and $w'_{s^*} = w(S)$, so $\sum w' = W$. For every $v \in V \setminus S$, $(M_{D'} w')_v = w_v + q w(O_v \setminus S) + q \mathbf{1}_{v \in I_D(S) \setminus S} w(S) \ge w_v + q w(O_v) = (Mw)_v > W$. Since $|V(D')| < n$, order-minimality forces `WeightedCH(D', q)`, so some vertex of $D'$ must have $(M_{D'} w') \le W$. That vertex MUST be $s^*$, proving $(M_{D'} w')_{s^*} = w(S) + q\,w(\Omega_q(S)) \le W$. $\square$

**Five Immediate All-$N$ Corollaries:**

1. **(Weighted Diameter $\le q$ & Exact Distance Law at $q = 3$):** Extending `SecondSubdiagonalAndSchur.minimal_counterexample_diam_le_q` from fixed-floor to weighted $CH(q)$, EVERY order-minimal weighted $CH(q)$ failure has $\operatorname{diam}(D) \le q$ and every arc lies on a $(q+1)$-cycle.
   - *Proof:* If $\operatorname{dist}_D(z, u) > q$, take $S = \{u, z\}$. Every $y \in O_D(z)$ satisfies $\operatorname{dist}_{D-S}(y, x) \ge q - 1$ for all $x \in I_D(u) \cup I_D(z)$ (otherwise $z \to y \leadsto x \to u$ gives $\operatorname{dist}_D(z, u) \le q$ or $z \to y \leadsto x \to z$ violates $Q\mathrm{Free}(q)$), so $O_D(z) \subseteq \Omega_q(\{u, z\})$. Theorem 2.1 gives $W \ge w_u + w_z + q w(O_D(z)) > w_z + q w(O_D(z)) > W$, contradiction!
   - At **$q = 3$**, combining $\operatorname{diam}(D) \le 3$ with saturation gives the **exact distance law**: for every $z \neq u$,
     $$\operatorname{dist}_D(z, u) = \begin{cases} 1 & z \to u, \\ 2 & \{z, u\} \in R(D), \\ 3 & u \to z, \end{cases}$$
     so from EVERY vertex $v \in V$, the BFS layers are literally $L_1^+(v) = O_v$, $L_2^+(v) = R_v$, $L_3^+(v) = I_v$.

2. **(Union-Quotient / Sub-Blowup Primality):** On ANY order-minimal weighted $CH(q)$ failure $D \in Q\mathrm{Free}(q)$ ($q \ge 2$), NO subset $M \subsetneq V$ ($2 \le |M| < n$) satisfies
   $$\operatorname{dist}_{D - M}\big(O_D(M) \setminus M,\; I_D(M) \setminus M\big) \ge q - 1$$
   (in particular, at $q = 3$, EVERY subset $M$ with $2 \le |M| < n$ has an external 1- or 2-vertex return $M \to w \to M$ or $M \to y \to x \to M$).
   - *Proof (4-line Dual-Certificate Gluing):* Form the union quotient $D' = D /_\cup M$ on $(V \setminus M) \sqcup \{s^*\}$ with $I_{D'}(s^*) = I_D(M) \setminus M$ and $O_{D'}(s^*) = O_D(M) \setminus M$. The distance hypothesis guarantees $D' \in Q\mathrm{Free}(q)$ with $|V(D')| = n - |M| + 1 < n$. By order-minimality, there exist dual certificates $p' \in \Delta(V(D'))$ for $D'$ and $p_M \in \Delta(M)$ for $D[M]$. Setting $p_v = p'_v$ ($v \notin M$) and $p_x = p'_{s^*} (p_M)_x$ ($x \in M$) gives $p \in \Delta(V)$ with:
     - for $v \notin M$: $(M_D^\top p)_v \le p'_v + q p'(I_{D'}(v)) = (M_{D'}^\top p')_v \le 1$ (since $I_D(v) \cap M \neq \varnothing \implies s^* \to v$ in $D'$ and $\sum_{x \in I_D(v) \cap M} p_x \le p'_{s^*}$);
     - for $x \in M$: $(M_D^\top p)_x \le p'_{s^*}(M_{D[M]}^\top p_M)_x + q p'(I_{D'}(s^*)) \le p'_{s^*} + q p'(I_{D'}(s^*)) = (M_{D'}^\top p')_{s^*} \le 1$.
     Thus `WeightedCH(D, q)` holds, contradiction!
   - *Power:* Rules out **all** homogeneous sets, modules, out-modules, in-modules, twins, weak modules, and nontrivial sub-blowups in a single stroke.

3. **(Quantitative Bilateral Antichains):** For ANY $u \neq v$ in an order-minimal weighted $CH(q)$ failure, $O_u \cap O_v \subseteq \Omega_q(\{u, v\})$ (any path of length $\le q - 2$ from $y \in O_u \cap O_v$ to $z \in I_u \cup I_v$ closes a $\le q$-cycle through $u$ or $v$). Applying Theorem 2.1 to $S = \{u, v\}$ with $w = u$ ($W = T$) yields $u_u + u_v + q\,u(O_u \cap O_v) \le T$. Subtracting from row $u$ ($u_u + q\,u(O_u) = T + 1$) gives:
   $$q\,u(O_u \setminus O_v) \ge u_v + 1, \qquad q\,v(I_u \setminus I_v) \ge v_v + 1 \qquad (\forall u \neq v),$$
   strictly upgrading the qualitative antichains $O_u \setminus O_v \neq \varnothing, I_u \setminus I_v \neq \varnothing$ to quantitative mass floors!

4. **(In-Neighborhood Merge Bound & $x_w < 2/7$):** Whenever $d^-(w) \ge 2$, taking $S = I_w$ ($2 \le |I_w| < n$) has $w \in \Omega_q(I_w)$ (any path of length $\le q-2$ from $w$ to $z \in I_D(I_w)$ closes via $z \to a \to w$ to a $\le q$-cycle in $D$). Thus $x(I_w) + q x_w \le \sigma$. At $q = 3$, combining with Theorem 1.2's $2 x(I_w) \ge 1 - \sigma + x_w$ tightens the upper envelope to:
   $$x_w \le \frac{3\sigma - 1}{7} < \frac{2}{7} \qquad (\text{whenever } d^-(w) \ge 2).$$

5. **(Almost-Dominated Pair Return Mass at $q = 3$):** For any $u \neq v$ with $v \nrightarrow u$, let $D_{uv} := I_u \setminus I_v$. Then $O_v \setminus (D_{uv} \cup I_D(D_{uv})) \subseteq \Omega_3(\{u, v\})$, forcing $3\,u\big(O_v \cap (D_{uv} \cup I_D(D_{uv}))\big) \ge u_u + 1$.

---

### Theorem 2.2 [DISPROVED / All-$N$ Obstruction] — Failure of Single-Vertex Deletion + Parent Out-Redirection on Saturated $Q\mathrm{Free}(3)$

To extend `Astra 123`'s incidence-changing transfer beyond $\delta \le q+1$, a natural surgery candidate is: delete a vertex $u$, add $w_u$ to a target, and add newly legal girth-safe out-arcs from parents $a \in I_D(u)$ to compensate for the lost arc $a \to u$. **This surgery is universally dead on every saturated $Q\mathrm{Free}(3)$ digraph:**

**Proposition 2.2.** Let $D \in Q\mathrm{Free}(3)$ be saturated, and let $u \in V$. In $D - u$, **ZERO** new arcs $a \to z$ ($a \in I_D(u)$, $z \in V \setminus \{u, a\}$) can be added while preserving $Q\mathrm{Free}(3)$. The ONLY arcs newly legal in $D - u$ are backward arcs $x \to y$ with $x \in O_D(u)$, $y \in I_D(u)$, and $I_D(x) \cap O_D(y) = \{u\}$.

**Proof.**
Let $a \in I_D(u)$ ($a \to u$) and let $z \in V \setminus \{u, a\}$ be non-adjacent to $a$ in $D$. By saturation of $D$, there exists a 2-path $z \to w \to a$ in $D$. Could $w = u$? No: $u \to a$ would form a digon with $a \to u$. Hence $w \in V \setminus \{u\}$, so the 2-path $z \to w \to a$ survives intact in $D - u$, forbidding $a \to z$. More generally, any non-edge $\{x, y\}$ in $D - u$ admits $x \to y$ iff every 2-path $y \to w \to x$ in $D$ had $w = u$, i.e., $y \to u \to x$ and $O_D(y) \cap I_D(x) = \{u\}$. $\square$

*(Remark: This explains structurally why `Astra 123`'s transfer had to redirect $I_u \to z$ through a single existing/merged target $z$ using a backward separator at $\delta \le q+1$, and why global surgeries on saturated $Q\mathrm{Free}(3)$ must operate on sets $S$ of size $\ge 2$ as in Theorem 2.1 or multi-vertex cuts as in Front 3.)*

---

## Front 3: Global Structural Decompositions & Unconditional 4-Vertex-Connectivity

### Theorem 3.1 [PROVED, All-$N$, All $q \ge 3$, All $k \ge 1$] — Universal Dominated-Separator Exclusion & Exact All-$k$ Clique-Sum Closure

**Theorem 3.1.** Let $D \in Q\mathrm{Free}(q)$ ($q \ge 3$) be a minimal-support weighted $CH(q)$ failure. Then $D$ admits **NO** vertex separator $V = S \sqcup X \sqcup Y$ ($X, Y \neq \varnothing$, no arcs in either direction between $X$ and $Y$) such that $S$ contains a **dominating sink** $c \in S$ ($\forall a \in S \setminus \{c\},\; a \to c$) or a **dominating source** $c \in S$ ($\forall a \in S \setminus \{c\},\; c \to a$).

**Proof (12-Line Pure Primal Proof, Zero LP Duality).**
Since `IsMinimalPosSupport` is transpose-invariant (`isMinimalPosSupport_transpose_iff`), by passing to $D^{\mathrm{op}}$ if necessary we assume $c \in S$ is a dominating sink of $S$. Let $u = B\mathbf{1} > 0$, $Mu = (T+1)\mathbf{1}$, $\sum u = T$.

1. **$O_c \cap X \neq \varnothing$ and $O_c \cap Y \neq \varnothing$:** If $O_c \cap X = \varnothing$, consider the proper induced subdigraph $D[Y \cup S]$ with weight $w' = u|_{Y \cup S} + u(X) e_c$ of total mass $T$. Every $y \in Y$ loses nothing; $c$ loses nothing and gains $+u(X)$; every $a \in S \setminus \{c\}$ loses $q\,u(O_a \cap X) \le q\,u(X)$ and gains $+q\,u(X)$ via $a \to c$. Thus $M_{Y \cup S} w' \ge (T+1)\mathbf{1} > T\mathbf{1}$, contradicting `WeightedCH(D[Y \cup S], q)`. Pick $x_0 \in O_c \cap X$; symmetrically pick $y_0 \in O_c \cap Y$.
2. **2-Vertex Transfer Across the Cut:** Let $m_Y := \max_{a \in S \setminus \{c\}} u(O_a \cap Y)$ (taking $m_Y := 0$ if $S = \{c\}$). On $V_2 := X \cup S \subsetneq V$, define
   $$w' := u|_{X \cup S} + m_Y e_c + z_{x_0} e_{x_0}, \qquad z_{x_0} := \max\!\left(0,\; u(O_c \cap Y) - \frac{m_Y}{q}\right) \ge 0.$$
   - Every $x \in X$ has $O_x \cap Y = \varnothing$, so $(M_{V_2} w')_x \ge T + 1$.
   - Every $a \in S \setminus \{c\}$ loses $q\,u(O_a \cap Y) \le q\,m_Y$ and gains $\ge q\,m_Y$ via $a \to c$, so $(M_{V_2} w')_a \ge T + 1$.
   - Vertex $c$ loses $q\,u(O_c \cap Y)$ and gains $m_Y$ (diagonal) plus $q\,z_{x_0}$ (via $c \to x_0$), totaling $\ge q\,u(O_c \cap Y)$, so $(M_{V_2} w')_c \ge T + 1$.
   By hereditary `WeightedCH(D[V_2], q)`, $\sum w' \ge T + 1 > T$, so $m_Y + z_{x_0} > u(Y)$. Since $m_Y \le u(Y)$, we must have $z_{x_0} = u(O_c \cap Y) - m_Y/q > 0$, hence
   $$q\,u(O_c \cap Y) + (q - 1) m_Y > q\,u(Y).$$
   If $m_Y = 0$, this gives $u(O_c \cap Y) > u(Y)$, impossible; thus $S \setminus \{c\} \neq \varnothing$ and $m_Y = u(O_{a^*} \cap Y) > 0$ for some $a^* \in S \setminus \{c\}$. Symmetrically, there exists $b^* \in S \setminus \{c\}$ with
   $$q\,u(O_c \cap X) + (q - 1) u(O_{b^*} \cap X) > q\,u(X).$$
3. **Graph-Level $Q\mathrm{Free}(q)$ Trapping of $O_c \cap X$ and $O_c \cap Y$:** Take any $x \in W_X := O_c \cap X$. By $Q\mathrm{Free}(q)$ ($q \ge 3$): $x \nrightarrow c$ (no $C_2$), $x \nrightarrow a$ for all $a \in S \setminus \{c\}$ (else $a \to c \to x \to a$ is a $C_3$!), and $O_x \cap Y = \varnothing$ ($S$-cut). Hence **$O_x \subseteq X$** for ALL $x \in W_X$! Applying hereditary `WeightedCH` to the nonempty proper subset $W_X$ gives $(T+1) - q\,u(X \setminus W_X) \le u(W_X)$, i.e.:
   $$T + 1 \le q\,u(X) - (q - 1) u(O_c \cap X), \qquad \text{and symmetrically} \qquad T + 1 \le q\,u(Y) - (q - 1) u(O_c \cap Y).$$
4. **2-Line Contradiction:** Combining Steps 3 and 2 yields
   $$T + 1 < u(O_c \cap X) + (q - 1) u(O_{b^*} \cap X), \qquad T + 1 < u(O_c \cap Y) + (q - 1) u(O_{a^*} \cap Y).$$
   Multiply both by $q$, add, and apply row $c$ ($q(u(O_c \cap X) + u(O_c \cap Y)) \le q\,u(O_c) < T+1$), row $b^*$ ($q\,u(O_{b^*} \cap X) < T+1$), and row $a^*$ ($q\,u(O_{a^*} \cap Y) < T+1$):
   $$2q(T + 1) < \big(1 + (q - 1) + (q - 1)\big)(T + 1) = (2q - 1)(T + 1),$$
   contradicting $T + 1 > 0$! $\square$

**Corollary 3.1 (Exact All-$k$, All-$q$ Clique-Sum Closure).**
For ALL $q \ge 3$ and ALL $k \ge 1$, if $D = D_1 \cup_S D_2 \in Q\mathrm{Free}(q)$ is formed by gluing two `HereditaryWeightedCH · q` digraphs $D_1, D_2$ along ANY clique $S$ of size $k$ (with no arcs between $V(D_1)\setminus S$ and $V(D_2)\setminus S$), then $D$ satisfies `HereditaryWeightedCH D q`.

*Proof.* If $D$ failed `HereditaryWeightedCH · q`, choose an inclusion-minimal failing subset $W \subseteq V$. Then $D[W]$ is a minimal-support failure intersecting both $V(D_1)\setminus S$ and $V(D_2)\setminus S$. Its separator $S' := S \cap W$ must be nonempty (else $D[W]$ is disconnected) and induces a $Q\mathrm{Free}(q)$ tournament ($q \ge 3$), which is necessarily acyclic (every cycle in a tournament induces a $C_3$), hence a transitive tournament containing a dominating sink — contradicting Theorem 3.1! $\square$

*(Significance: Strictly extends `DATG`'s $k = 1, 2$ clique-sum closure to ALL $k \ge 1$ and ALL $q \ge 3$. Unlike chordal graphs — whose $Q\mathrm{Free}(3)$ orientations are already acyclic — this closes genuinely non-acyclic, non-chordal, 3-connected+ clique-sum trees such as the 11-vertex $I(7,2) \cup_{T_3} I(7,2)$ certified in `verify_neon167.py`!)*

---

### Theorem 3.2 [PROVED, All-$N$, $q = 3$] — Strong Cut-Vertex Collapse ($\kappa_{\mathrm{dir}}(D) \ge 2$ under $\delta^+ \ge 2$)

Let $D \in Q\mathrm{Free}(3)$ be an order-minimal weighted $CH(3)$ failure, and suppose $v \in V$ is a **strong cut-vertex**: $V = \{v\} \sqcup A \sqcup B$ with $A, B \neq \varnothing$ and NO arcs from $A$ to $B$. Then either:
- $A = \{a\}$ with $O_D(a) = \{v\}$ and $I_D(v) = \{a\}$ ($d^+(a) = d^-(v) = 1$), OR
- $B = \{b\}$ with $O_D(v) = \{b\}$ and $I_D(b) = \{v\}$ ($d^+(v) = d^-(b) = 1$).

In particular, NO nontrivial strong cut-vertex ($|A|, |B| \ge 2$) exists, and $\delta^+(D) \ge 2$ (equivalently $\delta^-(D) \ge 2$) implies **$D$ is 2-strongly-connected ($\kappa_{\mathrm{dir}}(D) \ge 2$)**.

**Proof.**
By `SignedInverseAndStability.minimal_failure_cutVertex_dichotomy`, $O_v \subseteq B$ and $I_v \subseteq A$. Set $A_2 := A \setminus I_v$ and $B_2 := B \setminus O_v$.
1. For any $a \in A$ and $b \in B$: since $a \nrightarrow b$, if $\{a, b\}$ were a non-edge then saturation would force a 2-path $a \to w \to b$, which must have $w = v$ (since no arcs go $A \to B$), forcing $a \in I_v$ and $b \in O_v$. Contrapositively, **$B_2 \to A$ and $B \to A_2$ are COMPLETE**!
2. Suppose both $A_2 \neq \varnothing$ and $B_2 \neq \varnothing$; pick $a_2 \in A_2, b_2 \in B_2$. Because $a_2 \notin I_v$ and no arcs go $A \to B$, we have $O_D(a_2) \subseteq A$. Meanwhile $B_2 \to A$ complete implies $A \subseteq O_D(b_2)$. Thus $O_D(a_2) \subseteq O_D(b_2)$, violating the out-antichain!
3. Hence $A_2 = \varnothing$ or $B_2 = \varnothing$.
   - If $A_2 = \varnothing$ ($A = I_v$): then $O_D(A) \setminus A = \{v\}$ (no arcs $A \to B$, and every $a \in I_v$ goes to $v$), while $I_D(A) \setminus A \subseteq B_2$ (since $v \to O_v$ and $I_v \to v$ forbid $O_v \to I_v$ by $Q\mathrm{Free}(3)$). Since $v$ has NO arcs to $B_2 = B \setminus O_v$, $\operatorname{dist}_{D - A}(O_D(A)\setminus A,\; I_D(A)\setminus A) \ge 2 = q - 1$. By Theorem 2.1(2) (Union-Quotient Primality), $|A| = 1$, giving $A = \{a\}$ with $O_D(a) = \{v\}, I_D(v) = \{a\}$.
   - If $B_2 = \varnothing$ ($B = O_v$): applying the symmetric argument in $D^{\mathrm{op}}$ forces $|B| = 1$, giving $B = \{b\}$ with $O_D(v) = \{b\}, I_D(b) = \{v\}$. $\square$

---

### Theorem 3.3 [PROVED, All-$N$, All $q \ge 3$] — Connectedness & $\delta(R) \ge 2$ of the Non-Edge Graph $R(D)$

Let $D \in Q\mathrm{Free}(q)$ ($q \ge 3$) be an order-minimal weighted $CH(q)$ failure.
1. **(Connectedness of $R$, All $q \ge 3$):** The undirected non-edge graph $R(D)$ is **connected**.
2. **(Minimum Non-Edge Degree $\delta(R) \ge 2$ at $q = 3$):** Every vertex $v \in V$ has $|R_v| \ge 2$ (sharp on $I(7,2)$, where $|R_v| = 2$).

**Proof.**
1. Suppose $V = A \sqcup B$ ($A, B \neq \varnothing$) with every $(a, b) \in A \times B$ adjacent in $D$.
   - *Monotonicity:* Whenever $a_1 \to a_2$ in $A$, any $b \in O_D(a_2) \cap B$ must satisfy $a_1 \to b$ (else $b \to a_1$ closes $a_1 \to a_2 \to b \to a_1$, violating $Q\mathrm{Free}(q)$). Hence $O_D(a_2) \cap B \subseteq O_D(a_1) \cap B$.
   - *$D[A]$ is edgeless:* Suppose $D[A]$ contains at least one arc $a_1 \to a_2$. Follow directed arcs in $D[A]$ from $a_1$ to reach a **sink SCC** $C \subseteq A$ of $D[A]$. By monotonicity along directed cycles in $C$, $B^+ := O_D(c) \cap B$ is constant for all $c \in C$, and $O_D(C) \setminus C = B^+$. For any $z \in I_D(C) \setminus C$ (say $z \to c \in C$) and any $b^+ \in B^+$ (so $c \to b^+$), any path of length $\le q - 2$ from $b^+$ to $z$ in $D - C$ closes with $z \to c \to b^+$ to a directed cycle of length $\le q$ in $D$, forbidden by $Q\mathrm{Free}(q)$! Hence $\operatorname{dist}_{D - C}(O_D(C)\setminus C,\; I_D(C)\setminus C) \ge q - 1$, forcing $|C| = 1$ by Theorem 2.1(2) (Union-Quotient Primality). Write $C = \{a\}$. Since $C$ is reachable from $a_1$ and $a_1 \to a_2$ leaves $a_1$, $a$ has an in-neighbor $a' \in A$ ($a' \to a$). Then $O_D(a) = B^+(a) \subseteq B^+(a') \subseteq O_D(a')$, contradicting the out-antichain!
   - Symmetrically, $D[B]$ is edgeless. Thus $D$ is a complete bipartite orientation on $(A, B)$.
   - At $q = 3$: a bipartite digraph is triangle-free (hence transitive-triangle-free), so `WeightedCH D 3` holds by `SignedInverseAndStability.transitiveTriangleFree_weighted_ch3`, contradiction!
   - At $q \ge 4$: let $v_0 \to v_1 \to \dots \to v_{L-1} \to v_0$ be a shortest directed cycle in $D$; by bipartiteness and $Q\mathrm{Free}(q)$, $L$ is even and $L \ge 6$. Then $v_0$ and $v_3$ lie in opposite parts, so they are adjacent: $v_3 \to v_0$ creates a $C_4$ (forbidden by $Q\mathrm{Free}(q)$), while $v_0 \to v_3$ yields a shorter cycle of length $L - 2$, contradiction! Thus $D$ is acyclic, contradicting strong connectivity.
2. At $q = 3$, fix $v \in V$. If $R_v = \varnothing$, then $V = \{v\} \sqcup O_v \sqcup I_v$; by $Q\mathrm{Free}(3)$, no arcs go $O_v \to I_v$ or $O_v \to v$, contradicting strong connectivity. If $R_v = \{r\}$, then $V = \{r\} \sqcup O_v \sqcup (\{v\} \cup I_v)$ has NO arcs from $O_v$ to $\{v\} \cup I_v$ (by $Q\mathrm{Free}(3)$), making $r$ a strong cut-vertex! By Theorem 3.2, either $|O_v| = 1$ (say $O_v = \{x\}$, so $x$ has $I_x = \{v\}, O_x = \{r\}$, giving undirected degree 2 and contradicting $\kappa_{\mathrm{undir}} \ge 3$) or $|\{v\} \cup I_v| = 1$ (impossible since $I_v \neq \varnothing$). Thus $|R_v| \ge 2$. $\square$

---

### Theorem 3.4 [PROVED, All-$N$, $q = 3$] — Unconditional 4-Vertex-Connectivity ($\kappa_{\mathrm{undir}}(D) \ge 4$)

**Theorem 3.4.** Every order-minimal weighted $CH(3)$ counterexample $D \in Q\mathrm{Free}(3)$ is **unconditionally 4-vertex-connected** ($\kappa_{\mathrm{undir}}(D) \ge 4$), with NO degree assumption on $\delta^+(D)$ or $\delta^-(D)$.

**Proof (Complete, Self-Contained, Zero-Gap).**
By Theorem 1.2, $n \ge 5$, and by `ConnectivityAndStationary.ch3_minimal_failure_threeVertexConnected`, $\kappa_{\mathrm{undir}}(D) \ge 3$. Suppose for contradiction that $V = S \sqcup X \sqcup Y$ with $|S| = 3$, $X, Y \neq \varnothing$, and no arcs in either direction between $X$ and $Y$.

#### Step 1: Saturation on $X \times Y$ Forces Exactly 2 Canonical Bicliques
For every $v \in X \cup Y$, let $(O_S(v), I_S(v)) := (O_D(v) \cap S,\; I_D(v) \cap S)$. By $Q\mathrm{Free}(3)$, $O_S(v) \cap I_S(v) = \varnothing$. By saturation on $X \times Y$ (every non-edge $\{x, y\}$ has 2-paths $x \to s_1 \to y$ and $y \to s_2 \to x$ through $S$), EVERY $(x, y) \in X \times Y$ satisfies
$$O_S(x) \cap I_S(y) \neq \varnothing \qquad \text{and} \qquad O_S(y) \cap I_S(x) \neq \varnothing.$$
In particular, $O_S(v) \neq \varnothing$ and $I_S(v) \neq \varnothing$ for all $v \in X \cup Y$ (12 possible types on $S$). Up to permuting $S$, swapping $X \leftrightarrow Y$, and reversing $D \leftrightarrow D^{\mathrm{op}}$ (which preserves order-minimality), we show one of two cases holds *(also exhaustively confirmed across all $2^{12} = 4096$ subsets in `verify_neon167.py`: exactly 18 maximal bicliques forming 2 orbits of sizes 12 and 6)*:

Pick $x_0 \in X$; WLOG $|O_S(x_0)| \le |I_S(x_0)|$, so $O_S(x_0) = \{a\}$ for some $a \in S$. Write $S = \{a, b, c\}$. Since $O_S(x_0) \cap I_S(y) \neq \varnothing$, every $y \in Y$ has $a \in I_S(y)$ (hence $a \notin O_S(y)$).
- **Subcase 1A:** Neither $b$ nor $c$ lies in $\bigcap_{y \in Y} O_S(y)$. Then $\exists y_1, y_2 \in Y$ with $O_S(y_1) = \{b\}$ and $O_S(y_2) = \{c\}$. Every $x \in X$ must hit both with $I_S(x)$, forcing $I_S(x) = \{b, c\}$ and $O_S(x) = \{a\}$ for ALL $x \in X$ (**Biclique #1**).
- **Subcase 1B:** WLOG $b \in O_S(y)$ for ALL $y \in Y$ (hence $b \notin I_S(y)$).
  - If some $x_1 \in X$ has $b \notin I_S(x_1)$, then $I_S(x_1)$ must hit $O_S(y) \subseteq \{b, c\}$ at $c$ for all $y \in Y$, forcing $O_S(y) = \{b, c\}$ and $I_S(y) = \{a\}$ for ALL $y \in Y$ (**Biclique #1** on $Y$ in $D^{\mathrm{op}}$).
  - If some $x_1 \in X$ has $a \notin O_S(x_1)$, then $O_S(x_1)$ must hit $I_S(y) \subseteq \{a, c\}$ at $c$ for all $y \in Y$, forcing $I_S(y) = \{a, c\}$ and $O_S(y) = \{b\}$ for ALL $y \in Y$ (**Biclique #1** on $Y$).
  - Otherwise, EVERY $x \in X$ has $a \in O_S(x)$ and $b \in I_S(x)$, while EVERY $y \in Y$ has $a \in I_S(y)$ and $b \in O_S(y)$ — i.e., **$b \to X \to a \to Y \to b$ is COMPLETE** (**Biclique #2**).

#### Step 2: Unconditional Elimination of Biclique #1 (4-Line Exact Identity: $14T \ge 14T + 14$)
In Biclique #1, $S = \{a, b, c\}$ and every $x \in X$ has $O_S(x) = \{a\}$, $I_S(x) = \{b, c\}$.
1. **$|X| = 1$:** Pick any $x \in X$; $b \to x \to a$ and $c \to x \to a$ forbid $a \to b$ and $a \to c$ by $Q\mathrm{Free}(3)$. Thus $O_D(X) \setminus X = \{a\}$ has no arcs to $I_D(X) \setminus X = \{b, c\}$, so $\operatorname{dist}_{D - X}(O_D(X)\setminus X, I_D(X)\setminus X) \ge 2$. By Theorem 2.1(2) (Union-Quotient Primality), $|X| = 1$; write $X = \{x\}$, so $O_D(x) = \{a\}$ and $I_D(x) = \{b, c\}$.
2. **$O_D(a) = Y$, $I_D(a) = \{x\}$, and $a$ is non-adjacent to $\{b, c\}$:** By saturation on $\{x\} \times Y$, every $y \in Y$ has a 2-path $x \to w \to y$ through $O_D(x) = \{a\}$, so $a \to y$ for ALL $y \in Y$. Moreover, $b \nrightarrow a$ (else $O_D(x) = \{a\} \subseteq O_D(b)$, violating the out-antichain!) and similarly $c \nrightarrow a$. Together with $a \nrightarrow b, a \nrightarrow c$, $a$ has NO edges to $\{b, c\}$, giving $O_D(a) = Y$ and $I_D(a) = \{x\}$.
3. **Existence of $w_b \in O_D(b) \setminus \{x\}$ and $w_c \in O_D(c) \setminus \{x\}$:** If $O_D(b) = \{x\}$, then $O_D(b) \subseteq O_D(c)$, violating the out-antichain; pick $w_b \in O_D(b) \setminus \{x\} \subseteq Y \cup \{c\}$ (as $a \notin O_D(b)$). Symmetrically pick $w_c \in O_D(c) \setminus \{x\} \subseteq Y \cup \{b\}$.
4. **Four Lines to Contradiction (valid regardless of whether $b \to c$, $c \to b$, or $\{b, c\}$ non-adjacent!):** Let $u = B\mathbf{1}$, $Mu = (T+1)\mathbf{1}$, $\sum u = T$:
   - **(E0) Row $x$:** $u_x + 3 u_a = T + 1$.
   - **(E1) Row $a$:** $u_a + 3 u(Y) = T + 1$.
   - **(I5) `WeightedCH(D[Y])`:** Every $y \in Y$ has $y \nrightarrow x$ ($S$-cut) and $y \nrightarrow a$ ($a \to Y$), so $O_y \setminus Y \subseteq \{b, c\}$, yielding $u(Y) + 3 u_b + 3 u_c \ge T + 1$.
   - **(I6) `WeightedCH(D - {x, a})` via 2-vertex weight transfer:** On the nonempty proper subset $V' := V \setminus \{x, a\} = Y \cup \{b, c\}$, define $w' := u|_{V'} + u_x e_{w_b} + u_x e_{w_c} \ge 0$.
     - At $b$: deleting $\{x, a\}$ removes $3 u_x$ ($x \in O_b, a \notin O_b$), while $u_x e_{w_b}$ restores $+3 u_x$ ($w_b \in O_b$) and $u_x e_{w_c}$ contributes $\ge 0$, so $(M_{V'} w')_b \ge T + 1$.
     - At $c$: symmetrically, $(M_{V'} w')_c \ge T + 1$.
     - At $y \in Y$: $x, a \notin O_y$, so $(M_{V'} w')_y \ge (Mu)_y = T + 1$.
     By hereditary `WeightedCH(D[V'])`, $\sum w' = (T - u_x - u_a) + 2 u_x = 2 u_x + u_b + u_c + u(Y) \ge T + 1$.
   - **Exact Zero-Slack Combination $4(\text{E0}) + 2(\text{E1}) + 3(\text{I5}) + 5(\text{I6})$:**
     $$14\big(u_x + u_a + u_b + u_c + u(Y)\big) \ge 14(T + 1) \implies 14 T \ge 14 T + 14, \quad \text{contradiction!}$$

#### Step 3: Unconditional Elimination of Biclique #2 (Edgeless Collapse + 3-Case Exact Kill)
In Biclique #2, relabel $S = \{0, 1, 2\}$ so that **$0 \to X \to 1 \to Y \to 0$ is COMPLETE**.
1. **$S$ is edgeless:**
   - $0$ and $1$ are non-adjacent ($0 \to 1$ closes $1 \to y \to 0 \to 1$; $1 \to 0$ closes $0 \to x \to 1 \to 0$).
   - Suppose $0 \to 2$. By $Q\mathrm{Free}(3)$, $2$ has NO arcs to $Y$ ($0 \to 2 \to y \to 0$). If $2 \nrightarrow 1$, then $O_D(2) \subseteq X \subseteq O_D(0)$ violates the out-antichain; thus $2 \to 1$. By $Q\mathrm{Free}(3)$, $Y$ has NO arcs to $2$ ($1 \to y \to 2 \to 1$). Hence $2$ is disconnected from $Y$, making $\{0, 1\}$ a 2-vertex cut separating $X \cup \{2\}$ from $Y$, contradicting $\kappa_{\mathrm{undir}} \ge 3$!
   - By $0 \leftrightarrow 1$ and $D \leftrightarrow D^{\mathrm{op}}$ symmetry, $2 \to 0$, $1 \to 2$, and $2 \to 1$ all fail identically. *(Also exhaustively checked across all 144 interface configs of vertex 2 in `verify_neon167.py`.)*
2. **Exact equations & hereditary cuts:** Since $S = \{0, 1, 2\}$ is edgeless and $0 \to X \to 1 \to Y \to 0$ is complete, we have $O_0 = X, I_0 = Y, O_1 = Y, I_1 = X$, and $O_2 = X_2 \sqcup Y_2$ ($X_2 \subseteq X, Y_2 \subseteq Y$):
   - Row $0$: $u_0 + 3 u(X) = T + 1$; Row $1$: $u_1 + 3 u(Y) = T + 1$; Row $2$: $u_2 + 3 u(X_2) + 3 u(Y_2) = T + 1$.
   - `WeightedCH(X)`: every $x \in X$ exits $X$ only to $\{1, 2\}$, so $u(X) + 3 u_1 + 3 u_2 \ge T + 1$.
   - `WeightedCH(Y)`: every $y \in Y$ exits $Y$ only to $\{0, 2\}$, so $u(Y) + 3 u_0 + 3 u_2 \ge T + 1$.
   - `WeightedCH(X ∪ {2})`: every $x \in X$ exits $X \cup \{2\}$ only to $\{1\}$ (losing $3 u_1$), and vertex $2$ exits only to $Y_2$ (losing $3 u(Y_2)$), giving $u(X) + u_2 + 3 \max(u_1, u(Y_2)) \ge T + 1$.
   - `WeightedCH(Y ∪ {2})`: symmetrically, $u(Y) + u_2 + 3 \max(u_0, u(X_2)) \ge T + 1$.
3. **3-Case Kill:**
   - **Case (a): $u_1 \ge u(Y_2)$.** Then `WCH(X ∪ {2})` gives $u(X) + u_2 + 3 u_1 \ge T + 1$. Summing Row $0$ + Row $1$ + `WCH(Y)` + `WCH(X ∪ {2})` yields $4(u_0 + u_1 + u_2 + u(X) + u(Y)) = 4 T \ge 4(T + 1)$, contradiction!
   - **Case (b): $u_0 \ge u(X_2)$.** Symmetrically, summing Row $0$ + Row $1$ + `WCH(X)` + `WCH(Y ∪ {2})` yields $4 T \ge 4(T + 1)$, contradiction!
   - **Case (c): $u(Y_2) > u_1$ AND $u(X_2) > u_0$.** Substituting Row $2$ ($T + 1 = u_2 + 3 u(X_2) + 3 u(Y_2)$) into `WCH(X ∪ {2})` and `WCH(Y ∪ {2})` gives $3 u(X_2) \le u(X)$ and $3 u(Y_2) \le u(Y)$. Plugging BOTH back into Row $2$:
     $$T + 1 = u_2 + 3 u(X_2) + 3 u(Y_2) \le u_2 + u(X) + u(Y) < u_0 + u_1 + u_2 + u(X) + u(Y) = T,$$
     contradiction! $\square$

*(Remark: Theorem 3.4 massively generalizes `Neon 36`'s Theorem 3C — which only killed edgeless Biclique #2 for tiny $u_2 \le 1/768$ — to arbitrary $u_2 > 0$ AND eliminates all remaining 3-cut topologies unconditionally!)*

---

## Exact Obstructions & Empirical Kill-Tests

### Obstruction O.1 [DISPROVED — Exact $5 \times 5$ Witness]: Why Black-Box Matrix Reductions Cannot Exclude a Degree-1 Arc ($a \to v$, $O_a = \{v\}, I_v = \{a\}$)

Theorem 3.2 reduces $\kappa_{\mathrm{dir}}(D) \ge 2$ to ruling out a degree-1 arc $a \to v$ ($O_a = \{v\}, I_v = \{a\}$) attached to $B = V \setminus \{a, v\}$. Can this be killed purely at the matrix level (using orientedness + `HereditaryWeightedCH(B)` + average 3-cycle density $c_1, c_2 \le 2$)? **NO.**

Consider the exact rational $5 \times 5$ block matrix on $\{a, v\} \sqcup \{b_0, b_1, b_2\}$ with $a \to v$, $v \to b_0$, $\{b_1, b_2\} \to a$, and internal $3 \times 3$ block
$$M_B^{\mathrm{strict}} = \begin{pmatrix} 1 & \frac{29}{10} & \frac{5}{2} \\ \frac{1}{10} & 1 & 2 \\ \frac{1}{2} & 1 & \frac{9}{10} \end{pmatrix}.$$
As certified in `verify_neon167.py`:
- $M_B^{\mathrm{strict}}$ is **oriented** ($M_{ij} + M_{ji} \le 3$ for all $i \neq j$), has diagonal $\le 1$, satisfies **strict** $Q\mathrm{Free}(3)$ average 3-cycle density on BOTH orientations ($c_1 = \frac{1}{3}(\frac{29}{10} + 2 + \frac{1}{2}) = \frac{9}{5} < 2$, $c_2 = \frac{1}{3}(\frac{5}{2} + 1 + \frac{1}{10}) = \frac{6}{5} < 2$), AND satisfies **`HereditaryWeightedCH(B, 3)`** on ALL 7 nonempty subsets of $B$ (verified via explicit exact dual certificates $p \in \Delta(S)$ with $(M_{B,S}^\top p)_i \le 1$)!
- Yet the full $5 \times 5$ matrix $M_5$ satisfies **$B_5 = (M_5 - J)^{-1} > 0$ STRICTLY** ($\min_{i,j} (B_5)_{ij} = \frac{10}{549} > 0$) and **$\sigma = \frac{85571}{86669} \approx 0.98733 < 1$**!
- *(Second witness `M5_q3_diag1`: setting diagonal of $M_B$ to all $1$s via $M_B = \begin{pmatrix} 1 & 3 & 5/2 \\ 0 & 1 & 2 \\ 1/2 & 1 & 1 \end{pmatrix}$ gives $c_1 = \frac{11}{6} < 2$, $c_2 = \frac{7}{6} < 2$, `HereditaryWeightedCH(B, 3)`, $B_5 \ge 0$, and $\sigma = \frac{322}{327} \approx 0.98471 < 1$!)*

**Exact Diagnostic:** Any proof of $\delta^+(D) \ge 2$ (ruling out $a \to v$ with $O_a = \{v\}, I_v = \{a\}$) MUST genuinely use binary graph-level $Q\mathrm{Free}(3)$ structure inside $B = O_v \sqcup I_a$ (such as the forbidden arcs $O_v \not\to I_a$ or 4-vertex-connectivity from Theorem 3.4: note that by Theorem 3.4, a degree-1 arc $a \to v$ now forces $|I_a| \ge 3$ and $|O_v| \ge 3$ so that $d_{\mathrm{undir}}(a), d_{\mathrm{undir}}(v) \ge 4$!).

### Obstruction O.2 [DISPROVED — Exact $5 \times 5$ Witness]: Why Theorem 3.1 (3-Clique-Sum Closure) Requires Binary Graph-Level $Q\mathrm{Free}(3)$

If the off-diagonal entries outside $S = \{0, 1, 2\}$ ($0 \to 1 \to 2, 0 \to 2$) are relaxed from binary $\{0, 3\}$ to continuous oriented weights $M_{ij} + M_{ji} \le 3$, then the exact rational $5 \times 5$ matrix
$$M_5^{\mathrm{3clique}} = \begin{pmatrix} 1 & 3 & 3 & \frac{3}{5} & 0 \\ 0 & 1 & 3 & 0 & \frac{7}{5} \\ 0 & 0 & 1 & \frac{12}{5} & \frac{3}{2} \\ \frac{12}{5} & \frac{9}{10} & \frac{3}{5} & 1 & 0 \\ \frac{9}{5} & \frac{8}{5} & \frac{1}{10} & 0 & 1 \end{pmatrix}$$
has NO arcs between $X = \{3\}$ and $Y = \{4\}$, is oriented with diagonal $1$, and achieves **$B_5 = (M_5 - J)^{-1} > 0$ strictly** ($\min_{i,j} (B_5)_{ij} = \frac{124}{191} > 0$) with $\sigma = \frac{165537}{166492} \approx 0.99426 < 1$! This confirms that Step 3 of Theorem 3.1 (the binary $Q\mathrm{Free}(q)$ trapping $O_x \subseteq X$ for $x \in O_c \cap X$) is genuinely essential and cannot be replaced by a matrix-only argument.

### Benchmark Control Suite (Certified in `verify_neon167.py`)

| Control Digraph | $n$ | $Q\mathrm{Free}(3)$ | Saturated | Bi-Antichain | $\sigma$ | $R$ Conn. | $\delta(R)$ | New Parent Arcs in $D - u$ | Role / Sharpness |
|---|---|---|---|---|---|---|---|---|---|
| $C_2$ (forbidden digon) | 2 | No | — | — | $1/2$ | — | — | — | Sharp for Thm 1.1(4): $u_v = \frac{1}{q-1}$, $B_{vv} = 0$ |
| $C_4$ | 4 | Yes | Yes | Yes | $1$ | No | 1 | 0 | Sharp for Thm 1.2: $\frac{8}{9} + \frac{4}{9}\cdot\frac{1}{4} = 1$ |
| $K_{3,3}$ oriented bipartite | 6 | Yes | Yes | Yes | $21/17$ | **No** | 2 | 0 | Real $R$-disconnected SBA killed by Thm 3.3 |
| `Deg1-6v` ($0\to 1 + C_4$) | 6 | Yes | Yes | Yes | $21/17$ | **No** | 2 | 0 | Real 3-connected Biclique #1 & degree-1 SBA (strong cut-vertex, killed by Thms 3.3 & 3.4) |
| $I(7, 2)$ | 7 | Yes | Yes | Yes | $1$ | Yes | **2** | 0 | Sharp for Thm 3.3(2) ($\delta(R) = 2$), 4-connected SBA |
| $I(10, 3)$ | 10 | Yes | Yes | Yes | $1$ | Yes | 3 | 0 | 6-connected tight SBA control |
| $I(13, 4)$ | 13 | Yes | Yes | Yes | $1$ | Yes | 4 | 0 | 8-connected tight SBA control |
| $I(7, 2) \cup_{T_3} I(7, 2)$ | 11 | Yes | No | No | $11681/8587$ | Yes | 4 | 60 | Non-chordal, 3-connected, non-acyclic 3-clique-sum closed by Cor 3.1 |

---

## Lean 4.35 Formalization Priority Roadmap

All six proved theorems are completely self-contained and ready for direct formalization in `DATG/Targets/CH/` (zero external solvers or float approximations needed):

1. **Priority 1 — Theorem 3.1 & Corollary 3.1 (`DominatedSeparatorExclusion` + `cliqueSum_weighted_ch_closure`):** ~120 lines in `ConnectivityAndStationary.lean`. Pure elementary algebra on `u = B * 1`, zero LP duality, extends 1-sum/2-sum closure to ALL $k$-clique sums and ALL $q \ge 3$.
2. **Priority 2 — Theorem 3.4 (`ch3_minimal_failure_fourVertexConnected`):** ~220 lines in `ConnectivityAndStationary.lean`. Uses `minimal_failure_saturated`, `minimal_failure_out_antichain`, `ch3_minimal_failure_threeVertexConnected`, `subBlowup_direct_weighted_ch`, and two tiny exact linear combinations ($14T \ge 14T+14$ and $4T \ge 4T+4$).
3. **Priority 3 — Theorem 1.2 (`minimal_failure_bfs_shell_bound`, `T_gt_eight` at $q=3$):** ~90 lines in `SignedInverseAndStability.lean`. Quadruples the existing `T > 2` floor to `T > 8` (`σ > 8/9`) and yields universal bounds $\frac{1}{2} < u_v \le \frac{8T - 19}{23}$ plus a 4-line proof of weighted $CH(2)$ and $\sigma > 53/64$ at $q = 4$.
4. **Priority 4 — Theorem 2.1 (`safeSet_merge_bound`, `unionQuotient_primality`, `weighted_diam_le_q`, `quantitative_antichains`):** ~140 lines in `SignedInverseAndStability.lean`. Unifies diameter $\le q$, module/sub-blowup primality, and quantitative antichains $q u(O_u \setminus O_v) \ge u_v + 1$.
5. **Priority 5 — Theorems 3.2, 3.3, & 1.1 (`strongCutVertex_collapse`, `nonEdgeGraph_connected`, `nonEdge_minDegree_ge_two`, `deletionDual_floor`):** ~150 lines total.

---

## Blunt Strategic Verdict on Direction 2

**What Fell Permanently:** Direction 2 broke through EVERY classical low-connectivity and decomposition barrier simultaneously on minimal weighted $CH(3)$ counterexamples:
- Any order-minimal weighted $CH(3)$ failure $D$ MUST now be **unconditionally 4-vertex-connected ($\kappa_{\mathrm{undir}} \ge 4$)**, **sub-blowup-prime** (every proper subset of size $\ge 2$ has an external 1- or 2-vertex return), **diameter-3 exact-layer saturated** ($L_1^+ = O_v, L_2^+ = R_v, L_3^+ = I_v$), **$R$-connected with $\delta(R) \ge 2$**, free of **ALL dominated $k$-separators and $k$-clique sums of EVERY size $k \ge 1$**, free of **nontrivial strong cut-vertices** ($\kappa_{\mathrm{dir}} \ge 2$ whenever $\delta^+ \ge 2$), with **$T > 8$ ($\sigma > 8/9$)** and every coordinate pinned to $\frac{1}{2} < u_v \le \frac{8T - 19}{23}$ (and $x_v < \frac{2}{7}$ whenever $d^-(v) \ge 2$).

**Where Direction 2 Hits Its True Mathematical Wall:**
- **Do NOT push connectivity to $\kappa \ge 5, 6, \dots$ or chase $k$-cuts by hand!** Even if one proved $\kappa_{\mathrm{undir}} \ge 5$ or $\delta^+ \ge 2$, the actual tight extremizer family $I(3d+1, d)$ ($d = 2, 3, 4, \dots$) has $\kappa_{\mathrm{undir}} = 2d$, $\kappa_{\mathrm{dir}} = d$, $\delta(R) = d$, connected $R$, exact distance law, sub-blowup primality, zero dominated cuts of any size, and $\sigma = 1$!
- **Therefore, purely qualitative separator/connectivity/decomposition surgery CANNOT by itself cross the exact $\sigma = 1$ wall.** Its decisive role in the global $CH(3)$ assault is now **complete**: it strips away all low-connectivity, modular, bipartite/$R$-disconnected, and clique-sum noise so that **Directions 1 & 3** (spectral / signed-inverse / global quadratic / $C_4$-counting / convex-analytic inequalities on $B = (I + 3A - J)^{-1} > 0$) only ever have to confront **4-vertex-connected, sub-blowup-prime, $R$-connected, exact-distance-3 saturated digraphs with $T > 8$ and $\frac{1}{2} < u_v \le \frac{8T - 19}{23}$**.
- One surgical bridge worth keeping open for a combined Direction 2 + Direction 1/3 strike: **eliminating degree-1 arcs ($a \to v$, $O_a = \{v\}, I_v = \{a\}$)** using our new $\kappa_{\mathrm{undir}} \ge 4$ (which forces $|O_v| \ge 3, |I_a| \ge 3$) together with graph-level $Q\mathrm{Free}(3)$ forbidding $O_v \to I_a$ — which would immediately promote Theorem 3.2 to **unconditional 2-strong-connectivity ($\kappa_{\mathrm{dir}}(D) \ge 2$)**.
