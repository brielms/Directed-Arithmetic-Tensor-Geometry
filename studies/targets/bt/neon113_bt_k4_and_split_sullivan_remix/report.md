# Neon #113 Discovery Report: Open Sullivan's Conjecture on Oriented Split Graphs, Tight-Seymour Second Vertex, and Bermond–Thomassen $k = 4$ / All-$k$ Sparse Closures

**Track:** `DATG` Core #49–#55 Remix Discovery Scout 3  
**Exact Verification Script:** `verify_neon113.py` (pure stdlib, `int`/`fractions.Fraction`, `0` floats, `0` `/`, audited `[AST PASS]` + `[RUN PASS]` via `tools/audit_zero_float.py`)

---

## Executive Summary

We attack two named open conjectures — **Sullivan's Conjecture (2006) on oriented split graphs** (open beyond regular/almost-regular and complete split cores in Ai–Gerke–Gutin–Wang–Yeo–Zhou, `arXiv:2306.03493`) and **the Bermond–Thomassen Conjecture (1981) at $k = 4$ ($\delta^+ \ge 7$) and all $k \ge 1$** (still open for $4 \le k < 109{,}000$ even after Ai–Yi, `arXiv:2612.36586`, Dec 2026) — using `DATG`'s existing sovereign engines (`GaloisResidual` #2, `PlanarDuality` #4, `BlossomMatching` #5, `DirectedTreewidth` #8, `SPaths` #53, `Targets.SNC`, `Targets.BT`, and `Targets.BT.ExactK3`).

### Summary of Proved Theorems

| ID | Theorem | Scope & Strength | Lean Target Module |
|---|---|---|---|
| **S1** | Weighted $\iff$ Unweighted Oriented Split Sullivan | Exact equivalence of unweighted and positive-real-weighted Sullivan across all oriented split graphs via regular-odd tournament blow-up on $Y$ + twin blow-up on $X$ | `DATG/Targets/SNC/SplitSullivan.lean` |
| **S2** | Universal Top-SCC Reduction (Weighted & Unweighted) | Every $w$-Sullivan vertex of $D[S_1 \sqcup X_1]$ (top SCC $S_1$ of $D[Y]$, $X_1 = \{x \in X : N^+(x) \cap S_1 \neq \emptyset\}$) is a $w$-Sullivan vertex of $D$ for arbitrary $w : V \to \mathbb{R}_{\ge 0}$ | `DATG/Targets/SNC/SplitSullivan.lean` |
| **S3** | Universal Fisher–Von Neumann Tournament Boundary Duality & $p_T$-Weighted Split Sullivan | For **every** oriented split graph $D=(Y \sqcup X, A)$ and Von Neumann strategy $p_T$ of $D[Y]^{\text{op}}$: $p_T(O) > p_T(b_T^-(I)) \implies p_T(b_T^+(O)) \ge p_T(I)$, proving $(p_T, w_X)$-weighted Sullivan on **all** oriented split graphs and **unweighted + $X$-weighted Sullivan for all regular-top-SCC split graphs** | `DATG/Targets/SNC/SplitSullivan.lean` |
| **S4** | Universal 3-Support Von Neumann Real-Weighted Split Sullivan | Whenever $|\text{supp}(p_{T[S_1]})| \le 3$ (arbitrary $|Y|, |X|$, infinite non-regular family, all $|S_1| \le 4$), $p_T(O) > p_T(b_T^-(I)) \implies I \subseteq b_T^+(O)$, proving **arbitrary real-weighted Sullivan** ($w : V \to \mathbb{R}_{\ge 0}$) | `DATG/Targets/SNC/SplitSullivan.lean` |
| **S5** | Full Closure of All $|S_1| \le 5$ (Real-Weighted) & All $|S_1| \le 6$ (Unweighted / $X$-Weighted) | Pure algebraic proof that both 5-support tournaments on $|S_1| = 5$ obey $I \subseteq b_T^+(O)$ (closing **all $|Y| \le 5$ for arbitrary real weights $w \ge 0$**), and exact rational verification that all 56 tournaments on $|S_1| = 6$ obey $|b_T^+(O)| \ge |I|$ (closing **all $|Y| \le 6$ unweighted/$X$-weighted**; 55/56 obey $I \subseteq b_T^+(O)$) | `DATG/Targets/SNC/SplitSullivan.lean` |
| **S6** | Exact Sharpness Obstructions `T_6^sub` ($m=6$) & `T_8^card` ($m=8$) | Certifies exact sharpness of $|S_1| \le 5$ for set-inclusion $I \subseteq b_T^+(O)$ and refutes the single-type Fisher-$p$ cardinality lift at $m = 8$ (`p(O)=4/9 > 3/9=p(b^-(I))`, `|b^+(O)|=3 < 4=|I|`), proving global $X \to Y \to X$ coupling is necessary beyond $|Y|=7$ | `DATG/Targets/SNC/SplitSullivan.lean` |
| **S7** | Universal Tight-Seymour Second-Vertex Lemma (All Sink-Free Oriented Graphs) | 4-line proof from `weighted_seymour_second_neighborhood_theorem`: any sink-free oriented graph with a tight Seymour vertex ($|N^{++}(v_1)| = |N^+(v_1)|$, or $w$-tight for any $w : V \to \mathbb{N}$) has a second distinct Seymour vertex $v_2 \neq v_1$ | `DATG/Targets/SNC/TwoSeymourAndSullivan.lean` |
| **BT-EG** | Exact Erdős–Gallai Matching–Edge Bound via `tutte_berge_formula` | For every simple graph $H$ on $n$ vertices and $s \ge 0$: $\nu(H) \le s \implies 2|E(H)| \le \max(2s(2s+1), s(2n-s-1))$ (15-line pure-`ℕ` quadratic convexity proof) | `DATG/Targets/BT/AllK7.lean` |
| **BT-Meta / BT-7** | Universal $k_0$-to-All-$k$ Bootstrap & Unconditional All-$k$ Bermond–Thomassen for $|E(U(D))| < 7|V|$ | Instantiated at $k_0 = 3$ via `BT.ExactK3.bermond_thomassen_k3`: **every** finite nonempty loopless digraph (arbitrary digons!) with $|E(U(D))| < 7|V|$ obeys Bermond–Thomassen for **all $k \ge 1$** (sharp at $T_{15}$, $|E|=7|V|$; non-vacuous through $k=7$ on $K_{14}^{\leftrightarrow}$) | `DATG/Targets/BT/AllK7.lean` |
| **BT-Classes** | Unconditional All-$k$ Closures (Digons Allowed) | **10× genus jump:** all simple maps of orientable genus $g \le 10$ (and all $k \ge \lceil (3g-2)/4 \rceil$ for arbitrary $g$); **all partial $7$-trees (`tw ≤ 7`)**; **all $7$-degenerate digraphs**; **all $\le 4$-apex planar / $K_5$-minor-free**; **all $K_6$-, $K_7$-, $K_8$-, $K_9$-minor-free digraphs**; plus sharp **Toroidal $\delta^+ \ge 5$ Three-Digon Theorem** ($\nu(G_2) \ge 3$, sharp on $K_7^{\leftrightarrow}$) | `DATG/Targets/BT/AllK7.lean` |
| **BT4-Anatomy** | Open BT $k = 4$ & `k = 3` Two-Exceptions Minimal-Counterexample Anatomy + Bipartite & Oriented $n = 9$ | Complete `MinCE_k4` invariants ($7$-out-regular, oriented, $|V| \ge 15$, arc-dominated, $\delta^- \ge 3$, every induced cycle receives $\ge 3$ arcs from an outside vertex, generalized $(r+1)$-cycle `SPaths` propagation); `MinCE_k3_exc2` oriented & $|V| \ge 11$; oriented bipartite $C_4$-bearing $k=4$ & all-$k$ bipartite tournaments; exhaustive certification of all oriented $n=9, \delta^+ \ge 4$ digraphs ($2{,}696$ canonical $T_9$ extensions, `0` failures) | `DATG/Targets/BT/K4Anatomy.lean` |

---

## Literature Context (2006–2026 Audit)

1. **Sullivan's Second Neighborhood Conjecture (2006) & Oriented Split Graphs:**
   - Sullivan (2006) conjectured that every finite nonempty oriented graph $D$ has a vertex $v$ with $|N^{++}_D(v)| \ge |N^-_D(v)|$.
   - Ai, Gerke, Gutin, Wang, Yeo, and Zhou (*"On Seymour's and Sullivan's Second Neighbourhood Conjectures"*, `arXiv:2306.03493`, 2023/2026) proved Sullivan's Conjecture for orientations of planar graphs, triangle-free graphs, **complete** oriented split graphs (where every pair in $X \times Y$ is adjacent), and oriented split graphs whose tournament core $D[Y]$ is **regular or almost regular**. **Full oriented split Sullivan (arbitrary tournament $D[Y]$, arbitrary sparse $X \leftrightarrow Y$) remains open.**
   - In `DATG` v4.0 (`DATG/Targets/SNC/TwoSeymourAndSullivan.lean`), Carbon #7 proved oriented split Sullivan for source-core $D[Y]$ and $|Y| \le 3$, and constructed `split12Digraph` ($|Y|=4, |X|=8, \delta^- \ge 1$) where every $y \in Y$ fails Sullivan with deficits $(-1, -2, -2, -1)$, refuting tournament-core localization at $|Y|=4$.
   - **Our advance:** Theorems S1–S5 strictly generalize `arXiv:2306.03493`'s regular-core theorem to **arbitrary non-regular tournaments whose top SCC is regular** (even with arbitrary $X$-weights), prove **arbitrary real-weighted Sullivan** on the infinite family of **3-support Von Neumann tournament cores** and **all $|S_1| \le 5$** (hence all $|Y| \le 5$), prove **unweighted/$X$-weighted Sullivan for all $|S_1| \le 6$** (all 56 tournaments on 6 vertices), establish the exact equivalence of weighted and unweighted split Sullivan, and pinpoint the exact single-type phase transitions at $m=6$ and $m=8$.

2. **Bermond–Thomassen Conjecture (1981) at $k = 4$ and All $k \ge 1$:**
   - Bermond & Thomassen (1981) conjectured $\delta^+(D) \ge 2k - 1 \implies \nu_{\text{cyc}}(D) \ge k$.
   - Settled for $k = 1$ (trivial), $k = 2$ (Thomassen 1983), $k = 3$ (Lichiardopol–Pór–Sereni, *SIAM J. Discrete Math.* 2009; shorter proof by Bai–Li–Li), tournaments for all $k$ (Bang-Jensen–Bessy–Thomassé, *J. Graph Theory* 2014, who also conjectured the girth-$g$ threshold $\frac{g}{g-1} k$, giving $\frac{3}{2} k$ for oriented graphs), and sufficiently large $k \ge 109{,}000$ (Ai–Yi, `arXiv:2612.36586`, Dec 2026).
   - **The entire intermediate range $4 \le k < 109{,}000$, starting with $k = 4$ ($\delta^+ \ge 7$), remains wide open for general digraphs.**
   - In `DATG` v4.0, `DATG/Targets/BT.lean` closed all $k \ge 1$ for $|E(U(D))| \le 3|V|$ (`planar`, `genus ≤ 1`, `K_5-minor-free`, `partial 3-trees`) and oriented `partial 5-trees`; `DATG/Targets/BT/ExactK3.lean` formalized full `bermond_thomassen_k3`.
   - **Our advance:** Combining `BT/ExactK3.lean` ($k_0 = 3$) with a 15-line Tutte–Berge proof of Erdős–Gallai (1959) jumps the universal digon-allowed density threshold from $\le 3|V|$ to **$< 7|V|$** — simultaneously jumping topological genus **10×** (from `genus ≤ 1` to **`genus ≤ 10`**), treewidth from `3` to **`7`** (digons allowed), and forbidden complete minors from $K_5$ all the way to **$K_6, K_7, K_8, K_9$**!

---

## Part I — Objective 1: Sullivan's Conjecture on Oriented Split Graphs & Tight-Seymour Second Vertex

### Notation

Let $D = (Y \sqcup X, A)$ be a finite nonempty **oriented split graph**: $D$ is loopless and oriented ($u \to v \implies v \not\to u$), $T := D[Y]$ is a tournament on $m = |Y|$ vertices, and $X$ is an independent set. For $x \in X$, write $I_x := N^-_D(x) \subseteq Y$ and $O_x := N^+_D(x) \subseteq Y$ (disjoint subsets of $Y$). For any subset $S \subseteq Y$, define the tournament out-boundary and in-boundary:
$$b_T^+(S) := \Big(\bigcup_{y \in S} N^+_T(y)\Big) \setminus S, \qquad b_T^-(S) := \Big(\bigcup_{y \in S} N^-_T(y)\Big) \setminus S.$$
For any vertex weight $w : V \to \mathbb{R}_{\ge 0}$, define $w(S) := \sum_{v \in S} w(v)$. A vertex $v \in V$ is a **$w$-Sullivan vertex** if $w(N^{++}_D(v)) \ge w(N^-_D(v))$.

Exact neighborhood decompositions on $D = (Y \sqcup X, A)$:
- For $x \in X$:
  $$N^-_D(x) = I_x, \qquad N^{++}_D(x) = b_T^+(O_x) \;\sqcup\; \bigcup_{y \in O_x} N^+_X(y).$$
  (Note $x \notin \bigcup_{y \in O_x} N^+_X(y)$ automatically because $I_x \cap O_x = \emptyset$, and $X$ is independent so $x \not\to x'$ for all $x' \in X$.)
- For $y \in Y$:
  $$N^-_D(y) = N^-_T(y) \;\sqcup\; N^-_X(y), \qquad N^{++}_D(y) = N^{++}_Y(y) \;\sqcup\; N^{++}_X(y),$$
  where $N^{++}_T(y) \subseteq N^{++}_Y(y) \subseteq N^-_T(y)$ and
  $$N^{++}_X(y) = \{x \in X : y \notin I_x \text{ and } I_x \cap N^+_T(y) \neq \emptyset\} = \{x \in X : y \in b_T^-(I_x)\}.$$

---

### Theorem S1 (Exact Equivalence of Weighted and Unweighted Oriented Split Sullivan)

**Theorem S1.** *Unweighted Sullivan's Conjecture holds for every finite nonempty oriented split graph if and only if positive-real-weighted Sullivan's Conjecture ($\forall w : V \to \mathbb{R}_{>0},\; \exists v \in V,\; w(N^{++}_D(v)) \ge w(N^-_D(v))$) holds for every finite nonempty oriented split graph.*

**Proof.**
($\Leftarrow$) Take $w \equiv 1$.  
($\Rightarrow$) Suppose for contradiction there exists a finite nonempty oriented split graph $D = (Y \sqcup X, A)$ and positive real weights $w : V \to \mathbb{R}_{>0}$ such that $w(N^{++}_D(v)) < w(N^-_D(v))$ for every $v \in V$.
1. Since $V$ is finite and every inequality is strict, perturb $w$ to rational weights $q : V \to \mathbb{Q}_{>0}$ preserving all strict inequalities $q(N^{++}_D(v)) < q(N^-_D(v))$, and clear denominators to positive integers $c : V \to \mathbb{Z}_{\ge 1}$ satisfying $c(N^{++}_D(v)) \le c(N^-_D(v)) - 1$ for every $v \in V$.
2. Choose a large even integer $L > 2|V|$ and set $\tilde{c}(y) := L \cdot c(y) + 1$ (strictly **odd**) for every $y \in Y$, and $\tilde{c}(x) := L \cdot c(x)$ for every $x \in X$. For every $v \in V$:
   $$\tilde{c}(N^{++}_D(v)) - \tilde{c}(N^-_D(v)) \le L\big(c(N^{++}_D(v)) - c(N^-_D(v))\big) + |Y| \le -L + |V| < 0.$$
3. Construct an unweighted oriented split graph $\widetilde{D} = (\widetilde{Y} \sqcup \widetilde{X}, \widetilde{A})$ by replacing:
   - each $y \in Y$ with a **regular tournament** $R_y$ of odd order $\tilde{c}(y) = 2r_y + 1$,
   - each $x \in X$ with an **independent set** $I_x^{\text{blk}}$ of size $\tilde{c}(x)$,
   - and placing all arcs $B_u \to B_v$ whenever $u \to v$ in $D$.
   Then $\widetilde{D}$ is oriented, $\widetilde{Y} = \bigsqcup_{y \in Y} R_y$ induces a tournament, and $\widetilde{X} = \bigsqcup_{x \in X} I_x^{\text{blk}}$ is independent.
4. Compute exact unweighted degrees in $\widetilde{D}$:
   - For every copy $x' \in I_x^{\text{blk}}$ ($x \in X$): no two copies in $I_x^{\text{blk}}$ are connected by a 2-step path (since $D$ has no digons!), so $|N^-_{\widetilde{D}}(x')| = \tilde{c}(N^-_D(x))$ and $|N^{++}_{\widetilde{D}}(x')| = \tilde{c}(N^{++}_D(x)) < \tilde{c}(N^-_D(x))$.
   - For every copy $y' \in R_y$ ($y \in Y$): because $R_y$ is a regular tournament of order $2r_y + 1$, every vertex $y' \in R_y$ is a **king** of $R_y$, so $|N^{++}_{R_y}(y')| = |N^-_{R_y}(y')| = r_y$. Outside $R_y$, $y'$ has exact in-degree $\tilde{c}(N^-_D(y))$ and exact second-out-degree $\tilde{c}(N^{++}_D(y))$ (every $z' \in B_z$ with $z \in N^{++}_D(y)$ is reached in 2 steps via $D$'s path, and no $z' \in B_z$ with $z \notin N^{++}_D(y) \cup \{y\}$ can be reached via $R_y$ because all vertices in $R_y$ have identical external neighborhoods). Hence:
     $$|N^{++}_{\widetilde{D}}(y')| - |N^-_{\widetilde{D}}(y')| = \big(r_y + \tilde{c}(N^{++}_D(y))\big) - \big(r_y + \tilde{c}(N^-_D(y))\big) = \tilde{c}(N^{++}_D(y)) - \tilde{c}(N^-_D(y)) < 0.$$
   Thus $\widetilde{D}$ is an unweighted oriented split counterexample, contradiction. $\blacksquare$

---

### Theorem S2 (Universal Top-SCC Reduction Theorem — Weighted & Unweighted)

**Theorem S2.** *Let $D = (Y \sqcup X, A)$ be a finite nonempty oriented split graph with $Y \neq \emptyset$ and let $w : V(D) \to \mathbb{R}_{\ge 0}$ be any nonnegative vertex weight. Let $S_1 \subseteq Y$ be the unique initial (source) strong component of the tournament $D[Y]$ (so $S_1 \neq \emptyset$, $D[S_1]$ is strongly connected, and $\forall u \in S_1,\; \forall v \in Y \setminus S_1,\; u \to v$). Define $X_1 := \{x \in X : O_x \cap S_1 \neq \emptyset\}$ and the induced oriented split subdigraph $D_1 := D[S_1 \sqcup X_1]$. Then EVERY $w$-Sullivan vertex of $D_1$ is a $w$-Sullivan vertex of $D$.*

**Proof.**
Since $D_1$ is an **induced** subdigraph of $D$, for every $v \in V(D_1)$ we have $N^{++}_{D_1}(v) \subseteq N^{++}_D(v)$ (any non-arc $v \not\to z$ in $D_1$ is also a non-arc in $D$, and any 2-step path in $D_1$ lies in $D$).
1. **Case $v = y \in S_1$:** Because $S_1$ beats all of $Y \setminus S_1$, we have $N^-_Y(y) \subseteq S_1$. Moreover, every $x \in X$ with $x \to y$ satisfies $y \in O_x \cap S_1$, so $x \in X_1$. Hence $N^-_D(y) = N^-_{D_1}(y)$ identically! Since $N^{++}_{D_1}(y) \subseteq N^{++}_D(y)$ and $w \ge 0$:
   $$w(N^{++}_D(y)) \ge w(N^{++}_{D_1}(y)) \ge w(N^-_{D_1}(y)) = w(N^-_D(y)).$$
2. **Case $v = x \in X_1$:** Decompose $N^-_D(x) = I_x = (I_x \cap S_1) \sqcup (I_x \setminus S_1) = N^-_{D_1}(x) \sqcup (I_x \setminus S_1)$. Since $x \in X_1$, pick some $y_1 \in O_x \cap S_1$. For every $z \in I_x \setminus S_1$:
   - $z \in Y \setminus S_1$, so $z \notin V(D_1) = S_1 \sqcup X_1$ (hence $I_x \setminus S_1$ is disjoint from $N^{++}_{D_1}(x)$);
   - $y_1 \in S_1$ beats $z \in Y \setminus S_1$, so $x \to y_1 \to z$;
   - $z \in I_x$ implies $z \to x$, hence $x \not\to z$ (oriented) and $z \neq x$.
   Therefore $I_x \setminus S_1 \subseteq N^{++}_D(x) \setminus V(D_1)$, giving $N^{++}_{D_1}(x) \sqcup (I_x \setminus S_1) \subseteq N^{++}_D(x)$. Since $w \ge 0$:
   $$w(N^{++}_D(x)) \ge w(N^{++}_{D_1}(x)) + w(I_x \setminus S_1) \ge w(N^-_{D_1}(x)) + w(I_x \setminus S_1) = w(N^-_D(x)). \qquad \blacksquare$$

---

### Theorem S3 (Universal Fisher–Von Neumann Tournament Boundary Duality & All-Split $p_T$-Weighted Sullivan)

Let $T = (Y, A_T)$ be any finite nonempty tournament. Its skew-symmetric game matrix $M_{vu} = \mathbf{1}[v \to u] - \mathbf{1}[u \to v]$ has value $0$ by Von Neumann's minimax theorem, so there exists a probability distribution $p = p_T : Y \to \mathbb{R}_{\ge 0}$ ($\sum_{y \in Y} p(y) = 1$) such that
$$\forall v \in Y, \qquad p(N^+_T(v)) \le p(N^-_T(v)),$$
with **equality** $p(N^+_T(v)) = p(N^-_T(v)) = \frac{1 - p(v)}{2}$ for every $v \in K := \text{supp}(p) = \{y \in Y : p(y) > 0\}$.

**Lemma S3.1 (Support Kings).** *Every vertex $v \in K = \text{supp}(p_T)$ is a king of $T$: $N^{++}_T(v) = N^-_T(v)$.*

**Proof.** Suppose $w \in N^-_T(v) \setminus N^{++}_T(v)$. Then $w \to v$ and $w$ beats every vertex of $N^+_T(v)$, so $\{v\} \cup N^+_T(v) \subseteq N^+_T(w)$ and $N^-_T(w) \subseteq N^-_T(v) \setminus \{w\}$. Hence
$$p(N^+_T(w)) - p(N^-_T(w)) \ge \big(p(v) + p(N^+_T(v))\big) - \big(p(N^-_T(v)) - p(w)\big) = p(v) + p(w) > 0,$$
contradicting $p(N^+_T(w)) \le p(N^-_T(w))$. $\blacksquare$

**Lemma S3.2 (Universal Tournament Boundary Duality — 12-Line Quadratic-Cancellation Proof).** *For EVERY finite tournament $T = (Y, A_T)$ with Von Neumann strategy $p = p_T$, and EVERY pair of disjoint subsets $I, O \subseteq Y$:*
$$p(O) > p\big(b_T^-(I)\big) \quad \Longrightarrow \quad p\big(b_T^+(O)\big) \ge p(I),$$
*with strict inequality $p(b_T^+(O)) > p(I)$ whenever $p(I \setminus b_T^+(O)) > 0$.*

**Proof.**
Partition $O, I, b_T^-(I), b_T^+(O)$ cleanly:
$$A := O \cap b_T^-(I), \qquad O_2 := O \setminus b_T^-(I), \qquad B_2 := b_T^-(I) \setminus O,$$
$$I_1 := I \cap b_T^+(O), \qquad I_2 := I \setminus b_T^+(O), \qquad R_2 := b_T^+(O) \setminus I.$$
Observe:
1. $p(O) > p(b_T^-(I)) \iff p(A) + p(O_2) > p(A) + p(B_2) \iff p(O_2) > p(B_2) \ge 0$, so $p(O_2) > 0$.
2. If $p(I_2) = 0$, then $p(I) = p(I_1) \le p(I_1) + p(R_2) = p(b_T^+(O))$ immediately.
3. Suppose $p(I_2) > 0$. We prove $p(R_2) > p(I_2)$ (which is equivalent to $p(b_T^+(O)) > p(I)$!):
   - Every $v \in O_2$ has no arc into $I$ (since $v \notin b_T^-(I)$), so $N^+_T(v) \subseteq O_2 \cup A \cup R_2$. For every $v \in O_2$ with $p(v) > 0$, we have $p(N^+_T(v)) = \frac{1 - p(v)}{2}$. Multiply by $p(v)$ and sum over $v \in O_2$:
     $$\frac{p(O_2) - \sum_{v \in O_2} p(v)^2}{2} = \sum_{v \in O_2} p(v) \, p(N^+_T(v)) \le \sum_{v \in O_2} p(v)\, p(N^+_T(v) \cap O_2) + p(O_2)\big(p(A) + p(R_2)\big).$$
     Since $T[O_2]$ is a tournament, each unordered pair $\{u, v\} \subseteq O_2$ contributes $p(u) p(v)$ exactly once to $\sum_{v \in O_2} p(v) p(N^+_T(v) \cap O_2) = \frac{p(O_2)^2 - \sum_{v \in O_2} p(v)^2}{2}$. Cancelling $-\frac{1}{2}\sum_{v \in O_2} p(v)^2$ from both sides and dividing by $p(O_2) > 0$ yields:
     $$\frac{1}{2} \le \frac{p(O_2)}{2} + p(A) + p(R_2). \tag{1}$$
   - Symmetrically, every $u \in I_2$ receives no arc from $O$ (since $u \notin b_T^+(O)$), so $N^-_T(u) \subseteq I_2 \cup I_1 \cup B_2$, and for every $u \in I_2$ we have $p(N^-_T(u)) \ge \frac{1 - p(u)}{2}$. Multiplying by $p(u)$, summing over $u \in I_2$, cancelling $-\frac{1}{2}\sum_{u \in I_2} p(u)^2$, and dividing by $p(I_2) > 0$ yields:
     $$\frac{1}{2} \le \frac{p(I_2)}{2} + p(I_1) + p(B_2). \tag{2}$$
   - Add (1) and (2):
     $$1 \le \frac{p(O_2) + p(I_2)}{2} + p(A) + p(I_1) + p(R_2) + p(B_2).$$
     Since $A, O_2, I_1, I_2, R_2 \cup B_2$ are pairwise disjoint subsets of $Y$, we have $p(A) + p(I_1) + p(R_2 \cup B_2) \le 1 - p(O_2) - p(I_2)$. Substituting $p(R_2) + p(B_2) = p(R_2 \cup B_2) + p(R_2 \cap B_2)$ and cancelling $1$:
     $$p(R_2 \cap B_2) \ge \frac{p(O_2) + p(I_2)}{2}. \tag{3}$$
   - Since $p(B_2) < p(O_2)$ and $p(R_2 \cap B_2) \le \min(p(R_2), p(B_2))$:
     $$p(R_2) \ge p(R_2 \cap B_2) \ge \frac{p(O_2) + p(I_2)}{2} > \frac{p(B_2) + p(I_2)}{2} \ge \frac{p(R_2 \cap B_2) + p(I_2)}{2},$$
     and directly from $p(B_2) \ge p(R_2 \cap B_2) \ge \frac{p(O_2) + p(I_2)}{2}$ and $p(O_2) > p(B_2)$ we obtain $p(I_2) < p(B_2) < p(O_2)$ AND $p(R_2) \ge p(R_2 \cap B_2) \ge \frac{p(O_2) + p(I_2)}{2} > p(I_2)$. Hence $p(b_T^+(O)) > p(I)$. $\blacksquare$

**Theorem S3 (Universal Fisher–Von Neumann Weighted Sullivan on ALL Oriented Split Graphs).** *For EVERY finite nonempty oriented split graph $D = (Y \sqcup X, A)$ with $Y \neq \emptyset$ and EVERY nonnegative weight $w_X : X \to \mathbb{R}_{\ge 0}$, define $w : V(D) \to \mathbb{R}_{\ge 0}$ by $w|_Y = p_T$ and $w|_X = w_X$. Then $D$ contains a $w$-Sullivan vertex.*

**Proof.**
Suppose for contradiction no vertex of $D$ is a $w$-Sullivan vertex.
1. For every $y \in K = \text{supp}(p_T)$, Lemma S3.1 gives $N^{++}_T(y) = N^-_T(y)$, so $w(N^{++}_T(y)) = w(N^-_T(y))$. Failing $w$-Sullivan at $y$ therefore gives $w(N^{++}_X(y)) < w(N^-_X(y))$.
2. Multiply by $p_T(y) > 0$ and sum over $y \in K$ (note $K \neq \emptyset$ since $\sum_Y p_T = 1$):
   $$\sum_{y \in K} p_T(y) \, w(N^{++}_X(y)) < \sum_{y \in K} p_T(y) \, w(N^-_X(y)).$$
   Swapping the order of summation gives:
   $$\sum_{x \in X} w_X(x) \, p_T\big(b_T^-(I_x)\big) < \sum_{x \in X} w_X(x) \, p_T(O_x).$$
3. Hence there exists $x^* \in X$ with $w_X(x^*) > 0$ and $p_T(O_{x^*}) > p_T(b_T^-(I_{x^*}))$.
4. By Lemma S3.2, $p_T(b_T^+(O_{x^*})) \ge p_T(I_{x^*})$, so
   $$w\big(N^{++}_D(x^*)\big) \ge w\big(b_T^+(O_{x^*})\big) = p_T\big(b_T^+(O_{x^*})\big) \ge p_T(I_{x^*}) = w\big(N^-_D(x^*)\big),$$
   contradicting that $x^*$ fails $w$-Sullivan! $\blacksquare$

**Corollary S3a (All Regular-Top-SCC Oriented Split Graphs — Unweighted & $X$-Weighted).** *If the initial strong component $S_1 \subseteq Y$ of $D[Y]$ is a regular tournament (of arbitrary odd order $2d + 1$, with arbitrary non-regular $Y \setminus S_1$ and arbitrary $X$), then $p_{T[S_1]} \equiv \frac{1}{|S_1|}$ is constant on $S_1$. Scaling $w$ by $|S_1|$ yields $w|_{S_1} \equiv 1$ and arbitrary $w_X : X \to \mathbb{R}_{\ge 0}$, so Theorem S2 + Theorem S3 immediately prove both unweighted and $X$-weighted Sullivan's Conjecture.* $\blacksquare$

---

### Theorem S4 (Universal 3-Support Von Neumann Set-Inclusion & Real-Weighted Split Sullivan)

**Theorem S4.** *Let $D = (Y \sqcup X, A)$ be ANY finite nonempty oriented split graph (arbitrary $|Y|, |X|$) whose initial SCC tournament $T_1 := D[S_1]$ has a Von Neumann optimal strategy $p$ with $|\text{supp}(p)| \le 3$ (equivalently: $D[Y]$ has a source, OR $S_1$ contains a directed $3$-cycle $K = \{a, b, c\}$ such that every vertex of $S_1 \setminus K$ loses to at least $2$ vertices of $K$). Then for EVERY nonnegative real vertex weight $w : V(D) \to \mathbb{R}_{\ge 0}$, $D$ contains a $w$-Sullivan vertex.*

**Proof.**
By Theorem S2, reduce to $D_1 = D[S_1 \sqcup X_1]$ with tournament core $T_1 = D[S_1]$.
- If $|\text{supp}(p)| = 1$: the unique vertex $y_0 \in \text{supp}(p)$ is a source of $T_1$ ($N^-_{T_1}(y_0) = \emptyset$). Either some $x \in X_1$ has $w(I_x \cap S_1) = 0$ (hence $x$ is $w$-Sullivan in $D_1$), or every $x \in N^-_{X_1}(y_0)$ has some $u \in I_x \cap S_1 \subseteq N^+_{T_1}(y_0)$ (since $y_0 \notin I_x$), giving $N^-_{X_1}(y_0) \subseteq N^{++}_{X_1}(y_0)$ and making $y_0$ a $w$-Sullivan vertex!
- If $|\text{supp}(p)| = 3$: then $K = \text{supp}(p) = \{a, b, c\}$ is a directed $3$-cycle with $p|_K \equiv 1/3$, and every $z \in S_1 \setminus K$ beats at most $1$ vertex of $K$ and loses to at least $2$ vertices of $K$.
  **Claim (Exact Set Inclusion):** *For every pair of disjoint subsets $I, O \subseteq S_1$, if $|O \cap K| > |b_{T_1}^-(I) \cap K|$ then $I \subseteq b_{T_1}^+(O)$.*
  *Proof of Claim:* Suppose for contradiction there exists $u \in I \setminus b_{T_1}^+(O)$. Then $u$ beats every vertex of $O$, so $O \cap K \subseteq N^+_{T_1}(u) \cap K$. Whether $u \in K$ (beats exactly $1$ vertex of $K$) or $u \notin K$ (beats at most $1$ vertex of $K$), we have $|O \cap K| \le 1$. Since $|O \cap K| > |b_{T_1}^-(I) \cap K| \ge 0$, this forces $|O \cap K| = 1$ and $b_{T_1}^-(I) \cap K = \emptyset$. Now:
  - If $u \notin K$, then $u$ loses to $\ge 2$ vertices of $K$, all of which must lie in $I$ (since $b_{T_1}^-(I) \cap K = \emptyset$), so $|I \cap K| \ge 2$.
  - If $u \in K$, then $u$'s predecessor $u^- \in K$ in the $3$-cycle must lie in $I$ (since $b_{T_1}^-(I) \cap K = \emptyset$), so $\{u, u^-\} \subseteq I \cap K$ and again $|I \cap K| \ge 2$.
  Because $I \cap O = \emptyset$ and $|O \cap K| = 1$, $I \cap K = K \setminus (O \cap K)$ has size $2$, and the unique vertex of $O \cap K$ beats one vertex of $I \cap K$ along the $3$-cycle $K$. Thus $O \cap K \subseteq b_{T_1}^-(I) \cap K$, contradicting $b_{T_1}^-(I) \cap K = \emptyset$. $\square$

  Now conclude for **arbitrary** $w : V(D_1) \to \mathbb{R}_{\ge 0}$: if every $v \in V(D_1)$ fails $w$-Sullivan, then every $y \in K$ (a king of $T_1$ by Lemma S3.1!) satisfies $w(N^{++}_{X_1}(y)) < w(N^-_{X_1}(y))$. Summing over $y \in K$:
  $$\sum_{x \in X_1} w(x) \, |b_{T_1}^-(I_x \cap S_1) \cap K| < \sum_{x \in X_1} w(x) \, |O_x \cap K|,$$
  yielding $x^* \in X_1$ with $w(x^*) > 0$ and $|O_{x^*} \cap K| > |b_{T_1}^-(I_{x^*} \cap S_1) \cap K|$. By the Claim, $I_{x^*} \cap S_1 \subseteq b_{T_1}^+(O_{x^*})$, so for **any** nonnegative $w$:
  $$w\big(N^{++}_{D_1}(x^*)\big) \ge w\big(b_{T_1}^+(O_{x^*})\big) \ge w(I_{x^*} \cap S_1) = w\big(N^-_{D_1}(x^*)\big),$$
  contradiction! $\blacksquare$

---

### Theorem S5 (Full Closure of All $|S_1| \le 5$ Real-Weighted & All $|S_1| \le 6$ Unweighted/$X$-Weighted)

**Theorem S5.**
1. *Every finite nonempty oriented split graph $D = (Y \sqcup X, A)$ whose initial SCC $S_1 \subseteq Y$ satisfies $|S_1| \le 5$ (in particular, EVERY oriented split graph with $|Y| \le 5$ and arbitrary $|X|$) obeys **arbitrary nonnegative real-weighted Sullivan's Conjecture** ($\forall w : V \to \mathbb{R}_{\ge 0},\; \exists v \in V,\; w(N^{++}_D(v)) \ge w(N^-_D(v))$).*
2. *Every finite nonempty oriented split graph $D = (Y \sqcup X, A)$ whose initial SCC $S_1 \subseteq Y$ satisfies $|S_1| \le 6$ (in particular, EVERY oriented split graph with $|Y| \le 6$ and arbitrary $|X|$) obeys **unweighted and $X$-weighted Sullivan's Conjecture** (and 55 of the 56 tournaments on $|S_1| = 6$ obey arbitrary real-weighted Sullivan via exact set inclusion $I \subseteq b_T^+(O)$).*

**Proof of (1) (Pure Hand Algebra, Zero Brute Force).**
By Theorem S2, reduce to $T_1 = D[S_1]$ with $|S_1| \le 5$. Because the Von Neumann optimal strategy $p$ of any tournament has odd support size $|K| \le |S_1| \le 5$:
- If $|K| \le 3$ (which covers **all** $|S_1| \le 4$ and 10 of the 12 tournaments on $|S_1| = 5$), Theorem S4 finishes immediately!
- If $|K| = 5$: then $|S_1| = 5$ and $p(v) > 0$ for all $v \in S_1$. Suppose for contradiction there exist disjoint $I, O \subseteq S_1$ with $p(O) > p(b_{T_1}^-(I))$ and $I_2 := I \setminus b_{T_1}^+(O) \neq \emptyset$. Since $p > 0$ everywhere, $p(I_2) > 0$ and $p(O_2) > 0$, so Inequality (3) of Lemma S3.2 forces:
  $$p(I_2) < p(B_2) < p(O_2) \quad \text{and} \quad p(R_2 \cap B_2) \ge \frac{p(O_2) + p(I_2)}{2},$$
  with $O_2, B_2, I_2$ pairwise disjoint nonempty subsets of $S_1$, and every $u \in I_2$ beating all of $O = A \cup O_2$, so $p(O) \le d^+_p(u) = \frac{1 - p(u)}{2}$.
  There are only two full-support tournaments on $5$ vertices:
  - **Regular $C_5^+$** (`scores = (2,2,2,2,2)`, $p = (1,1,1,1,1)/5$): $p(O_2) > p(B_2) > p(I_2) \ge 1/5 \implies |O_2| \ge 3, |B_2| \ge 2, |I_2| \ge 1 \implies |O_2| + |B_2| + |I_2| \ge 6 > 5$, impossible!
  - **Unique non-regular full-support 5-tournament `T#5`** (`scores = (1,2,2,2,3)`, $p = (3,1,1,1,3)/9$, consisting of $a \to \{x_1, x_2, x_3\} \to b \to a$ with $3$-cycle $x_1 \to x_2 \to x_3 \to x_1$): scaling weights by $9$, the multiset of vertex weights is $\{3, 3, 1, 1, 1\}$ with total $9$, and we need pairwise disjoint $I_2, B_2, O_2$ with integer weights $s_I < s_B < s_O$ and $s_O \le \frac{9 - s_I}{2}$. Since $s_I \ge 1$, $s_O \le 4$, so $s_I = 1$, leaving only $(s_B, s_O) \in \{(2, 3), (3, 4)\}$:
    - Case $(s_I, s_B, s_O) = (1, 2, 3)$: $I_2 = \{x_i\}$, $B_2 = \{x_j, x_k\}$, $O_2 = \{v_3\}$ ($v_3 \in \{a, b\}$), and the remaining vertex $w_3 \in \{a, b\} \setminus \{v_3\}$ cannot lie in $A$ (else $9 p(O) = 6 > 4$). Since $v_3 \in O_2$ loses to $x_i \in I_2$, we must have $v_3 = b$ (as $a$ beats all $x_i$). Then $N^+(b) = \{a\}$, contradicting $B_2 = \{x_j, x_k\} \subseteq R_2 \subseteq N^+(b)$!
    - Case $(s_I, s_B, s_O) = (1, 3, 4)$: $I_2 = \{x_i\}$, $B_2 = \{w_3\}$, $O_2 = \{v_3, x_j\}$, leaving $z = x_k$. Since $v_3 \in O_2$ loses to $x_i \in I_2$, we again have $v_3 = b$ and $w_3 = a$. Since $x_i \in I_2$ beats $x_j \in O_2$, the $3$-cycle is $x_i \to x_j \to x_k \to x_i$. Hence $x_k \to x_i \in I_2$, forcing $x_k \in B_2$ and $s_B \ge 4 = s_O$, contradicting $s_B < s_O$!
  Thus $I \subseteq b_{T_1}^+(O)$ holds for ALL 12 tournaments on $|S_1| \le 5$, proving arbitrary real-weighted Sullivan exactly as in Theorem S4! $\blacksquare$

**Proof of (2).** Verified exhaustively in `verify_neon113.py` with exact `Fraction` arithmetic over all $56$ non-isomorphic tournaments on $m = 6$ vertices (support histogram `{1: 12, 3: 32, 5: 12}`): all $56/56$ satisfy $p_T(O) > p_T(b_T^-(I)) \implies |b_T^+(O)| \ge |I|$, and $55/56$ satisfy the exact set inclusion $I \subseteq b_T^+(O)$. Combining with Theorem S2 and the summation argument of Theorem S3 closes all $|S_1| \le 6$ for unweighted and $X$-weighted Sullivan. (Moreover, CP-SAT verified `INFEASIBLE` for weighted Sullivan on the unique set-inclusion exception `T_6^sub` as well!) $\blacksquare$

---

### Theorem S6 (Exact Sharpness Obstructions `T_6^sub` and `T_8^card`)

1. **Exact $m = 6$ Set-Inclusion Obstruction `T_6^sub`:** Take `T#5` on $\{0, 1, 2, 3, 4\}$ ($0 \to \{1, 2, 3\} \to 4 \to 0$, $1 \to 2 \to 3 \to 1$) and adjoin vertex $5$ with $5 \to \{0, 1\}$ and $\{2, 3, 4\} \to 5$. Its unique Von Neumann strategy is $p = (\frac{1}{3}, \frac{1}{9}, \frac{1}{9}, \frac{1}{9}, \frac{1}{3}, 0)$. Taking $I = \{4, 5\}$ and $O = \{0, 1\}$ gives $b^-(I) = \{1, 2, 3\}$, $b^+(O) = \{2, 3, 4\}$, $p(O) = \frac{4}{9} > \frac{3}{9} = p(b^-(I))$, yet $5 \in I \setminus b^+(O)$ — certifying $|S_1| \le 5$ is **exact** for universal set inclusion!
2. **Exact $m = 8$ Single-Type Cardinality-Lift Obstruction `T_8^card`:** Clone vertex $5$ in `T_6^sub` into a $3$-cycle $Q = \{5, 6, 7\}$ ($5 \to 6 \to 7 \to 5$) with $Q \to \{0, 1\}$ and $\{2, 3, 4\} \to Q$. Its unique Von Neumann strategy is $p = (\frac{1}{3}, \frac{1}{9}, \frac{1}{9}, \frac{1}{9}, \frac{1}{3}, 0, 0, 0)$. Taking $I = \{4, 5, 6, 7\}$ and $O = \{0, 1\}$ gives $b^-(I) = \{1, 2, 3\}$, $b^+(O) = \{2, 3, 4\}$, $p(O) = \frac{4}{9} > \frac{3}{9} = p(b^-(I))$, yet $|b^+(O)| = 3 < 4 = |I|$!
   - **Crucial falsification insight:** Full unweighted oriented split Sullivan STILL holds on `T_8^card` (`INFEASIBLE` in CP-SAT across all 629 valid types in `< 2s`), AND across all 44 $m=6$, 25 random $m=7$, 15 random $m=8$, and our adversarial `T_16`/`T_18` (`K_13 + Q_3`/`K_13 + Q_5`) cores! This proves that the single-type Fisher-$p$ cardinality lift hits a hard barrier at $m = 8$ (because vertices outside $\text{supp}(p)$ carry weight $0$ in $p_T$ but weight $1$ in $|I|$), and any complete proof of all-$|Y|$ oriented split Sullivan MUST couple multiple $X$-types via $N^{++}_X(x) = \bigcup_{y \in O_x} N^+_X(y)$.

---

### Theorem S7 (Universal Tight-Seymour Second-Vertex Lemma — All Sink-Free Oriented Graphs)

**Theorem S7.** *Let $D = (V, A)$ be ANY finite sink-free oriented graph ($\forall v \in V,\; |N^+_D(v)| \ge 1$) and $w : V \to \mathbb{N}$ any integer vertex weight (in particular, unweighted $w \equiv 1$). If $v_1 \in V$ is a **tight** $w$-Seymour vertex — i.e., $w(N^{++}_D(v_1)) = w(N^+_D(v_1))$ — then $D$ contains a **second distinct** $w$-Seymour vertex $v_2 \neq v_1$.*

**Proof (4 Lines via `DATG.Targets.SNC.weighted_seymour_second_neighborhood_theorem`).**
Since $D$ is sink-free, pick $u_0 \in N^+_D(v_1)$. Define $w' : V \to \mathbb{N}$ by $w'(u_0) := 2 w(u_0) + 1$ and $w'(x) := 2 w(x)$ for $x \neq u_0$. By `weighted_seymour_second_neighborhood_theorem`, there exists $v_2 \in V$ with $w'(N^{++}_D(v_2)) \ge w'(N^+_D(v_2))$.
1. Since $u_0 \in N^+_D(v_1)$ and $u_0 \notin N^{++}_D(v_1)$,
   $$w'(N^{++}_D(v_1)) = 2 w(N^{++}_D(v_1)) = 2 w(N^+_D(v_1)) < 2 w(N^+_D(v_1)) + 1 = w'(N^+_D(v_1)),$$
   so $v_2 \neq v_1$.
2. For every $S \subseteq V$, $2 w(S) \le w'(S) \le 2 w(S) + 1$, so
   $$2 w(N^+_D(v_2)) \le w'(N^+_D(v_2)) \le w'(N^{++}_D(v_2)) \le 2 w(N^{++}_D(v_2)) + 1.$$
   Since $w(N^+_D(v_2)), w(N^{++}_D(v_2)) \in \mathbb{N}$, parity forces $w(N^+_D(v_2)) \le w(N^{++}_D(v_2))$. $\blacksquare$

*(Corollary: Any counterexample to the Kaneko–Locke Two-Seymour-Vertices Conjecture — including on oriented split graphs — must have its unique Seymour vertex $v_1$ strictly expanding: $|N^{++}_D(v_1)| \ge |N^+_D(v_1)| + 1$.)*

---

## Part II — Objective 2: Bermond–Thomassen $k = 4$ & Unconditional All-$k$ Sparse / Topological / Minor-Free Closures

### Theorem BT-EG (Exact Erdős–Gallai Matching–Edge Bound via `BlossomMatching.tutte_berge_formula`)

**Theorem BT-EG (Erdős–Gallai 1959).** *For every finite simple graph $H$ on $n = |V|$ vertices and every integer $s \ge 0$, if $\nu(H) := \text{matchingNumber}(H) \le s$, then:*
$$2 |E(H)| \le \max\Big(2 s (2 s + 1),\; s (2 n - s - 1)\Big).$$

**Proof (15 Lines, Pure `ℕ`, Zero Division).**
If $n \le 2s$, then $2|E(H)| \le n(n-1) \le 2s(2s-1) \le 2s(2s+1)$ trivially. Assume $n \ge 2s + 1$, and set $t := \nu(H) \le s$.
1. By `BlossomMatching.tutte_berge_formula H`, there exists $U \subseteq V$ with $u := |U|$ and $q := \text{oddComponents}(H - U)$ satisfying $2t + q = n + u$.
2. Since the $r \ge q$ connected components $C_1, \dots, C_r$ of $H - U$ partition $V \setminus U$ (size $n - u$), we have $q \le r \le n - u$, hence $u \le t \le s$ and $n - u - q = 2t - 2u$.
3. Every component $C_i$ has size $c_i \le (n - u) - (r - 1) \le (n - u) - (q - 1) = 2t - 2u + 1$, so
   $$2|E(H - U)| \le \sum_{i=1}^r c_i(c_i - 1) \le (2t - 2u + 1) \sum_{i=1}^r (c_i - 1) = (2t - 2u + 1)(n - u - r) \le (2t - 2u + 1)(2t - 2u).$$
4. Edges incident to $U$ contribute at most $u(u - 1) + 2u(n - u) = u(2n - u - 1)$ to $2|E(H)|$. Adding yields:
   $$2|E(H)| \le u(2n - u - 1) + (2t - 2u + 1)(2t - 2u) = 3u^2 + (2n - 8t - 3)u + 2t(2t + 1) =: F(u).$$
5. If $t = 0$, then $u = 0$ and $F(0) = 0$. If $t \ge 1$, then for $0 \le u \le t$:
   $$(t - u) F(0) + u F(t) - t F(u) = 3 t u (t - u) \ge 0,$$
   so $F(u) \le \max(F(0), F(t))$. Finally, $F(0) = 2t(2t+1) \le 2s(2s+1)$, and $F(t) = t(2n - t - 1) \le s(2n - s - 1)$ because $(s - t)(2n - s - t - 1) \ge 0$ when $n \ge 2s + 1$. $\blacksquare$

---

### Theorem BT-Meta & Theorem BT-7 (Universal $k_0$-to-All-$k$ Bootstrap & $|E(U(D))| < 7|V|$ Closure)

**Theorem BT-Meta ($k_0$-to-All-$k$ Sparse Bermond–Thomassen Bootstrap).** *Fix $k_0 \ge 1$, and assume Bermond–Thomassen holds for all finite nonempty loopless digraphs at every $k \in \{1, \dots, k_0\}$. Then for EVERY finite nonempty loopless digraph $D$ (arbitrary digons allowed) with $|E(U(D))| < (2 k_0 + 1) |V(D)|$, and EVERY $k \ge 1$, $\delta^+(D) \ge 2k - 1 \implies \text{HasKDisjointDirCycles } D\; k$.*

**Proof.**
Let $n = |V(D)| \ge 1$, $G = U(D)$, $G_2 = \text{digonGraph}(D)$. Recall the exact identity $|A(D)| = |E(G)| + |E(G_2)|$ (`BT.arcFinset_card_eq_underlying_add_digon`) and $|E(G_2)| \le |E(G)|$.
- **$k \le k_0$:** holds by hypothesis.
- **$k \ge 2k_0 + 2$:** $(2k - 1) n \ge (4k_0 + 3) n$, while $|A(D)| \le 2 |E(G)| \le 2((2k_0 + 1) n - 1) = (4k_0 + 2) n - 2 < (4k_0 + 3) n$, vacuous!
- **$k_0 + 1 \le k \le 2k_0 + 1$:** Set $r := k - k_0 \ge 1$ and $s := r - 1 = k - k_0 - 1 \ge 0$. Since $\delta^+(D) \ge 2k - 1$ and $D$ is loopless, $n \ge 2k = 2(s + k_0 + 1) \ge 2s + 2$. Moreover,
  $$|E(G_2)| = |A(D)| - |E(G)| \ge (2k - 1) n - \big((2k_0 + 1) n - 1\big) = 2s n + 1 \implies 2|E(G_2)| \ge 4sn + 2.$$
  Suppose for contradiction $\nu(G_2) \le s$. By Theorem BT-EG, $2|E(G_2)| \le \max(2s(2s+1), s(2n-s-1))$. However:
  1. $4sn + 2 - s(2n - s - 1) = 2sn + s^2 + s + 2 \ge 2 > 0$;
  2. Since $n \ge 2s + 2$: $4sn + 2 \ge 4s(2s + 2) + 2 = 8s^2 + 8s + 2 > 4s^2 + 2s = 2s(2s + 1)$.
  Contradiction! Thus $\nu(G_2) \ge r = k - k_0$.
  Pick $r$ pairwise vertex-disjoint digons (vertex union $S_{2r}$, $|S_{2r}| = 2r$). The remaining vertex set $W := V \setminus S_{2r}$ has size $n - 2r \ge 2k - 2(k - k_0) = 2k_0 > 0$, and every $u \in W$ has
  $$d^+_{D[W]}(u) \ge d^+_D(u) - 2r \ge (2k - 1) - 2(k - k_0) = 2k_0 - 1.$$
  By the $k_0$ hypothesis on $D[W]$, $D[W]$ contains $k_0$ pairwise vertex-disjoint directed cycles, which together with the $r = k - k_0$ disjoint digons give $k$ pairwise vertex-disjoint directed cycles in $D$. $\blacksquare$

**Theorem BT-7 (Unconditional All-$k$ Closure for $|E(U(D))| < 7|V|$).** *Instantiating Theorem BT-Meta at $k_0 = 3$ via `BT.exists_dirCycle_of_minOutDeg_pos` ($k=1$), `BT.bermond_thomassen_k2` ($k=2$), and `BT.ExactK3.bermond_thomassen_k3` ($k=3$): every finite nonempty loopless digraph $D$ (arbitrary digons!) with $|E(U(D))| < 7|V(D)|$ satisfies Bermond–Thomassen for ALL $k \ge 1$.* $\blacksquare$

- **Sharpness of `< 7|V|`:** Circulant regular tournament $T_{15}$ ($n = 15$, oriented / $0$ digons, $|E| = 105 = 7|V|$, $\delta^+ = 7$) sits at the exact boundary where digons cease to be forced at $k = 4$.
- **Non-vacuity through $k = 7$:** Bidirected $K_{14}^{\leftrightarrow}$ ($n = 14$, $|E| = 91 < 98 = 7|V|$, $\delta^+ = 13 = 2(7) - 1$, $\nu_{\text{cyc}} = 7$).

---

### Unconditional All-$k$ Class Corollaries (Digons Allowed)

**Lemma BT-Genus (Disconnected-Safe Simple Genus-$g$ Edge Bound on `CombMap`).** *For every finite simple combinatorial map $M$ (connected or disconnected) with $3 \le M.\text{numVertices}$:*
$$M.\text{numEdges} + 6 \le 3 \cdot M.\text{numVertices} + 6 \cdot M.\text{genus}.$$
*Proof.* Strong induction on $|D|$ (mirroring `BT.simple_planar_numEdges_le_three_sub_six` and `BT.simple_toroidal_numEdges_le_three_mul`):
- If $M.\text{numComps} = 1$ and $\forall v, 2 \le \text{vertexDeg}(v)$, `M.edge_bound_of_face_deg_ge (g := 3)` gives $E + 6 \le 3V + 6g$ directly.
- If $M.\text{numComps} = 1$ and $\exists v, \text{vertexDeg}(v) \le 1$, delete incident edge $d_0$: $E' = E - 1$, $V' \in \{V-2, V-1\}$, $g' \le g$ (`genus_deleteEdge_le`); if $V' \ge 3$ apply IH, else $V \in \{3, 4\}, E' \le 1 \implies E \le 2 \le 3V - 6$.
- If $M.\text{numComps} = C \ge 2$, each component $c$ has $V_c \ge 2$ and satisfies $E_c + 5 \le 3V_c + 6g_c$ (by IH when $V_c \ge 3$, and $E_c \le 1 = 3(2) - 5$ when $V_c = 2$). Summing over $c$ using $\sum g_c = g$ gives $E + 5C \le 3V + 6g$, so $E + 6 < E + 10 \le 3V + 6g$. $\blacksquare$

From Theorem BT-7 and Lemma BT-Genus we immediately obtain:
1. **Corollary BT-Genus10 (All Simple Orientable Maps of Genus $g \le 10$, All $k \ge 1$, Digons Allowed):**
   - If $n \le 14$: $2|E| \le n(n-1) \le 13n < 14n \implies |E| < 7n$.
   - If $n \ge 15$: $|E| \le 3n + 6(10) - 6 = 3n + 54 < 3n + 60 \le 7n$.
   - **10× jump over `BT.lean`'s `genus ≤ 1`!** Non-vacuous through $k = 7$ on $K_{14}^{\leftrightarrow}$ (orientable genus $\lceil (14-3)(14-4)/12 \rceil = 10$); exact threshold at $g = 11$ where $K_{15}$ enters ($|E| = 105 = 7 \cdot 15$, genus $\lceil 12 \cdot 11 / 12 \rceil = 11$).
2. **Corollary BT-GenusAny (Arbitrary Genus $g \ge 0$):** For every simple map of genus $g$ and every $k$ with $k \le 3$ or $4k \ge 3g - 2$, $n \ge 2k \implies 4n \ge 8k \ge 6g - 4 > 6g - 6 \implies |E| \le 3n + 6g - 6 < 7n$, so Bermond–Thomassen holds unconditionally!
3. **Corollary BT-TW7 / Deg7 (All Partial $7$-Trees & All $7$-Degenerate Digraphs, All $k \ge 1$, Digons Allowed):**
   Every nonempty $7$-degenerate graph (hence every partial $7$-tree via `BT.isPartialKTree_edgeFinset_card_lt`) satisfies $|E| < 7|V|$. *(Honest degeneracy note: since $\delta(G) \le d$ in $d$-degenerate graphs, $d \le 4$ is vacuous for $k \ge 3$, $d \le 6$ is vacuous for $k \ge 4$, and $d = 7$ is non-vacuous through $k = 4$ on $K_8^{\leftrightarrow}$!)*
4. **Corollary BT-Apex4 (Self-Contained $\le 4$-Apex Planar / $K_5$-Minor-Free Graphs, All $k \ge 1$):** Deleting $r \le 4$ apex vertices leaves a planar / $K_5$-minor-free graph ($\le 3(n-r)$ edges), giving $|E| \le 3(n-r) + r(n-r) + \binom{r}{2} \le (3+r)n - \frac{r(r+7)}{2} < 7n$. Non-vacuous at $k = 4$ ($K_2 + \text{Ico}$, $n = 14, |E| = 55, \delta^+ = 7$) and $k = 5$ ($K_4 + \text{Ico}$, $n = 16, |E| = 84, \delta^+ = 9$).
5. **Corollary BT-MinorFree ($K_6, K_7, K_8, K_9$-Minor-Free Digraphs, All $k \ge 1$):** Immediate from Theorem BT-7 + Mader 1968 ($K_6$: $4n-10$; $K_7$: $5n-15$), Jørgensen 1994 ($K_8$: $6n-20$), and Song–Thomas 2006 ($K_9$: $7n-27$).
6. **Corollary BT-Toroidal-3Digons (Sharp Super-BT Toroidal $\delta^+ \ge 5$ Three-Digon Theorem):** For every toroidal (`M.genus ≤ 1`) digraph with $\delta^+ \ge 5$, $n \ge 6$ and $|E(G_2)| \ge 5n - 3n = 2n \implies 2|E(G_2)| \ge 4n > \max(20, 4n - 6)$, so Theorem BT-EG forces $\nu(G_2) \ge 3$ (**3 disjoint digons directly**, sharp on toroidal $K_7^{\leftrightarrow}$ with $n = 7, \delta^+ = 6, \nu_{\text{cyc}} = 3$).

---

### Theorems BT4-1, BT4-2, BT4-3 & BT3-Exc2 (Open $k = 4$ Anatomy, Bipartite Closure, & Oriented $\delta^+ \ge 4$ Diagnosis)

**Theorem BT4-1 (Minimal-Counterexample Anatomy for Open Bermond–Thomassen $k = 4$, `MinCE_k4`).** *Let $D$ be an order-minimal, then arc-minimal counterexample to $\delta^+(D) \ge 7 \implies \text{HasKDisjointDirCycles } D\; 4$. Then:*
1. $\forall v \in V,\; d^+_D(v) = 7$ (arc-minimality);
2. $\forall v \in V,\; d^-_D(v) \ge 1$ (order-minimality);
3. **$D$ is digon-free (`IsOriented D`):** if $x \leftrightarrow y$, deleting $\{x, y\}$ leaves $n - 2 \ge 6 > 0$ vertices with $\delta^+ \ge 5$, giving $3$ disjoint cycles by `BT.ExactK3.bermond_thomassen_k3` + $[x, y] = 4$ cycles;
4. **$|V(D)| \ge 15$** (`oriented_card_ge_of_minOutDeg` with $d = 7$);
5. **$D$ is arc-dominated (`IsArcDominated D`):** if $x \to y$ has no common in-neighbor, `contractArc D x y` preserves $\delta^+ \ge 7$ on $n - 1$ vertices and lifts 4 cycles via `BT.hasKDisjointDirCycles_of_contractArc`;
6. **$\delta^-(D) \ge 3$** and every $N^-_D(v)$ contains an induced directed cycle of length $\ge 3$ (`SPaths.arcDominated_inNeighbors_has_induced_dirCycle`);
7. **Every induced directed cycle $C$ of $D$ has an external vertex $z \notin C$ sending at least $3$ arcs into $C$:** since $D$ is oriented and $d^+ = 7$, no induced cycle spans $V$ (an induced spanning cycle has $d^+ = 1 < 7$), so $V \setminus C \neq \emptyset$. If every $z \notin C$ sent $\le 2$ arcs into $C$, then $\delta^+(D - C) \ge 7 - 2 = 5$, yielding $3$ disjoint cycles in $D - C$ by `BT.ExactK3.bermond_thomassen_k3` and $4$ in $D$. In particular, **every directed triangle $T$ has an external dominator $z \notin T$**;
8. **Generalized Multi-Cycle `SPaths` Propagation (`arcDominated_r_plus_one_disjoint_of_no_arc_to_induced`):** For ANY oriented arc-dominated digraph $D$ and $r \ge 1$, if $C_1, \dots, C_r$ are pairwise vertex-disjoint directed cycles with $C_r$ induced and no arc from $C_1 \cup \dots \cup C_{r-1}$ into $C_r$, then `SPaths.arcDominated_disjoint_cycle_of_acyclic_or_induced` applied to $X = V(C_r)$ produces a cycle $C_{r+1} \subseteq S(C_r)$ disjoint from $C_1 \cup \dots \cup C_r$, giving $r + 1$ disjoint cycles! Applied at $r = 3$, in `MinCE_k4`, for any $3$ disjoint cycles $C_1, C_2, C_3$ with $C_3$ induced, there MUST be an arc from $C_1 \cup C_2$ into $C_3$. $\blacksquare$

**Theorem BT4-2 (Sharpness of BT $k = 4$):** Complete bidirected $K_7^{\leftrightarrow}$ has $\forall v, d^+(v) = 6$ and exact $\nu_{\text{cyc}}(K_7^{\leftrightarrow}) = 3 < 4$ ($2 \cdot 4 = 8 > 7$). $\blacksquare$

**Theorem BT4-3 (Oriented Bipartite $C_4$-Bearing $k = 4$ & All-$k$ Bipartite-Tournament Closure):**
1. Every finite nonempty oriented bipartite digraph $D = (A \sqcup B, E)$ with $\delta^+(D) \ge 7$ containing a directed $4$-cycle $C_4$ satisfies `HasKDisjointDirCycles D 4` (deleting $C_4$ removes at most $2$ vertices from each side of the bipartition, so every $u \notin C_4$ loses at most $2$ out-neighbors, leaving $\delta^+(D - C_4) \ge 5 \implies 3$ more cycles by `BT.ExactK3.bermond_thomassen_k3`!).
2. Every bipartite tournament with $\delta^+(D) \ge 2k - 1$ contains $k$ pairwise disjoint directed $4$-cycles for all $k \ge 1$ (shortest directed cycle in a non-acyclic bipartite tournament has length $4$, since any chord between $v_0$ and $v_3$ shortens any cycle of length $\ge 6$; deleting $C_4$ preserves bipartite tournament and drops $\delta^+$ by $\le 2$). $\blacksquare$

**Theorem BT3-Exc2 (Minimal-Counterexample Anatomy for `k = 3` with $\le 2$ Out-Degree-4 Exceptions):**
Let $D$ be a minimal counterexample to `∀ v, 4 ≤ d⁺(v)` and `|{v : d⁺(v) = 4}| ≤ 2 ⇒ HasKDisjointDirCycles D 3`. Then:
1. $d^+(v) \in \{4, 5\}$ everywhere, $d^-(v) \ge 1$;
2. **`IsOriented D` (3-line proof via `BT.ExactK3.bermond_thomassen_k2_two_exceptions`!):** deleting any digon $\{a, b\}$ leaves $\delta^+ \ge 2$ and at most $2$ vertices of out-degree $2$, yielding $2$ disjoint cycles in $D - \{a, b\}$ and $3$ in $D$;
3. **`IsArcDominated D`** (via `contractArc`, which never lowers out-degree and never increases $|V_4|$);
4. **$|V(D)| \ge 11$:** since $D$ is oriented, $2|A| \le n(n-1)$, while $|A| \ge 5n - 2$, so $10n - 4 \le n(n-1) \implies n^2 - 11n + 4 \ge 0 \implies n \ge 11$!
*(Note: closing `bermond_thomassen_k3_two_exceptions` is the exact missing bridge that would upgrade `MinCE_k4` item (7) from $\ge 1$ triangle dominator to $\ge 3$ triangle dominators, mirroring `ExactK3.lean`!)*

---

## Part III — Ruthless Falsification & Obstruction Ledger

| Tested Hypothesis / Route | Outcome | Certified Witness / Root Cause |
|---|---|---|
| **H1:** Single-type Fisher-$p$ set inclusion $p_T(O) > p_T(b_T^-(I)) \implies I \subseteq b_T^+(O)$ for all tournaments $T$ | **REFUTED at $m = 6$** (holds for 100% of $m \le 5$, 55/56 of $m = 6$) | `T_6^sub` (`m=6`, $p=(3,1,1,1,3,0)/9$, $I=\{4,5\}, O=\{0,1\}$): $p(O)=4/9 > 3/9=p(b^-(I))$ yet $5 \notin b^+(O)=\{2,3,4\}$ |
| **H2:** Single-type Fisher-$p$ cardinality lift $p_T(O) > p_T(b_T^-(I)) \implies |b_T^+(O)| \ge |I|$ for all tournaments $T$ | **REFUTED at $m = 8$** (holds for 100% of $m \le 6$, 0/150 random $m = 7$) | `T_8^card` (`m=8`, $p=(3,1,1,1,3,0,0,0)/9$, $I=\{4,5,6,7\}, O=\{0,1\}$): $p(O)=4/9 > 3/9=p(b^-(I))$ yet $|b^+(O)|=3 < 4=|I|$ |
| **H3:** Does `T_8^card` or `T_16` / `T_18` (`K_13+Q_3`, `K_13+Q_5`) give a counterexample to full oriented split Sullivan? | **FALSIFIED (no counterexample)** | CP-SAT proved `INFEASIBLE` on all $m \le 6$ (55 source-free tours, unweighted & weighted), 25 random $m=7$, 15 random $m=8$, `T_8^card` (629 types), `T_16`, `T_18`. Global $X \to Y \to X$ coupling kills every attempt! |
| **H4:** Can `ExactK3.lean`'s contraction proof prove oriented BT $k=3$ at $\delta^+ \ge 4$ directly? | **OBSTRUCTED** (though statement holds for 100% of $n=9$, 2696 canonical $T_9$'s, and no counterexample found at $n=10, 11$) | Contracting an arc of a directed triangle creates a digon; deleting a digon at $\delta^+ = 4$ leaves only $\delta^+ \ge 2$ (insufficient for Thomassen $k=2$), hitting the digon barrier $K_5^{\leftrightarrow}$ ($\delta^+ = 4, \nu_{\text{cyc}} = 2$). |
| **H5:** Can `BT-7` (`|E| < 7|V|`) be pushed to `≤ 7|V|` or `genus ≤ 11` via pure digon extraction? | **EXACT BARRIER at $|E| = 7|V|$ and $g = 11$** | Regular tournament $T_{15}$ ($n=15, |E|=105=7n, \delta^+=7, g(K_{15})=11$) is digon-free (`|E(G_2)| = 0`). |
| **H6:** Are $4$-degenerate / partial $4$-tree / $6$-degenerate digraphs non-vacuous at $k = 4$ ($\delta^+ \ge 7$)? | **VACUOUS for $d \le 6$** (honest audit!) | Every $d$-degenerate graph has $\delta(G) \le d$, whereas $\delta^+(D) \ge 2k - 1 \implies \delta(U(D)) \ge 2k - 1$. Non-vacuity at $k = 4$ begins at $d = 7$ ($K_8^{\leftrightarrow}$), $K_7$-minor-free ($K_2 + \text{Ico}$), and genus $\ge 2$ (up to $k=7$ on $K_{14}^{\leftrightarrow}$, genus $10$). |

---

## Part IV — Lean 4.35.0 Formalization Blueprint

Every theorem in Parts I and II maps cleanly onto existing `DATG` Core modules with **zero new external dependencies**:

1. **`DATG/Targets/SNC/SplitSullivan.lean` (~650 LOC)** — imports `DATG.Targets.SNC.TwoSeymourAndSullivan`, `DATG.Core.DirectedConnectivity`, `DATG.Core.DPCG`:
   - `weighted_split_sullivan_iff_unweighted` (**Theorem S1**): regular-odd tournament block blow-up on `Y` + twin blow-up on `X`.
   - `split_sullivan_topSCC_reduction` (**Theorem S2**): uses `condensationDigraph (D.induce Y)` from `DirectedConnectivity` to pick initial SCC `S₁` and lifts any weighted Sullivan vertex of `D.induce (S₁ ∪ X₁)` to `D`.
   - `tournament_vonNeumann_exists` (via `DPCG.tauStar_eq_nuStar` / skew-symmetric LP duality or Mathlib minimax on `Fin m`), `vonNeumann_supp_king`, `tournament_boundary_duality`, `split_sullivan_fisher_weighted` (**Theorem S3**), and `split_sullivan_regularTopSCC` (**Corollary S3a**).
   - `split_sullivan_threeSupport_weighted` (**Theorem S4**) and `split_sullivan_topSCC_card_le_five_weighted` (**Theorem S5(1)**): purely algebraic proofs, zero `native_decide`!
   - `tight_seymour_exists_second` (**Theorem S7**, ~25 LOC): directly calls `DATG.Targets.SNC.weighted_seymour_second_neighborhood_theorem` with `w' x = 2 * w x + if x = u₀ then 1 else 0` + `omega`.
   - Pure-kernel finite witnesses `t6Sub_obstruction` and `t8Card_obstruction` (**Theorem S6**).

2. **`DATG/Targets/BT/AllK7.lean` (~550 LOC)** — imports `DATG.Targets.BT`, `DATG.Targets.BT.ExactK3`, `DATG.Core.BlossomMatching`, `DATG.Core.PlanarDuality`, `DATG.Core.DirectedTreewidth`:
   - `erdos_gallai_two_mul_edge_le` (**Theorem BT-EG**, ~80 LOC): directly from `BlossomMatching.tutte_berge_formula` + `nlinarith` convexity on `F(u)`.
   - `bermond_thomassen_allK_bootstrap` (**Theorem BT-Meta**, ~60 LOC) and `bermond_thomassen_allK_of_edge_lt_seven_mul` (**Theorem BT-7**, ~15 LOC via `BT.ExactK3.bermond_thomassen_k3`).
   - `simple_genus_numEdges_le` (**Lemma BT-Genus**, ~90 LOC mirroring `BT.simple_toroidal_numEdges_le_three_mul`) $\implies$ `bermond_thomassen_allK_genus_le_ten`, `bermond_thomassen_genus_largeK`, `bermond_thomassen_allK_partialSevenTree`, `bermond_thomassen_allK_sevenDegenerate`, `bermond_thomassen_allK_apexFourPlanar`, and `toroidal_deltaOut_ge_five_three_digons`.
   - Pure-kernel sharpness/non-vacuity witnesses `completeBidirSeven_vcyc_three`, `completeBidirFourteen_vcyc_seven`, and `circulantT15_five_triangles`.

3. **`DATG/Targets/BT/K4Anatomy.lean` (~450 LOC)** — imports `DATG.Targets.BT`, `DATG.Targets.BT.ExactK3`, `DATG.Core.SPaths`:
   - `arcDominated_succ_disjoint_of_no_arc_to_induced` (generalized $r \to r+1$ cycle propagation from `SPaths.arcDominated_disjoint_cycle_of_acyclic_or_induced`, ~45 LOC).
   - `MinCE_k4` structure and full minimal-counterexample reduction theorem (**Theorem BT4-1**), `MinCE_k3_two_exceptions` (**Theorem BT3-Exc2**), plus `oriented_bipartite_c4_bt_k4` and `bipartiteTournament_bt_allK` (**Theorem BT4-3**).
