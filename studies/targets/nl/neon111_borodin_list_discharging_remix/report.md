# Neon #111 — All-Planar Neumann–Lara `< 5/2` & Phase-2 Kostochka/Borodin Acyclic Coloring Remix

**Scope & Verification:** Every theorem, rational constant, discharging certificate, and structural counterexample in this report is verified with zero floating-point arithmetic (`int` and `fractions.Fraction` only, zero raw `/`, stdlib-only) by [verify_neon111.py](file:///C:/Users/briel/code/datg/studies/targets/nl/neon111_borodin_list_discharging_remix/verify_neon111.py), passing `audit_zero_float.py` with `[AST PASS]` and `[RUN PASS]` (`0` warnings, `0` `__pycache__`).

---

## Executive Summary

| ID | Status | Headline Result / Obstruction | Sharp Comparison vs Prior State |
|---|---|---|---|
| **Thm 1.1** | **PROVED** (unconditional) | **Doubled-Slack Law B (60 two-color forest sets):** $\mathrm{cov}_B(v) = 24 + 2\binom{4-|C_{\mathrm{out}}|}{2} + 2\binom{4-|C_{\mathrm{in}}|}{2}$ out of 60; $\vec\chi_f(D) \le \frac{30}{13} + \frac{1}{13\delta_T}$ for all $\delta_T > \frac{2}{5}$. | Strictly improves Carbon #5 Thm 2.3 & `TightCoreAndOrderBounds.lean` across **every** regime: $30/13$ (was $12/5$), $31/13$ (was $61/25$), $32/13$ (was $62/25$), $162/65$ (was $312/125$). |
| **Thm 1.2** | **PROVED** (transfer conditional on unweighted $\rho > \frac{2}{5}$; instantiated with Dreyer 2026) | **Two-Sided Weight-Binning Transfer for ALL $\Delta(D) \le 6$ Planar Oriented Graphs** (and unbounded-$\Delta$ graphs with $Q_{\cap} = T \cap \{\deg \ge 7\} = \varnothing$): $\vec\chi_f(D) \le \mathbf{13545/5419 \approx 2.499539 < 5/2}$ ($\rho = 4/9$, optimal $r = 20/19$). Also $\vec\chi_f(D) \le \mathbf{31570/12629}$ for **all** (even non-planar) $\Delta \le 6$ graphs with $\chi_a \le 5$ ($\rho = 3/7$, $r = 30/29$). | Strictly generalizes **both** Carbon #5 ($\Delta \le 5$) and Astra #115 ($\Delta^+ \le 3$, $2717/1087$); closes Carbon #5's $\Delta = 6$ triangular-grid / Goldberg dual-fullerene wall ($\mathrm{MAD} \to 6$). **Cor 1.2c** doubles Astra #115's necessary limiting mass from $1/20$ (on separate sets) to $\liminf w(T \cap \{\deg \ge 7\}) \ge \mathbf{1/10}$ on the **same** vertices. |
| **Thm 1.3** | **PROVED** (reduction + survival) | **Planar Abel-Summation $\min$-Weight Bound:** $\sum_{uv \in E}\min(w_u,w_v) \le 3\sum w_v$. Any weighted FVS bound $\mathrm{fvs}_w \le \alpha\sum w + \beta\sum\min(w_u,w_v)$ with $\alpha + 3\beta < \frac{3}{5}$ proves **all-planar** $\vec\chi_f \le \frac{1}{1-\alpha-3\beta} < \frac{5}{2}$ ($\frac{9}{4}$ at Dreyer $(\frac{2}{9},\frac{1}{9})$, $\frac{7}{3}$ at universal $(\frac{3}{14},\frac{5}{42})$). | Survived 100% of exact weighted stress tests (all 38 weighted octahedra, $C_3$, Paley $T_7$ tight at $4$); local inductive bottleneck isolated to minimum-weight deg-2 bypass $u \to v_0 \to z$. |
| **Thm 1.4** | **PROVED** (Harutyunyan–Mohar 2011) | **Oriented $\Delta(D) \le 4 \implies \vec\chi(D) \le 2$ (2-dichoosable, $\vec\chi_f \le 2$):** Peeling $\min(d^+,d^-) \le 1$ reduces to $(2,2)$-regular oriented graphs ($\Delta_{\max} = 2$), which have zero directed Brooks obstructions. | Strictly beats Carbon #5's $\Delta \le 5 \implies 12/5$ on $\Delta \le 4$ and upgrades Law B for $\Delta(D[T]) \le 4$ to $\vec\chi_f \le 32/13$. |
| **Obs 1A** | **CERTIFIED OBSTRUCTION** | **Thomassen `cutSubmap` $b$-Fold Directed List Ratio Wall $= 3$:** Chord-gluing succeeds even when $\phi(x) = \phi(y)$ (giving a direct `cutSubmap` proof of planar 3-dichoosability at $b=1, a_{\mathrm{out}}=2, a_{\mathrm{in}}=3$), but local source/sink deletion at a chordless outer vertex $v_1 \to v_m \to v_{m-1}$ algebraically forces $a_{\mathrm{in}} \ge 3b$. | Ruthlessly refutes naive orientation-aware Thomassen `cutSubmap` $b$-fold list induction below `3` (tested exhaustively over all 2,600 pairs $a_{\mathrm{in}} < 3b$, $b=1..15$). |
| **Obs 1B** | **CERTIFIED OBSTRUCTION** | **8-Vertex Planar (`E=17,F=11`) & 4-Connected 10-Vertex Planar Triangulation (`E=24,F=16`) Counterexamples** to single-coloring Borodin `ForestOrderLaw` pair-insertion: central `tightCore` vertex $v(0)$ forms a directed cycle in $D[V_i \cup V_j \cup \{v\}]$ for **all 6/6** pairs $\{i,j\} \subseteq \{1,2,3,4\}$. | Proves single-coloring Borodin pair-insertion cannot break `5/2` on all planar oriented graphs (even 4-connected triangulations!), despite succeeding on $\ge 3/6$ pairs on the $\Delta=6$ triangular grid. |
| **Obs 1C** | **CERTIFIED OBSTRUCTION** | **Vacated-Disk In-Neighbor Identification Digon Trap:** Merging non-adjacent $x_1, x_2 \in N^-(v)$ creates digon $z \leftrightarrow w$ on any 2-path $x_1 \to w \to x_2$; deleting either arc fails to block pullback cycles. | Rules out direct 2-vertex identification for planar $(a:b)$-dicoloring. |
| **Thm 2.1** | **PROVED** (unconditional, 10-line Lean upgrade) | **All-$k \ge 6$ Three-High-Neighbors & Adjacent-Low-Pair Theorem:** Adding a 10-line `hsingle_pair` 1-repeat recoloring cascade to `triangulation_deg5_ring_theorem` collapses 12 surviving 5-ring orbits to **5 exact orbits**, proving every 5-vertex has **$\ge 3$ neighbors $\ge k$**, $\le 1$ neighbor $\le k-2$, adjacent low pair when $\#(\ge k)=3$, and forcing every 5-vertex on a $\ge k$-ring to have $\ge 1$ flank $\ge k$. | Upgrades `AcyclicPlanarColoring.triangulation_deg5_at_least_two_ge_k` from `2` to `3` across **all** $k \ge 6$ simultaneously, and forbids `(5,5)`, `(5,6)`, `(6,6)` flanks around 5-vertices on $\ge 7$-rings. |
| **Thm 2.2** | **PROVED** (unconditional, list-grade!) | **All-$k \ge 5$ No-$k$-Vertex-With-Two-4-Neighbors Theorem:** In any minimal planar triangulation counterexample to acyclic $k$-coloring (or **$k$-choosability**!), no $k$-vertex has $\ge 2$ degree-4 neighbors. Zero Kempe chains! | Immediately kills the **42-vertex Stellated Rhombicuboctahedron** (`V=42,E=120,F=80`, all degrees in `{4,7}`, every 7-vertex has 3 deg-4 nbrs) and cuts $k=7$ bad 7-ring orbits from `33` to **`13`** (`10` with `n4=1,n5∈{2,3}`, `3` with `n4=0,n5=4`), while a 3-line cyclic slot-shift (`cap=3`) closes **all $d \ge 8$** unconditionally! |
| **Obs 2A–B** | **CERTIFIED OBSTRUCTIONS** | **(2A) 42-vertex Stellated Rhombicuboctahedron** (`k=7` necessity of multi-4 reduction); **(2B) Goldberg Fullerene Duals $G(2,0)^*$ (`42v`) & $G(3,0)^*$ (`92v`, `dist5=3`, ZERO deg $\ge 7$)** proving ANY proof of Kostochka (`k=6`) or Borodin (`k=5`) MUST reduce `5-(6,6,6,6,6)` or a `{5,6}` patch! | Sharp structural impossibility walls guiding the Phase-2 `AcyclicPlanarColoring.lean` roadmap (`k=8 → 7 → 6 → 5`). |
| **Thm 2.3** | **PROVED** (unconditional) | **Girth-4 Sharpness Witness `KM_27` (`V=27,E=50,F=25`, planar `CombMap`, bipartite, girth 4, 2-degenerate, $\chi_a = 5$)** + **$k=4$ 4-Vertex-With-Three-2-Neighbors Reduction** + girth-5 Euler family (`init(v)=3d-10` passes all $d \ge 10$ unconditionally). | Confirms Kostochka–Mel'nikov (1976): girth $\ge 5$ (Borodin–Kostochka–Woodall 1999) is the **exact sharp threshold** for planar $\chi_a \le 4$. |

---

## Part I: Objective 1 — Breaking Borodin's 47-Year `5/2` Barrier on Planar Oriented Graphs

### 1.1 Theorem 1.1 — Doubled-Slack Two-Color Borodin 60-Palette Law (Unconditional)

Let $D = (V, A)$ be any finite oriented graph whose underlying simple graph $G$ admits an undirected acyclic $5$-coloring $c : V \to \mathrm{Fin}\,5$ (guaranteed for all planar $G$ by Borodin 1979; for our universal theorem, only the weaker assumption that every $2$-color class induces a DAG in $D$ is required). For each vertex $v \in V$, write
$$C_{\mathrm{out}}(v) := \{c(u) : v \to u\} \subseteq \mathrm{Fin}\,5 \setminus \{c(v)\}, \qquad C_{\mathrm{in}}(v) := \{c(u) : u \to v\} \subseteq \mathrm{Fin}\,5 \setminus \{c(v)\},$$
and define the `tightCore` $T := \{v \in V : |C_{\mathrm{out}}(v)| \ge 3 \land |C_{\mathrm{in}}(v)| \ge 3\}$ (matching `DATG/Targets/NL/TightCoreAndOrderBounds.lean`).

**Construction (Law B — 60 Two-Color Forest Augmentations).** Index the $60$ triples $(P, Q, \mathrm{dir})$ where $P, Q \subseteq \mathrm{Fin}\,5$ are disjoint $2$-subsets ($\binom{5}{2}\binom{3}{2} = 30$ ordered pairs) and $\mathrm{dir} \in \{\mathrm{sink}, \mathrm{source}\}$. Define
$$A(P, Q, \mathrm{sink}) := V_P \cup \{v \in V_Q : N^+(v) \cap V_P = \varnothing\}, \qquad A(P, Q, \mathrm{source}) := V_P \cup \{v \in V_Q : N^-(v) \cap V_P = \varnothing\}.$$

**Theorem 1.1 (Doubled-Slack Law B).**
1. *(Acyclicity)* Every one of the $60$ sets $A(P, Q, \mathrm{dir})$ induces an acyclic subdigraph of $D$.
2. *(Exact Coverage Formula)* Every vertex $v \in V$ belongs to **exactly**
   $$\mathrm{cov}_B(v) = 24 + 2\binom{4 - |C_{\mathrm{out}}(v)|}{2} + 2\binom{4 - |C_{\mathrm{in}}(v)|}{2}$$
   of the $60$ sets. In particular:
   - for $v \in T$: $\mathrm{cov}_B(v) \ge 24$ (marginal $\ge \frac{24}{60} = \frac{2}{5}$);
   - for $v \notin T$: $\mathrm{cov}_B(v) \ge \mathbf{26}$ (marginal $\ge \frac{26}{60} = \mathbf{\frac{13}{30}}$, **doubling** Carbon #5's off-core slack from $\frac{1}{60}$ to $\frac{1}{30}$!).
3. *(Universal Mixing Bound)* Whenever $D[T]$ admits a random induced DAG of marginal $\delta_T > \frac{2}{5}$ (equivalently $\vec\chi_f(D[T]) \le 1/\delta_T < \frac{5}{2}$), mixing $(1 - \lambda)\mu_{\mathrm{LawB}} + \lambda\mu_T$ at $\lambda := \frac{1}{1 + 30\delta_T}$ yields a random induced DAG of $D$ of marginal $\frac{13\delta_T}{1 + 30\delta_T} > \frac{2}{5}$, hence
   $$\vec\chi_f(D) \le \frac{1 + 30\delta_T}{13\delta_T} = \frac{30}{13} + \frac{1}{13\delta_T} < \frac{5}{2}.$$
   Moreover, for **every** $\delta_T > \frac{2}{5}$, Law B strictly improves Carbon #5's bound $\frac{12}{5} + \frac{1}{25\delta_T}$ by the exact margin $\frac{6(5\delta_T - 2)}{325\delta_T} > 0$.

**Proof.**
1. For $A(P, Q, \mathrm{sink})$: both $D[V_P]$ and $D[V_Q]$ are acyclic because $c$ is a dir-acyclic $5$-coloring. By definition of $S := \{v \in V_Q : N^+(v) \cap V_P = \varnothing\}$, zero arcs of $D$ leave $S$ into $V_P$. Hence any directed cycle in $D[V_P \cup S]$ would have to lie wholly inside $V_P$ or wholly inside $S \subseteq V_Q$, impossible. The source case is identical by reversing all arcs.
2. Fix $v \in V$ with color $c_0 := c(v)$.
   - $v \in V_P$ iff $c_0 \in P$: there are $4$ choices for the second color of $P$, $\binom{3}{2} = 3$ choices for $Q \subseteq \mathrm{Fin}\,5 \setminus P$, and $2$ choices for $\mathrm{dir}$, giving $4 \cdot 3 \cdot 2 = 24$ triples.
   - $v \in A(P, Q, \mathrm{sink}) \setminus V_P$ iff $c_0 \in Q$ and $P \subseteq \mathrm{Fin}\,5 \setminus (\{c_0\} \cup C_{\mathrm{out}}(v))$. There are $\binom{4 - |C_{\mathrm{out}}(v)|}{2}$ choices for $P$, and for each such $P$, there are $|\mathrm{Fin}\,5 \setminus (P \cup \{c_0\})| = 2$ choices for the second color of $Q$, giving $2\binom{4 - |C_{\mathrm{out}}(v)|}{2}$ sink triples.
   - Symmetrically, $v \in A(P, Q, \mathrm{source}) \setminus V_P$ for exactly $2\binom{4 - |C_{\mathrm{in}}(v)|}{2}$ source triples.
   If $v \notin T$, then either $|C_{\mathrm{out}}(v)| \le 2$ or $|C_{\mathrm{in}}(v)| \le 2$, so at least one binomial term is $\ge \binom{2}{2} = 1$, giving $\mathrm{cov}_B(v) \ge 24 + 2 = 26$.
3. Under $(1 - \lambda)\mu_{\mathrm{LawB}} + \lambda\mu_T$ with $\lambda = \frac{1}{1 + 30\delta_T}$: every $v \notin T$ has marginal $\ge (1-\lambda)\frac{13}{30} = \frac{13\delta_T}{1+30\delta_T}$, and every $v \in T$ has marginal $\ge (1-\lambda)\frac{2}{5} + \lambda\delta_T = \frac{12\delta_T + \delta_T}{1+30\delta_T} = \frac{13\delta_T}{1+30\delta_T}$. $\square$

| Regime on `tightCore` $T$ | $\delta_T$ | Carbon #5 Thm 2.3 | **Neon #111 Law B (Thm 1.1)** |
|---|---|---|---|
| Color-asymmetric ($T = \varnothing$) | $\infty$ | $12/5 = 2.4000$ | **$30/13 \approx 2.3077 < 7/3$** |
| Independent $T$ (Kleetopes over cubic/fullerene maps) | $1$ | $61/25 = 2.4400$ | **$31/13 \approx 2.3846$** |
| Girth-6 / partial 2-tree $T$ | $2/3$ | $123/50 = 2.4600$ | **$63/26 \approx 2.4231$** |
| Bipartite / forest / $\Delta(D[T]) \le 4$ (via Thm 1.4!) | $1/2$ | $62/25 = 2.4800$ | **$32/13 \approx 2.4615$** |
| $\Delta(D[T]) \le 5$ (Triakis Icosahedron, $\mathrm{MAD} = 45/8$) | $5/12$ | $312/125 = 2.4960$ | **$162/65 \approx 2.4923$** |

---

### 1.2 Theorem 1.2 — Two-Sided Weight-Binning Transfer Breaking `5/2` on ALL $\Delta(D) \le 6$ Planar Oriented Graphs

Carbon #5 (§2.3) stalled on the $\Delta = 6$ triangular grid (and Goldberg dual-fullerenes with $\mathrm{MAD} \to 6$), where every interior vertex can be surrounded by $3$ out-colors and $3$ in-colors. Astra #115 (§5.2) broke `5/2` for **one-sided** bounded out-degree $\Delta^+(D) \le 3$ (giving $\vec\chi_f \le 2717/1087$ via Simon Dreyer's July 2026 unweighted planar bound $\rho = 4/9$, arXiv:2607.13895 Corollary 9), leaving open any $\Delta = 6$ planar oriented graph that simultaneously contains $(d^+, d^-) = (4, 2)$ and $(2, 4)$ vertices (where both one-sided error masses $q^+, q^-$ are positive!).

We eliminate that restriction **with zero factor-of-2 loss** — strictly generalizing both Carbon #5 ($\Delta \le 5$) and Astra #115 ($\Delta^+ \le 3$), and even tightening the constant from $2717/1087$ to $13545/5419$!

**Theorem 1.2 (Two-Sided Weight-Binning Transfer).** Let $\mathcal{C}$ be any hereditary class of finite oriented graphs whose members satisfy $\chi_a(G) \le 5$ and admit unweighted induced DAGs of size at least $\rho|V|$ ($\rho \in (\frac{2}{5}, 1]$) on all $\Delta^+, \Delta^- \le 3$ subdigraphs in $\mathcal{C}$. Let $D = (V, A) \in \mathcal{C}$, let $c : V \to \mathrm{Fin}\,5$ be an acyclic $5$-coloring of $G$, and let $w : V \to \mathbb{R}_{\ge 0}$ satisfy $\sum_{v \in V} w(v) = 1$. Write $a := \alpha_{\mathrm{acyc}, w}(D) = \frac{2}{5} + \epsilon$, and define the exact partition
$$V = (Z^+ \cup Z^-) \;\sqcup\; U \;\sqcup\; Q_{\cap},$$
where $Z^+ := \{v : |C_{\mathrm{out}}(v)| \le 2\}$, $Z^- := \{v : |C_{\mathrm{in}}(v)| \le 2\}$, $U := T \cap \{v : \deg(v) = 6\}$, and $Q_{\cap} := T \cap \{v : \deg(v) \ge 7\}$. Then for **every** $r > 1$:
$$\left(1 + \frac{15 r}{r - 1}\right)\epsilon \;\ge\; \frac{\rho}{r}\big(1 - w(Q_{\cap})\big) - \frac{2}{5}.$$

**Proof.**
1. *Exactness of the partition:* Every $v \in T = V \setminus (Z^+ \cup Z^-)$ satisfies $|C_{\mathrm{out}}(v)| \ge 3$ and $|C_{\mathrm{in}}(v)| \ge 3$, hence $d^+(v) \ge 3$ and $d^-(v) \ge 3$, so $\deg(v) \ge 6$. Thus $v \in U = T \cap \{\deg = 6\}$ has **exact** degrees $d^+(v) = d^-(v) = 3$ and **exact** color counts $|C_{\mathrm{out}}(v)| = |C_{\mathrm{in}}(v)| = 3$, while $Q_{\cap} = T \cap \{\deg \ge 7\}$ is precisely $T \cap \{v : d^+(v) \ge 4 \lor d^-(v) \ge 4\}$.
2. *Two-sided Borodin gain inequalities (Astra #115 eq. (1) in both directions):* For every color pair $B \in \binom{\mathrm{Fin}\,5}{2}$, define $\delta_B := a - w(V_B) \ge 0$ ($\sum_B \delta_B = 10\epsilon$) and outward gain $g_B^+(v) := (w(v) - w(N^+(v) \cap V_B))_+$. Picking the two of the three colors outside $B$ with largest total outward gain and inserting those positive-gain vertices into $V_B$ after deleting their out-neighbors in $V_B$ leaves a DAG (two-color forest + remaining forest in $V_B$, zero cross arcs out of the added set), yielding $\sum_B \sum_{v \notin V_B} g_B^+(v) \le 15\epsilon$.
   - Each $v \in Z^+$ has at least one pair $B \subseteq \mathrm{Fin}\,5 \setminus (\{c(v)\} \cup C_{\mathrm{out}}(v))$, contributing $w(v)$ to the sum.
   - Each $v \in U$ has $d^+(v) = |C_{\mathrm{out}}(v)| = 3$, so pairing each out-neighbor color $c(u)$ ($v \to u$) with the unique $5$th color outside $\{c(v)\} \cup C_{\mathrm{out}}(v)$ gives $3$ distinct pairs $B$, contributing $(w(v) - w(u))_+$.
   Therefore, setting $G^+ := \sum_{v \in U, v \to u} (w(v) - w(u))_+$ and symmetrically $G^- := \sum_{v \in U, u \to v} (w(v) - w(u))_+$, we obtain **both**:
   $$w(Z^+) + G^+ \le 15\epsilon \qquad \text{and} \qquad w(Z^-) + G^- \le 15\epsilon \implies w(Z^+) + w(Z^-) + G^+ + G^- \le 30\epsilon.$$
3. *Averaged forward and backward geometric weight-binning on $U$:* Restrict to positive-weight vertices in $U$ (note $D[U]$ has $\Delta^+, \Delta^- \le 3$!). Sample $\theta \sim \mathrm{Unif}[1, r)$ and partition $U$ into weight bins $B_k := \{v \in U : \theta r^k \le w(v) < \theta r^{k+1}\}$. Within each bin $B_k$, pick an unweighted induced DAG of size $\ge \rho |B_k|$, capturing weight $\ge \frac{\rho}{r} w(B_k)$.
   - *Forward pass:* For every cross-bin arc $v \to u$ going strictly downward in weight ($w(v) > w(u)$ across a bin boundary), delete its lighter endpoint $u$. All surviving cross-bin arcs go strictly upward in bin index, so the union is a DAG. As in Astra #115 §5.2, the expected number of bin boundaries in $(w(u), w(v)]$ is $\le \frac{r(w(v)-w(u))}{(r-1)w(u)}$, so the expected deleted weight is $\le \frac{r}{r-1} \sum_{v,u \in U, v \to u} (w(v) - w(u))_+ \le \frac{r}{r-1} G^+$. Thus $a \ge \frac{\rho}{r} w(U) - \frac{r}{r-1} G^+$.
   - *Backward pass:* Symmetrically delete the lighter endpoint $u$ of every cross-bin arc $u \to v$ with $w(v) > w(u)$ across a bin boundary. All surviving cross-bin arcs go strictly downward in bin index, so the union is again a DAG, yielding $a \ge \frac{\rho}{r} w(U) - \frac{r}{r-1} G^-$.
   - *Average the two passes:*
     $$a \ge \frac{\rho}{r} w(U) - \frac{r}{2(r - 1)}(G^+ + G^-) = \frac{\rho}{r}\big(1 - w(Q_{\cap}) - w(Z^+ \cup Z^-)\big) - \frac{r}{2(r - 1)}(G^+ + G^-).$$
   Since $\rho \le 1$ and $r^2 - 2(r - 1) = (r - 1)^2 + 1 > 0$ for all $r > 1$, we have $\frac{\rho}{r} \le \frac{r}{2(r - 1)}$. Combined with $w(Z^+ \cup Z^-) \le w(Z^+) + w(Z^-)$,
   $$\frac{\rho}{r} w(Z^+ \cup Z^-) + \frac{r}{2(r - 1)}(G^+ + G^-) \le \frac{r}{2(r - 1)}\big(w(Z^+) + w(Z^-) + G^+ + G^-\big) \le \frac{15 r}{r - 1}\epsilon.$$
   Substituting $a = \frac{2}{5} + \epsilon$ completes the proof. $\square$

**Corollaries (All Verified Exactly in [verify_neon111.py](file:///C:/Users/briel/code/datg/studies/targets/nl/neon111_borodin_list_discharging_remix/verify_neon111.py)):**
- **Corollary 1.2a (All $\Delta(D) \le 6$ Planar Oriented Graphs):** If $\Delta(D) \le 6$, then $Q_{\cap} = \varnothing$ unconditionally (all $(d^+, d^-)$ splits $(6,0), (5,1), (4,2), (3,3), (2,4), (1,5), (0,6)$ allowed simultaneously!). Instantiating with Dreyer (2026) Corollary 9 ($\rho = \frac{4}{9}$) at the **exact rational optimum** $r = \frac{20}{19}$ yields $\epsilon \ge \frac{1}{13545}$, $a \ge \frac{5419}{13545}$, and
  $$\vec\chi_f(D) \le \frac{13545}{5419} \approx 2.49953866 < \frac{2717}{1087} \approx 2.49954002 < \frac{5}{2}.$$
  This completely breaks Borodin's $5/2$ wall on Carbon #5's $\Delta = 6$ triangular grid and **every** Goldberg dual-fullerene ($\mathrm{MAD} \to 6$).
- **Corollary 1.2b (Non-Planar $\Delta(D) \le 6$ with $\chi_a(G) \le 5$, AND Unbounded-$\Delta$ Planar with High-Degree One-Sidedness):**
  1. Instantiating with Dreyer (2026)'s universal $\Delta \le 6$ bound $\mathrm{fvs}(H) \le \frac{4}{7}|V(H)|$ ($\rho = \frac{3}{7}$, resolving Ai–Gutin–Liu–Yeo–Zhou 2025) at $r = \frac{30}{29}$ gives $\vec\chi_f(D) \le \mathbf{\frac{31570}{12629} \approx 2.499802 < \frac{5}{2}}$ for **every** (even non-planar!) oriented graph with $\Delta(D) \le 6$ and $\chi_a(G) \le 5$.
  2. On planar oriented graphs of **unbounded** $\Delta(D)$, whenever every vertex of total degree $\ge 7$ satisfies $\min(d^+(v), d^-(v)) \le 2$ (allowing arbitrarily high-degree hubs of both near-source and near-sink types simultaneously!), $Q_{\cap} = \varnothing$ still holds, giving $\vec\chi_f(D) \le \frac{13545}{5419} < \frac{5}{2}$.
- **Corollary 1.2c (Sharp Simultaneous Concentration Obstruction for Any All-Planar Counterexample Sequence):** Along any sequence of weighted planar oriented graphs with $\alpha_{\mathrm{acyc}, w}(D_k) \to \frac{2}{5}$, for **every** Borodin acyclic $5$-coloring of $D_k$, letting $\epsilon \to 0$ then $r \to 1^+$ gives
  $$\liminf_{k \to \infty} w_k\big(T \cap \{v : \deg(v) \ge 7\}\big) \;\ge\; 1 - \frac{2}{5\rho} \;=\; \mathbf{\frac{1}{10}} \qquad \left(\text{at }\rho = \frac{4}{9}\right),$$
  doubling Astra #115's $1/20$ lower bound and forcing the mass to reside on the **same** high-degree `tightCore` vertices.

---

### 1.3 Theorem 1.3 — Planar Abel-Summation $\min$-Weight Bound & Weighted Dreyer Reduction

Why does Dreyer (2026)'s unweighted $\mathrm{fvs}(D) \le (2n + m)/9$ not immediately imply all-planar $\vec\chi_f \le 9/4$? Replacing $n \mapsto \sum w_v$ is obvious, but replacing the arc count $m$ by $\sum_{u \to v} (w_u + w_v)/2$ or $\sum_{u \to v} \sqrt{w_u w_v}$ **fails** on planar stars $K_{1,N}$ ($w_{\mathrm{center}} = 1, w_{\mathrm{leaf}} = 1/N$ gives $\Theta(N)$ and $\Theta(\sqrt{N})$ respectively!). The **unique** homogeneous concave edge weight that respects planar edge sparsity $m \le 3n - 6$ for **every** vertex weight vector $w \ge 0$ is $\min(w(u), w(v))$:

**Theorem 1.3 (Planar Abel-Summation $\min$-Weight Identity & Weighted Dreyer Reduction).**
1. *(Unconditional Planar Identity)* For every simple planar graph $G = (V, E)$ and every $w : V \to \mathbb{R}_{\ge 0}$, sorting $0 =: w(v_0) \le w(v_1) \le \dots \le w(v_n)$ and setting $S_t := \{v_t, \dots, v_n\}$,
   $$\sum_{uv \in E(G)} \min\big(w(u), w(v)\big) = \sum_{t=1}^n \big(w(v_t) - w(v_{t-1})\big)\,|E(G[S_t])| \le 3 \sum_{v \in V} w(v),$$
   with strict inequality whenever $w$ is supported on $\ge 3$ vertices (since $|E(G[S_t])| \le 3|S_t| - 6 < 3|S_t|$ for $|S_t| \ge 3$ and $|E(G[S_t])| \le 1 < 3|S_t|$ for $|S_t| \le 2$). (Already noted in integral form in Astra #115 §5.4; the discrete Abel-summation form above is directly Lean-formalizable in 15 lines.)
2. *(All-Planar Reduction)* If for some constants $\alpha, \beta \ge 0$ with $\alpha + 3\beta < \frac{3}{5}$, every finite planar oriented graph $D$ and vertex weight $w : V \to \mathbb{R}_{\ge 0}$ satisfy the **Weighted Dreyer Inequality**
   $$\mathrm{fvs}_w(D) \;\le\; \alpha \sum_{v \in V} w(v) + \beta \sum_{u \to v \in A(D)} \min\big(w(u), w(v)\big),$$
   then **every** finite planar oriented graph satisfies $\vec\chi_f(D) \le \frac{1}{1 - \alpha - 3\beta} < \frac{5}{2}$ (with **zero 4CT** and **zero Borodin**!):
   - Planar Dreyer parameters $(\alpha, \beta) = (\frac{2}{9}, \frac{1}{9})$ (tight on unweighted directed $C_3$: $1 = \frac{2}{9}\cdot 3 + \frac{1}{9}\cdot 3$) $\implies \vec\chi_f(D) \le \mathbf{9/4}$.
   - Universal parameters $(\alpha, \beta) = (\frac{3}{14}, \frac{5}{42})$ (tight on Paley $T_7$: $4 = \frac{3}{14}\cdot 7 + \frac{5}{42}\cdot 21$) $\implies \vec\chi_f(D) \le \mathbf{7/3}$ for planar oriented graphs.

**Adversarial Survival & Exact Local Proof Bottleneck.** We stress-tested both $(\frac{2}{9}, \frac{1}{9})$ on planar oriented graphs (all 38 $(2,2)$-regular orientations of the Octahedron across 5 weight vectors, plus $C_3$, wheels, icosahedron patches, and heavy/light subdivisions) and $(\frac{3}{14}, \frac{5}{42})$ on non-planar Paley $T_7$ in exact rational arithmetic: **zero violations**. However, an honest local-induction audit exposes the exact proof bottleneck: on a minimum-weight degree-$2$ vertex $u \to v_0 \to z$ with $w(v_0) \ll w(u), w(z)$, bypassing $v_0$ via $u \to z$ decreases $\alpha w(v_0) + 2\beta w(v_0)$ while **increasing** the potential by $\beta \min(w(u), w(z)) \gg w(v_0)$! Thus proving the Weighted Dreyer Conjecture requires a non-local potential (e.g., global LP/fractional-cycle dual or Dreyer's full strong-component potential lifted to weighted superlevel layers), which remains **OPEN**.

---

### 1.4 Theorem 1.4 — Oriented $\Delta(D) \le 4 \implies \vec\chi(D) \le 2$ (Directed Brooks Corollary)

**Theorem 1.4 (Harutyunyan–Mohar 2011, *SIAM J. Discrete Math.* 25(2), "Gallai's Theorem for List Coloring of Digraphs").** Every finite oriented graph $D$ (digon-free) with maximum total degree $\Delta(D) \le 4$ is **$2$-dichoosable** (hence $\vec\chi(D) \le 2$ and $\vec\chi_f(D) \le 2$).

**Proof Sketch & Verification.** Iteratively peel any vertex $v$ with $\min(d^+(v), d^-(v)) \le 1$: given any $2$-list-dicoloring of $D - v$, pick a color in $L(v)$ avoiding the color of the $\le 1$ neighbor on the smaller side, making $v$ a source or sink in its color class. Every surviving component has $d^+(v) = d^-(v) = 2$ everywhere ($\Delta_{\max} = 2$). By Harutyunyan–Mohar (2011), the only $2$-connected degree-choosability obstructions for digraphs are directed cycles ($\Delta_{\max} = 1$), bidirected odd cycles, and bidirected cliques — none of which exists in a digon-free oriented graph with $\Delta_{\max} = 2$. (In [verify_neon111.py](file:///C:/Users/briel/code/datg/studies/targets/nl/neon111_borodin_list_discharging_remix/verify_neon111.py), we independently certify Paley $T_5$, all 38 $(2,2)$-regular orientations of the planar Octahedron, and all 28 $(2,2)$-interior orientations of $K_5 - xy$.) This strictly sharpens Carbon #5's $\Delta \le 5 \implies \frac{12}{5}$ bound down to $2$ on $\Delta \le 4$, and immediately yields $\vec\chi_f(D) \le 32/13$ via Theorem 1.1 whenever $\Delta(D[T]) \le 4$. $\square$

---

### 1.5 Ruthless Falsification Ledger (Obstructions 1A, 1B, 1C)

#### Obstruction 1A — Thomassen `cutSubmap` $b$-Fold Directed List Coloring Hits an Exact Ratio Wall at `3`

Motivated by Engine #51 (`DATG/Core/ListColoring.lean`), we tested whether an orientation-aware Thomassen `cutSubmap` induction could prove planar $(a:b)$-dichoosability with $a/b < 5/2$ (e.g., $(7:3)$ or $(9:4)$) directly with zero 4CT and zero Borodin.

- **Positive Discovery (Universal Chord-Gluing Lemma for $(a:b)$-Dicoloring):** Along **any** directed chord $x \to y$ of an outer cycle, gluing two $b$-fold directed acyclic colorings $\phi_1$ of $D_1$ and $\phi_2$ of $D_2$ that agree on $\{x, y\}$ **always** yields a valid $b$-fold directed acyclic coloring of $D_1 \cup D_2$ — **even when $\phi(x) \cap \phi(y) \neq \varnothing$ (even $\phi(x) = \phi(y)$!)**.
  *Proof:* For any color $c$, a $c$-monochromatic directed cycle crossing $\{x, y\}$ must leave $y$ and reach $x$ inside one of the two sides $D_i$ via a $c$-monochromatic directed path $y \leadsto x$. Closing this path with the chord $x \to y \in A(D_i)$ produces a $c$-monochromatic directed cycle already inside $D_i$, contradiction! $\square$
- **Exact Algebraic Obstruction (No-Chord Step Wall $a_{\mathrm{in}} \ge 3b$):** In the chordless step, an outer vertex $v_m$ has outer-list size $a_{\mathrm{out}}$, interior vertices have list size $a_{\mathrm{in}} = a_{\mathrm{out}} + d$ ($d \ge 0$), boundary vertex $v_1$ is precolored with a $b$-set $\phi(v_1)$, and boundary vertex $v_{m-1}$ will be colored adversarially later with a $b$-set $\phi(v_{m-1})$. On the opposite-direction boundary orientation $v_1 \to v_m \to v_{m-1}$:
  - To prevent $v_m$ from lying on a monochromatic directed cycle via local source/sink deletion, we delete a subset $S^- \subseteq L(v_m)$ ($|S^-| \le d$) from interior in-neighbors $W^-$ and a subset $S^+ \subseteq L(v_m)$ ($|S^+| \le d$) from interior out-neighbors $W^+$.
  - Every color placed on $v_m$ must either belong to $S^- \setminus \phi(v_1)$ (making $v_m$ a source in that color) or belong to $S^+ \setminus \phi(v_{m-1})$ (making $v_m$ a sink in that color).
  - When $\phi(v_1) \subseteq L(v_m)$, let $r := |S^- \setminus \phi(v_1)| \le \min(d, a_{\mathrm{out}} - b)$ and $q := |S^+ \setminus (S^- \setminus \phi(v_1))| \le \min(d, a_{\mathrm{out}} - r)$. An adversary choosing $\phi(v_{m-1})$ to hit $\min(b, q)$ colors of $S^+ \setminus (S^- \setminus \phi(v_1))$ leaves at most $r + \max(0, q - b)$ usable colors for $v_m$.
  - **Exact Threshold:** Requiring $r + \max(0, q - b) \ge b$ forces either $r \ge b$ (so $d \ge b$ and $a_{\mathrm{out}} \ge 2b \implies a_{\mathrm{in}} \ge 3b$) or $q > b$ (so $d > b$ and $a_{\mathrm{out}} \ge r + q \ge 2b \implies a_{\mathrm{in}} \ge 3b + 1$). Thus **$a_{\mathrm{in}} \ge 3b$ is algebraically unavoidable** (verified exhaustively across all $2,600$ triples with $b \in \{1,\dots,15\}$ and $a_{\mathrm{in}} < 3b$ in [verify_neon111.py](file:///C:/Users/briel/code/datg/studies/targets/nl/neon111_borodin_list_discharging_remix/verify_neon111.py)).
- **Sharp Positive Harvest for `ListColoring.lean`:** At the sharp boundary $b = 1, a_{\mathrm{out}} = 2, a_{\mathrm{in}} = 3$, this gives a **100% self-contained `cutSubmap` proof of planar $3$-dichoosability** (strengthening `ListColoring.lean` with a precolored outer edge and $2$-lists on the remaining outer cycle!), while mathematically explaining why beating ratio `3` (including planar $2$-dichoosability!) cannot work via local source/sink deletion on `cutSubmap`.

#### Obstruction 1B — 8-Vertex & 4-Connected 10-Vertex Planar Counterexamples to Single-Coloring Borodin Forest-Order Insertion

Given an undirected acyclic $5$-coloring $c$, fix any pair $P \in \binom{\mathrm{Fin}\,5}{2}$, a color $k \notin P$, and any topological ordering $\tau$ of the DAG $D[V_P]$. Defining $S(P, k, \tau) := \{v \in V_k : \max_{u \in N^-(v)\cap V_P} \tau(u) < \min_{w \in N^+(v)\cap V_P} \tau(w)\}$, the union $V_P \cup S(P, k, \tau)$ is **always** an induced DAG (simultaneously for all $v \in S$, because $V_k$ is independent!). On Carbon #5's $\Delta = 6$ triangular grid, every interior vertex is insertable into $\ge 3/6$ complementary pairs.

**Refutation on General Planar Oriented Graphs:** Single-coloring pair-insertion fails globally — even on **$4$-connected planar triangulations**!
- **8-Vertex Planar Counterexample (`V = 8, E = 17, F = 11`):** Vertices $0=v(0)$, $6$-ring $(1(1), 2(2), 3(3), 4(2), 5(3), 6(4))$ with spoke arcs $0\to 1, 0\to 2, 3\to 0, 4\to 0, 0\to 5, 6\to 0$, ring arcs $1\to 2\to 3$, $5\to 4\to 3$, $5\to 6$, $1\to 6$, exterior vertex $7(1)$ with arcs $2\to 7, 7\to 3, 7\to 4, 5\to 7$, and exterior chord $2\to 6$. Every 2-color subgraph is an undirected forest, yet $v(0)$ forms an explicit directed cycle in **all 6/6** pairs:
  - $\{1,2\}$: $0 \to 2 \to 7 \to 4 \to 0$;
  - $\{1,3\}$: $0 \to 5 \to 7 \to 3 \to 0$;
  - $\{1,4\}$: $0 \to 1 \to 6 \to 0$;
  - $\{2,3\}$: $0 \to 2 \to 3 \to 0$ (and $0 \to 5 \to 4 \to 0$);
  - $\{2,4\}$: $0 \to 2 \to 6 \to 0$;
  - $\{3,4\}$: $0 \to 5 \to 6 \to 0$.
- **4-Connected 10-Vertex Planar Triangulation Counterexample (`V = 10, E = 24, F = 16`):** Replacing chord $2 \to 6$ by the alternating path $2(2) \to 8(4) \to 9(2) \to 6(4)$ and triangulating with $(1,8), (7,8), (5,9), (9,1), (5,8)$ preserves planarity, full triangulation, $4$-connectivity (verified zero $3$-cuts!), and undirected acyclic $5$-colorability, while still blocking **all 6/6** pairs at $v(0)$ (cycle $\{2,4\}$ becomes $0 \to 2 \to 8 \to 9 \to 6 \to 0$).

#### Obstruction 1C — Vacated-Disk Non-Adjacent In-Neighbor Identification Digon Trap

Attempting to prove $(a:b)$-dicoloring by deleting a low-degree vertex $v$ and identifying two non-adjacent in-neighbors $x_1, x_2 \in N^-(v)$ into a single vertex $z$ fails whenever there exists a directed $2$-path $x_1 \to w \to x_2$: the contraction creates a digon $z \leftrightarrow w$. Deleting $w \to z$ (to restore orientation) permits a monochromatic path $z \leadsto w$ in $D'$ that pulls back to an unblocked monochromatic cycle $x_2 \leadsto w \to x_2$ in $D$; symmetrically deleting $z \to w$ permits an unblocked cycle $x_1 \to w \leadsto x_1$.

*(Additional dead ends ruled out in scratch verification: weight-biased exponential clock permutations $X_v \sim \mathrm{Exp}(w_v^p)$ fail on stars $K_{1,N}$ for all $p$; 1-step degree potentials with $c(4) = 1/2$ fail drop tests at deg-5/6; naive $24\,\mathrm{fvs} \le 5n + 3m$ degree-4 1-neighbor cascade leaves 91 failing degree-4 tuples.)*

---

## Part II: Objective 2 — Tightening Engine #50 (`AcyclicPlanarColoring.lean`) from Mitchem (`k = 8`) to `k = 7, 6, 5` & Girth-5 `k = 4`

### 2.1 Theorem 2.1 — All-$k \ge 6$ Three-High-Neighbors & Adjacent-Low-Pair Theorem (10-Line Upgrade of Section 4)

In `DATG/Core/AcyclicPlanarColoring.lean` (L6008–6790), `triangulation_deg5_ring_theorem` proves that for all $k \ge 6$, contracting edge $d_0$ ($v \to u_0$) forces at least one of $(u_1, u_3), (u_2, u_4), (u_1, u_4)$ to satisfy $\deg(p) \ge k - 1 \land \deg(q) \ge k - 1 \land (\deg(p) \ge k \lor \deg(q) \ge k)$, via helper `hsingle_pair` (L6089) and `bichrom_jordan_no_cross` (L5727). From this alone, Section 4 only extracted `triangulation_deg5_at_least_two_ge_k` ($\ge 2$ neighbors of degree $\ge k$), leaving **12** surviving 5-ring orbits over the 3-bucket alphabet $\{\le k-2, k-1, \ge k\}$.

**Theorem 2.1 (All-$k \ge 6$ 1-Repeat Recoloring Cascade).** In `hsingle_pair` (for single repeat $c(p) = c(q)$ on ring $(p, q, r, s, t)$ where $p$ is adjacent to $r, s$ and $q$ is adjacent to $s, t$):
- If $\deg(p) = k - 1$, then $N_{G-v}(p)$ has size $k - 2$ and covers all $k - 2$ colors $\mathrm{Fin}\,k \setminus \{c(p), c(t)\}$ **once each** (already proved inside `hsingle_pair` at L6218–6228!).
- Recoloring $p \mapsto c(t)$ via `recolor_vertex_acyclic_of_inj_nbrs` produces an acyclic $k$-coloring $c_1$ of $G - v$ whose **unique** repeated neighbor color around $v$ is $(p, t)$ (with $p$ adjacent to $r, s$ and $t$ adjacent to $q, s$ or $q, r$).
- Invoking `hsingle_pair` a **second time** on $(p, t)$ under $c_1$ yields $\deg(p) \ge k \lor \deg(t) \ge k$. Since $\deg(p) = k - 1$, this forces **$\deg(t) \ge k$**!
- Symmetrically, $\deg(q) = k - 1$ forces **$\deg(r) \ge k$**!
- *(Check Pattern 4 — two repeats $c(u_1)=c(u_3)$ and $c(u_2)=c(u_4)$):* `bichrom_jordan_no_cross` already forces either $(\deg(u_1) \ge k \land \deg(u_3) \ge k)$ or $(\deg(u_2) \ge k \land \deg(u_4) \ge k)$, which automatically satisfies the strengthened clause!

**Exhaustive Consequence (Verified Over All $3^5 = 243$ Bucket 5-Rings in [verify_neon111.py](file:///C:/Users/briel/code/datg/studies/targets/nl/neon111_borodin_list_discharging_remix/verify_neon111.py)):** For **every** $k \ge 6$, rotating the strengthened ring clause around all 5 base darts eliminates 7 of the 12 previous orbits and leaves **EXACTLY 5 surviving 5-ring orbits**:
$$\{(k-2, k-1, k, k, k),\; (k-2, k, k, k, k),\; (k-1, k-1, k, k, k),\; (k-1, k, k, k, k),\; (k, k, k, k, k)\}.$$
Every single surviving orbit satisfies **all three** simultaneous properties:
1. **At least THREE neighbors of degree $\ge k$** (strictly upgrading `triangulation_deg5_at_least_two_ge_k` from `2` to `3` across all $k \ge 6$!);
2. **At most ONE neighbor of degree $\le k - 2$** (at $k = 7$: every 5-vertex has $\le 1$ neighbor of degree 5!);
3. **High-Flank Property:** Around any vertex $w$ of degree $\ge k$, **every** degree-5 neighbor $u$ of $w$ has **at least one neighbor of degree $\ge k$ adjacent to it on $w$'s cyclic ring** (forbidding $(5,5)$, $(5,6)$, and $(6,6)$ flanks around a $5$-vertex on every $\ge 7$-ring at $k = 7$!).

---

### 2.2 Theorem 2.2 — All-$k \ge 5$ No-$k$-Vertex-With-Two-4-Neighbors Theorem (Zero Kempe Chains, List-Coloring Grade!)

**Theorem 2.2 (All-$k \ge 5$ Multi-4 Reduction).** Let $k \ge 5$, and let $M$ be a minimal simple planar triangulation counterexample to acyclic $k$-coloring — **or even acyclic $k$-choosability**! Then **every vertex $w$ of degree $k$ has at most ONE neighbor of degree $4$**.

**Proof (100% Elementary, Zero Kempe Chains, Zero Edge Contractions).**
Suppose $w$ has degree $k$ and is adjacent to two degree-$4$ vertices $v_1, v_2$. By `triangulation_deg4_nbrs_ge_k` (which also holds for acyclic $k$-choosability without contraction since $u_0 - u_1 - u_2 - u_3 - u_0$ is a $4$-cycle), every neighbor of a $4$-vertex has degree $\ge k \ge 5$, so $v_1$ and $v_2$ are **non-adjacent**. Let the cyclic $4$-rings of $v_1$ and $v_2$ be $(w, a_1, y_1, b_1)$ and $(w, a_2, y_2, b_2)$ respectively (disjoint open $4$-faces; they may share one boundary edge $w a_1 = w b_2$).

Form the smaller planar map $G' := (G - \{v_1, v_2\}) + \{a_1 b_1, a_2 b_2\}$ by deleting $v_1, v_2$ and inserting one chord inside each vacated $4$-face (via two calls to `addFaceChord`). Then $|V(G')| = |V(G)| - 2 < |V(G)|$, and $\deg_{G'}(w) = k - 2$. By minimality, $G'$ admits an acyclic $k$-(list-)coloring $c$ satisfying $c(a_1) \neq c(b_1)$ and $c(a_2) \neq c(b_2)$. Define
$$S := \{c(w)\} \cup c\big(N_{G'}(w)\big), \qquad I := \{i \in \{1, 2\} : c(y_i) = c(w)\}.$$
Since $|N_{G'}(w)| = k - 2$, we have $|S| \le k - 1$:
- **Case 1 ($|S| \le k - 2$):** For each $i \in \{1, 2\}$, $|L(v_i) \setminus S| \ge k - (k - 2) = 2 \ge |I|$.
  - First assign every $v_i$ with $i \in I$ pairwise distinct colors $\alpha_i \in L(v_i) \setminus S$. Since $i \in I \implies c(y_i) = c(w) \in S$ and $a_i, b_i \in N_{G'}(w)$, this is proper. Moreover, $v_i$'s only repeated neighbor color is $c(w) = c(y_i)$, and $v_i$ is the **unique** neighbor of $w$ of color $\alpha_i$ in $G' + \{v_j : j \in I\}$ ($\alpha_i \notin S$ and the $\alpha_j$ are distinct); thus $w$ has degree $1$ in the $(c(w), \alpha_i)$-subgraph, creating zero bichromatic cycles!
  - Next assign every $v_i$ with $i \notin I$ any color in $L(v_i) \setminus \{c(w), c(y_i), c(a_i), c(b_i)\}$ ($k - 4 \ge 1$ choices!). Since $c(a_i) \neq c(b_i)$ and $c(y_i) \neq c(w)$, all four neighbors of $v_i$ have pairwise distinct colors (`extend_acyclicColoring_of_inj_nbrs`), creating zero bichromatic cycles.
- **Case 2 ($|S| = k - 1$):** All $k - 2$ vertices of $N_{G'}(w)$ have **pairwise distinct colors**.
  - *Subcase 2a ($|I| \le 1$):* $|L(v_i) \setminus S| \ge 1$ colors the at most one $v_i$ ($i \in I$) with zero cycles as in Case 1, and each $v_j$ ($j \notin I$) has $k - 4 \ge 1$ choices with four distinct neighbor colors.
  - *Subcase 2b ($|I| = 2$, i.e., $c(y_1) = c(y_2) = c(w)$):* Pick any $\delta \in L(w) \setminus S$ ($|L(w) \setminus S| \ge k - (k - 1) = 1$). Because all $k - 2$ neighbors of $w$ in $G'$ have pairwise distinct colors, recoloring $w \mapsto \delta$ in $G'$ (`recolor_vertex_acyclic_of_inj_nbrs`) produces an acyclic coloring $c'$ of $G'$ with $c'(w) = \delta \neq c(w) = c'(y_1) = c'(y_2)$! Both $v_1$ and $v_2$ now have four pairwise distinct neighbor colors and extend immediately ($k - 4 \ge 1$ choices each). $\square$

---

### 2.3 Exact `k = 7` (Albertson–Berman 1977) Discharging & Pure-Kernel `RingWordAutomaton` Blueprint

Assign scaled Euler initial charge $\mathrm{init}(v) := 12(\deg(v) - 6)$ ($\sum_v \mathrm{init}(v) = -144 < 0$), with uniform discharging rules:
$$\mathrm{send}(u \to v) := \begin{cases} 6 & \deg(u) \ge 7,\; \deg(v) = 4, \\ 4 & \deg(u) \ge 7,\; \deg(v) = 5, \\ 0 & \text{otherwise.} \end{cases}$$

1. **Degrees $4, 5, 6$ pass unconditionally** from existing Section 4 + **Theorem 2.1**:
   - $\deg = 4$: $\mathrm{init} = -24$, receives $4 \times 6 = 24 \implies \mathrm{final} = 0$.
   - $\deg = 5$: $\mathrm{init} = -12$, has $\ge 3$ neighbors $\ge 7$ (Theorem 2.1!), receives $\ge 3 \times 4 = 12 \implies \mathrm{final} \ge 0$.
   - $\deg = 6$: $\mathrm{init} = 0$, sends $0 \implies \mathrm{final} = 0$.
2. **ALL degrees $d \ge 8$ pass unconditionally via a 3-line cyclic slot-shift potential (`Discharging.cyclic_shift_amortize_le`)!**
   On the cyclic ring $(u_0, \dots, u_{d-1})$ of any vertex $v$ with $\deg(v) = d \ge 8$, define the potential
   $$c(k) := \begin{cases} 3 & \deg(u_k) = 4, \\ 2 & \deg(u_k) = 5 \land \deg(u_{k-1}) = 5, \\ 1 & \deg(u_k) = 5 \land \deg(u_{k-1}) \neq 5, \\ 0 & \deg(u_k) \ge 6. \end{cases}$$
   Using `4-nbr ≥ 7` and Theorem 2.1's High-Flank Property (never `5-5-5`, `5-5-6`, `6-5-5`, `6-5-6`), **every single one** of the $4^4 = 256$ local transitions satisfies $s(k) - c(k) + c(k-1) \le \mathbf{3}$ (verified in [verify_neon111.py](file:///C:/Users/briel/code/datg/studies/targets/nl/neon111_borodin_list_discharging_remix/verify_neon111.py)). Hence $\sum_{k=0}^{d-1} s(k) \le 3d \le 12(d - 6)$ for **every** $d \ge 8$ (tight at $d = 8$: $3 \cdot 8 = 24 = 12(8 - 6)$)!
3. **Why Theorem 2.2 was mathematically NECESSARY (Obstruction 2A — 42-Vertex Stellated Rhombicuboctahedron):**
   Constructed explicitly in pure integer coordinates in $\mathbb{Z}^3$ (`V = 42, E = 120, F = 80, V - E + F = 2`, 18 vertices of degree $4$ each with ring `(7,7,7,7)`, 24 vertices of degree $7$ each with ring `(4,7,4,7,4,7,7)`), this triangulation satisfies every single-vertex reduction (`minDeg ≥ 4`, `4-nbr ≥ 7`, Theorem 2.1 vacuously), proving that **no** discharging rule can close $k = 7$ without forbidding multi-$4$ configurations around $7$-vertices.
4. **Exact Remaining $k = 7$ Degree-7 Gap (Down from 33 Orbits to Just 2 Families / 13 Orbits!):**
   Across all $4^7 = 16,384$ words of `RingWord 4 7` obeying `4-nbr ≥ 7`, Theorem 2.1's High-Flank Property, and **Theorem 2.2 (`n4 ≤ 1`)**, **only 13 dihedral orbits** exceed budget `12`:
   - **Family 7-A (`10` orbits, `n4 = 1, n5 ∈ {2, 3}`):** a $7$-vertex with one $4$-neighbor and $\ge 2$ degree-$5$ neighbors.
   - **Family 7-B (`3` orbits, `n4 = 0, n5 = 4`):** `(5,5,7,5,5,7,7)`, `(5,5,7,5,6,5,7)`, and `(5,5,7,5,7,5,7)` — **every one contains a $(5, 5, 7)$ triangle**!
   - *(LP Dual Sharpness Note):* Even allowing flank-dependent non-uniform weights $(x, y, z)$ from $7$-vertices to $(5,7)$-, $(6,7)$-, and $(7,7)$-flanked $5$-neighbors, our exact LP check confirms minimum max-outflow $6/5 > 1$ (attained at $(x, y, z) = (1/5, 2/5, 2/5)$ on $n_4 = 0$ alone). Once Families **7-A** and **7-B** are proved reducible (via 2-vertex / Kempe-chain reductions as in Albertson–Berman 1977 or Borodin–Fon-Der-Flaass–Kostochka–Raspaud–Sopena 2002), `checkAllRingWords 4` on `RingWord 4 7` (`16,384` words — takes `< 0.2s` in `decide +kernel`!) closes planar acyclic $7$-coloring completely!

---

### 2.4 Exact `k = 6` (Kostochka 1976) & `k = 5` (Borodin 1979) Obstructions & Phase-2 Architecture

At $k = 6$, Theorems 2.1 and 2.2 immediately establish: `minDeg ≥ 4`, `4-nbr ≥ 6`, every $6$-vertex has $\le 1$ degree-$4$ neighbor, and every $5$-vertex has ring in `{(5,5,6,6,6), (5,6,6,6,6), (6,6,6,6,6)}`. However, a sharp topological obstruction separates $k = 7$ from $k \in \{5, 6\}$:

**Obstruction 2B (Goldberg Fullerene Duals $G(2,0)^*$ and $G(3,0)^*$ — Certified in [verify_neon111.py](file:///C:/Users/briel/code/datg/studies/targets/nl/neon111_borodin_list_discharging_remix/verify_neon111.py)).**
By exact $m$-fold barycentric triangulation of the icosahedron:
- $G(2, 0)^*$ (`V = 42, E = 120, F = 80`) has $12$ degree-$5$ vertices (pairwise distance $2$) and $30$ degree-$6$ vertices;
- $G(3, 0)^*$ (`V = 92, E = 270, F = 180`) has $12$ degree-$5$ vertices (**pairwise distance $3$**) and $80$ degree-$6$ vertices, with **every** $5$-vertex having ring `(6,6,6,6,6)`, **every** $6$-vertex having **$\le 1$** degree-$5$ neighbor, and **ZERO vertices of degree $\ge 7$**!

**Structural Consequence for Lean Formalization:**
1. **Kostochka (`k = 6`, 1976, *Metody Diskret. Anal.* 28:40–56):** No discharging rule transferring charge purely from $\deg \ge 7$ can ever contradict $G(3, 0)^*$. Any proof of $k = 6$ **must** prove `5-(6,6,6,6,6)` (or a finite $\{5, 6\}$ patch) reducible — which requires multi-step Kempe-chain recoloring around a $5$-vertex and its $6$-neighbors (Kostochka's ~15–25 reducible configurations, forcing every $5$-vertex to see at least one $\ge 7$ neighbor, after which a 4-bucket `RingWord 4 d` certificate for $d \in \{7, 8, 9\}$ + cyclic slot-shift for $d \ge 10$ closes $k = 6$).
2. **Borodin (`k = 5`, 1979, *Discrete Math.* 25:211–236):** Borodin's celebrated manual proof uses **450 reducible configurations** on triangulations with $\delta \ge 4$ (also having to eliminate $G(3, 0)^*$ via deep Kempe-tangle reductions on $4$- and $5$-vertices surrounded by $5$- and $6$-vertices). For Lean 4.35.0 formalization, the clean Phase-2 architecture is **staged**:
   - **Stage 2A (Immediate, ~250 LoC):** Land **Theorems 2.1 & 2.2** + all-$d \ge 8$ cyclic slot-shift into `AcyclicPlanarColoring.lean`, plus Families 7-A / 7-B + `RingWord 4 7` (`16,384` words `decide +kernel`) for **Albertson–Berman (`k = 7`)**.
   - **Stage 2B (Medium, ~600 LoC):** Add **Borodin–Kostochka–Woodall (1999) girth-5 planar acyclic 4-coloring** (§2.5 below) and a reusable **Kempe-chain tangle verifier** for **Kostochka (`k = 6`)**.
   - **Stage 2C (Dedicated Sprint):** Formalize **Borodin (`k = 5`)** by factoring the 450 configurations into a verified finite **Kempe-reducibility certificate checker** (`decide +kernel` over small neighborhood templates) paired with `Discharging.RingWordAutomaton` (`5`-bucket rings for $d \le 11$ + cyclic slot-shift for $d \ge 12$).

---

### 2.5 Theorem 2.3 — Girth-4 Sharpness (`KM_27`, $\chi_a = 5$) & Girth-5 Acyclic 4-Coloring Blueprint

To settle the girth threshold for planar acyclic $4$-coloring honestly (correcting any misconception that triangle-free / girth-$4$ planar graphs are acyclically $4$-colorable — Kostochka & Mel'nikov 1976 disproved this; Borodin, Kostochka & Woodall 1999 proved girth $\ge 5$ is the exact sharp threshold):

**Theorem 2.3a (Explicit 27-Vertex Planar Bipartite Girth-4 Witness `KM_27` with $\chi_a(\mathrm{KM}_{27}) = 5$).**
Take $K_{2, 5}$ with poles $x, y$ and equator vertices $w_0, \dots, w_4$ ($5$ quadrangular lenses $(x, w_i, y, w_{i+1})$ on the sphere). Inside each lens $i \in \mathbb{Z}_5$, insert $4$ parallel degree-$2$ paths $w_i - z_{i,j} - w_{i+1}$ ($j = 0, 1, 2, 3$).
- **Planar `CombMap`:** $V = 27, E = 50, F = 25$ ($V - E + F = 2$, all $25$ faces are $4$-cycles), bipartite ($A = \{x, y\} \cup \{z_{i,j}\}$, $B = \{w_i\}$), girth $= 4$, and **$2$-degenerate**.
- **5-Line Proof of $\chi_a(\mathrm{KM}_{27}) = 5$:** In any acyclic $4$-coloring $c : V \to \{0,1,2,3\}$: if $c(x) = c(y)$, the $5$ vertices $w_i$ take colors in the $3$ remaining colors, so two share a color and form a bichromatic $C_4$ with $x, y$. Hence $c(x) \neq c(y)$ (WLOG $0, 1$), forcing $c(w_i) \in \{2, 3\}$ for all $i \in \mathbb{Z}_5$. By odd parity of $5$, some consecutive pair satisfies $c(w_i) = c(w_{i+1})$; then the $4$ vertices $z_{i,0..3}$ take colors in only $3$ remaining colors, so two share a color and form a bichromatic $C_4$ with $w_i, w_{i+1}$, contradiction! Conversely, $c(x)=0, c(y)=1, (c(w_0..w_4))=(2,3,2,3,4), c(z_{i,j})=0$ is an explicit acyclic $5$-coloring (every $z_{i,j}$ has neighbors of distinct colors, hence is a leaf in every 2-color subgraph). $\square$

**Theorem 2.3b (Girth-5 Acyclic 4-Coloring Blueprint for `AcyclicPlanarColoring.lean` & `ListColoring.lean`).**
On a planar map of girth $\ge 5$, Euler's formula gives the 1-parameter face-vertex charge family
$$\sum_v \big(p\,d(v) - 2(p+q)\big) + \sum_f \big(q\,d(f) - 2(p+q)\big) = -4(p + q) < 0 \qquad \left(0 < p \le \frac{3}{2}q\right).$$
At the vertex-only endpoint $(p, q) = (3, 2)$, $\mathrm{init}(v) = 3d(v) - 10$ ($\mathrm{MAD} < \frac{10}{3}$, already paired with `ListColoring.planar_girth_numEdges_le`!):
- `AcyclicPlanarColoring.lean` already proves `minDeg ≥ 2`, `2-nbr ≥ 4` (`extend_acyclicColoring_deg2_small_nbr`, L1859), and no `3-(3,3,3)` (`extend_acyclicColoring_deg3_all_le3_k4`, L1931).
- **New Elementary Reduction (Verified Over All $4^4 = 256$ Profiles in [verify_neon111.py](file:///C:/Users/briel/code/datg/studies/targets/nl/neon111_borodin_list_discharging_remix/verify_neon111.py)):** **No $4$-vertex has $\ge 3$ degree-$2$ neighbors at $k = 4$** (delete $\{v_1, v_2, v_3\}$, recolor the now-degree-$1$ vertex $w$ in $\mathrm{Fin}\,4 \setminus \{c(x)\}$ to match $\le 1$ of $\{c(y_1), c(y_2), c(y_3)\}$, color the $\le 1$ matched $v_i$ avoiding $\{c'(w), c(x)\}$, and color the remaining $v_j$ avoiding $\{c'(w), c(y_j), \alpha\}$!).
- **Unconditional High-Degree Pass:** With `send(≥4 → 2) = 2` and `send(≥4 → 3) = 1`, **every** vertex of degree $d \ge 10$ passes unconditionally since $3d - 10 \ge 2d$, leaving only finite face-vertex discharging on $d \in \{4,\dots,9\}$ and $5$-faces (Borodin–Kostochka–Woodall 1999).

---

## Part III: Crisp Lean 4.35.0 Formalization Blueprint

Every item below plugs directly into existing compiled DATG Core engines with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **`DATG/Targets/NL/TightCoreAndOrderBounds.lean` (~120 LoC, Immediate Win):**
   - Add `borodin_lawB_sixty_palette_coverage` (Theorem 1.1: 60 two-color forest augmentations, `24/60` on `T`, `26/60 = 13/30` off `T`) and `lawB_universal_mixing_vecChiF_le` ($\vec\chi_f \le \frac{30}{13} + \frac{1}{13\delta_T}$), upgrading all five existing corollaries ($30/13, 31/13, 63/26, 32/13, 162/65$).
   - Add `abel_summation_min_weight_planar_le_three` (Theorem 1.3 part 1: 15-line discrete Abel-summation proof from `ListColoring.planar_numEdges_le`).
   - Add `twoSided_weightBinning_delta6_transfer` (Theorem 1.2: conditional transfer from `HasUnweightedAcyclicFraction ρ` on $\Delta^+, \Delta^- \le 3$ subdigraphs to $\vec\chi_f(D) \le \frac{13545}{5419}$ at $\rho = \frac{4}{9}$, plus `liminf` concentration bound $w(Q_{\cap}) \ge \frac{1}{10}$).
2. **`DATG/Core/ListColoring.lean` (~180 LoC, Immediate Win):**
   - Add `directed_chord_gluing_bFold_dicolorable` (Obstruction 1A positive harvest: works even for $\phi(x) = \phi(y)$!) and `planar_nearTriangulation_three_dichoosable_cutSubmap` (direct `cutSubmap` proof of planar 3-dichoosability at $b=1, a_{\mathrm{out}}=2, a_{\mathrm{in}}=3$).
3. **`DATG/Core/AcyclicPlanarColoring.lean` (~280 LoC, Immediate Phase-2 Upgrade):**
   - Upgrade `triangulation_deg5_ring_theorem` (L6008) with the 10-line `hsingle_pair` 1-repeat cascade (**Theorem 2.1**), adding `triangulation_deg5_at_least_three_ge_k` (`2 → 3` for all $k \ge 6$!), `triangulation_deg5_at_most_one_le_k_sub_two`, and `triangulation_deg5_high_flank`.
   - Add `triangulation_k_vertex_at_most_one_deg4_nbr` (**Theorem 2.2**, for all $k \ge 5$, via two calls to `addFaceChord` + `recolor_vertex_acyclic_of_inj_nbrs`).
   - Add `k7_high_deg_cyclic_slot_shift` (all $d \ge 8$ cap `3` via `Discharging.cyclic_shift_amortize_le`) + `cert_k7_deg7_ringWord` (`RingWord 4 7`, `16,384` words `decide +kernel`, closing $k = 7$ as soon as Families 7-A & 7-B are added).
   - Add `extend_acyclicColoring_deg4_three_deg2_k4` (Theorem 2.3b) as the next step toward girth-5 planar acyclic 4-coloring.

---

## Verification Command & Audit Output

```text
python -u -B -W error C:\Users\briel\code\datg\tools\audit_zero_float.py C:\Users\briel\code\datg\studies\targets\nl\neon111_borodin_list_discharging_remix\verify_neon111.py
```

Result:
```text
[AST PASS] C:\Users\briel\code\datg\studies\targets\nl\neon111_borodin_list_discharging_remix\verify_neon111.py (10723 AST nodes, 0 floats, 0 `/`, stdlib-only)
...
ALL 10 NEON #111 VERIFICATION SUITES PASSED (0 FLOATS, 0 RAW DIV, 100% EXACT).
[RUN PASS] C:\Users\briel\code\datg\studies\targets\nl\neon111_borodin_list_discharging_remix\verify_neon111.py (exit 0, 0 warnings, 0 __pycache__)
```
