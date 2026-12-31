**Honest Scorecard — `k = 3` In-Cycle Conjecture: STILL OPEN in full generality (ZERO counterexamples found; ALL-$N$ PROVED for triangle-free arc-dominated orientations with average out-degree $< 5$ `[McCuaig-free]`, ALL-$N$ PROVED for 4-out-regular arc-dominated common-center $\tau_\Delta \le 1$ `[McCuaig-free]`, Zero-Digon equivalence PROVED for general pure-in-cycle digraphs `[Uses McCuaig]`, and unconditional order ceilings $n \le 19$ / $n \le 25$ PROVED for arbitrary-low arc-dominated orientations `[Uses McCuaig]`). ALL-$N$ `MinCEK4` $\nu_\Delta = 3$: STILL OPEN (new all-$N$ zero-triangle earliest-arc, double-dominator cap, and DAG-source theorems). ALL-$N$ `MinCEK4` $\nu_\Delta = 1$: STILL OPEN (new all-$N$ off-$Y$ acyclicity and $C_Z$ external-predecessor constraints). ALL-$N$ `MinCEK4` $\nu_\Delta = 2$: STILL OPEN (new all-$N$ triangle-free residual contraction theorem). Bonus ALL-$N$ Theorem: 4-strong-connectivity & forbidden $K_{4,4}$ for all triangle-free `MinCEK4` (`g = 4, 5, 6`) `[McCuaig-free]`.**

# Directed Arithmetic Tensor Geometry · Neon 141 · Bermond–Thomassen $k = 4$ Siege, Round 5

## 1. Conventions, dependencies, and strict anti-Zeno scope

All digraphs are finite, simple, and loopless unless a complement is explicitly allowed to be empty. Opposite arcs $u \leftrightarrow v$ form a *digon* (a cycle of length $2$); an *orientation* has no digons. Write $O(v), I(v)$ for open out- and in-neighborhoods, $O(S) = \bigcup_{v \in S} O(v)$, $I(S) = \bigcup_{v \in S} I(v)$, $U(S) = \{z : S \subseteq O(z)\}$, and $M(v) = V \setminus (\{v\} \cup O(v) \cup I(v))$ for non-neighbors. Write $\nu(G)$ for the maximum number of vertex-disjoint directed cycles, $\tau(G)$ for the minimum size of a feedback vertex set, $\nu_\Delta(G)$ for the maximum number of disjoint directed triangles, and $\tau_\Delta(G)$ for the minimum size of a vertex set hitting all directed triangles. An orientation is *arc-dominated* if every arc $u \to v$ admits a common predecessor $p \in I(u) \cap I(v)$.

External baselines imported (all verified in earlier rounds):
* Ordinary BT $k = 3$ ($\delta^+ \ge 5 \implies \nu \ge 3$) and two-exception BT $k = 2$ ($\delta^+ \ge 2$ with at most two degree-$2$ vertices $\implies \nu \ge 2$) from `DATG/Targets/BT/ExactK3.lean` `[McCuaig-free]`.
* Round 4 §2 (`k = 2` In-Cycle Lemma, [Astra 137](../astra137_bt_k4_siege_round4/report.md)): every nonempty orientation $H$ with $\delta^+(H) \ge 2$ such that $H[I_H(w)]$ contains a cycle for every degree-$2$ vertex $w$ has $\nu(H) \ge 2$ `[Uses McCuaig Classification]`.
* Round 4 §§5–6 (Sharp Four-Exception Theorem `e_gen = e_ori = 4`): every nonempty loopless digraph with $\delta^+ \ge 4$ and at most $4$ vertices of out-degree $4$ has $\nu \ge 3$, yielding $|U(T)| \ge 5$ for every triangle $T$ and Two-Cycle Test (4) in `MinCEK4` `[Uses McCuaig Classification]`.
* Round 1 §2 / Round 2 §1 Target Count Lemma: in an oriented intercyclic $H$ of maximum out-degree $d \ge 3$ with acyclic $M$ and induced cycles $K_t \subseteq I_H(t)$ ($t \in M$), any feedback set of size $s \ge 1$ bounds $|M| \le (d - 2)s + 1$ `[McCuaig-free given s; s <= 3 Uses McCuaig 1993]`.

Every main result below is an **all-$N$ structural theorem** (or sharpness/falsification witness). Zero order-interval shaving is performed on `MinCEK4`. All deterministic certificates and controls are verified in [verify_neon141.py](verify_neon141.py).

---

## 2. Front 1: The `k = 3` In-Cycle Conjecture — Zero-Digon Equivalence & Obstruction Hierarchy

Recall the conjecture that directly closes the entire girth $g = 3$ case of unrestricted Bermond–Thomassen $k = 4$ (via $H = D - T$):
> **`k = 3` In-Cycle Conjecture:** *Every finite nonempty orientation $H$ with $\delta^+(H) \ge 4$ such that $H[I_H(w)]$ contains a directed cycle for every vertex $w$ of out-degree $4$ has $\nu(H) \ge 3$.*

### Theorem 1 (Zero-Digon Equivalence for General Pure-In-Cycle Digraphs) `[Uses McCuaig via Round 4 §2]`

*Let $H$ be any finite nonempty loopless digraph (allowing digons and arbitrarily many degree-$4$ vertices) with $\delta^+(H) \ge 4$ and $\nu(H) \le 2$. If $H[I_H(w) \setminus O_H(w)]$ contains a directed cycle for every vertex $w$ of out-degree $4$, then $H$ has **zero digons** (i.e., $H$ is an orientation).*

**Proof.** Since $\delta^+(H) \ge 4$ and $H$ is loopless, $|V(H)| \ge 5$.
1. *No two disjoint digons.* Suppose $ab$ and $cd$ are vertex-disjoint digons. Then $R = H - \{a, b, c, d\}$ is nonempty (as $|V(H)| \ge 5$) and acyclic (otherwise a cycle in $R$ together with $ab$ and $cd$ gives $\nu(H) \ge 3$). Let $s$ be a sink of the DAG $R$. All exits of $s$ lie in $\{a, b, c, d\}$, so $d^+_H(s) = 4$ and $O_H(s) = \{a, b, c, d\}$. Consequently $I_H(s) \setminus O_H(s) \subseteq R$ is acyclic, contradicting the pure-in-cycle hypothesis at $s$.
2. *No digon at all.* By Step 1, the digons of $H$ (viewed as $2$-element vertex subsets) pairwise intersect. Any nonempty pairwise intersecting family of $2$-sets either all share a common vertex $a$ (a star) or form the three edges of a triangle $\{a, b, c\}$ (checked exhaustively on $6$ vertices in [verify_neon141.py](verify_neon141.py)). In either case, choose a digon $ab$ (containing the center $a$ in the star case). Then $H' = H - \{a, b\}$ contains zero digons, so $H'$ is a nonempty orientation with $\delta^+(H') \ge 4 - 2 = 2$ and $\nu(H') \le 1$.
3. Every vertex $w \in V(H')$ with $d^+_{H'}(w) = 2$ must satisfy $d^+_H(w) = 4$ and $\{a, b\} \subseteq O_H(w)$. Hence
   $$I_{H'}(w) = I_H(w) \setminus \{a, b\} \supseteq I_H(w) \setminus O_H(w)$$
   contains a directed cycle. Applying Round 4 §2 (`k = 2` In-Cycle Lemma) to the orientation $H'$ yields two vertex-disjoint cycles in $H'$, which together with $ab$ give $\nu(H) \ge 3$, contradiction. $\square$

**Sharpness `[McCuaig-free]`.** Dropping $\setminus O_H(w)$ fails immediately on $K_5^{\leftrightarrow}$, which has $\delta^+ = 4$, $\nu = 2$, and cyclic $I(w) = K_4^{\leftrightarrow}$ at all five vertices, while $I(w) \setminus O(w) = \varnothing$.

### Theorem 2 (Structural Obstruction & Stability Hierarchy for `k = 3` In-Cycle)

Let $H$ be any counterexample to the `k = 3` In-Cycle Conjecture (orientation, $\delta^+(H) \ge 4$, cyclic $I_H(w)$ at every degree-$4$ vertex, $\nu(H) \le 2$), with low set $L = \{w : d^+_H(w) = 4\}$.

1. **(a) Sink-SCC strong reduction `[McCuaig-free]`.** Let $S$ be any sink strong component of $H$. Since no arcs leave $S$, $\delta^+(S) \ge 4$, so ordinary BT $k = 2$ ($\delta^+ \ge 3$) gives $\nu(S) \ge 2$. Since $\nu(H) \le 2$, $H - S$ is acyclic. Any cycle $C_w \subseteq I_H(w)$ for $w \in S \cap L$ must meet $S$, hence lies wholly inside $S$ because no arcs leave $S$. Thus $S$ is itself a strongly connected counterexample.
2. **(b) No feedback $4$-set ($\tau(H) \ge 5$) `[McCuaig-free]`.** Since $H$ is an orientation with $\delta^+(H) \ge 4$, $|V(H)| \ge 9$. If $F$ is a feedback set of size $\le 4$, then $H - F$ is a nonempty DAG; any sink $s$ of $H - F$ has $O_H(s) \subseteq F$, forcing $|F| = 4$, $O_H(s) = F$, $d^+_H(s) = 4$, and by orientation $I_H(s) \subseteq H - F$ acyclic, contradiction.
3. **(c) No double-hitting $5$-set `[McCuaig-free]`.** If $|P| = 5$ and every cycle meets $P$ in $\ge 2$ vertices, then for any $p \in P$, $H - (P \setminus \{p\})$ is a nonempty DAG. Any sink $s$ of this DAG has $O_H(s) = P \setminus \{p\}$, hence $d^+_H(s) = 4$ and $I_H(s) \subseteq H - (P \setminus \{p\})$ acyclic. This eliminates $K_5^{\leftrightarrow}$ and every oriented lift/subdivision/blowup of $K_5^{\leftrightarrow}$ (including Astra 137's $30$-vertex sharpness graph).
4. **(d) No $r$-hitting $(3r - 1)$-set for $r \in \{3, 4, 5\}$ (even without the in-cycle hypothesis!) `[McCuaig-free]`.** Suppose $|P| \le 3r - 1$ and every directed cycle in $H$ meets $P$ in at least $r$ vertices. Define the reachability digraph $R$ on $P$ by $u \to_R v$ iff $H$ has a directed path from $u$ to $v$ with all internal vertices outside $P$.
   * *Girth $\ge r$:* Any cycle of length $\ell < r$ in $R$ lifts to a closed walk in $H$ meeting $P$ in $\le \ell < r$ vertices, which contains a simple cycle meeting $P$ in $< r$ vertices, impossible. Thus $R$ is an orientation of girth $\ge r$.
   * *$\delta^+(R) \ge 4$:* For each $u \in P$, let $T_u = \{u\} \cup \{x \in V(H) \setminus P : u \leadsto x \text{ in } H - (P \setminus \{u\})\}$. Any cycle inside $T_u$ meets $P$ in $\le 1 < r$ vertex, so $T_u$ is a finite nonempty DAG. A sink $s$ of $T_u$ has $O_H(s) \subseteq O_R(u)$, hence $d^+_R(u) \ge d^+_H(s) \ge 4$.
   * *Contradiction for $r = 3, 4, 5$:*
     * $r = 3$: an orientation $R$ on $|P| \le 8$ vertices has average out-degree $\le 7/2 < 4$, impossible.
     * $r = 4$: a triangle-free orientation $R$ with $\delta^+(R) \ge 4$ has $|P| \ge 3 \cdot 4 + 1 = 13 > 11$ (Astra 136 §4, via the $48$-leaf $7$-point certificate re-verified in [verify_neon141.py](verify_neon141.py)).
     * $r = 5$: we prove in $5$ lines that any orientation $R$ of girth $\ge 5$ with $\delta^+(R) \ge 4$ has $|P| \ge 15 > 14$. Pick $v \in P$ with $d^-_R(v) \ge 4$ (exists by average degree), set $a = |O_R(v)| \ge 4$, $b = |I_R(v)| \ge 4$, and $S = O_R(O_R(v)) \setminus O_R(v)$ of size $s$. By girth $\ge 5$, $\{v\}, I_R(v), O_R(v), S$ are pairwise disjoint and **zero arcs go from $O_R(v) \cup S$ to $\{v\} \cup I_R(v)$** (an arc $S \to I_R(v)$ closes a $4$-cycle through $v$). Suppose $|P| \le 14$, and let $r_0 = |P| - 1 - b - a - s \ge 0$; then $|O_R(v) \cup S| = a + s \le |P| - 1 - b \le 9$, and $\delta^+(R[O_R(v) \cup S]) \ge 4 - r_0$. Inside $O_R(v)$ (girth $\ge 5$): if $a \le 4$, $O_R(v)$ is a DAG so a sink forces $s \ge 4$; if $5 \le a \le 8$, the $8$-point girth-$5$ certificate (`nodes = [1,1,15,200,2700,25542,121067,12828,0]`, re-verified in [verify_neon141.py](verify_neon141.py)) forces a vertex of internal out-degree $\le 1$, so $s \ge 3$; if $a = 9$, then $b = 4, s = r_0 = 0$ and $O_R(v)$ is a $9$-vertex tournament (has triangles!). In every remaining case with $a \le 8$, either $a + s \le 8$ with $4 - r_0 \ge 2$ (directly contradicting the $8$-point girth-$5$ fact after padding if needed), or $a + s = 9$ with $4 - r_0 \ge 3$ (deleting one vertex leaves $8$ vertices of girth $\ge 5$ and $\delta^+ \ge 2$, again contradicting the $8$-point fact!).
5. **(e) Universal $2$-Deletion Stability `[Uses McCuaig via Round 4 §2]`.** For EVERY $2$-element subset $A \subseteq V(H)$, $\nu(H - A) = 2$. Indeed, $H - A$ is a nonempty orientation with $\delta^+(H - A) \ge 4 - 2 = 2$; any vertex $w$ with $d^+_{H - A}(w) = 2$ must have $d^+_H(w) = 4$ and $A \subseteq O_H(w)$, so by orientation $A \cap I_H(w) = \varnothing$ and $I_{H - A}(w) = I_H(w)$ retains its directed cycle. Round 4 §2 gives $\nu(H - A) \ge 2$.
6. **(f) $2$-Blowup Exclusion `[Uses McCuaig via Round 4 §2]`.** No $2$-blowup $G[\overline{K_2}]$ of an orientation $G$ with $\delta^+(G) \ge 2$ and cyclic $I_G(v)$ at degree-$2$ vertices can refute the conjecture: Round 4 §2 already gives $\nu(G) \ge 2$, hence $\nu(G[\overline{K_2}]) \ge 4$.
7. **(g) Exact $5$-Low Pruning Lemma & Failure of Pruning at $|L| \ge 6$ `[McCuaig-free]`.**
   * *If $|L| \le 5$:* while any $v \notin L$ has $d^+_H(v) \ge 6$, since $|L| \le 5 < d^+_H(v)$ there exists $y \in O_H(v) \setminus L$. Deleting $v \to y$ keeps $d^+(v) \ge 5$, preserves orientation and $\nu \le 2$, and leaves $I_H(w)$ **100% unchanged** for every $w \in L$. Iterating produces a `(4, 5)` orientation.
   * *Sharp failure at $|L| = 6$:* in [verify_neon141.py](verify_neon141.py) we construct an explicit $18$-vertex orientation with $L = \{0,1,2,3,4,5\}$ ($d^+ = 4$), a vertex $v = 6$ with $O(6) = L$ ($d^+(6) = 6$), and all other vertices of out-degree $\ge 5$, where for every $i \in L$, $I(i) = \{6, (i-1) \bmod 6, 7+i\}$ is a single directed triangle $(6, (i-1) \bmod 6, 7+i)$. Deleting **any** of the $6$ out-arcs of $v = 6$ destroys the unique in-cycle of that low vertex! Thus general `k = 3` In-Cycle reductions cannot assume high vertices are pruned to degree $5$ once $|L| \ge 6$. $\square$

---

## 3. Front 1: All-$N$ Theorems for Arc-Dominated & 4-Out-Regular Orientations

### Theorem 3 (ALL-$N$ Triangle-Free Arc-Dominated Resolution) `[McCuaig-free]`

*Let $H$ be any finite nonempty **triangle-free, arc-dominated** orientation on $n$ vertices with $\delta^+(H) \ge 1$ and average out-degree strictly less than $5$ ($\sum_{v \in V} d^+_H(v) < 5n$) — in particular, **any $4$-out-regular** or **any mixed `(4, 5)` arc-dominated triangle-free orientation with arbitrarily many ($\ge 1$) degree-$4$ vertices**. Then $\nu(H) \ge 3$.*

**Proof.** Suppose $\nu(H) \le 2$.
1. For every $v \in V(H)$, pick $v \to w$ (by $\delta^+ \ge 1$); arc domination gives $p \in I(v) \cap I(w)$, so $\delta^-(H) \ge 1$. For every $u \in I(v)$, arc domination of $u \to v$ gives $q \in I(u) \cap I(v)$, so $H[I(v)]$ has internal $\delta^- \ge 1$ and contains a shortest (hence induced) cycle $C_v \subseteq I(v)$ with $|C_v| \ge 4$ (triangle-free).
2. By the External Predecessor Cycle Lemma (Astra 136 §1 / Astra 137 §3: for any induced cycle $K$ in an oriented arc-dominated graph, $E(K) = I(K) \setminus K$ has internal $\delta^- \ge 1$ and hence contains a cycle), any two vertex-disjoint induced cycles in $H$ must send arcs both ways (otherwise the external predecessor cycle of the unreceiving one is a third disjoint cycle).
3. *Every $O(z)$ is acyclic.* If $O(z)$ contained a cycle, shorten it to an induced cycle $K \subseteq O(z)$. By orientation $K$ and $C_z \subseteq I(z)$ are disjoint induced cycles, so by Step 2 there is an arc $u \to p$ from $K$ to $C_z$, yielding the directed triangle $z \to u \to p \to z$, contradicting triangle-freeness.
4. *Source-omission double count.* For each $z \in V(H)$, the nonempty DAG $O(z)$ has a source $y^* \in O(z)$. We cannot have $z \in C_{y^*}$, since the successor $x$ of $z$ on $C_{y^*}$ would satisfy $x \in O(z)$ and $x \to y^*$. Hence each $z$ belongs to at most $d^+_H(z) - 1$ chosen cycles $C_y$. Summing over $V(H)$ gives
   $$4n \le \sum_{y \in V} |C_y| = \sum_{z \in V} |\{y : z \in C_y\}| \le \sum_{z \in V} (d^+_H(z) - 1) = \sum_{z \in V} d^+_H(z) - n,$$
   so $\sum_{z \in V} d^+_H(z) \ge 5n$, contradiction. $\square$

### Theorem 4 (3-Strong-Connectivity, Forbidden $K_{3,3}$, & Universal Order Ceilings for Arbitrary-Low Arc-Dominated Orientations)

Let $H$ be any finite nonempty **arc-dominated** orientation on $n$ vertices with $\delta^+(H) \ge 4$ and $\nu(H) \le 2$ (arbitrarily many degree-$4$ vertices).
1. **(a) Strong connectivity, $3$-strong-connectivity, and no $K_{3,3}$ `[McCuaig-free]`.**
   * *Strong:* A sink SCC $S$ has $\delta^+(S) \ge 4 \implies \nu(S) \ge 2 \implies H - S$ is acyclic; if $H - S \neq \varnothing$, a source $a$ of $H - S$ has $I_H(a) = \varnothing$, impossible since $\delta^-(H) \ge 1$ by arc domination.
   * *$3$-strong:* Suppose $|S| \le 2$ and $H - S = A \sqcup B$ with $A, B \neq \varnothing$ and no arcs $B \to A$. Then $\delta^+(B) \ge 4 - 2 = 2$, so $B$ contains a cycle $C_B$. If $A$ contained a cycle, shortening to an induced cycle $K \subseteq A$ and taking its external predecessor cycle $C' \subseteq E(K)$ (which avoids $B$ since no $B \to A$) gives three disjoint cycles $(K, C', C_B)$. Thus $A$ is acyclic, and a source $a \in A$ has $C_a \subseteq I_H(a) \subseteq S$, impossible since $|S| \le 2 < 3$.
   * *Forbidden $K_{3,3}$:* Suppose distinct vertices $u_1, u_2, u_3$ all send arcs to distinct vertices $v_1, v_2, v_3$. By looplessness, $\{u_1, u_2, u_3\} \cap \{v_1, v_2, v_3\} = \varnothing$. By $3$-strong-connectivity and Menger's Theorem (unit-vertex linkage as in Astra 137 §3), there exist three vertex-disjoint directed paths from $\{v_1, v_2, v_3\}$ to $\{u_1, u_2, u_3\}$, each closing independently via a bipartite arc $u_i \to v_{\pi(i)}$ to form $\nu(H) \ge 3$, contradiction. In particular, **$|U_H(T)| \le 2$ for every triangle $T$**.
2. **(b) Triangle Equation (1) `[Uses McCuaig via Round 4 §2]`.** For every triangle $T$ of $H$, if no degree-$4$ vertex dominates $T$, then $H - T$ is a nonempty orientation with $\delta^+(H - T) \ge 2$ and $\nu(H - T) \le 1$. Every high ($d^+ \ge 5$) degree-$2$ vertex of $H - T$ dominates $T$, hence receives no arc from $T$ and retains its entire in-cycle $C_v \subseteq I_H(v)$. Round 4 §2 therefore forces a degree-$4$ vertex $w \notin T$ with $T - \{j\} \subseteq O_H(w)$ and $j \to w$ for some $j \in T$.
3. **(c) Universal order ceilings with arbitrary lows.**
   * If $H$ has out-degrees in $\{4, 5\}$ with at least one $4$ ($1 \le |L| \le n$), Theorem 3 gives a triangle $T_0$. In the oriented intercyclic graph $H' = H - T_0$ (max out-degree $\le 5$), $M = V(H') \setminus O_H(T_0)$ is acyclic (else an induced cycle $K \subseteq M$ has $E_H(K) \subseteq H'$, giving $\nu(H') \ge 2$) and every $t \in M$ has $C_t \subseteq H'$. By McCuaig (1993) ($s \le 3$) and Target Count ($d = 5$), $|M| \le 3 \cdot 3 + 1 = 10$, while $|O_H(T_0)| \le 3 + 3 \cdot 4 = 15$, hence **$n \le 25$ `[Uses McCuaig 1993]`**.
   * If $H$ is **$4$-out-regular**, the same bound with $d = 4$ gives $|M| \le 2 \cdot 3 + 1 = 7$ and $|O_H(T_0)| \le 3 + 3 \cdot 3 = 12$, hence **$n \le 19$ `[Uses McCuaig 1993]`**.
   * If $H$ is $4$-out-regular and $\nu_\Delta(H) = 2$ (two disjoint triangles $T_1, T_2$, union $X$, DAG complement $R$, cross-arc count $\ell \ge 2$ by mutual arcs), then $18 - \ell$ arcs leave $X$ into $R$, and at least $K \ge 6 - \lfloor \ell / 3 \rfloor$ roots are active. Astra 134/135's First-Mark Inequality $3(c_y - 1) \ge 2 f_y$ gives $n \le 24 - \ell - \lceil 2(6 - \lfloor \ell / 3 \rfloor)/3 \rceil \le \mathbf{18}$ **`[McCuaig-free]`** (checked for all $\ell \in [2, 18]$ in [verify_neon141.py](verify_neon141.py)). $\square$

### Theorem 5 (CROWN JEWEL: ALL-$N$ Pure-Analytic Common-Center Elimination for 4-Out-Regular Arc-Dominated Orientations) `[McCuaig-free]`

*Let $H$ be any finite nonempty **$4$-out-regular, arc-dominated** orientation with $\nu(H) \le 2$. Then **$\tau_\Delta(H) \ge 2$**: neither is $H$ triangle-free, nor can all directed triangles of $H$ share a common vertex $x$.*

**Proof (100% pure-analytic, zero computer search, zero McCuaig, zero order ceiling assumed).**
Suppose for contradiction that some vertex $x \in V(H)$ hits every directed triangle of $H$ (this also subsumes the triangle-free case). By arc domination and $\delta^+(H) = 4$, every $v \in V(H)$ has $\delta^-(H[I_H(v)]) \ge 1$; choose a shortest (induced) directed cycle $C_v \subseteq I_H(v)$ for each $v \in V(H)$. Since $\nu(H) \le 2$, the External Predecessor Cycle Lemma implies that any two disjoint induced cycles send arcs both ways.

Partition $V(H) = \{x\} \sqcup A \sqcup I \sqcup M$, where $A = O_H(x)$ ($|A| = 4$), $I = I_H(x)$ ($k = |I|$), and $M = M(x)$ ($m = |M|$). Set $F = H - x$, on $N = n - 1 = 4 + k + m$ vertices. Since $x$ hits every directed triangle of $H$, **$F$ is a triangle-free orientation** with $d^+_F(z) = 3$ for $z \in I$ and $d^+_F(v) = 4$ for $v \in A \cup M$.

**Step 1 (In-degrees and cycle lengths).**
For every $v \in \{x\} \cup I \cup M$, we have $x \notin I_H(v)$, so $C_v \subseteq I_H(v) \subseteq F$; since $F$ is triangle-free, $|C_v| \ge 4$ and $d^-_F(v) \ge 4$ (in particular, $k = |I| \ge |C_x| \ge 4$). For every $a \in A$, $|C_a| \ge 3$ implies $d^-_H(a) \ge 3$, so $d^-_F(a) = d^-_H(a) - 1 \ge 2$. Thus **$\delta^-(F) \ge 2$ everywhere**. Set
$$s_x = |\{a \in A : x \in C_a\}| \le 4, \qquad t = |\{a \in A : |C_a| = 3\}|, \qquad c_A = |\{a \in A : H[O_H(a)] \text{ is cyclic}\}|.$$
If $|C_a| = 3$, then $C_a$ is a triangle so $x \in C_a$; hence $t \le s_x$.

**Step 2 (Exact source-omission in each part).**
* *On $M$:* Every $v \in M$ has **acyclic** $O_H(v) = O_F(v)$. Otherwise an induced cycle $K \subseteq O_H(v)$ and $C_v \subseteq I_H(v)$ are disjoint induced cycles, so an arc $u \to p$ from $K$ to $C_v$ forms a triangle $(v, u, p)$; since $v \in M$, $x \notin \{v\} \cup O_H(v) \cup I_H(v)$, so $(v, u, p) \subseteq F$, impossible. Thus $O_H(v)$ is a $4$-vertex DAG with a source $y^*(v)$. We cannot have $v \in C_{y^*(v)}$, since the successor $w$ of $v$ on $C_{y^*(v)}$ would satisfy $w \in O_H(v)$ and $w \to y^*(v)$. Hence every $v \in M$ belongs to at most $3$ chosen cycles $C_y$.
* *On $A$:* If $a \in A$ has cyclic $O_H(a)$, an induced cycle $K \subseteq O_H(a)$ and $C_a$ yield an arc $u \to p$ forming a triangle $(a, u, p)$, which must contain $x$. Since $a \in O_H(x)$ implies $a \neq x$ and $x \notin O_H(a)$ (orientation), we must have $p = x \in C_a$. Thus **$c_A \le s_x$**. Each of the $4 - c_A$ vertices $a \in A$ with acyclic $O_H(a)$ misses the cycle of a source of $O_H(a)$, contributing at most $3$; the remaining $c_A$ contribute at most $4$. Hence $\sum_{a \in A} |\{y : a \in C_y\}| \le 12 + c_A$.
* *On $I$ (the $|C_x|$-canceling bound):* For each $z \in I$, $O_H(z) = \{x\} \sqcup O_F(z)$ where $|O_F(z)| = 3$. Since $F$ is triangle-free, $O_F(z)$ is a $3$-vertex DAG; fix a source $y^*(z) \in O_F(z)$ (note $y^*(z) \neq x$). Suppose $z \in C_{y^*(z)}$, and let $w$ be the successor of $z$ on $C_{y^*(z)}$. Then $w \in O_H(z)$ and $w \to y^*(z)$. Since $y^*(z)$ is a source of $O_F(z)$, $w \notin O_F(z)$, so necessarily $w = x$. This forces both $x \in C_{y^*(z)}$ (so $y^*(z) \in A$ and $y^*(z)$ is counted in $s_x$) **and** that $z$ is the unique predecessor of $x$ on the simple cycle $C_{y^*(z)}$. Consequently the map $z \mapsto y^*(z)$ is **injective** on $\{z \in I : z \in C_{y^*(z)}\}$ into $\{a \in A : x \in C_a\}$, giving $|\{z \in I : z \in C_{y^*(z)}\}| \le s_x$. Since $O_H(z)$ has only $2$ vertices besides $x$ and $y^*(z)$,
  $$\sum_{z \in I} |\{y \in V : z \in C_y\}| \le \sum_{z \in I} \bigl(\mathbf{1}_{z \in C_x} + \mathbf{1}_{z \in C_{y^*(z)}} + 2\bigr) \le |C_x| + s_x + 2k.$$
* *On $\{x\}$:* $x$ belongs to exactly $s_x$ cycles $C_y$ (all with $y \in A$).

**Step 3 (Double count and $|C_x|$ cancellation).**
Counting pairs $(z, y)$ with $z \in C_y$ both ways yields:
$$|C_x| + 4k + 4m + 16 - t \;\le\; \sum_{y \in V} |C_y| \;=\; \sum_{z \in V} |\{y : z \in C_y\}| \;\le\; |C_x| + 2k + 3m + 12 + 2s_x + c_A.$$
Canceling $|C_x|$ from both sides gives
$$2k + m + 4 \;\le\; 2s_x + c_A + t \;\le\; 4s_x \;\le\; 16 \quad \Longrightarrow \quad 2k + m \;\le\; 12. \tag{5.1}$$

**Step 4 (Triangle-free non-neighbor lower bounds in $F$).**
* *For any $z \in I$* ($k \ge 4 \ge 1$): $O_F(z)$ is a $3$-vertex DAG, so it has a sink $u \in O_F(z)$. By orientation and triangle-freeness of $F$, $u$ sends no arcs to $z$, $O_F(z)$, or $I_F(z)$, so $O_F(u) \subseteq M_F(z)$ and $|M_F(z)| \ge d^+_F(u) \ge 3$. Hence
  $$4 + k + m = N = 1 + 3 + d^-_F(z) + |M_F(z)| \ge 1 + 3 + 4 + 3 = 11 \implies k + m \ge 7. \tag{5.2}$$
* *If $m \ge 1$, pick $v \in M$:* By Step 2, $O_F(v)$ is a $4$-vertex DAG; its sink $u \in O_F(v)$ again satisfies $O_F(u) \subseteq M_F(v)$, giving $|M_F(v)| \ge d^+_F(u) \ge 3$. Hence
  $$4 + k + m = N = 1 + 4 + d^-_F(v) + |M_F(v)| \ge 1 + 4 + 4 + 3 = 12 \implies k + m \ge 8. \tag{5.3}$$

**Step 5 (Collapse to the unique parameter tuple $(k, m, N) = (4, 4, 12)$).**
By (5.1) and (5.2), $k = (2k + m) - (k + m) \le 12 - 7 = 5$, so $k \in \{4, 5\}$ (as $k \ge 4$).
* If $k = 5$: (5.1) gives $m \le 2$; $m = 0$ violates (5.2) ($5 < 7$), while $m \in \{1, 2\}$ violates (5.3) ($k + m \le 7 < 8$).
* If $k = 4$: (5.1) gives $m \le 4$; $m = 0$ violates (5.2) ($4 < 7$), and $m \in \{1, 2, 3\}$ violates (5.3) ($k + m \le 7 < 8$).

Thus **$(k, m, N) = (4, 4, 12)$** is the sole surviving tuple (independently verified over all integer tuples in [verify_neon141.py](verify_neon141.py)).

**Step 6 (Four-line elimination of $(k, m, N) = (4, 4, 12)$).**
Pick any $v \in M$ ($m = 4 \ge 1$). Equality in (5.3) at $N = 12$ forces $d^-_F(v) = 4$, $|M_F(v)| = 3$, and $O_F(u) = M_F(v)$ for the sink $u$ of the $4$-vertex DAG $O_F(v)$. Since $d^-_F(v) = 4$ and $I_F(v) = I_H(v) \subseteq F$ is cyclic and triangle-free, $F[I_F(v)]$ is a **chordless directed $4$-cycle**. By arc domination of $v \to u$ in $H$, there exists $p \in I_H(v) \cap I_H(u) = I_F(v) \cap I_F(u)$ (since $x \notin I_H(v)$). Which vertices of $F$ can send an arc to $p$?
* Not $p$ (loopless) and not $v$ (since $p \to v$, orientation).
* Not any $w \in O_F(v)$ (else $v \to w \to p \to v$ is a triangle in $F$).
* Not any $w \in M_F(v) = O_F(u)$ (else $p \to u \to w \to p$ is a triangle in $F$).

Since $V(F) = \{v\} \sqcup O_F(v) \sqcup M_F(v) \sqcup I_F(v)$, we conclude $I_F(p) \subseteq I_F(v) \setminus \{p\}$. Because $F[I_F(v)]$ is a chordless $4$-cycle, $p$ has exactly one predecessor inside $I_F(v)$, so $d^-_F(p) \le 1$, contradicting $\delta^-(F) \ge 2$ from Step 1! $\blacksquare$

**Control `[McCuaig-free]`.** The circulant $C_{15}(1, 2, 4, 8)$ is $4$-out-regular, oriented, strongly connected, arc-dominated, and **triangle-free** (hence $\tau_\Delta = 0$), with $\nu \ge 3$ verified in [verify_neon141.py](verify_neon141.py), confirming $\nu(H) \le 2$ is strictly necessary in Theorems 3 and 5.

---

## 4. Front 2: Direct All-$N$ Structural Assault on `MinCEK4` (`g = 3` and Higher Girths)

Throughout this section $D$ satisfies the `MinCEK4` hypotheses (oriented, strongly connected, arc-dominated, $7$-out-regular, $\nu(D) \le 3$), so $|U(T)| \ge 5$ for every triangle $T$ and Two-Cycle Test (4) holds (Round 4 §6).

### Theorem 6 (ALL-$N$ `ν_Δ = 3` Structure: Zero-Triangle Earliest Arcs, Double-Dominator Cap, & DAG-Source Dichotomy) `[Uses McCuaig via Round 4]`

Suppose $D$ contains three pairwise vertex-disjoint directed triangles $T_1, T_2, T_3$. Set $X = T_1 \cup T_2 \cup T_3$ ($|X| = 9$) and let $R = D - X$ (a nonempty DAG, $|R| \ge 6$). Fix a topological ordering $<$ of $R$.

1. **(a) Root Out-Degree Zero-Triangle Lemma.** For every root $x \in X$ with $d^+_X(x) \ge 4$ (i.e., at least $3$ cross-arcs inside $X$) and $R \cap I_D(x) \neq \varnothing$, let $p_x \in R$ be the earliest vertex of $R$ pointing to $x$. Then **$p_x \to x$ lies on ZERO directed triangles in $D$** (hence $I_D(p_x) \cap O_D(x) = \varnothing$).
   *Proof.* Suppose $T' = (p_x, x, r)$ is a triangle ($p_x \to x \to r \to p_x$, allowing $r \in X$ or $r \in R$). Every $z \in U(T')$ satisfies $z \to p_x$ and $z \to x$. No $z \in R$ can satisfy both, since $z \to p_x$ forces $z < p_x$ in $R$, contradicting the minimality of $p_x$. Thus $U(T') \subseteq X \cap I_D(x)$. By orientation, $|X \cap I_D(x)| \le 9 - 1 - d^+_X(x) = 8 - d^+_X(x) \le 4$, contradicting $|U(T')| \ge 5$. $\square$

2. **(b) At Most One Double-Dominator per Triangle.** On each triangle $T_i$, **at most one** vertex can belong to $U(T_j) \cap U(T_k)$ ($\{i, j, k\} = \{1, 2, 3\}$). More sharply, if $x \in T_i \cap U(T_j) \cap U(T_k)$, then $U(T_i) \subseteq R$, the earliest $p_x \in R$ hitting $x$ satisfies $I_D(p_x) \cap X = \{x^-\}$, and the predecessor $x^-$ of $x$ on $T_i$ sends at least **two** distinct arcs into $R$ (capping $|O_D(x^-) \cap (T_j \cup T_k)| \le 4$).
   *Proof.* Since $x \to T_j \cup T_k$, orientation gives $U(T_i) \cap (T_j \cup T_k) = \varnothing$, so $U(T_i) \subseteq R$ and $|R \cap I_D(x)| \ge |U(T_i)| \ge 5 > 0$. Also $O_D(x) = \{x^+\} \cup T_j \cup T_k$, so $d^+_X(x) = 7 \ge 4$. By (a), $I_D(p_x) \cap O_D(x) = \varnothing$, hence $I_D(p_x) \cap X \subseteq \{x^-\}$. By arc domination of $p_x \to x$, a common predecessor cannot lie in $R$ (by minimality of $p_x$), so $x^- \to p_x$ and $I_D(p_x) \cap X = \{x^-\}$. Since $R$ is a DAG, the in-cycle $C_{p_x} \subseteq I_D(p_x)$ must meet $X$, hence passes through $x^-$. Its successor $q$ on $C_{p_x}$ lies in $R$ with $q \to p_x$, so $q \neq p_x$ and $x^- \to q$. Thus $x^-$ uses at least $3$ exits on $\{x, p_x, q\}$, leaving at most $4$ exits in $T_j \cup T_k$. In particular $x^- \notin U(T_j) \cap U(T_k)$, and since $T_i$ has only $3$ vertices, no two vertices of $T_i$ can both dominate $T_j \cup T_k$ (otherwise one would be the cyclic predecessor of the other!). $\square$

3. **(c) Forced Universal Predecessors in $R$.** Write $u_{ij} = |T_i \cap U(T_j)| \in \{0, 1, 2, 3\}$. By orientation, $u_{ij} > 0 \implies u_{ji} = 0$; by (b), $u_{ij} + u_{ik} \le 4$ for every $i$.
   * *Cyclic dominance* ($u_{12}, u_{23}, u_{31} > 0$ up to relabeling): then $u_{21} = u_{32} = u_{13} = 0$, so each $|U(T_i) \cap X| \le 3$, forcing **$|U(T_i) \cap R| \ge 2$ for every $i \in \{1, 2, 3\}$** and $\sum |U(T_i) \cap X| \le 9$.
   * *Acyclic dominance:* some triangle $T_{\text{top}}$ has $|U(T_{\text{top}}) \cap X| = 0$ (forcing **$|U(T_{\text{top}}) \cap R| \ge 5$**), $\sum |U(T_i) \cap X| \le 7$, and **$\sum_{i=1}^3 |U(T_i) \cap R| \ge 8$** (verified exhaustively over all $4^6$ matrices in [verify_neon141.py](verify_neon141.py)).

4. **(d) DAG-Source Triangle Dichotomy.** Let $q$ be any source of the DAG $R$. Then $I_D(q) \subseteq X$ contains the cycle $C_q$. If $q$ lies on any triangle $T' = (q, y, z)$ ($q \to y \to z \to q$), then every $w \in U(T')$ lies in $I_D(q) \setminus \{z\}$, forcing **$|I_D(q)| \ge 6$**. Moreover:
   * if $y, z$ lie on the same triangle $T_i$, then $T_i \cap U(T') = \varnothing$, so at least $5$ of the $6$ vertices of $X \setminus T_i$ dominate $T'$;
   * if $y \in T_i, z \in T_j$ ($i \neq j$), then $\{y, y^+, z, z^+\} \cap U(T') = \varnothing$, so **all five** vertices of $\{y^-, z^-\} \cup T_k$ must dominate $T'$.

5. **(e) Exact obstruction to lifting Round 3 §3 sink-exchange to `ν_Δ = 3`.** A sink $s$ of $R$ misses $2$ of the $9$ roots: shape `(3,2,2)` always swaps $u^+$ with $s$ (preserving $s \to u^+$), while shape `(3,3,1)` ($O(s) = \{a_0\} \cup T_2 \cup T_3$) either swaps $a_2$ with $s$ when $a_1 \to s$ (without $s \to a_2$) or is stuck with $I_D(s) \cap X = \{a_2\}$ (placing $s \to a_0 \to a_1$ inside the DAG $D - (C_s \cup T_2 \cup T_3)$). Crucially, unlike Round 3 §3 (where the degree-$4$ low vertex could not enter the moving set $W$ and $|P| = 0$ triggered ordinary BT $k = 3$ at $\delta^+(W) = 5$), in $7$-out-regular `MinCEK4` a periodic `(3,2,2)` exchange with $|P| = 0$ merely gives $\delta^+(W) = 7$, which is the target BT $k = 4$ problem itself. Thus `ν_Δ = 3` remains open without either a new potential or a resolution of `k = 3` In-Cycle.

### Theorem 7 (ALL-$N$ `ν_Δ = 2` Triangle-Free Residual Contraction Theorem) `[Uses McCuaig via Round 4 §2]`

Suppose $D$ is `MinCEK4` with **$\nu_\Delta(D) = 2$**, and let $T_1, T_2$ be any two disjoint triangles, $P = T_1 \cup T_2$ ($|P| = 6$), and $H = D - P$.
1. **(a) Triangle-free orientation-preserving contraction `[McCuaig-free]`.** Since $P$ has size $6 < 7$, $H$ cannot be a DAG (a sink of $H$ would have $d^+_D \le 6$). Since $\nu_\Delta = 2$ and $\nu(D) \le 3$, $H$ is a nonempty, **triangle-free**, **intercyclic** orientation ($\nu(H) = 1$, $g(H) \ge 4$). Consequently, contracting **any** arc $u \to v$ of $H$ (deleting $u$, redirecting all $p \in I_H(u)$ to $v$, coalescing duplicates) yields a nonempty intercyclic **orientation** $H' = H / (u \to v)$: a digon $p \leftrightarrow v$ would come from $p \to u$ and $v \to p$ in $H$, forming a triangle $(u, v, p) \subseteq H$, impossible!
2. **(b) Unique-Double-Dominator Collision Theorem `[Uses McCuaig via Round 4 §2]`.** Suppose no vertex $w \in H$ satisfies $|O_D(w) \cap P| = 5$ with $w \in O_D(P)$ (no bad $2$-row of $H$). Then Two-Cycle Test (4) forces $U(T_1) \cap U(T_2) \neq \varnothing$. If $U(T_1) \cap U(T_2) = \{z\}$ is a singleton, let $z \to v$ be the unique exit of $z$ in $H$. Contract $z \to v$ to form $H' = H / (z \to v)$. Then:
   * $H'$ is a nonempty intercyclic orientation by (a).
   * Since $O_H(z) = \{v\}$, every $q \in V(H') \setminus \{v\}$ keeps its entire $I_H(q)$ intact; and $v$ receives all of $I_H(z) = I_D(z)$ (orientation forbids $P \to z$), so **$C_z \subseteq I_{H'}(v)$**!
   * Applying Round 4 §2 (`k = 2` In-Cycle Lemma) to $H'$ forces a common predecessor $p \in I_H(z) \cap I_H(v)$ such that either:
     1. $|O_D(p) \cap P| = 5$ (so $O_D(p) = \{z, v\} \cup (P \setminus \{u\})$ is completely fixed, dropping $p$ to degree $1$ in $H'$), **or**
     2. $|O_D(p) \cap P| = 4$ and $p \in O_D(P)$ (dropping $p$ to a bad degree-$2$ vertex in $H'$). $\square$

### Theorem 8 (ALL-$N$ `MinCEK4` 3-Cut Classification, 4-Strong-Connectivity at Girth $\ge 4$, & Off-$Y$ Acyclicity) `[McCuaig-free]`

In any `MinCEK4` $D$:
1. **(a) Exact 3-Cut Classification & Unconditional 4-Strong-Connectivity for Triangle-Free `MinCEK4`.**
   * $D$ is **$3$-strongly-connected**, and every $3$-vertex strong cut $S$ ($|S| = 3$, $D - S = A \sqcup B$, $A, B \neq \varnothing$, zero arcs $B \to A$) must be a **directed triangle $S = T$** with $A$ acyclic, every source $a$ of $A$ satisfying $I_D(a) = T$, $U(T) \subseteq B$, and **$B$ itself being a counterexample to the `k = 3` In-Cycle Conjecture**!
   * *Proof.* Since $|S| \le 3$, $\delta^+(B) \ge 7 - 3 = 4 \ge 3$, so ordinary BT $k = 2$ gives two disjoint cycles $C_1, C_2 \subseteq B$. If $A$ contained a cycle, an induced cycle $K \subseteq A$ and its external predecessor cycle $C' \subseteq E_D(K)$ (disjoint from $B$ as no $B \to A$) give four disjoint cycles $(K, C', C_1, C_2)$. Thus $A$ is a nonempty DAG. A source $a$ of $A$ has $C_a \subseteq I_D(a) \subseteq S$; by orientation $|C_a| \ge 3$, so $|S| = 3$ and $S = T$ is a triangle with $I_D(a) = T$. No $w \in A$ can dominate $T$ (orientation would put $C_w \subseteq I_D(w) \subseteq A$, impossible), so $U(T) \subseteq B$. Now $B$ is a nonempty orientation with $\delta^+(B) \ge 4$, $\nu(B) \le 2$ (else $+ T$ gives $4$), and $d^+_B(b) = 4 \iff b \in U(T)$. For any $b \in U(T) \subseteq B$, $T \cap I_D(b) = \varnothing$; since $A$ is a DAG and no arcs go $B \to A$, no cycle in $I_D(b) \subseteq A \cup B$ can visit $A$, hence $C_b \subseteq I_B(b)$. $\square$
   * **Corollary (Girths $4, 5, 6$):** Every triangle-free `MinCEK4` is **$4$-strongly-connected**, and hence by Menger's unit-vertex linkage theorem **forbids $K_{4,4}$** (no $4$ distinct vertices share $4$ common out-neighbors)!

2. **(b) Off-$Y$ Dominator Acyclicity (`ν_Δ = 1` and general `g = 3`).**
   * For every triangle $T$ and every off-$Y$ universal predecessor $z \in U(T) \setminus Y$ (forced in both $\tau_\Delta = 1, 2$ subcases of $\nu_\Delta = 1$ by Round 4 §6): **$O_D(z) \setminus T$ is a $4$-vertex DAG** (more generally, $O_D(z)$ is intercyclic for every $z \notin Y$).
     *Proof.* If $O_D(z) \setminus T$ contained a cycle $K$, then $T, K, C_z$ are three disjoint cycles; since $z \notin Y$, zero arcs go from $O_D(z) \supseteq T \cup K$ to $I_D(z) \supseteq C_z$, so $E_D(C_z)$ avoids $T \cup K \cup C_z$ and supplies a fourth disjoint cycle. $\square$
   * For any cycle $C_Z \subseteq U(T) \setminus Y$ (length $\ge 4$), zero arcs go from $T$ to $E_D(C_Z)$ (else $t \in T \to u \in E_D(C_Z)$ with $u \to z \in C_Z \subseteq U(T)$ gives triangle $z \to t \to u \to z$ through $z \notin Y$). Consequently, for every induced cycle $C_2 \subseteq E_D(C_Z)$, there must be an arc from $C_Z$ to $C_2$ (otherwise $E_D(C_2)$ avoids $T \cup C_Z \cup C_2$ and gives four disjoint cycles).

---

## 5. Adversarial Falsification Log & Surviving Obstructions

### Mandatory zero-float verification command
Run from the repository root:
```powershell
python -u -B -W error C:/Users/briel/code/datg/tools/audit_zero_float.py C:/Users/briel/code/datg/studies/targets/bt/neon141_bt_k4_siege_round5/verify_neon141.py
```
Result: **`[AST PASS]`** (`7,307` AST nodes, `0` floats, `0` `/`, stdlib-only) and **`[RUN PASS]`** (exit code `0`, `0` warnings, `0` `__pycache__`). Deterministic seed: `SEED = 141005`.

### Verified certificates and controls in `verify_neon141.py`
* **Packing cross-check:** `pack(d, k)` ($k = 2, 3$) matches exhaustive inclusion-minimal cyclic subset disjointness across `120` seeded orientations ($n = 6..10$).
* **Theorem 1 controls:** Verified $K_5^{\leftrightarrow}$ sharpness ($I(w)$ cyclic, $I(w) \setminus O(w) = \varnothing$), Astra 137's $30$-vertex oriented lift (5 lows with acyclic $I(w)$ and verified double-hitting $5$-set $\{0..4\}$), and all `191` pairwise intersecting digon families on $6$ vertices.
* **Theorem 2 certificates:** Re-verified exact $7$-point triangle-free $\delta^+ \ge 2$ (`48` leaves, all $2$-regular), exact $8$-point girth-$5$ $\delta^+ \ge 2$ (`0` leaves, depth counts `[1,1,15,200,2700,25542,121067,12828,0]`), complete $r = 5$ integer grid for $n \in [9, 14]$, and the explicit $18$-vertex $6$-low orientation where deleting **any** of the $6$ out-arcs of vertex `6` destroys a low's unique in-cycle.
* **Theorem 5 & 4-regular controls:** Verified exact arithmetic collapse to the unique tuple $(k, m, s_x, c_A, t) = (4, 4, 4, 4, 4)$, Step 6's forbidden-predecessor exhaustion on $12$ vertices, the $\nu_\Delta = 2$ First-Mark ceiling $n \le 18$, and positive controls $C_{11}(1,2,4,8)$ and triangle-free $C_{15}(1,2,4,8)$ (both $4$-regular, oriented, strongly connected, arc-dominated, with $\nu \ge 3$).
* **Deterministic adversarial sweeps for `k = 3` In-Cycle (`verify_neon141.py`):**
  * **All 4-regular oriented circulants ($n = 9..21$):** `11,424` checked, `322` cyclic $I(0)$, **`0` counterexamples**.
  * **Non-abelian Cayley orientations ($D_5..D_9, A_4, F_{20}, F_{21}$):** `532` checked, `23` cyclic $I(0)$, **`0` counterexamples**.
  * **Seeded bicirculants ($n = 10..20$, `(4,4)` and `(4,5)`):** `1,295` checked, `309` cyclic $I(0)$, **`0` counterexamples**.
  * **Hand-built tripartite near-misses:** Both the $11$-vertex $(S = C_4, A = T_5, J = \{j_0, j_1\})$ and $12$-vertex $(B = C_4, h_6, A = \{a_0, a_1\})$ orientations satisfy all `k = 3` In-Cycle premises, and both admit verified $3$-cycle packings (because $c_{\text{cross}} = 2$ leaves a triangle in $A$ or $h_6$).
* **Theorems 6–8 controls:** Exhaustive check of all $4^6$ dominance matrices for Theorem 6(c) (`cyc_X <= 9`, `acyc_X <= 7`, `acyc_R >= 8`), `200` seeded triangle-free unique-exit contractions for Theorem 7(a)-(b), and unit-vertex max-flow linkage (`flow = 4`) on $4$-strong $C_{11}(1,2,3,4)$ for Theorem 8(a).

### Supplementary exploratory SAT / search log (diagnostic only, NOT proof inputs)
During adversarial exploration in scratch runs (`Cadical195` with direct $O(n^2)$ encoding of cyclic $I(w)$ via nonempty subsets with internal $\delta^+ \ge 1$, plus broader Cayley/bicirculant sweeps):
* General digraphs ($\delta^+ \ge 4, \nu \le 2$, no FVS-$4$, no DH-$5$): UNSAT at $n = 6, 7$.
* Orientations ($\delta^+ \ge 4, \nu \le 2$, even without in-cycle): UNSAT at $n = 9$ (292 iters).
* Triangle-free $4$-out-regular orientations with cyclic $I(w)$ (not assumed arc-dominated): UNSAT at $n = 11, 12, 13, 14$.
* Extended non-abelian/abelian Cayley scan (`6,736` checked, `206` valid) + extended bicirculant scan (`16,812` checked, `4,264` valid) + direct-encoded SAT sweeps across $n = 10..14$ (`~80,000+` valid orientations, $5$-low, $4$-regular, unpruned, FVS-$5$): **`0` counterexamples found**.
* Diagnostic forced-subgraph check on $4$-out-regular arc-dominated $\nu_\Delta = 1, \tau_\Delta = 2$ using only Equation (1) + no common vertex + cap $4$ revealed explicit $8$- and $9$-vertex partial open leaves (e.g., `d = (130, 20, 201, 18, 37, 3, 58, 66)`, $8$ pairwise intersecting triangles all supported by almost-dominators), showing that closing $\tau_\Delta = 2$ in the $4$-regular arc-dominated regime requires combining the global order bound $n \le 19$ or arc-domination of non-triangle arcs rather than Equation (1) alone.

### Exact surviving obstructions for Round 6
1. **`k = 3` In-Cycle Conjecture (general & 4-regular arc-dominated):** In the $4$-out-regular arc-dominated class, $\tau_\Delta = 0, 1$ are now completely eliminated for all $N$ (`[McCuaig-free]`), and every surviving failure has $\tau_\Delta \ge 2$, $3$-strong-connectivity, no $K_{3,3}$, and $n \le 19$ (`[Uses McCuaig]`; $n \le 18$ `[McCuaig-free]` for $\nu_\Delta = 2$). For general `k = 3` In-Cycle (with high vertices allowed acyclic $I(v)$), the key obstacle is that deleting a triangle $T$ can leave a high degree-$2$ vertex of $H - T$ whose in-neighborhood was already acyclic, and naive high-degree pruning fails at $|L| \ge 6$.
2. **`MinCEK4` `g = 3` ($\nu_\Delta = 1, 2, 3$):**
   * $\nu_\Delta = 1$: both $\tau_\Delta = 1, 2$ force off-$Y$ dominators $z \in U(T) \setminus Y$ with $4$-vertex DAG $O(z) \setminus T$ and three disjoint cycles $(T, C_z, K_z)$, but a fourth cycle is not yet forced.
   * $\nu_\Delta = 2$: Two-Cycle Test (4) and Theorem 7 force either a bad $2$-row or a double-dominator collision on the triangle-free intercyclic residual $H = D - (T_1 \cup T_2)$, but multiple vertices in $U(T_1) \cap U(T_2)$ or bad $2$-rows survive.
   * $\nu_\Delta = 3$: Theorem 6 locks down earliest-arc triangles, double-dominators, and DAG sources, while periodic `(3,2,2)` sink exchanges with $|P| = 0$ remain blocked by the absence of a degree-$6$ low vertex.

---

## 6. Lean 4.35 Formalization Blueprint

No `.lean` files were edited or compiled in this study. Every theorem above maps cleanly to Lean 4.35 under `DATG/Targets/BT/` with zero custom axioms:

| Proposed module under `DATG/Targets/BT/` | Proof obligations & exact dependencies |
|---|---|
| `K3InCycleZeroDigon.lean` | Formalize `PureInCycle` ($H[I(w) \setminus O(w)]$ cyclic at $d^+ = 4$) and prove Theorem 1 (no disjoint digons via sink of $R$; pairwise intersecting $2$-set lemma; apply `IntercyclicInCycles` to $H - \{a, b\}$). Explicit hypothesis for Round 4 §2 until McCuaig classification is formalized. |
| `K3InCycleObstructions.lean` | `[McCuaig-free]` proofs of Theorem 2(a)–(d), (g) (sink SCC, no FVS-$4$, no DH-$5$, reachability orientation $R$ for $r$-hitting $(3r-1)$-sets, $r = 3, 4, 5$ via $7$- and $8$-point certificates, $5$-low pruning lemma). Add Theorem 2(e)–(f) parameterized by Round 4 §2. |
| `K3ArcDom4Reg.lean` | `[McCuaig-free]` proofs of Theorem 3 (triangle-free average $< 5$), Theorem 4(a) ($3$-strong-connectivity and unit-vertex Menger $K_{3,3}$ exclusion), and **Theorem 5** (the complete $25$-line $|C_x|$-canceling double count $2k + m \le 12$, non-neighbor bounds $k + m \ge 7, 8$, collapse to $(4, 4, 12)$, and Step 6 chordless $C_4$ contradiction — zero finite search!). |
| `K4Girth3Structure.lean` | Import `AllKSevenAndHighGirth` and `K4FourExceptions` (`|U(T)| >= 5`, Test (4)). Formalize Theorem 6(a)–(d) (`nu_Delta = 3` zero-triangle earliest arc, double-dominator cap, forced $R$-dominators, DAG-source dichotomy), Theorem 7(a)–(b) (`nu_Delta = 2` triangle-free contraction), and Theorem 8(a)–(b) (`[McCuaig-free]` $3$-cut classification, $4$-strong-connectivity & forbidden $K_{4,4}$ for girths $4, 5, 6$, and off-$Y$ acyclicity). |
