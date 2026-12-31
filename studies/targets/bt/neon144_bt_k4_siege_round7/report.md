**Honest Scorecard — Target 1 (`MinCEK4` $\nu_\Delta = 3$): Subcase 1B COMPLETELY PROVED FOR ALL FINITE $N$ `[Uses McCuaig Classification]` (100% pure-analytic elimination of BOTH surviving periodic terminal profiles `(2, 2, 2)` and `(2, 2, 1)` of Round 6 Theorem 9, reducing ALL of $\nu_\Delta = 3$ strictly to `(3, 3, 1)`-only sink triples, plus Double-Dominator $Y$-Membership $|U(T_i) \cap U(T_j)| \le 3$ and Target-Side $K_{4,4}$ Exclusion); Subcase 1A (`(3, 3, 1)`-only sink triples) STILL OPEN (exact reduction to `k = 3` In-Cycle $\nu_\Delta = 2$ `(3, 1)` sinks & Profile `(3, 3, 2)` / stuck `(3, 3, 1)` obstruction pinned down). Target 2 (Triangle-Free `MinCEK4`, $g \in \{4, 5, 6\}$): Full elimination of $g \in \{4, 5, 6\}$ STILL OPEN; ALL-$N$ Structural Suite PROVED `[McCuaig-free]` (Universal Shortest-Cycle Zero-Entrance Miracle for $g \in \{4, 5, 6\}$, 3-Vertex DAG Magic Contraction Lemma preserving all in-cycles, 4-Cycle Universal-Predecessor Barrier & Sharp 3-Hitter Cap $m \le 5$, Universal Girth-6 Cyclic-$O(t)$ Distance-$\le 2$ External-Predecessor Theorem & Reduction to `k = 3` In-Cycle, and Girth-6 All-Acyclic Unique Spanning Arborescence Theorem). Target 3 (Bonus — Mixed `(4, 5)` Arc-Dominated & Unrestricted `k = 3` In-Cycle): STILL OPEN.**

# Directed Arithmetic Tensor Geometry · Neon 144 · Bermond–Thomassen $k = 4$ Siege, Round 7

## 1. Conventions, Imported Foundations, and Strict Anti-Zeno Scope

All digraphs are finite, simple, and loopless; an *orientation* forbids opposite arcs (digons). Write $O_G(v), I_G(v)$ (or $O(v), I(v)$ when $G = D$ is clear) for open out- and in-neighborhoods, $O(S) = \bigcup_{v \in S} O(v)$, $I(S) = \bigcup_{v \in S} I(v)$, $U(S) = \{z : S \subseteq O(z)\}$, and $E_D(K) = I_D(K) \setminus K$ for external predecessors of an induced cycle $K$. Write $\nu(G)$ for the maximum number of vertex-disjoint directed cycles, $\nu_\Delta(G)$ for the maximum number of vertex-disjoint directed triangles, and $Y$ for the union of all directed triangles in $D$. A **`MinCEK4`** is a finite nonempty oriented, strongly connected, arc-dominated, $7$-out-regular digraph with $\nu(D) \le 3$. For each $v \in V(D)$, arc domination ensures $\delta^-(D[I_D(v)]) \ge 1$, so we fix a shortest (hence induced) cycle $C_v \subseteq I_D(v)$.

Verified inputs imported from Rounds 4–6 (with explicit dependency tags):
* **Ordinary BT $k = 2$ & Two-Exception BT $k = 2$ `[McCuaig-free]`** (`DATG/Targets/BT/ExactK3.lean`): any nonempty orientation with $\delta^+ \ge 2$ and at most two vertices of out-degree $2$ has $\nu \ge 2$.
* **External Predecessor Cycle Lemma `[McCuaig-free]`** (Round 4 §3): for any induced cycle $K$ in an arc-dominated orientation, $E_D(K)$ has internal $\delta^- \ge 1$ and contains an induced cycle.
* **4-Strong-Connectivity & Forbidden $K_{4,4}$ at Girth $\ge 4$ `[McCuaig-free]`** (Round 5 Theorem 8(a), kernel-verified in `K4InCycleStructure.lean`): every triangle-free `MinCEK4` is $4$-strongly-connected and forbids $K_{4,4}$.
* **Sharp Four-Exception Theorem (`e_gen = e_ori = 4`) & $|U(T)| \ge 5$ `[Uses McCuaig Classification]`** (Round 4 §§2–6): every triangle $T$ in a `MinCEK4` satisfies $|U(T)| \ge 5$, and every induced cycle $A$ satisfies Formula (3) ($\max h_A \ge 4$ or $|\{z : h_A(z) = 3\}| \ge 5$).
* **3-Cut Structure & Forbidden $K_{4,4}$ on $Y$ `[Uses McCuaig Classification]`** (Round 6 Theorem 7): in any 3-cut $D - Q = A \sqcup B$ (no $B \to A$), $Q$ is a triangle, $A$ is acyclic, $Q \to A$ completely, every target in $B$ of an $A$-row misses $Q$ completely, $A \cap Y = \varnothing$, and **no $4$ distinct vertices of $Y$ share $4$ common targets**.
* **`(3, 2, 2)` Exchange Reduction `[Uses McCuaig Classification]`** (Round 6 Theorem 9): in a `MinCEK4` with $\nu_\Delta = 3$, starting from any triple of disjoint triangles and allowing all `(3, 2, 2)` swaps reaches either (i) a triple whose complementary sinks all have shape `(3, 3, 1)`, or (ii) a terminal SCC with fixed-position profile strictly **`(2, 2, 2)`** or **`(2, 2, 1)`** (and $S \neq \varnothing$, initial vertex $s_0 \in S$ has $C_{s_0} \subseteq P$, hence $\nu(W) \le 2$, and the three post-fixed changing occupant sets cannot be pairwise disjoint).

Zero finite order-interval shaving is performed anywhere. Every theorem below is an **all-$N$ pure-analytic structural theorem**. All finite arithmetic grids, case-exhaustion checks, and adversarial controls are independently verified in [verify_neon144.py](verify_neon144.py).

---

## 2. Target 1 (Flagship Closure of Subcase 1B): Complete All-$N$ Pure-Analytic Elimination of ALL Periodic `(3, 2, 2)` Exchange SCCs in `MinCEK4`

### Lemma 1 (Universal Earliest-Arc Lemma for $S \to W$) `[Uses McCuaig Classification]`

*In any terminal SCC $\mathcal{C}$ of `(3, 2, 2)` exchanges (or extended `(3, 2, 2) + (3, 3, 1)` exchanges) in a `MinCEK4` $D$ with partition $V(D) = P \sqcup W \sqcup S$, let $w \in W$ satisfy $I_D(w) \cap S \neq \varnothing$, and let $u \in S$ be earliest in a topological ordering of the DAG $S$ such that $u \to w$. Then:*
1. *$I_D(u) \cap I_D(w) \subseteq P \cap I_D(w)$ has size $\le 2$, and in particular **$P \cap I_D(w) = \varnothing \implies S \not\to w$**.*
2. *The arc $u \to w$ lies on **zero** directed triangles in $D$, hence $I_D(u) \cap O_D(w) = \varnothing$.*
3. *Consequently **$C_u \subseteq I_D(u) \subseteq S \cup (P \setminus O_D(w))$**.*

**Proof.** Let $p \in I_D(u) \cap I_D(w)$. We cannot have $p \in S$ (since $p \to u$ would precede $u$ in $S$ while $p \to w$, contradicting minimality of $u$), and we cannot have $p \in W$ (since there are zero arcs $W \to S$ by Round 6 Theorem 9). Thus $I_D(u) \cap I_D(w) \subseteq P \cap I_D(w)$. By arc domination of $u \to w$, $I_D(u) \cap I_D(w) \neq \varnothing$, giving $P \cap I_D(w) \neq \varnothing$. Every $w \in W$ misses at most two vertices of $P$ at its entry step, so $|P \cap I_D(w)| \le 2 < 5$. Any triangle $(u, w, t)$ would have $U(u, w, t) \subseteq I_D(u) \cap I_D(w)$ of size $\le 2 < 5$, impossible. Hence $I_D(u) \cap O_D(w) = \varnothing$. Since $W \to S = \varnothing$, $I_D(u) \subseteq P \cup S$, giving $C_u \subseteq I_D(u) \subseteq S \cup (P \setminus O_D(w))$. $\square$

---

### Theorem 1 (Complete All-$N$ Elimination of Profile `(2, 2, 2)`) `[Uses McCuaig Classification]`

*No `MinCEK4` $D$ with $\nu_\Delta(D) = 3$ admits a terminal `(3, 2, 2)` exchange SCC with fixed-position profile **`(2, 2, 2)`**.*

**Proof (100% pure-analytic, all finite $N$).** Suppose such a terminal SCC $\mathcal{C}$ exists. Label the three triangles $T_i = (r_i, f_i, a_i)$ ($r_i \to f_i \to a_i \to r_i$, $i \in \{1, 2, 3\}$), with $P = \{r_1, f_1, r_2, f_2, r_3, f_3\}$ fixed and $A_1, A_2, A_3$ the occupant sets of $a_1, a_2, a_3$, so $W = A_1 \cup A_2 \cup A_3 \subseteq Y$ and $S \neq \varnothing$. By Round 6 Theorem 9:
* $O(r_i) \cap W = \varnothing$, $O(f_i) \cap W = A_i$ (so $|A_i| \le 7$), and every $w \in A_i$ sends to $r_i$ and to the occupant of $A_i$ it displaced, so $\delta^+(W[A_i]) \ge 1$ and $A_i$ contains a directed cycle ($|A_i| \ge 3$).
* $I(w) \cap P = \{f_i : w \in A_i\}$ has size $\le 2$, so **$A_1 \cap A_2 \cap A_3 = \varnothing$**, and $A_1, A_2, A_3$ are not pairwise disjoint (else three disjoint cycles in $W$ plus $C_{s_0} \subseteq P$ give four). Also $\nu(W) \le 2$.
* At entry of $w \in W$, $O_D(w) \subseteq P \cup \{a_1, a_2, a_3\}$ (the $9$ current roots, pairwise distinct) and $w$ misses $2$ roots in two different triangles, including its predecessor(s) in $P$. Hence $|O_D(w) \cap P| \in \{4, 5\}$ and **$2 \le d^+_W(w) \le 3$**:
  * If $w \in A_i \cap A_j$ ($i \neq j$, an *overlap* vertex), then $w$ misses $f_i, f_j \in P$, so $O_D(w) \cap P = \{r_1, r_2, r_3, f_k\}$ and **$d^+_W(w) = 3$** (hitting one current occupant in each of $A_1, A_2, A_3$).
  * If $w \in A_i \setminus (A_j \cup A_k)$ (a *private* vertex) and **$d^+_W(w) = 2$**, then $|O_D(w) \cap P| = 5$ forces **$O_D(w) \cap P = P \setminus \{f_i\} = \{r_1, r_2, r_3, f_j, f_k\}$**!
  * If $w$ is private and $d^+_W(w) = 3$, then $O_W(w)$ hits one current occupant in each of $A_1, A_2, A_3$.

**Step 1 (Theorem-7 Overlap/Degree-2 Cap and Transversal Feedback Property).**
Write $o_{ij} = |A_i \cap A_j|$ and $d_i = |\{w \in A_i \setminus (A_j \cup A_k) : d^+_W(w) = 2\}|$. For $\{i, j, k\} = \{1, 2, 3\}$, the sets $A_i \cap A_j$, $D_i$, and $D_j$ (where $D_\ell$ is the set of private degree-$2$ vertices in $A_\ell$) are pairwise disjoint subsets of $W \subseteq Y$ whose members all hit $\{r_1, r_2, r_3, f_k\}$. By Round 6 Theorem 7,
$$o_{12} + d_1 + d_2 \le 3, \qquad o_{13} + d_1 + d_3 \le 3, \qquad o_{23} + d_2 + d_3 \le 3. \tag{1.1}$$
Summing gives $(o_{12} + o_{13} + o_{23}) + 2(d_1 + d_2 + d_3) \le 9$.

Next, for **every** pairwise distinct triple $(a_1, a_2, a_3) \in A_1 \times A_2 \times A_3$, the three triangles $T_i(a_i) = (r_i, f_i, a_i)$ exist simultaneously in $D$ and are pairwise disjoint, so **$W \setminus \{a_1, a_2, a_3\}$ is acyclic**. By Hall's Marriage Theorem on $\{1, 2, 3\}$ vs $W \setminus C$ (re-verified exhaustively in [verify_neon144.py](verify_neon144.py)), **every directed cycle $C \subseteq W$ satisfies**:
$$\exists i:\ A_i \subseteq C \qquad\text{or}\qquad \exists i \neq j:\ |(A_i \cup A_j) \setminus C| \le 1 \qquad\text{or}\qquad |W \setminus C| \le 2. \tag{1.2}$$

**Step 2 (Elimination of $\nu(W) = 1$).**
Suppose $\nu(W) = 1$. Since $\delta^+(W) \ge 2$, two-exception BT $k = 2$ forces $d_1 + d_2 + d_3 \ge 3$. Since each $A_i$ contains a cycle and $\nu(W) = 1$, every pair $A_i, A_j$ intersects, so $o_{12}, o_{13}, o_{23} \ge 1$. Combined with $\sum o_{ij} + 2\sum d_i \le 9$, this collapses uniquely to:
$$o_{12} = o_{13} = o_{23} = 1 \quad (A_i \cap A_j = \{x_{ij}\}), \qquad d_1 = d_2 = d_3 = 1 \quad (D_i = \{v_i\}).$$
1. *$S \not\to v_1$:* If $S \cap I_D(v_1) \neq \varnothing$, Lemma 1 gives a cycle $C_u \subseteq S \cup (P \setminus O_D(v_1)) = S \cup \{f_1\}$. Take any cycle $C_1 \subseteq A_1$; since $v_2 \in A_2 \setminus (A_1 \cup A_3)$ and $v_3 \in A_3 \setminus (A_1 \cup A_2)$ are distinct and outside $A_1 \supseteq C_1$, $(C_u, C_1, T_2(v_2), T_3(v_3))$ are four disjoint cycles in $D$, contradiction.
2. *Universal predecessors of $T_1(v_1) = (r_1, f_1, v_1)$:* Put $U_1 = U(r_1, f_1, v_1)$ ($|U_1| \ge 5$). We have $U_1 \cap S = \varnothing$ (as $S \not\to v_1$), $U_1 \cap P = \varnothing$ (as $I_D(v_1) \cap P = \{f_1\}$ and $f_1 \notin U_1$), and $U_1 \cap A_1 = \varnothing$ (as $f_1 \to A_1$). Hence $U_1 \subseteq (A_2 \setminus A_1) \cup (A_3 \setminus A_1) \subseteq W \subseteq Y$. Every $z \in U_1 \cap A_2$ hits $\{r_1, f_1, r_2, v_1\}$, so $|U_1 \cap A_2| \le 3$ by Theorem 7; symmetrically $|U_1 \cap A_3| \le 3$. Therefore
   $$|U_1 \cap (A_2 \setminus (A_1 \cup A_3))| = |U_1| - |U_1 \cap A_3| \ge 5 - 3 = 2, \qquad |U_1 \cap (A_3 \setminus (A_1 \cup A_2))| \ge 2.$$
3. *Chordlessness of $A_1, A_2, A_3$:* For every $a_2 \in A_2$, $(v_1, a_2, v_3)$ is a pairwise distinct transversal, so $W \setminus \{v_1, a_2, v_3\}$ is acyclic. A shortest cycle $C_2 \subseteq A_2$ avoids $\{v_1, v_3\}$, hence must contain every $a_2 \in A_2$; thus $A_2 = C_2$ is a chordless cycle. By symmetry $A_1, A_3$ are chordless cycles too.
4. *Killer cycle:* Since $A_1$ is chordless and $d^+_W(v_1) = 2$, $v_1$ has one exit in $A_1$ and one exit $u \in W \setminus A_1$; by symmetry between $2$ and $3$, assume $u \in A_2 \setminus A_1$. Pick two distinct $w_1, w_2 \in U_1 \cap (A_2 \setminus (A_1 \cup A_3))$. By orientation ($v_1 \to u$), $u \notin \{w_1, w_2\}$. Follow the cycle $A_2$ from $u$ to the first vertex encountered in $\{w_1, w_2\}$, say $w_1$, and close via $w_1 \to v_1$ to obtain a directed cycle $C^* \subseteq \{v_1\} \cup (A_2 \setminus \{w_2\})$. Now $x_{13} \in A_1 \cap A_3$, $w_2 \in A_2 \setminus (A_1 \cup A_3)$, and $v_3 \in A_3 \setminus (A_1 \cup A_2)$ are pairwise distinct and all avoid $C^*$, so $(C^*, T_1(x_{13}), T_2(w_2), T_3(v_3))$ are four disjoint cycles, contradiction!

**Step 3 (Elimination of $\nu(W) = 2$).**
Since $\nu(W) \le 2$ and Step 2 kills $\nu(W) = 1$, fix two vertex-disjoint **chordless** cycles $K_1, K_2 \subseteq W$. Because $|W \setminus K_1| \ge |K_2| \ge 3$ and $|W \setminus K_2| \ge |K_1| \ge 3$, neither satisfies $|W \setminus K| \le 2$ in (1.2). If $K_1$ satisfies $|(A_i \cup A_j) \setminus K_1| \le 1$, then $|K_2 \cap (A_i \cup A_j)| \le 1$, leaving $|A_i \setminus K_2| \ge 2$ and $|A_j \setminus K_2| \ge 2$, which forces $A_k \subseteq K_2$ by (1.2). Thus up to swapping $K_1, K_2$ and permuting $\{1, 2, 3\}$, **$A_1 \subseteq K_1$**. Because $K_1$ is chordless and $\delta^+(W[A_1]) \ge 1$, every $v \in A_1$ must send to its unique successor $v^+$ on $K_1$, forcing **$A_1 = K_1$** (a chordless cycle). Since $A_1 \cap K_2 = \varnothing$, $|A_1 \setminus K_2| \ge 3$, so (1.2) applied to $K_2$ forces either $A_2 \subseteq K_2$ (or $A_3 \subseteq K_2$), or $|(A_2 \cup A_3) \setminus K_2| = 1$.

* **Subcase A2 ($A_2 \not\subseteq K_2$, $A_3 \not\subseteq K_2$, and $|(A_2 \cup A_3) \setminus K_2| = 1$):**
  The unique vertex $z \in (A_2 \cup A_3) \setminus K_2$ lies in $A_2 \cap A_3$, hence $z \notin A_1$ (as $A_1 \cap A_2 \cap A_3 = \varnothing$). Since $K_1 = A_1$ avoids $K_2$, we obtain **$A_1 \cap (A_2 \cup A_3) = \varnothing$**. If $A_2 \subseteq A_3$, then $|A_2| \le |A_2 \cap A_3| \le 3$ forces $|A_2| = 3$, so $A_2$ is itself a chordless triangle disjoint from $K_1 = A_1$, reducing to Subcase A1 below; symmetrically if $A_3 \subseteq A_2$. Otherwise pick $x_2 \in A_2 \setminus A_3$, $x_3 \in A_3 \setminus A_2$, and cycles $C_2 \subseteq A_2$, $C_3 \subseteq A_3$ (both disjoint from $K_1 = A_1$).
  * Any $w \in A_1$ is private ($f_1 \in P \setminus O_D(w)$, $|P \setminus O_D(w)| \le 2$), so $P \setminus O_D(w)$ avoids either $\{r_3, f_3\}$ or $\{r_2, f_2\}$. If $S \to w$, Lemma 1 gives $C_u \subseteq S \cup (P \setminus O_D(w))$, yielding either $(C_u, K_1, C_2, T_3(x_3))$ or $(C_u, K_1, C_3, T_2(x_2))$ as four disjoint cycles, impossible. Thus **$S \not\to A_1$**.
  * Hence for every $w \in A_1$, all $\ge 5$ vertices of $U(r_1, f_1, w)$ lie in $W \setminus A_1$, giving $e(W \setminus A_1, A_1) \ge 5|A_1| \ge 15$.
  * Conversely, at entry of any $x \in W \setminus A_1$, $O_W(x) \subseteq \{a_1, a_2, a_3\}$; since $A_1 \cap (A_2 \cup A_3) = \varnothing$, $O_W(x) \cap A_1 \subseteq \{a_1\}$ has size $\le 1$. Thus $15 \le e(W \setminus A_1, A_1) \le |W \setminus A_1| = |A_2 \cup A_3| \le 7 + 7 - 1 = 13$ (using $z \in A_2 \cap A_3$), contradiction!

* **Subcase A1 ($A_1 = K_1$ and $A_2 = K_2$ are disjoint chordless cycles, $A_1 \cap A_2 = \varnothing$):**
  Set $R_3 = A_3 \setminus (A_1 \cup A_2)$.
  * *Subcase A1.1 ($R_3 \neq \varnothing$):* Fix $r \in R_3$. For any arcs $a \to y$ ($a \in A_1, y \in A_2$) and $b \to x$ ($b \in A_2, x \in A_1$), the cycle $C = (a \to y \leadsto_{A_2} b \to x \leadsto_{A_1} a) \subseteq A_1 \cup A_2$ omits $r \in R_3$; if $x \neq a^+$ and $y \neq b^+$, then $(a^+, b^+, r)$ is a transversal disjoint from $C$, contradiction. Thus **either $x = a^+$ or $y = b^+$**!
    Also, any private degree-$2$ vertex $v_1 \in A_1$ has $S \not\to v_1$ (else Lemma 1 gives $C_u \subseteq S \cup \{f_1\}$, yielding $(C_u, A_1, T_2(b), T_3(r))$ for any $b \in A_2$), so $U(r_1, f_1, v_1) \subseteq A_2 \cup R_3$ has size $\ge 5$; by Theorem 7 on $\{r_1, f_1, r_3, v_1\}$, $|U(r_1, f_1, v_1) \cap A_3| \le 3$, leaving $|U(r_1, f_1, v_1) \cap (A_2 \setminus A_3)| \ge 2$. Hence **every degree-$2$ vertex in $A_1$ receives from $\ge 2$ vertices of $A_2$** (and symmetrically for $A_2$).
    Let $E_1 = \{a \in A_1 : O_W(a) \cap A_2 \neq \varnothing\}$ ($e_1 = |E_1|$) and $E_2 = \{b \in A_2 : O_W(b) \cap A_1 \neq \varnothing\}$ ($e_2 = |E_2|$). Every degree-$3$ vertex of $A_1$ hits $A_2$, so $e_1 \ge |A_1| - d_1$ and $e_2 \ge |A_2| - d_2$; by symmetry assume $e_1 \ge e_2$:
    1. *$e_1 \ge 3, e_2 \ge 2$:* Pick $b_1 \neq b_2$ in $E_2$ with exits $b_1 \to x_1, b_2 \to x_2$ in $A_1$. Pick $a \in E_1$ with $a^+ \notin \{x_1, x_2\}$ and $a \to y \in A_2$; the mixed-cycle rule forces $y = b_1^+$ and $y = b_2^+$, impossible.
    2. *$e_1 = e_2 = 2$:* Write $E_1 = \{a_1, a_2\}$ ($a_i \to y_i \in A_2$) and $E_2 = \{b_1, b_2\}$ ($b_i \to x_i \in A_1$). If $\{y_1, y_2\} \neq \{b_1^+, b_2^+\}$, some $b_i$ has $b_i^+ \notin \{y_1, y_2\}$, forcing $x_i = a_1^+ = a_2^+$, impossible. So WLOG $y_1 = b_1^+, y_2 = b_2^+$. Now for *every* arc $b_1 \to x$ ($x \in A_1$), comparing with $a_2 \to b_2^+$ forces $x = a_2^+$; and for *every* arc $b_2 \to x$, comparing with $a_1 \to b_1^+$ forces $x = a_1^+$. Thus every vertex of $A_1$ receives at most one arc from $A_2$, contradicting $d_1 \ge |A_1| - e_1 \ge 1$!
    3. *$e_2 = 1$ ($E_2 = \{b\}$, $b \to x \in A_1$):* Then $d_2 \ge |A_2| - 1 \ge 2$, so there is a degree-$2$ vertex $v_2 \in A_2 \setminus \{b^+\}$. It receives from two distinct $a_1, a_2 \in A_1$, forcing $x = a_1^+ = a_2^+$, impossible.
    4. *$e_2 = 0$:* Then $d_2 = |A_2| \ge 3$, so (1.1) forces $d_2 = |A_2| = 3$ and $o_{23} = 0$. Hence $A_2 \cap (A_1 \cup A_3) = \varnothing$, $A_1 \cap A_3 \neq \varnothing$ (non-disjointness of the three sets), $S \not\to A_2$ (all $3$ vertices of $A_2$ have degree $2$), and $|O_W(z) \cap A_2| \le 1$ for all $z \in W \setminus A_2$, yielding $15 = 5|A_2| \le e(W \setminus A_2, A_2) \le |A_1 \cup A_3| \le 7 + 7 - 1 = 13$, contradiction!

  * *Subcase A1.2 ($R_3 = \varnothing$, so $W = A_1 \sqcup A_2$ and $A_3 \subseteq A_1 \cup A_2$):*
    By (1.1) with $d_3 = 0$, $o_{13} + d_1 \le 3$ and $o_{23} + d_2 \le 3$. Every $u \in A_1$ sends $d^+_W(u) - 1 \in \{1, 2\}$ arcs to $A_2$ (and $2$ if $u \in A_1 \cap A_3$); symmetrically for $A_2 \to A_1$. Since $o_{13} + o_{23} = |A_3| \ge 3$, assume WLOG **$o_{13} \ge 2$**.
    *Claim:* For any distinct $z_1, z_2 \in A_1 \cap A_3$ and any arc $b \to x$ ($b \in A_2, x \in A_1$), $x$ cannot lie in the region where $z_2 \in (z_1, x)_{A_1}$ and $|(z_1, x)_{A_1}| \ge 2$.
    *Proof of Claim:* Since $z_1 \in A_1 \cap A_3$, $d^+_W(z_1) = 3$, so $z_1$ sends two distinct arcs to $A_2$; choose $y \in O_W(z_1) \cap A_2$ with $y \neq b^+$. Form $C = (z_1 \to y \leadsto_{A_2} b \to x \leadsto_{A_1} z_1)$. Then $b^+ \in A_2 \setminus C$, and $U_1 := A_1 \setminus C$ is the open arc $(z_1, x)_{A_1}$ (note for $x = z_1$, $U_1 = A_1 \setminus \{z_1\}$ has size $\ge 2$ and contains $z_2$). If $z_2 \in U_1$ and $|U_1| \ge 2$, pick $a_1 \in U_1 \setminus \{z_2\}$; then $(a_1, b^+, z_2)$ is a pairwise distinct transversal disjoint from $C$, contradiction! $\square$
    Thus $x$ must lie in $[z_1^+, z_2]_{A_1}$ unless $z_2 = z_1^+$ and $x = z_2^+$; symmetrically $x \in [z_2^+, z_1]_{A_1}$ unless $z_1 = z_2^+$ and $x = z_1^+$. Because $[z_1^+, z_2]_{A_1}$ and $[z_2^+, z_1]_{A_1}$ are disjoint and $|A_1| \ge 3$ prevents both $z_2 = z_1^+$ and $z_1 = z_2^+$, at most **one** vertex $x \in A_1$ satisfies both constraints (checked exhaustively for all $L \in [3, 9]$ in [verify_neon144.py](verify_neon144.py)). Hence $|O_W(A_2) \cap A_1| \le 1$, so NO vertex of $A_2$ can send $2$ arcs to $A_1$; therefore $d_2 = |A_2| \ge 3$, forcing $d_2 = |A_2| = 3$, $o_{23} = 0$, and $o_{13} = |A_3| = 3$. Applying the Claim to all pairs among three distinct $z_1, z_2, z_3 \in A_1 \cap A_3$ leaves **zero** surviving targets $x \in A_1$ (for $|A_1| \ge 4$ some pair is non-adjacent; for $|A_1| = 3$, $\{z_3\} \cap \{z_1\} = \varnothing$), contradicting that every $b \in A_2$ sends at least one arc to $A_1$! $\blacksquare$

---

### Theorem 2 (Complete All-$N$ Elimination of Profile `(2, 2, 1)`) `[Uses McCuaig Classification]`

*No `MinCEK4` $D$ with $\nu_\Delta(D) = 3$ admits a terminal `(3, 2, 2)` exchange SCC with fixed-position profile **`(2, 2, 1)`**.*

**Proof (100% pure-analytic, all finite $N$).** Suppose such a terminal SCC $\mathcal{C}$ exists. Label the triangles $T_1 = (r_1, f_1, a_1)$, $T_2 = (r_2, f_2, a_2)$, and $T_3 = (f_3, a_3, b_3)$ ($f_3 \to a_3 \to b_3 \to f_3$), with $P = \{r_1, f_1, r_2, f_2, f_3\}$ fixed and changing occupant sets $A_1, A_2, A_3, B_3$, so $W = A_1 \cup A_2 \cup A_3 \cup B_3 \subseteq Y$ and $S \neq \varnothing$. By Round 6 Theorem 9:
* $O(r_1) \cap W = O(r_2) \cap W = \varnothing$, $O(f_i) \cap W = A_i$ ($|A_i| \le 7$, $i = 1, 2, 3$), and each of $A_1, A_2, A_3, B_3$ contains a directed cycle (size $\ge 3$).
* Every $b \in B_3$ sends to $f_3$, so **$A_3 \cap B_3 = \varnothing$**. At entry into $b_3$, $b$ misses its changing predecessor $a_3 \in W$ and at most one root in $T_1 \cup T_2$; hence $|I(b) \cap P| \le 1$ (so **$B_3 \cap A_1 \cap A_2 = \varnothing$**), $|O(b) \cap P| \ge 4$, and $d^+_W(b) \in \{2, 3\}$. Specifically:
  * If $b \in B_3 \cap A_1$, then $f_1 \to b$ forces $O_D(b) \cap P = \{r_1, r_2, f_2, f_3\}$, $P \setminus O_D(b) = \{f_1\}$, and $d^+_W(b) = 3$. By Theorem 7, **$|B_3 \cap A_1| \le 3$** and symmetrically **$|B_3 \cap A_2| \le 3$**.
  * Every $w \in A_1 \cup A_2 \cup A_3$ misses $f_i \in P$ and at most one other vertex of $P$, giving $d^+_W(w) \in \{3, 4\}$ and $A_1 \cap A_2 \cap A_3 = \varnothing$; in particular, every $w \in A_3 \cap (A_1 \cup A_2)$ misses two vertices of $P$, so **$d^+_W(w) = 4$**!
  * Also, for every $a_3 \in A_3, b_3 \in B_3$ with $a_3 \to b_3$, the triangle $(f_3, a_3, b_3)$ exists in $D$ (since $f_3 \to a_3$ and $b_3 \to f_3$).

Fix disjoint cycles $C_{A_3} \subseteq A_3$ and $C_{B_3} \subseteq B_3$ (disjoint since $A_3 \cap B_3 = \varnothing$).

**Step 1 (Exhaustive 3-way split from $C_{A_3}, C_{B_3}$ & Elimination of Case 3).**
If there exist distinct $a_1 \in A_1 \setminus (C_{A_3} \cup C_{B_3})$ and $a_2 \in A_2 \setminus (C_{A_3} \cup C_{B_3})$, then $(T_1(a_1), T_2(a_2), C_{A_3}, C_{B_3})$ are four disjoint cycles in $D$, contradiction. Hence either (up to $1 \leftrightarrow 2$) $A_1 \subseteq C_{A_3} \cup C_{B_3} \subseteq A_3 \cup B_3$, OR:

* *Case 3 ($|(A_1 \cup A_2) \setminus (C_{A_3} \cup C_{B_3})| = 1$ with unique omitted vertex $z \in (A_1 \cap A_2) \setminus (A_3 \cup B_3)$):*
  Then $W \setminus \{z\} = A_3 \sqcup B_3$. The triple $(T_1(z), C_{A_3}, C_{B_3})$ forces $S \cup \{r_2, f_2, f_3\}$ acyclic; $(T_2(z), C_{A_3}, C_{B_3})$ forces $S \cup \{r_1, f_1, f_3\}$ acyclic. By Lemma 1, any $w \in W$ receiving from $S$ must have $P \setminus O_D(w)$ meeting *both* $\{r_1, f_1\}$ and $\{r_2, f_2\}$. No $w \in B_3$ satisfies this ($|P \setminus O_D(w)| \le 1$), and no $w \in A_3$ satisfies this ($f_3 \in P \setminus O_D(w)$ and $|P \setminus O_D(w)| \le 2$). Thus $S \not\to (W \setminus \{z\})$.
  Since every $w \in W$ has $d^-_D(w) \ge 7$ (Round 6 Theorem 9), every $w \in A_3$ has $d^-_W(w) \ge 7 - 2 = 5$ and $d^+_W(w) \le 4$; every $w \in B_3$ has $d^-_W(w) \ge 7 - 1 = 6$ and $d^+_W(w) \le 3$; and $z$ has $d^-_W(z) \ge 1$ (from its replacement in $A_1$) and $d^+_W(z) \le 4$. Summing over $W$:
  $$0 = \sum_{w \in W} \bigl(d^-_W(w) - d^+_W(w)\bigr) \ge |A_3| + 3|B_3| - 3 \ge 3 + 9 - 3 = 9 > 0,$$
  contradiction!

Thus from here on, **$A_1 \subseteq C_{A_3} \cup C_{B_3} \subseteq A_3 \cup B_3$**.

**Step 2 (Proof that $B_0 := B_3 \setminus (A_1 \cup A_2) = \varnothing$).**
Suppose $b \in B_0$. Then $I_D(b) \cap P = \varnothing$, so Lemma 1 gives $S \not\to b$, hence $I_D(b) \subseteq W$ and $d^-_W(b) = d^-_D(b) \ge 7$. At entry of any $w \in W$, $O_W(w) \subseteq \{a_1, a_2, a_3, b_3\}$; since $B_0 \cap (A_1 \cup A_2 \cup A_3) = \varnothing$, $|O_W(w) \cap B_0| \le 1$. Double-counting $e(W, B_0)$ gives
$$7|B_0| \le e(W, B_0) \le |W| = |A_1 \cup A_2 \cup A_3| + |B_0| \implies 6|B_0| \le |A_1 \cup A_2 \cup A_3|.$$
Since $A_1 \subseteq A_3 \cup B_3$, we have $A_1 \cup A_2 \cup A_3 \subseteq A_3 \cup A_2 \cup (A_1 \cap B_3)$, so $|A_1 \cup A_2 \cup A_3| \le 7 + 7 + 3 = 17$, forcing **$|B_0| \le 2$**. Now let $(f_3, a_3, b)$ be a departure triangle of $b$, and put $U = U(f_3, a_3, b)$ ($|U| \ge 5$). Because $U \subseteq I_D(b) \subseteq W$ and $U \to f_3$ forbids $U \cap A_3 \neq \varnothing$, we have $U \subseteq W \setminus A_3 = (B_3 \cap A_1) \cup (A_2 \setminus A_3) \cup (B_0 \setminus \{b\})$. Every vertex of $(B_3 \cap A_1) \cup A_2$ hits $r_2$, and $|B_0 \setminus \{b\}| \le 1$, so at least $5 - 1 = 4$ vertices of $U \subseteq W \subseteq Y$ hit $\{f_3, a_3, b, r_2\}$, contradicting Theorem 7!

Therefore **$B_0 = \varnothing$**, so $B_3 = (B_3 \cap A_1) \sqcup (B_3 \cap A_2)$, **$\delta^+(W) \ge 3$**, and every vertex of $W \setminus A_3 = (B_3 \cap A_1) \cup (A_2 \setminus A_3)$ hits $r_2$.

**Step 3 (Every $b \in B_3$ receives from $S$).**
Suppose some $b \in B_3 \cap A_i$ ($i \in \{1, 2\}$) has $S \not\to b$. Let $(f_3, a_3, b)$ be a departure triangle of $b$ and $U = U(f_3, a_3, b)$ ($|U| \ge 5$). Then $U \cap S = \varnothing$ and $U \cap P \subseteq I_D(b) \cap P = \{f_i\}$ (size $\le 1$), leaving $|U \cap W| \ge 4$ with $U \cap W \subseteq W \setminus A_3$. Since every vertex of $W \setminus A_3$ hits $r_2$, all $\ge 4$ vertices of $U \cap W \subseteq Y$ hit $\{f_3, a_3, b, r_2\}$, contradicting Theorem 7!
Thus $S$ sends an arc to every $b \in B_3$. By Lemma 1 (since $P \setminus O_D(b) = \{f_i\}$ for $b \in B_3 \cap A_i$):
$$\text{if } B_3 \cap A_i \neq \varnothing,\text{ then there exists a cycle } C_{u_i} \subseteq S \cup \{f_i\} \quad (i = 1, 2). \tag{2.1}$$

**Step 4 (Elimination of Corner 1: $A_2 \setminus (C_{A_3} \cup C_{B_3}) \neq \varnothing$).**
Pick $a_2^* \in A_2 \setminus (C_{A_3} \cup C_{B_3})$. The triple $(T_2(a_2^*), C_{A_3}, C_{B_3})$ forces **$S \cup \{r_1, f_1, f_3\}$ acyclic**. By (2.1), $C_{u_1} \subseteq S \cup \{f_1\}$ cannot exist, so **$B_3 \cap A_1 = \varnothing$**! Hence $B_3 \subseteq A_2$ ($|B_3| = 3$), **$A_1 \subseteq A_3$** (so $A_1 \cap A_2 = \varnothing$ and every $w \in A_1$ has $d^+_W(w) = 4$), and $C_{u_2} \subseteq S \cup \{f_2\}$ exists by (2.1). Also $S \not\to A_1$ (every $w \in A_1 \subseteq A_3$ has $P \setminus O_D(w) = \{f_1, f_3\}$, contradicting acyclicity of $S \cup \{r_1, f_1, f_3\}$ via Lemma 1).
* *If $A_3 = A_1$:* Pick any $w \in A_1$. Since $S \not\to w$ and $I_D(w) \cap P = \{f_1, f_3\}$, $U(r_1, f_1, w)$ has at most $f_3$ in $P$, leaving $\ge 4$ vertices in $W \setminus A_1 = W \setminus A_3 \subseteq A_2$. All $\ge 4$ lie in $Y$ and hit $\{r_1, f_1, w, r_2\}$, contradicting Theorem 7!
* *If $A_3 \setminus A_1 \neq \varnothing$:* Pick any $a_3 \in A_3 \setminus A_1$ and its triangle partner $b_3 \in B_3$ ($a_3 \to b_3$). Since $C_{u_2} \subseteq S \cup \{f_2\}$ avoids $\{r_1, f_1, f_3\} \cup W$ and $a_3, b_3 \notin A_1$, for **every** $a_1 \in A_1$ the triple $(C_{u_2}, T_1(a_1), (f_3, a_3, b_3))$ forces **$W \setminus \{a_1, a_3, b_3\}$ acyclic**!
  1. Thus $A_1$ is a chordless cycle ($|A_1| \ge 3$), and every cycle in $W \setminus \{a_3, b_3\}$ contains all of $A_1$; in particular $D' := W \setminus (A_1 \cup \{a_3, b_3\})$ is a DAG.
  2. Every $w \in A_1 \subseteq A_3$ has $d^+_W(w) = 4$, one exit in $A_1$ ($w^+$), and at most two exits in $\{a_3, b_3\}$, hence sends $\ge 1$ exit into $D'$. Let $R(w) \subseteq D'$ be the nonempty set of vertices reachable from $w$ in $D'$. Any sink $s \in R(w)$ of $D'$ has $d^+_W(s) \ge 3$ and $O_W(s) \subseteq A_1 \cup \{a_3, b_3\}$, so $s$ sends to some $z \in A_1$. If $z \neq w^+$, the cycle $(w \leadsto_{D'} s \to z \leadsto_{A_1} w) \subseteq W \setminus \{a_3, b_3\}$ omits $w^+ \in A_1$, impossible! Thus every sink $s \in R(w)$ has $O_W(s) \cap A_1 = \{w^+\}$, forcing **$d^+_W(s) = 3$** and **$O_W(s) = \{w^+, a_3, b_3\}$**.
  3. Consequently the sets $R(w)$ ($w \in A_1$) are pairwise disjoint, producing $|A_1| \ge 3$ distinct sinks $\{s_w : w \in A_1\}$ of $D'$.
  4. *No $s_w$ lies in $A_3$:* Suppose $s_{w_0} \in A_3$. Since $s_{w_0} \in D'$ and $s_{w_0} \to b_3$, $(f_3, s_{w_0}, b_3)$ is a valid triangle with $s_{w_0} \in A_3 \setminus A_1$, so $D'' := W \setminus (A_1 \cup \{s_{w_0}, b_3\})$ is also a DAG and every cycle in $W \setminus \{s_{w_0}, b_3\}$ contains all of $A_1$. Pick two distinct $w_1, w_2 \in A_1 \setminus \{w_0\}$ (since $|A_1| \ge 3$). By disjointness of $R(w)$, both $R(w_1)$ and $R(w_2)$ avoid $s_{w_0}$, and $s_{w_1} \to a_3$, $s_{w_2} \to a_3$ enter $a_3 \in D''$. Following $a_3$ in the DAG $D''$ to a sink $t^*$ of $D''$, both $w_1$ and $w_2$ reach $t^*$ inside $D''$. Since $d^+_W(t^*) \ge 3$, $t^*$ hits some $z \in A_1$, which cannot equal both $w_1^+$ and $w_2^+$, yielding a cycle in $W \setminus \{s_{w_0}, b_3\}$ omitting $w_1^+$ or $w_2^+$, contradiction!
  5. Therefore every $s_w$ lies in $W \setminus A_3 = A_2 \setminus A_3$. Since $s_w \in A_2$ and $d^+_W(s_w) = 3$, $|O_D(s_w) \cap P| = 4$ and $f_2 \to s_w$, forcing $O_D(s_w) \cap P = \{r_1, f_1, r_2, f_3\}$. Also $b_3 \in B_3 \subseteq A_2$ hits $\{r_1, f_1, r_2, f_3\}$ and $b_3 \notin D'$. Hence $\{b_3\} \cup \{s_w : w \in A_1\}$ gives $\ge 4$ vertices of $Y$ hitting $\{r_1, f_1, r_2, f_3\}$, contradicting Theorem 7!

**Step 5 (Elimination of Corner 2: $A_1 \cup A_2 \subseteq C_{A_3} \cup C_{B_3}$).**
Here $W = A_3 \sqcup B_3$; since $A_1 \cap A_2$ meets neither $A_3$ nor $B_3$, we have **$A_1 \cap A_2 = \varnothing$**.
* *Subcase 2A (one of $B_3 \cap A_1, B_3 \cap A_2$ is empty; WLOG $B_3 \cap A_1 = \varnothing$):*
  Then $B_3 \subseteq A_2$ ($|B_3| = 3$, a triangle), $A_1 \subseteq A_3$, and $C_{u_2} \subseteq S \cup \{f_2\}$ exists by (2.1).
  * If $A_3 \setminus A_1 \neq \varnothing$: the exact sink-reachability argument of Step 4 produces $|A_1| \ge 3$ distinct sinks $s_w \in W \setminus A_3 = B_3 \setminus \{b_3\}$, impossible since $|B_3 \setminus \{b_3\}| = 2 < 3$!
  * If $A_3 = A_1$: then $A_2 = B_3$ ($|B_3| = 3$), and every $w \in A_1$ has $d^+_W(w) = 4$. Fix any arc $a_3 \to b_3$ ($a_3 \in A_1, b_3 \in B_3$) and pick two distinct $a_1, a_1' \in A_1 \setminus \{a_3\}$ (since $|A_1| \ge 3$). Any sink of the nonempty DAG $W \setminus \{a_1, a_3, b_3\}$ has $d^+_W = 3$, hence lies in $B_3 \setminus \{b_3\} = \{b_3^+, b_3^-\}$. Since $b_3^+ \to b_3^-$, only $b_3^-$ can be a sink, forcing $O_W(b_3^-) = \{a_1, a_3, b_3\}$. Repeating with $a_1'$ forces $O_W(b_3^-) = \{a_1', a_3, b_3\}$, contradicting $a_1 \neq a_1'$!
* *Subcase 2B (both $B_3 \cap A_1 \neq \varnothing$ and $B_3 \cap A_2 \neq \varnothing$):*
  By (2.1), both $C_{u_1} \subseteq S \cup \{f_1\}$ and $C_{u_2} \subseteq S \cup \{f_2\}$ exist. Fix disjoint cycles $C_1 \subseteq A_1$ and $C_2 \subseteq A_2$. For any arc $a_3 \to b_3$ ($a_3 \in A_3, b_3 \in B_3$):
  * Pick any $a_2 \in A_2 \setminus \{a_3, b_3\}$ (exists since $|A_2| \ge 3$); $C_{u_1}$ forces $W \setminus \{a_2, a_3, b_3\}$ acyclic. Since $a_2 \notin C_1$, $\{a_3, b_3\} \cap C_1 \neq \varnothing$.
  * Symmetrically $C_{u_2}$ forces $\{a_3, b_3\} \cap C_2 \neq \varnothing$.
  Since $C_1 \cap C_2 = \varnothing$, every arc $a_3 \to b_3$ joins $C_1$ and $C_2$. Every $a_3 \in A_3$ has a partner $b_3 \in B_3$ and vice versa, so $W = A_3 \sqcup B_3 = C_1 \sqcup C_2 = A_1 \sqcup A_2$. In particular, every $w \in A_3$ lies in $A_3 \cap (A_1 \cup A_2)$ and has **$d^+_W(w) = 4$**!
  Now fix any arc $a_3 \to b_3$ ($a_3 \in A_3, b_3 \in B_3$). Since $\delta^+(W) \ge 3$, $\delta^+(W \setminus \{a_3, b_3\}) \ge 1$, so $W \setminus \{a_3, b_3\}$ contains a shortest (chordless) cycle $K$. Every $v \in W \setminus \{a_3, b_3\}$ lies in $A_1$ or $A_2$, so $W \setminus \{v, a_3, b_3\}$ is acyclic (via $C_{u_2}$ or $C_{u_1}$), forcing $v \in K$. Thus $K = W \setminus \{a_3, b_3\}$ is a chordless cycle. Every $v \in K$ has $1$ exit in $K$ and at most $2$ exits in $\{a_3, b_3\}$, so $d^+_W(v) \le 3$ on all of $K$. Therefore $A_3 \cap K = \varnothing$, forcing $A_3 \subseteq \{a_3\}$ ($|A_3| \le 1 < 3$), contradiction! $\blacksquare$

### Corollary 1 (Exact All-$N$ Reduction of $\nu_\Delta = 3$ to `(3, 3, 1)`-Only Sink Triples) `[Uses McCuaig Classification]`

*In every `MinCEK4` $D$ with $\nu_\Delta(D) = 3$, starting from any triple of disjoint triangles and allowing all `(3, 2, 2)` swaps terminates in a triple $(T_1, T_2, T_3)$ whose complementary DAG $R = D - (T_1 \cup T_2 \cup T_3)$ has **every sink of shape `(3, 3, 1)`**.* $\square$

---

## 3. Target 1 (Subcase 1A Progress): Double-Dominator $Y$-Membership, Target-Side $K_{4,4}$ Exclusion, and the Exact `(3, 3, 1)` Obstruction

### Theorem 3 (Double-Dominator Cap-3 & Target-Side $K_{4,4}$ Exclusion in `MinCEK4`) `[Uses McCuaig Classification]`

Let $D$ be any `MinCEK4`.
1. **(a) Double-Dominator $Y$-Membership & Cap-3.** For any two vertex-disjoint directed triangles $T_1, T_2$ in $D$,
   $$U(T_1) \cap U(T_2) \subseteq Y \qquad\text{and consequently}\qquad |U(T_1) \cap U(T_2)| \le 3.$$
2. **(b) Target-Side $K_{4,4}$ Exclusion (even off $Y$).** Suppose $U, V \subseteq V(D)$ satisfy $|U| = |V| = 4$ and $U \to V$ completely (with *no* assumption $U \subseteq Y$). Then there exists a 3-cut $D - Q = A \sqcup B$ ($Q$ a triangle, no $B \to A$) such that $V \subseteq B$, $Q \to U \cap A$ ($U \cap A \neq \varnothing$), and **$Q \cap (V \cup O_D(V)) = \varnothing$**. In particular, **no four vertices anywhere in $D$ can share a 4-target set $V$ whose closed out-neighborhood $V \cup O_D(V)$ hits every directed triangle of $D$**.
3. **(c) Structural Lock on `(3, 3, 1)`-Only Sink Triples.** Let $(T_1, T_2, T_3)$ be any `(3, 3, 1)`-only sink triple ($X = T_1 \cup T_2 \cup T_3$, DAG $R = D - X$, sink set $K_0 = K_{23} \sqcup K_{13} \sqcup K_{12}$). Then:
   * $K_0 \subseteq Y$ and $|K_{ij}| \le 3$ for each pair, so $1 \le |K_0| \le 9$.
   * Every $s \in K_0$ has $d^-_D(s) \ge 6$ and $|I_D(s) \cap X| \le 2$, hence **$d^-_R(s) \ge 4$** (and $d^-_R(s) \ge 5$ if $s$ is stuck with $a_1 \not\to s$), so $R_1 = R \setminus K_0 \neq \varnothing$ and no sink of $R$ is a source of $R$.
   * For every $s \in K_{23}$ ($O_D(s) = \{a_0\} \cup T_2 \cup T_3$) and any two vertices $x, y \in V(D)$, **no four vertices of $D$ (even in $R \setminus Y$) share $\{a_1, s, x, y\}$**. In particular, whenever $a_1 \to s$, $U(a_0, a_1, s) \subseteq R \setminus \{s\}$ has size $\ge 5$ and no $4$ members of $U(a_0, a_1, s)$ share any $4$th target.
   * **Extended Exchange Preservation:** Adding Move 2 (`(3, 3, 1)` swap: when $a_1 \to s$, replace $a_2$ by $s$) to `(3, 2, 2)` swaps preserves **all four** core invariants of Lemma 1 and Round 6 Theorem 9: $W \to S = \varnothing$, $|I(w) \cap P| \le 2$, Lemma 1 for $S \to W$, and the Fixed-Vertex Exit Identity ($O(f) \cap W$ equals the occupant set of $f^+$ if $f^+$ changes, and $\varnothing$ otherwise — because in Move 2, $a_2$ is replaced and therefore cannot be fixed, so $f \in \{a_1, a_2\}$ forces $f = a_1$ and $f^+ = a_2$; checked over all $108$ sink states in [verify_neon144.py](verify_neon144.py)).

**Proof.**
* **(a)** Suppose $z \in (U(T_1) \cap U(T_2)) \setminus Y$. By orientation $C_z \subseteq I_D(z)$ avoids $T_1 \cup T_2$. Since $z \notin Y$, no arc goes from $O_D(z) \supseteq T_1 \cup T_2$ to $I_D(z) \supseteq C_z$ (else $z \to u \to v \to z$ is a triangle through $z$). Thus $E_D(C_z)$ avoids $T_1 \cup T_2 \cup C_z$, supplying a fourth disjoint cycle, contradiction. Since every $z \in U(T_1) \cap U(T_2)$ lies in $Y$ and hits all $6$ vertices of $T_1 \cup T_2$, Round 6 Theorem 7 gives $|U(T_1) \cap U(T_2)| \le 3$.
* **(b)** By looplessness, $U \cap V = \varnothing$. Four vertex-disjoint paths from $V$ to $U$ would close independently via $U \to V$ to four disjoint cycles. By unit-vertex Menger linkage, there exists a separator $Q$ of size $\le 3$ separating $V \setminus Q$ from $U \setminus Q$ (both nonempty since $|U| = |V| = 4$). Letting $B$ be the vertices reachable from $V \setminus Q$ in $D - Q$ and $A = (D - Q) \setminus B$, $D - Q = A \sqcup B$ is a 3-cut with $V \setminus Q \subseteq B$ and $U \setminus Q \subseteq A$ ($U \cap A \neq \varnothing$). Pick $u \in U \cap A$. By Round 6 Theorem 7, $Q$ is a triangle and $Q \to A$ completely, so $Q \to u$. Since $u \to V$, orientation forces $Q \cap V = \varnothing$, hence $V \subseteq B$. Again by Theorem 7, every target in $B$ of the $A$-row $u$ misses $Q$ completely, so zero arcs go from $V$ to $Q$, i.e., $Q \cap O_D(V) = \varnothing$.
* **(c)** Every $s \in K_{23} \subseteq U(T_2) \cap U(T_3)$ lies in $Y$ by (a), hence lies on some triangle $T^*$, giving $d^-_D(s) \ge |U(T^*)| + 1 \ge 6$; since $I_D(s) \cap X \subseteq \{a_1, a_2\}$, $d^-_R(s) \ge 4$ (and $\ge 5$ if $a_1 \not\to s$). For $V = \{a_1, s, x, y\}$, we have $a_2 \in O_D(a_1)$ and $\{a_0\} \cup T_2 \cup T_3 = O_D(s)$, so $X = T_1 \cup T_2 \cup T_3 \subseteq V \cup O_D(V)$; thus $D - (V \cup O_D(V)) \subseteq R$ is a DAG (triangle-free), and (b) applies. When $a_1 \to s$, every $z \in U(a_0, a_1, s)$ avoids $T_2 \cup T_3$ (orientation from $s$) and $a_2$ (orientation from $a_1$), so $U(a_0, a_1, s) \subseteq R \setminus \{s\}$, and $V = \{a_0, a_1, s, x\}$ contains $\{a_1, s\}$. $\square$

**Exact Surviving Obstruction for Subcase 1A (`(3, 3, 1)`-only sinks):**
Under extended Move 1 + Move 2 exchanges, two exact obstructions survive: (i) *stuck `(3, 3, 1)` sinks* ($O_D(s) = \{a_0\} \cup T_2 \cup T_3$, $I_D(s) \cap X = \{a_2\}$), and (ii) *Move-2-only periodic profiles* such as `(3, 3, 2)` ($P = \{a_0, a_1\} \cup T_2 \cup T_3$, $W = A_1$ an independent set of $2$ or $3$ vertices with $O_D(w) = P \setminus \{a_1\}$, where every sink of $S$ hits $A_1$). Structurally, deleting $T_3$ maps $K_{23}$ directly onto degree-$4$ `(3, 1)` sinks of the `k = 3` In-Cycle graph $H = D - T_3$ (with $\nu_\Delta(H) = 2$). Closing `(3, 3, 1)`-only sinks therefore appears to require either an intercyclic barrier on $D - (T_2 \cup T_3)$ or resolving `k = 3` In-Cycle for $\nu_\Delta = 2$.

---

## 4. Target 2: All-$N$ Structural Suite for Triangle-Free `MinCEK4` ($g \in \{4, 5, 6\}$) `[McCuaig-free]`

Throughout this section, $D$ is a **triangle-free `MinCEK4`** (oriented, $7$-out-regular, arc-dominated, $\nu(D) \le 3$, girth $g = g(D) \in \{4, 5, 6\}$, and by Round 5 Theorem 8(a) `[McCuaig-free]`, **$4$-strongly-connected** and **$K_{4,4}$-free**).

### Theorem 4 (Universal Shortest-Cycle Zero-Entrance Miracle & Reduction to `k = 3` In-Cycle) `[McCuaig-free]`

*Let $D$ be any triangle-free `MinCEK4` of girth $g \in \{4, 5, 6\}$, and let $C = (a_0, a_1, \dots, a_{g-1})$ be any shortest cycle of $D$ ($|C| = g$). Set $H = D - C$.*
1. **(a) Zero-Entrance Miracle:** *Every vertex $z \notin C$ receiving at least one arc from $C$ satisfies $h_C(z) = |O_D(z) \cap C| \le 2$. Consequently, **every vertex $z \in H$ with $h_C(z) \ge 3$ (equivalently $d^+_H(z) \le 4$) receives ZERO arcs from $C$**, retains its entire in-neighborhood $I_H(z) = I_D(z)$, retains its in-cycle $C_z \subseteq I_H(z)$, and retains common predecessors inside $H$ for every incident arc.*
2. **(b) Reduction to `k = 3` In-Cycle:** *If $\max_{z \notin C} h_C(z) \le 3$, then $H = D - C$ is a **girth-$\ge g$ counterexample to the `k = 3` In-Cycle Conjecture** (in which every arc incident with a degree-$4$ vertex is also dominated inside $H$). Equivalently, if the `k = 3` In-Cycle Conjecture holds for triangle-free orientations, then **every shortest cycle $C$ in every triangle-free `MinCEK4` must admit a $4$-hitter ($\max h_C \ge 4$)**.*
3. **(c) 4-Cycle Universal-Predecessor Barrier & Sharp 3-Hitter Cap ($g = 4$):** *When $g = 4$, the degree-$3$ vertices of $H = D - C$ are exactly $U(C)$, with $|U(C)| \le 3$ (by $K_{4,4}$-freeness) and $H[U(C)]$ acyclic. For every $z \in U(C)$:*
   * *Zero arcs go from $C$ to $I_D(z)$ (else $z \to c \to p \to z$ is a triangle); hence for any induced cycle $K \subseteq E_D(C_z)$, **$(C, C_z, K)$ are three pairwise disjoint cycles** completely avoiding $\{z\} \cup (O_D(z) \setminus C)$.*
   * *For every $v \in O_H(z)$, **at most $5$** three-hitters of $C$ ($h_C(p) = 3$) can belong to $I_H(z) \cap I_H(v)$ (sharp under $K_{4,4}$-freeness alone).*

**Proof.**
* **(a)** Suppose $a_i \to z$ ($a_i \in C$). Orientation forbids $z \to a_i$. For each $1 \le r \le g - 3$, an arc $z \to a_{i - r}$ closes the directed cycle $z \to a_{i - r} \to \dots \to a_i \to z$ of length $r + 2 \le g - 1 < g$, forbidden by girth $g$. Thus $z$ misses the $g - 2$ vertices $\{a_i, a_{i-1}, \dots, a_{i-(g-3)}\}$, leaving at most $g - (g - 2) = 2$ possible hits ($\{a_{i+1}, a_{i+2}\}$). (Independently checked across all $608$ combinations for $g \in \{4, 5, 6\}$ in [verify_neon144.py](verify_neon144.py).) Hence $h_C(z) \ge 3 \implies I_D(z) \cap C = \varnothing$, so $I_H(z) = I_D(z)$ and every common predecessor of any arc $u \to z$ or $z \to v$ ($u, v \in H$) lies in $I_D(z) \subseteq H$.
* **(b)** Immediate from (a): if $\max h_C \le 3$, then $\delta^+(H) \ge 7 - 3 = 4$, $\nu(H) \le 2$, $g(H) \ge g$, and every degree-$4$ vertex $w$ of $H$ has $h_C(w) = 3$, hence $C_w \subseteq I_H(w)$.
* **(c)** If $c \in C$ sent to $p \in I_D(z)$ for $z \in U(C)$, then $z \to c \to p \to z$ would be a triangle. Orientation and triangle-freeness also forbid arcs from $O_D(z) \setminus C$ to $I_D(z)$, so $E_D(C_z)$ avoids $C \cup \{z\} \cup (O_D(z) \setminus C)$. For the 3-hitter cap, let $p_1, \dots, p_m \in I_H(z) \cap I_H(v)$ each hit $3$ vertices of $C = \{a_0, a_1, a_2, a_3\}$, and let $c_j$ count how many miss $a_j$ ($\sum_{j=0}^3 c_j = m$). By $K_{4,4}$-freeness on $\{z, v, a_i, a_j\}$, at most $3$ of the $p_r$ can hit both $a_i$ and $a_j$, i.e. $m - c_i - c_j \le 3$ for every pair $\{i, j\}$. Summing over all $6$ pairs gives $6m - 3m \le 18 \implies m \le 6$, and at $m = 6$ some pair satisfies $c_i + c_j \le 2$, giving $6 - (c_i + c_j) \ge 4$ (contradiction; verified exhaustively with sharpness witness $(2, 1, 1, 1)$ at $m = 5$ in [verify_neon144.py](verify_neon144.py)). $\square$

---

### Theorem 5 (3-Vertex DAG Magic Contraction Lemma) `[McCuaig-free]`

*Let $H$ be any finite **triangle-free** orientation, and let $z \in V(H)$ satisfy $d^+_H(z) = 3$ with $I_H(z)$ containing a directed cycle $C_z$. Then $H[O_H(z)]$ is a $3$-vertex DAG, and there exists an exit $v^* \in O_H(z)$ such that contracting $z \to v^*$ (deleting $z$, redirecting every $p \in I_H(z)$ to $v^*$, and coalescing duplicates) yields a digraph $H' = H / (z \to v^*)$ satisfying:*
1. *$H'$ is an **orientation** (zero digons), with $\nu(H') \le \nu(H)$.*
2. *For **every** surviving vertex $w \in V(H')$ whose in-neighborhood $I_H(w)$ contained a directed cycle in $H$, the new in-neighborhood **$I_{H'}(w)$ still contains a directed cycle**.*
3. *The only surviving vertices whose out-degree decreases are $p \in I_H(z) \cap I_H(v^*)$ (each decreasing by $1$).*

**Proof.** By triangle-freeness of $H$, $H[O_H(z)]$ is a $3$-vertex DAG, and contracting any arc $z \to v^*$ creates no digon (a digon $p \leftrightarrow v^*$ would come from a triangle $z \to v^* \to p \to z$ in $H$) and satisfies $\nu(H') \le \nu(H)$ (at most one cycle in a packing of $H'$ uses the new entrances to $v^*$, lifting through $z \to v^*$; Round 5 Theorem 7(a)). Also $v^*$ inherits all of $I_H(z)$ (with $v^* \notin I_H(z)$ by orientation), so $C_z \subseteq I_{H'}(v^*)$, and every $w \notin O_H(z)$ keeps $I_H(w)$ unchanged.

It remains to choose $v^* \in O_H(z) = \{a, b, c\}$ according to the exact $6$ isomorphism classes of $3$-vertex DAGs so that every $w \in O_H(z) \setminus \{v^*\}$ with cyclic $I_H(w)$ retains a directed cycle in $I_{H'}(w)$. Note first two general observations: (i) if $w$ is a *source* of $O_H(z)$, then $z$ cannot lie on any cycle $C_w \subseteq I_H(w)$ (the successor of $z$ on $C_w$ would lie in $O_H(z) \cap I_H(w) = \varnothing$), so $C_w \subseteq I_{H'}(w)$ survives untouched; (ii) if $O_H(z) \cap I_H(w) = \{v^*\}$ is a singleton, then any cycle $C_w \subseteq I_H(w)$ using $z$ must traverse $p \to z \to v^* \leadsto p$ with $|C_w| \ge 4$ (triangle-free), and replacing $p \to z \to v^*$ by the new arc $p \to v^*$ yields a simple cycle of length $|C_w| - 1 \ge 3$ in $I_{H'}(w)$ (note $v^* \not\to p$ since $z \to v^* \to p \to z$ would be a triangle!).

Classify $H[O_H(z)]$ by its arc count ($0, 1, 2, 3$):
* **0 arcs (empty):** choose $v^* = a$; $b, c$ are sources, done by (i).
* **1 arc ($a \to b$, $c$ isolated):** choose $v^* = b$; $a, c$ are sources, done by (i).
* **2 arcs, in-star ($a \to c, b \to c$):** choose $v^* = c$; $a, b$ are sources, done by (i).
* **2 arcs, out-star ($a \to b, a \to c$):** choose $v^* = a$; both $b, c$ have unique predecessor $a$ in $O_H(z)$, done by (ii).
* **2 arcs, directed path ($a \to b \to c$):** choose $v^* = b$; $a$ is a source (i), and $c$ has unique predecessor $b$ in $O_H(z)$ (ii).
* **3 arcs, transitive tournament ($a \to b, b \to c, a \to c$):** choose $v^* = a$. Vertex $b$ has unique predecessor $a$ in $O_H(z)$, done by (ii). For $c$, suppose a cycle $C_c \subseteq I_H(c)$ uses $p \to z \to q \leadsto p$ with $q \in \{a, b\}$. If $q = a$, $C_c$ contracts as in (ii). If $q = b$, then $a \in I_H(c)$, $a \to b$, and $p \to a$ is present in $H'$:
  * if $a \notin C_c$, replacing $z$ by $a$ yields the simple cycle $(p \to a \to b \leadsto p) \subseteq I_{H'}(c)$ of length $|C_c| \ge 4$;
  * if $a \in C_c$, then $a$ lies on the path $b \leadsto p$ (with $a \neq b$ and $a \neq p$ since $z \to a$ and $p \to z$); moreover $a \not\to p$ (else $z \to a \to p \to z$ is a triangle in $H$), so the subpath $a \leadsto p$ has length $\ge 2$, and closing it with $p \to a$ produces a simple cycle $(a \leadsto p \to a) \subseteq I_{H'}(c)$ of length $\ge 3$! $\square$

**Corollary 2 (4-Cycle Single-4-Hitter Contraction Criterion) `[McCuaig-free]`:** *If a 4-cycle $C$ in a triangle-free `MinCEK4` $D$ has $|U(C)| = 1$ ($U(C) = \{z\}$) and no 3-hitter of $C$ lies in $I_{D-C}(z) \cap I_{D-C}(v^*)$, then $(D - C) / (z \to v^*)$ is a counterexample to the `k = 3` In-Cycle Conjecture.* $\square$

*(Remark: In [verify_neon144.py](verify_neon144.py) we exhibit an explicit $9$-vertex triangle-free in-star negative control proving that contracting $z$ into a non-magic exit $v \neq v^*$ genuinely destroys a surviving in-cycle!)*

---

### Theorem 6 (Girth-6 Dichotomy Sharpening: Universal Cyclic-$O(t)$ Distance-$\le 2$ Theorem & All-Acyclic Spanning Arborescence) `[McCuaig-free]`

Let $D$ be any **girth-$6$ `MinCEK4`**.
1. **(a) Universal Cyclic-$O(t)$ External-Predecessor Theorem:** *Suppose some vertex $t \in V(D)$ has a cycle $K \subseteq O_D(t)$ ($|K| \in \{6, 7\}$), and let $A = C_t \subseteq I_D(t)$ (of any length $|A| \ge 6$). Then:*
   * ***Every* external predecessor $z \in E_D(A)$ (not merely heavy rows!) admits a directed path of length $1$ or $2$ from $A$ to $z$.**
   * *Zero arcs go from $K$ to $E_D(A)$, and zero arcs go from $K$ to $E_D(C')$ for any induced cycle $C' \subseteq E_D(A)$.*
   * *In particular, whenever $|C_t| = 6$ and $O_D(t)$ is cyclic, $\max_{z \notin C_t} h_{C_t}(z) \le 3$, and by Theorem 4(b), **$D - C_t$ is a girth-$6$ counterexample to the `k = 3` In-Cycle Conjecture**!*
2. **(b) All-Acyclic Girth-6 Unique Spanning Arborescence:** *Suppose instead that $D[O_D(x)]$ is acyclic for every $x \in V(D)$. Recall (Astra 137 §6) that $|C_y| = 6$ for all $y$, each $x$ omits the cycle $C_{f(x)}$ of the unique source $f(x)$ of $O_D(x)$, and each selected arc $x \to y$ ($y \neq f(x)$) has unique common predecessor $x^-_{C_y}$. Then for every $z \in V(D)$:*
   * *The selected arcs inside $G_z = D[O_D(z)]$ form a **unique spanning directed tree (arborescence)** of $6$ arcs rooted at $f(z)$.*
   * *$O_D(z) \cap I_D(f(z)) = \varnothing$, and every common predecessor of the unselected arc $z \to f(z)$ lies on the 6-cycle $C_{f(z)}$ (so $1 \le |I_D(z) \cap I_D(f(z))| \le 6$).*

**Proof.**
* **(a)** Let $z \in E_D(A)$ ($z \to a_i \in A$), and suppose there is no directed path of length $1$ or $2$ from $A$ to $z$. Then $B := C_z \subseteq I_D(z)$ avoids $A$ (no length-$1$ path) and receives zero arcs from $A$ (no length-$2$ path). Also $K \subseteq O_D(t)$ avoids $A$ (orientation on $t$), avoids $B$ (else $k \in K \cap B$ gives the $4$-cycle $z \to a_i \to t \to k \to z$), and sends zero arcs to $B$ (else $k \to b \in B$ gives the $5$-cycle $z \to a_i \to t \to k \to b \to z$). Hence $E_D(B)$ avoids $A \cup B \cup K$, giving four disjoint cycles $(A, B, K, C'')$, contradiction! Next, any arc $k \in K \to z \in E_D(A)$ gives the $4$-cycle $t \to k \to z \to a \to t$, and any arc $k \in K \to w \in E_D(C')$ ($w \to z \in C' \subseteq E_D(A)$) gives the $5$-cycle $t \to k \to w \to z \to a \to t$, both forbidden by girth $6$. Finally, when $|A| = 6$, a length-$1$ path from $A$ to $z$ caps $h_A(z) \le 2$ and a length-$2$ path caps $h_A(z) \le 3$ (checked in [verify_neon144.py](verify_neon144.py)), so $\max h_A \le 3$ and Theorem 4(b) applies.
* **(b)** Fix $z \in V(D)$ and $G_z = D[O_D(z)]$. Every $y \in O_D(z) \setminus \{f(z)\}$ has $z \in C_y$; its successor $x = z^+_{C_y}$ lies in $O_D(z)$ and satisfies $x \to y$ with $y \neq f(x)$ (as $x \in C_y$), supplying one incoming selected arc to $y$ in $G_z$. Conversely, if $x' \to y$ is any selected arc inside $G_z$, then $z \in I_D(x') \cap I_D(y) = \{(x')^-_{C_y}\}$, forcing $x' = z^+_{C_y}$ uniquely; and $f(z)$ receives zero selected arcs in $G_z$ (as $z \notin C_{f(z)}$). Since $G_z$ is a $7$-vertex DAG, a subgraph where $f(z)$ has in-degree $0$ and the other $6$ vertices have in-degree $1$ is a spanning arborescence rooted at $f(z)$. Finally, since $f(z)$ is a source of $O_D(z)$, no $w \in O_D(z)$ sends to $f(z)$, giving $O_D(z) \cap I_D(f(z)) = \varnothing$. For any $p \in I_D(z) \cap I_D(f(z))$, we have $z \in O_D(p) \cap I_D(f(z))$, so $p$ cannot lie in $I_D(f(z)) \setminus C_{f(z)}$ (else $f(p) = f(z)$ would forbid $O_D(p) \cap I_D(f(z)) \neq \varnothing$); hence $p \in C_{f(z)}$. $\square$

---

## 5. Bonus Remark on Target 3 (Unrestricted `k = 3` In-Cycle & Mixed `(4, 5)` Arc-Dominated)

Combining Round 6 Theorem 6 (`[Uses McCuaig Classification]`) with triangle-freeness immediately yields a clean observation: in a minimum unrestricted `k = 3` In-Cycle failure $H$ (minimizing $|V|$ then $|E|$ over *all* orientations), if $H$ happens to be **triangle-free**, then $P = O(y) \cap I(x) = \varnothing$ for every arc $x \to y$, so **every arc with noncritical tail must be arc-dominated** (leaving only arcs whose tails are critical for some low vertex's in-cycles). Both mixed `(4, 5)` arc-dominated orientations and unrestricted `k = 3` In-Cycle remain open in full generality.

---

## 6. Adversarial Falsification Log & Mandatory Verification

Run from the repository root:
```powershell
python -u -B -W error C:/Users/briel/code/datg/tools/audit_zero_float.py C:/Users/briel/code/datg/studies/targets/bt/neon144_bt_k4_siege_round7/verify_neon144.py
```
Verified output:
* **`[AST PASS]`**: `7,119` AST nodes, `0` floats, `0` `/`, stdlib-only.
* **`[RUN PASS]`**: exit code `0`, `0` warnings, `0` `__pycache__`. Deterministic seed: `SEED = 144007`.

Exact verified checks inside [verify_neon144.py](verify_neon144.py):
1. **Profile `(2, 2, 2)` (`[CHECK 1 PASS]`):**
   * Exhaustive grid of all $4^6$ tuples $(o_{12}, o_{13}, o_{23}, d_1, d_2, d_3)$ confirms $313$ valid Theorem-7 tuples, $\sum d_i \le 4$ everywhere, and **unique** $\nu(W) = 1$ collapse $(1, 1, 1, 1, 1, 1)$.
   * Exhaustive verification of Hall's 3-slot SDR omission criterion (1.2) over all $37,449$ subset triples on ground sets of size $0..5$.
   * Exhaustive verification of the Subcase A1.2 Cyclic Interval Intersection Lemma over all $119$ distinct vertex pairs (confirming $\le 1$ surviving target and exact closed-interval formula) and all $210$ distinct vertex triples (confirming $0$ surviving targets) across $L \in [3, 9]$.
   * Exhaustive verification of Subcase A2 ($5|A_1| > |A_2| + |A_3| - o_{23}$) and all $875$ Subcase A1.1 $(|A_1|, |A_2|, d_1, d_2, e_1, e_2)$ tuples.
2. **Profile `(2, 2, 1)` & Extended Exchange (`[CHECK 2 PASS]`):**
   * Case 3 minimum surplus $= 9 > 0$ across all $|A_3| \in [3, 7], |B_3| \in [3, 12]$; Step 2 ($B_0 = \varnothing$) arithmetic bound $|A_1 \cup A_2 \cup A_3| \le 17 \implies |B_0| \le 2 \implies 5 - (|B_0| - 1) \ge 4$.
   * Exhaustive verification of all $108$ extended sink states (`Move 1 = 81`, `Move 2 = 18`, `stuck = 9`) confirming the Fixed-Vertex Exit Identity holds verbatim under Move 1 + Move 2.
   * Exact Edmonds–Karp unit-vertex max-flow check on a $15$-vertex 3-cut control (`flow = 3`, unique cut $Q = \{0, 1, 2\}$ disjoint from $V \cup O(V)$) and positive $4$-linkage control $C_{11}(1, 2, 3, 4)$ (`flow = 4`).
3. **Triangle-Free `MinCEK4` (`[CHECK 3 PASS]`):**
   * Exhaustive verification of the Universal Shortest-Cycle Zero-Entrance Miracle across all $608$ $(g, i, \text{hit\_mask})$ combinations ($g \in \{4, 5, 6\}$): length-$1$ path caps hits at $\le 2$ for all $g \in \{4, 5, 6\}$; length-$2$ path caps hits at $\le 3$ for $g \in \{5, 6\}$ and forces $3$ consecutive positions at $g = 6$.
   * Exhaustive verification of the 4-cycle 3-hitter cap $m \le 5$ (sharp via $(2, 1, 1, 1)$) and impossibility at $m = 6, 7$.
   * Exhaustive classification of all $25$ labeled 3-vertex DAGs (among $27$ oriented graphs on $3$ vertices) into the $6$ types (`transitive_tournament: 6, path: 6, single_arc: 6, in_star: 3, out_star: 3, empty: 1`), plus **250 seeded triangle-free contractions** (`100%` pass rate preserving orientation, $\nu$, and every surviving vertex's cyclic in-neighborhood) and an **explicit $9$-vertex in-star negative control** where contracting into a non-magic exit destroys an in-cycle.
   * Control on the girth-$6$ arc-dominated $7$-out-regular circulant $C_{95}(1, 2, 4, 8, 16, 32, 64)$: verified orientation, arc domination, girth $6$, cyclic $O(0)$ and cyclic $I(0)$ (both $7$-cycles), explicit $4$-packing of disjoint $6$-cycles (shifts $0, 12, 24, 36$), and $4$ external predecessors of $I(0)$ at distance $\ge 3$ from $I(0)$ — proving $\nu(D) \le 3$ is strictly necessary in Theorem 6(a).
   * Independent packing cross-check: `has_k_packing` ($k = 2, 3$) matches exhaustive inclusion-minimal cyclic-subset disjointness on $80$ seeded orientations ($n = 6..9$).

---

## 7. Lean 4.35 Formalization Blueprint

No `.lean` files were edited or compiled in this study. Every theorem above is purely analytic (zero finite search trees to replay!) and maps directly to Lean 4.35 under `DATG/Targets/BT/` with zero custom axioms:

| Proposed module under `DATG/Targets/BT/` | Proof obligations & exact dependencies |
|---|---|
| `K4ExchangeElim222.lean` | Import `K4TriangleExchange` (Round 6 Theorem 9) and `K4TriangleCuts` (Round 6 Theorem 7, explicit McCuaig parameter). Prove Lemma 1 (earliest $u \in S$ sending to $w \in W$), Theorem-7 cap (1.1), Hall 3-slot SDR characterization (1.2), and Theorem 1: Case $\nu(W) = 1$ (collapse to $(1,1,1,1,1,1)$ + killer cycle $C^*$) and Case $\nu(W) = 2$ (Subcases A2, A1.1, and A1.2 via cyclic interval disjointness). |
| `K4ExchangeElim221.lean` | Import Lemma 1, Round 6 Theorems 7 & 9. Prove Theorem 2: Case 3 in-degree surplus ($0 \ge 9$), Step 2 ($B_0 = \varnothing$ via $|O_W(w) \cap B_0| \le 1$ and Theorem 7), Step 3 ($S \to B_3$ universally), Corner 1 (sink-reachability sets $R(w)$ and swap $(a_3, b_3) \mapsto (s_{w_0}, b_3)$), and Corner 2 (Subcases 2A & 2B via chordless spanning cycle $K = W \setminus \{a_3, b_3\}$). Deduce Corollary 1 (`nu_Delta = 3` reduces to `(3, 3, 1)`-only sink triples). |
| `K4DoubleDomAndTargetCut.lean` | Import Round 6 Theorem 7 (`[Uses McCuaig]`) and unit-vertex Menger linkage. Prove Theorem 3(a) ($U(T_1) \cap U(T_2) \subseteq Y \implies |U(T_1) \cap U(T_2)| \le 3$), Theorem 3(b) (Target-Side $K_{4,4}$ Exclusion: $Q \cap (V \cup O_D(V)) = \varnothing$), and Theorem 3(c) (bounds on `(3, 3, 1)` sink sets and Move 1 + Move 2 Fixed-Vertex Identity). |
| `K4TriFreeZeroEntrance.lean` | **`[McCuaig-free]`** Import `K4InCycleStructure` (`4`-strong & $K_{4,4}$-free). Prove Theorem 4(a)–(c) (shortest-cycle zero-entrance miracle for $g \in \{4, 5, 6\}$, reduction of $\max h_C \le 3$ to `k = 3` In-Cycle, 4-cycle universal-predecessor barrier, and sharp $3$-hitter cap $m \le 5$). |
| `K4TriFreeMagicContract.lean` | **`[McCuaig-free]`** Define arc contraction $H / (z \to v)$ on finite orientations. Prove Theorem 5 by explicit 6-case analysis on the $3$-vertex DAG $H[O_H(z)]$ (sources, singleton predecessors, and transitive-tournament shortcutting), verifying orientation, $\nu(H') \le \nu(H)$, and universal in-cycle preservation. Deduce Corollary 2. |
| `K4Girth6Structure.lean` | **`[McCuaig-free]`** Prove Theorem 6(a) (universal cyclic-$O(t)$ external-predecessor distance-$\le 2$ theorem for arbitrary $|C_t| \ge 6$ and reduction of $|C_t| = 6$ to `k = 3` In-Cycle) and Theorem 6(b) (all-acyclic spanning arborescence on $G_z = D[O_D(z)]$ and $I_D(z) \cap I_D(f(z)) \subseteq C_{f(z)}$). |
