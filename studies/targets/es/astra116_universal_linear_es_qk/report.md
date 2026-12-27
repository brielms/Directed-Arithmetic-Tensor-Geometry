# DATG 116 · Small quasi-kernels at maximum indegree five

Directed Arithmetic Tensor Geometry · Erdős–Székely target · 26 December 2026

## Results and scope

**PROVED here, by mathematical argument.** Let $D$ be a finite loopless sink-free digraph of order $n$. Opposite arcs are allowed. There is no outdegree bound.

* If $\Delta^-(D)\le5$, then **$2q_2(D)\le n$**, including the case $V=C\sqcup S$ with arbitrary back-arcs. The coefficient is sharp on disjoint directed four-cycles.
* If $D$ is nonempty and $\Delta^-(D)\le4$, the weighted membership game satisfies **$v_{\rm QK}(D)\le19/30$**.
* For every $0<c\le1/2$, a half-credit floor $c$ on strong prime graphs is equivalent to $q_2\le(1-c)n$ on all sink-free graphs. A prime extension of order $2n+6$ preserves each weighted objective on a strong input of order $n\ge2$ (§5.1).
* For every $d\ge1$ with $\Delta^-(D)\le d$, **$n-q_2(D)=\Omega(n/(d^{1/3}\log(2d)))$**. The absolute implied constant is independent of order. In particular the coefficient of $1/d$ in the savings is unbounded. This uses a degree-sensitive refinement of the Wang–Chen counting method in §6.

The key at indegree five is to start from a minimum QK and count how many replacement vertices are actually necessary. A vertex receiving two or more assigned exits needs an additional predecessor in the part of the QK kept for direct coverage. That leaves at most two incoming arcs in the residual. A maximum acyclic set there forces extra direct coverage by (9), paying for the vertices missed by the Target Lemma.

These are paper proofs. The accompanying Python checks finite instances and arithmetic. There is no new Lean certification.

**REFUTED / SEPARATED.** Picking an SNC witness and optimizing over quasi-kernels containing it can have vanishing half-credit even on a strong prime oriented triangle. The half-credit game itself has value $1/2$ there (§5).

**GENUINELY OPEN in this study.** I obtain neither a universal $c<1$ nor a family refuting positive half-credit, neither the unrestricted half bound nor weighted half at indegree four. The weighted bound above is still larger than $4/7$. The unrestricted exponent in the question has already been surpassed. In the opposite arc convention, [Spiro, Theorems 1.3–1.4](https://arxiv.org/pdf/2611.22881) obtains savings of order $n^{3/4}$, and [Wang–Chen, Theorems 1.3–1.4](https://arxiv.org/pdf/2612.16059) obtain $n^{4/5}$. I claim no improvement to that unrestricted exponent.

### Conventions and prior work

Write $I(U)=\{x:\exists u\in U,\ x\to u\}$, $B(U)=U\cup I(U)$, and $B^2=B\circ B$. A quasi-kernel (QK) is an independent $Q$ with $B^2(Q)=V$. A kernel satisfies $B(Q)=V$. An empty residual uses the empty QK. Subscripts restrict neighborhoods and paths to the indicated induced graph. The asymmetric graph retains just arcs whose reverse is absent. A DAG is a directed acyclic graph. A set is kernel-perfect (KP) if every induced subgraph on it has a kernel.

In [HoleRotation §5](../../../../DATG/Core/HoleRotation.lean), the deficiency maximizer $S$ is independent, $C=N_{\rm und}(S)$ uses **both** directions, $C$ matches into $S$, and $H=V\setminus(C\cup S)$ has independence number at most $|H|/2$. In particular $|C|\le |S|$. Near-full minimum QK size would require $|S|=n-o(n)$ and $|C|+|H|=o(n)$ by localized trimming. The proof below changes the decomposition to exploit minimality of a QK directly.

The starting points are [Astra 114 §§1–3](../astra114_erdos_szekely_strike1/report.md), [Neon 19 §2](../../../core/neon19_jugular_closure_nl_es_ch/report.md), [Coverage](../../../../DATG/Core/Coverage.lean) and [ES](../../../../DATG/Targets/ES.lean). In particular, a target whose asymmetric graph is a DAG is KP. Select a sink of the asymmetric arcs, delete it and its predecessors, and repeat. Every outgoing neighbor of the sink is also a predecessor. For a KP target $K$ in $F$, first take a QK outside $B_F(K)$, then a kernel on the part of $K$ with no arc to that QK. Their union is a QK $R$ of $F$ with $K\subseteq B_F(R)$, by the Target Lemma. Singleton targets also prove existence by induction. We never assume an arbitrary local QK can be extended unchanged.

## 1. A replacement inequality that charges only necessary vertices

Fix a **minimum-cardinality** QK $Q$. Use the decomposition in [Spiro, Lemma 3.4 and Claims 3.5–3.6](https://arxiv.org/pdf/2611.22881), with the following refinements. Put

$$
 A=I(Q),\qquad F=V\setminus B(Q).
$$

Choose an inclusion-minimal $P\subseteq Q$ with $I(P)=A$, and set $X=Q\setminus P$, $\delta=|A|-|P|$. Each $p\in P$ has a distinct private predecessor in $A$ pointing to no other member of $P$, so $\delta\ge0$. Every vertex of $F$ has an exit to $A$ and none to $Q$.

No $x\in X$ has an exit to $A$. Such an exit would let $x$ reach $P$ within two, so $Q\setminus\{x\}$ would still be a QK. As $D$ is sink-free, assign each $x$ one exit in $F$. Let $w(v)$ count those assignments, $T=\{v\in F:w(v)>0\}$ and $Z=F\setminus T$. Thus $\sum_F w=|X|$. Write

$$
 y=|Z|+\delta,\qquad L=\sum_{v\in T}(w(v)-1).
$$

Direct subtraction gives

$$
 n-2|Q|=y-L. \tag{1}
$$

**One extra predecessor.** If $w(v)\ge2$, then some $p\in P$ points to $v$. Otherwise insert $v$ in $Q$ and discard every member pointing to it. At least two are discarded and all of $P$ remains. Independence follows from $v\in F$, and every removed member now reaches $v$ directly. All of $A\cup F$ still reaches $P$ within two. This contradicts minimality. In particular, at indegree five every heavy vertex ($w\ge2$) has

$$
 w\in\{2,3,4\},\qquad d^-_F(v)\le4-w(v). \tag{2}
$$

The extra predecessor is forced by a local exchange, without a matching assumption.

**Pruning lemma.** For **any** QK $R_0$ of $F$, let $D_0=T\cap B_F(R_0)$ and define

$$
 E=\sum_{v\in D_0}(w(v)-1),\quad
 \tau=|T\cap I_F(R_0)|,\quad
 \sigma=|T\cap I_F(R_0\cap T)|.
$$

If $\Delta^-\le d$ and $d\ge1$, then

$$
 \boxed{y\ \ge\ (1+1/d)E+\tau+\sigma/d.} \tag{3}
$$

*Proof.* For $R\subseteq R_0$ put $U(R)=P\cap I_D(R)$. Call $a\in A$ disabled if it has no exit into $P\setminus U(R)$. At most $\delta+|U(R)|$ are disabled by the private predecessors of the surviving members. Let $J(R)$ consist of vertices of $F$ having no exit to a non-disabled member of $A$. Each has an exit to a disabled member, hence

$$
 |J(R)|\le d(\delta+|U(R)|).
$$

Both $U$ and $J$ can only shrink as $R$ shrinks.

Choose an inclusion-minimal $R\subseteq R_0$ such that

$$
 R_0\cap T\subseteq R,\qquad D_0\subseteq B_F(R),\qquad
 J(R)\subseteq B_F^2(R).
$$

The full $R_0$ qualifies. Put $u=|U(R)|$. To preserve these conditions, keep $R_0\cap T$, one selected zero-weight endpoint for each of the $\tau-\sigma$ directly covered positive vertices with no positive selected successor, and one endpoint of a path of length at most two for each $j\in J(R)$. The latter paths may use any intermediate in $F$. This subset still qualifies by monotonicity of $J$. Minimality gives

$$
 |R\cap Z|\le\tau-\sigma+d(\delta+u). \tag{4}
$$

Insert $R$ into $Q$, delete $U(R)$, and delete all $x\in X$ reaching $R$ within two steps in $D$. The union is independent because $F$ sends no arcs to $Q$ and every member of $Q$ pointing to $R$ was removed. The removed vertices reach $R$. Each $a\in A$ points either to a surviving $p$ or to a removed $p$ pointing to $R$. Vertices of $F\setminus J(R)$ reach a surviving $p$ via $A$, and $J(R)$ reaches $R$ within two by construction. This is a global QK.

At least $\sum_{v\in D_0} w(v)=E+\tau+|R\cap T|$ members of $X$ were removed. Minimum cardinality therefore gives

$$
 E+\tau+u\le |R\cap Z|\le |Z|. \tag{5}
$$

Combining (4) and (5) yields $E+\sigma\le d\delta+(d-1)u\le d(\delta+u)$. Add $\delta$ to (5) to obtain (3). $\square$

Without pruning, the same substitution with $R=R_0$ gives the useful general inequality

$$
 \sum_{v\in B_F(R_0)}w(v)\le |R_0|\le |F|. \tag{6}
$$

## 2. A two-color lemma with different allowed arcs

The ordinary indegree-two coloring argument needs strengthening because one part must have **maximum cardinality**, and some arcs represent directed paths.

**Lemma.** Let $G$ have at most one arc per ordered pair, with loops allowed and counted once in each direction, and $d^-_G\le2$. Let $G_b\subseteq G$ be a spanning oriented subgraph (no loops or digons). Among disjoint sets $R,B$ with $G[R]$ and $G_b[B]$ acyclic, maximize first $|R|$ and then $|B|$. If $h$ vertices are left uncolored, then

$$
 2h\le \#\{\text{vertices with a loop in }G\}. \tag{7}
$$

*Proof.* Call the uncolored vertices holes. In any optimum, inserting a hole $v$ into either color must make a cycle through $v$ in that color's graph. Hence its two incoming arcs in $G$ are exhausted by a blue arc from a blue vertex and either an arc from a red vertex or a red loop. No other hole can be an in-neighbor. For any nonloop incoming arc one can move the hole to its tail by copying that color to $v$ and erasing the tail. The only possible incoming arc of that color has just lost its colored tail. The two sizes are unchanged.

Fix one initial hole $v_0$. Let $U$ be all vertices with a directed path in $G$ to $v_0$, including $v_0$. Following a shortest path backwards shows each can be made the hole, moving just this hole. No other initial hole is in $U$, as a path from one would force adjacent holes at some step. The set $U$ is predecessor-closed. At each $v\in U$ its two incoming arcs are internal. Its two cycle witnesses also give two distinct **internal** outgoing arcs, since vertices on those cycles reach $v$. Summing degrees in $U$ gives exactly two outgoing arcs inside $U$ at every vertex. In particular $G[U]$ is strongly connected, since it is weakly connected and balanced (a source component cannot send any arcs). Distinct initial holes have disjoint such sets. This argument permits arcs going from $U$ to the exterior.

The same color rule now holds on the outgoing side inside $U$. One can move along **any** underlying edge of $U$ in either direction. For an outgoing move, every cycle through the new vertex would lie inside $U$, so the unique outgoing witness suffices. When a hole is incident to a nonloop arc of $G[U]$ outside $G_b$, the opposite endpoint is forced red. When it has a loop, its other incoming and outgoing neighbors are forced blue. These rules apply after every move.

We show that every non-cut vertex $x$ of the underlying simple graph of $U$ has a loop. There are at least three vertices, by the blue cycle through a hole. Suppose $x$ has no loop. Move the hole there. Join its two distinct incoming neighbors by a shortest undirected path avoiding $x$. Together with $x$ this forms a cycle of length $\ell\ge3$. Move the hole around it repeatedly in one direction. Each lap rotates the $\ell-1$ colors by one place. At $x$ the two ends of the path must have different colors on every lap. Thus consecutive letters of the circular word differ, $\ell-1$ is even, and $\ell$ is odd. At any fixed phase of the walk each other position on the cycle takes **both** colors over repeated laps, since a partial lap just permutes positions.

No arc between distinct cycle vertices can be outside $G_b$, since it would force one position red at the phase when the other is the hole. In particular there are no digons between cycle vertices. A loop at a cycle vertex would force its cycle neighbors blue at its hole phase, also impossible. The odd cycle therefore has a vertex $z$ with one incoming and one outgoing cycle edge, since sources and sinks cannot alternate. This vertex differs from $x$. The path avoiding $x$ is induced, so $z$ has at most three neighbors on the cycle, including any chord to $x$. Its four internal arc incidences require a neighbor outside the cycle. The fixed color of that neighbor forces the opposite color on the cycle neighbor on the same side when $z$ is the hole. This contradicts the two colors seen at that phase.

Every connected graph with at least two vertices has two non-cut vertices, for instance leaves of a spanning tree. So each $U$ contains two loop vertices. Disjointness proves (7). $\square$

The lap argument uses the principle behind the hole moves and the two-neighbor alternation lemma in HoleRotation. The differing red and blue graphs, lexicographic optimization, and loop count are the additions here.

## 3. The indegree-five theorem

Assume $\Delta^-(D)\le5$. Form $H_*$ on the heavy vertices of $F$ using **only asymmetric arcs**. Write $V_i=\{v:w(v)=i\}$ for $i=2,3,4$. By (2) they have indegree at most $2,1,0$ respectively. In particular each directed cycle entirely in $V_3$ is induced and has no entering arcs in $H_*$. These cycles are disjoint. Temporarily remove all their vertices, write $W$ for the remaining vertices of $V_3$, put $r=|W|$, and denote the remaining graph by $H'$.

### A maximum DAG with a controlled complement

On $V_2$ form $G$ by putting $u\to v$ if $H'$ contains a positive-length directed path from $u$ to $v$ with all internal vertices in $W$. Allow $u=v$ for a returning path and merge repeated arcs. Use $G_b=H'[V_2]$. Every last arc into $v$ can arise from at most one such initial $u$, since traversing $W$ backwards follows unique predecessors and $W$ is acyclic. Thus $d^-_G\le2$. Each loop requires at least two internal vertices of $W$, since $H'$ is oriented. Loops at different roots cannot share an internal vertex, by the same unique backwards traversal. There are at most $r/2$ loop vertices.

Take the red and blue sets from §2. Then

$$
 K'=R\cup W\cup V_4,\qquad |V_2\setminus(R\cup B)|=h\le r/4. \tag{8}
$$

The set $K'$ is a **maximum-cardinality DAG** in $H'$. Indeed, $V_4$ consists of sources. With all $W$ present, a cycle projects to a directed closed walk on the selected roots, and any such walk lifts to one, including loops. For optimality, given any acyclic set, add all omitted $W$ vertices and delete for each of them its first $V_2$ predecessor found by following the unique chain backwards, if there is one. A cycle using a newly added vertex would have to use that very root, since a chain ending at a source cannot lie on a cycle. The change cannot decrease cardinality. Add all $V_4$ as well. Maximal red cardinality now proves the claim. Also $H'[B]$ is acyclic in the original arcs. The blue set can ignore the paths through $W$ because those vertices were assigned to red.

### Paying for every missed target

Adjoin to $K'$ all but one vertex of each removed $V_3$ cycle, obtaining $K$. This is still acyclic in $H_*$ because those cycles had no entering arcs. Apply the Target Lemma in $F$ to obtain a QK $R_0$ with $K\subseteq B_F(R_0)$. Use its quantities from (3).

Let $M=V(H')\setminus B_F(R_0)$. Only vertices of $V_2$ can belong to $M$. The union

$$
 (K'\cap R_0)\ \cup\ (M\cap B)
$$

is acyclic in $H'$. The first part is independent, the second is blue, and no member of $M$ points to $R_0$. Comparing with the maximum $K'$ gives

$$
 |K'\cap I_F(R_0)|=|K'|-|K'\cap R_0|
 \ge |M\cap B|\ge |M|-h. \tag{9}
$$

This is the extra direct coverage that a target-only KP probability misses.

Apply (3) with $d=5$. Count contributions to $6E/5+\tau+\sigma/5$ by the vertex whose weight or arc is being counted. Set $m=|V_2|-|M|$. On $H'$ the contribution is at least

$$
 \frac65(m+2r+3|V_4|)+|M|-h
 =|V_2|+2r+3|V_4|+\frac{m+2r+3|V_4|}{5}-h
 \ \ge\ |V_2|+2r+3|V_4|,
$$

since $h\le r/4$.

A removed $V_3$ cycle of length $\ell\ge3$ contributes at least $12\ell/5$ if fully covered. Otherwise exactly one vertex is missed. Its successor is covered but cannot be in $R_0$, so it counts in $\tau$. If the next vertex is selected, the successor also counts in $\sigma$. If the next vertex is unselected, that next vertex also counts in $\tau$. In either case the contribution is at least

$$
 \frac{12}{5}(\ell-1)+1+\frac15\ \ge\ 2\ell .
$$

This explains the positive-to-positive arc term in (3), especially on a triangle. Weight-one vertices need no credit. We have proved $y\ge L$, whence by (1)

$$
 \boxed{\Delta^-(D)\le5\quad\Longrightarrow\quad q_2(D)\le\lfloor n/2\rfloor.}
$$

All constructions allow empty parts. For $F=\varnothing$ we already have $X=\varnothing$. The order-zero assertion holds with the empty QK. On a directed four-cycle a singleton misses a vertex at distance three and an opposite pair works, proving sharpness. $\square$

## 4. Weighted membership at indegree four

Here $v_{\rm QK}=\max_{f\in\Delta(V)}\min_Q f(Q)$ for a nonempty sink-free graph. By the independent support principle of Astra 114 §3, if the value exceeds $1/2$, an optimal adversary has independent support. Indeed, under a minimax QK law each vertex of its support must be selected with probability equal to the value, impossible on an adjacent pair. Choose one exit per support vertex. Their image has internal indegree at most three. It suffices to hit each image vertex by a KP target with probability at least $11/30$, because the Target Lemma omits all exterior predecessors of the target.

We refine the pairing method of Neon 19 by working separately in each strongly connected component $J$ of the image. If an induced subgraph of $J$ has underlying minimum degree at least six, arc counting forces exactly six underlying neighbors, exactly three incoming arcs per vertex and no digons in it. It receives no other arcs, so strong connectivity makes it all of $J$. Otherwise the graph is $5$-degenerate. Thus either the underlying graph is six-colorable, by greedy coloring or [Brooks' theorem](https://arxiv.org/abs/1805.11176) in the regular case, or $J$ is a regular seven-vertex tournament.

In the six-colorable case randomly permute six independent classes (padding with empty classes) and pair consecutive classes into three blocks. In each block take all vertices with no incoming arc from any earlier **taken** vertex. Each block induces a bipartite graph and is KP by the bipartite kernel lemma in Coverage. Their union is KP by taking kernels in block order, skipping vertices already absorbed. The lack of forward arcs gives independence. A vertex has predecessors in at most three of the other five colors. Its own block is uniform, and the probability that no forbidden color precedes its block is at least

$$
 \frac13\left(1+\frac{\binom22}{\binom52}+0\right)=\frac{11}{30}.
$$

In the tournament take a uniform transitive triple. Each vertex is first in three triples, last in three and middle in three (the three in-neighbors send $9-3-3=3$ arcs to the out-neighbors). This gives $3/7$. Combining components in reverse topological order again preserves KP on every restriction. Hence

$$
 v_{\rm QK}(D)\le 19/30<23/35.
$$

This does not surpass the $QR_7$ ceiling for proofs using only hereditary KP subsets of the image. Section 3 bypasses that ceiling for cardinality by counting the cost of a replacement.

## 5. Weighted SNC and strong-prime coverage

For a nonempty graph write $\gamma_{\rm cov}^{(1/2)}=\min_{f\in\Delta(V)}\max_{Q\in\mathcal{QK}(D)} h_f(Q)$, where $h_f(Q)=f(I(Q))+f(Q)/2$. On an oriented graph [the real weighted SNC theorem](../../../../DATG/Targets/SNC.lean) applied to the reverse orientation gives $f(I_2(v))\ge f(I(v))$ for some vertex, with $I_2(v)=B^2(v)\setminus B(v)$. The singleton identity is

$$
 2h_f(\{v\})=1-f(V\setminus B^2(v))-\big(f(I_2(v))-f(I(v))\big).
$$

The sign agrees with the boundary contraction equivalence in ES.

Take $0\to1\to2\to0$ with weights $(M^2,1,M)/(M^2+M+1)$, $M>1$. This orientation is strong and module-prime, since the third vertex distinguishes any pair. The inequalities at $0,1$ fail strictly, and the unique witness is $2$. Its only containing QK is $\{2\}$, with

$$
 h_f(\{2\})=\frac{1+M/2}{M^2+M+1},\qquad
 f(B(\{2\}))=\frac{1+M}{M^2+M+1}.
$$

Both vanish as $M$ increases. Yet $\{1\}$ has half-credit tending to one. The uniform singleton law and uniform adversary give the exact half-credit value $1/2$. Thus the example separates the witness rule from optimizing over QKs. It neither rules out a more elaborate use of SNC nor shows the game value tending to zero.

### 5.1. Preserving every coverage threshold on strong prime graphs

The half-threshold substitution argument alone needs care below $1/2$. If a fiber guarantees only $c$ on selection, the base law pays $c$ on its own selected vertices, whereas the base half-credit hypothesis pays $1/2$. We can instead preserve the original objective exactly by the following construction.

**Prime extension lemma.** Every strong $n$-vertex digraph $D$, $n\ge2$, embeds as an induced subgraph of a strong module-prime digraph $D^*$ on $2n+6$ vertices. If $D$ is oriented, so is $D^*$. For **every** nonnegative $f$ on $D$, extended by zero, and every $\lambda\ge0$,

$$
 \max_{Q^*\in\mathcal{QK}(D^*)}\big[f(I(Q^*))+\lambda f(Q^*)\big]
 =
 \max_{Q\in\mathcal{QK}(D)}\big[f(I(Q))+\lambda f(Q)\big].
 \tag{P}
$$

Choose $x\in D$ and give it an independent twin $p$ with identical incoming and outgoing arcs to the other old vertices. Call this enlarged core $C_*$. Add four vertices $a,b,c,e$ and a distinct vertex $s_i$ for every $i\in C_*$. The only extra arcs are

$$
 p\to a,\qquad a\to b,c,e,\qquad b\to c,\qquad c\to e,\qquad
 e\to s_i\to i\quad(i\in C_*).
$$

The twin core is strong (use a positive return walk through $x$ to pass between twins), and all added vertices reach and are reached from it.

For primeness, a proper nonempty module in a strong graph must have both a common predecessor and a common successor outside it. Each $s_i$ has only predecessor $e$, whose only successors are the $s_j$. Since these have distinct unique successors, a module containing $s_i$ must be a singleton. A module containing $e$ must be a singleton because every successor of $e$ has unique predecessor $e$. For $a$ the only predecessor is $p$, and among the successors of $p$ only $a$ points into $\{b,c,e\}$. Thus $a$ also cannot belong to a nontrivial proper module. The unique successor of $b$ is $c$ with predecessors $a,b$, and the unique successor of $c$ is $e$ with predecessors $a,c$. This excludes $b,c$ as well. Two core vertices are distinguished by a private $s_i$. This exhausts all pairs.

No QK can contain $a$. Independence would exclude $b,c,e$, the entire set reachable from $b$ within two. Therefore any old vertex must reach a selected core vertex within two steps, since the only exit from the core is $p\to a$ and no old vertex is $p$. Project the selected core vertices by identifying $p$ with $x$. This gives an independent QK in $D$. On old vertices the open predecessor set is exactly preserved, and selected old vertices remain selected, proving the upper bound in (P).

Conversely lift a QK of $D$ to $C_*$, selecting both twins when $x$ is selected. This is a QK of the core. Discard from the exterior the $s_i$ pointing to selected core vertices and take a QK on the remaining exterior. It still excludes $a$, since $b,c,e$ all remain. The union is independent and absorbs all vertices within two, including discarded $s_i$ directly. Old selections and open predecessor sets agree exactly. This proves (P).

**Consequence.** For each $0<c\le1/2$, the following are equivalent, either over all finite loopless digraphs or throughout the oriented class.

1. Every strong prime graph has $\gamma_{\rm cov}^{(1/2)}\ge c$.
2. Every nonempty graph has $\gamma_{\rm cov}^{(1/2)}\ge c$.
3. Every sink-free graph has $q_2\le(1-c)n$.

Indeed (P) passes the first bound to every strong graph, including the singleton separately. For a non-strong graph, first apply the bound in a sink strong component. Remove that component and all exterior vertices pointing into the chosen QK, and apply induction on the remaining vertices. The two sets unite independently, the removed exterior vertices get full credit, and the guarantee adds. This proves 2. Localized trimming gives 3 by assigning one exit per unmatched vertex of $S$ and using closed coverage at least $c$, as in [Neon 5, Theorem 5.1](../neon5_asymmetric_coverage_strike2/report.md).

For completeness, 3 forces weighted closed coverage $c$ on every nonempty sink-free core. For rational probability weights add $Mf(v)$ private sources pointing only to $v$, with $M$ a large common multiple of the denominators. Any QK restricts to a core QK $Q$ and must include all private sources pointing outside $B(Q)$. Thus some core $Q$ has $f(B(Q))\ge c-(1-c)n/M$. Pass to the limit and use continuity of the finite maximum. Now replace each vertex of any digraph by a regular tournament of order $2k+1$ with complete cross-arcs following the base. This graph is sink-free. Under weights uniform within fibers, a QK projects to a base QK by suppressing internal steps, and has closed credit $f(I(Q))+\frac{k+1}{2k+1} f(Q)$ because every selected fiber contributes one vertex. Let $k$ tend to infinity to get 2, which implies 1. This last step is the rotational blow-up argument of [Neon 5, Theorem 2.2](../neon5_asymmetric_coverage_strike2/report.md). The construction settles the reduction for arbitrary constants while leaving the existence of a positive constant open.

## 6. A degree-sensitive counting theorem

**Theorem.** For every nonempty loopless digraph of order $N$ with at most $Nd$ arcs, $d\ge1$, there is a QK with

$$
 |B(Q)|\ge c N d^{-1/3} \tag{10}
$$

for an absolute $c>0$. Sinks and digons are allowed. Under a maximum indegree bound the same $d$ works on every residual.

The proof adapts [Wang–Chen, §§2–5](https://arxiv.org/pdf/2612.16059). We give the details because their order bound alone does not imply (10). Count **all** vertices, use the arc budget to choose the tuple size, stop low-degree clearing early, and allow a small number of exceptions in the record of each layer. These last changes remove dependence on $\log N$ from the argument. All logarithms here are natural. Comparison constants are absolute.

### 6.1. Deletions and records

Write $r=\max_Q |B(Q)|$ in the starting graph and $x=N/r$. A residual is reached by successively deleting $B(I)$ for independent sets $I$ in the current graph. A residual QK $R$ lifts across one deletion by adding $I\setminus I_D(R)$, using the in-neighborhood in the pre-deletion graph. Indeed the residual sends no arcs into $I$, and every member of $I$ is covered directly or included. Thus any residual QK has closed neighborhood of size at most $r$. One QK at the start covers the union of all the independent sets used along any deletion sequence, by lifting backwards. Write $M(F)$ for the count of inclusion-maximal QKs of $F$. It cannot increase on passing to a residual, since a maximal extension back to $F$ restricts to the original maximal QK.

Consider $t$ successive deletions by nonempty maximal QKs $Q_i$. These are maximal independent sets. For $i<j$ no vertex of $Q_j$ points into $Q_i$ and every vertex of $Q_j$ receives an arc from $Q_i$. Thus from the union of any subcollection we recover the layers in order by successively removing **sources**. Also $\bigcup Q_i\subseteq B(K)$ for some maximal QK $K$ of the starting residual $F$. This gives at most $M(F)2^r$ sequences.

Fix a canonical maximal QK in each residual containing each possible witness set whenever such a QK exists. Suppose every chosen layer is specified by a witness set $T_i\subseteq Q_i$ with $|T_i|\le j$. Put $u=tj$, $R_*=\max(1,r/u)$. For each $K$ there are at most $(C R_*)^u$ possible unions of witnesses by the binomial bound $\sum_{a\le u}\binom ra\le\binom{r+u}u$. Knowing the layer of each witness then recovers the sequence. The following two bounds will be used.

**Periodic records** (Wang–Chen, Lemma 3.1(i)). There are at most

$$
 M(F)(C R_*)^{3u} \tag{11}
$$

sequences. Put $b=\lceil R_*\rceil$. If $b>t$, just specify witness indices. Otherwise record one residue class of entire layers modulo $b$ whose total size is at most $r/b\le u$. Its union lies in $B(K)$ and costs another $(C R_*)^u$ possibilities. Recover these layers by sources. For each other witness the earlier recorded layers send arcs to it and later ones do not, leaving at most $b$ indices. The choice of residue costs at most $b\le t\le u$, absorbed into the absolute constant.

**Records for high indegree.** Suppose every witness has more than $s$ predecessors in its current residual. Let $p=\lceil(r/s)\log(2x)\rceil$. The number of sequences is at most

$$
 M(F)(C R_*)^u
 \binom{N+p}{p}^{t}\,2^u\,t^{u/(2x)}. \tag{12}
$$

In the current deleted block $B(Q_i)$ sample $p$ vertices uniformly with replacement. Each witness has probability at most $\exp(-ps/r)\le1/(2x)$ of having no sampled predecessor. Choose a realization with at most $j/(2x)$ exceptions in that layer. Record the unordered set of sampled vertices, indicating exceptional witnesses in the full union by a mask and giving their indices explicitly. Each other witness belongs to the last layer whose sample contains a predecessor of it, since later vertices survive its deletion. This proves (12), including layers with no witnesses. As in (11) unused positions need no vertex names.

**Counting choices.** Suppose a marked set of original size $w$ has at least $w/4$ vertices in an auxiliary residual $G$ of the current graph $F$, at most $wa$ induced arcs there ($a\ge1$), and at most $b$ marks lie in any $B_F(Q)$. For

$$
 1\le j\le\max(1,\lfloor w/(512a)\rfloor)
$$

there are at least $(w/(16b))^j$ distinct canonical choices in $F$ with witnesses from $G$. Indeed at least $w/8$ marks have underlying degree at most $16a$ among the remaining marks. There are at least $(w/16)^j$ ordered independent tuples, since the first $j-1$ choices exclude at most $(j-1)(16a+1)$ vertices. In $G$ cover such a tuple by the Target Lemma and keep at most one QK witness per entry. They lift together into a QK of $F$, so the canonical choice containing them still covers the tuple. Each choice accounts for at most $b^j$ tuples. This is the tuple argument of Wang–Chen, Lemma 3.2, with no eligibility condition.

### 6.2. Clearing small degrees without an order-dependent logarithm

It suffices to consider $x$ sufficiently large and $d\le x^3$, since otherwise (10) is immediate with an absolute constant. Put $t=\lfloor x/8\rfloor$. As in Wang–Chen, Lemma 4.1, there is a residual $H$ of order at least $3N/4$ with $\log M(H)=O(r/x)$. Indeed in a run of $t$ layers from $F$ let $m$ be the least number of choices at any node of depth less than $t$. Then $m^t\le M(F)2^r$. Move to a node attaining $m$, at cost at most $N/8$ deleted vertices. Repeat twice in total, starting from $\log M(D)\le N\log 2$. The resulting logarithm is $O(N/x^2+r/x)=O(r/x)$. All runs used here have enough vertices, since each layer deletes at most $r$.

In a residual of $H$ mark $w>0$ vertices of current **closed** indegree at most $s'$ (that is, $|B(v)|\le s'$). For a deletion by a marked singleton or maximal QK define efficiency as the fraction of its deleted vertices which are marked. Write $\eta$ for the largest efficiency and $z=w/(r\eta)$. Then

$$
 z=O(1+(s')^{3/7}+\sqrt{s'/x}). \tag{13}
$$

To verify this adaptation of Wang–Chen, Lemma 4.2, a marked singleton shows $a=s'\eta\ge1$ and has at most $a$ marked predecessors. A QK covers at most $b=r\eta$ marks by maximal extension. These bounds on the marked induced arc count and QK coverage persist in further residuals by restriction and lifting. There is no assumption that a singleton deletion costs at most $r$.

For $z\ge16$ count $\lfloor z/8\rfloor$ layers with $j=\max(1,\lfloor w/(512a)\rfloor)$. At least $7w/8$ marks remain, so the tuple argument gives at least $(z/16)^u$ sequences, with $u=\lfloor z/8\rfloor j\gg rz^2/s'$. Use (11). If $\log M(F)>u$, then $z\ll\sqrt{s'/x}$. Otherwise taking $u$-th roots gives $z\ll\max(1,s'/z^2)^3$, proving (13). Smaller $z$ are covered by the constant.

Set $s=\lceil x^2\log^3(2x)\rceil$, $s'=s+1$. Mark every vertex of open indegree at most $s$ in a residual $F$ of $H$. Repeatedly choose a most efficient deletion until at most $N/(s')^2$ original marks remain. If $m$ marks are present and $\Delta$ disappear, (13) bounds the cost by

$$
 O\!\left(r(1+(s')^{3/7}+\sqrt{s'/x})\frac{\Delta}{m}\right).
$$

The sum of $\Delta/m$ is at most $1+2\log s'$ by integration up to the last step, counting the final step by one. Delete surviving marks by singletons for at most $N/s'$ additional cost. The total is

$$
 O\!\left(r(1+(s')^{3/7}+\sqrt{s'/x})\log(2s')\right)+N/s'=o(N).
$$

Here $(s')^{3/7}=O(x^{6/7}\log^{9/7}(2x))$ and $r=N/x$. The estimate is uniform in $N$. The auxiliary residual $G$ left by this procedure consists entirely of vertices of indegree $>s$ **in $F$**.

### 6.3. Comparing the counts

Starting at $H$ take $t=\lfloor x/8\rfloor$ maximal QK deletions with $j=\max(1,\lfloor N/(512d)\rfloor)$. Each current $F$ has order at least $5N/8$. Use the preceding auxiliary $G$ only to choose witnesses. It has at least $N/2$ vertices for large $x$. Apply the tuple argument with $w=N$, all original vertices marked, $a=d$, $b=r$. The arc bound $Nd$ holds in every induced graph with this **original** $N$. There are at least $(x/16)^u$ sequences, $u=tj\gg rx^2/d$, whose witness sets meet the hypothesis of (12). The actual deletion uses the canonical QK in $F$.

At least one witness is needed among these choices since $x>16$, so $r>s$. Consequently $p=O((r/s)\log(2x))$. The factors in (12) satisfy

$$
 \log M(H)=O(r/x)=O(u),\qquad
 \frac{p}{j}=O\!\left(\frac{d\log(2x)}{xs}\right)=O(\log^{-2}(2x)),
 \qquad
 \log\binom{N+p}{p}\le p\log(e(1+N/p))=O(p\log(2x)),
$$

using $N/p\le xs$ and $d\le x^3$. Hence the sample term has logarithm $o(u)$, and the exception factors cost $\exp(O(u))$. Taking $u$-th roots gives

$$
 x\ll \max(1,r/u)\ll \max(1,d/x^2).
$$

Thus $x^3=O(d)$ for large $x$, as required. $\square$

### 6.4. From coverage to size

For $\Delta^-\le d$, apply (10) in the residual $F$ of §1 and repeatedly delete the resulting closed neighborhoods. After $O(d^{1/3}\log(2d))$ steps or earlier exhaustion, at most $|F|/d$ vertices remain, by geometric decay. Each deleted block is covered by a QK of the original $F$ by lifting, and therefore has assigned weight at most $|F|$ by (6). The final vertices have weight at most $d$ each. This gives

$$
 |X|=O(|F|d^{1/3}\log(2d)),\qquad
 n=|P|+|X|+|A|+|F|=O((n-|Q|)d^{1/3}\log(2d)),
$$

since $|P|\le|A|$ and $n-|Q|=|A|+|F|$. This proves the claimed savings for all $d$, including empty $F$. The argument uses cardinality of closed neighborhoods in (10). It gives no order-independent positive lower bound on the unrestricted weighted half-credit game.

## 7. Reproduction and limits of the computation

Run from the repository root.

```bash
python3 -B tools/audit_zero_float.py studies/targets/es/astra116_universal_linear_es_qk/verify_astra116.py
```

The auditor reported **ALL PASSED**, 5,488 AST nodes, stdlib-only imports, no floats or raw division, exit code zero, no warnings and no cache artifacts. The verifier recomputes the following checks.

| Check | Scope |
|---|---|
| Two-color lemma | 29,958 labeled graph pairs through order four, including 96 with unavoidable holes. For each red graph all maximal oriented blue subgraphs suffice, because deleting blue arcs can only improve the secondary optimum. |
| Contraction and the charge in §3 | All 10,093 oriented heavy graphs with admissible weights on one to four vertices. For the constructed target, 87,843 possible selections and coverage patterns are tested, allowing extra direct coverage from outside. Also 300 seeded graphs on five to nine vertices and a nine-vertex example where three returning paths force a hole. |
| Minimum QK exchanges | All 2,430 sink-free digraphs through order four including the empty graph, and all 16,168 sink-free orientations on five vertices. The checks enumerate minimum QKs, minimal choices of $P$, exit assignments, residual QKs and minimal prunings. Of 45,333 cases, 42,338 shrink strictly. Additional examples realize loads two, three and four in actual minimum QKs. |
| Weighted bound and SNC | All 720 permutations of six colors, all 2,640 labeled regular seven-vertex tournaments, and rational triangle tests up to $M=10^{12}$. |
| Prime extension | All 1,625 strong inputs of orders two through four, duplicating vertex zero. The verifier checks strong connectivity, pair-generated module closures, orientation when applicable, and 125,689 QK traces for projection and exact lifting. |
| Deletion records | All 12,929 nonempty maximal-QK deletion prefixes on the 4,096 loopless four-vertex digraphs, checking subunion decoding, lifting and the direction of the last-hit rule. |

These computations exercise the local arguments. The arbitrary-order inequalities, the asymptotic estimates and the distinction between a single SNC witness and the minimax game depend on the proofs above.
