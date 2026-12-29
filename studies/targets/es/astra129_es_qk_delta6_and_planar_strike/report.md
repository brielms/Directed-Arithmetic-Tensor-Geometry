# Astra 129 · Quasi-kernel size, asymmetric indegree and fractional covers

Directed Arithmetic Tensor Geometry (DATG) · ES-QK · Mathematical study and Lean 4.35.0 blueprint

## Results and limits

Write $n=|V|$. All input digraphs are finite and loopless. Opposite arcs are allowed, and outdegrees are unrestricted. Size and membership conclusions assume no sinks. Coverage and kernel-perfect set conclusions allow sinks.

| Hypothesis | Conclusion | Proof |
|---|---|---|
| Asymmetric indegree at most five, **no bound on total indegree** | $2q_2\le n$ | §§1–2 |
| Total indegree at most six | $19q_2\le10n$ | §3 |
| Total indegree at most seven | $16q_2\le9n$ | §3 |
| Asymmetric indegree at most six or seven, arbitrary total indegree | $17q_2\le9n$ or $62q_2\le35n$, respectively | §3 |
| Indegree six, with the heavy graph in §5, including arbitrary mixtures of B and C with a lower-degree remainder | $2q_2\le n$ | §5 |
| Indegree at most three | $\gamma_{\rm KP}\ge7/18$ with stronger bounds at smaller local degrees | §4 |
| Indegree at most four | $v_{\rm QK}\le11/18$ | §4 |
| Planar underlying graph, no Four-Color Theorem | $\gamma_{\rm KP},\gamma_{\rm cov}\ge5/12$, $v_{\rm QK}\le7/12$, $12q_2\le7n$ | §6 |

**Unresolved here** are the unconditional half bound at indegree six, including the oriented case, the planar half bound without four-coloring, and the conjectural $3/7$ KP bound. I do not assume that B and C exhaust the possible local deficits. Section 7 proves minimality for a specified single-step test and gives exact witnesses. No obstruction there is a counterexample to the conjecture. Section 8 separates the finite checks from the proofs. These are paper proofs, with no new kernel verification claimed.

The starting point is [Carbon #3, especially §§1.4–1.5, 2.2 and 3.2](../carbon3_esqk_indegree6_and_obligations/report.md). The matching, rotation and targeting arguments below also draw on [Astra 114](../astra114_erdos_szekely_strike1/report.md), [Astra 116](../astra116_universal_linear_es_qk/report.md) and [Helium B5](../helium_b5_delta6_q2_half/report.md). Proofs are given here so none of those reports is needed as a black box.

## 1. Two ways of paying for a replacement

Write $I(U)=\{x:\exists u\in U,\ x\to u\}$, $B(U)=U\cup I(U)$, and $B^2=B\circ B$. A subscript restricts the calculation to an induced graph. A quasi-kernel (QK) is an independent set $Q$ with $B^2(Q)=V$, and $q_2$ is its minimum size. A kernel has $B(Q)=V$. A set is kernel-perfect (KP) if every subset has a kernel in its induced graph. Write $D^a$ for the asymmetric arcs, deleting both directions of every digon.

**Target lemma.** For every KP set $K$ there is a QK $R$ with $K\subseteq B(R)$ and $R\cap(I(K)\setminus K)=\varnothing$. Take a QK on $V\setminus B(K)$, then a kernel on those members of $K$ with no arc to the first selection. The union is independent in both directions, covers $K$ directly and its predecessors within two. Existence of QKs follows first by this construction with singleton targets and induction from the empty graph. A set acyclic in $D^a$ is KP. In any restriction select a sink of the asymmetric arcs and delete it and its predecessors. Every outgoing neighbor is also deleted, so recursion gives a kernel.

Fix a **minimum** QK $Q$. Set $A=I(Q)$ and $F=V\setminus B(Q)$. Choose inclusion-minimal $P\subseteq Q$ with $I(P)=A$, set $X=Q\setminus P$ and $\delta=|A|-|P|$. Each $p\in P$ has a distinct private predecessor in $A$ pointing to no other vertex of $P$, so $\delta\ge0$. Every member of $F$ points to $A$ and none points to $Q$. Every $x\in X$ has all exits in $F$, since an exit to $A$ would allow deletion of $x$ while preserving absorption through $P$. Assign one exit to each $x$ and let $w(v)$ count assignments to $v$. Write

$$
 T=\{v\in F:w(v)>0\},\quad Z=F\setminus T,\quad H=\{v\in T:w(v)\ge2\},
 \quad V_j=\{v\in T:w(v)=j\}.
$$

For $v\in T$ put $\ell_v=w(v)-1$. Let $L=\sum_T\ell_v$ and $y=|Z|+\delta$. Counting the partition gives

$$
 n-2|Q|=y-L,\qquad |Q|=|P|+\sum_T w(v). \tag{1}
$$

Every $v\in H$ receives an arc from $P$. Otherwise insert $v$ and delete every member of $Q$ pointing to $v$. At least two disappear, all of $P$ remains and absorbs $A\cup F$ within two, a contradiction. All the $w(v)+1$ incoming arcs just counted are asymmetric, since $F$ sends no arcs to $Q$. Thus

$$
 d^-_{D[F]}(v)+w(v)+1\le d^-_D(v),\qquad
 d^-_{D^a[F]}(v)+w(v)+1\le d^-_{D^a}(v). \tag{2}
$$

For a QK $R_0$ of $D[F]$ let $D_0=T\cap B_F(R_0)$ and put

$$
 E=\sum_{D_0}\ell_v,\quad \tau=|T\cap I(R_0)|,\quad
 \sigma=|T\cap I(R_0\cap T)|.
$$

Subscripts on these numbers will also denote restriction of the **counted** vertices to a specified part of $T$. For $R\subseteq R_0$ let $U(R)=P\cap I(R)$ and let $H_A(R)$ consist of those $a\in A$ without an exit to $P\setminus U(R)$. Call these vertices disabled. Private predecessors give $|H_A(R)|\le\delta+|U(R)|$. Write $u=|U(R_0)|$, $h=|H_A(R_0)|$, $z=|Z\setminus R_0|$.

Retain $P\setminus U(R)$ and $X\setminus B^2(R)$, and add $R$. This is independent. All $A$ reach a retained $p$ or a deleted $p$ pointing to $R$. Thus it suffices that every vertex of $F$ reach $R$ within two or point to an $a$ with a retained successor. When $R$ contains $R_0\cap T$ and directly covers $D_0$, at least $E+\tau+|R_0\cap T|$ members of $X$ disappear. With $R=R_0$ this proves

$$
 E+\tau+u+z\le |Z|,\qquad E+\tau+h+z\le y. \tag{3}
$$

### 1.1. Only asymmetric arcs need to be charged

Protect $R_0\cap T$. For each of the $\tau-\sigma$ positive vertices having a selected successor but no positive one, protect one such successor in $Z$. Let $J$ be their image, $j=|J|\le\tau-\sigma$. For each vertex of $Z\setminus R_0$ protect one endpoint in $R_0$ of a shortest path of length at most two in $F$. Now every vertex of $T$ is absorbed within two by the protected set. Indeed $D_0$ is directly covered, and a two-step path from a missed vertex has a directly covered intermediate, whose one-step endpoint was protected or replaced by another such endpoint.

Call a disabled $a\in H_A(R_0)$ bad if $a\to R_0$ (meaning some arc), and good otherwise. Protect one endpoint of such an arc for each of the $b$ bad vertices. Finally protect

$$
 W=((Z\cap R_0)\setminus J)\cap I(\{\text{good disabled vertices}\}),\qquad M=|W|.
$$

Every remaining unprotected member of $Z\cap R_0$ points to $A$, hence reaches a retained $p$ or a protected bad-vertex endpoint within two. Here disabled sets only shrink when selections shrink. The preceding replacement with the protected set therefore gives

$$
 E+\tau\le j+z+b+M. \tag{4}
$$

Every arc used from $W$ to a good vertex is asymmetric, because its tail belongs to $R_0$. For $k\ge1$ bounding asymmetric indegree **at vertices of $A$ alone**, $M\le k(h-b)$. Thus $E+\sigma\le z+kh$, and (3) implies

$$
 \boxed{(k+1)E+k\tau+\sigma\le ky.} \tag{5}
$$

This argument tolerates arbitrarily many incoming digons on the disabled layer.

### 1.2. The total-degree version

For total indegree at most $d\ge2$ we use

$$
 d E+(d-1)\tau+\sigma\le(d-1)y. \tag{6}
$$

Here is a growth proof of the needed part of Carbon's dynamic inequality. Begin with $R=(R_0\cap T)\cup J$. Keep a list of processed vertices of $A$, initially empty. Whenever an unprocessed $a\in H_A(R)$ has one of the following properties, mark it and apply the first applicable rule.

* If $a$ points to $R_0$, add one such successor.
* If $a$ has an incoming arc from outside $F$, add one endpoint in $R_0$ of a path in $F$ of length at most two for each predecessor in $F$.
* If $a$ has a predecessor already in $R$, do the same for all its other predecessors in $F$.

Each operation adds at most $d-1$ vertices and ensures every predecessor of $a$ in $F$ reaches the enlarged $R$ within two. Stop when no rule applies. Processed vertices stay disabled by monotonicity. Among unprocessed disabled vertices take as $S$ those with no arc to $X\setminus B^2(R)$. They have only $F$-predecessors and no adjacency to $R$, so are independent and compatible with both retained parts of $Q$. Add them to the replacement. Every unprocessed disabled vertex is now selected or has a retained successor. This proves absorption in $F$, and all other checks are unchanged.

Putting $u'=|U(R)|$, $h'=|H_A(R)|$, minimum size gives

$$
 E+\tau+u'\le j+(d-1)h',\quad E+\sigma+u'\le(d-1)(\delta+u').
$$

Together with (3), $u'\le u$, this gives (6), even with $+u'$ on the left. In particular the proof never needs a uniform bound on outdegree.

### 1.3. A second, global comparison

For **any** QK $Q^*$ of $D$, write $E^*,\tau^*$ using $T\cap B_D(Q^*)$ and $T\cap I_D(Q^*)$ in place of the local sets. Then

$$
 \boxed{y\ge E^*+\tau^*+|Z\setminus Q^*|.} \tag{7}
$$

Indeed, among the members of $X\cap Q^*$ whose assigned exit is directly covered by $Q^*$, retain a minimal subset preserving $I(Q^*)$, keeping all other members of $Q^*$. Each deleted vertex still reaches the selection via its exit, since $F$ has no arcs to $X$. All vertices outside $Q^*$ remain absorbed because the predecessor set was preserved. Each retained member of this eligible subset has a private predecessor in $A$ (only $A$ points to $X$). These predecessors avoid $A\cap Q^*$ and the original private predecessors of $P\cap Q^*$, which also avoid $A\cap Q^*$. Hence those three counts together are at most $|A|$. The remaining $X$ count is at most $|X|-\sum_{T\cap B(Q^*)}w$. Add $|Q^*\cap T|+|Q^*\cap Z|$ and compare to $|P|+|X|$. Cancellation gives (7).

## 2. Exact half for asymmetric indegree at most five

We give the rotation argument explicitly, including the two different arc sets used after contraction.

**Rotation lemma.** Let $G$ have indegree at most two, allowing loops and counting each once. Let $G_b$ be a spanning oriented subgraph (no loops or digons). Among disjoint red and blue sets inducing DAGs in $G$ and $G_b$ respectively, maximize red size and then blue size. For the number $r$ of uncolored vertices,

$$
 2r\le \#\{\text{loop vertices of }G\}.
$$

**Proof.** Inserting a hole into either color forces a cycle of that color through the hole, or one of the objectives improves (red insertion does not erase blue). Its two incoming arcs are exhausted by one blue witness and either a red witness or a loop. Along a nonloop incoming arc copy the tail's color to the hole and erase the tail. The only incoming arc of that color is gone, so the result is again optimal.

For an initial hole let $U$ be the set of vertices reaching it, including itself. Moving backwards along simple paths can make every member the hole. No other initial hole lies in $U$, since the first encounter along such a path would give adjacent holes. The set is predecessor-closed. At each vertex the two cycle witnesses when it is the hole supply two internal outgoing arcs and two internal incoming arcs. Summing proves equality throughout. The weakly connected balanced graph on $U$ is strongly connected, since a source component can send no arcs by balance. Thus these $U$'s are disjoint. At a hole the two outgoing witnesses inside $U$ are also unique by color. Moves along outgoing arcs are legal too, since any cycle through the new vertex lies in $U$. An internal nonloop arc incident to the hole and outside $G_b$ forces the opposite endpoint red, and a loop forces the other incoming and outgoing neighbors blue.

Suppose a non-cut vertex $x$ of the underlying graph on $U$ has no loop. Move the hole there and join its two distinct incoming neighbors by a shortest undirected path avoiding $x$. With $x$ this gives a cycle of length $l\ge3$. Walk the hole repeatedly around it. Each lap rotates the $l-1$ colors by one position. The incoming neighbors of $x$ must always differ, so this circular word alternates and $l$ is odd. At any fixed phase every occupied position on the cycle sees both colors over successive laps, because a partial lap merely permutes the positions. No arc between different cycle vertices can be outside $G_b$, nor can any cycle vertex have a loop, by the forced colors above. Thus the cycle edges are singly oriented. An odd cycle cannot alternate sources and sinks, so a vertex other than $x$ has one incoming and one outgoing cycle edge. The shortest path is induced, hence this vertex has at most three cycle neighbors including a possible chord to $x$. Since the four internal arc incidences have no loops or digons within the cycle, at least one incidence goes to a fixed off-cycle neighbor. When it is the hole that neighbor forces the cycle neighbor on the same side to have the opposite color on every lap, a contradiction. Each $U$ has at least three vertices by the blue cycle, and at least two non-cut vertices by the leaves of a spanning tree. Both have loops. Summation proves the lemma. $\square$

**Heavy target lemma.** Suppose a part $H_0$ of the heavy set has asymmetric internal indegrees bounded by $4-w$. Its weights are $2,3,4$. Let $C$ be the union of the directed cycles in its weight-three layer. These cycles are disjoint, induced and have no entering asymmetric arcs in $H_0$, by indegree one. Write $N=H_0\setminus C$ and let $W_3$ be its weight-three vertices. There exists an asymmetric DAG target consisting of all but one vertex per cycle and a maximum-cardinality DAG $K_N$ of $D^a[N]$ containing every vertex of weight at least three. For any independent selection directly covering this target, with counts defined as for (7),

$$
 E_N+\tau_N\ge L_N-r,\quad 4r\le |W_3|,\quad E_N\ge 2|W_3|, \tag{8}
$$

where $L_N=\sum_N\ell_v$. On each cycle of length $l$, $E\ge2(l-1)$ and either the whole cycle is directly covered or $\tau\ge1$ and $\tau+\sigma\ge2$.

**Proof.** On weight-two roots of $N$ put an arc for every positive asymmetric path with internal vertices in $W_3$, merging repeats and allowing a return to the same root. Each last arc determines at most one starting root by following unique predecessors backwards through $W_3$. The resulting $G$ has indegree at most two. A loop uses at least two internal vertices because the original asymmetric graph is oriented. Distinct loop roots use disjoint internal vertices by the same backward uniqueness. Apply rotation with blue graph the original asymmetric arcs on the roots. Thus $4r\le |W_3|$.

Take all red roots, $W_3$, and all weight-four sources. A cycle would project to a directed closed walk among red roots. Conversely a closed walk in the contracted graph lifts to one in the original. This DAG has maximum size. Given any DAG, add all missing $W_3$, deleting for each newly added vertex the first root on its unique backward chain, if present. A cycle through that vertex would require that root, or would encounter a source, both impossible. Add all weight-four sources too. No size was lost, so maximal red size proves optimality.

The missed vertices of $N$ are weight-two roots, all but at most $r$ blue. The missed blue vertices together with the selected members of $K_N$ form a DAG, since missed vertices have no arc into the selection. By maximum size, $|K_N\cap I(\text{selection})|$ is at least the missed count minus $r$. This proves (8). The cycle pieces can be adjoined because they have no entering asymmetric arcs. If one cycle vertex is missed, its successor is directly covered but unselected. Its second successor is either selected, giving a $\sigma$ witness at the first successor, or contributes a second $\tau$. $\square$

**Theorem 1.** If $\Delta^-(D^a)\le5$, then $2q_2(D)\le n$.

**Proof.** By (2) take $H_0=H$ and hit the lemma's target in $F$. On $N$, $6E+5\tau+\sigma\ge5L_N-5r+E_N\ge5L_N$. On a partially covered cycle the contribution is at least $12(l-1)+6\ge10l$ since $l\ge3$. Full coverage suffices by itself. Weight-one contributions are nonnegative. Thus $5L\le6E+5\tau+\sigma\le5y$ by (5) at $k=5$. Apply (1). The same proof needs only the local degree bounds of the heavy target lemma and asymmetric indegree at most five on $A$. $\square$

## 3. Unconditional size bounds by a weighted maximum DAG

The choice of price below pays separately for a covered vertex that points into the selection and one that belongs to it. A maximal extension makes the second payment available even at missed vertices.

**Theorem 2.** For $\Delta^-\le6$ one has $19q_2\le10n$. For $\Delta^-\le7$ one has $16q_2\le9n$.

**Proof.** Use $(d,\lambda)=(6,1/10)$ or $(7,2/9)$ respectively. For weight $w$ put

$$
 t_w=w-1-\lambda w,\qquad a_w=1+(w-1)/(d-1)+\lambda w.
$$

Let $a(S)=\sum_{v\in S}a_{w(v)}$ on $H$. Choose $K\subseteq H$ maximizing $a(K)$ among asymmetric DAGs. Hit $K$ by a QK of $F$, then extend it greedily to a maximal independent set $R_0$ of $F$. This preserves direct coverage and the QK condition. Set

$$
 M=H\setminus B_F(R_0),\quad C=K\cap I(R_0),\quad R_K=K\cap R_0.
$$

For any asymmetric DAG $N\subseteq M$, $R_K\cup N$ is an asymmetric DAG, because no arc goes from $M$ to $R_K$. Hence

$$
 a(C)\ge a(N). \tag{9}
$$

For $v\in M$ let $i,o$ be its in- and outdegrees in $D^a[M]$. A random uniform order of $M$ selects a DAG by taking every vertex earlier than all its incoming neighbors **or** earlier than all its outgoing neighbors. The last vertex on a directed cycle fails both tests. As the two neighbor sets are disjoint, the selection probability is

$$
 p(i,o)=\frac1{i+1}+\frac1{o+1}-\frac1{i+o+1}.
$$

Thus (9) pays at least $\sum_M a_w p(i,o)$.

Each $v\in M$ has an asymmetric predecessor in $K$, or adjoining $v$ would improve the maximum. By maximal independence it also has a predecessor in $R_0$, necessarily asymmetric since $v$ is missed. Equation (2) gives $i\le d-w-2$. If equality holds, the two predecessors must coincide at a unique $b(v)\in R_K$. Deleting $b(v)$ and inserting $v$ is acyclic, so $a_{w(b(v))}\ge a_w$. Moreover **these predecessors are distinct**. Two such vertices sharing one could replace it together, as neither receives an asymmetric arc from the remaining $K$ and two vertices induce an asymmetric DAG. This improves weight since $2a_2>a_{d-1}$ in both rows. Consequently

$$
 \sum_{R_K}(a_w-1)\ \ge\ \sum_{v\in M:\ i=d-w-2}(a_w-1). \tag{10}
$$

Here is the entire numerical comparison. For each allowed $w,i$ define

$$
 F_{w,i}(o)=a_w p(i,o)+(a_w-1){\bf1}_{i=d-w-2}-t_w+(o-i)/6.
$$

The entries below are minima over all integers $o\ge0$, in order $i=0,\ldots,d-w-2$. The last column gives a minimizing $o$ for each entry.

| $d$ | $w$ | minima | minimizers |
|---|---|---|---|
|6|2| $3/5,2/15,1/4$ | $0,1,1$ |
|6|3| $0,2/15$ | $0,1$ |
|6|4| $2/5$ | $0$ |
|7|2| $19/18,14/27,53/270,121/216$ | $0,1,2,2$ |
|7|3| $2/3,0,3/5$ | $0,1,2$ |
|7|4| $5/18,181/216$ | $0,2$ |
|7|5| $5/3$ | $0$ |

For direct verification, the forward difference is

$$
 1/6-a_w\left(\frac1{(o+1)(o+2)}-\frac1{(i+o+1)(i+o+2)}\right).
$$

It is nondecreasing since the decrement of $1/((o+1)(o+2))$ is $2/((o+1)(o+2)(o+3))$. At the listed $o$ it is nonnegative and at $o-1$ when present it is nonpositive, by substitution. This proves the table for unbounded outdegree.

Sum $F_{w,i}(o)\ge0$ over $M$. The last terms cancel by arc counting. Equations (9)–(10) give $a(C)+\sum_{R_K}(a_w-1)\ge\sum_M t_w$. For each directly covered heavy vertex the amount $d\ell_v/(d-1)+{\bf1}_{v\in I(R_0)}$ exceeds or equals $t_w$ with surplus $a_w$ if unselected and $a_w-1$ if selected. Thus (6) gives

$$
 y\ge dE/(d-1)+\tau\ge\sum_H t_w\ge L-\lambda|Q|.
$$

Now (1) gives $(2-\lambda)|Q|\le n$. Empty sets throughout use zero sums. $\square$

**Limit of this comparison.** The zero in the six-row at $w=3,i=o=0$ requires $1+2/5+3\lambda\ge2-3\lambda$, hence $\lambda\ge1/10$ for this pointwise argument. That is a limit of the displayed relaxation. It says nothing about the attainability of all its equalities in a minimum QK. Section 7 gives a different obstruction realized by actual graphs.

**Separate degree parameters.** In fact the proof needs only $d^-_{D^a[F]}(v)+w(v)+1\le d$ for $v\in H$ and $y\ge(1+1/k)E+\tau$ for the chosen hit. Put $a_w=1+(w-1)/k+\lambda w$, keeping the same $t_w$. The argument works whenever $2a_2>a_{d-1}$ and the local $F_{w,i}$ are nonnegative, replacing $d/(d-1)$ by $1+1/k$ throughout the surplus computation. The cap on $i$ still uses $d$ alone. Thus the pricing degree and the residual degree may come from different layers of the graph.

In particular, with only $\Delta^-(D^a)\le d$, use (5) at $k=d$. At $d=6,7$ take $\lambda=1/9,8/35$ respectively. The differences $2a_2-a_{d-1}$ are $5/9,4/35$. For completeness, the minima by increasing $i$ are as follows, at exactly the same minimizers as above. The same forward-difference test proves every entry.

| $d$ | $w$ | minima with $k=d$ |
|---|---|---|
|6|2| $11/18,4/27,55/216$ |
|6|3| $0,1/9$ |
|6|4| $1/3$ |
|7|2| $37/35,11/21,107/525,39/70$ |
|7|3| $23/35,0,101/175$ |
|7|4| $9/35,83/105$ |
|7|5| $11/7$ |

The conclusion $(2-\lambda)|Q|\le n$ gives $17q_2\le9n$ and $62q_2\le35n$, respectively, independently of total indegree.

## 4. A local color order breaks the six-color pairing bound

Write $\gamma_{\rm KP}$ for the maximum, over laws on KP subsets, of the least inclusion probability. Use $\gamma_{\rm cov}$ for the same objective on $B(Q)$ for QKs $Q$, and $v_{\rm QK}$ for the minimum over QK laws of the largest membership probability, on nonempty graphs. The target lemma gives $\gamma_{\rm cov}\ge\gamma_{\rm KP}$.

**Membership bridge.** Suppose $D$ is sink-free and for every independent $S$, assigning one exit to each member gives an image admitting a KP cover of marginal at least $p\le1/2$. Then $v_{\rm QK}\le1-p$. Indeed, on the convex hull of QK incidence vectors minimize the largest coordinate, obtaining value $v$. There is a probability vector $f$ with every QK of weight at least $v$. To see this, for $t<v$ minimize $\sum_i(x_i-t)_+^2$ over that compact hull. Its nonzero positive-part vector $(x-t)_+$ has nonnegative scalar product with every displacement from the minimizer into the hull by the one-sided derivative. Normalize it to sum one. Its value on every hull point exceeds $t$, and a convergent subsequence as $t\uparrow v$ gives $f$. Pairing $f$ with an optimal law forces marginal $v$ throughout its support. If $v>1-p\ge1/2$, this support is independent since adjacent marginals sum to at most one. Apply the assumed law to its exits. Every predecessor in the support of a selected target is omitted by the target lemma, so expected weight is at most $1-p$, a contradiction. Uniform averaging also gives $q_2\le nv_{\rm QK}$.

Two elementary KP facts will be used. In a bipartite digraph on sides $U,V$ start with $X=U$, set $Y=V\setminus I(X)$ and replace $X$ by $U\setminus I(Y)$. The update is monotone in $X$ and the iteration descends from the top to a fixed point. Then $X\cup Y$ is independent and absorbs every omitted vertex directly. This works on every restriction. Also an ordered union of KP blocks with no arcs from earlier to later blocks is KP. On any restriction take a kernel of the first block, remove that block and all predecessors of the kernel, and recurse. The lack of forward arcs gives independence.

**Theorem 3.** Every digraph of maximum indegree three has a single law on KP sets with the following simultaneous floors.

| Indegree | 3 | 2 | 1 | 0 |
|---|---|---|---|---|
| Inclusion probability | $7/18$ | $4/9$ | $28/45$ | $1$ |

Hence $\Delta^-(D)\le4$ gives $v_{\rm QK}(D)\le11/18$ in sink-free graphs. Each exit image spends at least one incoming slot outside itself, so the bridge applies.

**Proof of the law.** Work inside each strongly connected component. Their laws can be combined in reverse topological order by the ordered union fact. Internal indegrees are no larger than original ones. Either the underlying simple graph of the component is 5-degenerate, hence greedily six-colorable by removing and restoring low-degree vertices, or some induced subgraph has minimum degree at least six. In the latter subgraph twice its edge count is at least six times its order, and twice the arc count is at most that same quantity. Equality forces no digons, internal indegree three, underlying degree six everywhere and no entering arcs. Strong connectivity makes this the entire component.

Here are details of the six-coloring in the regular noncomplete case. In a connected graph of maximum degree six with a vertex of smaller degree, greedily color in decreasing distance from that vertex. Each nonfinal vertex has an uncolored neighbor. With a cut vertex color each piece including the cut vertex this way and permute colors to agree. Otherwise the regular graph $G$ is 2-connected. We need nonadjacent vertices with a common neighbor whose deletion together leaves a connected graph. Fix $x$. If $G-x$ is 2-connected, take $x$ and a vertex at distance two from it (a universal vertex in the regular case would force completeness). Otherwise $G-x$ has a cut vertex $s$. In two different components of $(G-x)-s$ choose, within each, a smallest nonempty set $U$ that is a component of $(G-x)-b$ for some cut vertex $b$ of $G-x$. Such a set exists by $s$. The graph induced by $U\cup\{b\}$ remains connected after deleting any one vertex of $U$, since a component separated from $b$ would contradict minimality of $U$. There is a neighbor of $x$ in $U$ since $G-b$ is connected. Choose one in each set. They are nonadjacent, and deleting both leaves $G-x$ connected by the preceding observation (the attachment vertices lie outside the two sets, as the sets lie in different components at $s$). The vertex $x$ has other neighbors. This proves the required pair in both cases. Give the pair one color, then greedily color the remaining connected graph in decreasing distance from their common neighbor. The last vertex sees a repeated color.

The complete exceptional component is a regular seven-tournament. Choose a uniform transitive triple. There are $7\binom32=21$ by their first vertex. Each vertex is first in three and last in three. The three predecessors send nine arcs in total, three within themselves and three to the vertex, leaving three to successors. Thus the vertex is middle in three more, for probability $3/7$. Triples are DAGs.

For a properly six-colored component, write $c_v$ for the color and

$$
 S_v=\{c_v\}\cup\{c_u:u\to v\},\qquad s=|S_v|\le4.
$$

Randomly order the six colors, allowing unused colors. Mix the following two rules with probabilities $2/3$ and $1/3$.

1. **Paired blocks.** In three successive pairs of colors, take vertices having no earlier **taken** predecessor. This is a KP set by ordered bipartite blocks. For $s=4,3,2,1$ the counts out of $720$ are at least $264,312,432,720$ respectively. Conditional on block index $r=0,1,2$, it suffices that the $2r$ preceding colors avoid the other $s-1$ palette colors, of probability $\binom{6-s}{2r}/\binom5{2r}$. Each index occurs one third of the time.
2. **Local second color.** Let $t_v$ be the rank of the second earliest color of $S_v$, or infinity for a singleton. A vertex is a candidate when its own rank is at most $t_v$. Retain it unless a candidate predecessor has strictly smaller threshold. There are no forward arcs between increasing threshold blocks. Within a finite block the vertices whose own rank equals the threshold have one color. Those strictly below it are independent too, since an arc between them would put two distinct colors before the second color of the head's palette. The infinite block consists of vertices of indegree zero. Thus this rule also gives a KP set, including when there are digons.

For the second rule, candidature has probability $2/s$ for $s\ge2$. A loss to $u\to v$ requires $c_u,c_v$ in that exact order as the first two colors of $S_v$. At least one outside color from $S_u\setminus S_v$ must precede $c_v$, since $t_u<t_v$. If $h=|S_u\setminus S_v|$, an upper bound on this loss is

$$
 \frac1{s(s-1)}-\frac1{(s+h)(s+h-1)}
 -\frac{h(h-1)}{(s+h)(s+h-1)s(s-1)}. \tag{11}
$$

The second term excludes $c_u,c_v$ first in the union. The third excludes two outside colors first in the union followed, in the relative order on $S_v$, by $c_u,c_v$ first there. These disjoint exclusions are valid since in the latter case $u$ is no candidate. For $s=4$, $h=0,1,2$ give bounds $0,1/30,2/45$.

When $s=4$ the three predecessor colors are distinct. Let $k$ of their vertices have $h>0$. The second rule gives at least $360-32k$ successes. For the paired rule put the two outside colors first, any two of those $k$ predecessors' colors next together, and the remaining two colors last. Both middle predecessors are excluded by the first block, rescuing $v$ in the last block. These $8\binom k2$ orders are additional to the $264$. Thus the mixed numerator over $2160$ is at least

$$
 2(264+8\binom k2)+360-32k\ \ge\ 840
$$

by $k=0,1,2,3$.

When $s=3$ and indegree is two, (11) for $0\le h\le3$ is at most $1/10$ per predecessor, giving $2/3-2/10=7/15$. When $s=2$ and indegree is one it is at most $1/3$, giving $2/3$. With repeated colors, charge by first **color** instead. For a fixed such color the loss requires that color and $c_v$ first in $S_v$ but not first together in that order globally. Thus the total loss is at most $(s-1)(1/(s(s-1))-1/30)$. This gives at least $2/5$ for $s=3$ and $8/15$ for $s=2$. Singletons always survive. Combining with the paired counts yields all four asserted margins. $\square$

## 5. Global reselection for both barriers and a mixed remainder

**Theorem 4.** At total indegree at most six, it suffices that **one** minimum-QK decomposition from §1 have the following form. In $H$ designate disjoint copies of the directed triangle of weight four (B) and of the tournament on $\mathbb Z/5$ with steps $1,2$ of weight three (C). After deleting their vertices the remaining heavy set $H_0$ must satisfy $d^-_{D^a[H_0]}(v)\le4-w(v)$. Then $2q_2\le n$. This permits arbitrary weight-one vertices, outgoing arcs from the copies, digons elsewhere and arbitrary structure in $A$. The copies have no incoming arcs from $A$ or the rest of $F$ by (2), since their internal arcs already fill the budget.

**Proof.** On a triangle target two consecutive vertices and on a five-tournament target three consecutive vertices. These are DAGs. Combine them with the §2 target on $H_0$. This is still an asymmetric DAG because no arcs enter the copies from the rest. Hit the union in $F$ to obtain $R_0$. Use the notation of (3)–(4). Choose one good disabled successor for every member of $W$, and let $f_a$ count assignments to $a$. Thus $\sum f_a=M$. Put $A_3=\{a:f_a\ge3\}$. In $A_3\cup H_0$ indegrees are at most $6-f_a$ on $A_3$ and $5-w$ on $H_0$, since the assigned $Z$ or $Q$ predecessors are outside the union. Both bounds are at most three.

Take the law of Theorem 3 on this union and adjoin the fixed DAG targets in B and C. The union is KP since the sampled set sends no arcs into those copies. Apply the target lemma **in the full graph** to obtain $Q^*$. Each assignment to a sampled $a$ excludes its tail from $Q^*$. With $p_0,p_1,p_2,p_3=1,28/45,4/9,7/18$, the expected number of these exclusions is at least

$$
 \sum_{f_a\ge3} f_a p_{6-f_a}\ge (4M-11(h-b))/3. \tag{12}
$$

For $f=0,1,2$ the right summand is nonpositive, and for $3,4,5,6$ the left summands are $7/6,16/9,28/9,6$ respectively. These exclusions lie outside $J$.

For each distinct endpoint of $J$ choose a different original positive witness pointing to it (the fibers of the chosen map are disjoint). Allocate the endpoint to the witness's part. Denote their counts by $j_U$, so $j_U\le\tau_U-\sigma_U$. For witnesses in $N$ of (8) and in $V_1$, each endpoint outside $Q^*$ counts in $|Z\setminus Q^*|$ and an endpoint in $Q^*$ contributes its witness to $\tau^*$. Thus we may count $j_N+j_{V_1}$ in addition to (12), consuming only the $\tau^*$ credit of those two parts.

For each other part let $g_U$ be a lower bound on the expected $E^*_U+\tau^*_U$. For $N,V_1$ use only expected $E^*_U$, with $g_N=(7/18)L_N$, $g_{V_1}=0$. Applying (7), then (12), (4) and (3), gives

$$
 \begin{aligned}
 y&\ge\sum_U g_U+j_N+j_{V_1}+(4M-11(h-b))/3\\
 &\ge\sum_U g_U+j_N+j_{V_1}+5(E+\tau)-4j/3-11y/3 .
 \end{aligned} \tag{13}
$$

Indeed substitution leaves the additional nonnegative $7(z+b)/3$. We check that each part contributes at least $14L_U/3$ on the right after moving $-11y/3$ to the left.

* On $N$ the contribution is at least $(7/18)L_N+(14/3)(E_N+\tau_N)+E_N/3$. By (8) the two extra terms $(7/18)L_N+E_N/3$ pay $14r/3$, since $L_N,E_N\ge 2|W_3|\ge8r$. Weight one has no required payment.
* For a B copy $L_U=9$ and for a C copy $L_U=10$. Each is a tournament, so at most one vertex can be selected. Both selections $R_0,Q^*$ directly cover at least the target. Hence $E\ge6$ and $\tau\ge m$ on the copy, where $m=1,2$ respectively, and $g_U=6+m$ works. If $\tau=m$, a vertex of the target is selected and all its $m$ internal predecessors contribute to $\sigma$, so $j_U=0$. If $\tau>m$, the term $5\tau-4j_U/3$ is at least $11(m+1)/3\ge5m$. In both cases the contribution is at least $6(6+m)$, enough for $42$ and $140/3$ respectively.
* On a weight-three cycle of $H_0$ of length $l$, if the local coverage is partial then $E=2(l-1)$, and $\tau=1$ entails $\sigma\ge1$. For $\tau\ge2$, $5\tau-4j_U/3\ge22/3$. Full coverage gives $E=2l$. In all cases the local term is at least $10l-5$. Every cycle vertex is sampled with probability at least $4/9$ by its total indegree bound two in the union. For $l\ge4$, $g_U=8l/9$ suffices since $10l-5+8l/9\ge28l/3$. For $l=3$ at most two vertices can be sampled, as the asymmetric triangle has no kernel. If any is sampled, either it points to $Q^*$ or it belongs to $Q^*$ and its cycle predecessor points to it. Thus $\tau^*\ge1$ on this event. With $m'$ sampled, $E^*+\tau^*\ge(5/2)m'$, so $g_U=10/3$ works and $25+10/3\ge28$.

Summing (13) proves $y\ge L$. The two selections may be entirely different. In particular no independence of the disabled layer, or absence of arcs from $P$ into it, was used. $\square$

## 6. Planar digraphs without four-coloring

**Theorem 5.** Every planar digraph has $\gamma_{\rm KP},\gamma_{\rm cov}\ge5/12$. For sink-free planar digraphs $v_{\rm QK}\le7/12$ and $12q_2\le7n$.

**Reduction.** Assign each vertex two of nine labels, with disjoint label sets on neighbors. A uniformly sampled unordered label pair meets the labels of any fixed vertex with probability $1-\binom72/\binom92=5/12$. All vertices so hit lie in a union of two independent sets, so they are KP by §4. Restrictions of the labeling work for every exit image. Apply the target and membership bridges. This argument uses underlying adjacency even on digons.

The graph input is the [Cranston–Rabern two-fold nine-color theorem](https://arxiv.org/abs/1410.7233). For completeness here is a proof with a three-configuration discharging argument. It uses no Four-Color Theorem.

### 6.1. Reduction of the three configurations

Take a planar counterexample with fewest vertices, then most edges, and embed on the sphere. At most four vertices can be labeled by disjoint pairs, so it has at least five. It is a triangulation. Indeed one can join separate components, and at a cut vertex one can join consecutive neighbors from different components of its deletion. With no cut vertex face boundaries are simple cycles, since a repeated boundary vertex separates the two sectors of the face. On a face of length at least four, two alternating diagonals between four consecutive corners cannot both already be drawn on the opposite side. Add a missing one. There is no separating triangle, since the two smaller labelings can be permuted to agree on its three disjoint pairs. Thus each neighbor ring in cyclic order is chordless. A chord forms a triangle with the center having other neighbors on both sides. Degrees at most three extend greedily, and at degree four delete the center and identify opposite neighbors through the vacated disk. They are nonadjacent, so the lifted labeling uses at most six labels among the four neighbors. Two labels remain available. Thus minimum degree is five.

We forbid the following stars with independent leaves.

* A degree-five center with leaves of degrees $5,\le6$.
* A degree-six center with leaves of degrees $5,\le6$.
* A degree-seven center with leaves of degrees $5,5,\le6$.

Here is the extension rule. Delete the center and the specified leaves. Make the identifications below in the smaller plane graph and suppress parallel edges. Each identified group is independent, and the grouping leaves at most two distinct external neighbor groups at the center and at most three at each leaf. A labeling of the smaller graph therefore leaves lists of at least five labels at the center and at least three per leaf. Trim the lists to these sizes. Some center label occurs in at most one leaf list because there are at most nine leaf incidences. Use it and a different center label outside that one list (arbitrary if none). Each leaf has two labels left and the leaves are independent.

To verify the groupings, write the center ring with $U_i$ the leaves and lower-case letters other rim vertices. A leaf $U$ between $L,R$ has exterior neighbor chain

$$
 L,x_1,\ldots,x_{\deg(U)-3},R
$$

in its own ring away from the center. None of the internal chain vertices is on the center ring by chordlessness. Symbols for internal vertices of different chains may coincide. A group such as $ab$ means joining $a,b$ by a curve in the vacated region and contracting it. The following ring patterns exhaust the possible gaps up to reflection and cyclic shift.

| Center ring | Identifications |
|---|---|
| $a U_1 b c U_2 d$ | $ab$, $cd$ |
| $a U_1 b U_2 c d$ | $abc$ |
| $a U_1 b U_2 c$ | Choose $U_2$ of degree five. Merge $ab$, and merge $c$ with the first internal vertex $y$ of $U_2$ measured from $b$. |
| $a U_1 b U_2 c U_3 d$ | By reflection take $U_3$ of degree five. Merge $abc$, and merge $d$ with the first internal vertex $y$ of $U_3$ measured from $c$. |

For a degree-six leaf also merge its $x_1,x_3$ in the order from the preceding to the following rim vertex, subject to the collision check below. At most one such leaf occurs. Central joins $ab,bc,cd$ use the center disk near the corresponding removed leaf, and the other joins use their respective exterior fans. These curves have disjoint interiors. Each listed rim group is independent by the center ring, and the joins internal to a fan have nonconsecutive ends in that leaf ring. The group count follows because each five-leaf loses one of four external groups and each six-leaf loses two of five.

Only the last two rows require a collision check between $y$ and an endpoint $x_1,x_3$. If the six-leaf immediately precedes the final five-leaf, let $h$ be the rim vertex between them. The vertex $y$ touches $h$, so it cannot equal $x_1$ by chordlessness at the six-leaf. Equality with $x_3$ would make the ring at $h$ close up with just the center, the six-leaf, $y$ and the five-leaf, by the four incident facial triangles. This contradicts minimum degree. The remaining case has center degree seven and $U_1$ of degree six. If $y=x_1$, the four-cycle through the center, $U_1,y,U_3$ separates $x_3$ on the $b$ side from $d$ on the $a$ side, by the orders in the two rings. Thus $d,y,x_3$ may all be identified. If $y=x_3$, instead of merging $x_1,x_3$, put $x_2$ into $abc$. It avoids $a,b$ by the ring at $U_1$, and the same four-cycle separates it on the $a$ side from $c$ on the $b$ side. Join $a,x_2,b$ by a tree through the deleted $U_1$ and join $b,c$ through the center disk. The six-leaf still has at most three external groups. This exhausts the coincidences that could combine groups and proves reducibility.

### 6.2. Discharging

Give a vertex initial charge $\deg-6$. The total is $-12$ by Euler's formula and $3f=2e$ (Euler's identity follows by deleting cycle edges, merging their two faces, until a tree remains). Each five takes $1/4$ from each neighbor of degree at least six. With two five-neighbors they are consecutive and the other three neighbors have degree at least seven by the first exclusion. Take an extra $1/4$ from the middle of those three. There cannot be three five-neighbors by the same exclusion. Thus every five finishes nonnegative.

Every six divides the cost of its transfers equally among its neighbors of degree at least seven, charging them that amount. With two five-neighbors they are consecutive and all four others have degree at least seven. With just one, only the two flanks of that five could be six. Thus each charge is at most $1/8$ and every six breaks even.

A donor of degree $d\ge8$ spends at most $d/4\le d-6$. Indeed each five paid a bonus has both flanks in the donor's ring of degree at least seven, by the two faces incident to their edge. Assign that bonus to its clockwise flank, an unused and distinct slot. At degree seven with no fives the cost is at most $7/8$. With one it is at most $1/4+6/8$ or, with a bonus, $1/2+4/8$.

With at least two fives in a seven-ring, there are at most two runs of consecutive fives, since three runs give three independent five-leaves. A run has length at most two, since the middle of three consecutive fives would have two nonadjacent five-neighbors. A double run has flanks of degree at least seven by the first exclusion applied to its members. Neither member gets a bonus from this donor. A lone double run therefore costs at most $1/2+3/8$. With two runs every six flanks a run, or it and one five in each run would form the third forbidden star. No six flanks a double run or a bonus single. Each run costs at most $1/2$ including its flanking sixes, since an ordinary single costs at most $1/4+2/8$. This proves nonnegative final charge everywhere, a contradiction. $\square$

## 7. Exact obstructions and their scope

### 7.1. Minimality for the single-step test

Specify the test precisely. Use a reference QK and an inclusion-minimal $P$ as in §1, with the mandatory extra predecessor at every heavy vertex. In the **pure B/C family**, $F$ consists of $k$ B copies and $l$ C copies, with no arcs between them, and isolated vertices $Z$ in $D[F]$. No weight-one vertices occur. Test every QK $R_0$ of this $F$ by the full replacement in (3) and by the pruning rules of §1.2, including their final $S$. Demand that no such candidate be smaller and that $y<L$. These conditions test one proof family without presupposing minimum size. Indeed the proof of (6) with $+u'$ needs only these comparisons.

Every copy forces one representative and every isolate is forced. Each singleton on a copy works, since steps $1,2$ modulo five reach the chosen vertex within two from everywhere. Thus $(E,\tau,\sigma)=(6k+6l,k+2l,k+2l)$. The pruned selection still contains the representatives, giving $u'\ge1$. Consequently

$$
 42k+48l+1\le 5y\le45k+50l-5,\qquad 3k+2l\ge6.
$$

With two copies only $k=2$ works and $y=17$. Equation (3) forces $|Z|\ge15$ and $\delta\le2$. If $|P|=1$, then $|A|\le3$ could receive at most 18 arcs, yet every vertex of $F$ must point to $A$ and $|F|\ge21$. Therefore $|P|\ge2$ and $n=2(|P|+24)+y-18\ge51$. Three or more copies have $n\ge2+15k+20l+y>51$ by (1) and the lower bound on $y$. This proves the lower bound **in this family**.

Here is an attaining construction, with a parallel C example. Use the rows

$$
 (s,m,w,h,b)=(3,2,4,3,1),\qquad(5,3,3,5,3).
$$

Take $m$ copies of the corresponding $s$-vertex tournament, listing their $t=ms$ vertices consecutively from index zero. Attach $w$ distinct vertices of $X$ with sole exit to each target. Take $P=\{p,p_0,\ldots,p_{b-1}\}$, $A=\{a_0,\ldots,a_{h-1},c_0,\ldots,c_{b-1}\}$ and five private vertices of $Z$ per $a_j$. The remaining arcs are exactly

* $p$ to every target, and target $i$ to $c_{\lfloor i/6\rfloor}$,
* $c_i\to p_i\to a_i$ for $i<b$,
* every $a_j\to p$, its five private $Z$ vertices to $a_j$, and $a_{j-1}\to a_j$ for $b\le j<h$.

For a digon version replace the last chain arc by $p\to a_{h-1}$. Both versions are sink-free, of maximum indegree six. Each target uses $w+1$ external slots and $(s-1)/2$ internal ones, each $a_j$ has six predecessors and all other indegrees are at most six. The set $P\cup X$ is a QK, with the stated private predecessors and $2|Q|=n+1$. In every trial exactly $p$ is removed from $P$. The disabled vertices are exactly the $a_j$, each with one predecessor outside $F$, so none can enter the restricted $S$. Their private $Z$ vertices require themselves as endpoints in $F$. Hence no pruning is possible. The new size ties since $E+\tau+1=5h=|Z|$. This also saturates the dynamic inequality with $u'=1$ and the other extra charges zero. Averaging over representatives cannot help this test.

The two orders are 51 and 97. The QK $\{p\}\cup\{c_i:i<b\}$ is independent. All $a_j$ and all targets reach it directly, while $Z$, $X$ and the $p_i$ reach it through these vertices. It is minimum because the forward closed two-balls of one assigned $X$ vertex at each of indices $0,6,\ldots,6(b-1)$ and of one $Z$ vertex are pairwise disjoint. The chosen indices are in distinct copies, and the $Z$ ball contains no target or $c_i$. Every QK must intersect every one of these balls. Thus the exact minima are 2 and 4, respectively.

### 7.2. Two baseline cautions

In the [Carbon verifier](../carbon3_esqk_indegree6_and_obligations/verify_carbon3.py), the actual 47-vertex constructor sends $P$ to $Z$ and part of $A$, with **no** $P\to T$ arcs. The three target indegrees are five, as is the maximum. Its size-16 construction gives an upper bound. The exact finite search returns the smaller QK $\{7,25,28,30,33,36,43\}$, checked against that constructor's arcs in §8. This explains why a separate saturated construction matters.

At the purely local level even the claim that a nonmaximal representative on $QR_7$ plus one extra vertex is the only issue would need proof. Our arguments never infer an exhaustive obstruction list from a short sample. For example a single B has score $42<45$, a single C has $48<50$, yet integrality and the forced $u'$ already rule out either one alone in §7.1.

## 8. Finite certificates and stress tests

These results concern finite inputs. No enumeration is used to extrapolate to arbitrary graphs.

### Two small LP certificates by hand

For $H_7^{\rm tb}$ the outgoing lists in order from zero are

$$
 (45,\ 025,\ 05,\ 0126,\ 1236,\ 346,\ 1),
$$

where digits denote individual neighbors. The five lists

$$
 (1,2,0,5),\quad (4,3,6,1,2),\quad (3,6,1,2,0),\quad
 (0,5,4,6),\quad (5,4,3,6)
$$

are topological orders on their vertex sets, verified by the displayed adjacencies. Uniform sampling covers each vertex at least three times out of five. Conversely use uniform dual weight on $\{0,1,3,4,5\}$. Its four-subsets in lexicographic order contain respectively the directed triangles $(0,4,1),(0,5,3),(0,4,1),(0,4,3),(1,5,3)$. A KP set can take at most three of the five, proving **$\gamma_{\rm KP}=3/5$**.

In $QR_7$ the arcs have differences $1,2,4$ modulo seven. Each outgoing triple is cyclic by translation. In a tournament a shortest directed cycle, if one exists, has length three by the chord between its first and third vertices. Thus a KP tournament is acyclic, since a cyclic triangle has no kernel. A transitive four-set would have a first vertex with transitive outgoing triple. So uniform dual weight gives at most $3/7$ and uniform transitive triples give equality by §4.

**An auxiliary estimate that failed.** The second rule alone need not retain a vertex of indegree one with probability $7/10$. On $2\to0\to1$ with colors equal to vertex indices, vertex 1 loses exactly when its color is last among the three. All are candidates, and $t_0<t_1$ exactly then. Its survival count is $480/720$. In (11) at $s=2$ the bounds for $h=1,2,3$ are $1/3,1/3,3/10$. The corrected second-rule floor is $2/3$, and the mixed floor used in §§4–5 is $28/45$.

### Reproduction

Run from the repository root.

~~~bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/es/astra129_es_qk_delta6_and_planar_strike/verify_astra129.py
~~~

The [verifier](verify_astra129.py) passed the AST and runtime audit with exit code zero, no warnings and no bytecode cache. It uses integer sets and rational arithmetic. For a family of row sets $S$ it maximizes $\sum_i y_i$ subject to $y\ge0,\ \sum_{i\in S}y_i\le1$. Its Bland-rule dictionary extracts normalized vertex prices and set probabilities. The code checks nonnegativity, both totals, the largest set price and the least vertex coverage against the same rational value. These last two equalities certify optimality directly by averaging, independently of the simplex implementation. For KP, every independent $K$ marks exactly the induced sets $K\subseteq U\subseteq B(K)$ on which it is a kernel. Requiring every one-vertex deletion to have already passed gives hereditary KP by induction. Nonmaximal rows may be dropped by nonnegativity. For membership the rows are complements of QKs, so the game value is $1-v_{\rm QK}$.

The cardinality search branches on a vertex whose forward closed two-ball has fewest available choices. A feasible independent hitting set must contain one of these choices. Each branch takes the first present choice in a fixed order and excludes earlier choices and all its neighbors. Pairwise disjoint remaining choice sets give a valid lower bound. Thus a returned optimum includes an explicit checked QK and an exhaustive exclusion of smaller sizes. On small inputs it is cross-checked against enumeration.

| Suite | Observed result |
|---|---|
| Weighted heavy comparison | 837 maximal-QK traces, including $QR_7,G_8$, B, C and 320 seeded mixed realizations at degrees six and seven. A further 1,979 traces test the asymmetric-only prices after inserting bidirected cliques. The local inequalities, injection, order probabilities and pricing are checked separately. |
| Minimum-QK accounting | 9,196 traces over 2,616 graphs. All 2,429 nonempty sink-free labeled inputs through order four, 180 seeded graphs of orders 5–9, three dense digon cases and four genuine minimum-QK heavy examples of weights 2–5. All minimal in-covers and assigned exits for minimum QKs are traversed on these inputs. The program constructs the protected replacement and tests (7) against every QK. |
| Armor | The 47-vertex input has $q_2=7$. The 51- and 97-vertex inputs give $2,4$ in both the oriented and digon versions. All $3^2$ and $5^3$ local representative choices per version tie the reference size. |
| Coupled copies | 24 mixed B/C realizations, half with digons, 52 local traces hitting the fixed targets. The full constructed graphs are searched separately. The large assigned reference sets in the synthetic families need not be minimum. |
| KP games | $H_7^{\rm tb}=3/5$, $QR_7=3/7$, $G_8=10/19$ for KP coverage. Of 401 suite entries 237 contain digons, with minimum $3/7$. Families include circulants, the depth-two hub, linked Paley copies and seeded indegree-three inputs. The two color rules are checked over all 720 orders on 46 of these entries, plus the explicit path and $H_7^{\rm tb}$. |
| Planar | 105 sink-free labeled triangulation instances through order 12, with oriented, mixed and fully bidirected versions of stacked triangulations, the octahedron and icosahedron. Maximum membership $1/2$, minimum closed coverage $2/3$, minimum KP $4/7$. All 863 admissible degree-seven ring words over degrees $5,6,7^+$ pass the transfer budget. |

For the genuine heavy examples let $t=w+1$. Take $0,\ldots,t-1$ pointing only to $t$, let $t\to t+1$, let $a=t+1,\ldots,2t$ point to $0$, and $a+t$ point to $a$. The first $t$ vertices form a QK with $P=\{0\}$. If $0$ is chosen, $t$ is excluded, and no other initial vertex can reach the selection through $t$ unless $t+1$ is selected, which independence with $0$ forbids. If $0$ is absent each last-layer vertex needs itself or its own $a$. Thus the displayed QK is minimum.

All $2^{15}$ orientations of labeled $K_6$ were filtered by indegree, with identical maximal-KP row families sharing their LP solution.

| Exact $\gamma_{\rm KP}$ | $1/2$ | $5/9$ | $4/7$ | $3/5$ | $2/3$ |
|---|---|---|---|---|---|
| Count | 240 | 1,440 | 960 | 2,304 | 240 |

The total is 5,184. The program prints the positive primal and dual certificates for the three named small graphs. Neither the planar sample nor the indegree-three LP sample establishes the corresponding stronger universal conjecture.

## 9. Lean 4.35.0 implementation blueprint

The following is a dependency order. Existing module names are relative to `DATG.Core` and `DATG.Targets.ES`. Italic names are proposed goals. All ES-specific statements stay in the latter namespace.

1. **Representations and base data.** Work with $V$ finite, classical decidable equality and `HoleRotation.Digraph V`. In [HoleRotation](../../../../DATG/Core/HoleRotation.lean) use `Digraph.inDegOn`, `Digraph.inNbrsSet`, `Digraph.IsAcyclic`, `Digraph.IsKernelPerfect`, `Digraph.IsQuasiKernelOn` and `Digraph.IsQuasiKernel`. Fix time 2. Use [IndegreeFive](../../../../DATG/Targets/ES/IndegreeFive.lean) `IndegreeFive.exists_min_qk` and `IndegreeFive.exists_minimal_inCover`. Define a target-local record retaining $P$, its private injection, $I(P)=A$, $X$, the exit map, the partition identity (1) and both bounds (2). In particular [ObligationPruning](../../../../DATG/Targets/ES/ObligationPruning.lean) `ObligationPruning.dynamic_obligation_min_qk_pruning` exports (1), (2) and the final inequality but does not export the private injection or the equality $I(P)=A$. For §§1.1 and 1.3 start from the in-cover lemma itself. For §3 alone the exported existential is sufficient.
2. **Protection and trimming.** First prove *protected_image_bound*, returning $J,W$ with disjointness, $j\le\tau-\sigma$, (3) and (4). Choose witnesses in finite subtypes, use images and `Finset.card_image_le`, splitting one- and two-step paths before choosing the endpoints for $Z\setminus R_0$. Instantiate `ObligationPruning.two_layer_rs_exchange` with the protected union, empty $S$ and `X \ D.iterClosedIn 2 R`. Count the asymmetric fibers into good disabled vertices to get *asym_pricing* (5). For (6) project the final conjunction of `ObligationPruning.dynamic_obligation_pruning_from_decomp` or the minimum version, discarding nonnegative terms. Prove *global_trim* (7) by minimizing the retained eligible subset in a powerset, with equality of predecessor sets as the filter. Inject its private predecessors and those for retained $P$ separately into disjoint subsets of $A$.
3. **Asymmetric closure.** [AsymmetricIndegreeEight](../../../../DATG/Targets/ES/AsymmetricIndegreeEight.lean) exposes `AsymmetricIndegreeEight.asymCov`, `inDegCov`, `covToHR_inDeg_eq`, `covToHR_asym_eq`, `covToHR_closedInOn_eq` and `covToHR_isQuasiKernelOn_iff` in that namespace. Build *heavy_target_on_subset* for an arbitrary $H_0$, using `IndegreeFive.two_color_hole_rotation_loops` (delegating to `HoleRotation.two_color_hole_rotation_loops`) on the contracted root graph. Return the orbit partition and (8) for **every** independent direct cover, before specializing to a QK. The local helper named `heavy_two_color_target` in ObligationPruning is private. Its proof can guide extraction into a public parameterized lemma. `IndegreeFive.target_lemma_on_asym_acyclic` supplies the hit in $F$. Close *asym_five_q2_half* by (5) at five and natural arithmetic. `ObligationPruning.deltaIn_le_six_asym_le_five_q2_le_half_uncond` is a regression specialization, with an additional total-degree hypothesis.
4. **Weighted exchange.** Define *maximum_weight_target_exchange* with a positive weight function, a maximum asymmetric DAG $K$ and an independent direct cover maximal in $F$. Select maxima by `Finset.exists_max_image`, first on filtered heavy subsets and then on independent supersets of the hit. Use `HoleRotation.Digraph.isAcyclic_insert_of_no_in` and `isAcyclic_of_isIndep` for the source and two-for-one swaps, and prove a no-back-arc union lemma for (9). Return `Set.InjOn` for the parent map in (10). Independently prove *order_dag_expectation* on the subtype of $M$ by counting earliest elements of each closed neighborhood using permutation symmetry and inclusion-exclusion. The cancellation is `HoleRotation.Digraph.sum_outDegOn_eq_sum_inDegOn`. Use rational prices, clear positive denominators, prove the forward-difference sign once, and split only the bounded $(d,w,i)$ parameters. Finish *delta_six_q2_ten_nineteenths* and *delta_seven_q2_nine_sixteenths* from (1), (6), (9), (10). For the asymmetric-only outputs change the pricing denominator to $k$ and use (5) from step 2. This route has no LP or six-color dependency.
5. **Fractional cover.** In [BrooksAndPlanar](../../../../DATG/Targets/ES/BrooksAndPlanar.lean) use `BrooksAndPlanar.HasKPCoverProbFn`, `hasKPCoverProbFn_mono`, `hasKPCoverProbFn_of_outClosed`, `exists_proper_coloring_of_degen`, `regular_odd_tournament_kp_cover` and `IndegreeFive.brooks_regular_coloring`. Follow the component induction in `BrooksAndPlanar.brooks_even_color_pairing_kp_bound`. Define *paletteThresholdSet* using `Equiv.Perm (Fin 6)` and threshold in $\{0,\ldots,6\}$ with 6 the sentinel. Prove block KP via `HoleRotation.Digraph.isKernelPerfect_of_bipartite` and `isKernelPerfect_union_of_no_arcs_into`. For the other law use `BrooksAndPlanar.tbEvenSet` at $r=3$. Reprove its joint rescue count before averaging, since `hasKPCoverProbFn_of_even_coloring` alone forgets the extra orders. Use uniform relative-order counts on the union of the two palettes for (11). Export *three_in_palette_cover* with marginal function $(1,28/45,4/9,7/18)$ indexed by internal degree.
6. **Mixed targets.** Prove *priced_disabled_union* using the assignment fibers of step 2, the cover from step 5 on $A_3\cup H_0$, and `ObligationPruning.target_lemma_on_kp` on the whole universe. In [Coverage](../../../../DATG/Core/Coverage.lean) the underlying declarations are `Coverage.Digraph.target_lemma`, `isKP_of_asym_isAcyclicSet`, `isKP_of_bipartite` and `complementary_kernel_lift`. Use the target lemma's exterior avoidance clause for (12). The complementary lift can extend an independent set after solving its residual, but does not promise preservation of every initial member. Keep the fixed and random selections distinct. Sum step 2's global inequality over the law, use `Finset.sum_comm`, split the endpoint image by witness part and prove (13) after multiplication by 3.
7. **Planar input.** In [PlanarDuality](../../../../DATG/Core/PlanarDuality.lean) start from `PlanarDuality.CombMap.IsPlanarMap`, `CombMap.euler_formula_connected`, `CombMap.euler_discharging_six` and `CombMap.simple_planar_edge_bound`. Model the desired labeling by a function into two-element finsets of `Fin 9` with disjointness across adjacent vertices. First prove the distribution theorem conditional on such a labeling, summing over `Finset.univ.powersetCard 2`. The unconditional map proof still needs triangulation completion, clique gluing, ring and disk surgery, separation for the four-cycle collision and the three star reductions of §6. Prove the ring budget with cyclic indices and charges scaled by 24. The interface of `BrooksAndPlanar.planar_digons_es_qk_three_fifths` supplies the map-to-graph pattern only. Its five-color input does not supply a two-fold labeling.
8. **Outputs and checks.** Use `BrooksAndPlanar.kp_cover_exit_vQK_dist` to obtain `BrooksAndPlanar.HasQKLoadLe`, then `dpcg_vQK_le_of_hr_probDist` and `q2_le_of_hr_probDist` in the same namespace. The relevant [DPCG](../../../../DATG/Core/DPCG.lean) declarations are `DPCG.SimpleDigraph`, `DPCG.QKSet`, `DPCG.qkMemMatrix`, `DPCG.vQK`, `DPCG.vonNeumann_minimax`. The [Bridges](../../../../DATG/Core/Bridges.lean) conversions include `Bridges.hrToCov`, `covToHR`, `covToDPCG`, `hrToDPCG` and `hrToCov_isQuasiKernel_iff`. For arbitrary nonnegative weights apply [BoundedTreewidth](../../../../DATG/Targets/ES/BoundedTreewidth.lean) `BoundedTreewidth.weighted_qk_of_membership_dist`. `BoundedTreewidth.partialThreeTree_es_qk_full` illustrates the separate coverage, membership, size and weighted exports. For later formalization, check one module at a time on the pinned toolchain, no warnings or proof placeholders, with printed axiom sets contained in $\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}$.

**Sovereign Core candidates.** The order-based weighted induced DAG bound, abstract permutation-counting lemmas and two-fold planar labeling are reusable at graph level. Only promote genuinely general statements with no target imports, conjecture names or study labels, following the [repository separation rule](../../../ROADMAP.md). The heavy decomposition, disabled sets, price parameters, barrier calculations and ES exports stay target-local. Existing general results such as rotation and the target lemma need no duplication.

