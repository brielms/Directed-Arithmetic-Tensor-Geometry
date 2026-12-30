# Directed Arithmetic Tensor Geometry · Closing the gap between two selections

**[Full Closure]** Every finite loopless sink-free digraph with maximum indegree at most six, counting incoming arcs of digons, has an independent absorbing set at distance at most two of size at most half the order. Section 1 gives a paper proof. Even a locally bad maximum acyclic set works. There is no ordering hypothesis, twin classification or assumption on the mix of weights.

**[Structural Dissolution]** Section 2 gives an attachment-independent distribution for each weighting of a tournament, an exact substitution rule and examples requiring unbounded support. The full weighted oriented split conclusion already follows from the December 2026 preprint of Chang, Feng and Zhao. I use that input explicitly.

**[New Core Engine]** The reusable statements are asymmetric acyclic exchange, path compression with exceptional roots, and substitution for weighted rectangles. Section 3 also treats a short-cycle regime allowing unbounded parallel paths. Section 4 audits the 55 engines and records the limits of the conclusions. No new Lean checking or publication priority is claimed.

## 1. [Full Closure] Half the order at indegree six

A single maximum DAG can be a bad local choice. The missing datum is how many of its vertices a *second* selection has to cover if that selection takes the vertices the first missed. I first give the general exchange facts, then the exact accounting. All digraphs here are finite and loopless. An asymmetric arc is one whose reverse is absent. Write $G^a$ for just these arcs.

### 1.1 [New Core Engine] Two exchange lemmas

**Parent deletion.** Let $K$ be a maximum-cardinality set inducing a DAG in an oriented relation. Write $P_K(U)$ for the vertices of $K$ sending an arc to $U$. For a DAG $U$ outside $K$,
$$
 |P_K(U)|\ge |U|.
$$
Indeed $(K\setminus P_K(U))\cup U$ is acyclic, since no arc enters $U$ from the retained part. Two vertices outside $K$ with a unique parent each therefore have distinct parents. If ties in $K$ maximize membership in a class, the unique parent of a class member must itself belong to the class, by exchanging that pair. The conclusion holds for the asymmetric relation of any digraph. It uses neither submodularity of acyclic rank nor matroid augmentation.

**Path compression.** In an oriented relation on roots $B$ and a DAG $D$, assume every vertex in $D$ has indegree at most one in $B\cup D$. Put an arc $u\to v$ on the roots for every positive-length path with internal vertices in $D$, including closed returns. Keep loops and both directions of new digons. Every root has compressed indegree at most its original indegree, since each last incoming arc traces back to at most one root. Any DAG of roots lifts with all of $D$ by cutting a hypothetical cycle at its roots.

Suppose root indegrees are at most two. Call a root exceptional if it starts a path of length at least two to a root with every internal vertex in $D$. Discard loop roots. There is a lifted DAG of size at least
$$
 |D|+\tfrac49\,\#\text{ordinary}+\tfrac19\,\#\text{exceptional nonloop}. \tag{1}
$$
Indeed a loopless digraph of indegree at most $d$ has a partition into $d+1$ DAGs by coloring in any order and avoiding colors on already colored predecessors. The last vertex of a monochromatic cycle would violate the rule. Use a largest of three parts on all nonloop roots with coefficient $1/3$. On ordinary roots the compression is still oriented, so use a largest of **two** DAGs with coefficient $2/3$. This last input is [Core.HoleRotation.two_color_hole_rotation_loops](../../../DATG/Core/HoleRotation.lean) with both graphs the same and no loops. Take the better bound. For indegree three we only need the elementary quarter bound on nonloop roots.

### 1.2 The two comparisons and the cost of an external hit

Here is the reduction from [Astra 129, Sections 1–2](../../targets/es/astra129_es_qk_delta6_and_planar_strike/report.md), with the costs needed below. Write $I(S)$ for vertices sending an arc to $S$, $B(S)=S\cup I(S)$. A quasi-kernel (QK) is independent in both directions and satisfies $B^2(Q)=V$. A kernel is independent with $B(Q)=V$. A kernel-perfect (KP) set has a kernel on every induced subset.

An asymmetric DAG is KP. Choose a sink of the asymmetric relation and delete it and its predecessors, which include every outgoing neighbor. Recurse. Two disjoint KP sets with no arcs from the first into the second have KP union. On each restriction take a kernel in the first and then a kernel in the second after deleting predecessors of the first selection. For any KP target $K$ one can find a QK directly covering it, meaning $K\subseteq B(Q)$. Take a QK outside $B(K)$, then a kernel on the vertices of $K$ having no arc to that selection. The union is independent and directly covers $K$, hence covers $I(K)$ within two. This also proves QK existence by singleton induction. Enlarging a QK to a maximal independent set preserves direct coverage.

Fix a minimum QK $Q$. Put $A=I(Q)$, $F=V\setminus B(Q)$. Take inclusion-minimal $P\subseteq Q$ with $I(P)=A$, and put $X_0=Q\setminus P$. Distinct private predecessors of $P$ give $\delta=|A|-|P|\ge0$. Every vertex of $F$ points to $A$ and none points to $Q$. Every exit of an $x\in X_0$ lies in $F$, since an exit to $A$ would let us delete $x$ while retaining absorption through $P$. Assign one exit to each such $x$ using sink-freeness. Write $w(v)$ for the number assigned to $v\in F$,
$$
 T=\{w>0\},\quad Z=F\setminus T,\quad H=\{w\ge2\},\quad
 \ell_v=w(v)-1\ (v\in T),\quad L=\ell(T),\quad y=|Z|+\delta .
$$
Here $\ell(S)$ denotes summation. Counting gives $n-2|Q|=y-L$. Every $v\in H$ receives an arc from $P$. Otherwise insert $v$ and delete all its predecessors in $Q$, saving at least one vertex while preserving $P$. Consequently
$$
 d^-_{V\setminus Q}(v)\le 5-w(v)\qquad(v\in H). \tag{2}
$$
This counts *all* incoming arcs outside $Q$, including digons and arcs from $A$ or $Z$.

For a QK $R_0$ of $F$ let $E=\ell(T\cap B(R_0))$, $\tau=|T\cap I(R_0)|$, $\sigma=|T\cap I(R_0\cap T)|$. Subscripts restrict the vertices **counted**. Call $a\in A$ disabled if it has no exit to $P\setminus I(R_0)$, bad if disabled and pointing to $R_0$, good if disabled and not pointing there. Write $h,b$ for the disabled and bad counts, $z=|Z\setminus R_0|$. Choose one successor in $R_0$ for each of the $\tau-\sigma$ vertices with only zero-weight selected successors. Write $J$ for their image, $j=|J|$. Put
$$
 W=((R_0\cap Z)\setminus J)\cap I(\text{good vertices}).
$$
Then
$$
 E+\tau+h+z\le y,\qquad E+\tau\le j+z+b+|W|. \tag{3}
$$

Indeed for $R\subseteq R_0$ retain $P\setminus I(R)$ and $X_0\setminus B^2(R)$ and insert $R$. This is independent, and every vertex of $A$ reaches a retained $p$ or a deleted $p$ pointing to $R$. If $R$ contains $R_0\cap T$ and directly covers the same positives, at least $E+\tau+|R_0\cap T|$ members of $X_0$ disappear. For $R=R_0$ use $h\le\delta+|P\cap I(R_0)|$ by private predecessors and compare sizes. For the second comparison protect $R_0\cap T,J,W$, one endpoint of a shortest path of length at most two in $F$ for each $Z\setminus R_0$ and one selected successor for each bad vertex. Every missed positive still has its two-step route, since its intermediate is directly covered if positive, and for a zero intermediate with an arc to $R_0$ the protected shortest route has length one. An unprotected selected zero points to $A$ and hence reaches a retained $p$ or a protected bad endpoint within two. Use just the protected set and compare sizes again.

For any global QK $Q^*$ define $E^*,\tau^*$ by direct coverage and open predecessors of $Q^*$ on $T$. Then
$$
 y\ge E^*+\tau^*+|Z\setminus Q^*|. \tag{4}
$$
Among $X_0\cap Q^*$ with directly covered assigned exit, trim to a minimal subset preserving $I(Q^*)$, fixing all other selections. Deleted vertices still reach the selection via their exits since $F$ has no arcs to $X_0$. Every retained eligible vertex has a private predecessor in $A$. These are disjoint from $A\cap Q^*$ and the original private predecessors for $P\cap Q^*$, also disjoint from $A\cap Q^*$. Those three counts cost at most $|A|$. The other $X_0$ vertices cost at most $|X_0|-\sum_{T\cap B(Q^*)}w(v)$. Add the selected vertices of $T,Z$ and compare with $|P|+|X_0|$ to get (4).


### 1.3 Local optimizer and global target

Call weight at least three high. Repeatedly peel a directed cycle of the asymmetric relation made of high vertices each of asymmetric indegree at most one in the **current mixed heavy set**. Denote the remainder by $N$. Each cycle receives no asymmetric arc from later parts. On each take all but one vertex, omitting a three if possible. Weight five cannot occur on a cycle. In a cycle of weight-four vertices each vertex uses up its entire incoming allowance outside $Q$. Below, “pure four” refers to the weight, with arbitrary cycle length.

In $N$ choose an asymmetric DAG $K$ maximizing lexicographically
$$
 (|K|,\ \#\text{high in }K,\ \#\text{high in }K\text{ of asymmetric indegree at most one in }N).
$$
Every vertex of the last priority class belongs to $K$. The class induces a DAG by termination. Adding a missing member would create a cycle. Trace its unique predecessor backwards through this class. Every new cycle must follow this chain to the same first vertex outside the class. Deleting that vertex improves a tie-break. Combine $K$ with the peeled targets, an asymmetric DAG by the order of peeling. Hit it in $F$ and enlarge to a maximal independent QK $R_0$.

Partition $N$ as follows, with lowercase letters for sizes.
$$
 R=N\cap R_0,\quad I=N\cap I(R),\quad
 D=(N\cap I(R_0))\setminus I,\quad M=N\setminus B(R_0).
$$
In this display and below $I$ alone denotes a set, $I(\cdot)$ the operator. Let $e=|D|$. Then $K\subseteq R\cup I\cup D$. Each miss has an asymmetric incoming arc from $R_0$ by maximal independence, and one from $K$ by maximal acyclicity. Only weights two and three can be missed. Every missed three has exactly two asymmetric predecessors in $N$ by the tie-break and (2), and **no other predecessor outside $Q$**. In particular one of its two predecessors is in $R$.

Write $M_t=\{v\in M:w(v)=t\}$, $m_t=|M_t|$, and $j(v)=d^-_{G^a[M]}(v)$. This is at most two on $M_2$ and one on $M_3$. Put $Y=M_2\cap I(M_3)$ and $X=M_2\setminus Y$. All arcs into $M_3$ from $M$ are asymmetric. The cycles in $M_3$ are vertex-disjoint by the indegree bound. Write $C$ for their union, $c$ for their number and $g=|C|$. Remove one break per cycle to give $M_3^0$.

Assign each member of $W$ to one good successor, with loads $f_a$. Use the following two parts for a global KP target.

* Fix $R_0\cap H$ and $M_3^0$. They induce an asymmetric DAG since no miss points to $R_0$. Include also all but one vertex of each pure four cycle, omitting an unselected vertex. These cycles have no other incoming arcs outside $Q$, and the added pieces are acyclic.
* Sample jointly from the good vertices with $f_a\ge3$, from $X$, and from the **mixed or pure-three** peeled vertices outside $R_0$ that do not point to $R_0\cap H$. Call this universe $B_s$. It has no arc into the fixed part. For $M_3^0$ this follows from saturation in $N$ and the definition of $X$. For pure four cycles use their incoming allowance.

A good vertex in $B_s$ has internal indegree at most $6-f_a$, a sampled candidate in $X$ at most two by its $R_0$ predecessor, and a peeled candidate at most two by (2). Use the established KP distribution [`inDegOn_le_three_kp_cover_rescued_3_4`](../../../DATG/Targets/ES/RescuedSixColorAndGlobalSix.lean) on this one induced universe. Its inclusion floors at internal indegrees zero through three are
$$
 \kappa=(1,2/3,52/105,8/21).
$$
Write $X'$ for the sampled part of $X$, $p_x=\Pr(x\in X')$. The union with the fixed target is KP by the one-way union lemma. Hit it globally by $Q^*$, separately for each outcome. No independence between hits is used.

### 1.4 Combining the prices without spending the same vertex twice

Let $\epsilon=2/105,\ \gamma=2+\epsilon,\ a=1+\gamma=317/105$. For $f=3,\dots,6$ one has $f\kappa(6-f)\ge f-\gamma$ and the right side is nonpositive for smaller $f$. Use the **specific** target construction of Section 1.2. For target $K^*$ it avoids $I(K^*)\setminus K^*$, even if a target vertex is only covered and not selected. Every member of $W$ lies outside the target. Thus a sampled good vertex excludes all its assigned members of $W$, giving expected exclusions at least $|W|-\gamma(h-b)$.


For each distinct endpoint in $J$ choose one of its positive witnesses. The witnesses are distinct. If a witness lies in $N$, it belongs to $D$ since it points to no selected positive. Reserve one unit for this endpoint in (4), either from $|Z\setminus Q^*|$ if excluded, or from the witness's $E_D^*$ if selected. These units avoid $W$ and use none of $\tau^*$. Write $G_N$ for the remaining $E_N^*+\tau_N^*$ after any such deductions. In every other part $U$ the number of charged endpoints is at most $\tau_U-\sigma_U$.

Multiply the first inequality in (3) by $\gamma$, add expected (4), then use $|W|\ge E+\tau-j-z-b$. Dropping $(\gamma-1)(z+b)\ge0$ and the nonnegative weight-one contribution gives
$$
 ay\ \ge\ a(E_N+\tau_N)+\mathbb E G_N+
 \sum_{\text{peeled }U}\big[aE_U+\gamma\tau_U+\sigma_U+\mathbb E(E_U^*+\tau_U^*)\big]. \tag{5}
$$

**Peeled cycles pay $a\ell(U)$.** At most one vertex is missed, and only the omitted vertex can be missed. If there is a miss, $\tau_U\ge1$. When $\tau_U=1$ the cycle is a triangle with one selected vertex and $\sigma_U=1$. Indeed there are $|U|-2$ independent selected vertices, and the successor of the miss cannot be selected, ruling out alternating selection on four vertices.

On a pure four cycle the global target gives at least $3(|U|-1)+1\ge7$ since two consecutive targets cannot both be selected. The outstanding cost is at most $3a-a=2a$ by the preceding observation and $2\gamma\ge a$. Otherwise a miss costs $2a$. For $\tau_U=1$ the selected vertex is fixed globally, giving score at least three, either from its own open hit or from covering its cycle predecessor as well. The miss is sampleable. If sampled, two triangle targets give at least five. Thus the expected score is at least $3+2(52/105)>a$, as needed. For $\tau_U=2$ the outstanding cost is $2-\sigma_U$. At most $\sigma_U$ vertices are neither fixed nor sampleable, and every available vertex gives expected score at least $2(52/105)$. This suffices even on a triangle. Larger $\tau_U$ suffice directly.

### 1.5 [New Core Engine] A second hit forces new predecessors

Every missed vertex with a unique asymmetric $K$-parent in $R$ has a different such parent by Section 1.1. A high child forces a high parent by the tie-break. Each vertex of $C$ has this property, since its two incoming slots are used by its cycle predecessor and a member of $R$, and some parent must be in $K$. Let $P_C$ be these $g$ parents, $S=P_C\cap Q^*$ and $s=|S|$. Set $U=M_3^0\cup X'$. We claim pointwise
$$
 G_N\ge \ell(R)+3(m_3-c)+2|X'|+c/2. \tag{6}
$$

The fixed and sampled targets already give $\ell(R)+2(m_3-c)+|X'|$ in $E^*$. Insert $U\cap Q^*$ into $K$ by parent deletion. Each deleted parent counts in $\tau_N^*$, as does each unselected member of $U$, disjointly. Hence $\tau_N^*\ge |U|$.

For a second comparison put $T'=(U\setminus C)\cap Q^*$. Insert $T'$ and **all** nonbreak vertices of $C$ into $K$, deleting $P_C$ and the other parents of $T'$. The inserted set is acyclic since $X$ sends no arc to $M_3$ and $M_3^0$ is acyclic. Thus
$$
 |P_K(T')\setminus P_C|\ge |T'|-c .
$$
The $g-s$ unselected parents in $P_C$ also count in $\tau_N^*$ because $R$ is fixed. Each cycle of length $t$ has at most $t-2$ selected vertices by independence. Adding the unselected members of $U$ gives $\tau_N^*\ge |U|+c-s$.

Finally delete $P_K(S)$ from $K$ and add the cycle children of $S$, dropping one per completed cycle. This retains $S$ by independence, makes it a set of sources in the asymmetric relation (no miss points to $R$), and all arcs from the retained $K$ into the added children come from $S$. The remaining children induce a DAG. Maximal size gives $|P_K(S)|\ge s-\lfloor s/3\rfloor\ge s/2$. These vertices lie in $I$ and point to $Q^*$, hence earn at least $s/2$ in **additional** $E^*$, disjoint from the targets and from the reservations in $D$. Since $\max(0,c-s)+s/2\ge c/2$, this proves (6).

### 1.6 Two compressions of the same remainder

After (5) and (6) it suffices to show
$$
 P_0:=\ell(R)+2\sum_{x\in X}p_x+\tfrac12c-3c+
 a(i+e-m_2-m_3)\ \ge\ \epsilon m_3 . \tag{7}
$$
Indeed the uncovered local mass is $m_2+2m_3$, $\tau_N=i+e$ and $a-3=\epsilon$.

**Strong bound $D_s$ for $i+e$.** Any asymmetric DAG in $M$ adjoins to $R$ because no miss points to $R$. Compare its size plus $r$ with $|K|\le r+i+e$. Take $B=\{v\in M:j(v)=2\}\subseteq M_2$ as roots and call $M\setminus B$ low. Remove one vertex of each low cycle and use (1) on the remaining low vertices and $B$, always in the asymmetric relation. Call the right side $D_s$. Distinct roots have disjoint internal vertices on their compressed paths by the unique backwards chain. Such a path cannot enter a low cycle even before breaks, since each cycle vertex already has its one low-relation incoming arc. A loop has at least two internal vertices since the original relation was oriented.

**Weak bound $D_w$.** Adjoin to $R$ instead the DAG $M_3^0$ and compress through it onto $D$. Every internal vertex has indegree at most one in this union without $R$, since a predecessor in $R$ uses one slot. Root indegree is at most three. No vertex of $D$ points to $R$. For $\lambda$ loop roots the quarter bound gives
$$
 i+e\ge D_w=m_3-c+(e-\lambda)/4,\qquad \lambda\le r .
$$
Indeed the second internal vertex of each loop has one predecessor in $M_3$ and the other in $R$, necessarily its unique $K$-parent. Distinct loop roots give distinct such vertices and hence distinct parents.

### 1.7 Exact accounting for every mixture

We prove that substituting $D_s$ for $i+e$ in $P_0$ leaves at least
$$
 \tfrac8{105}m_2+r/12. \tag{8}
$$
Write $b_0=8/105$. Reserve $1/12$ at each vertex of $R$ and $b_0$ for each weight-two miss. The following vertices have a unique asymmetric $K$-parent in $R$.

* Every root uses two incoming slots in $M$ and one from $R_0$.
* Every missed three with $j(v)=1$ uses one in $M$ and one from $R_0$.
* An $x\in X$ with $j(x)=1$ and indegree two in $B_s$ uses two slots outside $K$ and a third from $R_0$, which is outside $B_s$.

In each case (2) leaves only the $R_0$ predecessor for the required $K$-parent. The parents are jointly distinct. Pay $11/12$ per such child, or $23/12$ for a high child, from its parent. Each $y\in Y$ chooses a missed three it points to, using its on-cycle successor whenever that successor on a low cycle is high. Such children are distinct since $j\le1$ there. Transfer $4/3$ from each chosen child's $23/12$ to $y$. A high child with $j=1$ retains at least $7/12$, and retains $23/12$ if preceded by a high vertex. Every low two with $j=1$ has at least $4/3$ before its reserve, by transfer or by $2p_x$ (plus its parent payment if the sampling indegree is two).

Here is the complete cost check. Low vertices kept in $D_s$ have their $a$ cost canceled exactly. Only cycle breaks and roots need funding.

* Each low cycle costs $a$. A pure high cycle also owes $5/2$ from (7), paid by $3(23/12)>a+5/2$. A pure two cycle gives at least $3(4/3-b_0)>a$. On a mixed cycle each high preceded by a two can be paired with that two for $23/12-b_0$ net, since the transfer stays on the cycle. A high preceded by a high contributes $23/12$ alone. With at least two highs this suffices. With one high there is at least one further two, giving $23/12+4/3-2b_0>a$.
* Every ordinary root has $4a/9+11/12+104/105>a+b_0$, using $2p_x$ or the larger transfer to $Y$.
* A nonloop exceptional root keeps $a/9$ instead of $4a/9$. Choose one lengthened path. If its first low vertex is a two, add $4/3-b_0$ to $a/9+11/12+104/105$. If high, the root is in $Y$ and the total is at least $a/9+11/12+4/3+7/12$. Both exceed $a+b_0$.
* A loop root keeps zero from (1). If the first two internal vertices are high, it is in $Y$ and the second retains $23/12$. Otherwise use at least $4/3-b_0$ and $7/12$ from the first two vertices on top of $11/12+104/105$. Both totals exceed $a+b_0$.

These path payments avoid each other and the cycles by backward uniqueness. Every unused low two with $j=1$ already has $4/3$. When $j=0$, use $104/105>b_0$ on $X$ or the transfer on $Y$. This proves (8).

Now use $(1-\theta)D_s+\theta D_w$ with $\theta=8/317$. Since $D_s\le m_2+m_3-c$ and $a\theta=8/105$, the loss is at most $b_0m_2-\epsilon(e-\lambda)$. Thus $P_0\ge r/12+\epsilon(e-\lambda)$. Finally $m_3-c\le i+e$ by adjoining $M_3^0$ to $R$, $i\le3r$ by (2), and $3c\le g\le r$ by the cycle parents. Therefore
$$
 \epsilon(m_3+\lambda-e)\le (2/105)(3+1/3+1)r
 =r/12-r/1260 .
$$
This proves (7), then $y\ge L$, and hence $2q_2\le n$. The empty case is immediate. The indegree hypothesis includes incoming arcs of digons.

### 1.8 [Structural Dissolution] Why the bad twins now work

For the incoming masks $(6,72,34,80,6,65,144,12)$ of [Neon 112](../../targets/es/neon112_galvin_lovasz_planar_and_delta6_remix/report.md), take even its bad $K=\{0,1,2,4,7\}$ and $R=\{0,4\}$. Then $I=\{1,2\}$, $D=\{7\}$, $M_3=\{3,5,6\}$, $c=0$. The old local score is $77-80=-3$ and the old coupled margin is $-39/70$. Now (6) gives at least $4+9=13$ unreserved. Formula (5) gives surplus at least $13-3a>0$. This computation even allows the abstract external hit of 7. The proof allows this projected state whether or not it arises in a minimum counterexample. The old local inequality can still fail. For comparison the script recovers the previous surplus $+27$ for the twin-splitting set $\{2,3,4,5,7\}$.


## 2. [Structural Dissolution] A common distribution for all attachments

### 2.1 The external input and the order of quantifiers

[Chang, Feng and Zhao, Theorem 1.5 and Corollary 1.6, v2, December 25, 2026](https://arxiv.org/pdf/2612.38920v2) give the following input. For reflexive finite relations $A,B$ on a nonempty set with $A\cap B^\top=\Delta$, for each nonnegative weight vector $w$ some row satisfies
$$
 w((AB\cup BA)(i))+w_i\ge w(A(i))+w(B(i)).
$$
In an oriented graph take $A(i)=\{i\}\cup N^-(i)$, $B(i)=V\setminus(N^+(i)\cup N^{++}(i))$, where $N^{++}$ is distance exactly two. The compatibility holds, and both products avoid $N^+(i)$. For $AB$ a predecessor of $i$ reaches any successor of $i$ within two, and for $BA$ an intermediate reached by such a successor is itself within two of $i$. Thus some vertex has second-neighbor mass at least its incoming mass. This external result already includes arbitrary oriented split graphs. The next result extracts a simultaneous certificate from it.

### 2.2 [New Core Engine] Weighted rectangles

On a nonempty tournament $T$ on $Y$ let $b^\pm(S)=N^\pm(S)\setminus S$. For nonempty disjoint shores $U,H$ write $U\to H$ if all cross arcs go that way, and let $L(U,H)=N^+(H)\cap N^-(U)$, the return intermediates. For each $w\ge0$ there exists a probability $p$ supported on kings (vertices reaching everyone within two) satisfying the following implication simultaneously for all such shores.
$$
 U\to H,\quad w(U)>w(L)\quad\Longrightarrow\quad p(H)\le p(L). \tag{9}
$$
Equivalently the inequalities, considered without the support restriction, are
$$
 I\cap O=\varnothing,\qquad w(I)>w(b^+(O))
 \quad\Longrightarrow\quad p(O)\le p(b^-(I)). \tag{10}
$$

Indeed simultaneous strict failure in (10) gives $U=I\setminus b^+(O)$ and $H=O\setminus b^-(I)$. These are nonempty with $U\to O$ and $I\to H$. The links are contained in both $b^+(O)\setminus I$ and $b^-(I)\setminus O$, giving strict failure in (9). Conversely take
$$
 I=Y\setminus(H\cup N^+(H)),\qquad O=(H\cup N^+(H))\setminus L .
$$
Then $U\subseteq I$, $U\to O$ and $I\to H$, hence $b^+(O)\subseteq(I\setminus U)\cup L$ and $b^-(I)\subseteq(O\setminus H)\cup L$. This proves equivalence, including strict margins in the needed direction.

For existence, first allow all $Y$ as support. If the simplex misses (9), finite minimax on rows $\mathbf1_H-\mathbf1_L$ with $w(U)>w(L)$ gives a mixture with **strictly positive** value at each $y$. For each row attach an independent vertex $x$ with $I\to x\to O$ as just constructed. Give the new vertices total weight $\eta>0$ in the mixture proportions, smaller than every positive row gap $w(I)-w(b^+(O))$. Each $x$ fails the second-neighbor inequality, since its contribution from $Y$ is exactly $w(b^+(O))-w(I)$ and all new vertices together contribute at most $\eta$. At $y$ the contribution from $Y$ is nonpositive even after attachment, since in a tournament every possible second neighbor is an in-neighbor. The contribution from the new vertices is at most the negative of $\eta$ times the mixed value, by the two containments above and $y\in b^-(I)$ exactly when $x$ is at distance two from $y$. This contradicts the external input.

For positive weights, any nonking $h$ has some $u\to h$ with no return of length two. Its singleton rectangle forces $p_h=0$. For zero entries perturb $w$ positively, preserving all finitely many already strict inequalities in (9), and take the resulting king-supported witness.

**Application.** Fix $T,w$ and choose this one $p$ *before* seeing any independent side or its weights. If an attachment $x$ fails the antecedent in (10), it succeeds on $Y$ alone. Otherwise every type gives nonnegative $p$-average contribution to the kings from the independent side. Some supported king succeeds there and already covers every tournament in-neighbor at distance two. This proves the stronger alternative without charging a single $X\to Y\to X$ path. An empty tournament side is trivial. The single Fisher obstruction did not establish the necessity of those paths.

### 2.3 [New Core Engine] Exact substitution and a support obstruction

Replace each vertex of a base tournament by a nonempty tournament, orienting distinct blocks uniformly as in the base. Use the homogeneous inequalities (9), allowing a zero measure. A measure satisfies them exactly when the block totals satisfy (9) at the base with block weights, and each restriction satisfies (9) internally.

Necessity follows by lifting full blocks and by testing internal shores (no external link is possible for these). For sufficiency project the shores onto index sets $J,K$. If disjoint, the full blocks over the base links lie in $L$, so the base inequality suffices. Otherwise they share exactly one index $i$, since two common indices require both cross directions. Put $J_0=J\setminus\{i\}$, $K_0=K\setminus\{i\}$ and
$$
 E=L_B(J_0,K)\cup L_B(J,K_0),
$$
with empty-shore links empty. These are external blocks in $L$, disjoint from the internal links $L_i$. Write $W,P$ for block totals. If $W(J_0)>W(E)$, apply the first base rectangle to pay for all of $H$. Otherwise $w(U)>w(L)$ forces $w(U_i)>w(L_i)$, paying for $H_i$ internally. Also $W(J)>W(E)$, paying for the rest by the second base rectangle if $K_0$ is nonempty. These payments are disjoint.

**[Certified Obstruction]** There is no uniform support bound. Use six vertices with out-rows `45,03,01,025,123,124` and weights $(14,9,4,3,11,4)$. Exactly eight rectangles have strict weight gap. Uniform mass on $\{0,2,5\}$ works. For every nonempty set of size at most two, one of the eight has $H$ meeting it and $L$ disjoint from it, as the script enumerates. Iterated substitution with product weights gives minimum support exactly $3^k$ at order $6^k$ by induction. Replacing each vertex by a transitive tournament of its integer weight gives the same minimum support with unit weights at order $45^k$, since the internal top singleton works.

There need not even be one $p$ independent of $w$. Testing $I=\{u\},O=N^+(u)$ with weight concentrated at $u$ forces $p(N^+(u))\le p(N^-(u))$ for every $u$. In the [Neon 113](../../targets/bt/neon113_bt_k4_and_split_sullivan_remix/report.md) eight-vertex example the only such probability is $(3,1,1,1,3,0,0,0)/9$. Indeed the displayed vector has equality on the first five rows and strict inequality elsewhere. Pair any feasible vector with it using the skew adjacency matrix in both orders. The pairing must vanish, forcing support on the first five and equality in those rows. Subtraction or elimination gives the stated ratios. With $O=\{0,1\},I=\{4,5,6,7\}$ the boundary sizes are $3<4$ and the probability comparison is $4/9>3/9$. The point mass at 3 works for **all** unit-weight constraints. Contracting the last triangle to one vertex gives the six-vertex inclusion failure, also tested with nonuniform weights.

The earlier report names $T_{16},T_{18}$ only as $K_{13}+Q_3,K_{13}+Q_5$. I found no original adjacency rows. The verifier therefore labels its explicit regular-13-block replacements **stress models**. Both reproduce a strict Fisher failure with unit weights and admit the point mass at 0. The proof applies regardless of the unpublished rows. The script also tests all disjoint types on small tournaments, rational separation on random weighted tournaments and actual distances after simultaneous weighted attachments.


## 3. [Structural Dissolution] Count parallel witnesses before taking a moment

Here is a further diagnostic for [Astra 131, F1–F5](../astra131_core55_cross_engine_remix_strike/report.md). Work in an oriented graph without directed triangles. Write $O_i,I_i$ for open out- and in-neighborhoods. A diagonal is a pair $i,j$ with nonempty sets of middles $O_i\cap I_j$ and $O_j\cap I_i$. It must be missing. Call two distinct vertices parallel if they belong to the same one of these two sets for some diagonal. F1 forbids every parallel pair.

### 3.1 A second factorial moment

**Theorem.** If parallel pairs are nonadjacent, then $3\delta^++1\le n$ on every nonempty input.

The reusable counting fact is that for a family of sets $B_j\subseteq O$ whose pairs all belong to a relation $P$ on unordered pairs, if each pair is in at most $r$ sets then $\sum_j |B_j|^2\le\sum_j |B_j|+2r|P|$. Count ordered distinct choices in each set. The key is to use the *same* $P$ as in the shortcut deficit below.

Trim to outdegree $r=\delta^+>0$. The hypothesis survives arc deletion since two-way paths in the subgraph were already two-way paths before deletion. Write $\gamma$ for the number of missing pairs, $k,l$ for the two numbers of middles at a missing pair, $G=\sum(k+l)$ and $U=\sum_i\gamma(O_i)$. Subtracting shortcuts from $nr^2$ directed two-paths gives the exact identity
$$
 G=nr(r+1)/2+U .
$$
If $n\le3r$, then $\gamma\le n(r-1)/2$, so $G-r\gamma\ge nr+U$. Only diagonals can give a positive summand. On them $k+l-r\le(k^2+l^2)/(2r)$ by the sum of the two squares about $r$. At each $i$ take $B_j=O_i\cap I_j$ for diagonal endpoints $j$. Each missing pair in $O_i$ has at most $r$ common successors. Hence
$$
 G-r\gamma\le \frac{1}{2r}\sum_{\rm diagonals}(k^2+l^2)
 \le G/(2r)+U\le nr/2+U,
$$
a contradiction. The last step uses $G\le nr^2$. The zero-degree case is immediate. This argument is unweighted. Transitive cloning need not preserve its hypothesis.

### 3.2 A correlated pivot for product-weighted feedback

**Theorem.** Suppose each parallel pair has **no path of length one or two in either direction**. Then $2\beta_w\le\gamma_w$ for all nonnegative vertex weights, where an arc or missing pair costs the product of its endpoint weights, $\beta_w$ minimizes backward cost and $\gamma_w$ sums unordered missing cost. Both the multiplicities and the number of squares per diagonal are unrestricted.

Delete zero weights. For an ordered missing pair $p=(i,j)$ use $w_p=w_iw_j$, $k,l$ now the two middle masses in order, $a_p=(k+l)/2$, $d_p=(k-l)/(k+l)$ (zero at zero denominator), $\rho_p=1-d_p^2$ and $b_p=d_p/2$. Write $p\sim q$ for opposite diagonals in a directed square, using both orders on both pairs. The symmetric incidence estimate of F2 is
$$
 S=\sum_p w_p\rho_p a_p\le\sum_{p\ {\rm diagonal}}w_p\rho_p U_p
 \quad\text{if }U_p\ge a_q\ \text{whenever }q\sim p.
$$
Indeed $\sum_{q\sim p}w_q=2kl$. Thus $S=\tfrac12\sum_{p\sim q}w_pw_q/a_p$. Replacing $1/a_p$ by $a_q/a_p^2$ only increases the sum by pairing directions, since the combined difference is $(a_p-a_q)^2(a_p+a_q)/(a_p^2a_q^2)$. Now apply the bound on $a_q$.

For $p=(i,j)$ let $U_p$ be half the mass of the **union** of all middle sets on both sides of all incident $q$. This includes $i,j$. Each extra $r$ is parallel to one endpoint, say $i$, and opposite the other, $j$. Thus $i,j,r$ is independent, $ij,rj$ are diagonals, and $ir$ is parallel and cannot be a diagonal. Each such triple is charged at most $\rho_{ij}+\rho_{rj}$ times its weight, since the union counts a vertex once, and the two orders cancel the factor one half. Endpoints cost at most $D_0=\sum_i w_i^2 w(R_i)$, with $R_i$ the open nonneighbors.

At pivot $v$ place in-neighbors left, out-neighbors right and $v$ between. Use signs $+1$ for right and $-1$ for left. Draw one fair sign $Z$. For a parallel partner use $-Z$. For a diagonal partner $u$ use $Z$, except when it opposes the desired bias $b_{vu}$, in which case flip independently with probability $|b_{vu}|$. For all remaining missing partners use any coins of mean $b_{vu}$. All marginals are correct since a parallel pair has bias zero.

Sum the expected missing cost separated minus twice the expected backward cost outside the two recursive sides, multiplying by pivot weight. Incident pairs give $D_0$. Induced paths give $-S$. Indeed their middle contributes $\sum_p w_pa_p$ and the twice-backward charge at endpoints is $\sum_p w_p[k(1-b_p)+l(1+b_p)]=\sum_p w_p(a_p+\rho_pa_p)$. On a triple with single arc $x\to y$ and isolated pivot $v$, endpoint pivots give $1+(b_{vx}-b_{vy})/2$ in units of triple weight. Subtracting twice the probability of $(+,-)$ at $v$ leaves one minus the separation probability. Other nonindependent triples contribute zero beyond these cases.

On a charged independent triple put $s=b_{ji},t=b_{jr}$. Pivots $i,r$ separate the other two with probabilities $1-|s|/2,1-|t|/2$. At $j$ conditional independence gives $(|s|+|t|)/2-\max(st,0)$. The sum $2-\max(st,0)$ is at least $2-4s^2-4t^2=\rho_{ij}+\rho_{rj}$. Uncharged independent triples have nonnegative contribution. Thus the total margin is nonnegative. Choose a pivot and placement with nonnegative margin and recurse on both smaller sides. The hypothesis is hereditary. This proves the weighted order inequality.

### 3.3 Strict separation and the remaining sign obstruction

Take jumps $1,2,9$ modulo 15, optionally deleting $0\to1$. Every square has steps $2,2,2,9$ in some order. The parallel pairs $i+2,i+9$ differ by seven and have no directed path of length one or two in either direction. Each $i$ has the two paths to $i+11$ and a two-step return. These inputs even escape arbitrary arc deletions of iterated F1 substitutions. In a triangle-free oriented quotient each projected square is either constant or visits four distinct blocks, since removing stationary steps leaves a closed walk of length at most four. Thus the two paths with common return force $i+2,i+9$ into the same block by F1, also when the projection is constant. Since seven generates the group, the top partition must be trivial. Independent blowups preserve the stronger path condition and give unbounded multiplicity. Within a fiber no short return is possible, and a square projects injectively onto base vertices.

**[Certified Obstruction]** On $I(7,2)$ with uniform loads $x=m=\mathbf1/7$ the stationary density ratio is constant. There are two missing and two outgoing neighbors per row, so $U_2=0$. In units of $1/49$ the missing, backward and forward counts are $7,3,11$. The cyclic order attains three backward arcs and the last two vertices force at least three. The exact stationary identity gives $2\gamma-\beta-F=0$ here. Replacing $\beta$ by $\gamma/2$ gives $-1/2$ in these units. Even a full proof of the half inequality would leave that particular inference invalid. Neither theorem above settles unrestricted weighted short cycles or unrestricted feedback.


## 4. Why the other arguments stop and what belongs in Core

I use the numbering in the request. [Core.lean](../../../DATG/Core.lean) also numbers `Bridges` 49 in its prose. I count it as infrastructure, count the two tracial files together, and use 49–55 for the seven named engines. The following is a dependency audit. A failed application does not invalidate the underlying theorem.

| Core inventory | Which extra assertion would the application need? |
|---|---|
| 1 DPCG, 2 GaloisResidual, 12 SpectralPerron, 21 SignedSupport, 23 SchurMonotonicity, 42 InhomogeneousSchur | The same support or inverse would have to work after changing the objective. Section 2 reselects the support once per weight vector and keeps every strict cut simultaneously. |
| 3 HoleRotation, 4 Coverage, 28 IndependentSets, 29 DegeneratePeeling, 30 RepairSampling, 43 CoupledMatching | A color class, the directly covered set and the vertices realizing coverage would have to coincide in the right places. Section 1 counts the parents that a second insertion must delete. |
| 5 CutFlow, 6 TotalUnimodularity, 7 LucchesiYounger, 13 MatroidIntersection, 15 DiscreteConvexity, 17 BlossomMatching, 34 OrientationBalance | Integrality needs the right matrix, rank function or exchange relation. A matching representation on a projection can forget the third incidence. A reachable terminal set need not preserve the required pairing. |
| 9 CyclePacking, 16 DirectedTreewidth, 25 DirectedConnectivity, 31 BackwardSeparator, 53 SPaths, 55 VariablePriceBalls | Width controls the available separators. A directed separator controls unpaired flow, an undirected path may reverse an arc, and a toll controls fractional usage. A contraction still needs compatible directed returns. |
| 8 CombinatorialNullstellensatz, 14 EntropicLLL, 20 PlanarDuality, 36 MapSectors, 45 MapContraction, 48 Discharging, 50 AcyclicPlanarColoring, 51 ListColoring | A polynomial, dependency bound or reducible disk must retain which boundary vertices are connected by each two-color forest. Counts of colors and total charge lose the paths closed by an insertion. |
| 33 SignedTraversal, 35 MapPeriods, 37 HeightSwitching, 38 FluxSplitting, 39 SignedTransshipment, 40 RootedSectors, 41 ProfileAutomaton | These could store joint boundary data. Simultaneously feasible heights, periods and rooted states need a gluing theorem exhibiting extensions on both sides with the same boundary state. |
| 10 TracialSOS and TracialSOSSextic, 18 FlagSOS, 19 SpectralGap, 26 RegularityStability, 52 LovaszTheta | Higher moments are already expressible. A Gram optimum may realize all LP capacities with a nonintegral total. A useful certificate must encode incompatible joint selections or exact host incidences. Regular approximation can erase a strict finite deficit. |
| 11 AdditiveStructure, 22 MeasuredStability, 24 LayeredGirth, 27 StationaryQuadratic, 32 LightCycleCharge, 49 FeedbackArcDeficit, 54 StationaryReset | Distance layers, missing pairs, feedback orders and stationary cuts are evaluated with different measures. Substitution of a worst-case global estimate can lose the entire slack. Section 3 retains a common row index through a second moment. |
| 44 TensorPowerAndTypes, 46 LinearTripleNibble, 47 HypergraphNeighborhoodPacking | Tensor amplification needs a product law. Sampling and neighborhood deletion need residual capacities in the same host. Section 2 proves a product law for its cuts. Triangle-cover integrality has no such law here. |

### 4.1 [Certified Obstruction] Seven application interfaces

1. **CH.** F1 names only two middles on each incident square. F4's shortcut estimate can discard $\sum_i x_i\gamma_x(O_i)$. Section 3.1 keeps this surplus exactly in a regular trimming and uses it again to pay for collisions. A weighted analogue needs to control the unequal common-successor loads, and transitive cloning can create adjacent parallel middles.
2. **CSS.** At F1 the union defining $U_p$ has just the two endpoints. Beyond F1 the extra mass has to be charged once per distinct vertex. Section 3.2 succeeds when there is a consistent distinction between parallel and diagonal pairs. A pair with both roles cannot be assigned both signs by this rule. The $I(7,2)$ calculation separately excludes the stationary shortcut. These examples give no lower bound on general SOS degree.
3. **Second neighborhoods.** The Seymour question is already settled. [Neon 113, S6](../../targets/bt/neon113_bt_k4_and_split_sullivan_remix/report.md) excludes a weight-independent Fisher certificate by inclusion at six and cardinality at eight. The quantifier order in Section 2 removes this obstruction. A fractional kernel with only local domination would supply neither boundary comparison.
4. **Quasi-kernels.** On $H_8^{2reg}$ a maximum DAG can keep both twins and the uncoupled second-hit price still fails. On $C_{11}^{(1,3)}$ hereditary KP size is eight by exhaustive kernel recursion, so a uniform three-quarter cover is impossible by averaging. Section 1 uses a smaller sampled universe and an integral inequality for each realized second hit. It proves the full degree regime without positing a KP optimizer with the old balance property.
5. **Planar orientations.** In the [Neon 111](../../targets/nl/neon111_borodin_list_discharging_remix/report.md) 8- and 10-vertex examples every pair among four noncentral colors closes a directed cycle with the center for that specific acyclic coloring. In the chordless list step put $d=a_{\rm in}-a_{\rm out}$. The guaranteed source/sink colors are at most $\min(d,a_{\rm out}-b)+\max(0,d-b)$. Below $3b$ this is less than $b$ by splitting at $d=b$. This concerns that extension rule only. Near equality the two-sided binning estimate requires $(4/9)(1-w(Q_\cap))\le2/5$ in the limit, hence at least $1/10$ mass where both in- and out-color counts are at least three and the degree is at least seven. Euler charge cannot bound arbitrary weight there. Conversely the Goldberg duals of frequencies two and three have *no* such vertices. Their twelve degree-five vertices surrounded by sixes obstruct reduction lists omitting those stars and larger patches of fives and sixes. They do not obstruct the bounded-degree fractional result.
6. **Triangle covering.** [Astra 131, T1–T2](../astra131_core55_cross_engine_remix_strike/report.md) separates two losses. In the full Paley tournament $QR_{11}$, $17<\vartheta'=\vartheta=\nu^*=55/3$ and $\tau=20$. The script rebuilds the 55 cyclic triples and the integer certificate $P$ from the earlier seed. It checks $P=P^\top$, $P^2=55P$, zero row sums, diagonal 10 and entries at least $-5$, with equality on conflicts. Thus $(5J+P)/825$ is nonnegative PSD, trace one and of value $55/3$. The three incidences per arc give the matching fractional upper bound via the conflict bridge. Eighteen disjoint triangles would leave one arc in a balanced digraph after cycle removal, impossible. The script exhibits 17, covers with 20 and excludes 19 by branching on the first uncovered row. Separately the cited private-edge full hosts force cover-to-SDP suprema of two undirected and three halves oriented. In that reduction deleting a private column leaves a graph matching problem, so blossom constraints have a concrete role. Without private columns, one triple can intersect each of two disjoint triples. Matroid exchange fails already for this three-row system. A topological Hall argument would need connectivity of the actual residual complexes, which the displayed fractional certificates do not establish.
7. **Cycle packing.** In the routed bidirected seven-root example each root sends to six private vertices, each of which sends to the other six roots. Every cycle consumes two or more roots and disjoint pairs lift. Equal fractional weight $1/6$ on one lift per pair and root prices one at threshold two certify $p=3,\ p^*=7/2$. The variance term is zero. This is a degree-six witness. At seven the reductions in [Astra 131, B1 and B4](../astra131_core55_cross_engine_remix_strike/report.md) and [Neon 113, BT4-1](../../targets/bt/neon113_bt_k4_and_split_sullivan_remix/report.md) leave an oriented arc-dominated 7-out-regular minimal example with $15\le N\le3(7\cdot6+1)=129$ and $2p^*>8+\eta_7$. A directed triangle can become a digon on contraction. A common predecessor can lose a distinct successor. In particular contracting a dominated arc cannot simply be presumed to preserve the degree floor. The large-$k$ theorem is not at issue.

A precise missing **sufficient** linkage assertion in the last case would be the existence of an induced cycle $C$ and two disjoint directed cycles in $D-I[C]$, where $I[C]=C\cup I(C)$. Applied to these two and $C$, the no-entry propagation of #53 produces the fourth cycle. It can be far stronger than the desired packing and is not claimed necessary. A less restrictive exact test is to take any three disjoint cycles, cut one at an arc $t\to s$, and free its interior. In the complement of the other two, seek a directed $s$-to-$t$ path disjoint from a directed cycle. A success gives four. Conversely in any four-packing choose three of them and cut one, leaving the fourth available. Thus the existential test is exact. A productive strengthening would allow changing the other two cycles when this test fails for a fixed triple. Menger alone allows the path to use a vertex of the required return cycle.

### 4.2 Sovereign Core v5 blueprint for Lean 4.35.0

These are proposed files and theorem contracts only. They use finite relations, subsets, real measures and natural counts. No proposed Core declaration imports an application or uses an application name.

| Proposed module | Imports within Core and reusable contracts | New consequence of composing the inputs |
|---|---|---|
| `DATG/Core/AcyclicExchange.lean` | `HoleRotation`, `Coverage`, `RepairSampling`. Define `parentsOn`, `compressThrough` and prioritized maxima. Prove `card_le_parents_of_disjoint_acyclic`, `uniqueParent_injective`, `lift_acyclic_compression`, `indegree_compression_le` and the two-count bound for independent hits of broken cycles. | A marginal sample plus an arbitrary integral hit forces extra predecessors pointwise. This supplies both (1) and the bonus in (6), where pure coloring loses information. |
| `DATG/Core/WeightedRectangles.lean` | `DPCG`, `GaloisResidual`, `TensorPowerAndTypes`. Define `returnLink` and `RespectsCuts` for two nonnegative measures. Prove `respectsCuts_iff_boundary`, `respectsCuts_substitution_iff` and `minSupport_product`. State the existence implication with the reflexive two-relation inequality as an explicit theorem argument until that theorem is proved internally. | Minimax selects a common row measure and substitution gives exact support growth. There is no hidden postulate of a bounded support or a uniform price. |
| `DATG/Core/IncidenceMoments.lean` | `FlagSOS`, `LayeredGirth`, `RepairSampling`, `FeedbackArcDeficit`. Prove `sum_sq_le_of_pair_load` for finite families, `reciprocal_incidence_bound` for symmetric weighted relations, and `fairSign_three_separations` for signed marginals. | One collision count pays a shortcut deficit. A joint three-point distribution pays a union cost unavailable from the marginal estimates alone. |

Keep (2)–(5), the degree-sensitive distribution instantiation and (7)–(8) in an application module. In particular the existing `HasKPCoverProbFn` lives outside Core. Pass a distribution with stated marginal bounds to the general lemmas. For the planar extension problem a useful next interface on top of `ProfileAutomaton` would retain both boundary partitions of each two-color forest and reachability within each color. It would still require an extension argument for the degree-five patches. I would not add a fourth abstract existence engine until such an argument or a directed linkage hypothesis has a proved instance.

### 4.3 Reproduction and scope

Run from the repository root.

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/core/astra132_core_closing_theory_quest/verify_astra132.py
```

[The exact verifier](verify_astra132.py) uses only the standard library and fixed seeds. It checks all labeled sink-free hosts through four vertices, further seeded hosts and four forced common-exit examples, totaling 2,613 hosts and 8,130 local comparisons. The separate heavy-set tests exercise 4,995 projected states, including 84 mixed states, 85 with external selected predecessors, 14 compressed loops and a missed cycle, and 16,822 independent second-hit tests. The comparison tests allow external hits and deduct all potentially reserved external mass. The script checks the rational price inequalities by type, including all cyclic positions through length twelve. The proof covers arbitrary lengths.

There are 1,098 small weighted tournament cases, 160 random split hosts and 36 substitution tests allowing zero weights, plus the named and replacement stresses. The square tests include the two order-15 examples and 84 randomly thinned independent blowups, with exact backward-order optimization. Further checks cover the Paley projector and integral branches, routed prices, both planar rotation systems, all twelve failed insertions, and the two subdivided icosahedra. These are reproducible tests and finite certificates. They do not substitute for the general arguments, independently reprove the cited external theorems, or constitute Lean verification.

