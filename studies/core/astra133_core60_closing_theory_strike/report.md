# Directed Arithmetic Tensor Geometry · Exact packings, boundary data and incompatible pivots

**Study 133 · 30 December 2026 · Paper proofs and [exact replay](verify_astra133.py)**

The strongest unrestricted-in-size conclusions here concern **classes**. I found no resolution of general or planar Woodall at three, general Bermond–Thomassen at four, unrestricted undirected Tuza, the directed three-halves question, CH at three or the weighted half-feedback inequality. I make no priority or new Lean verification claim. The tags below describe the scope of each argument. A full closure always names the class it closes.

| Result | Scope |
|---|---|
| [New Core Engine] Two bad deletions, §1 | In rank $r\equiv1\bmod4$, $r\ge5$, a sparse-paving restriction on $2r+1$ points has at most two deletions failing the universal pairing test. At five the bound is sharp. |
| [Full Closure] Prescribed first basis, §1 | Rank five, including strict non-paving instances, whenever four independent points can be deleted to leave that restriction. Those four can be prescribed in the first basis. The argument works in every indicated rank. |
| [New Core Engine] Modular auxiliary flow, §2 | All $k$, with auxiliary vertices and a separate minimum auxiliary cut for each original shore. Gives both a dijoin and a stronger reversal criterion. |
| [Full Closure] Four translates, §3 | Every oriented seven-step abelian Cayley digraph with a cycle on its steps, hence every arc-dominated one. Also two-sided domination at girth at least five and the entire girth-seven minimal case. |
| [Structural Dissolution] Directed linkage, §3 | A triangle reduces to six paired DAG tests. A 15-vertex tournament defeats every no-entry choice. One minimum three-packing has both a failed cut and a successful recut. |
| [Full Closure] Integral triangle inequalities, §4 | All sufficiently large uniform independent blow-ups of **every** simple template for undirected Tuza, a uniform template-independent strict directed bound below two, and exact three-halves for fractionally decomposable directed templates. There are also sparse high-multiplicity classes without a blow-up assumption. |
| [New Core Engine] Exact lifts and absorption, §4 | Orthogonal incident labels realize rational triangle weights exactly. A directed cycle switch realizes the two-state absorber with paths as its ports. |
| [Structural Dissolution] Local sign choices, §5 | A hereditary weighted half-feedback theorem allowing a missing pair to have both roles. A separate second-moment budget permits adjacent parallel middles in CH. |
| [Certified Obstruction] Pivot and gluing tests, §§5–6 | Induced-minimal locked-pivot failures at 13 weighted and 16 unweighted vertices, even against consistent pairwise laws. Boundary component counts lose essential information. |

## 1. A pairing theorem with a prescribed part of the first basis

### 1.1 [New Core Engine] At most two failed deletions

Let $E$ have $2r+1$ points. Mark some $r$-sets forbidden, with **no two distinct forbidden sets sharing $r-1$ points**. Call $x$ bad if there is a perfect pairing of $E-x$ such that every choice of one point per pair has either itself or its complement in $E-x$ forbidden. This statement needs no matroid axioms.

**Theorem.** For $r\equiv1\pmod4$, $r\ge5$, at most two points are bad.

**Step 1.** In the $r$-cube of transversals of a failing pairing, the forbidden vertices form an independent set meeting every antipodal pair. Its size is exactly $2^{r-1}$ by the perfect matching in any coordinate. All cube edges therefore go between it and its complement, by counting degrees. Connectedness forces one parity class. In particular even ranks cannot fail at all.

**Step 2.** Take failing pairings $P,Q$ missing different points $x,y$. Their union, counting a repeated edge twice, consists of an even alternating path from $x$ to $y$ and alternating even cycles. Simultaneous transversals exist. On the path take exactly the odd positions starting at position zero at $x$, and on each cycle take either alternating side. Every simultaneous transversal $N$ is forbidden. Otherwise flip the choice at a selected path vertex in each pairing. The two resulting forbidden sets differ in just one point, since the two mates there differ. This is impossible. No edge can be shared by $P,Q$, since switching a shared edge would give adjacent simultaneous transversals.

For $i\in N$ write $p_i,q_i$ for its mates. If $p_i=q_j$, then $i\ne j$. Flipping $i,j$ in each pairing gives forbidden sets containing the same $r-1$ points $(N-\{i,j\})\cup\{p_i\}$. They must coincide, so $p_j=q_i$. Every common mate thus belongs to an alternating four-cycle. The two lists of mates have exactly $r-1$ elements in common. The remaining position has mates $x,y$. Consequently **the path has length two and every other component has length four**.

**Step 3.** Suppose three pairings $P,Q,R$ miss $x,y,z$ respectively. Their union has one of two forms near the missing points.

* If $P$ pairs $y,z$, Step 2 forces $Q$ to pair $x,z$ and $R$ to pair $x,y$. This is a three-point component.
* Otherwise put $a=P(y)=Q(x)$, $b=P(z)=R(x)$ and $c=Q(z)=R(y)$. These six points are distinct by the pairing rules. The four-cycle rule gives $d=P(c)=Q(b)=R(a)$, a seventh distinct point. The restrictions are $P=(ya,zb,cd)$, $Q=(xa,zc,bd)$, $R=(xb,yc,ad)$.

On all other components the three fixed-point-free involutions commute in pairs, since each pair makes four-cycles. Each orbit is a quotient of the three-bit group by a stabilizer. The three generators are distinct and nonzero in the quotient. Thus the orbit is a four-point set with the three perfect matchings or an eight-point cube with the coordinate matchings.

Choose simultaneous transversals $N_{PQ},N_{QR},N_{RP}$, each forbidden by Step 2. Within $P$, the number of differing choices between $N_{PQ}$ and $N_{RP}$ is even by Step 1. The analogous counts within $Q,R$ are even too. Sum these three counts modulo two, component by component.

* The three-point component contributes one, since all three comparisons change one choice. The seven-point component contributes zero, using $\{a,b,c\}$ in all three.
* An ordinary four-point orbit contributes one. Each comparison changes one of the two choices, since two different two-versus-two splits of four points meet in one point on either side.
* An eight-point orbit contributes zero by using the same even-bit transversal throughout.

These choices are legitimate independently on the components. With a three-point component the number of ordinary four-point orbits has parity $(r-1)/2$, even. With a seven-point component it has parity $(r-3)/2$, odd. In either case the sum is odd, a contradiction. $\square$

**[Certified Obstruction] Sharp at five.** On $0,\ldots,10$ take the even transversal classes of
$$
 (01,23,45,67,89),\qquad (1\,10,24,35,69,78).
$$
Here the first entry in each pair is bit zero. Their union consists of 28 five-sets with 140 distinct four-subsets. Declare exactly these nonbases. This defines a rank-five sparse-paving matroid. Indeed for two bases and an element to exchange, two unsuccessful distinct replacements would share four points, and a unique possible replacement gives the other basis. Every four-set extends. Deleting 10 or 0 fails. The verifier independently fixes one parity cube by relabeling, checks $10\cdot945\cdot2=18{,}900$ candidates for a second on a different deletion, finds six per deletion and rules out all 1,620 pairs on two further distinct deletions. Rank three behaves differently. On the seven nonzero three-bit vectors forbid the triples summing to zero under bitwise addition. Pairing by translation by the deleted point fails at **all seven** deletions.

### 1.2 [Full Closure] Sparse restriction after independent deletion

Let $M$ have rank $r$ as in the theorem and $3r$ points. Suppose an independent set $F$ of size $r-1$ leaves a restriction in which distinct $r$-nonbases intersect in at most $r-2$ points. Then **some basis containing $F$ leaves a good complement**, meaning every perfect pairing of that complement separates into two bases. In fact there are at least $r-1$ choices for the last point. The closure of $F$ contains at most $r$ points of $E=M\setminus F$ by the nonbasis condition. At least $r+1$ choices extend it and at most two are bad. A smaller prescribed independent deletion with the same sparsity property also works by extending it to size $r-1$ first.

The rank-five example above becomes a **strict**, non-paving, 15-point instance by adjoining separate parallel copies of $0,1,2,3$ as $F$. The script checks $|A|<3r_M(A)$ for every nonempty proper subset, finds extensions $4,\ldots,10$ and rechecks all 945 pairings after choosing 4. Thus a perfectly valid extension, 10, can fail while another succeeds. This is an abstract matroid example. I do not assert that it is an active matroid of a particular digraph.

For the application use the [rank and normalization file](../../../DATG/Targets/Woodall/Rank4And5.lean) and [the matching argument in §§3–5 of the earlier study](../../targets/woodall/astra117_woodall_k3_exact/report.md). In a source-to-sink normalization with sinks of degree three, sources of degrees three and four, write $E$ for the degree-four sources. For a proper nonempty source set $X$, let $I(X)$ be sinks supplied only from $X$. The active bases have size $|E|/3$ and obey $|B\cap X|\ge1+|I(X)|-|X|$. A chosen basis gives one incidence per sink and $1+1_B$ per source by Hall. The remaining odd sources are exactly $E-B$. Split the residual edges into open trails pairing the odd endpoints and closed trails by pairing incident half-edges at each vertex, leaving just one unpaired at each odd vertex. A good complement splits these endpoint pairs into two bases. Alternate the two colors along the trails, prescribing the first endpoint color according to its basis. All endpoints are sources, so open trails have even length and opposite end colors. Every color satisfies the displayed boundary inequalities, hence is a dijoin. This proves the class result for normalized instances and for blocks with such a lift. The tests on $F$ concern only one restriction, with no representability or tight split assumption.

**Where the rank argument stops.** The actual theorem at line 6541 is positive. Every proper tight three-base split in rank five works by restriction, contraction and rank-one or rank-two gluing. Line 8503 already gives at most **nine** nonzero residues. A rank-five failure of the removable-basis statement must therefore be strict and, for **every** independent four-set, have two remaining nonbases sharing four elements. This necessary obstruction does not exhibit a counterexample. A failed pairing after one deletion would not exclude other matchings, component pairings or bases.


## 2. Modular flow with movable auxiliary vertices

### 2.1 [New Core Engine] One coloring, a different auxiliary cut for each shore

Work componentwise. Delete loops. Write $b_D=d_D^+-d_D^-$, where on a set these are boundary counts. Fix $k\ge2$. Choose an arbitrary auxiliary network $H$ on the vertices of $D$ and any extra vertices. Give its edges integral weights $0<w_e<k$ with
$$
 \partial w\equiv b_D\pmod k
$$
using out-minus-in and extending $b_D$ by zero. The empty network is allowed. Define
$$
 L(Y)=\sum_{e\in\delta_H^+(Y)}w_e+
       \sum_{e\in\delta_H^-(Y)}(k-w_e),\qquad
 \lambda(X)=\min_{Y\cap V(D)=X}L(Y).
$$

**Theorem.** There is a partition of the original arcs into $k$ sets $J_i$ simultaneously satisfying
$$
 k\,b_{J_i}(X)\ \ge\ b_D(X)-\lambda(X)
 \qquad\text{for every }i,X. \tag{1}
$$
In particular $\lambda(X)<d_D^+(X)$ on nonempty dicuts suffices for $k$ disjoint dijoins. It is enough to check inclusion-minimal dicuts. If $\lambda(X)<d_D^+(X)+(k-1)d_D^-(X)$ on every nonempty proper shore, reversing **each** class separately makes $D$ strong.

**Proof.** Add the reversed auxiliary edges to the originals. Give an original edge load one and an auxiliary edge load $w_e$. Total divergence is divisible by $k$. Split into $k$ binary flows with identical divergences. With $j$ rounds left and integer residual $f\in[0,j]$, round $f/j$ between its edgewise floor and ceiling preserving divergence, using [integral flow rounding](../../../DATG/Core/CutFlow.lean). The remaining loads lie in $[0,j-1]$ and their divergence is $(j-1)$ times the same vector. If $h_i$ records the selected auxiliary edges in their original direction, summing over **any** extension $Y$ gives
$$
 k b_{J_i}(X)= b_D(X)-\partial w(Y)+k\partial h_i(Y).
$$
An outgoing edge costs at worst $w_e$, an incoming one $k-w_e$. Optimize $Y$ *after* rounding. On an ideal, $b_{J_i}$ counts just its outgoing color. On a general shore the entering count after reversal is $d_D^-+b_{J_i}$. This proves both conclusions. $\square$

This is a cut test on a given network with ordinary nonnegative directed capacities. It eliminates any need to embed edge-disjoint correction paths in the original graph. A tree on the enlarged set always supplies the congruences. Orient each edge and assign the least residue of $b_D$ on the component of its tail after removal. The equations follow by summing the branches at each vertex. Ignore zero edges. A cut crossing $t$ nonzero tree edges costs at most $(k-1)t$. Thus a family of small dicuts can use one-edge separations while large, crossing dicuts use several. In particular a tree whose minimum number of crossed edges for each directed bond is strictly less than its size divided by $k-1$ suffices. The numerical charge in (1) can do better.

**[Certified Obstruction]** If all sources have degree $k+1$, all sinks degree $k$, all arcs go from sources to sinks and $k\ge3$, no network on the original vertices alone passes the dicut test. Indeed $L(X)\equiv b_D(X)\pmod k$. The complement of each sink must cost zero, excluding incident auxiliary edges. Each singleton source must cost one, but the two singleton charges of a source-source edge sum to $k>2$. Loops cannot repair the residues. This excludes even arbitrary non-tree networks on those vertices.

### 2.2 [Full Closure] An all-rank plane instance and a more general class

Start with any connected $k$-regular bipartite multigraph oriented from sources to sinks. Add any number of sinks, each with any multiset of $k$ suppliers among the old sources. For each new sink use a separate auxiliary hub and unit edges to it from its suppliers. For an ideal containing a nonempty proper source set $X$, include a hub exactly when its whole supplier multiset lies in $X$. The auxiliary cost is paid by the new incidences crossing the ideal. The old cut is a positive multiple of $k$ by regularity and connectivity. With all sources included the cost is zero, and any omitted sink costs $k$. Thus (1) applies. Directly, properly edge-color the regular part by König and make each added star rainbow. This elementary family illustrates the criterion without any novelty claim.

For an explicit plane instance let $n=km$, place $s_i,t_i$ alternately on a ring, with $k-1$ incidences from $s_i$ and one from $s_{i+1}$ to $t_i$. Add an extra sink on each consecutive disjoint $k$-block of sources. Draw the stars in disjoint outer disks and the parallel edges in thin strips. Give the parallel edges colors $0,\ldots,k-2$, the single incidence color $k-1$ and each extra incidence from $s_i$ color $i\bmod k$. For $X$ nonempty proper, let $a$ count exits from $X$ along the source ring and $b$ count complete blocks. The smallest boundary is $ka+|X|-kb$ and the specified auxiliary cost is $|X|-kb$. Every color occurs at least $a$ times. Omitting any further eligible sink adds a rainbow star. The script checks 41,982 source sets, including $k=3,m=5$. Here $\tau_{\rm dc}=k$ and the two residue ranks are $m,(k-1)m$. No spanning connected $k$-divisible subgraph exists, since every vertex would have degree $k$ despite unequal part sizes. At three the cycle-side dual has directed triangles and $3m$ defective faces. This covers an unbounded family. The arbitrary map remains unresolved.

### 2.3 [Structural Dissolution] Which planar input matters

Under the quarter-turn duality, a simple directed cycle separates the sphere and gives a dicut. Conversely the edges dual to a dicut form a nonempty balanced subgraph, hence a union of directed cycles. Thus partitioning into dijoins is dual to seeing every color on each directed cycle. For $k=3$ these are three disjoint feedback arc sets, equivalently three orders with at least two forward votes per arc. The exact-order assertion is stronger. Acyclicity after each individual reversal gives exact votes. Parallel copies with the same direction can inherit colors. A loop or opposite pair on the cycle side violates the girth premise.

The eight-face count comes from [FluxSplitting, §2](../../../DATG/Core/FluxSplitting.lean). The more general [SignedTransshipment](../../../DATG/Core/SignedTransshipment.lean) does not impose that count. Three rounded rows give two odd residuals per defective face. With $f\le8$ some row has at most five, thus at most four by parity. At nine the histogram $(6,6,6)$ is arithmetically possible. This explains failure of that proof alone. The rank argument already handles nine. [ExactK3](../../../DATG/Targets/Woodall/ExactK3.lean) includes three-degeneracy and a two-component peel, [MarkedRegions](../../../DATG/Targets/Woodall/MarkedRegions.lean) has unbounded cluster conditions, and [the prior planar study](../../targets/woodall/astra122_planar_woodall_k3_strike/report.md) also covers treewidth four and four feedback vertices. Its forest-peel counterexamples and the 36-vertex example in the rank file rule out using such peels universally.

[SpanningTreeFlows](../../../DATG/Core/SpanningTreeFlows.lean) gives two disjoint trees at edge connectivity four. Each tree hits every dicut, but the remainder can miss one. Perturbing a flow by signed circulations keeps divergences fixed and does not give the strict directed inequalities in (1). A sufficient all-$k$ case at connectivity $2k$ follows immediately by $k$ trees. At $k=3$, four-edge-connectivity **on the cut side** was already sufficient by Mészáros. On the cycle side, plane four-edge-connectivity excludes dual cycles of length below four in the underlying cut-side graph, a different condition. An Eulerian directed cut-side graph has no nonempty dicut. Eulerian orientation on the cycle side yields no such shortcut. In fact the next reduction shows why this case is difficult. The Lucchesi–Younger minimum-dijoin dual packs **dicuts**. Its integrality does not supply the missing simultaneous choices.


### 2.4 [Structural Dissolution] Eulerian and four-edge-connected simultaneously

**The planar three-color problem is equivalent even to its restriction to simple Eulerian orientations of four-edge-connected plane graphs.** Both adjectives here concern the **cycle side**.

Work one nontrivial strongly connected component at a time, coloring intercomponent arcs arbitrarily. Keep one representative of each parallel class. Each arc lies on a directed cycle. Sum one such cycle per arc and double the sum to get an integral circulation $m_e\ge2$. Retain every original arc $u\to v$. In a strip alongside it insert $m_e-1$ disjoint copies of the following two-terminal plane patch, sharing only their poles with the rest.

Orient the octahedron $K_{2,2,2}$ cyclically between parts. Choose adjacent poles with an arc $v\to u$ and **delete** that arc. They are on a common face. Internal vertices remain balanced and the divergence at $u,v$ is $+1,-1$, respectively. The octahedron has minimum cut four. Indeed the smaller shore has $s\le3$ vertices and boundary at least $4s-s(s-1)\ge4$. Thus a patch cut separating its poles costs at least three and a nontrivial cut keeping them together costs at least four. Patches fit in parallel since both terminals are cofacial and the direct pole edge is absent.

The resulting graph is simple, oriented, planar and Eulerian by the circulation equations. A cut splitting the original vertices separates some original adjacent pair, costing at least one plus three. A cut keeping them together splits a patch internally. There is no directed cycle shorter than three. A coloring of the enlarged graph restricts to the original **subgraph**, so it hits every original directed cycle. The reverse implication is inclusion of classes. This rules out treating simultaneous balance and four-edge-connectivity as a simplification of the unrestricted planar three-color problem. For arbitrary $k$ with same-direction parallel arcs allowed, using the multiplicities directly and scaling them gives arbitrarily high edge connectivity, preserves directed girth and again retains the original subgraph. The simple octahedral construction is specific to the girth-three question. The script checks the 62 nontrivial patch shores and all 32,766 nontrivial shores after enlarging a directed triangle.


## 3. Directed cycles with prescribed returns

### 3.1 [Structural Dissolution] Exactly what must be routed

Use [ExactK3](../../../DATG/Targets/BT/ExactK3.lean) for three disjoint cycles at minimum outdegree five. At seven any digon already works by deleting its ends. The oriented [minimal obstruction](../../../DATG/Targets/BT/AllKSevenAndHighGirth.lean) is strong, seven-out-regular and arc-dominated, with $15\le N\le129$. Here arc domination means every arc has a common predecessor. Consequently each open in-neighborhood has an induced cycle, so $\delta^-\ge g$, the directed girth, and the shadow has minimum degree at least ten. [FractionalGapRigidity](../../../DATG/Targets/BT/FractionalGapRigidity.lean) implies $2p^*>8+\eta_7$ in a failure. The Lean structure at line 2823 lists invariants. It does not assert global minimum order. I use that stronger choice explicitly below.

**[Certified Obstruction]** On an oriented ring $u_0,\ldots,u_{m-1}$ add $s\to u_i\to t$ for all $i$ and $t\to s$. There are $m$ internally disjoint forward paths. Every path hits the only cycle avoiding $s,t$. Even two disjoint spanning trees are present. Take all $su_i$ and $tu_0$, then $st$, all $tu_i$ with $i>0$, and $u_0u_1$. Thus neither large unpaired connectivity nor its conjunction with two trees guarantees this linkage. The graph does not satisfy the seven-degree hypothesis.

**[New Core Engine] Permutations on a feedback set.** Let $W$ meet every directed cycle and $R=V-W$. A packing of $j$ cycles exists iff some subset $U\subseteq W$ admits a permutation with $j$ cycles and jointly internally disjoint positive-length paths $a\leadsto\pi(a)$ with interiors in $R$. This includes a positive return for a fixed point. Cut the packing at consecutive visits to $W$ for necessity. Concatenate the paths around permutation orbits for sufficiency. A required arc can be imposed as a one-edge path. For a prescribed linkage, split starts from ends and scan $R$ in topological order. Keep the possible tuples of current path ends, starting at the prescribed starts. At each vertex skip it or append it to **one** path along an arc. Finally test each last arc to the prescribed end. Restricting a partial solution to a shorter prefix proves the recurrence, including paths with no internal vertices. This is the classical paired-path dynamic program on DAGs, used here with an outer permutation test. It is exponential in the feedback-set parameter in general. Directed width and [SPaths](../../../DATG/Core/SPaths.lean) do not remove the pairing requirement. Compressing a common interior vertex into several independently usable arcs would be unsound.

For any three-packing first check its complement for a cycle. If acyclic, its union can be used as $W$, permitting **all three** cycles to change. Keeping two fixed leaves only the third cycle as $W$. If it is a triangle $a\to b\to c\to a$, the exact two-cycle test in that remainder is just

* two disjoint private returns at two different triangle vertices, or
* a private return at $a$ and a path $c\leadsto b$, using the arc $b\to c$ to complete the second cycle, with cyclic relabeling.

All interiors are in $R$. Indeed two cycles must each use a terminal. If one uses two, replace its segment between those terminals in the direction of the triangle arc by that arc. This gives **six** tests. Testing a specified cut $b\to c$ alone means the second line for that cut. The verifier compares the six tests to exhaustive packing on 158,950 oriented systems with zero through three extra vertices and a fixed topological order outside the triangle.

**[Certified Obstruction] Minimum total length is insufficient.** In the cyclic composition of three regular five-tournaments with steps $1,2$ within each consecutive block, shortest-first with the script's tie rule gives
$$
 (0,1,3),\quad(2,5,10),\quad(4,6,11).
$$
All three are triangles, hence the sum is minimum, and the remaining six vertices induce a DAG. Keeping the first two and cutting $6\to11$ fails the prescribed linkage. Cutting $11\to4$ instead gives $(4,7,11)$ and $(6,8,9)$. This 15-vertex host is strong, oriented, arc-dominated and seven-out-regular. The obstruction is to a *specified* cut. The existential test of [the preceding study, §4.1](../astra132_core_closing_theory_quest/report.md) is intact.

**[Certified Obstruction] Even optimizing the no-entry test over every cycle fails at the smallest possible order.** In this same tournament, a vertex outside $C\cup I(C)$ must receive from every member of $C$. Every cycle contains a triangle on a subset of its vertices, by taking a shortest cycle in the subtournament. A triangle meeting more than one block meets all three, so it has no common out-neighbor. A triangle in a single block has just the next block as common out-neighbors, since each internal indegree is two. Thus there are at most five available vertices for **every** $C$. Two disjoint cycles need at least six. The verifier checks all 140 triangles, with common-out-neighbor histogram $125$ at zero and $15$ at five. Any seven-out-regular orientation has at least 15 vertices by counting arcs. This refutes the universal sufficient test on the structural host class at minimum order, even with strong connectivity, domination and regular indegrees. The displayed four-packing explains why the host is excluded by the no-packing field of the obstruction structure.

### 3.2 [Full Closure] Two disjoint cycles in each direction

For a vertex $v$ let $B^-_j(v)$ consist of vertices with a positive path of length at most $j$ to $v$, excluding $v$ itself. Define $B^+_j$ by reversal. In an oriented arc-dominated graph of positive minimum indegree, $B^-_2(v)$ contains two disjoint cycles. Choose an induced cycle $C\subseteq I(v)$, then use the external predecessors of $C$. They are nonempty by domination of an arc of $C$ and contain a cycle by [SPaths, Proposition 4](../../../DATG/Core/SPaths.lean). Both cycles lie in the ball.

If every arc also has a common successor and minimum outdegree is positive, reversal gives two cycles in $B^+_2(v)$. At girth at least five the two balls are disjoint, proving the four-packing. This holds at any degrees. For a **globally** minimum-order seven-out-regular failure with $\Delta^-\le7$, the degree sum makes all indegrees seven. The reverse is another minimum-order failure and must be arc-dominated by the out-pruned contraction argument. Thus an Eulerian global minimum must have girth three or four.

Even without global minimality, the entire girth-seven case is impossible under the listed invariants. Every in-neighborhood must be a chordless seven-cycle by the degree sum. For $u\to v$, the successor of $u$ on the cycle in $I(v)$ is an out-neighbor of $u$ pointing to $v$. Thus every $O(u)$ has internal minimum indegree one, so it too is a chordless seven-cycle. Each $u\to v$ therefore has a common successor. Larger girth contradicts the degree sum directly. The script tests both balls at every vertex in the circulants of orders 63 and 127 with steps $(1,2,3,4,8,16,32)$ and $(1,2,4,8,16,32,64)$ respectively, of girths five and seven.

**[Structural Dissolution] Two further necessary conditions.**

1. At girth at least six, cyclic out-neighborhoods everywhere also suffice, assuming the backwards result. Otherwise $B^+_3(x)$ contains no two disjoint cycles, being disjoint from $B^-_2(x)$. Choose an induced cycle $A\subseteq O(x)$. The set $O(A)-A$ is acyclic and nonempty, since each $b\in A$ has only one successor in $A$ and a cycle in $O(b)$. Take a sink $z$ of that set. Each cycle chosen in $O(b)$ must meet $A$, hence at exactly $b^+$. A cycle in $O(z)$ must meet each of those cycles and avoids $O(A)-A$ by the sink choice. This forces $A\subseteq O(z)$, impossible because some member points to $z$.
2. For a globally minimum-order failure let $L=\{v:d^-(v)<7\}$ be nonempty. Join $v\in L$ to any $p\notin L$ with $p\to v$ and $O(p)\cap O(v)=\varnothing$. Some nonempty $X\subseteq L$ must have fewer than $|X|$ neighbors. Otherwise match all $v$ to distinct $p$, delete $L$ and give each parent the surviving exits of its child. No loops or collisions arise. All surviving indegrees remain at least seven. Apply minimum order to the reversed quotient and lift a used new arc through its child. More generally partition into outward rooted trees, joining root $r$ to a different root $s$ if some vertex of the first tree points to $s$. Every packing lifts by following the root-to-tail path in each used tree. Thus no proper such quotient can have every root receiving from seven distinct other trees. This version permits internal collisions paid by genuine surplus. It is a condition on assignments of vertices to roots, stronger than individual failed contractions.

### 3.3 [Full Closure] Seven-step abelian Cayley digraphs with a local cycle

**Theorem, with a finite certificate.** Let $G$ be a finite abelian group, $S$ a set of seven nonzero elements disjoint from $-S$, and draw $x\to x+s$ for $s\in S$. If the induced digraph on $S$ has a cycle, there are four disjoint translates of **one** directed cycle. This covers every arc-dominated such graph. Indeed domination of $0\to s$ gives $-u$ pointing to both $0,s$, so $u,s+u\in S$. Thus every $s$ has an exit within $S$. Larger step sets inherit the result from any eligible seven-step subsystem.

**Reduction.** Choose an induced cycle $X=(x_0,\ldots,x_{\ell-1})$ inside $S$, $3\le\ell\le7$. Write $T$ for its vertices together with its increments $u_i=x_{i+1}-x_i$. Then $|T|\le7$. A translate intersects a given translate exactly at offsets in $X-X$, of size at most $\ell(\ell-1)+1$. Greedy choice works if $n>3(\ell(\ell-1)+1)$. Also a step of order at most $n/4$ gives four cosets of its cyclic subgroup. Otherwise the exponent is greater than $n/4$. By invariant factors $G\simeq\mathbb Z_a\times\mathbb Z_b$ with $a\mid b$, $a=1,2,3$, since the product of the factors preceding the last is below four. Orientedness gives $n\ge15$.

In a cyclic group multiply by a unit to send any chosen $x_i$ to $\gcd(n,x_i)\in\{1,2,3\}$, using unit lifting modulo a divisor. Start at the least such eligible label present after this change. In the other groups rotate to the least eligible vertex. If an increment $u_i$ belongs to $X$, then $u_i=x_i$. Otherwise commutativity gives a second incoming arc $u_i\to x_{i+1}$ in the induced cycle. Thus at each step the only possible increment from the cycle is a doubling step. At most $7-\ell$ distinct external labels may occur.

**Exhaustion.** The functions `groups`, `labels`, `translates`, `shortest_word`, `cayley` enumerate these cases. A partial vertex list stores its used vertices and increments. Reject a new vertex among old labels, a forbidden inverse, an ineligible order, a smaller eligible start, or a forced chord. A label already used as an external increment cannot become a later cycle vertex by the doubling argument. At closure explicitly retest all chords. For packing translations fix offset zero and seek three more offsets with all pairwise differences outside the difference set. When this fails try sorted shortest zero-sum words on $T$ through length seven. Every ordering is a closed walk and a repeated interior partial sum would exhibit a shorter zero-sum word. Finally enumerate all oriented eligible seven-label extensions of every unresolved $T$ and repeat the word test. No conclusion of nonexistence is drawn from failure on sorted words. Every final extension gives a positive witness.

| $\ell$ | Partial systems | $X$ alone failed | Still unresolved on $T$ | Final extensions checked |
|---:|---:|---:|---:|---:|
| 3 | 492 | 9 | 1 | 240 |
| 4 | 39,556 | 874 | 4 | 128 |
| 5 | 59,204 | 1,084 | 1 | 180 |
| 6 | 2,612 | 157 | 0 | 0 |
| 7 | 1 | 0 | 0 | 0 |

These are enumeration counts. They may include isomorphic cases. The proof reduces all orders to these bounded searches. In particular this is stronger than checking a list of sampled circulants. An arbitrary input need not admit a Cayley minimal minor.

### 3.4 [Certified Obstruction] Stress ledger

There are 283 tests on orders 15 through 40, all with four checked cycles. They include all 36 seven-step trims of the Paley tournament on 19 vertices, six cyclic compositions with regular five-tournament blocks, three interval controls, 26 seeded dominated circulants, 208 perturbation/relabeling trials, and four additional triangle-free circulants. The 280 non-controls pass strong connectivity, orientation, degree and domination tests. There are 189 trials with nonconstant indegrees. Samples can be isomorphic. The interval steps $1,\ldots,7$ at orders 15, 17 and 19 fail domination at step seven. There is no Paley tournament over a field of order 15, and the full Paley tournament on 19 has outdegree nine.

For the first shortest cycle $C$, 143 trials permit the immediate degree-five peel, 166 have two disjoint cycles outside $C\cup I(C)$, and 282 permit four successive shortest choices. The search for two cycles is exact. Fix a vertex of a shortest cycle. A packing can avoid that vertex or use an induced cycle through it, after shortening its members and possibly discarding the vertex. The search tries both cases, enumerating all chordless returns in the second. Merely branching on some vertex of a rejected cycle being unused can miss a solution covering its vertices across several cycles. The paired-path comparison also checks this corrected search on all six-vertex tests. These statistics concern the chosen cycle and tie order. They leave open a universal selection rule.

## 4. Exact triangle packing on independent fibers

Write $\nu,\tau$ for edge-disjoint packing and edge covering of triangles, with cyclic triangles and arcs in the directed case. Let $Y=\nu^*=\tau^*$ be the fractional optimum. A selected family lifts to **all** triples above each selected triangle. For full systems these are exactly the triangles of the independent blow-up $G[b]$, with $b$ clones per vertex and all edges above every base edge. No within-fiber edge is present.

### 4.1 [New Core Engine] Two independent incident labels suffice

Take integer ticket counts $m_T\ge0$ with $\sum_{T\ni e}m_T\le q$ at every edge. Give the tickets using each edge distinct slots in $\mathbb Z/q$, independently from edge to edge. Suppose at each vertex of a ticket triangle the two incident edge labels on its $b$ clones are jointly uniform on $(\mathbb Z/q)^2$, with multiplicity $h=b/q^2$. Labels are fixed per incidence, independent of which ticket asks for them.

**Exact realization.** For a ticket reserve over each of its three edges the clone pairs whose endpoint labels sum to the assigned slot. These three reserved graphs have a simultaneous decomposition into $b^2/q$ triangles. To see this, cyclically order the ticket vertices and choose freely the three outgoing labels $z_0,z_1,z_2$. The incoming labels are forced by the respective preceding edge slots. At each vertex there are $h$ clones with the specified pair of labels. Inside these three buckets use the Latin triples $(a,c,a+c\bmod h)$. Each reserved edge determines the three free labels uniquely, since its two clones give four labels and the unused vertex's two labels follow from its incident slots. It also determines one Latin triple. Thus the construction partitions the reserved edges, with $q^3 h^2=b^2/q$ triangles per ticket. Distinct tickets never compete because their slots on any common edge differ.

**Where the labels come from.**

* For directed cyclic triangles take one coordinate for every incoming incidence and a second coordinate for every outgoing incidence. Any $q$ works, with no dependence on the template degree.
* In general join two incidences at a vertex when they participate together in a positive ticket triangle. Properly color this link. For a prime $q$ and at most $q+1$ colors use the $q+1$ forms $x+t y$ and $y$ over the field. Any two give a bijection on $q^2$ points. Alternatively use a separate $\mathbb Z/q$ coordinate per link color and pad to a common dimension for arbitrary $q$. Extra equal copies are handled by the Latin step.

For any $b$ one has
$$
 \tau(G[b])=b^2\tau(G),\qquad \nu(G[b])\le b^2Y. \tag{2}
$$
Lift a cover, and in the other direction take an independent uniformly random representative per fiber. Its induced cover has expected size the lifted cover size divided by $b^2$. For packing project counts down and divide by $b^2$ to get a feasible fractional packing. If $m_T/q$ is optimal and labels exist, equality holds also for packing. Rational optima exist by finite rational linear programming. In particular every template has an explicit divisible progression realizing its fractional optimum **integrally**. Every directed template of uniform positive cyclic multiplicity $d$ on its active arcs has a full active-arc decomposition for $d^2\mid b$ by one ticket per triangle.

### 4.2 [Full Closure] Every sufficiently large fiber size, with a uniform bound

The following thresholds are intentionally coarse. They specify entire ranges including nonmultiples. No asymptotic error occurs in the conclusions.

* **Undirected.** For every simple graph with $Y>0$, choose any prime $q\ge100\sqrt Y$. Every $b\ge q^3$ satisfies $\tau(G[b])\le2\nu(G[b])$. This also holds for graph triangle subfamilies if the zero-edge conflict graph in the next paragraph is triangle-free. The full graph conclusion has no such extra condition.
* **Directed.** For every oriented graph and any selected cyclic family with $Y>0$, every $b\ge100^3$ satisfies $\tau(G[b])<2\nu(G[b])$. A stronger class reaches **$2\tau\le3\nu$** for every $b\ge q^3$, $q$ any integer at least $100\sqrt Y$, if the active arcs admit a fractional triangle decomposition. This includes all templates of uniform positive cyclic multiplicity. The unselected full directed strict inequality is already known without blow-ups. The interest of the first directed assertion is uniformity and selection. All zero-family cases give $\tau=\nu=0$.

**Uniform rounding lemma.** Choose an extreme optimal fractional packing $y$. Its support has at most $3Y$ triangles. Otherwise tight edge rows restricted to that support cannot span, since every tight edge costs one unit of incidence and the total is $3Y$. A small two-sided perturbation contradicts extremality. A link in the preceding construction has at most $3Y$ edges. A graph requiring more than $q+1$ colors contains a subgraph of minimum degree at least $q+1$ by peeling, impossible for the undirected choice of $q$. Set $m_T=\lfloor qy_T\rfloor$ and use $b'=q^2\lfloor b/q^2\rfloor$ clones. For $b\ge q^3$,
$$
 \nu(G[b])\ \ge\ (b')^2(1-3/q)Y
 \ \ge\ b^2(1-1/q)^2(1-3/q)Y
 \ \ge\ b^2(1-5/q)Y. \tag{3}
$$
The unused clones require no adjustment to the packing. The full cover still costs exactly (2).

**The undirected margin.** Here is a self-contained version of the argument of [Chapuy, DeVos, McDonald, Mohar and Scheide, §2](https://arxiv.org/pdf/1012.0372). A simple graph with $a$ edges has a cut of size at least $a/2+\sqrt{2a}/6$. Process the nonisolated vertices in random order, placing each opposite a majority of earlier neighbors. At a vertex of degree $d$ the number of earlier neighbors is uniform on $0,\ldots,d$ and odd with probability at least $1/3$. Each odd step gains at least $1/2$ above half, and there are at least $\sqrt{2a}$ nonisolated vertices.

For an optimal fractional cover $x\in[0,1]^E$, let $A,B,C,D$ consist of edges with $0<x<1/2$, $x=1/2$, $1/2<x<1$, $x=1$ respectively, sizes $a,b_0,c,d$. All positive columns are tight for the packing and its positive rows have cover sum one. Count a tight row by the prices $1/2,1,1,1$ on those four classes and zero on zero edges. Its cost is at most two, and at most one if it contains a $D$ edge. Each positive row with a $C$ edge has at least one $A$ edge. Therefore
$$
 a/2+b_0+c+d\le2Y-d,\qquad c\le a.
$$
Buying $B,C,D$ and the internal edges of a maximum cut on $A$ covers, since any remaining triangle must be entirely in $A$. This saves at least $d+\sqrt{2a}/6$ from $2Y$.

Join two $B$ edges if they complete a triangle with a zero edge. The resulting graph is triangle-free. Three pairwise incident edges form a triangle or a star. In the former case their third edges are positive, and in the latter the leaves would form an all-zero triangle. A triangle-free graph on $b_0$ vertices has an independent set $I$ of size at least $\sqrt{b_0}/2$, using a maximum neighborhood or greedy selection when the maximum degree is below $\sqrt{b_0}$. Buy $B-I,C,D$ and the internal edges of a cut on $A\cup I$ costing at most half its size. Any triangle involving a zero edge would require two half edges if still uncovered, impossible by independence. This saves at least $d+\sqrt{b_0}/4$. For subfamilies form the conflict graph using only selected rows and impose triangle-freeness explicitly.

Since $Y\le a/2+b_0/2+c+d$, some one of $a,b_0,d$ is at least $Y/4$. Using $Y\ge1$ gives $\tau\le2Y-\sqrt Y/10$. Now $10Y/q\le\sqrt Y/10$, proving the undirected conclusion by (2)–(3).

**Directed margin.** Use [the selected-family cover theorem](../../../DATG/Targets/Tuza/PotentialRoundingFortyTwo.lean) $\tau\le(42/25)Y$ for the strict result. For the three-halves assertion there are exactly $3Y$ active arcs. A cut of their simple shadow leaves a cover of size at most $3Y/2-\sqrt{6Y}/6$. Compare with $(3/2)(1-5/q)Y$. This also explains why even the weak inequality $\tau\le3Y/2$ would be insufficient by itself for nondivisible sizes. For divisible sizes with exact realization one can use that weak bound directly.

### 4.3 [Full Closure] A separate use of the nibble without cloning

Let $m$ count active edges or arcs. Here are two exact statements allowing arbitrary selections. Sufficiently large means a single degree threshold, independent of order, with dependence on $p$ only in the second statement.

* Undirected triangle multiplicities on active edges in $[7D/8,D]$ for sufficiently large $D$ imply $\tau\le2\nu$.
* Fix $p\ge3$. In an orientation whose active shadow is $p$-colorable, cyclic multiplicities in $[(1-1/(2p))D,D]$ on active arcs for sufficiently large $D$ imply $2\tau\le3\nu$.

Give every row weight $1/D$. The system is linear, since two distinct edges determine the triangle. Loads are at most one and pair loads at most $1/D$. Apply [AbsorbingNibble, line 2878](../../../DATG/Core/AbsorbingNibble.lean) with scalar score one, $H=m$, and zero trimming. With a nonempty family the lower multiplicity forces $m$ large, since triangles through one edge have distinct other edges. In the first case take error $m/24$, obtaining $\nu\ge7m/24-m/24=m/4$, while a cut covers at cost at most $m/2$ by keeping only internal edges. In the second take error $m/(6p)$ to get $\nu\ge(1-1/p)m/3$. Randomly divide the $p$ colors into two parts differing by at most one. Distinct colors land together with probability at most $(1-1/p)/2$. Buy internal arcs. This proves the exact inequalities. The argument also works from any feasible fractional packing of those masses with sufficiently small pair loads. It uses an explicit reserve in the cover cost. It does not round an arbitrary fractional cover to a perfect packing.

### 4.4 [New Core Engine] A cycle absorber, including its actual embedding

In a triangle tiling the number of covered arcs changes by a multiple of three and the covered divergence is zero. Thus the two changed objects of [abstract_absorber_completion](../../../DATG/Core/AbsorbingNibble.lean) cannot be two individual arcs. Bundle them as opposite paths.

Let $v_0\ldots v_{3s-1}$ be a simple directed cycle with indices modulo $3s$, $s\ge2$. Take fresh $z_i$, identifying all $z_{3j}$ with one another and making no further identifications. Add the arcs of the following **idle** triangles
$$
 (z_i,v_i,z_{i-1}).
$$
The **active** triangles are
$$
 (v_{i-1},v_i,z_{i-1})\quad\text{for every }i,\qquad
 (z_{3j},z_{3j+1},z_{3j+2})\quad\text{for every }j .
$$
The first group uses both spokes at each old vertex and every cycle arc. The second partitions the inner arcs, a bouquet of directed triangles. All spokes are distinct and no reverse arc occurs. The idle state covers precisely the auxiliary set, the active state that set plus the cycle. The identical proof works on forgetting directions.

Take internally private directed three-edge paths from $s$ to $t$ as left objects and from $t$ to $s$ as right objects, all with common distinct poles. For each edge of the deletion-resilient bipartite graph of #59 place a fresh copy on the resulting six-cycle. Five new vertices and 18 new arcs per switch suffice, with disjoint auxiliary resources even at the poles. After the permitted deletions activate the edges of a perfect matching and idle all others. This is an explicit simple oriented host with exact decomposition for every allowed deletion. Formally one can apply the abstract theorem with **one object per path** by bundling the active triangles incident to a path into a single tile, treating the inner triangles as separate tiles, then expanding back to arcs. Inactive tiles have only auxiliary objects. The degree bound of 120 controls incidences per path, not the degrees at the common poles.

The verifier checks every length $6,9,\ldots,60$ and a 10-by-12 incidence graph $i\sim i,i+1,i+2$ with four flexible and eight fixed right objects. Match in increasing order after two flexible deletions. Each of the six choices covers exactly $30\cdot18+20\cdot3=600$ arcs in 200 triangles. The result applies also in a larger host when these edges are reserved and the rest is tiled. There is no assertion that an arbitrary nibble leaves these paths or that an arbitrary dense host contains the reserved switches with the required interfaces.

**[Certified Obstruction] What remains on actual hosts.** On $QR_{11}$ each of 55 arcs belongs to three cyclic triples. The weight $1/3$ gives $Y=55/3$. Eighteen triangles would leave one arc in a balanced digraph, impossible. The replay checks 17 disjoint triangles, a cover of 20 and exclusion of 19 by branching on an uncovered row, using the earlier study's indexing. At $b=9$ the lift gives **1,485 packed triangles and cover number 1,620**. The test also decomposes $b=18$. For the five-wheel cone and regular five-tournament the five rows each have a private column, their shared columns form a pentagon, and $\nu=2,\tau=3,Y=5/2$. The private columns cannot be freely reassigned between rows. For a three-row chain $(012),(123),(234)$ the middle row blocks both disjoint outside rows. This is the smallest possible failure of augmentation of the singleton by a two-packing. Neither the cone nor the chain supplies the cyclic switch above. The [existing private-arc proof](../../../DATG/Targets/Tuza/OrientedTuzaThreeHalves.lean) correctly uses matching. These examples separate the hypotheses of the three arguments.


## 5. The same missing pair in two roles

Assume a loopless orientation with no directed triangle. Write $M_{ij}=O_i\cap I_j$. A diagonal has nonempty $M_{ij},M_{ji}$. Two distinct vertices in one such middle set are parallel. The two earlier hypotheses have different jobs. Parallel nonadjacency is a shortcut-count hypothesis. Prohibiting even a two-step path between parallel partners is a stronger sign-consistency hypothesis.

### 5.1 [Structural Dissolution] CH allows edges inside the middle sets

**Theorem.** It suffices that there is a trimming to outdegree $r=\delta^+>0$ in which, summed over ordered diagonal endpoints,
$$
 \sum_{ij} 2e(M_{ij})\ \le\ \sum_{ij}|M_{ij}|. \tag{4}
$$
Then $3r+1\le n$. In particular it suffices that **every diagonal middle set in the original graph induces a matching plus isolated vertices** in the shadow. Trimming cannot create a new diagonal, and that sufficient condition passes to subsets. The aggregate condition itself is imposed after trimming.

**Proof.** In the trimming let $\gamma$ count missing pairs, $U=\sum_i\gamma(O_i)$, $G$ the number of induced directed two-paths. By the [shortcut identity](../../../DATG/Core/IncidenceMoments.lean),
$$
 G=nr(r+1)/2+U,\qquad \gamma=n(n-1)/2-nr.
$$
For $n\le3r$ this gives $G-r\gamma\ge nr+U$. Only diagonals can contribute positively on the left. For their two sizes $k,l$ use $2r(k+l-r)\le k^2+l^2$. Count ordered pairs in each $M_{ij}$, retaining the same index $i$. Equal choices cost at most $G$. Distinct adjacent choices cost at most $G$ by (4). Each missing pair in $O_i$ has at most $r$ common successors and contributes at most $2r$. Thus
$$
 2r(G-r\gamma)\le \sum_{ij}|M_{ij}|^2\le 2G+2rU\le2nr^2+2rU .
$$
Equality would require $G=nr^2$, so there are no shortcuts. Every adjacent pair of out-neighbors gives a shortcut, hence the entire second $G$ allowance is then unused. This is impossible for $r>0$. The zero-degree case is immediate for nonempty graphs. A direct nibble on directed triangles cannot supply this argument. In a putative failure the triangle row family is empty. Packing two-paths instead would need to conserve their common endpoints and account for the shortcut term $U$ in the same rounding. Equation (4) gives one deterministic way to do that counting.

For unbounded examples replace each vertex of a directed square by an equally sized independent block with an internal oriented matching added. Every square projects to the full base square or stays inside a block, since a nonconstant projection with fewer than four moves is impossible. Thus the diagonal middle sets lie in one block. The script trims these graphs at sizes three through thirteen and checks that adjacent contributions actually occur. No weighted CH conclusion follows from this trimming.

### 5.2 [New Core Engine] Bipartite links for different pivot choices

Use nonnegative vertex weights, with product cost on arcs and missing pairs. Let $\beta_w$ be the minimum backward cost in a linear order and $\gamma_w$ the unordered missing cost.

Call $ir\mid j$ a **witnessed role** if for some $a,b$, $i,r\in M_{ab}$ are distinct and $j\in M_{ba}$. Do not infer the role merely from separate incidences in three unrelated squares. Assume the following hereditary conditions.

1. Parallel partners are nonadjacent.
2. Each unordered triple has at most one witnessed role, ignoring interchange of $i,r$.
3. On the open nonneighbors of each pivot $v$ construct an undirected graph $H_v$. For every $ir\mid j$ add $rj$ in $H_i$ and $ij$ in $H_r$. If $i,r$ have a two-step path in either direction also add $ir$ in $H_j$. Require each $H_v$ to be bipartite.

**Theorem.** Under these three conditions, $2\beta_w\le\gamma_w$ for all such weights. The old no-short-path regime is included. There the first two links connect a parallel partner to a diagonal partner and the third link is absent. No pair can play both roles there. Here a pair can play both, and signs are chosen **per pivot and per link component**.

**Proof.** Restrict to positive weights. For an ordered missing pair $p=(i,j)$ let $k,l$ be the two middle masses, $w_p=w_iw_j$, $a_p=(k+l)/2$, $b_p=(k-l)/(2(k+l))$ with zero at zero denominator, and $\rho_p=1-4b_p^2$. Let $p\sim q$ mean opposite diagonals of a directed square, with both orders counted. Put $S=\sum_p w_p\rho_p a_p$ and $D_0=\sum_i w_i^2w(R_i)$ for open nonneighbors $R_i$.

We need the witnessed version of the union estimate. Since $\sum_{q\sim p}w_q=2kl$, one has $S=\frac12\sum_{p\sim q}w_p w_q/a_p$. Replacing $1/a_p$ by $a_q/a_p^2$ increases the sum weakly, by pairing both directions and using $(a_p-a_q)^2(a_p+a_q)\ge0$. Bound $a_q$ by half the mass of the union of both middle sets of all $q$ incident with $p$. Endpoints of $p$ cost at most $D_0$. Each extra vertex in that union is on the **same** side of a particular $q$ as one endpoint, opposite the other. Thus it gives an actual witnessed role. Counting each extra vertex only once and canceling the two orders against the half gives
$$
 S\le D_0+\sum_{ir\mid j}w_iw_rw_j(\rho_{ij}+\rho_{rj}). \tag{5}
$$
This tightens the indexing of the generic charged-triple bound at line 3414 of the Core file.

At pivot $v$, put in-neighbors on the left, out-neighbors on the right and $v$ between. Assign a fair sign independently per connected component of $H_v$, taking opposite signs on its two sides, including a fair sign for each isolated vertex. Right means positive. If the assigned sign opposes $b_{vu}$, flip with conditional probability $|b_{vu}|$ independently given the signs. The final mean is $b_{vu}$. The margin is the cost of missing pairs across the three parts minus twice the cost of backward cross arcs. In the weighted sum of expected margins with pivot factors $w_v$, the [identity at line 2476](../../../DATG/Core/IncidenceMoments.lean) at multiplier two gives $D_0-S$ plus two contributions. A triple with one arc contributes its product weight times one minus the separation probability of its endpoints at the isolated pivot. An independent triple contributes its product weight times the sum of its three separation probabilities. This follows also by separating induced two-paths from the one-arc and independent triples. Only the negative term $-S$ needs funding.

For $ir\mid j$ put $s=b_{ji},t=b_{jr},u=b_{ir}$. If $ir$ has a two-path, all three pivot comparisons start opposite. Each endpoint flips with unconditional probability half its absolute bias. The three separations sum to at least
$$
 3-|s|-|t|-|u|\ge 2-4s^2-4t^2=\rho_{ij}+\rho_{rj},
$$
since $|u|\le1/2$ and $|s|-4s^2\le1/16$. If $ir$ has no two-path then $u=0$. At $i,r$ the sum is $2-(|s|+|t|)/2$. At $j$ condition also on the relative initial sign of the two partners. Opposite signs use the bound just proved. Equal signs give separation $(|s|+|t|)/2-\max(st,0)$ by conditional independence. The resulting $2-\max(st,0)$ also suffices. Distinct roles use distinct triples. Thus (5) pays the entire deficit. Some pivot and outcome have nonnegative margin. Recurse on the two smaller sides, where links can only lose edges. This proves the order bound. $\square$

**Strict examples.** Read $ij$ as the arc $i\to j$. The seven-vertex graph
$$
 01,\ 02,\ 13,\ 23,\ 34,\ 40,\ 15,\ 52,\ 26,\ 61
$$
has the role $12\mid4$ and the pair $12$ is both parallel and diagonal. Seven is the least order for this overlap. A role requires five distinct vertices $a,i,r,b,j$. The shared predecessor and shared successor cannot mediate between $i,r$, and $j$ is nonadjacent to both by triangle-freeness and orientedness of the squares. The two directions require two further distinct middles.

Add $45,67,74,06$ for an eight-vertex example. The only roles are $12\mid4$ and $05\mid3$ and every link is empty or one edge. This example escapes even deletions of iterated substitutions over no-short-path templates. In any top projection to such a template, a square is constant or injective, since deleting stationary steps leaves a closed walk of length at most four. If 1 and 2 are distinct in projection, the two outer squares through 0,3,4 must both be injective (a constant one forces both constant), and so is the square $1,5,2,6$, forcing the forbidden overlap. Hence $1,2,5,6$ coincide. The path $6,7,4,5$ then projects constantly and the outer square forces everything together. Thus no nontrivial such top projection exists.

### 5.3 [Certified Obstruction] More random bits cannot repair a negative maximum

A **locked pivot** uses the fixed neighbors and the margin above, with an arbitrary joint law on the others. On the cyclic composition $C_4[C_4]$ of four directed squares at unit weights the best margin is **$-4$ at every vertex**. Yet $\beta=20,\gamma=40$. The second example has square blocks $A,B,D$ of vertex weights $19,16,16$, respectively, and a singleton $C$ of weight 64. Block masses are $(76,64,64,64)$. Its exact best margins by pivot block are $(-448,-256,-768,-256)$ and $(\beta_w,\gamma_w)=(4969,10706)$. The verifier optimizes orders by subset recurrence, enumerates placements and finds a nonnegative pivot on **every nonempty proper induced subset** with inherited weights. These are induced-minimal examples, with no claim of minimum order among arbitrary hosts.

Here is the bound including relaxations. Denote cyclic block masses in pivot order by $X,Y,Z,W$ and $M=XZ+YW$. The adjacent blocks are fixed on opposite sides. Each vertex in the opposite block costs at least twice its weight times $\min(Y,W)$ in backward arcs. A pivot in a square also forces one vertex of weight $X/4$ on each side in its own block, losing at least $XZ/4$ from the possible missing credit. The internal pivot square contributes exactly zero, including the pivot's own missing pair. The opposite square contributes at most zero to an actual cut, by its four possible split types up to symmetry. Thus the maximum is
$$
 M-2Z\min(Y,W)-1_{\text{square pivot}}XZ/4 .
$$
It is attained by keeping the opposite block on its cheaper side and the one free internal partner on the other side.

For unit Gram vectors use $d_{ij}=\|x_i-x_j\|^2/4$, mean $m_i=\langle x_i,e\rangle$ for a unit handle and twice right-left mass $d_{ij}+(m_i-m_j)/2$. Fixed signs are $\pm e$. The linear terms telescope on the opposite square and its internal margin divided by its vertex weight squared is
$$
 d_{02}+d_{13}-\sum_{i\bmod4}d_{i,i+1}
 =-\|x_0-x_1+x_2-x_3\|^2/4.
$$
The pivot square has a single free sign, so its comparison remains exact. This covers arbitrary rank, complex unit vectors by realification and phase assignments using these distances. Arbitrary phases or multiple bits rounded to actual placements already face the deterministic maximum.

Even **arbitrary pair laws with shared one-point marginals**, without a Gram condition or global joint law, fail. Ignoring negative internal arcs gives at most two opposite missing pairs in the opposite square, hence at most two extra units at order 16. At order 13, pivots in $A$ face a singleton and those in $C$ can gain at most $2\cdot19^2=722<768$. For pivots in $B,D$, write $P$ for mass of the opposite square placed on its more expensive side in expectation. Dilution costs $2(76-64)P$, while the two missing pairs gain at most $16P$ by summing the endpoint probabilities of that side. Thus every bound stays strictly negative.

Finally, in $C_4[C_4]$ every open out-neighborhood is one vertex pointing to a square, and every in-neighborhood a square pointing to one vertex. Both have four maximum induced DAGs of size four. In the out-neighborhood the excluded vertex has two parents, in the in-neighborhood one. Hence [acyclic exchange](../../../DATG/Core/AcyclicExchange.lean) works exactly as stated while every locked pivot fails. A block order solves this host. The obstruction rules out the universal single-pivot implication. Half-feedback, CH and global semidefinite arguments with other objectives survive this test.

## 6. [Structural Dissolution] Two-color forest boundaries

The [planar orientation file](../../../DATG/Targets/NL/DeltaSixBelowFiveHalvesAndAcyclicSeven.lean) uses a fractional augmentation and a separate seven-color discharging result. It does not give the required two-color extension. For two forests with edge-disjoint pieces intersecting exactly in boundary vertices $B$, let $P,Q$ be their connectivity partitions on $B$. Contract each piece's tree components separately and make one bipartite incidence edge per shared vertex. The cycle rank of the union is
$$
 |B|-|P|-|Q|+|P\vee Q|.
$$
Indeed gluing identifies $|B|$ vertex pairs, keeps all edges and changes the component count by $|P\vee Q|-|P|-|Q|$. Components avoiding the boundary cancel. This gives an exact forest test for each color pair once the two proper colorings agree on the boundary. Two pairings on four boundary points have identical block sizes, but identical pairings give nullity two and different pairings nullity one. Even a zero-versus-positive example is given by two three-point boundaries each with one connected pair, using the same pair or different pairs. Directed acyclicity in a color also requires the transitive closure of the two sides' positive boundary reachability relations to be irreflexive. These tests give a state for gluing. They do not supply compatible extensions of every planar disk. I found no immediate unrestricted Neumann–Lara or new Borodin extension theorem.


## 7. Literature and scope on 30 December 2026

The following is the scope I could verify from available papers, abstracts and publication records. A recent preprint's stated theorem is identified as such. None of the finite searches here substitutes for checking another author's proof.

**Dijoins.** [Abdi, Cornuéjols and Zlatin](https://arxiv.org/abs/2202.00392) obtain one dijoin with a residual $(\tau-1)$-dijoin, the weighted packing at residue rank at most two, and the unweighted case $\rho=\tau=3$. Keeping two hits on each dicut after the first choice is weaker than splitting those hits into two further dijoins. The [connected-support results of Chudnovsky, Edwards, Kim, Scott and Seymour](https://arxiv.org/abs/1412.1415) address a two-dijoin question with prescribed support, including planar and caterpillar cases. [Abdi, Dalirrooyfard and Neuwohner](https://arxiv.org/abs/2411.13202) prove the connected-support conjecture using crossing families. These statements do not justify a third color on arbitrary support.

For prime power $q$, [Mészáros, Theorem 2 and Corollary 3](https://egres.elte.hu/qp/egresqp-15-05.pdf) gives $q$ dijoins when every nontrivial partition $\mathcal P$ has at least $(q-1)(|\mathcal P|-1)+1$ crossing edges. In particular $2(q-1)$-edge-connectivity suffices. His Lemma 6 is relevant precedent for the divisible case of §2. [Cornuéjols, Liu and Ravi, 2025](https://doi.org/10.1007/s00493-025-00159-x) give proportional packing results. [Peng and Wu, 14 December 2026, Theorem A](https://hexagonmath.org/pdf/2612.01911v1) report $\lceil\tau/4\rceil$ and explicitly leave planar $\tau=3$ open. On the cycle side [Gutiérrez, 2026](https://www.sciencedirect.com/science/article/abs/pii/S0012365X2600395X) treats 3-trees and a girth-three case of partial 3-trees. I found no verified unrestricted planar result.

**Priority caveat for §1.** [Tomás Correia's December 2026 abstract](https://aixiv.online/abs/2612.07258) claims all-rank binary and paving results, mixed decompositions and several finite-field ranges for the active matroid. I could check the abstract only. The linked full text was inaccessible in this search. I use none of those claims as a premise and cannot certify how far its prescribed or weighted variants overlap §1. The statement proved here controls the number of failing deletions of a *single restriction* and allows a prescribed independent part outside it. It would be misleading to announce a first all-rank paving result or a solution in unrestricted rank five.

**Directed cycles.** [Lichiardopol, Pór and Sereni](https://epubs.siam.org/doi/abs/10.1137/080715792) established the three-cycle case. [Bessy et al., August 2026](https://arxiv.org/abs/2608.12948) allow one arc reversal per cycle. The subsequent [Ai and Yi preprint, 22 December 2026](https://arxiv.org/abs/2612.36586) proves the exact conjecture for $k\ge10^{9000}$ and gives the sharp fractional guarantee $(d+1)/2$. Thus sufficiently large $k$ is settled. The theorem leaves the integral $k=4$ question. [Scott Schubr's archive, edition 3, 25 December 2026](https://research.luminaryoddities.org/LO-2026-0441) reports large-order transitive cases with bounded girth and a disjoint-translate argument for abelian groups with a generating triangle. The seven-step calculation in §3 requires neither a generating triangle nor large order. For the background of the DAG algorithm see the [historical discussion of Fortune–Hopcroft–Wyllie pebbling](https://arxiv.org/abs/2611.02154). The routing algorithm itself is classical.

**Triangle packing.** [McDonald, Puleo and Tennenhouse](https://arxiv.org/abs/1806.08809) already give the strict factor below two for the full directed system with positive packing, even in multigraphs. [Cooper et al.](https://arxiv.org/abs/1909.07120) give asymptotic bounds and examples approaching three-halves. The exact lifting law in §4 concerns a specified multiplicity on every base triangle and applies to selected systems. For the undirected problem compare the [2026 maximum-degree-seven result](https://arxiv.org/abs/2608.06538) and the [December 2026 general upper bound](https://arxiv.org/abs/2612.12882). Neither gives an unrestricted factor-two theorem. The square-root cover reserve in §4 uses the approach of [Chapuy et al.](https://arxiv.org/pdf/1012.0372).

**Short cycles, feedback and coloring.** [Xiang's December 2026 preprint](https://hexagonmath.org/pdf/2612.00396v1) reports finite flag-algebra certificates for thresholds above one third. [Peng and Wu, 11 December 2026](https://hexagonmath.org/pdf/2612.01193v1) refute Reed's binary half-cut statement and also give a 28-vertex example defeating the pivot partition. Their construction makes clear why a local failure does not settle the global order inequality. The two small certificates in §5 are for the specific locked-pivot objective, including the relaxations stated there. For the planar coloring context [Steiner](https://arxiv.org/abs/1907.00351) gives an equivalence with two-colorability of oriented $K_5$-minor-free graphs. The boundary check in §6 does not prove either formulation.


## 8. Lean 4.35.0 blueprint

These are proposed contracts. This study did not run Lean. The [current aggregator](../../../DATG/Core.lean) imports through `WeightedRectangles` and `Bridges`. Use explicit imports for [AbsorbingNibble](../../../DATG/Core/AbsorbingNibble.lean) and [SpanningTreeFlows](../../../DATG/Core/SpanningTreeFlows.lean). Keep the following seven modules independent. All conjecture-specific numerical searches, examples, normalization arguments and wrappers belong in the target directories.

| Proposed file under `DATG/Core/` | Definitions and theorem contracts | Proof order and existing interfaces |
|---|---|---|
| `ParityTransversals.lean` | `SparseForbidden r ℱ` on `Finset (Finset α)`, `BadDeletion ℱ x` via `PerfectPairing {y // y ≠ x}`. `card_badDeletion_le_two` assumes cardinality $2r+1$, $5\le r$, $r\bmod4=1$. `exists_prescribed_basis` concludes at least $r-1$ successful extensions in §1.2. | Import `MatroidIntersection`. Encode choices as `Fin r → Bool`. Prove parity rigidity, two-involution component classification, then the three-involution orbit parity sum. Reduce the four orbit tables to small finite types by equivalences. Finally use `FinMatroid.rank_closure`, `IsGoodMatroid` and restriction. |
| `AuxiliaryCutRounding.lean` | `binary_div_split` takes a loopless `MultiDigraph V A`, $k>0$, $f:A\to\mathbb Z$ in $[0,k]$ with divergence $k d$. Return `Fin k → A → ℤ` with entries zero or one, row divergences $d$, column sums $f$. `projected_cut_bound` returns one coloring satisfying (1) universally. | Import `CutFlow`. Induct on $k$ using `integral_flow_rounding` at the rational quotient. Use `Sum V U` for vertices and tagged parallel arcs. Prove the signed identity before minimizing over the finite nonempty set of extensions. Import `SpanningTreeFlows` for the tree implementation, proving the one-edge subtree sum first. |
| `RootedLinkage.lean` | `ReturnSystem D W σ` has one list per terminal, positive length, internal vertices outside $W$, no repeated internal vertices and disjoint interiors. `packing_iff_returnSystem` quantifies over $U\subseteq W$ and `Equiv.Perm U` with exactly $j$ orbits, counting fixed points. `scan_iff` identifies terminal tuples with routable prefixes. | Import `SPaths`, `CyclePacking` and `AcyclicExchange`. Prove the list split and concatenate lemmas with closure endpoints stored separately. Induct on a topological prefix, remembering that its last vertex occurs on at most one path. Use `arcDominated_disjoint_cycle_of_acyclic_or_induced` for the independent two-ball lemma. |
| `DisjointTranslates.lean` | For a finite `AddCommGroup G` define `DiffOffsets X` and `DisjointShifts X T`. Prove the difference avoidance equivalence, the greedy threshold $(h-1)\lvert X-X\rvert<\lvert G\rvert$, the coset alternative and the induced-cycle doubling lemma. | Use `AdditiveStructure` and `IndependentSets`. Show that a failure has bounded index of the exponent, then pass a finite group table and a verified additive equivalence to a separate checker. Special bounds on the number of steps stay outside this module. |
| `IncidenceLift.lean` | A triangle has three distinct vertices and three underlying resource keys. `UniformPorts` supplies two-label fibers equivalent to `Fin h` for each incident pair. `ticket_partition` gives pairwise disjoint lifted rows with exactly $q^3h^2$ rows per ticket. `cover_scale` and `fractional_projection` are (2). | Use an explicit equivalence between the reserved pairs on each side and `((Fin 3 → ZMod q) × ZMod h × ZMod h)`, assuming $q,h>0$. Invert the Latin coordinate missing from a pair. Count transversals of the vertex fibers for the cover statement. Use `DPCG` and rational finite linear algebra for support reduction separately. |
| `CycleSwitches.lean` | `cycle_switch` partitions a common auxiliary arc set in one state and its union with a simple cycle of length $3s$, $s\ge2$, in the other. `expand_disjoint_tiles` expands pairwise disjoint resources via a disjoint nonempty family of finite fibers. `opposed_path_completion` takes the matching hypothesis of §4.4. | Import `AbsorbingNibble`. Index inner vertices by `Option (Fin s × Fin 2)`. Prove disjointness of spoke and inner arcs using the residue of the cycle index. Tag each auxiliary set by its matching edge. Use `abstract_absorber_completion` on bundled objects, then expand. |
| `LocalSignLinks.lean` | `WitnessedRole D i r j` stores one common pair of endpoints. `PivotLink D v` is a simple graph on the subtype of open nonneighbors. `witnessed_union_bound` is (5). `bipartite_links_half` takes the three hereditary hypotheses of §5.2. | Import `IncidenceMoments` and `RepairSampling`. Reuse `reciprocal_incidence_bound`, retaining the common existential witness. Pick a two-coloring on each component, then a product measure on component signs and independent vertex flips. Prove the marginals, the three separations and the bound by `sum_expectedMargin_eq`, `exists_nonneg_pivotMargin_of_sum_expected` and `weightedFAS_le_of_hereditary_pivotMargin`. |

**Specializations.** In `DATG/Targets/Woodall/` transport the prescribed-basis conclusion to `HasGoodBasisComplement` and use the existing normalized packing implication. Keep the octahedral patch separate, with a plane embedding certificate for each insertion and the restriction map on directed cycles. In `DATG/Targets/BT/` specialize the three-terminal test, the two balls and the additive-group table. In `DATG/Targets/Tuza/` instantiate the lift with incoming and outgoing labels or finite-field linear forms, and apply `vector_score_rodl_nibble_asymptotic` on the subtype of active columns. In `DATG/Targets/CH/` use the unordered missing-pair convention throughout. Equation (4) needs only a refinement of the existing common-index count. The forest state can use `ProfileAutomaton` with a partition join and a positive reachability relation. It needs no new extension axiom.

**Verification order.** The shortest path to a useful formal result is the binary divergence split, followed by the constructive ticket equivalence. For §3.3 prove a checker lemma for a search prefix. Every legal completion must either have a displayed witness, have a smaller equivalent representative, or occur among the children. The checker's soundness must include the pruning lemmas, the unit normalization and coverage of invariant factors. Check bounded chunks by `decide +kernel` only where feasible. A table of final counts cannot discharge completeness. The parity proof in §1 needs no large search. For a future implementation check one file at a time with `lake env lean path/to/File.lean`, require zero warnings, and inspect `#print axioms` for the public endpoints against `propext`, `Classical.choice` and `Quot.sound`. No proof holes, native decision oracle, new axioms or automatic CI are needed. No Lean files or build artifacts were written here.

## 9. Reproduction and limits

From the repository root run

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/core/astra133_core60_closing_theory_strike/verify_astra133.py
```

The script is self-contained. It uses integers, fractions, finite sets and bit masks, with fixed seeds for stress samples. Assertions must be enabled. The checks include 3,640 signed color and shore identities with movable auxiliary hubs, the finite additive search, exact cycle and cover witnesses, and a separate computation of the pivot expected margin directly from joint placement probabilities and from triple charges on 160 weight assignments. The latter includes zero weights. The repository audit passed with exit code zero, zero warnings, zero float or complex literals, zero raw division operators and no bytecode cache. It checks arithmetic syntax and executes the program. Infinite-family arguments, graph embeddings, citations and the reduction from arbitrary abelian groups to the bounded tables remain mathematical arguments in this report.

**Remaining proof obligations.** On the cut side there is no construction of a cheap auxiliary network for every normalized input, and no universal removable-basis argument for strict dense collections of nonbases. On the cycle side the return permutation is exact, but its existence at seven exits in a general digraph is still missing. For triangle covers the arbitrary-host difficulty is obtaining an absorbable leftover in the actual host. For feedback orders the obstruction is already present before optimizing a probability distribution at one locked vertex. A more general proof must allow some other first move or carry a deficit from a pivot into the subproblems.

