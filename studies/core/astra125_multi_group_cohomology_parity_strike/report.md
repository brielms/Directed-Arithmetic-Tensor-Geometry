# Directed Arithmetic Tensor Geometry · Study 125

## Three marked regions, signed cut capacities and rooted extensions

This study builds on [Study 124, Part 3](../astra124_datg_vision_quest_synthesis/report.md) and [Study 122, §§6, 8–10](../../targets/woodall/astra122_planar_woodall_k3_strike/report.md). The results below are mathematical deductions relative to those baselines. The [exact replay](verify_astra125.py) supplies independent finite checks. No new Lean compilation, global conjecture resolution or publication priority is claimed.

### Main results

* **Three separated marks.** In a simple 5-connected sphere triangulation suppose three vertices at pairwise distance at least five meet every transitive face. Assume every chordless pentagon through a mark has a side with just one interior vertex. Then there are exact three orders and **one** coloring off the marks extending every simultaneous two-color prescription. Spokes can have arbitrary directions. The new case is three nonzero group residues. A sharper, directly testable condition replaces both the connectivity and pentagon hypotheses in §3.
* **Unboundedly many nonzero groups.** An integral transshipment on the dual of the ordinary graph controls the first orientation, including prescribed reversed edges. A second, strictly positive cut test controls its acyclicity. The construction works at all multiplicities of neutral pairs and triples. We give 5-connected triangulations with arbitrarily many residue-one triples, mixed spokes and unbounded separation. The same first orientation gives both conclusions.
* **Three close marks.** Three marks inducing a connected graph suffice for integral dicoloring. For orders we cover triangles, directed paths and the additional path cases in §7.3. One may add plane edges among the marks. For a marked triangle **every exact rooted profile** extends, and separately **every nonconstant two-color prescription** extends. No bound on the number of defects is needed. The order construction also gives a graph-theoretic sufficient condition using two maps to the directed triangle.
* **A different residual split.** At most eight individual defective faces anywhere suffice for exact orders. A fixed first choice with at most four odd residual faces always splits. Six odd faces are a sharp obstruction for a fixed choice, even in a simple plane example admitting a successful change of the first orientation.
* **Coloring without a first peel.** On triangulations with $N$ transitive faces and shortest separating directed cycle length $g$, the condition $N+\lfloor N/3\rfloor<2g$ suffices for integral dicoloring. In particular both problems have positive answers for at most four defects on any triangulation, five on 4-connected ones and seven on 5-connected ones. Every integral result here transfers to the three ES-QK bounds in §9.
* **Sharp barriers.** We give the exact height criterion for any number of marks. Three marks can resist all switches, even at arbitrary separation. On Study 124's 16 vertices even unrestricted ordinary parity with the two period bounds is impossible, and universal precoloring itself fails. A smallest example in a specified 4-connected square-rim class has 18 vertices. Neither is a counterexample to exact orders or ordinary dicoloring.

The unrestricted three-arbitrary-face Woodall statement and the unrestricted three-mark dicoloring statement are left open here. The theorem for close marks is rooted where stated. The separated theorem makes no arbitrary root prescription, a material distinction for Study 122 §10.1.

## 1. Conventions and the two budgets

Let $D$ be a finite connected orientation on the sphere. The joint results use simple graphs. The cut and signed-walk arguments allow parallel arcs with the same direction, keeping edge identifiers. Put $G$ equal to its left-to-right dual. For a dual vertex (primal face) $v$ let $d_v=d^+_G(v)+2d^-_G(v)$. A loop contributes three. Defects have $3\nmid d_v$, equivalently a nonzero sum of signed boundary steps modulo three. On a triangulation these are the transitive faces. For a shore $X$, $i(X)$ counts internal edges, $k(X)=d(X)-3i(X)$ counts outgoing edges once and incoming edges twice. In the absence of primal loops and digons, $k(X)\ge3$ on proper nonempty shores. Mixed cuts give this immediately and a dicut gives a balanced nonempty primal directed edge set.

Give each arc $uv$ a bit $c$, obtaining $H$ by reversing its ones. In the forward and reverse traversal directions respectively the costs $(K,A,R)$ are
\[
 (1,1-c,c),\qquad(2,c,2-c).
\]
Here $A$ counts agreement with $H$ and $K=A+R$. If $a$ is the outdegree vector of the corresponding reorientation of $G$, the left shore of a simple traversal satisfies
\[
 K=k(X),\quad A=a(X)-i(X),\quad R=d(X)-a(X)-2i(X).
 \tag{1}
\]
Every internal edge cancels. Conversely a cut oriented with its shore on the left splits into such traversals by pairing arrivals and departures in the rotation. This also works for shores with several boundary components. Backtracks cost $(3,1,2)$ and splitting at repetitions handles general closed walks. These are the period identities of Study 124. In particular the reversed direction of a circuit of length $n$ has cost $3n-K$.

An **exact triple** consists of three linear orders giving each arc two forward votes. Label each arc by its unique dissenting voter. Reversal of any one label gives a DAG, and conversely take topological orders of three such reversals. In the dual these are three strong flips, since a dicut in a changed dual would give a primal dicycle and conversely. The classes therefore meet every original dicut. This gives the cut-side statements on taking the inverse plane dual, under the minimum dicut hypothesis three, with the simplicity assumptions of each theorem imposed on that inverse dual. Dual loops may be restored freely. For the order-only results parallel copies in the primal can also be treated by repeating their comparison when the hypotheses survive simplification.

We recall the splitting rule for later use. Write $S$ for the marks, $O=V(D)\setminus S$. If $R$ is even on ordinary closed traversals, path integration modulo two gives $c_{uv}=p(u)\mathbin{\rm xor}p(v)$ on $O$. Set the first class to the zeros, so its reversal gives the reverse of $H$. For voter two retain the zeros and direct ones out of ordinary bit zero and into ordinary bit one. The endpoint rules agree. Voter three reverses these ones. Free edges between marks may be directed arbitrarily for voter two. A segment with no internal mark directed in either of the last two voters uses at most one one-edge, since zero edges keep the bit and a second one would require the opposite bit. Its $R$ equals the number of ones. Thus $A\ge1,R\ge2$ on positive closed traversals and $R>t$ on simple traversals through $t\ge2$ marks suffice. Equivalently for the **link test** it suffices that links between distinct marks given by walks of $R\le1$ form a DAG. The link test is sufficient for splitting. Its exact switchability is a separate question (§6).

## 2. A prescribed ordinary period and its exact cost

### 2.1 Delete the stars first

For now $S$ is independent and covers the defects. Contract in $G$ all edges dual to the spokes (edges incident with $S$), deleting those edges, retaining all other edges, even new loops. Call the resulting multigraph $L$. All faces at any one mark become one vertex by rotation. If marks share a face their groups merge. This is important in nontriangular maps. We work with the resulting groups, adjoining the remaining faces as singletons. Each ordinary circuit puts whole groups on either side. The dual cut of a union of groups uses only ordinary edges. Conversely the preceding circuit decomposition of such a cut uses only ordinary vertices. No connectedness of $D[O]$ is required.

Let $b$ be the load on $L$ with inherited directions. On a group $U$ it is $d(U)$ less three per deleted spoke there. Consequently $b$ has the same residues. We specify integers
\[
 e_U\equiv-b_U\pmod3,\qquad e_U\equiv0\pmod2,\qquad
 \sum_U e_U=0,\qquad a_U=(b_U+e_U)/3 .
 \tag{2}
\]
Usually take $e_U=0$ when $3\mid b_U$. Adding back one tail per deleted edge recovers the original group counts. On every ordinary traversal with left groups $X$ the target identities are exactly
\[
 3A=K+e(X),\qquad 3R=2K-e(X).
 \tag{3}
\]
In particular $R$ is even, and the necessary and sufficient budget for this traversal is
\[
                 3-K\ \le e(X)\ \le 2K-6.                  \tag{4}
\]
Use both traversal directions. For example a negative error of four at $K=4$ gives **zero** $A$. A directed triangle has $K=3$ or $6$ and cannot carry a single nonzero residue. A **transitive** triangle at $K=4$ is dangerous as well as a directed square. For $|e(X)|\le4$ and $K\ge3$, $R$ is a positive even integer and the only possible failure is $(K,e)=(4,-4)$, by integrality. This corrects the triangle diagnosis in the question.

For residue 1 the two nearest allowed errors are $2,-4$, for residue 2 they are $-2,4$. The two values for one residue have the **same** required residual parity and differ by two units of degree. A mixed pair takes $2,-2$. Three equal residues take $2,2,-4$ or the negative. The maximum over arbitrary subsets of the absolute error equals $B=\sum e_U^+=\tfrac12\sum |e_U|$. With $a$ groups of residue 1 and $b'$ of residue 2 the smallest such worst-case bound is
\[
 B=2\min(a,b')+4|a-b'|/3.                                  \tag{5}
\]
Indeed pair opposites, then group the remaining equal signs in triples. For the lower bound, if $a\ge b'$ use $2e^++e^-\ge4$ on residue one and $\ge2$ on residue two, where $e^-=\max(-e,0)$. Summing gives $3B\ge4a+2b'$. Reverse signs in the other case. This argument allows arbitrary larger roundings and nonzero corrections at neutral groups. Formula (5) is a subset bound. Embedded circuits need not realize the worst subset.

If every ordinary circuit splitting charged marks has length at least $L_0$, then $B<L_0$ suffices for (4), using parity for $R$. More precisely the lower test is $K+e>0$ and the upper test $2K-e>0$, by the divisibilities. At fixed group count $k$, (5) gives the threshold by the two residue counts, uniformly $B\le4k/3$. Thus at girth five one can absorb any three or four groups in this **ordinary** test (four must be two of each). At girth four the bound four can tie. For general $L_0$ the count criterion is $2\min(a,b')+4|a-b'|/3<L_0$. These bounds alone say nothing about a partially cut marked star.

### 2.2 Exact realization with a reserved set

Fix ordinary arcs $F$ required to have $c=1$. For any ordinary traversal put $B_F$ equal to the number of its backward steps on $F$. On a shore use the incoming $F$-edges instead. Then the exact extra feasibility condition is
\[
             Q_F(X)+e(X)\ge0,\qquad Q_F=k_L-3B_F.          \tag{6}
\]
Indeed on $F$ the reversed tails are fixed. Subtract these tails from the demand in (2) and delete $F$. A remaining integer vector $z$ is realizable precisely when its sum is the remaining edge count and $z(X)\ge i_{L-F}(X)$ for all $X$. Necessity is counting. Starting with arbitrary tails, reverse a path from a vertex of excess to one of deficit. If none exists the reachable shore from an excess has no outgoing edge, hence its sum of present outdegrees is its internal count and exceeds its demand, impossible. Each reversal reduces total excess by one. Substitution gives (6), including singletons, without assuming nonnegativity in advance. As (6) adds over boundary circuits, one may use simple ordinary circuits alone. In particular no assertion about simultaneously rounding three rows outside their boxes is needed.

### 2.3 Protecting every return through marks

Here is an exact way to impose the other budget. Give the marks distinct positions $1,\ldots,s$ and assign each ordinary vertex a gap $0,\ldots,s$. An arc from mark $i$ to an ordinary vertex requires gap $\ge i$, an arc into that mark requires gap $<i$. Put in $F$ every ordinary arc going to a strictly earlier gap.

**Theorem 1 (ordered gaps).** For prescribed errors (2), an ordinary orientation with (4), ordinary parity, and, on restoring every mark as a source of $H$, $R>t$ on every simple traversal through $t\ge1$ marks exists exactly when (4) holds on ordinary circuits and some admissible positions and gaps satisfy (6). In this equivalence the orientation must realize the prescribed group totals. Such a witness gives exact orders and the robust dicoloring of Study 124.

**Proof.** For a marked traversal of length $n$ with $b_-$ backward steps, two spokes per visit give exactly one $A$ per visit. Thus
\[
 A\ge t,\qquad R=t+b_-+
 \#\{\text{ordinary steps against }H\}.                     \tag{7}
\]
Equality $R=t$ is possible only for a directed $D$-cycle whose ordinary arcs all have bit zero. Let $J$ consist of all spokes of $D$ and its ordinary zeros. Ordinary zero cycles already contradict (4). Hence the remaining condition is exactly that $J$ be a DAG. A topological order supplies the positions and gaps. Conversely a cycle in $J$ through a mark must increase strictly past a mark and never decrease, impossible. Equation (6) realizes the chosen gaps. Formula (1) gives the budgets, and the splitting rule gives the orders. A monochromatic directed cycle for any extension of $p$ would be in $J$. This proves the theorem. $\square$

For coloring alone one may drop $A\ge1$ on ordinary circuits, retaining (6) and $R\ge2$ there. The same proof colors, though the first reversed class may now contain a cycle. This distinction is realized in §5.

**Two gaps.** Put all marks in a single block. Take $P\subseteq O$ containing every out-neighbor of a mark and no in-neighbor of a mark. Put $O\setminus P$ before the block and $P$ after. This is automatically possible at distance three or more. Here $F$ is all arcs $P\to O\setminus P$. On a step $x\to y$ of a traversal, set
\[
 q(x,y)=K(x,y)-3{\bf1}_{\text{backward on }F}
                  +{\bf1}_P(y)-{\bf1}_P(x).                \tag{8}
\]
These nonnegative lengths sum to $Q_F$ on closed traversals. They vanish in both directions exactly on $F$. On a same-side edge they are $1,2$, and on a crossing arc outside $F$ they are $2,1$ in forward and reverse order. Give each dual edge both directed capacities, using the step whose left-to-right crossing goes in that direction. Thus $Q_F$ is an ordinary outgoing capacity. Integral flow of divergence **$-e$** exists precisely under (6). To see sufficiency, connect a source to positive supplies and negative supplies to a sink, use integral residual augmentations, and, if flow is short, take the reachable cut to contradict (6). Necessity follows by summation. This is a signed transfer of demand before realization. Replacing the original $d$ in the definition of $K$ would invalidate (3).

## 3. Beyond two groups

### 3.1 Neutral clusters and a sharp local test

Partition the charges into neutral clusters with errors summing to zero on each, for example the pairs and triples of §2. For a circuit $C$ let $B(C)$ be the sum of the positive masses of just the clusters split by $C$. One may replace each summand by the absolute error of its actual portion. Then
\[
 |3A(C)-K(C)|=|e(X)|\le B(C).
\]
This is an equality formula followed by a worst-case estimate. A circuit between whole clusters incurs no error. Inside a cluster even perfect balance at its parent supplies no control beyond its actual partial sum. The sufficient conditions
\[
             K(C)>B(C),\qquad Q_F(C)\ge B(C)                \tag{9}
\]
on circuits splitting clusters (and $Q_F\ge0$ elsewhere) prove both conclusions. Checking the signed versions (4),(6) can be much stronger. For example edge-disjoint dual unit paths in the required directions that respect (8) suffice for the transport test. For a tree of clusters send across each parent edge the sum of the supplies below, in its signed direction. Conservation follows by subtracting the children. Route these amounts in the capacitated dual, with total directed usage on each edge at most its capacity, allowing opposite uses to cancel first. This proves (6) at every depth. The converse flow splits into unit paths and cycles by following positive arcs and deleting circuits. There is no prescribed pairing in that converse. Ordinary undirected $T$-join parity by itself lacks the signed amounts and capacities. After (2) the **integral** degree change relative to a previous integer row has the required parity change at precisely its odd residual groups. Reorienting the differing edges between the two realizations gives paths and cycles with this boundary modulo two. At the scale of (8) the charges are in thirds of a degree, so they must not be confused with these unit degree changes.

A convenient primal packing for (9) uses, for each split cluster, routes between opposite marks. A simple ordinary curve separating the ends meets each path in a vertex. If the paths have distinct interiors, and each interior vertex used is incident to no $F$-edge, charge its outgoing step around the curve. This pays one in both $K$ and $Q_F$. One additional distinct vertex per split cluster gives strictness in $K$. Section 5 realizes this for arbitrarily many triples. These are conditions on how the clusters sit in the map. Merely increasing the distance between groups does not force them, even for a single triple.

For three nonzero residues reverse all arcs if necessary so the three residues are 1. Reversal negates the residues and preserves the target conclusions by reversing the orders. Choose a donor $s$ with error $-4$, the others $+2$. On a splitting circuit the possible errors are $\pm2,\pm4$. Since $Q_F\equiv K\equiv-e(X)\pmod3$ and $Q_F\ge0$, (6) can fail **only** at
\[
                 e(X)=-4,\qquad Q_F=1.                     \tag{10}
\]
The other failure is $e(X)=-4,\ K=4$ in (4). These two exclusions are necessary and sufficient for this two-gap donor, with no connectivity hypothesis. Reversing all arcs for residue two also reverses which traversal direction is tested. With no forced edges (10) is impossible. For a mixed pair the gap test is automatic, regardless of the other neutral groups. If several triples share a bottleneck the correct test is the full signed sum in (6), not the individual tests run in isolation.

### 3.2 A connectivity theorem with arbitrary spoke orientations

**Theorem 2.** In a simple 5-connected plane triangulation let three marked vertices meet all transitive faces. Suppose their pairwise distances are at least five, and each induced five-cycle containing a mark has a side with a single interior vertex. Then exact orders, three dual strong flips and one ordinary coloring extending every prescription hold.

**Proof.** At most two nonzero groups are covered by Study 124 or the two-gap pair test. Otherwise normalize to residue one. Take $P$ to be precisely the out-neighbors of marks. An ordinary circuit splitting marks has length at least five, so (4) holds. Every triangle is facial and there is no chordless square. Indeed a separating cycle of length at most four would give a vertex cut, and a square with empty side is triangulated.

We claim that a splitting ordinary circuit of length $Q_F=1$ separates a **single** mark having exactly **one transitive incident face** from the others. All but one of its edges are zero edges of (8), hence alternate between $P$ and its complement and point from $P$ to the complement. Consecutive $P$ vertices along this zero path have a common intermediate vertex. Their adjacent marks are at distance at most four, hence coincide, say at $v$. Every $P$ vertex on the circuit occurs on the zero path and has this same unique mark neighbor. There are at least two such vertices since the length is at least five.

For a zero subpath $p,x,p'$ between consecutive $P$ vertices, $x$ is adjacent to $v$. Otherwise $v,p,x,p'$ forces the chord $pp'$. Then the ordinary facial triangle $p,x,p'$ has two arrows entering $x$, impossible. Thus $x\to v$ and the two triangles at $v$ along this path are directed. These successive triangles form a consecutive fan in the link of $v$. Take the maximal part of the zero path from its first $P$ to its last $P$. It has positive even length. The remainder from the last $P$ back to the first has length $1,2$ or $3$. Write its ends $p,r$ in traversal order. Adding $vp,vr$ gives a simple polygon $W$ of length $3,4$ or $5$. Its side containing the open fan path has at least one vertex.

For length five the remainder is $p\to x\to y\leftarrow r$ since the unique unit step is the middle same-side edge. A chordless $W$ would have a one-vertex side. Its vertex must see every boundary vertex by triangulation, and is ordinary by distance from $v$. The adjacent triangles there on $px,xy$ cannot both be directed, since the shared spoke at $x$ would have to point both ways. Thus the pentagon has a chord. A chorded pentagon cannot separate in a 5-connected triangulation. Its chord cuts one side into a triangle and a quadrangle and any vertex there with another across the pentagon gives a smaller separator. In all cases the side of $W$ away from the open fan path is empty of vertices.

For clarity, the following is the complete count in that empty polygon. All interior diagonals from $v$ to intermediate vertices go **into** $v$, since they are outside $P$.
* On one edge the face at $v$ is transitive as $v$ sends to both ends.
* On two edges the pattern is $p\leftarrow x\leftarrow r$ by (8). Without $vx$ there is just the face at $v$ on $pr$. With $vx$ exactly one of the two faces at $v$ is transitive.
* On three edges with both $vx,vy$ present the middle face at $v$ is transitive and the outside two are directed. With only $vx$ the ear at $y$ would have two incoming edges. With only $vy$ the directed ear at $x$ forces $y\to p$, leaving just one transitive face at $v$. With neither diagonal the unique face at $v$ is again on $pr$.

The empty polygon and the fan form a disk with boundary the original circuit, containing just $v$ in its interior. They use the two opposite sectors at the spokes $vp,vr$. This also proves that all incident faces at $v$ have been counted. The claim follows.

There must be a mark with at least two transitive incident faces. Otherwise at most nine vertices see any transitive face. At every other vertex the spokes alternate in and out around its rotation, so its degree is even and at least six. With minimum degree five this contradicts $\sum_x(6-\deg x)=12$ from Euler's formula. Choose such a mark for the donor. A shore of error $-4$ contains just this donor among the three, which contradicts the claim if (10) occurs. Theorem 1 finishes the proof. $\square$

The local hypothesis can be reduced to the absence of a chordless pentagon $v,p,x,y,r$ of the specific directed pattern in the proof with $v\to p,v\to r$. In particular (10) needs no enumeration of all long separating circuits. Contract the zero edges of (8) for distance purposes, keeping track of the side of a lifted cycle if using the exact signed test.

## 4. A second split for orders without ordinary parity

Use the three integral rows of [`crossing_supermodular_box_int_decomp`](../../../DATG/Core/MatroidIntersection.lean) as in Study 124 §3.4. On the proper nonempty shores the supermodular lower function is $1+i$, with total $m$ and coordinate boxes floor and ceiling of $d/3$. Internal-edge indicators are supermodular and (1) gives the threefold dilation. Thus $a_0+a_1+a_2=d$. Each row realizes a strong orientation, and the other two rows ensure $R\ge2$ on **all** proper shores. We first fix any orientation $H$ with these two budgets, even without boxes.

### 4.1 An exact flux criterion

On the dual take $M$ to consist of the bit-one edges, $Z$ of the zeros oriented **opposite** their original dual direction. Write $q(X)=|\delta_M(X)|$ and
\[
                r(X)=q(X)+2|\delta_Z^+(X)| .
\]
This is $d(X)-a(X)-2i(X)$ by counting crossing contributions. Let $T$ be the odd vertices of $M$, equivalently the odd coordinates of $d-a$. An orientation of $M$ for voter two has divergence $w$ (out minus in). The other voter takes the opposite orientation of $M$. Both use the original zeros. The two counts **entering** a shore are $(r(X)\pm w(X))/2$. Hence a fixed choice splits iff there is an integer $w$ with
\[
 w(V)=0,\quad w_v\equiv\deg_M v\pmod2,\qquad
 |w(X)|\le q(X),\qquad |w(X)|\le r(X)-2                     \tag{11}
\]
on all proper nonempty shores. For sufficiency orient $M$ with outdegrees $(\deg_M+w)/2$ by §2.2, since subtracting the internal count leaves $(q+w(X))/2$. This explains why a solution of the last inequalities alone need not lift.

**Theorem 3.** If $|T|\le4$, (11) has a solution taking values $\pm1$ on $T$, zero elsewhere. Consequently at most eight individual defects anywhere suffice for three strong flips and exact orders.

For zero or two terminals choose balanced signs. On an odd shore $r$ is odd and at least three and $q\ge1$. Even shores have zero discrepancy. For four terminals the only additional risk is a two-two partition with signs constant on each side. There are three candidate partitions. Shores with $q=0$ forbid at most one, since each component of $M$ has an even number of terminals. Shores with $r=2$ forbid at most one more. Indeed two distinct such partitions cross on the terminals, so submodularity of the directed cut $r$ gives $4\ge r(X\cap Y)+r(X\cup Y)\ge6$, since both terms are odd and proper. Choose a partition left over. This proves (11). Each nonintegral box coordinate has odd residual in exactly two of three rows. Every integral one is even in all three. With $N\le8$ some row has at most $\lfloor2N/3\rfloor\le5$ odd vertices, hence at most four by parity. This proves the theorem. $\square$

### 4.2 The six-terminal boundary

The following refinement describes exactly the failure of the **unit-sign** version of (11) at six terminals. Pair odd vertices by edge-disjoint trails of $M$, obtaining a perfect matching $Q$ on $T$. One construction joins all odd vertices to a hub in each relevant component and cuts an Euler circuit at the hub. Alternating signs on the ends of each pair ensures $|w(X)|\le q(X)$ by counting separated trails.

Call two terminals a constrained pair if they form the smaller terminal side of an $r=2$ cut. Such pairs form a matching $P_0$. Two overlapping distinct pairs would give crossing tight shores with odd intersection and union regardless of the chosen tight sides, contradicting submodularity as above. Alternate signs on the paths and even cycles of $P_0\cup Q$. Now no $r=2$ cut fails. The only remaining risk is an $r=3$ cut with three like-signed terminals on one side. If $P_0$ is nonempty, such a cut separates the ends of each constrained pair. Uncross against its $r=2$ witness. If the witness contains two terminals, the intersection has one and the union four. Their bounds are three and two, so equality forces a new constrained pair in the complement of the union with like signs. If the witness contains four terminals the intersection has two and the union five, forcing a like-signed pair in the intersection. Both are contradictions.

If $P_0$ is empty, choose one tight side of size three in terminals per forbidden $r=3$ bipartition. Two different chosen triples cannot meet in two terminals. Otherwise intersection and union would be even with two and four terminals, both of cost at least four. They therefore meet in one. No unordered pair occurs twice and each terminal lies in at most two triples (each appearance consumes two other terminals). There are at most four triples. A given $Q$ permits four sign partitions up to global reversal. If all four are forbidden, they determine $Q$ uniquely, since its pairs are exactly those always separated by these partitions. If one component has four or more odd vertices a different trail pairing exists. In the hub decomposition the trails cover the connected component, so two trails meet at a vertex and exchanging their suffixes changes the pairing. Thus failure occurs exactly when the odd vertices lie in three distinct two-terminal components and all four transversal partitions are forbidden. In that case the component equations force the pairing. This classification is for unit signs. General (11) also permits nonzero even entries.

**Sharp plane obstruction for unrestricted (11).** Use dual vertices $(A_i,U_i,v_i,B_i)=(4i,4i+1,4i+2,4i+3)$, indices modulo three. The $H$ directions of $M$ are $A_i\to U_i,\ v_i\to U_i,\ v_i\to B_i$. The arcs of $Z$ are the two length-two paths from $v_i$ through $A_{i-1}$ and $B_{i+1}$ respectively to $U_i$. The input dual reverses both displayed lists, while $H$ reverses only $Z$. A coherent rotation is specified by the faces
\[
 (v_i,A_{i-1},U_i),\quad(v_i,U_i,B_{i+1}),\quad
 (B_{i+1},U_i,A_i,v_{i+1}),
\]
and $(1,8,9,4,5,0),(2,7,6,11,10,3)$. These give sphere links, with distinct face pairs across edges. The primal is simple. The load and first outdegree repeat $(5,4,8,4)$ and $(2,2,2,1)$. The three diamonds are strong in $H$ via the chord and both return arms, with inter-diamond edges connecting cyclically. The verifier checks all 4,094 shores for $r\ge2$. Thus even the remaining two box rows exist, by the same decomposition with multiplicity two.

On the $U_i$ singleton and the complement of the $v_i$ singleton $r=2$, forcing zero divergence there. Each $A_i,B_i$ has degree one in $M$, hence opposite signs within each path. Assign the following subset labels in vertex order, writing digits for elements.
```
12 124 4 34     13 123 2 24     14 134 3 23
```
Each coordinate upset (vertices whose label contains that digit) has no outgoing $Z$ and crosses exactly one edge per path. These four $r=3$ cuts give all four transversal partitions. This rules out **every** split of the frozen first choice, minimal in odd-terminal count by Theorem 3. Reversing the dual $H$ triangle $(2,1,8)$ changes that verdict. In lexicographic order of input dual arcs a checked strong-flip word is `020011000210022002102`, where class zero is the new agreeing set. This failure is about a particular first choice.

## 5. Constructions and separations

### 5.1 A family with arbitrarily many equal-residue triples

Use a cylinder with vertices $(i,h)$, $i$ modulo its circumference and $0\le h\le H$. Orient steps by $(1,0),(0,1),(-1,-1)$ when present, with the elementary triangles as cells. All cells are cyclic. In each block take two such cylinders of circumferences 13 and 14 with $H=12$ or larger. Cone each bottom row to its own mark. Identify the two top directed paths $0,1,2,3,4$ pointwise, drawing the disks on opposite sides. The complementary top arcs form a polygon. Cone it to the third mark. Give each bottom mark just one outgoing spoke, to index 1. At the top the only outgoing spoke goes to the common index 4. All other spokes point in. The two bottom rim sums have opposite orientation conventions, so in suitable sphere sense they have residues $13,-14$, both 1. The top is also 1 by cancellation. All unmarked faces are cyclic.

Chain $r$ blocks. In the first cylinder of block $j$ and the first of block $j+1$ remove the open stars of $(2,8)$ and $(2,4)$ respectively, for each successive pair. Identify the six-rims by reflection $k\mapsto-k$ on the cyclic offsets
\[
 (1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1).
\]
Rim directions alternate, so the reflection respects arrows and the sphere senses agree across blocks. The holes are disjoint. At $H=12$ this gives $349r-8(r-1)$ vertices. To make all separations grow take $H=3h$ and the two hole heights $2h,h$ with $h\ge4$. Every path from a pole to a gluing rim in its block has length at least $h$, by height. Paths between poles inside the unglued block must reach the top row when they change halves or reach the top cone. Thus the minimum distance tends to infinity with $h$.

Here are details of connectivity. In a single cylinder a circuit of length at most four lifts to the triangular strip. The only triangles are cells. In four steps all steps must cancel in opposite pairs, since the three direction coefficients of a closed walk in the three given directions agree and a nonzero common coefficient would require three steps plus an even remainder or at least six steps. A simple square is a parallelogram with a diagonal. A cone creates only facial triangles and no induced square since the rim is chordless and off-rim vertices other than its pole see at most two consecutive rim vertices. This applies to the top polygon too. Internal vertices of the identified path see at most one endpoint of the complementary arcs, and vertices in the next row see only consecutive top indices. A short cycle using both halves away from the shared path would require two two-edge detours between nonconsecutive vertices of that path. Neither side has such a detour. The same argument applies at each six-rim. A chord there would have given a nonfacial triangle at the removed center, and an exterior common neighbor of nonconsecutive rim vertices would have made an induced square with that center. Gluing therefore preserves faciality of triangles and absence of induced squares.

For completeness, a separator of size at most four in a sphere triangulation would give a separating triangle or square. Color the faces meeting one component after deletion and leave the others blank. The nonempty boundary has even degree by rotation and is supported on the separator. On at most four vertices it must be one simple cycle. The incident component and another component are on different sides since the face color is constant on each side. A diagonal of a separating square would give a separating triangle. This proves 5-connectivity.

Take $P$ to be the three outgoing neighbors per block. Give the bottom marks error $+2$ each and the top $-4$. If an ordinary circuit splits a triple, some bottom pole is separated from the top. The five columns of that half with indices $6,\ldots,10$ lead from this bottom pole to the top via their two spokes. All their internal vertices avoid $P$ and its neighborhood, including near the seams. Their interiors are disjoint across blocks. For $p$ split triples we get $K,Q_F\ge5p$ and $|e(X)|\le4p$. Thus (9) holds with no dependence on $r$. These groups are genuinely nonzero. In a triangulation with independent marks each incident triangle is assigned to its unique mark, and the disjoint caps cannot be merged by assigning one of their faces to a different mark.

For **connectivity exactly four** the same unbounded sequence admits a local modification. Bisect every edge of an octahedron and join the three midpoints on each face. Label the three opposite pairs by $0,1,2$ and each midpoint by the label missing at its ends. Each small triangle is properly labeled, so the cyclic rule directs all of them. Every triangle is facial. A triangle containing an old vertex uses two consecutive midpoints. Three pairwise incident old edges form a triangle or a star, and three edges of a star cannot be pairwise consecutive at an old degree-four vertex. Thus three mutually adjacent midpoints come from a face. Remove the open star of a midpoint of degree six and glue its alternating rim to the unused lower hole at $(2,h)$ in the first block, as before. The rims are chordless, so no new nonfacial triangle is created. An old vertex away from the removed midpoint still has degree four, proving exact connectivity by the separator argument. The columns and charges are unchanged, and (9) still applies. This modification adds ten vertices.

### 5.2 The 18-vertex square wall

For $i$ modulo three let $(a_i,b_i,c_i,d_i,u_i,s_i)$ be vertices $6i$ through $6i+5$. Direct the square $a_i b_i c_i d_i$ cyclically and cone it to a source $s_i$. Use these further ordinary faces, listed in directed order, with the first line negative and the second positive in the coherent orientation.
\[
\begin{array}{l}
 (d_i,a_i,d_{i-1}),\ (a_i,b_i,u_i),\ (b_i,c_i,b_{i+1}),\ (c_i,d_i,u_{i+1}),\\
 (a_i,d_{i-1},u_i),\ (b_i,u_i,c_{i-1}),\ (d_0,d_1,d_2),\ (b_0,b_2,b_1).
\end{array}
\]
The last two faces occur once. The verifier reconstructs all 32 triangles, cyclic links, the 48 edges and sphere orientation. There is no other triangle, so the graph is 4-connected by the separator proof. Mark distances are three.

For any candidate $H$ satisfying ordinary parity and the two budgets, each cyclic ordinary face has $A=1$ in its directed sense, so zero error. At each cap in the left-hand sense $K=4$, $A\ge1$, $R\ge2$ even, hence $A=2$ and error $+2$. This contradicts total error zero. The conclusion excludes *all* such first orientations, with no box restriction. A neutral parent triple alone therefore fails. This also witnesses sharpness of the strict lower budget $K>B$ at four. For the coloring-only result all three donor choices work with $P=O$ and (6), and the script verifies a separate exact triple.

This example is vertex-minimal among 4-connected triangulations with three distance-at-least-three degree-four marks, coherently positive directed square rims and all ordinary faces cyclic. The rims are disjoint and have no chords. Among $2n-16$ ordinary faces the negative faces exceed the positive by four, by summing signed boundaries against the three squares. Thus there are $n-6$ negative faces. Each of twelve rim edges needs a different negative face since one triangle cannot use two rim edges. Hence $n\ge18$. Inserting arbitrarily long directed cylinder collars of width four between each rim and its pole preserves the wall and 4-connectivity. New triangles are just the cylinder cells and cones, and an old square still isolates each pole with the same error.

### 5.3 The stacked example and an obstruction to universal precoloring itself

Start with $0\to1\to2\to0$ and sink 3. In each transitive face $(u,v,w)$ in topological order insert $x$, add $v\to x,x\to u,w\to x$ and continue at $(v,w,x)$ four times. Mark the last insertion of each chain. This is precisely Study 124 §3.9. The three original transitive triangles each enclose one mark, with $K=4$ on the corresponding shore in the coherent sense. As in §5.2 they force error $+2$ each. The fourth initial face is cyclic. Thus **even allowing unlimited widening** cannot give a first orientation with ordinary parity and both budgets. Theorem 3 gives exact orders and §8 gives an ordinary dicoloring.

There is a stronger obstruction. Suppose a triangulation has exactly three transitive faces and independent marks, one on each, where all three marks have odd degree and each sees exactly one transitive face. Assume there is a robust coloring and set $c$ on ordinary edges equal to its bit differences. Each ordinary cyclic triangle has exactly two differences, hence zero error. Around a mark every directed incident triangle forces its opposite rim edge to have different colors, or making the mark that common color closes a monochromatic triangle. The run of $m-1$ directed faces on a rim of length $m=2j+1$ has alternating rim directions. Its forced edges have $j$ steps each way. The last rim edge must have equal bits by parity. If forward it gives $(K,A)=(3j+1,j+1)$ and error $+2$, otherwise $(3j+2,j)$ and error $-2$. The three nonzero residues are identical because they sum to zero modulo three. Hence so are the three error signs, impossible by cancellation.

For the stacked examples the rim has three vertices. In order $(u,v,w)$ before the last insertion, the two forced differences are on $uv,uw$, so $vw$ has equal bits. With the marked disk on the left, $u,v,w,u$ has $K=4$, and the agreements are on $vw$ and the backward $wu$. Thus $A=2$, giving the same impossible total $+6$. This proof uses no hypothesis about $H$ on spokes and no ordinary $A$ budget. It persists after any larger equal number of insertions. Each three further insertions remove all old corners from the active triangle, increasing the minimum distance from the old boundary by at least one. In particular **no fixed distance alone** restores universal precoloring at three unbalanced groups. On 16 vertices the independent exhaustive check rejects all $2^{13}$ fixed ordinary colorings.

## 6. An exact switch criterion on arbitrary graphs

Write $a(x,y),r(x,y)$ for minimum $A,R$ lengths of underlying walks, independently minimized, with zero empty lengths. Work componentwise. Fix a proposed linear order $\pi$ of marks, denoting earlier by $\prec$. Define
\[
 B_\pi(x,y)=
 \begin{cases}
 \min(a(x,y),r(y,x)-2)&x\prec y,\\
 a(x,y)&\text{otherwise}.
 \end{cases}                                                \tag{12}
\]
**Theorem 4.** An integer switch $c'_{uv}=c_{uv}+h(u)-h(v)$ retaining binary costs and making the links acyclic exists iff some $\pi$ gives nonnegative total $B_\pi$ on every closed terminal walk. For a single binary switch replace $a$ everywhere by $\min(a,1)$. Equivalently use any cyclic concatenation of ordinary signed $A$ legs and reversed $R$ legs allowed by $\pi$. The sum of their original costs must be at least twice the number of reversed $R$ legs. This is the closed-walk form of the test, with an additional unit-length shortcut between any two vertices in the binary version.

Indeed binary feasibility is exactly $h(x)-h(y)\le A(x,y)$ per signed step, because opposite $A$ values sum to one. To exclude the later-to-earlier link $y\to x$ require $h(x)-h(y)\le r(y,x)-2$ by telescoping. An arc $x\to y$ of length $w$ encodes $h(x)-h(y)\le w$. Negative circuits are impossible for feasible heights. Conversely shortest distances from a new zero-cost origin exist absent a negative circuit, by deleting repetitions. Their negatives give integral heights. Compressing ordinary legs gives precisely (12), and conversely each shortcut expands to a minimizing walk. The unit shortcuts bound the range by one and translating makes the heights binary. In the unrestricted case every feasible switch can also be performed by successive prefixes. Normalize the minimum to zero. Along $H$ the height drops by zero or one. Toggle the vertices of positive remaining height and subtract one there. Across a toggled boundary the remaining heights now agree, so the induction continues on the new $H$. Each such initial set can be listed first in a topological order. Parity off the marks updates by adding $h$ modulo two.

For three marks try all six orders. For $x\prec y\prec z$ the whole test is
\[
 \begin{split}
 a(v,u)+r(v,u)&\ge2 \quad(u\prec v),\\
 r(y,x)+r(z,y)+a(z,x)&\ge4 .
 \end{split}                                                \tag{13}
\]
The three pair tests control all closed walks with one shortcut by the triangle inequality. A negative simple circuit left over must use two shortcuts and the return $z\to x$. Apply the same truncation for binary heights. This gives four inequalities per order with no heights to search.

**Minimal failure.** On a directed triangle with all vertices marked take $c=(0,1,1)$ cyclically. The two traversal pairs $(A,R)$ are $(1,2),(2,4)$. Every marked edge with bit one gives both links, hence all three bits would have to become zero, violating the period. Three marks are necessary by Study 124. In simple graphs fewer than three edges form a forest where one can integrate the bits with signs to switch them all to zero.

Independence does not rescue the test. Take $H$ increasing on `01 03 05 12 14 23 34 45`, reverse `03 12` to obtain $D$, and mark $0,2,4$. The graph is $K_{3,3}$ minus one edge. The increasing chain and $05$ force nonincreasing heights of range at most one. The mutual distances between 0 and 2 are one, forcing $h(0)-h(2)=1$, hence $h(0)-h(4)=1$. The distances $r(0,4),r(4,0)=0,2$ then become $1,1$. The verifier checks both budgets and ordinary integration.

For arbitrary separation take an internally disjoint directed path of length $L\ge2$ for each ordered pair of three marks, with exactly one bit one on each path. This is a plane subdivision of a doubled triangle. Between distinct marks both minima equal one (reverse traversal gives $A=1$). Every circuit uses at least two full paths and ordinary integration is on a forest. The three heights must be pairwise different yet within one, impossible. For $L\ge3$ the signed spacing of Study 124 holds and assigning the three dissent labels cyclically along each path already produces three DAG reversals, since no whole path remains directed in either sense. Thus an obstruction to (12) need not obstruct a different split.

## 7. Connected marks and rooted triangle profiles

A **cyclic labeling** on a set sends its induced arcs to $i\to i+1$ in $\mathbb Z/3$. If all defective faces meet a connected subgraph on $S$, then $O$ has such a labeling. A simple ordinary circuit leaves the whole connected subgraph on one side. Add the signed facial boundaries on the other side and integrate the resulting zero periods componentwise. One may equally draw extra noncrossing edges connecting the marks among themselves, since nothing about the ordinary graph changes. In particular three cofacial marks can be joined. In this section simplicity is assumed and we use just the cyclic labeling on $O$. Subdisks inherit it by restriction, even when new boundary vertices are declared marks.

### 7.1 Two directed triangles as label spaces

**Theorem 5.** Suppose the vertices of any orientation partition into two cyclically labeled sets and the digraph between each pair of label fibers from opposite sets is acyclic. Then an exact triple exists.

Name one part ordinary. In voter $i=0,1,2$ arrange the ordinary label blocks as $i,i+1,i+2$. Put a vertex of label $j$ of the other part in the block of ordinary label $E_j(i)=j-i$ in that voter. Its position among the three blocks is $j-2i$ reduced to $0,1,2$. Hence two such vertices whose labels differ by one compare correctly twice. With any particular ordinary label it ties once and is strictly earlier and strictly later once each. For example the three block-label words $E_0,E_1,E_2$ are $021,102,210$. Each block contains just one label from each part. The tied cross comparisons must now follow the input. This last step requires care when both sides of a tie have many vertices. An arbitrarily directed bipartite tie graph may contain a cycle.

The hypothesis is automatic if one part has injective labels, or if no such pair supports a directed even cycle. Under this hypothesis topologically sort each tied block. The preceding comparisons give the exact triple. In fact the construction with the specified block positions works iff the tie graphs are acyclic, since each cross comparison was forced in its tied voter. A cyclically oriented $K_{2,2}$ on two constant fibers is the smallest failure of that fixed rule.

For a three-vertex path with its two arrows directed successively one can label the path injectively. With both arrows in or both out, the ends have the same label. The possible tie obstruction between their pair and one ordinary label is a directed square through two common neighbors. We give the additional argument for this case below.

### 7.2 Every rooted triangle

**Theorem 6.** Suppose $a,b,c$ form a triangle and $O$ is cyclically labeled. Every exact labeled triple of orders on the triangle extends. Separately every nonconstant assignment of two colors on it extends to a dicoloring. In the latter statement one can require **all** ordinary common neighbors of the two equal-colored corners to receive the other color.

Cut at the root triangle and work on each side separately. Repeatedly split off a smaller triangular disk bounded by a root edge and a common ordinary neighbor when that disk away from the opposite corner has interior vertices. First solve the remaining disk with its original root. Use the induced prescription on the new triangle to solve the removed disk by induction. The induced color prescription is nonconstant by the common-neighbor requirement when the two old ends agree, and automatic otherwise. Any removed interior vertex adjacent to two old corners must see the very pair used for the split. In each voter glue by concatenating the two lists in the gaps between shared vertices. For colors a monochromatic cycle crossing a shared triangle would need paths in opposite directions between its same-colored pair. One would conflict with their edge in its own disk. These arguments apply also to gluing the two original sides. The induction reduces to one ordinary common neighbor at most for each pair on the disk side, since every such triangle must now bound a face there.

For a cyclic root the injective construction of §7.1 works. A cyclic root has a unique unordered exact profile, each voter dissenting on a different edge. For a transitive root $0\to1\to2$, $0\to2$, use a fourth word $T=120$ in addition to the three $E_j$. It lies in the middle block each time and has the same one-tie property against each ordinary label. Assign $T$ to one corner and $E_j,E_{j+1}$ in increasing root order to the other two. These two have two correct strict comparisons. Each ties $T$ once, with opposite strict comparisons otherwise. In that block put the two root vertices in their input order. An obstruction could only come from a common ordinary neighbor in that same block forcing the reverse comparison. For each of the two pairs the ordinary label of the tie runs once through all three possibilities as $j$ varies (solve $i+1=j-i$ or $i+1=j+1-i$). Thus at most two values of $j$ are forbidden. With an allowed value the block sorts, since apart from the at most two corners it is independent.

The three unordered profiles obtained, listed by the corner using $T$, are
\[
\begin{array}{c|c}
0&012,\ 102,\ 201\\
1&012,\ 012,\ 210\\
2&012,\ 021,\ 120 .
\end{array}
\]
These exhaust the exact profiles by considering the unique voter reversing $02$ (Study 122 §6.1). Permute the voters to restore their prescribed names. This proves the rooted order assertion.

For colors suppose $a,b$ are blue and $c$ red. Choose a flexible ordinary label $f$ avoiding the labels of the at most two mixed-pair common neighbors. Among the two other labels choose blue $B$ avoiding the common neighbor of $a,b$ if present, and use the last label $R$ for red. Give each flexible vertex the color opposite its incident marks if any, freely if none. This is consistent by the avoidance condition, including a neighbor of all three. A flexible vertex has no same-colored mark neighbor and its ordinary same-colored neighbors all have a single label. Thus it is a source or sink within its color. After discarding these vertices each fixed label is independent, red sees just one red mark, and no blue vertex sees both blue marks. The remaining same-color graphs are forests. The required common-neighbor condition holds, which completes the induction. $\square$

### 7.3 A three-mark path

Write $a,c,b$ for the path, with $a,b$ nonadjacent. For the order result, in addition to §7.1 we can prune any triangle on $ac$ or $bc$ by removing its open disk away from the remaining mark. Restore it using Theorem 6 with the induced exact profile. Thus we may assume at most two ordinary common neighbors per adjacent pair, one per side. If the two root edges both enter $c$ or both leave it, put $T$ at $c$. For each endpoint $u$ the allowable $E_j$ exclude only those for which the tie with $T$ contains a directed two-step return against the edge $uc$. Each such return forbids just one index. Select distinct allowed indices at the two ends. This works unless both sets are the same singleton. In that last case §7.1 still works if no ordinary label supports opposite directed two-step paths between $a$ and $b$. Thus the orders hold, in particular, for either orientation of a fork with at most one ordinary common neighbor of its ends. This includes every fork in a 5-connected triangulation. Any two common neighbors of nonadjacent ends must be adjacent by the square property, and a third would form a $K_4$ with one end, impossible since all triangles are facial and the map has more than four vertices. One common neighbor is already $c$. These are sufficient conditions. We have not proved the remaining fork case by this construction.

**Theorem 7.** All orientations of the path admit an integral dicoloring when $O$ is cyclically labeled. In fact the two ends may be blue and the center red.

Prune triangular disks on $ac,bc$ as above whenever needed. Across either edge the prescription is mixed, so restoration by Theorem 6 always works. A useful variant of the flexible-label rule is that a flexible vertex may take a color if all its spokes to marks of that color agree in direction at the vertex with its edges to the fixed label of that color. It is still a source or sink there.

First suppose there is no ordinary common neighbor of $a,b$. After pruning, there are at most four ordinary common neighbors of mixed pairs. Choose a flexible label appearing at most once on them. If it appears, give that vertex blue. It sees just one blue mark. Choose which remaining label is fixed blue so that the direction to that label agrees with this spoke. This is possible since the other two labels give opposite directions. All other flexible vertices take the color opposite their incident marks, freely if none. After discarding the flexible sources and sinks the fixed classes with their marks are forests, as desired.

Otherwise list **all** ordinary common neighbors $x_1,\ldots,x_p$ of $a,b$ in cyclic path order starting after the path through $c$. The two-edge paths have disjoint interiors, so consecutive paths enclose disks. With $p=1$ the same quadrangle has two sides. Temporarily color every $x_i$ red. In each strip between consecutive $x_i,x_{i+1}$ choose one ordinary label for blue avoiding the two boundary labels. The blue ordinary set is independent, and there is no further common neighbor of $a,b$ in the strip. A red directed path has length at most one, since only two consecutive labels are present. Thus a red passage between the boundary connectors requires the actual edge between them.

Consider one of the two end disks with boundary $a,c,b,x$, where $x$ is its extreme connector.
* If it contains the diagonal $cx$, use the two rooted triangles with the prescribed colors. It permits a red passage only in the direction of $cx$, since the edge is present and the union is acyclic in each color.
* Otherwise prune triangular subdisks at $ac,bc$ inside this end disk. There is at most one mixed connector at each of these edges. Neither is $x$. Use the flexible-label rule with $f$ avoiding the mixed connector labels and with fixed blue label different from the label of $x$. If possible take $x$ fixed red. Then no red passage between $x$ and $c$ survives deletion of interior flexible sources and sinks, since $cx$ is absent and the fixed red set is independent. If this choice is impossible, the two mixed labels are distinct and different from the label of $x$. Take that last label for $f$, make $x$ red and choose either order of the other two labels. This makes $x$ either a red source or a red sink in this disk, at will. Interior flexible vertices still cannot lie on a cycle. The pruned triangles attach along a triangle with just one same-color pair and cannot add a new passage in the reverse direction of its edge. They do not contain $x$.

For precision about gluing, in a disk without the diagonal no blue connection between $a,b$ is possible after ignoring interior sources and sinks. In a diagonal disk the common pair $c,x$ is red, so its two triangles also cannot give such a blue connection. The only possible red cycle across disks must use the entire chain of actual red strip edges from $x_1$ to $x_p$ and passages to and from $c$. If an end permits a choice, choose it to block the cycle (for $p=1$ choose consistent directions at both ends). If both ends have diagonals, $p\ge2$ by simplicity. A remaining cycle requires the edge $x_1x_2$. Change just $x_1$ among the connectors to blue. In its end disk use the two rooted triangles, now with $c,x_1$ of different colors. In the first strip make the label of $x_1$ blue, which keeps $x_2$ red because of their edge. Blue can now connect $a,b$ only in the modified region. There the only shared blue connector is $x_1$, with edges to both poles. All blue paths in its two rooted triangles between same-colored boundary ends must respect their edge. The strip adds only stars since its ordinary blue set is independent. This is acyclic. The red chain is broken. The same argument applies when the other strips are absent. This proves the theorem. $\square$

### 7.4 A larger sector test

For a connected embedded skeleton containing the marks cut the sphere into disks along it, retaining separate boundary occurrences. Each ordinary component in each disk has a cyclic labeling by summing the clean faces inside a circuit, using the disk side away from the exterior. Give every mark blue. In each component choose one label, declare an ordinary vertex blue if **any** occurrence uses its chosen label, and color the rest red. All red cycles lie on the skeleton vertex set, including chords, because a red interior vertex on a cycle requires a two-step red path in its disk. Blue vertices outside the skeleton are independent. On blue skeleton vertices retain their arcs and add a transition for every directed two-step via a blue outsider. Hence this palette succeeds iff the red boundary graph and the blue transition graph are DAGs. Expansion and splitting closed walks prove both directions, including repeated boundary occurrences.

For instance take all edges within $S$ and all length-two paths between distinct marks. Suppose this skeleton is connected, $D[S]$ is a DAG, the common neighbors outside $S$ induce a DAG, and each disk component sees at most two distinct ordinary boundary labels. Choose blue avoiding those labels. Blue outsiders cannot link distinct marks and red cycles cannot occur on the common neighbors. This covers arbitrary trees of adjacent marks having no outside common neighbors. Another useful case needs no cutting. If $O$ has a cyclic labeling, $S$ is independent and every ordinary vertex sees at most one mark, use one label as blue and add **all** marks to blue. The remaining two labels are a DAG. A forest of close pairs without control of shared vertices or boundary phases does not by itself prove that a chosen palette glues. In the two-pole triangular bipyramid of Study 124 §3.9 the close-pair graph is a single edge, yet universal precoloring fails.

## 8. Integral coloring by weighted perfect matching

**Theorem 8.** In an oriented simple sphere triangulation on at least four vertices let $N$ count transitive faces. Let $g$ be the length of a shortest directed simple cycle with vertices strictly on both sides, infinite when absent. If
\[
                       N+\lfloor N/3\rfloor<2g ,
\]
then the vertices split into two DAGs.

The cubic dual is simple and bridgeless. Indeed distinct triangular faces cannot share two edges here and every nontrivial dual edge cut has at least three edges by the primal circuit decomposition. Give a dual edge weight equal to the number of incident transitive faces on which it crosses the long arc (source to sink). The total is $N$. By [weighted Petersen in `BlossomMatching`](../../../DATG/Core/BlossomMatching.lean), `bridgeless_cubic_exists_perfectMatching_weight_le`, a perfect matching has weight $z\le\lfloor N/3\rfloor$. Equivalently the constant third satisfies all odd-cut and degree constraints of the matching polytope. Put $c=0$ on matched primal edges, one elsewhere. Every triangle face sees two ones so all periods are even and $c$ integrates to a vertex bit.

Use $H$ defined by $c$ only for counting. Each cyclic face has zero error. On a transitive face traverse the two short arcs forward and the long one backward. If the long arc is matched then $K=4,A=0$, error $-4$. Otherwise $A=2$, error $+2$. Reverse both error signs for the other face sense. Hence the total absolute error is $2N+2z$ and the positive mass is $N+z$. A monochromatic directed circuit of length $n$ would have $K=A=n$ and require positive error $2n$. If it has an empty side, that triangulated polygon has an all-monochromatic face, impossible. Thus $n\ge g$, a contradiction. $\square$

The weighted choice matters because the long arc is counted at each incident face. The same proof works whenever some perfect matching puts strictly less than $2|C|$ net positive error on the left of each separating directed circuit. Ordinary dicoloring can therefore survive a zero-$A$ face that precludes using this $H$ for orders. The small numerical corollaries in the introduction use $g\ge3,4,5$ respectively, together with Theorem 3.

## 9. Transfers and scope

### 9.1 Erdős–Székely

Let $B$ be a nonempty finite loopless sink-free digraph, allowing digons, and require each weak component of its asymmetric part to satisfy any of the integral coloring theorems above. Color components independently. The two DAG sets at unit weight form a fractional acyclic cover of total two. The existing [`hasFracAcyclicCover_es_qk_master`](../../../DATG/Targets/ES/ClosuresAndPaper2Complete.lean) with $\theta=2$ gives
\[
 \gamma_{\rm cov}(B)\ge\tfrac12,\qquad v_{\rm QK}(B)\le\tfrac12,
 \qquad q_2(B)\le\lfloor |V(B)|/2\rfloor .
\]
Here coverage uses the full closed in-neighborhood and membership is the minimum over distributions on quasi-kernels of the maximum inclusion probability. Finite attainment and linearity of expectation give a quasi-kernel of at most half the total of any nonnegative vertex weights. There is no assertion of half self-credit or of one distribution optimizing both games in general.

On the sink-free 16-vertex instance the two sets $\{4,10,14\}$ and $\{6,8,12\}$ are disjoint independent quasi-kernels. Their closed in-neighborhoods cover the vertices between them. Thus here one equal mixture certifies both half bounds, and $q_2\le3$. These are checked directly from the arcs.

### 9.2 Book incidence and return lengths

Two limited Core consequences help distinguish the transferable operations.

**Oriented Tuza.** Call an arc shared when it lies in at least two directed triangles. Suppose every triangle has at most two shared arcs. Form a multigraph with shared arcs as vertices and each triangle an edge on its shared arcs, adding a fresh private endpoint per missing end. Triangle packing is exactly matching, since only the shared arcs can cause a conflict. Triangle covering is exactly vertex covering. Use a private arc for a chosen dummy and conversely use one of the private endpoints for any chosen private arc. If $r$ vertices meet every odd cycle of this multigraph, then $\tau\le\nu+r$ by taking them and a minimum vertex cover in the remaining bipartite graph, whose size equals its maximum matching by König. Thus bipartite incidence gives equality even at unbounded book multiplicity. The three-page directed book becomes a star with $\tau=\nu=1$.

The same graph gives a signed balancing lemma. In each component pair the odd vertices using extra edges to a common hub (one edge from each odd vertex to the hub). Alternate two colors along an Euler tour starting at the hub and discard added edges. At original vertices the two page counts differ by at most one. With no odd vertex an even-length tour balances exactly, and an odd-length tour leaves discrepancy two at its starting vertex, unavoidable by summing degrees of a putative color class. This identifies the parity obstruction on actual book incidences. With three shared arcs in one triangle the object is a hyperedge, and the graph argument makes no assertion. These are elementary structural consequences, with no claim of a new general ratio.

**Caccetta–Häggkvist.** For simultaneous changes, take the directed graph of surviving old arcs. On the new arcs as states put length $1+\operatorname{dist}_{\rm old}(\operatorname{head}e,\operatorname{tail}f)$ for each finite transition $e\to f$, allowing self-transitions. As in Study 124 §1.2 a return expands to a walk of exactly its cost. For any integer tolls $b_{ef}$ all transition lengths can be switched to at least their tolls iff every closed transition word costs at least its toll sum. Apply the negative-circuit proof of (12) to lengths minus tolls, with the sign of the potential chosen so the shifted length is $\ell+h(e)-h(f)$. In particular if every return has at least $s$ changes and the uniform toll $\lfloor q/s\rfloor+1$ passes, no new return of length at most $q$ exists. Old returns must still be excluded. This works for every $q,s\ge1$. It does not prove a row floor, solve an overlap estimate, or establish the CH order bound.

### 9.3 Remaining reductions

Study 122 §8.1 treats arbitrary orientations of a saturated class of triangular faces. The cyclic-label block construction applies only when the labels and the required tie DAGs exist. A rainbow condition on directed facial triangles alone gives no such order. Study 122 §10.1 needs arbitrary root profiles in a 4-connected reduction. Theorem 6 supplies exactly those profiles when deletion of the root triangle leaves a cyclic labeling. Theorem 2 supplies an unrooted result with three separated holes. Neither permits discarding the root requirement on a transitive separator. In particular the square wall, the six-terminal example, and the height failures each negate specific intermediate assertions. They do not negate any of the three target conjectures.

## 10. Lean 4.35 implementation sequence

This is a proposed dependency order for extending the concurrent Study 124 formalization. No generated artifacts or Lean edits are part of this study. The names below in backticks for existing declarations refer to the checkout inspected during the study. Suggested interfaces are described by their data and conclusions.

1. **Signed walks and finite constraints.** In [`SignedTraversal.lean`](../../../DATG/Core/SignedTraversal.lean) reuse `IsSignedWalk`, `closed_walk_induction`, `potential_of_zero_periods`, `exists_ordinary_bit_of_even_R`, `switch_path_sum` and `split_of_no_short_link_cycle`. Add the integer identity with `h : V → ℤ` and the step inequality on both signs. Model a constraint by endpoints and an integer upper bound on the difference. Prove shortest feasible differences from a zero origin by minimizing over lists with no repeated vertex. For links quantify over walks directly before introducing minimum distances. The full proof of (12) then needs only concatenation and expansion of listed witnesses. Specialize to `Fin 3` by classifying simple terminal circuits of lengths two and three. Keep the binary-range bound as extra unit constraints.
2. **First choice and residual split.** In [`OrientationBalance.lean`](../../../DATG/Core/OrientationBalance.lean) use `exists_orientation_of_outdeg_demands`, `internalCount_supermodular` and `exists_three_crossing_outdeg_decomp`. Formalize (11) for finite edge IDs, loops contributing degree two. Work in integers until $2z_v=\deg_M v+w_v$ is proved even and nonnegative from the singleton cut (handle the one-vertex graph by total). Prove submodularity of $r$ by directed-edge indicators. For four terminals index the three unordered balanced partitions by the mate of a fixed terminal. Two distinct forbidden mates give crossing tight sets and odd intersections. The $N\le8$ counting proof is a double sum over `Fin 3`. This target can be completed independently of all new map geometry.
3. **Contraction, then the gaps.** In [`MapPeriods.lean`](../../../DATG/Core/MapPeriods.lean) use `dSrc`, `dDst`, `FaceIncident`, `exists_shore_of_simple_circuit`, `reorientFwdEquiv` and the existing `marked_dual_balanced`. Use the quotient of faces by the equivalence closure of spoke endpoints. Restrict the edge ID subtype to ordinary edges, mapping both endpoints into the quotient. Show invariance of an ordinary shore on each equivalence class by induction over the closure. Pull a quotient cut back, extract simple circuits with [`dual_dicut_is_dicycle` and `exists_dual_dicut_of_simple_dicycle`](../../../DATG/Core/PlanarDuality.lean) after reorientation, and prove (3),(6) by internal-edge subtraction. Use two ordered inequalities for (4). Define gaps by natural numbers, assigning odd ranks to marks and even ranks to ordinary gaps. Prove that a closed walk on nondecreasing ranks is constant. Combine (7) with `split_of_marked_cost` and `simultaneous_dicoloring_of_marked_sources`. The first milestone needs no max-flow theorem. For routed sufficiency sum divergence on the pulled-back shore. For a hierarchy prove the conservation identity on `ClusterTree` by `ClusterTree.sum_verts_node`. The corrected row is a single prescribed realization. `exists_hierarchical_balanced_orientations` does not itself authorize the wider error.
4. **Short circuits and disks.** For Theorem 2 first assume explicit link cycles of vertices, facial triangles, the square chord property and the stated pentagon property. Reduce a cost-one circuit to a zero path with one exceptional edge. Formalize the fan as a consecutive sublist of a rotated link and enumerate empty windows of lengths three through five. The map obligations include disk sides of the fan, separating cuts and the Euler degree sum. In the proposed `MapSectors.lean` first formalize the abstract gluing of compatible orders and of same-color boundary reachability. For §7.2 implement $E_j,T$ over `ZMod 3` with a rank in `Fin 3` for the reduced position, then lift local topological orders by lexicographic order. For §7.3 use the cyclic list of two-step paths and a directed reach relation on each boundary. The rotation-to-disk decomposition, including one connector with two incident disks, needs a separate proof. These geometric obligations are not automatic consequences of parity integration.
5. **Matching and target adapters.** Prove cubicity, simplicity and bridgelessness of the triangular dual before applying `bridgeless_cubic_exists_perfectMatching_weight_le`. Use integer weights cast to reals only at that existing interface. In [Woodall](../../../DATG/Targets/Woodall/ExactK3.lean) export the exact votes and dissent fibers, use `planar_acyclic_iff_dual_no_dicut` with empty deletion after each flip and the existing [strong-flip predicate](../../../DATG/Targets/Woodall/Rank4And5.lean). For NL construct `HoleRotation.Digraph.IsAcyclicColoring` at two, including the simultaneous variant where available. For ES lift componentwise to the asymmetric part, use `hasFracAcyclicCover_of_isAcyclicColoring`, the nonempty quasi-kernel bridge and the master theorem of §9.1.

Check future modules individually with `lake env lean path/to/File.lean` under the pinned toolchain. Check public endpoints with `#print axioms` for a subset of `propext`, `Classical.choice` and `Quot.sound`. Require exit zero, no warnings or placeholders, no native decision shortcut and no added axioms. The proofs here do not depend on triggering CI.

## 11. Exact replay

From the repository root run

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/core/astra125_multi_group_cohomology_parity_strike/verify_astra125.py
```

The script uses only integer operations and the Python standard library. The graph primitives adapt Study 124's standalone routines. It imports no study or solver. Its checks separate the following finite work from the universal arguments.

* It verifies coherent face incidences, cyclic links and Euler characteristic two on the maps. The 5-connected chains at $r=1,3$ have 349 and 1,031 vertices. A wider spacing gives 1,014 vertices at $r=2$, and the separate exactly 4-connected test has 700 vertices. The script checks all triangles, excludes induced squares, examines chordless pentagons through marks, validates the protected columns, routes the signed corrections, independently reverses excess paths for the prescribed first orientation, integrates bits, and checks both absorbing DAGs, every vote and strong connectivity of each flipped dual. Six further spoke patterns on the first block use the donor selected by the face count. The empty-window enumeration checks six admissible oriented triangulated windows.
* The cut replay examines all 21,824 paired choices of a rim orientation and compatible two-pole gap pattern for rim lengths three through seven, including every contracted shore. It checks (4) arithmetically through length 14, the minimum of the two nearest roundings through 13 groups, and signed relay trees. The proofs, including the wider lower bound, do not extrapolate these scans.
* The tetrahedron replay checks 192, 672 and 96 strong boxed choices with respectively zero, two and four odd terminals, as well as degree decompositions and weighted matching colors. The planar six-terminal example checks every shore, all 512 frozen splits and the switched word. The square obstruction is checked at base size and with one and seven collar layers. The stacked map is rebuilt at chain depths four and ten. At depth four the checks include the independent robust impossibility enumeration, the residual split, weighted matching and the two quasi-kernels.
* For (12) the script compares every proposed rank with exhaustive normalized heights on a triangle, square, square with a diagonal, four-leaf star and pentagon for all admissible orientations and first choices and all ordered triples and quadruples of distinct marks. Decisions agree on 203,412 negative and 45,504 positive integer cases and 208,914 negative and 40,002 positive binary cases. It checks the five specified resistance instances (three path lengths in the last family).
* The rooted replay covers 2,754 labeled profile and forbidden-label combinations, 226 palette cases and all 512 octahedron orientations with the ordinary triangle fixed cyclically in one sense. It verifies actual orders, flips and color prescriptions. It also checks the directed-rim repair, the distance-two bipyramid, a directed book and the periodic toll calculation. These local checks do not stand in for the topological induction or the all-size estimates.

