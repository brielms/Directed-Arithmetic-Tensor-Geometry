# Three disjoint dijoins at remainder four

**Directed Arithmetic Tensor Geometry (DATG) · Woodall study · Astra #117 · 27 December 2026**

## 1. Results and scope

Write $\partial f(v)=f(\delta^+(v))-f(\delta^-(v))$. An *initial shore* is a nonempty proper vertex set $U$ with no arc entering. Its outgoing cut is a dicut. A dijoin meets every dicut. We count arcs with multiplicity. Loops may be discarded and colored arbitrarily at the end. All graphs are finite. Unless specified otherwise the digraph is weakly connected. Define
$$
 b=\partial\mathbf1,\qquad
 \rho=\tfrac13\sum_v(b_v\bmod 3),\qquad
 \rho^{\rm rev}=\tfrac13\sum_v(-b_v\bmod 3),
$$
using residues in $\{0,1,2\}$. Both sums before division are multiples of three.

**Theorem A (three strong flips).** Suppose every dicut has size at least three and $\min(\rho,\rho^{\rm rev})\le4$. The arcs admit a partition into three classes such that **reversing any one class makes the digraph strongly connected**. Each class is a dijoin. In particular, if the minimum dicut has size three, then $\nu_{\rm dj}=3$. The conclusion for packing also holds for strictly positive integral capacities, by expanding parallel copies and computing residues with $b=\partial w$.

The main step is a finite, computer-assisted **matroid theorem**. In *every* matroid of rank at most four whose ground set partitions into three bases, one can remove a basis so that **every pairing** of the remaining elements admits a two-coloring separating the pairs into two bases. The quantifier over pairings comes *after* the choice of basis. This allows any one-per-sink matching realizing the chosen repeat set for the first color. The only computer-dependent step in Theorem A concerns eight elements. Section 4 gives the full enumeration rules, masks and replacement tests.

**Theorem B (two components with bridges).** Let $G$ be an undirected multigraph and $\mathcal C$ a crossing family of nonempty proper subsets of its vertices. Suppose every member has at least two boundary edges. If at most two connected components of $G$ contain bridges, there is an orientation with an edge each way across every member of $\mathcal C$. Consequently, **any** $(1,2)$-peel whose residual support has at most two components containing bridges extends to a three-packing. This works with zero capacities. The component threshold is sharp for the residual assertion.

**Theorem C (three orders).** Every orientation of a simple 3-degenerate graph, allowing same-direction parallel copies, admits three orders in which each arc is forward exactly twice. The degeneracy threshold is sharp even on bipartite graphs without a planarity requirement. Independently, three pairwise disjoint feedback arc sets exist when deletion of at most two vertices makes the digraph acyclic, with a more general ordering criterion in §7. These give exact planar Woodall subclasses by duality.

**Limits.** This study does not settle unrestricted or unrestricted planar Woodall at three. No unweighted counterexample was found. The proposed bound of four parity defects fails by an unbounded amount, even when there are no nontrivial tight dicuts. Section 5 gives an exact replacement for that test on the normalized instances. All zero-capacity arcs continue to constrain the initial shores.

### Position relative to earlier work

The active matroid, sink-regular reduction, existence of a first peel and the $\rho\le3$ packing result are due to [Abdi, Cornuéjols and Zlatin (ACZ), §§4–6 and Appendix A](https://arxiv.org/pdf/2202.00392). Their rank-three proof also uses the six edges of $K_4$. The height-two construction and direct base rounding below follow [Peng and Wu, Appendix A](https://hexagonmath.org/pdf/2612.01911v1#page=15) and the strong-flip transformation recorded by [Abdi, Dalirrooyfard and Neuwohner (ADN), §6](https://arxiv.org/pdf/2411.13202). We modify the source gadget to retain the residues. The earlier DATG reports [Neon #12](../neon12_woodall_k3_ehrhart_dilation_strike2/report.md) and [Neon #22](../../../core/neon22_lucchesi_younger_submodular_flow/report.md) give the small-remainder and cross-free comparisons used here.

[Correia's December 2026 preprint abstract](https://aixiv.online/abs/2612.07258) reports binary, paving, mixed and finite-field results, including rank or corank at most three among the terminal pieces. Theorem A uses no representability, paving or decomposition hypothesis. Theorem B combines the crossing-family approach of [ADN, §§3–5](https://arxiv.org/pdf/2411.13202) with [Akrami, Liu, Raj and Végh, Theorem 1.4](https://arxiv.org/pdf/2507.12100). It answers the two-component question raised in ADN §5. Their one-component theorem is the baseline. The proof here does not require integrality of the system with extra component equations, which ADN show can fail. For Theorem C, compare [Gutiérrez on partial 3-trees, including Problem 17](https://arxiv.org/pdf/2408.05703) and [Gutin, Nielsen, Yeo and Zhou on maximum degree four](https://arxiv.org/pdf/2501.06935). No priority claim relies on the completeness of a literature search. We give the matroid and flow arguments in full. For planar embeddings we use the usual Jordan separation property and Euler's formula.

## 2. Preliminaries for the two matroid arguments

Write $x(X)=\sum_{v\in X}x_v$. We use $B-x+y$ for element replacement. A nonempty family of equally sized sets is a **basis family** if for $B,C$ in the family and $x\in B\setminus C$ there is $y\in C\setminus B$ with $B-x+y$ in the family. This defines a matroid. Independent sets are subsets of bases. The rank $r(X)$ is the largest size of an independent subset, and $\operatorname{cl}(X)$ consists of points whose addition preserves rank. A flat is a closed set. A line has rank two and a plane rank three. Loops have rank zero, and nonloop points forming a rank-one pair are parallel. A simple matroid has neither.

We record some elementary facts to fix precisely the tools used in the proof.

* Independent sets satisfy augmentation. For independent $I,J$ with $|I|<|J|$, fix a basis $C$ containing $J$ and choose $B$ containing $I$ maximizing $|B\cap C|$. Exchange shows $B\setminus C\subseteq I$. If $B$ misses $J\setminus I$, then $|J\setminus I|\le |C\setminus B|=|B\setminus C|\le |I\setminus J|$, impossible. Thus one can extend independent sets greedily. Rank is submodular. Extend a basis of $X\cap Y$ to one of $X$, then to one of $X\cup Y$ using elements of $Y$. At most $r(Y)-r(X\cap Y)$ elements are added in the last step.
* Submodularity implies that rank-zero increments stay zero on larger sets, hence closure is monotone, has unchanged rank and is idempotent. For subsets $I,J$ of a common independent set, $\operatorname{cl}(I)\cap\operatorname{cl}(J)=\operatorname{cl}(I\cap J)$ by submodularity and $r(I\cup J)=|I\cup J|$. In particular two distinct lines meet in at most one parallel class. The *support* of $y\in\operatorname{cl}(I)$ in an independent set $I$ is the unique smallest subset spanning it, by the intersection identity. It consists exactly of the $x\in I$ for which $I-x+y$ is independent when $y\notin I$. Each such $x$ is spanned by $(\operatorname{supp}_I y)-x+y$, since the latter has full rank in the closure of the support.
* Restriction keeps the independent subsets of the retained set. Contracting $F$ declares $X$ outside $F$ independent if $X$ together with a fixed basis of $F$ is independent. Augmentation gives the matroid rule and rank $r(X\cup F)-r(F)$, independent of the basis chosen. In particular bases of a restriction to $F$ and of the contraction combine freely. Complements of bases form the dual matroid. Indeed, to insert $y\in C\setminus B$ into $B$ its support must meet $B\setminus C$, since $C$ is independent. This proves dual exchange. Maximizing the number of points of a complementary basis in $X$ gives $r^*(X)=|X|-r(E)+r(E\setminus X)$ on ground set $E$.
* **Two independent sets.** A set $W$ splits into two independent sets iff $|X|\le2r(X)$ for every $X\subseteq W$. Necessity is immediate. For sufficiency choose two disjoint independent sets covering as many elements as possible. From this state allow any single swap of an uncovered element into one set for a member of that set, retaining independence. Let $Z$ consist of all elements ever uncovered in reachable states. Every currently uncovered $y$ is spanned by each set, by maximality. Its support in either set lies in $Z$, since any support member can be released by a swap. Thus in each set the closure of its intersection with $Z$ stays invariant under swaps, using the support observation above. It therefore contains every element of $Z$. Both intersections have size $r(Z)$. If any point was uncovered originally this gives $|Z|>2r(Z)$, a contradiction.

### 2.1 A crossing-family lemma

Two sets cross if all four regions are nonempty. A crossing family contains intersection and union of crossing members. Let $p$ be integral and crossing-supermodular, so $p(X)+p(Y)\le p(X\cap Y)+p(X\cup Y)$ for such pairs. For $E\subseteq V$ and integer $r$, put
$$
 P=\{0\le x\le\mathbf1_E:\ x(V)=r,\ x(U)\ge p(U)\ (U\in\mathcal C)\}.
$$

**Lemma 2.1.** The integral points of $P$, if any, are the indicators of bases on $E$. For every positive integer $j$ every integral $m\in jP$ is a sum of $j$ integral points of $P$.

**Proof.** For exchange, take feasible bases $B,C$ and $e\in B\setminus C$. The $B$-tight sets containing $e$ are closed under intersection whenever the union is proper, by modularity of counting and supermodularity. Thus the maximal complements of these sets are disjoint. On each such complement $C$ has at most as many points as $B$. Outside their union, $C$ must have at least as many as $B$, so some $f\in C\setminus B$ lies there. Replacing $e$ by $f$ violates no tight inequality and all other slacks are integral.

For decomposition assume $j\ge2$. Seek $x\in P$ with $m-x\in(j-1)P$. This imposes integer boxes, $x(V)=r$, and
$$
 p(U)\le x(U)\le m(U)-(j-1)p(U).
$$
The bounded system contains $m/j$. At a vertex the tight rows span, since otherwise a sufficiently small perturbation in both directions is possible. A vertex exists by successively minimizing coordinates on the remaining compact face. Lower-tight and upper-tight families are each closed under crossing intersection and union, by modularity of the row sums.

Here are the details of the row argument. In either family complement all sets containing a fixed root, subtracting their equalities from the total equality. Take a maximal laminar subfamily of the resulting sets, meaning that intersecting members are nested. If its rows and the total do not span the family, choose an unspanned set $A$ conflicting with the fewest laminar members. It conflicts with some member $C$. Uncrossing the original sets gives, after complementation, $A\cap C,A\cup C$ if their signs agree and $A\setminus C,C\setminus A$ otherwise. In either case at least one new row is unspanned by the sum or difference identity. Both are compatible with $C$ and with all laminar members compatible with $A$. Indeed a member inside $C$ must then lie inside $A$ or be disjoint from it, a member containing $C$ must contain $A$, and a member disjoint from $C$ is disjoint from $A$ or lies in it. This contradicts minimality.

Add the total and tight singleton boxes to one family and select a full square independent system. In each laminar family subtract from each row the original rows of its maximal selected proper subsets, a triangular operation of determinant one. Negate the second family. Each column now has at most one $+1$ and at most one $-1$. Expansion along a column with at most one nonzero entry, or row dependence when all have two, gives determinant $0,\pm1$ by induction. Nonsingularity gives an integral vertex. Iterate on $m-x$. $\square$

## 3. Normalization, parity and the exact residual test

### 3.1 A residue-preserving lift

Reverse all arcs if useful. At an undirected cut vertex split into the induced pieces on that vertex and each component left by its removal. Every dicut in a piece lifts unchanged by putting the rest on the side of the shared vertex. The remainder of each piece is at most the original one. Indeed all residues except at the shared vertex are unchanged within the piece, and the piece remainder is the ceiling of their sum divided by three. Strong flips glue because strongly connected pieces share a vertex. Iterate, ignoring isolated vertices.

In a remaining block replace every arc $uv$ by a sink with one incidence from $u$ and two from $v$, all old vertices now sources. For $\varnothing\ne X\subsetneq V$ the smallest initial boundary with old source set $X$ has size
$$
 d^+(X)+2d^-(X)\ge3.
$$
This follows from the dicut condition on either side if one term vanishes, and from positivity otherwise. Omitted eligible sinks add three each. For all sources together a proper shore must omit a sink. A source degree $d=d^+(v)+2d^-(v)$ is at least three and is congruent to $b_v$ modulo three.

To regularize this source, use $d$ port sources $u_i$ and $d$ private sinks $t_i$ with $u_i,u_{i+1}\to t_i$ (indices cyclic). Assign one old incidence to each port. For $a=d\bmod3$ give $t_0,\ldots,t_{a-1}$ one more incidence each from the corresponding $u_i$. Group the remaining private sinks in triples and supply each triple from a fresh source. All sinks have degree three. Precisely $a$ ports have degree four and all other sources degree three.

Any split of this gadget costs at least two internal edges, by the cycle, or at least three if only new sources separate from the cycle. A dicut of size below three splitting any gadget would split exactly one and cross no old incidence. Outside that gadget the graph is connected, since deleting the original vertex leaves a connected block and every old arc sink still has an endpoint there. Thus all ports lie together. If all are outside the initial shore, no private sink is inside, and an included fresh source costs three. If all are inside, omitting two private sinks costs at least four. A single omitted sink costs three, since its extra supplier is either a port or a source supplying two included sinks as well. With all private sinks inside, all suppliers are inside. This proves the cut bound. A shore taking whole gadgets projects to the preceding graph, so any packing projects by retaining its old incidences.

At every old arc sink all three colors occur exactly once. Color $uv$ by its tail incidence. For any nonempty proper $X$ the number of incidences of color $i$ on the smallest lifted boundary is exactly
$$
 |\delta^+(X)\cap F_i|+|\delta^-(X)\setminus F_i|.
$$
This counts arcs entering $X$ after reversal of $F_i$. Positivity for all $X$ implies strong connectivity, since the vertices unreachable from a fixed root would otherwise have no entering arc. This proves the desired projection, including the strong-flip assertion. No planarity of this lift is needed.

### 3.2 The active matroid and the parity obstruction

We now have sources $S$ of degrees three and four, sinks $T$ of degree three, and all arcs from $S$ to $T$. Write $E$ for the degree-four sources and $r=|T|-|S|=|E|/3=\rho$. For $\varnothing\ne X\subsetneq S$ let $I(X)$ be the sinks all of whose suppliers are in $X$. Set
$$
 p(X)=1+|I(X)|-|X|,\qquad
 \mathcal B=\{B\subseteq E: |B|=r,\ |B\cap X|\ge p(X)\text{ for all such }X\}.
$$
The indicator of containment of a fixed supplier set is supermodular, so Lemma 2.1 applies. The smallest boundary has size $3|X|+|X\cap E|-3|I(X)|\ge3$. Thus $\mathbf1_E/3\in P$ and $E$ partitions into three bases of the matroid $M$ defined by $\mathcal B$.

Every basis $B$ can be realized by a set $J$ selecting one incidence at each sink and $1+\mathbf1_B(s)$ at each source. Make that many copies of each source. Any set of sinks with supplier set $X$ has at most $|I(X)|$ members and sees at least that many source copies, also when $X=S$ by equality of totals. A matching covering all sinks follows by the augmenting-path argument. Otherwise from an unmatched sink follow unused edges to copies and matched edges back. With no augmenting path all reached copies are matched to reached sinks, fewer copies than reached sinks, a contradiction. On a shore with source set $X$ and sink set $Y\subseteq I(X)$ the selected boundary count is
$$
 |X|+|B\cap X|-|Y|. \tag{1}
$$
Thus $J$ is a dijoin. If $E\setminus B$ splits into two bases, the remaining count is the sum of their two expressions (1), so $J$ is a $(1,2)$-peel. Here a peel means $1\le |J\cap C|\le |C|-2$ for every original dicut $C$.

**Proposition 3.1 (exact defect count).** Every peel in this normalization leaves exactly $2r$ odd vertices. Indeed every sink and every cubic source uses exactly one selected arc. Every degree-four source uses one or two. Exactly $r$ use two, by counting at sinks. The odd residual vertices are exactly the other $2r$ degree-four sources. In particular an exact parity peel exists here iff $r=0$, and a peel with at most four defects iff $r\le2$, since existence of some peel was proved above. Modulo two the sign of an incidence is immaterial. The number of odd residual vertices equals twice the residual remainder at two.

For explicit simple examples at every $r\ge1$, use $3r$ sources indexed cyclically. Supply one sink from each cyclic triple $(i,i+1,i+2)$ and one extra sink from each consecutive disjoint triple $(3j,3j+1,3j+2)$. Color by position within each triple. If $x=|X|$ is positive and proper, at most $\max(0,x-2)$ cyclic triples lie in $X$, by splitting $X$ into consecutive runs. At most $\lfloor x/3\rfloor$ extras lie there. Hence $4x-3|I(X)|\ge4$. For each color the cyclic sinks alone receive exactly $x$ incidences of that color from $X$, of which at most $\max(0,x-2)$ go to cyclic sinks in $I(X)$. This leaves a positive boundary count, and the extra sinks can only add to it. Only sink stars are tight. Both remainders grow, as $r$ and $2r$. These graphs pack three despite the unavoidable $2r$ defects.

For $r\ge4$ these examples are outside the listed small-remainder and non-tight cross-free tests. Two overlapping two-source sets give crossing non-tight shores. The cyclic source–sink ring plus an extra sink on three of its vertices gives a $K_4$ minor by contracting the three intervening ring paths. Deleting any one vertex leaves the graph connected by the ring and the extra incidences. In any plane embedding each vertex star would therefore dualize to a simple directed cycle. A single dual vertex meeting all of these would give a face containing every primal vertex, impossible already for the ring with a hub on three vertices. Indeed the three hub paths divide one side of the ring into regions each missing a neighbor of the hub, and the other side misses the hub. These observations compare hypotheses only.

### 3.3 An exact test after the first choice

For a peel as above, let $R=E\setminus B$ and let $G$ be the undirected support of the remaining incidences on $S\cup T$. The peel extends to a packing **iff** there is $Q\subset R$ with
$$
 Q,R\setminus Q\in\mathcal B,\qquad
 2|Q\cap K|=|R\cap K|\quad\text{for each component }K\text{ of }G. \tag{2}
$$
Here and below $\subset$ allows equality. Necessity follows by taking repeat sets of the other two colors. Each component has exactly as many incidences of either color as it has sinks. Conversely prescribe divergences $1+\mathbf1_Q$ at sources and $-1$ at sinks. They sum to zero on each component since $2|T\cap K|=2|S\cap K|+|R\cap K|$. Route this vector as a **signed integral** flow $y$ on the remaining incidences. On a spanning tree send each leaf's demand toward its parent with the appropriate sign, adding the demand to the parent and removing the leaf. The final root demand is zero. Set non-tree values to zero.

On every initial shore (1) gives both $\sum_C y\ge1$ and $\sum_C(1-y)\ge1$ on its residual boundary $C$. Therefore some value is at least one and some value is at most zero. Giving these two types different colors proves sufficiency. Thresholding need not preserve the prescribed divergences. It preserves the two required hits.

Call a ground set of two disjoint bases **good** if every perfect pairing admits a transversal whose two sides are bases. Each component in (2) contains an even number of elements of $R$. Pair them arbitrarily inside components. Thus goodness of $M|R$ suffices, independently of the realization of $B$. This is the property proved next.

## 4. A removable basis in rank at most four

**Theorem 4.1.** If the ground set of a matroid $M$ of rank $r\le4$ partitions into three bases, then some basis $B$ has good complement. In particular that complement partitions into two bases.

We call a restriction to two bases *bad* when it is not good. In arguing by contradiction we only test complements that do split into two bases. No representability assumption is made.

### 4.1 Tight subsets and rank three

For a matroid on two bases a nonempty proper set $F$ with $|F|=2r(F)$ is tight. In any two-base partition its two parts on $F$ are bases there, and the parts outside are bases of the contraction. The corresponding assertion with three in place of two also holds. Both follow by counting and the definition of contraction.

A rank-one two-base factor consists of two parallel elements. It can be joined to any good factor across a tight split, in either order. Given a pairing, erase the pair if they are paired together. Otherwise pair their two former partners to each other in the other factor. A good coloring there extends by assigning the two erased elements opposite their original partners. Freely combining restriction and contraction bases proves the assertion. Rank two on four elements has parallel classes of size at most two. Pair parallel twins, then pair the leftover singletons. Every transversal of this fixed pairing is a basis. Its union with any prescribed pairing consists of even alternating cycles, counting a repeated edge twice, so both pairings can be separated. Two rank-two factors glue by taking the union of their fixed pairings and applying the same argument. Rank zero is vacuous. We do not assume that general good factors glue.

A bad rank-three restriction on six elements therefore has no parallel pair and no four-point line. Identify a failing pairing with the three coordinate pairs of a cube. From each of the four complementary pairs of transversals choose a dependent triple. No two chosen vertices are adjacent, since the common two elements would span a four-point line. The four vertices are a parity class. Indeed their twelve incident edges exhaust the cube edges, so the other class is independent too, and the cube is connected. The four triples are the triangles of the graphic matroid of $K_4$, denoted $K$ here. To see the labeling, each pair of triples shares exactly one point and each point occurs twice. Label each point by the two indices of triples *omitting* it. The triples become the triangles of the complete graph on those indices. Any further triple shares two elements with one of these triangles, since the only pairs not in a triangle are the three disjoint opposite edge pairs. A further dependent triple would produce a four-point line. Conversely $K$ is bad by pairing opposite edges. We will use the following completion observation.

**Lemma 4.2.** Suppose six points $H$ induce $K$ in a rank-three matroid, possibly with other points. Write $P_1,P_2,P_3$ for its opposite pairs, and $L_i=\operatorname{cl}(P_i)$. If $H-h+x$ again induces $K$ and $h\in P_i$, then either $x$ is parallel to $h$ or $x$ lies on the two $L_j$ for $j\ne i$.

**Proof.** After deletion two surviving triangles share the mate of $h$. In a completion the two new triangles through $x$ pair up the remaining four points. Of the three matchings on these four, one uses the pairs already together in the surviving triangles and is impossible. One recreates the two old triangles through $h$, so $x$ lies on two distinct lines meeting at $h$ and is parallel to it. The last uses the other two opposite pairs. $\square$

Call a nonloop point on all three $L_i$ central. All central points are parallel since the lines are distinct. A noncentral point can complete deletions only within one opposite pair, and if it completes both it lies on the other two lines.

For the rank-three assertion of Theorem 4.1, a parallel pair can be kept in the residual two bases of a partition, which then form a good restriction. Otherwise suppose every residual is bad. Write $B$ for the removed basis and $H$ for the resulting $K$. For $x\in B$ put
$$
 U_x=H\setminus\operatorname{cl}_M(B-x).
$$
For any $h\in U_x$, $B-x+h$ is a basis. The remaining $H-h+x$ splits into two bases. In fact five old points have at most three on a line, adding one nonloop leaves at most four, and no parallel class has size above two. The two-independent-set criterion of §2 applies. Thus $H-h+x$ must be $K$. But $H\setminus U_x$ has at most three points on a line, so $|U_x|\ge3$. Lemma 4.2 forces every $x\in B$ to be central, impossible for a basis. This settles all ranks below four.

### 4.2 Parallel elements in rank four

Assume from now on that $r=4$ and that every complement of a basis which splits into two bases is bad. A parallel triple or a nine-point plane in $M$ is tight for three bases. Split there, apply the previous result on the rank-three side and the trivial result on the rank-one side, and combine the removed bases. The residual is good by rank-one gluing. We can thus exclude both cases.

Suppose $e,f$ are parallel. Start with a three-base partition in which they belong to the retained two bases. In $N=(M/e)\setminus f$ the six other retained points $H$ must give $K$, by rank-one gluing and the rank-three classification. There are no loops in $N$ because no parallel triple exists. Write $B$ for the four removed points. Define $U_x$ as before, **using closure in $M$**. For $h\in U_x$ the six points $H-h+x$ in **$N$** partition into two bases by the same size and line counts as in rank three. Adjoining $e,f$ one to each lifts these bases. Hence $H-h+x$ induces $K$ in $N$.

For distinct $x,z\in B$,
$$
 H\setminus(U_x\cup U_z)\subseteq
 \operatorname{cl}_M(B-x)\cap\operatorname{cl}_M(B-z)
 =\operatorname{cl}_M(B-\{x,z\}).
$$
The left side thus has rank at most two also in $N$. If $x,z$ are both noncentral in $N$, each exchange set is contained in an opposite pair. They must be **distinct full opposite pairs**. Otherwise the remainder contains a whole opposite pair and a third point, independent in $K$. Without a central point this requires four distinct pairs among three. With a central point, at most two members of $B$ are central since $r_N(B)=3$. Hence two noncentral points have full exchange pairs. Either such point lies on two opposite-pair lines by Lemma 4.2, making it parallel to the central point and central itself. Both cases contradict the assumption.

### 4.3 The eight-element calculation

The ambient matroid is now simple. On a bad eight-element residual $R$, a tight four-point line is impossible by rank-two gluing. A tight six-point plane must induce $K$ by rank-one gluing. It remains to classify the residuals where
$$
 |X|<2r_R(X)\qquad(\varnothing\ne X\subsetneq R). \tag{3}
$$
The same strict inequalities hold in the dual by the dual rank formula. In particular both matroids are simple and neither has a four-point line. Here a triangle is a dependent triple and a triad is a dependent triple in the dual.

**Finite Lemma 4.3.** Under (3) every bad residual is, up to relabeling, one of the following two matroids. Digits denote elements. The lists give **all nonbases of size four**.

| Label | Nonbases |
|---|---|
| $S_8$ | `0145 0146 0156 0235 0237 0246 0257 0346 0357 0456 0467 1234 1237 1247 1256 1347 1356 1456 1567 2347 2357 2367` |
| $P_8$ | `0125 0126 0156 0236 0246 0247 0256 0267 0357 0467 1235 1245 1247 1256 1257 1346 1457 2347 2457 2467` |

These are local labels only. The triangles are $046,156,237$ and $026,125,247$, respectively. Suppose a point $y$ is replaced by a distinct outside point $x$ in the simple ambient matroid and the result is again one of these types. Write $y$ in the table for the **new** point in the same slot. The following are necessary possibilities.

| Old type | Slot | Possible new triangle list |
|---|---|---|
| $P_8$ | 2 | none |
| $S_8$ | 0 | 045, 156, 237 |
| $S_8$ | 1 | 046, 145, 237 |
| $S_8$ | 4 | 014, 156, 237 |
| $S_8$ | 5 | 015, 046, 237 |
| $S_8$ | 6 | 016, 456, 237 |

**Proof by exhaustive finite recurrence.** The function `rank_four_check` in the companion file implements the following procedure. It requires no database of matroids. Fix the failing pairs $01,23,45,67$. For each antipodal pair of vertices of the four-cube at least one of its transversals is a nonbasis. Choose one as a seed in each of the eight pairs. There are $2^8=256$ seeds, seven orbits under the $4!2^4$ permutations and swaps of pairs. For each representative maintain a set $F$ of forced nonbases.

1. Mark a triple $t$ as a triangle when all five four-sets containing it lie in $F$. Mark it as a triad when all five four-sets disjoint from it lie in $F$. These rules follow from extension of independent sets to bases, and duality. Conversely forcing either mark adds the corresponding five sets.
2. Reject two distinct triangles sharing two points, or two such triads, by the four-point line exclusion. For two triangles meeting in one point their union has rank at most three by submodularity, forcing the complementary triad. Use the dual rule as well. Reject a triangle and a triad meeting in exactly one point. Indeed the complement of a triad is a rank-three flat, since adding any one of its missing elements raises rank by the dual rank formula. A triangle cannot have exactly two points in a flat.
3. Repeat to stability. For two members of $F$ meeting in a triple $t$, either $t$ is dependent or their five-point union has rank at most three, by submodularity. If neither mark is present, branch by forcing the triangle $t$ or the triad complementary to the union, returning to step 1. Use the first unresolved pair in ascending order of the two binary masks. If none remains, output $F$.

Every branch grows $F$. Every actual solution extending a seed follows at least one branch and contains its terminal mask. With duplicates removed within each representative the output has two masks of size 20 and six of size 22. Enumerating all $8!$ permutations of the displayed lists produces respectively 1,680 labeled copies of $S_8$ and 3,360 of $P_8$, covering all eight outputs. For each displayed list restart the recurrence with **one arbitrary additional nonbasis**, testing all $48+50=98$ choices. There are no terminal masks. This last check excludes strict supersets. The verifier also checks basis exchange, (3), two-base partitions and failing pairings directly on both lists.

For the replacement test loop over all 5,040 labeled copies as candidates. Retain only those agreeing on every four-set avoiding the slot. Reject a common pair $l$ and independent triple $h$ among the seven survivors with the following properties. Both old and new points lie on the line of $l$ and in the plane of $h$, yet $l\cup h$ has rank four. This is impossible since two distinct points in a simple matroid span the line. The tests use only containment in four-element bases in the two lists. For the six rows of the table the survivor counts are $0,1,1,1,1,1$, with the stated triangles. The test is only necessary, which is the direction needed. $\square$

### 4.4 Eliminating both strict types

For either strict residual, any replacement by an outside point preserves partitionability into two bases. Indeed a subset containing the new point and at least one survivor satisfies the weak two-base inequality by (3) on its survivors, and a singleton is independent. Apply §2. In particular, writing $B$ for the removed basis, every $y\in R\setminus\operatorname{cl}(B-x)$ gives an admissible swap with $x\in B$.

A residual containing a six-point $K$ plane leaves at least two intersecting triangles after any single deletion, since five points of $K$ do. In $P_8$ deletion of slot 2 leaves no triangles. Some $x\in B$ can be exchanged for 2 because $B$ spans and 2 is a nonloop. The new residual cannot contain a $K$ plane by the preceding observation, and the replacement table excludes either strict type. Thus $P_8$ is impossible.

In $S_8$ put $H=\{0,1,4,5,6\}$, of rank three by the list. Deleting any $y\in H$ leaves at most two disjoint triangles. Again a replacement cannot give a $K$ plane. For $x\in B$ put $U_x=H\setminus\operatorname{cl}(B-x)$. The table implies that if $U_x$ meets $\{0,1,6\}$, then $x$ lies on the line of $45$, and if it meets $\{4,5,6\}$, then $x$ lies on the line of $01$. In particular an $x$ outside $\operatorname{cl}(H)$ has $U_x=\varnothing$. Such an $x$ exists, so $B-x$ spans the plane of $H$, putting the other three members of $B$ inside it. For each inside member $z$, the planes of $B-z$ and $H$ are distinct, so $H\setminus U_z$ has rank at most two. Both $016$ and $456$ are independent. Thus $U_z$ meets both triples and $z$ belongs to both lines. The lines are distinct since $014$ is independent. Three distinct points cannot lie in their intersection. This excludes $S_8$.

### 4.5 Eliminating the six-point plane

Every remaining complementary pair of bases would now have to contain a six-point $K$ plane. Fix one such residual $H\cup\{p,q\}$, with $H$ the six points and $B$ the removed basis. Both $p,q$ lie outside the plane of $H$, by the two-base bound. For **every** three-edge Hamilton path $T$ of $K_4$, its complement in $H$ is also a Hamilton path. Hence
$$
 B,\quad T+p,\quad (H\setminus T)+q
$$
are three bases. The first two together must contain six $K$ points in a plane $L$, three from each basis. This plane cannot be the plane of $H$ since it would contain three additional members of $B$, a nine-point plane already excluded. Thus $L$ contains $p$ and two members of $T$, and is spanned by three members of $B$.

At most two of the four planes $\operatorname{cl}(B-x)$ contain $p$. Otherwise the support of $p$ in $B$ has size at most one, contradicting simplicity. Each such plane meets $H$ in rank at most two. The maximal possibilities are a triangle or a pair of opposite edges. A specified opposite pair occurs in four of the twelve paths, by choosing the connecting edge. A specified triangle meets six paths in two edges, by choosing a two-edge segment in the triangle and attaching the fourth vertex at either end. Two distinct triangles share an edge $uv$, and with third vertices $w,z$ the path $w,u,v,z$ is counted by both. Consequently two planes cannot cover all twelve paths, even if both meet $H$ in triangles. This contradiction proves Theorem 4.1. $\square$

## 5. Consequences for three dijoins

Apply Theorem 4.1 to the active matroid of §3.2. Realize the removed basis by the matching there. Its complement is good, so pairing inside components gives (2), and the signed tree construction completes the coloring. Project by §3.1. This proves Theorem A. A minimum dicut of size three gives the matching upper bound by disjointness. Expanding a positive capacity changes no initial shore, and redundant repeated uses of an original arc within one color can be discarded upon projection to capacitated dijoins. The argument gives no such expansion for zero arcs.

More generally the proof works block by block even if the entire remainder is large, provided **each block**, with its own choice of reversal, has smaller remainder at most four. Also $\rho+\rho^{\rm rev}$ is the number of nonmultiples of three in the divergence vector. Thus at most nine such vertices suffice.

For unrestricted rank the following is an exact reduction. On a normalized instance range over bases $B$ with complement partitionable into two bases, and over the one-per-sink matchings realizing $B$. For each, the only additional test is (2), on a matroid of rank $r$ with $2r$ retained points. A successful test suffices, and every successful partition supplies such a choice and witness by taking one of its colors first. Thus failure requires **every** such choice to fail component balance. In particular it requires every such restriction to admit some failing pairing. The converse to this last necessary condition is not used. Theorem B below further requires at least three bridge-containing components after *every* peel. No assertion that these conditions can always be avoided in higher rank is needed for Theorem A.

## 6. Two components with bridges

The proof works for arbitrary crossing families. Its key point is to impose the component equation by rebalancing **after** integral decomposition.

### 6.1 Balancing one subset between two bases

**Lemma 6.1 (Akrami–Liu–Raj–Végh).** If a matroid ground set partitions into two bases, then for any $W$ there is such a partition with the two counts in $W$ differing by at most one.

**Proof.** Here is the exchange argument of [Theorem 1.4 and Lemma 3.2](https://arxiv.org/pdf/2507.12100#page=9) in the needed form. Let $A,B$ be the two bases with $|A\cap W|<|B\cap W|$. Put an arc $x\to y$ across bases when $y$ can replace $x$ in the basis of $x$. In the subgraph induced by $W$ some strongly connected component $K$ has $|K_B|>|K_A|$, writing $K_A=K\cap A$, $H_A=A\setminus K$ and similarly for $B$.

Some $t\in H_A\setminus\operatorname{cl}(H_B)$ has an arc to $K_B$. Otherwise, by the support description in §2, every member of $K_B$ is spanned by $K_A\cup(H_A\cap\operatorname{cl}(H_B))$. Then $K_A\cup H_B$ spans $B$ despite having fewer than $r$ points. Also $t$ has an entering arc from $K_B$ since $H_B$ does not span it. It follows that $t\notin W$, or it would be in the same component.

Take a shortest directed cycle through $t$ inside $K+t$, writing its vertices $v_0=t,v_1,\ldots,v_{2m-1}$. There is no forward chord skipping a vertex and no early return to $v_0$. Exchange all cycle elements between the two bases. For $A$ the ordered replacement pairs are $(v_0,v_1),(v_2,v_3),\ldots$. For $B$ they are $(v_1,v_2),(v_3,v_4),\ldots,(v_{2m-1},v_0)$. Each inserted point's old support contains its paired deletion and no earlier deletion in that list. Hence, working backwards, every deleted point is in the closure of the new set, by the last support fact of §2. Both new sets are bases. Exactly one cycle vertex is outside $W$, namely $t\in A$, so the $A$-count in $W$ increases by one. Repeat whenever the difference is at least two. $\square$

### 6.2 Strong orientation and thresholding

First suppose at most two components of $G$ have odd-degree vertices. Choose any reference direction on its edges. Put $b=\partial\mathbf1$, $q_v=\lfloor b_v/2\rfloor$ and $O=\{v:b_v\text{ odd}\}$. For the given crossing family let
$$
 p(U)=1-d^-(U)-q(U),\qquad E=O,\qquad r=|O|/2.
$$
Here $d^\pm$ refer to the reference direction. The entering cut size is submodular, since for a pair of sets its submodular slack counts edges between their two differences. Thus $p$ is crossing-supermodular. The half-vector $\mathbf1_O/2$ is in the polytope of Lemma 2.1 because
$$
 d^-(U)+q(U)+\tfrac12|O\cap U|
   =\tfrac12(d^-(U)+d^+(U))\ge1.
$$
Obtain two bases partitioning $O$. Each component has evenly many odd vertices. Apply Lemma 6.1 to the odd vertices of one of the two relevant components, if present. Both bases now take exactly half there, and by their sizes exactly half in every component. Write them $Q,Q'$.

For $a=q+\mathbf1_Q$ we have $a(K)=0$ on each component because $b(K)=0$. Route $a$ by the signed tree procedure of §3.3. Since $b-a=q+\mathbf1_{Q'}$, the two base inequalities give
$$
 1-d^-(U)\le a(U)=(\partial y)(U)\le d^+(U)-1. \tag{4}
$$
Reverse precisely the edges where $y_e\ge1$. If no edge now enters $U$, all reference outgoing values are at most zero and all reference incoming values at least one, giving $a(U)\le-d^-(U)$. If no edge leaves, the reverse bounds give $a(U)\ge d^+(U)$. Both contradict (4).

To reach the bridge hypothesis, repeatedly orient an undirected cycle cyclically and contract it, deleting loops and assigning their directions arbitrarily. Parallel pairs count as cycles. Any member of the family split by that cycle already sees both directions. The unsplit members descend to a crossing family with unchanged cut sizes, since taking preimages respects all four regions. Equivalently one may process cycles successively on the quotients and lift in reverse order. A surviving edge on a cycle before contraction is still on a cycle or becomes a loop, by projecting the alternate path between its ends. A bridge stays a bridge since a cycle cannot cross it. Hence the final forest has nontrivial components only from the original components with bridges. Apply the odd-vertex result there. This proves Theorem B. $\square$

For capacitated dijoins form $G$ from just the positive units, keeping the original digraph's initial shores as $\mathcal C$. On those shores the reference directions all point out. Agreement and disagreement with the new orientation therefore give two dijoins. In particular a peel leaving such support and at least two units on every original dicut always extends, with no restriction on its number of parity defects.

### 6.3 Sharpness of the residual statement

Here is a reproducible description of Schrijver's obstruction. Indices run modulo three. On vertices $s_i,t_i,S_i,T_i$ use zero arcs
$$
 s_i t_i,\quad S_iT_i,\quad s_i S_i,\quad t_iT_i
$$
and positive unit arcs $s_{i+1}t_i,S_{i+1}T_i,s_iT_i$, where juxtaposition gives tail then head. The positive support consists of three three-edge paths. The verifier scans all $2^{12}-2$ proper nonempty shores, finds 127 initial ones and minimum positive boundary two, and tests all $2^9$ two-colorings. None succeeds. Promoting any single zero arc to unit merges two components, leaves six odd vertices and permits a split, checked separately for all twelve promotions. This proves sharpness for Theorem B and its weighted two-dijoin application. It does not assert that a three-component residual is always bad or that such a failure is unavoidable in an unweighted three-packing.

### 6.4 A bad first peel in a simple unweighted planar digraph

Give all 21 arcs of §6.3 unit weight. Call the former zero and positive sets $Z$ and $P$. This graph is planar. Draw the two hexagons with successive vertices $s_i,t_i,s_{i+1}$ and $S_i,T_i,S_{i+1}$ as concentric rings. Join corresponding vertices radially and put each $s_iT_i$ inside its own quadrilateral. At $s_0$ attach a transitive $K_4$ with vertex order $s_0,u,v,w$, using three fresh vertices and directing every edge forward. This preserves simplicity and planarity.

The old 127 initial shores have minimum counts $2,2,4$ on $Z,P,Z\cup P$, respectively, by direct enumeration in `check_residual`. In the new block the proper initial shores are the three nonempty proper prefixes, with sizes of boundaries $3,4,3$, each containing $s_0w$. Initial shores of the union restrict to initial, empty or full shores in each block. At least one restriction is proper and nonempty, and the two cut counts add. Conversely any old shore extends with the whole new block on the side of $s_0$, and likewise in reverse. Thus $\tau_{\rm dc}=3$ and
$$
 J=Z\cup\{s_0w\}
$$
is a $(1,2)$-peel. A split of its residual would split $P$ on the old shores, impossible by §6.3. A successful alternative colors the four $Z$ types in displayed order by $0,0,0,1$ and the three $P$ types by $1,0,2$ for every index. Color $s_0u,s_0v,s_0w,uv,uw,vw$ by $1,2,0,1,1,2$. The verifier checks all 472 proper initial shores directly. This shows why a first peel chosen without further constraints is insufficient. The new block with $s_0w$ removed has no bridge, so precisely three residual components contain bridges. This gives sharpness even for the peel extension assertion on simple planar unit instances. The failed peel is not inclusion-minimal, since deleting any one member of $Z$ from it still leaves a hit on every old shore.

## 7. Direct feedback arc sets

In this section an orientation has no loops or opposite arcs. Parallel copies can always receive the same color. A feedback arc set meets every directed cycle. Three orders in which every arc goes forward at least twice give three disjoint feedback arc sets by taking the backward arcs of each order and assigning any unused arcs arbitrarily. Conversely topologically sort the complement of each class of a three-packing. A finite acyclic digraph has a source, since following predecessors indefinitely would repeat a vertex, so these orders exist. Equivalently each directed cycle uses all three colors, with repetitions permitted.

For completeness, in a connected plane graph direct the dual edges from left face to right face of each primal arc. A primal initial boundary gives a balanced directed dual subgraph, because the facial boundary walks enter and leave the shore equally often. Every nonempty such subgraph contains a directed cycle, by following outgoing edges. Conversely a simple directed dual cycle separates the sphere into two sides by the Jordan curve theorem. Exactly its crossed primal edges join opposite sides, all in the same direction. This also applies to a dual loop or parallel-edge cycle. Hence the primal dicut bound three rules out dual loops and digons, and the feedback colorings below project to dijoin packings. The geometric fact about simple closed curves is the ordinary separation property of a plane embedding.

### 7.1 Exact two-vote insertion

A graph is 3-degenerate if every nonempty subgraph has a vertex of degree at most three. We realize its vertices as points of
$$
 \Pi=\{(z_1,z_2,z_3)\in\mathbb R^3:z_1+z_2+z_3=0\},
$$
with no coordinate ties, requiring an arc to increase in two coordinates. Sorting the three coordinates gives the orders. In particular there is no unanimous comparison, even on a nonedge.

Delete a vertex of degree at most three, construct points recursively, and reinsert it as $v$. A pure source can be placed very low twice and very high once, and a sink dually. Reverse all signs if necessary to reduce a mixed star to $a\to v$, $v\to b,c$, allowing $c=b$ for degree two. Write $I=\{i:a_i<b_i\}$, $J=\{i:a_i<c_i\}$. Both are nonempty.

* If $i\in I\cap J$, take $a_i<v_i<\min(b_i,c_i)$. Make a second coordinate very large and the third very small using the sum equation.
* Otherwise take $i\in I,j\in J$ and the remaining index $k$. Choose $v_i$ just below $b_i$ but above $a_i$, and $v_j$ just below $c_j$ but above $a_j$. Then $v_k=-v_i-v_j$ is below both $b_k,c_k$ because $b_j<a_j<c_j$ and $c_i<a_i<b_i$.

In both cases the three requested majorities hold strictly. Small perturbations in the open feasible region of the plane avoid all old coordinate levels. This proves the first part of Theorem C. For instance every simple triangle-free planar graph is 3-degenerate by Euler's formula. For a connected subgraph with a cycle and minimum degree at least four, facial lengths are at least four, forcing $m\le2n-4$, incompatible with $2m\ge4n$. Forests have leaves. More generally this insertion applies to orientations with triangles and no bound on maximum degree. A nonnegative arc-cost function immediately gives a feedback arc set of cost at most a third of the total by averaging.

**Why a fixed-order extension stops at four.** Place $a=(0,0,0)$ and $b,c,d=(3,-1,-2),(-2,3,-1),(-1,-2,3)$. To insert $a\to v\to b,c,d$, for each of $b,c,d$ some order must witness both steps. The possible witnessing orders are respectively only the first, second and third. Then $a$ precedes $v$ in all three, so $v$ precedes each target in at most one, impossible. This even obstructs inserting in the fixed orders without the sum equation. It does not preclude choosing different old orders.

**Why a fixed Schnyder coloring cannot simply be reused.** In the [rooted Schnyder convention](https://igm.univ-mlv.fr/~fusy/Articles/Schnyder_SoCG08_acm.pdf#page=3), all interior edges at a given outer root have its color. Take outer triangle $ABC$, insert $x$ adjacent to all three, then insert $y$ adjacent to $A,B,x$ in their face. Give the input graph the directed triangle $x\to A\to y\to x$ and direct all other edges forward in $A,B,C,x,y$. Whatever the Schnyder wood for this outer face, $xA$ and $Ay$ have the same color. The directed triangle misses a color, independently of how the outer edges are treated. This obstructs keeping the tree colors unchanged for those roots. The graph itself is 3-degenerate and the construction above succeeds.

**Sharpness without planarity.** Take 28 independent anchors. For each four anchors add six independent centers, one for each choice of two anchors the center beats, with the other two pointing to the center. This bipartite orientation is 4-degenerate by removing centers first, and has directed quadrangles using two opposite patterns. Suppose it admits three orders. No pair of anchors is unanimous, because each direction between them is realized by a directed two-step path, which must be forward in some order. In the first order label each earlier–later pair by its comparison signs in the other two orders. There are three allowed labels. If no four anchors were monotone in all orders, the lengths, counted in vertices, of the three longest paths ending at each anchor (one per constant label, with increasing indices) would all lie in $\{1,2,3\}$. A constant-label path is monotone in every order by transitivity. The length triples are distinct, since the pair's own label increases its length at the later anchor. This would give at most $3^3=27$ anchors.

Read four monotone anchors in the direction increasing in at least two orders. For the center beating exactly the first and third, the number of orders placing the center before the anchor must drop from at least two to at most one twice, from first to second and third to fourth. Two orders give nondecreasing indicators and the remaining indicator can drop at most once. This contradiction is independent of the frozen-star example. This graph is nonplanar, for example by the bipartite planar edge bound.

### 7.2 A second construction with an acyclic feedback vertex set

Suppose the vertices split into two acyclic induced sets $H,Z$ and there is a list $z_1,\ldots,z_m$ of $Z$ with the following property. For each $h\in H$ the specified comparisons $z\to h$ versus $h\to z$ can be completed so that the set of $z$ beating $h$ is a prefix or a suffix of the list. Missing edges impose no condition.

In order one put a topological order of $H$ followed by a topological order of $Z$. On a line put endpoints in the sequence
$$
 L_1<\cdots<L_m<R_1<\cdots<R_m.
$$
Place a distinct marker for each $h$ so the intervals $(L_i,R_i)$ containing it give exactly its chosen prefix or suffix. This works also for the empty and full sets. Order two reads markers and left endpoints from left to right, representing $z_i$ at $L_i$. Order three reads markers and right endpoints from right to left, representing $z_i$ at $R_i$. On each part separately the last two orders are reverses, so the first decides. Across parts $z_i$ beats $h$ precisely when its interval contains the marker. This proves the criterion.

It suffices that each $h$ has at most two neighbors in $Z$, since every pattern on two positions extends to a prefix or suffix. This includes deletion of at most two vertices to make the graph acyclic. It also covers a planar orientation with an acyclic feedback vertex set of size three. At most two vertices of $H$ can see all three, since $K_{3,3}$ violates the bipartite plane edge bound. For a three-term list the only excluded patterns are the middle singleton and its complement. Each full specification forbids at most one middle vertex, so one of the three choices works. No conclusion about a cyclic three-vertex feedback set is required.

### 7.3 Exhaustive planar check through nine vertices

The check targets exact two-vote orders on arcs. It suffices to test triangulations, since a simple plane graph on at least three vertices can be completed with edges and arbitrary directions, and the orders restrict. To recall the augmentation argument, connect components through faces. A maximal simple plane graph has no cut vertex, since two consecutive neighbors from distinct components at such a vertex can be joined. Face boundaries are then cycles. A face of length at least four has a missing diagonal, since the two alternating diagonals of four successive vertices cannot both be drawn in the complementary disk. The cases on at most three vertices follow from §7.1.

The verifier generates sphere triangulations starting at $K_4$ by splitting a vertex between two chosen spokes, duplicating the two boundary spokes, and joining the split copies. Completeness follows by reversing an edge contraction. An edge in no separating triangle has exactly its two facial common neighbors and can be contracted, removing the two duplicate edges, to get a smaller simple triangulation when $n>4$. If there is a separating triangle, choose a side with the fewest positive interior vertices among all such sides. An edge incident to a strictly interior vertex lies on no separating triangle, since any such triangle lies in this disk and would cut off a smaller positive side. If there is no separating triangle every edge works. The cyclic lists of the old neighbors recover exactly the split used by the generator. Rooted encodings traverse directed edges, recording the successive opposite face vertices with numbers assigned at first encounter. The same queue and these numbers reconstruct the rooted map. Minimizing over roots and reflected maps therefore loses no type.

Two reductions are used inductively.

* A degree-three vertex of a triangulation has pairwise adjacent neighbors. In the smaller exact profile there is no unanimity on those pairs. The two cases of §7.1 work just with ranks. In the common-index case insert after $a$ before both targets in that order and at opposite extremes in the others. In the disjoint case insert between $a,b$ and between $a,c$ in the chosen orders and first in the last order. The incident arcs are forward exactly twice.
* If endpoints of an edge have no directed two-step path between them either way, identifying them produces no opposite pair after simplification. Lift the smaller planar solution by replacing the vertex by two consecutive copies in each order, choosing their relative order to realize the original arc twice.

The remaining orientations are represented by bit sets indexed by direction words. For each surviving orientation the program tries each possible dissenting order per arc, maintaining the three transitive closures and forbidding cycles. Permute orders to fix the first dissent. This search is exact since acyclic comparisons extend to total orders. All survivors passed.

| Vertices | Triangulations | With minimum degree at least four | Orientations surviving both reductions |
|---:|---:|---:|---:|
| 4 | 1 | 0 | 0 |
| 5 | 1 | 0 | 0 |
| 6 | 2 | 1 | 178 |
| 7 | 5 | 1 | 760 |
| 8 | 14 | 2 | 4,968 |
| 9 | 50 | 5 | 49,466 |

These are direction words on one representative per map, without quotienting the orientations by automorphisms. The finite check is separate from the proofs of Theorems A–C.

## 8. Counterexample search and replay

The verifier also reproduces four targeted samples with a single pseudorandom stream seeded by 117. All samples have unit arcs. In the first sample the 15 Petersen edges specify two suppliers each, with a sixteenth sink initially empty. Complete all to triples on twelve degree-four sources. In the second, take the dot product of two Petersen graphs as specified in `snark`, retain 22 of its 27 edges and complete the triples on 18 sources, twelve of degree four and six of degree three. This uses partial incidence patterns, with no inference from snark edge coloring. The last two samples keep the positive channels of two or three copies of the §6.3 graph and randomize its four types of structural connections by permutations, retaining the two vertical types and thinning the other two. These are deformations, with no claim that all are graph covers.

For a proposed color class add reverse copies of its arcs to the original digraph. Strong connectivity is equivalent to meeting all dicuts. Indeed an initial shore in the augmented graph is exactly an original initial shore with no selected arc leaving. A failed reachability test supplies such a shore by taking the predecessors of a root or the complement of its reachable set. The solver begins with source and sink stars, branches on a missing color in a cut, propagates single choices and adds missed dicuts. Each accepted sample has a partition checked for all three colors and an actual size-three dicut. Rejections have an initial boundary below three, including possible zero boundaries if disconnected. No infeasibility claim about a valid instance relies on timing out a search.

| Family | Vertices | Samples | Certified $\tau=\nu=3$ | Rejected |
|---|---:|---:|---:|---:|
| Petersen incidence | 28 | 5,000 | 5,000 | 0 |
| Petersen dot product | 40 | 5,000 | 5,000 | 0 |
| Two Schrijver rings per layer | 24 | 5,000 | 4,506 | 494 |
| Three Schrijver rings per layer | 36 | 5,000 | 4,694 | 306 |

Counts refer to samples, not isomorphism classes. They provide regression tests, not a proof beyond the stated domains.

### Replay

From the repository root run

```bash
python3 tools/audit_zero_float.py studies/targets/woodall/astra117_woodall_k3_exact/verify_astra117.py
```

The verifier uses only integer arithmetic and the Python standard library. It checks the finite recurrence, the $K_4$ completion alternatives and path counts, local lift bounds for three through nine ports, the flip projection on all eligible three-vertex simple digraphs, all reference directions of a two-component crossing-family example, the Schrijver tests, the cyclic cores at ranks one through four, 31,710 plane insertions, the fixed-star and monotone-order obstructions, the planar enumeration and the four directed searches. On the cyclic examples it derives the bases from all proper source sets, checks exchange and every pairing for a chosen deletion, constructs the first matching, routes the signed residual and checks the actual repeat sets. At ranks one and two it also scans all choices of one incidence per sink for the defect test. These small checks supplement the universal arguments. Only Lemma 4.3 in the main proof relies on exhaustive computation.

The result is a paper proof with a finite Python certificate. It has not been checked in Lean. The outstanding question in §5 is whether some realizable first choice always makes the remaining component equations simultaneously satisfiable at arbitrary rank. On the dual side the order insertion argument does not resolve arbitrary planar orientations.
