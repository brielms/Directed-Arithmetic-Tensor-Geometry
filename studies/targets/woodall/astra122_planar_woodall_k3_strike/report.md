# Three feedback sets in the plane and the limits of first peels

**Directed Arithmetic Tensor Geometry (DATG) · Woodall study 122 · 28 December 2026**

## 1. Results and scope

For a finite orientation $D$, write $\tau_{\rm fv}$ for the least number of vertices whose deletion leaves an acyclic digraph, and $\tau_{\rm fas}$ for the analogous arc minimum. An orientation here is simple, loopless and digon-free. Same-direction parallel copies inherit all votes on their underlying arc. The negative examples are simple.

**The general planar three-packing conjecture remains unresolved by this study.** Both proposed first-peel criteria fail, even in classes where the three-packing conclusion holds. Two families of unrestricted size admit a direct order construction. A third is obtained from integer rounding on the dual.

| Result | Scope | Proof |
|---|---|---|
| Induced partition fails (§3) | First failure at order **9**, with a deletion-minimal 20-arc witness. Also fails on a **4-connected**, properly three-colored triangulation with $\tau_{\rm fas}=\lvert A\rvert/3$ | Short contradiction at order 9, finite minimality certificate and a separate 17-vertex matching obstruction |
| General forest peel fails (§4) | **23** vertices, 63 arcs, deletion-minimal. Directed paths inside the peel are allowed | Counting on octahedral disks. Only deletion minimality needs enumeration |
| No constant bridge-component bound (§5) | For every $r\ge1$, **every** peel has at least $r+1$ such components in a properly three-colored planar triangulation of treewidth four with $\tau_{\rm fas}=\lvert A\rvert/3$ | Cycle rank and face substitution. The positive packing uses §6 |
| Rooted exact majority (§6) | **Every planar graph of treewidth at most four**, with any exact prescription on one triangle | Structural decomposition and a finite closure calculation on four vertices |
| Four feedback vertices (§7) | **Every planar orientation with $\tau_{\rm fv}\le4$**, without any acyclicity requirement on the deleted set | Six planar incidence cases and a finite order calculation. The cyclic three-vertex case has a short independent proof |
| Properly three-colored graphs (§8) | Reduction to arbitrary signs on a facial triangle packing covering all arcs. A sufficient condition via a second coloring and integer potentials | Analytic |
| Cofacial residual parity and one exception (§9) | Three strong flips for arbitrary planar duals whose nonzero imbalances modulo three lie on a face with at most one exception | Analytic, with no rank bound |
| General local reductions (§10) | Separating triangles, contraction, and explicit restrictions at degrees four and five for the rooted problem | Analytic and finite local checks |

The script `verify_astra122.py` is part of the proofs of the stated finite lemmas. No claim here has been newly checked in Lean. The separate search in §11 proves no universal assertion. There is no priority claim. For the earlier DATG results see [Astra 117](../astra117_woodall_k3_exact/report.md) and [Helium B3](../helium_b3_rank5_and_planar_3fas/report.md). The distinction between extending prescribed profiles and unrestricted packing also occurs on the cut side in [Schrijver, *Observations on Woodall’s conjecture*, §§3, 5, 7](https://homepages.cwi.nl/~lex/files/woodall.pdf). The proofs below do not require the reductions in those notes.

## 2. Dictionary

An **order triple** realizes $D$ when each arc goes forward at least twice. It is **exact** when each arc goes forward exactly twice. A feedback arc set (FAS) meets every directed cycle. The backward sets of a realizing triple are pairwise disjoint FASs. Conversely, topologically sort the complements of three disjoint FASs. A finite acyclic digraph has a source, since following predecessors indefinitely would repeat a vertex, so repeated source removal gives each sort. A triple is exact precisely when its backward sets partition the arcs. Equivalently, the three classes partition the arcs and reversing any one class gives a DAG. For this converse, sort the three flipped DAGs.

In a connected plane graph use the sphere and direct each dual arc from the left face to the right face. A dicut is a nonempty boundary with all arcs pointing out of one shore. A dijoin hits every dicut. A directed simple primal cycle gives a dual dicut by Jordan separation. In the other direction, along a dual facial walk the changes of shore occur equally often each way. Thus the primal edges of a dual dicut form a nonempty balanced digraph, which decomposes into directed simple cycles by successively extracting cycles. This proves the FAS–dijoin correspondence, also for packing. A dual minimum dicut of at least three excludes primal loops and opposite pairs. A repeated primal direction can be simplified for the order theorem and restored by duplication. Components can be treated separately. The results below give the corresponding unweighted Woodall assertions for the indicated plane duals.

A **peel** is a set $J$ of primal arcs for which every directed simple cycle $C$ satisfies
$$
1\le |C\cap J|\le |C|-2.
$$
Equivalently both $J$ and its complement are acyclic, and no unselected arc $uv$ has a return path from $v$ to $u$ in $J$. Indeed these are precisely the violations with zero, all, or all but one arc selected. Peel restrictions to subgraphs remain peels. Each member of any three-packing is a peel, and every directed triangle has exactly one selected edge. These facts use no assumption on directed two-step paths in $J$.

Write $R_J=G^*\setminus J^*$ for the undirected dual residual, counting isolated dual vertices, and $b_c(J)$ for the number of its connected components containing at least one bridge. Two useful identities are
$$
\#\operatorname{comp} R_J=1+|J|-|V|+\#\operatorname{comp}(V,J),\qquad
e^*\text{ is a bridge of }R_J
\iff \text{the ends of }e\text{ are connected in }(V,J)
\quad(e\notin J).
$$
The components of $R_J$ are the faces of the spanning plane subgraph $(V,J)$. Deleting primal edges outside $J$ merges precisely the incident faces, with already identical faces unchanged. Euler's formula gives the count. Adding $e$ to $J$ increases that count exactly when its ends were connected, proving the second identity.

Mechanism A asks for a partition with acyclic internal arcs and acyclic cross arcs. This is exactly a peel with $b_c=0$. Internal arcs give a peel because a cross arc cannot close an internal path. Conversely take the undirected components of a bridge-free-residual peel. By the second identity all arcs internal to those components belong to $J$. Mechanism B asks for a peel that is an undirected forest, or more generally one with $b_c\le2$. The previously proved extension theorem for such peels is unaffected by the examples. Our arguments concern **existence** of these first choices.

## 3. Failure of the induced partition

### 3.1 A smallest-order witness

Write $uv$ for $u\to v$. Start with triangle 012 on the sphere and successively insert vertices $3,4,5,6,7,8$ in faces $012,123,134,145,234,347$, joining the new vertex to the three corners. The following 21 arcs orient that triangulation.

```text
01 20 03 12 13 23 41 24 34 51 35 45 61 64 56 72 37 74 38 48 87
```

**Theorem 3.1.** Even after deletion of $24$, this graph has no induced partition as in A. Deleting any further arc restores A. Every planar orientation on at most eight vertices has A, with at most three parts.

**Proof of failure.** Call the parts colors. On each directed triangle exactly two vertices have the same color, since both a monochromatic and a totally cross triangle are forbidden.

Suppose $s$ is a sink on the three spokes from a rim $x\to y\to z\to x$. Suppose also that the spokes $xs$ and $ys$ each lie in a directed triangle, possibly using vertices off the rim. Then $x$ and $s$ must differ. Otherwise the triangle through $xs$ gives a cross return path $s\to w\to x$. If $y$ differs from $s$, continue by $x\to y\to s$ to get a cross closed walk, impossible. Thus $y$ has the common color. Applying the same argument to $ys$ forces $z$ to have it too, contradicting the rim. Reversing all arcs gives the source version.

Apply the sink rule first at $3$ on the cyclic rim $(1,2,0)$ using triangles 134 and 237. It gives $1\ne3$ in color. At $1$ on $(4,5,6)$ use 134 and 135 to get $4\ne1$. In the reversed graph use sink $3$ on $(4,7,8)$ with 134 and 237 to get $4\ne3$. This makes directed triangle 134 totally cross. None of the arguments used $24$. In contrast, $\{74,12,45,72,13\}$ is a forest peel even before deletion of $24$, checked by transitive closure in the verifier.

**Finite proof of minimality.** A partition is encoded uniquely by numbering blocks in first-appearance order, starting with zero. At each step the next number is at most one greater than the current maximum. The verifier generates all 21,147 strings on nine vertices, tests both color subgraphs for cycles, and checks existence after each of the 20 possible further deletions. This proves inclusion minimality, without claiming a minimum edge count among all possible witnesses.

For the lower bound on order one can pad with isolated vertices and augment to a simple sphere triangulation on eight vertices. Indeed, connect components through faces, then add edges to maximality. A cut vertex would allow joining two consecutive neighbors from different components. With no cut vertex facial walks are cycles. On a face of length at least four the two alternating diagonals of four consecutive vertices cannot both already be drawn in the opposite disk, so one can be added. Orient new edges arbitrarily. Both requirements of A are hereditary under restriction.

The following gives complete enumeration for the lower bound.

1. In a simple sphere triangulation on more than four vertices pick a vertex of degree at most five, by Euler's formula. The chords among its cyclically listed neighbors are noncrossing in the disk opposite the vertex. Complete them to a triangulated polygon and take a corner incident with no diagonal. Such a corner exists by a leaf of the triangle adjacency tree, or immediately for a triangle. The tree assertion follows by splitting recursively along any diagonal. The edge from the chosen vertex to this corner has just its two facial common neighbors. Contracting the edge and suppressing the two duplicates gives a smaller simple triangulation. The inverse splits one vertex along two spokes, duplicating the boundary spokes and distributing the two intervals of intervening spokes between the two copies.
2. Starting at $K_4$, `grow` tries every such split. For deduplication start at an ordered edge, number its ends 0 and 1, and process a queue of ordered edges. Record the third vertex of the oriented face, assigning the next number on first encounter. For $(a,b)$ with third vertex $c$, enqueue unseen $(b,a),(c,b),(a,c)$ in that order. This reaches every dart by connectedness across faces and encodes the rooted map because the queue can be reconstructed from the records. Minimize over roots and reflections. The counts at orders four through eight are $1,1,2,5,14$.
3. Each eight-vertex map has 18 edges. A bit vector of length $2^{18}$ represents sets of orientation words. Enumerate all simple cycles in both senses by walking from their least vertex. Intersect their edge-direction masks and union the two senses for each cycle support. For a partition let $X$ denote the internal edge set. Its bad words are the union of the masks for cycle supports $Y$ with $X\cap Y=\varnothing$ or $Y\subseteq X$. Intersect these bad-word sets over successive partitions. In every map the intersection is empty by the time three parts suffice. This checks $14\cdot 2^{18}=3,670,016$ words, without taking any quotient on directions. $\square$

### 3.2 A 4-connected obstruction at equality

**Theorem 3.2.** A also fails on a 4-connected properly three-colored sphere triangulation with 17 vertices, 45 arcs and 15 disjoint directed facial triangles. It admits an exact majority triple.

Take the following triples as directed triangles $T_0,\ldots,T_{14}$, reading by rows. These are all the arcs, each used once.

```text
(3,2,1)   (6,5,4)   (9,8,7)    (12,11,10)  (15,14,13)
(0,1,6)   (9,0,5)   (8,2,0)    (11,4,1)    (10,9,4)
(16,7,10) (15,3,8)  (14,11,3)  (13,8,16)   (14,16,12)
```

For an oriented face list reverse the first five triples, keep the other ten, and append $(x,y,z)$ for every transitive triangle $x\to z\to y$, $x\to y$. The verifier checks 30 faces, all 90 ordered edge occurrences exactly once, one cyclic link per vertex, and connectivity after any set of at most three deletions. Thus the list gives a connected orientable closed triangulated surface of Euler characteristic $17-45+30=2$, the sphere. A proper coloring in vertex order is
$$
(0,1,2,0,0,1,2,0,1,2,1,2,0,0,1,2,2).
$$

**Proof of failure.** Each transitive face has its long edge in a triangle of index $0$ to $4$ and its two short edges in two distinct triangles of indices $5$ to $14$. If the long edge is internal, the other two edges of its directed triangle form a cross return path. Hence the intermediate vertex of the transitive face must share the endpoints' color, else the short path and return path form a cross closed walk. This forces both short edges internal. Each of the first five directed triangles selects one long edge. The forced pairs of short-edge triangles must be disjoint, since each of the last ten triangles has just one internal edge and distinct transitive faces use distinct edges. The five rows of possible pairs are

| Index | First | Second | Third |
|---|---|---|---|
| 0 | 5,7 | 7,11 | 8,12 |
| 1 | 5,6 | 5,8 | 6,9 |
| 2 | 6,7 | 9,10 | 10,13 |
| 3 | 8,9 | 10,14 | 12,14 |
| 4 | 11,12 | 11,13 | 13,14 |

If row 0 takes $(5,7)$, rows 1 and 2 must take $(6,9)$ and $(10,13)$. This leaves $(12,14)$ and $(11,12)$ for the last two rows, which overlap. If row 0 takes $(7,11)$, row 4 must take $(13,14)$ and row 3 must take $(8,9)$, blocking row 2. If row 0 takes $(8,12)$, row 3 must take $(10,14)$ and row 2 must take $(6,7)$, blocking row 1. The verifier also checks all $3^5$ choices. This proves failure. The independent order and potential certificates in `check_17` and §8 both give two forward votes per arc. The disjoint triangles force each FAS to have size at least 15, so all three have size 15. $\square$

## 4. General forest peels fail

### 4.1 An octahedral disk

Take a transitive boundary $x\to y\to z$, $x\to z$. In the octahedron let $X,Y,Z$ be opposite $x,y,z$, respectively. Remove the open boundary face and orient the disk by the four arc-disjoint directed triangles
$$
(x,y,Z),\quad(y,z,X),\quad(x,z,Y),\quad(X,Y,Z).
$$
The first three supply the already oriented boundary. The seven internal faces have triples
$$
xyZ,\quad yzX,\quad zxY,\quad xZY,\quad yXZ,\quad zYX,\quad XYZ
$$
in consistent surface order. Lowercase and uppercase are different vertices.

**Disk lemma.** Every peel selects exactly four of the twelve edges. It cannot select only $xz$ on the boundary. If the boundary is empty and the selection is a forest, some two boundary vertices are joined by a selected path whose internal vertices are strictly inside the disk.

Indeed the four directed triangles force the count. Selecting $xz$ leaves $zY,Yx$ unselected. If $xy,yz$ are also unselected, then $x\to y\to z\to Y\to x$ is unhit. A forest of four edges on six vertices has two components, so two of the three boundary vertices are in the same component. Shorten a connecting path between successive boundary visits. With no boundary edge selected, it passes through the interior. No restriction on directed two-step paths is used. As an independent check, among the $3^4$ local choices the possible forest boundary traces are precisely
$$
\varnothing,\quad\{xy\},\quad\{yz\},\quad\{xy,xz\},\quad\{yz,xz\}.
$$

We also need an **induced** version. For an A partition of this disk, the boundary is monochromatic or has three distinct colors. Here is a direct proof. If $x,z$ alone share a color the lone long edge is impossible. Suppose $x=y$ in color $A$ and $z$ has color $B\ne A$. Then $Z$ differs from $A$, and $X,Y$ each have color $A$ or $B$, by the directed triangles. If $Y$ has color $A$, the cycle $z\to Y\to Z\to x\to z$ is cross. Therefore $Y$ has color $B$. If $X$ has color $A$, use $z\to X\to Y\to x\to z$. Thus $X,Y$ both have color $B$, forcing $Z$ to differ from $B$ as well. Now $X\to y\to Z\to X$ is cross. The case where only $y,z$ agree follows by reversing all arcs and swapping $x,z$ and $X,Z$. The verifier checks that among the 81 choices just two induced peels have empty trace and one has full trace.

### 4.2 The double cone

**Theorem 4.2.** For $m\ge3$ let $B_m$ be the bipyramid on a directed rim $i\to i+1$ modulo $m$, with both apices sources to every rim vertex. Replace each of its $2m$ faces by the disk of §4.1, using the apex as $x$ and the ordered rim edge as $yz$. This simple sphere triangulation has $7m+2$ vertices and **no forest peel**. It also has no A partition. For $m=3$ every single-arc deletion admits a forest peel.

**Proof.** Suppose a forest peel selects $h$ rim edges. Then $1\le h\le m-2$ by the rim cycle. For each apex and each unselected $i\to i+1$, take its selected spoke to $i$ if present. If absent, the long spoke to $i+1$ must be absent by the disk lemma. Take instead the internal connecting path guaranteed for that empty face.

These paths, the counted spokes and the selected rim edges are edge-disjoint, with internal vertices disjoint and outside the $m+2$ original vertices. Indeed no two demands ask for the same spoke, and each disk supplies at most one internal path. Suppress the internal vertices of the chosen paths, ignoring all other edges. The resulting multigraph on $m+2$ vertices has at least
$$
h+2(m-h)=2m-h\ge m+2
$$
edges. It has a cycle, possibly two parallel edges. Unsuppressing gives an undirected cycle in the selection, a contradiction.

For A, at a fixed apex each boundary triangle has all three edges internal or none, by the induced version. Consecutive triangles share a spoke, so all rim edges have the same status. This violates the directed rim. In particular this failure uses just the caps at one apex.

For $m=3$ the graph has 23 vertices, 63 arcs and 42 faces. The checker contains eleven deletion masks. The group generated by rim rotation and interchanging apices acts on the arcs, preserving the upper-case positions in each disk. It transports the masks to all 63 deletions. The checker verifies each transported subset by union of components and two transitive closures, and independently checks three exact orders on the undeleted graph. This certifies inclusion minimality for the forest assertion. No global order minimality for forest failure is claimed. $\square$

## 5. Every constant bound on bridge components fails

**Theorem 5.1.** For every $r\ge1$ there exists a simple properly three-colored planar triangulation of treewidth four with an orientation $D_r$ such that

* the arcs partition into directed facial triangles, and $\tau_{\rm fas}=\lvert A\rvert/3$,
* three exact majority orders exist,
* every peel $J$ satisfies $b_c(J)\ge r+1$.

In particular a bound of two cannot be made universal by searching more carefully for the first peel. This result concerns the original plane dual, without choosing a new normalization of the instance.

**Proof.** We use triangle sums, identifying two facial triangles with the same directed type and retaining one copy of their arcs, drawing one disk in the other face. Reflection is allowed. No extra adjacency is created between the two open sides. A proper three-coloring matches across a triangle after permuting colors. A width-four decomposition survives these sums by joining two bags containing the common clique, as justified in §6.

Start with $B_4$. Its undecorated bipyramid is an octahedron, and each decoration is an octahedron. The octahedron is properly three-colored by opposite pairs and admits two bags of size five obtained by omitting opposite vertices in turn. It has minimum degree four, so its width is at least four. In general a width-$k$ decomposition, after removing bags contained in neighbors, yields a vertex of degree at most $k$ by choosing a vertex private to a leaf bag, or any vertex in the one-bag case. These observations establish the width for all constructions below.

**First stage.** Glue $r$ copies of $B_4$ successively along directed facial triangles, always using a free directed face in the previous copy. Each copy has multiple such faces by construction. The resulting coarse triangulation $G_0$ has $n_0=27r+3$ vertices. For any peel of any subsequent extension, its restriction $J_0$ is a peel in each copy. The undirected cycle rank of $J_0$ is at least $r$. To see this, choose one cycle of selected edges per copy by Theorem 4.2. The intersection of each new copy with all previous copies is a directed triangle, with just one selected edge. The new cycle therefore uses a fresh edge. These cycles are independent over $\mathbb F_2$ by taking the last nonzero coefficient of any proposed dependence. The dimension of the undirected cycle space is $|J_0|-n_0+\#\operatorname{comp}(V,J_0)$, since each edge outside a spanning forest gives a fundamental cycle and a forest supports no nonzero cycle. Consequently $R_{J_0}$ has at least $r+1$ components by §2.

**Second stage.** In every coarse face glue a fresh copy of $B_4$, along a face of matching directed type. Both types occur, for example $xyZ$ is directed and $xZY$ is transitive in §4.1. By Theorem 4.2 every restriction of a peel to such a copy has an unselected edge with ends connected by selected edges. Otherwise its selected components would be induced, giving A. This edge stays unselected with connected ends in any extension, hence supplies a residual dual bridge by §2.

Here is why bridges from different coarse residual components cannot coalesce. Project each refined open face to the coarse face that contains it. A dual step along an unselected edge either stays above the same face or traverses an unselected coarse edge. Thus any residual walk projects to a walk with possible pauses in $R_{J_0}$. This still holds after further subdivisions of faces retaining the old edges. A bridge supplied by a copy in face $f$ has an incident refined face projecting to $f$, including when the bridge comes from a seam edge. Each coarse component therefore has a different bridge-containing component over it.

**Third stage.** Saturate the triangulation as follows. In a properly three-colored triangulation the cyclic color orders around the coherently oriented faces alternate across each edge. Choose one of the two facial types. Every edge lies in exactly one chosen face. Replace each chosen face by the octahedral disk, now with arbitrary existing boundary orientation. For each boundary arc $u\to v$, make its incident disk triangle directed by using $v\to W\to u$, where $W$ is opposite the third corner. Direct the inner triangle cyclically. These four disjoint directed faces partition the disk edges. Over all chosen disks they partition the final edge set. Color each new vertex as its opposite and use the same width-four gluing argument. The preceding lower bound on $b_c$ persists.

By §6 the final graph has an exact majority triple. The disjoint directed triangles give $|A|/3$ as a lower bound on each FAS, with equality since the three backward sets partition $A$. The first two stages have $n_0$ and $n_1=n_0+27(2n_0-4)$ vertices. The third gives $n_2=n_1+3(n_1-2)=5940r+222$. $\square$

**Concrete replay.** For $r=2$, `check_large` constructs a 12,102-vertex sphere with 36,300 arcs and verifies all 12,100 packed triangles. It chooses seams using local exact profiles, matches dissenting voter labels and checks acyclicity of each whole flipped graph by source removal. The three resulting residuals have respectively 759, 295 and 708 bridge-containing components. These three counts concern particular choices. The bound of three for **every** peel follows from the independent-cycle and projection proof above.

## 6. A rooted theorem for planar graphs of treewidth at most four

**Theorem 6.1 (computer-assisted).** Every orientation of a finite simple planar graph of treewidth at most four has three linear orders realizing each arc forward *exactly* twice. On any specified triangle one may prescribe the three restricted orders arbitrarily, subject only to the same exact condition.

Treewidth at most four means there is a tree of bags of at most five vertices each. Every vertex belongs to a nonempty connected subtree of bags and both ends of each edge occur together in a bag. Treewidth is the minimum possible maximum bag size minus one. All tree decompositions here are finite. The theorem covers unbounded graphs of minimum degree four, for example the suspensions of cycles of length at least four. In that example put the two nonadjacent apices in every bag of a width-two fan triangulation of the cycle.

### 6.1 Interfaces

A profile is an unordered multiset of three orders. It is *exact* on a pair if one order compares the vertices one way and the other two the opposite way. Its majority must agree with any specified arc. When two sides share a profile on their intersection, permute the three voters on one side to match. In each voter concatenate the two lists in each gap between successive common vertices, including the end gaps. This preserves both restrictions. One may thus attach any number of pieces along a tree of bags, provided the restrictions match. A prescribed labeling at the root is recovered by one global permutation.

On a cyclic triangle the profile is unique even under the weak majority requirement. Each order must have at least one dissent, so all three have one and the dissents are different. On a transitive triangle $a\to b\to c$, $a\to c$ the exact possibilities are
$$
(abc,abc,cba),\quad(abc,acb,bca),\quad(abc,bac,cab).
$$
Indeed the unique order with $c$ before $a$ is $cba,bca$ or $cab$, and its choice forces the remaining two. Thus arbitrary existing profiles cannot always be matched by voter relabeling. In fact allowing unanimities gives nine transitive types. Of the six extra types one handles just four of the eight possible stars of a fourth vertex, two handle five, and three handle six, even allowing weak majorities on the star. This follows by enumerating the multisets of three permutations and all insertion positions in `check_triangle_profiles`. Thus extending an arbitrary weak prescription already fails on a tetrahedron.

### 6.2 Reduction to a 4-connected triangulation

Several elementary facts will be useful. Treewidth does not increase under taking minors. For contraction replace both ends by the new vertex in every bag. The two old subtrees meet and their union is connected. A clique fits in one bag by the intersection property of subtrees of a tree. To see this, root the tree. Among the highest nodes of the pairwise intersecting subtrees choose a deepest one $z$. In any intersection with its owning subtree the two highest nodes both lie on the root path to the intersection. Thus the other subtree contains $z$ as well. Completing every bag to a clique gives a graph with no induced cycle of length at least four. In such a purported cycle choose a vertex whose bag subtree has deepest highest node. Both of its cycle neighbors contain that node by the same root-path argument, so they are adjacent.

Split disconnected graphs and graphs with cut vertices at those separations. In a 2-connected graph split at a separating pair $u,v$ and add the edge $uv$ to each side if missing, using a common arbitrary direction. Every component after deletion of the pair sees both vertices, by 2-connectivity. Each augmented side is a minor, using a path with internal vertices in the opposite side to obtain the edge. Induct on the number of vertices. Any prescribed triangle lies on one side. Use it there first, then match the intersection. An exact oriented edge has a unique unordered profile. Graphs with at most three vertices are immediate.

In a 3-connected plane graph, facial walks are simple cycles. Indeed a repeated vertex on a face would give a separating curve through the vertex by joining two occurrences through the face, contradicting 2-connectivity. A facial cycle has no chord in the graph. A chord drawn in the opposite disk separates the interiors of the two boundary paths, so deleting its ends would disconnect them. Thus a face of length at least four has a missing chord in the graph that belongs to the completed bags, by the preceding cycle argument. Draw it inside the face and orient it arbitrarily. This preserves 3-connectivity and the same tree decomposition. Repetition gives a triangulation.

If there is a separating triangle, cut into the two smaller triangulations meeting in that triangle. Solve the side containing the prescription first, then prescribe its resulting profile on the common triangle of the second side. If there is no original prescription, choose any exact triangle profile first. A simple sphere triangulation on at least four vertices is 3-connected. The neighbors of each vertex form a cyclic list with edges between consecutive entries, so after deleting one vertex paths can be rerouted around it. When one vertex has already been deleted, the second vertex's neighbor cycle minus that first vertex is still connected and the same rerouting works. In a 3-connected triangulation any separating triple $S$ forms a triangle. Every component of the deletion sees all three members. Take the union of faces meeting one such component. Edges between this collection and its complement have both ends in $S$, since a face containing a vertex of the component belongs to the collection and there are no edges between different components. This boundary is nonempty by connectedness of the face adjacency graph (join interior points by an arc avoiding vertices), and has even degree at each vertex by counting transitions around it. On three vertices the only such simple graph with an edge is the triangle. Both sides must contain vertices, since two components both adjacent to all three vertices cannot be placed on the same side. Contract one component to a vertex joined to the three corners. Its three spokes divide that disk into regions each missing a corner, precluding the other connected component. Hence it suffices to handle $K_4$ and 4-connected triangulations. For $K_4$ every exact triangle profile accepts each of the eight incident stars. This follows from the four profile types above by trying all $4^3$ insertion slots per type, verified in `check_triangle_profiles`.

### 6.3 The five-vertex bags

Let $G$ be a 4-connected sphere triangulation of width at most four. It has at least six vertices by the planar edge bound and minimum degree four. Fix a tree decomposition and repeatedly contract a tree edge whose one bag is contained in the other, keeping the larger bag. Connectivity of vertex subtrees is preserved. At least two bags remain. For each tree edge the intersection separates the graph. Each side has a vertex missing from the opposite side by noncontainment, and edges cannot cross the separation by the subtree condition. Hence every intersection has size four and every bag has size five.

Each such separator $S$ induces a chordless quadrangle. Every component of $G-S$ sees all of $S$ by connectivity. There are exactly two components, since contracting three would give a $K_{3,3}$ subgraph after deleting extra edges, impossible by the planar bipartite edge bound. Contracting two gives a plane $K_{2,4}$ on those components and $S$, possibly with extra edges within $S$. In the $K_{2,4}$ subdrawing the four paths between the two component vertices are cyclically ordered, and consecutive paths bound the faces. Thus an edge within $S$ can only join consecutive vertices in that order. As in the preceding face-boundary proof there is a nonempty even subgraph on $S$. The only possibility is the full four-cycle. The components lie on opposite sides, also seen from the $K_{2,4}$ drawing with all four rim edges restored. Each of the four quadrilateral faces between consecutive paths is split by a rim edge into two triangles, one at each apex.

Fix a bag $B$. For each incident tree edge, the branch away from $B$ contains, outside $B$, exactly the component on its side of the corresponding separator. Indeed both sides are nonempty outside the separator and there are exactly two components. Every vertex outside $B$ is in exactly one such branch. The separators of distinct branches are distinct, since for a shared separator the unique member of $B$ off that separator is on the bag side in both cases, forcing the same opposite component in two disjoint branches. Each branch therefore occupies one open disk bounded by its separator, with no other vertex of $B$ in the disk, and all vertices in that disk belong to the branch. Removing the branches leaves the embedded graph induced on $B$ whose faces are these quadrangles and original triangles. More explicitly, the disks have boundaries on $B$ and disjoint interiors, since each is a component of the complement of the drawing on $B$ and they contain disjoint nonempty sets of branch vertices. Within such a disk no other edge on $B$ is possible because its boundary is chordless. Every face outside them is unchanged.

Choose one incident separator $Q=(0,1,2,3)$ in cyclic order and call the remaining vertex $4$. Besides the rim, the only possible edges on $B$ are spokes $i4$. Each other quadrangle contains $4$ and three consecutive vertices of $Q$. If the omitted rim vertex is $i$, the quadrangle replaces $i$ by $4$ in $Q$. Its spokes go to $i-1,i+1$ and the spoke to $i+2$ is absent by chordlessness (indices modulo four). There are at least two spokes, since otherwise no triangle or quadrangle through $4$ could bound its incident faces. Every gap between consecutive spokes contains at most one omitted spoke, as each resulting face has length at most four. This gives exactly the following allowed shapes.

* Four spokes give no further quadrangle.
* Three spokes give one further quadrangle.
* Two opposite spokes give two further quadrangles.

The bag tree is now rooted at a bag containing the prescribed triangle, which exists by the clique property. In a nonroot bag choose the parent separator as $Q$. At the root choose any incident separator as $Q$. Each child inherits the cyclic labeling of its separator from the parent. For a quadrangle replacing $i$ by $4$, the new vertex takes label $i$ in the child. A prescribed triangle there must be $i,i+1,4$ with both requisite spokes present.

### 6.4 Exhaustive finite lemma

Every bag will be assigned a triple of orders exact on **all pairs in the bag**, including nonedges. On actual edges it must have the input majority. The following finite check supplies compatible choices. It is important that a set of possible profiles is passed across each quadrangle.

For a rim word $t$ with bit $i$ indicating $i\to i+1$, let $P_t$ consist of all exact four-vertex profiles with that majority on the rim. Enumerate multisets of three permutations of four elements and reject any unanimous pair. The sizes for $t=0,\ldots,15$ are
$$
16,35,35,42,35,68,42,35,35,42,68,35,42,35,35,16
$$
with total 616. A local type consists of $t$, a spoke incidence mask $m\in\{15,14,13,11,7,5,10\}$, and a submask $s$ of $m$ recording $i\to4$. This gives $16(16+4\cdot8+2\cdot4)=896$ types. Child rim words are already determined by the type.

For each type form a relation whose rows give the parent profile and the zero, one or two child profiles of one admissible five-vertex profile. For each $p\in P_t$ try all $5^3$ ways of inserting vertex $4$. Require all four new pair counts to be one or two, check the majority on present spokes, and restrict to each child replacing its omitted rim vertex by $4$. This lists exactly the desired rows because deleting $4$ recovers the original triple. The same rows can be filtered by prescribing the restriction to one triangle of the type.

A guarantee is a set of parent profiles all of which extend through a particular subtree. Given one guarantee per child, take all parent entries of rows whose child entries belong to the chosen guarantees. Denote this subset of $P_t$ by $A$. With no children this simply projects all rows. The following recurrence uses only sets on at most four anchors.

1. Start with $\mathcal G_t^{(0)}=\{P_t\}$.
2. For each $t$, run through all its types and all tuples of child sets in the current families for their rim words. Collect all sets $A$ from these choices. Keep just the distinct inclusion-minimal sets, defining the next family for $t$.
3. The total family sizes after the first three rounds are $68,64,64$. The second and third families agree entry by entry. In the stable families the counts by set cardinality are
$$
16:2,\quad28:4,\quad29:8,\quad31:8,\quad32:8,\quad33:16,\quad44:2,\quad64:8,\quad66:8.
$$
4. At the root run through every type, every present triangle, and all exact profiles of that triangle agreeing with its oriented edges. Form $A$ using the corresponding filtered rows for each tuple of the other child guarantees. For **every** stable guarantee of the distinguished neighbor across $Q$, check its intersection with $A$ is nonempty. All 5,120 choices of type, triangle and prescription pass, totaling 54,400 checks including the choices of guarantees.

These finite assertions are proved by exhaustive enumeration in `check_tw4`. A set is a bit mask on the 616 profile indices. Inclusion is bitwise intersection equal to the smaller set. Independent enumeration of triangle prescriptions checks even for missing rows.

To justify the inference, every nonroot subtree admits at least one stable guarantee for its parent rim word. Induct upward. Choose guaranteed sets for the children, using the empty tuple at a leaf. The projected set $A$ contains an inclusion-minimal candidate of that rim word, and this candidate belongs to the stable family by the equality of the two rounds. For each of its profiles the defining row and the child guarantees give compatible extensions. The root intersection test therefore supplies compatible profiles everywhere, preserving the prescribed triangle. Gluing along the bag tree gives three total orders. All arcs lie in bags and hence receive exactly two votes. This proves Theorem 6.1. $\square$

## 7. A feedback vertex set of size at most four

**Theorem 7.1 (computer-assisted).** If $D$ is planar and deleting at most four vertices makes it acyclic, it has three disjoint feedback arc sets. In this section the orders may include unanimous pairs.

### 7.1 Inserting a DAG into three orders

Call the deleted vertices anchors $Z$, and fix a topological order $L$ of $H=D-Z$. Let $P=(p_0,p_1,p_2)$ be three orders of $Z$. A slot $s=(s_0,s_1,s_2)$ has coordinates from zero to $|Z|$. Insert $h$ after the first $s_i$ anchors of $p_i$, ordering all vertices of $H$ tied in this gap by $L$. Write
$$
M_P(s)=\{z\in Z:\#\{i:\operatorname{index}_{p_i}(z)<s_i\}\ge2\},
$$
with indices starting at zero. This is precisely the set of anchors beating $h$. On its prescribed neighbor set $Q$ it must give the specified in-neighbors of $h$.

Define $s\preceq t$ to mean that $s_i>t_i$ at most once. Then $h$ earlier than $k$ in $L$ beats $k$ if $s(h)\preceq s(k)$. Indeed a tied coordinate agrees with $L$. Write $s\sim t$ if both comparisons hold. This notation does not assume transitivity. Consequently it suffices to verify the anchor comparisons, the individual neighbor masks, and the directed slot comparison on each $H$-edge. Any family of pairwise compatible slots ($s\sim t$) works for arbitrary edges in topological order. Arbitrarily many vertices may use the same slot.

**Cyclic three-anchor case by hand.** For the directed triangle $0\to1\to2\to0$ take $P=(012,120,201)$. Encode subsets by adding $2^z$ over their members. The following slots are pairwise compatible.

| Mask | 0 | 1 | 2 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| Slot | 120 | 130 | 220 | 121 | 122 | 320 | 123 |

The entries follow by the index rule. Every slot is obtained by increasing at most one coordinate of $120$, proving compatibility. Only mask $3$ is omitted. Every proper partial specification can therefore be completed. At most two vertices can see all three anchors, since three such vertices would give $K_{3,3}$, impossible by the bipartite plane edge bound. Cyclically renaming the anchors makes any one of the three two-element masks the omitted one. Choose a mask absent from the at most two full specifications. The same proof works without planarity when some two-element mask is absent from the full specifications.

### 7.2 Six planar incidence cases

For the general result pad $Z$ to four, by isolated vertices if necessary. Label it $0,1,2,3$. A vertex in $H$ is high if it sees at least three anchors, otherwise low. Use the sphere drawing of the bipartite incidence graph consisting of high vertices, anchors and all edges between these two sets. The high vertices have specified neighborhoods of size three or four. A graph with $q$ high vertices has at most $2(q+4)-4$ such edges, so the sum over high vertices of $(|Q|-2)$ is at most four. This edge bound follows from facial lengths at least four and Euler for connected simple bipartite plane graphs on at least three vertices, with forests immediate. Disconnected components may first be joined in faces, swapping the sides of a component if needed.

An allowed pair in the table below can be either an actual anchor edge or the two anchor neighbors of a low vertex. Missing anchor arcs may be specified arbitrarily on allowed pairs. The same applies to unused entries for high vertices in the first two rows. The extra entries there are only requests for slots, with no embedding assumptions. Write $K$ for all six pairs, $C=\{01,12,23,03\}$, and $C^+=C\cup\{02\}$. In this section strings like $02$ denote **sets** of anchors.

| Case | Allowed pairs | High neighborhoods in order | Specifications | Left after common slots |
|---|---|---|---:|---:|
| I | $K$ | 012, 013, 023, 123 | 262,144 | 0 |
| II | $K-\{23\}$ | 012, 012, 013, 013 | 131,072 | 0 |
| III | $C^+$ | 0123 | 512 | 0 |
| IV | $C^+$ | 0123, 012 | 4,096 | 8 |
| V | $C^+$ | 0123, 012, 023 | 32,768 | 192 |
| VI | $C$ | 0123, 0123 | 4,096 | 132 |

We justify exhaustiveness, including the geometry needed in the last three rows. A new edge or two-edge path between anchors, with its interior disjoint from the drawn incidence graph, has both ends on a common face. A new high vertex in a face can see only anchors on its boundary. The drawing of $K_{2,k}$ for $k=3,4$ consists of $k$ internally disjoint paths between the high vertices, with successive paths bounding its faces. This follows by successively drawing one more path in a face between consecutive paths.

* With only triples and no repeats, use I. With a repeat, draw the two stars on 012. The remaining anchor 3 lies between two consecutive paths, say via 0 and 1. No new pair 23 is possible. A third star on 012 is excluded by $K_{3,3}$. Any further triple must use 3, hence lies in that same face and uses 013. At most two such stars fit. This gives II.
* Suppose one high vertex $u$ sees all four anchors and no other high vertex exists. Cutting out a small open neighborhood of the four spokes and their endpoints displays the four anchors in cyclic order on a single boundary. More explicitly, take a small regular neighborhood of the star tree. The complementary disk sees one interval at each leaf for the other incident arcs, in the cyclic order of the spokes. Two paths realizing opposite diagonals with distinct endpoints would cross there. The allowed pairs are contained in $C^+$ after relabeling. This gives III.
* Let $u$ see all four and $v$ see 012. Draw $K_{2,3}$ on those anchors and put the fourth spoke $u3$ in the face between 0 and 2, after relabeling. The faces have anchor sets $01,12,023$. A further triple $w$ must see 023 and lie in the last face. Its three spokes divide that face into the three regions with anchor pairs $03,23,02$. To see which high vertices occur there, the old boundary walk is $0,u,3,u,2,v,0$. Cutting along the new spokes leaves the arcs $0,u,3$ and $3,u,2$ on the first two regions and $2,v,0$ on the last. There is no room for another high vertex by the edge bound. This gives IV and V.
* Two full neighborhoods give the $K_{2,4}$ drawing, with one anchor pair per face. This is VI.

For clarity, here is the entire regional information used for IV–VI. A row entry gives boundary high vertices followed by the anchor set.

| Case | Regions |
|---|---|
| IV | $(uv,01),(uv,12),(uv,023)$ |
| V | $(uv,01),(uv,12),(uw,03),(uw,23),(vw,02)$ |
| VI | $(uv,01),(uv,12),(uv,23),(uv,03)$ |

A low vertex in one of these faces can have high neighbors only on the indicated boundary. An edge between low vertices has both ends in the same face. Edges between high vertices need not be drawn for this reasoning, since the incidence subgraph alone already separates the regions.

### 7.3 Proof of the finite order lemma

For a row with allowed pairs $E_0$ and high neighborhoods $Q_j$, try both directions of every allowed pair and every subset of each $Q_j$ as that high vertex's in-neighbors. This gives $2^{|E_0|+\sum_j|Q_j|}$ specifications. We describe the full positive certificate algorithm in `check_fvs4`. It uses two tests in succession.

**Common slots.** Partition the four anchors into three labeled sets $A_i$. In voter $i$ order $A_i$ first and its complement last, trying every permutation within each list. Permuting voters allows using just first-appearance labels for the sets. Use the center $(|A_0|,|A_1|,|A_2|)$ and increase any single coordinate by any allowed amount, including zero. These slots are pairwise compatible as in §7.1. Also use the triples obtained by reversing all orders and replacing each coordinate $s_i$ by $4-s_i$, which complements the masks and reverses the anchor comparisons.

Group these families by the majority orientation on $E_0$. Discard a family unless its masks restricted to every pair in $E_0$ include all four subsets. This also handles singletons and empty requests, since every anchor occurs in some allowed pair. For each remaining family remove from the outstanding specifications the Cartesian product of its mask projections on the $Q_j$. All these choices work simultaneously by compatibility. The number left in each row is in the last column of the table. A leftover here says only that this particular sufficient test missed the specification.

**Regional slots.** For each leftover, require success separately for every permutation of the high vertices as they might occur in $L$. Enumerate the $\binom{26}{3}=2600$ multisets of three anchor orders. Retain those with the requested majorities on $E_0$. Compute all $5^3$ slot masks. Enumerate one matching slot per high vertex. For every earlier–later high pair in the chosen permutation require $\preceq$ in that direction.

In each listed region require one compatible family of low slots as follows. For every pair of anchors of the region and every subset of that pair, form the list of slots giving that subset on the pair and compatible in both directions with every high slot on the boundary. Choose a shortest list, try each slot in it, drop all requests met by this slot, and intersect the remaining lists with its compatibility neighborhood. An empty list fails and no remaining requests succeeds. This is exhaustive by conditioning on the slot used for the chosen request. Different regions may choose different families. The check succeeds for **every** remaining specification and permutation, allowing the anchor orders and high slots to depend on both.

Now take the actual order of the high vertices in $L$. Each low request on at most two anchors extends to a request on a regional pair, including when it sees no anchors. The geographic restrictions and the preceding tests cover all four types of comparisons, between anchors, between anchors and $H$, between high vertices, and on $H$-edges incident with low vertices. The insertion argument proves Theorem 7.1. $\square$


## 8. Triangle packing and a pair of vertex colorings

### 8.1 Saturation is an exact reduction on three-colorable graphs

**Theorem 8.1.** The following universal statements are equivalent.

1. Every orientation of a simple three-colorable planar graph admits three disjoint FASs.
2. Every such orientation admits an exact triple.
3. On every properly three-colored simple sphere triangulation, choose either class in the alternating two-coloring of its faces. Direct each chosen face cyclically, choosing its sense independently. Every resulting orientation admits three disjoint FASs.

Each chosen triangle can be directed independently since the chosen faces partition the arc set. Each FAS has size at least $|A|/3$. Thus a three-packing, if present, must use the full budget with equality.

**Proof of equivalence.** Statement 2 implies 1 and 1 implies 3. For the other direction, it suffices to work in a 2-connected block. Disconnected pieces and pieces sharing a cut vertex glue their orders as in §6.1, and single edges are immediate.

Here are details of completion preserving a proper three-coloring. A face boundary of a 2-connected simple plane graph is a cycle. Leave triangles alone. On each edge of a longer face put a new vertex in the face adjacent to both ends, with the missing third color. At a corner join the two consecutive new vertices directly if their colors differ. If equal, insert a fresh vertex between them adjacent also to the corner, giving it the unused color on that corner triangle. This is an annular strip of triangles inside the face. The remaining polygon has distinct new vertices, consecutive colors different and no preexisting diagonals between them. When three consecutive colors are distinct, clip off the middle ear, continuing until the polygon is triangular or no such ear exists. In the latter case distance-two colors agree everywhere, so two colors alternate and one can cone to a vertex of the third color. These operations are in separate disks. They create no repeated edges. Orient all added edges arbitrarily.

Apply the third stage of §5 to the completed triangulation. Around every edge exactly one of the two incident faces in the resulting sphere belongs to the displayed directed packing. Hence this packing is a class of the face two-coloring, since every edge joins opposite classes in the connected dual. By 3 the new orientation admits three disjoint FASs. On each packed triangle each FAS takes exactly one edge, so the three sets partition all arcs. In topological orders of the complements each selected edge is necessarily backward in its own voter because the other two edges form a forward return path. Restrict to the original vertices to get exact orders. This proves 2. $\square$

### 8.2 An integer-potential theorem

**Theorem 8.2.** Let $T$ be a sphere triangulation with a proper three-coloring $p$ and an orientation $D$. Suppose there is also a proper four-coloring $q$ for which the digraph on every two colors is acyclic. Then $D$ admits an exact majority triple. In particular an ordinary acyclic four-coloring suffices on this class.

**Proof.** Identify the colors of $p$ with $\mathbb Z/3$ and those of $q$ with the two-bit vectors. Index the three nonzero two-bit differences by $0,1,2$. Label an edge $uv$ by the index $\ell$ of $q(u)\mathbin{\rm xor}q(v)$. Every triangle receives three distinct labels. On a traversal $u,v$ let $\epsilon=1$ if $p(v)-p(u)=1$ modulo three and $-1$ otherwise. For each $k$ modulo three give this traversal the integer increment
$$
d_k(u,v)=\epsilon\big({\bf1}_{\ell=k}-{\bf1}_{\ell=k+1}\big).
$$
It changes sign on reversal. Around a face $\epsilon$ is constant and the two nonzero increments cancel. Around a simple cycle the sum is therefore zero, by summing over the faces on one side with internal edges cancelling. Splitting at repetitions gives zero on every closed walk, with immediate backtracks cancelling. Thus summing from a fixed root defines an integer height $h_k$ with these edge differences. The construction needs a sphere or, more generally, vanishing periods.

Each arc increases one height, decreases another and ties in the third. At a fixed $k$ all tied edges have one common nonzero two-bit difference. Their connected components use at most two $q$-colors because adding this same difference twice returns to the original color. Thus the tied arcs form a DAG. Order by increasing $h_k$ and break ties by a topological order of that DAG. Each arc receives exactly two votes. $\square$

For §3.2 take $p$ as displayed there and
$$
q=(1,0,2,1,1,0,3,1,0,2,0,3,1,3,0,2,2).
$$
The verifier integrates the heights, checks every edge difference and all three tie DAGs, and reconstructs the exact triple. Thus the second coloring can certify the packing where the induced partition is impossible.

**Sharp limitation.** Take the octahedron with independent pairs $(0,2),(1,3),(4,5)$. For each earlier pair $(x,y)$ and later pair $(z,w)$ orient their square $x\to z\to y\to w\to x$. The three squares partition the edges. Different independent pairs must use disjoint color sets. With four colors at least two of the pairs are each monochromatic, so their square is a directed bichromatic cycle. The verifier checks all 96 proper four-colorings and an exact majority triple. The obstruction also persists under §5 saturation since proper colorings and the absence of bichromatic dicycles restrict. This rules out universal use of the second coloring in Theorem 8.1.

### 8.3 All directed triangles can be rainbow while a square misses two colors

This obstruction to a local test already occurs at saturation. Take instead a directed four-cycle with both apices sources, and saturate this octahedron by the third stage of §5. Give all **old** edges dissent label 0. Each old facial triangle is transitive, so these labels are realized on it by two forward orders and the reverse order. Each new octahedral disk admits exact orders extending that boundary by §6. Use their dissent labels on the new edges. All directed triangles are rainbow. Indeed any triangle containing a new vertex lies wholly in one disk, and the old octahedron has no directed triangle. The original square still uses only 0. The verifier constructs a labeling on the 18 vertices and checks all triangles, finding 18 directed ones, covering every edge. Choosing the cyclic sense of the inner triangle as in `saturation_disk` fixes the example.

Consequently even an integral decomposition satisfying **all** directed triangle rows need not by itself work on the longer cycles. This pinpoints the limitation of using only the directed-triangle incidence matrix, including its total unimodularity. The earlier fixed Schnyder color obstruction in Astra 117 §7.1 concerns a different constraint. The arguments above use order extension or height differences to control cycles of every length.

## 9. A replacement for component counting

### 9.1 Cofacial parity

**Lemma 9.1.** Let $R$ be a set of available arcs of a digraph $D$, with at least two available arcs on each directed cycle. Suppose that for some vertex $a$ there are bits $t(v)$ on $V-\{a\}$ with
$$
uv\in R\ \Longleftrightarrow\ t(u)\ne t(v)
\qquad (u,v\ne a,\ uv\in A).
$$
Then $R$ splits into two FASs.

**Proof.** Color an available arc by the bit of its tail, except that an arc $a\to v$ receives $1-t(v)$. Traverse any simple directed cycle starting at $a$ if it contains $a$, anywhere otherwise. Between consecutive available arcs in the linear traversal, the intervening arcs preserve the bit. The bit after the first available arc of such a pair is the opposite of its color, including when that arc leaves $a$. The next available arc therefore has the opposite color. There are at least two of them. $\square$

**Plane version.** Let $H$ be a connected plane digraph and let $P$ be a subset of its arcs. Suppose every dicut contains at least two members of $P$ and every vertex of odd undirected degree in $P$ is incident with one common face $f$ of $H$. Then $P$ splits into two dijoins. Zero-weight arcs outside $P$ remain in the graph when defining dicuts.

To see this, apply the lemma on the plane dual with $a$ the vertex for $f$ and $R=P^*$. Every undirected simple dual cycle avoiding $a$ crosses an even number of $P$-edges. The primal vertices on the side away from $f$ have even $P$-degree, so this follows by summing degrees. Indeed a vertex incident with $f$ can reach the dual vertex $a$ through that face without crossing a cycle that avoids $a$. Equivalently one can sum the dual face lengths counted just on $R$ inside the cycle. Backtracks contribute zero modulo two. Path parity from a root in each component of the dual minus $a$ is therefore well defined and supplies $t$. The same argument works with parallel pairs. A dual loop would violate the directed cut assumption. Directed dual cycles have at least two available arcs by §2, and the split transfers back.

Thus a primal peel extends whenever all primal faces of odd residual boundary length meet one vertex, independently of $b_c$. This is an extension test for an actual first choice.

### 9.2 Rounding with one specified coordinate

The next lemma and proof detail the rounding step so the all-rank assertion does not rely on a matroid classification. The underlying construction is the source–sink lift and uncrossing method in [Astra 117, §§2–3](../astra117_woodall_k3_exact/report.md), related to the active sets of [Abdi, Cornuéjols and Zlatin](https://www.andrew.cmu.edu/user/gc0v/webpub/dijoins-SIDMA.pdf). We use the embedding of the lift and a prescribed parity at an exceptional vertex.

Let $G$ be a connected loopless digraph with at least two vertices and all dicuts of size at least three. For $v\in V$ put $d_v=d^+(v)+2d^-(v)$. For $X\subseteq V$ write $d(X)=\sum_{v\in X}d_v$ and $i(X)$ for the number of arcs with both endpoints in $X$. Write $m=|A|$. The polytope
$$
\begin{aligned}
a(V)&=m,\qquad \lfloor d_v/3\rfloor\le a_v\le\lceil d_v/3\rceil,\\
1+i(X)&\le a(X)\le d(X)-2i(X)-2
\qquad(\varnothing\ne X\subsetneq V)
\end{aligned} \tag{1}
$$
has integral vertices and contains $d/3$. For a single specified $v$ one may require either rounded value and still obtain an integral point.

**Proof.** For a proper nonempty set,
$$
k(X)=d(X)-3i(X)=|\delta^+(X)|+2|\delta^-(X)|\ge3.
$$
If both directions occur this is immediate. Otherwise use the dicut bound on one side. This proves feasibility of $d/3$, using $d(V)=3m$.

For integrality the lower set function is supermodular and the upper one submodular on crossing pairs, since each indicator of containing both ends of an edge is supermodular. Here crossing means all four regions are nonempty. At a vertex, the lower-tight sets are closed under intersection and union of crossing pairs by equality in the modular identity for $a$. So are the upper-tight sets separately.

We give the row argument. In either family complement every set containing a fixed root, subtracting its equality from the total equality. This gives rows avoiding the root and integral right sides. Two overlapping incomparable sets $X,Y$ now yield, within the transformed family, $X\cap Y,X\cup Y$ when the original rows were changed the same way, or $X\setminus Y,Y\setminus X$ if only one was complemented. This follows by undoing the complements, uncrossing, and complementing back. The region outside $X\cup Y$ contains the root.

In each family take a maximal laminar collection, meaning any two intersecting members are nested. Its rows span that family. Otherwise take an unspanned $X$ conflicting with the fewest collection members, with conflict meaning overlap without containment. Maximality gives a conflict $Y$. In the sum or difference identity for the two indicator rows, some replacement row is unspanned. Each replacement is compatible with $Y$ and with every member compatible with both $X$ and $Y$. Indeed a member inside $Y$ must be inside $X$ or disjoint from $X$, a member containing $Y$ must contain $X$, and one disjoint from $Y$ is inside $X$ or disjoint from it. Since the collection is laminar this reduces the conflict count, a contradiction.

Add the total and tight box rows to one of the two laminar families. Select a full-rank square subsystem, possible because otherwise a small perturbation in either direction annihilating all tight rows would contradict extremality. Within each family subtract from each chosen row the original rows of its maximal chosen proper subsets. This triangular operation preserves the determinant. Negate the second family. Each column now has at most one $+1$ and one $-1$. Expansion on a column with at most one entry proves determinant $0,\pm1$ by induction, since if every column has two entries their sums vanish and the rows are dependent. Nonsingularity forces absolute determinant one, proving integrality.

Finally maximize or minimize $a_v$ over this nonempty bounded polytope, attaining a vertex, for instance by successively optimizing the remaining coordinates on the optimum face. The fractional point $d/3$ and integral box endpoints force each desired rounding to occur. $\square$

### 9.3 A planar strong-flip theorem of unbounded remainder

**Theorem 9.3.** Suppose $G$ is a connected plane digraph with minimum dicut at least three. If all vertices with $d^+(v)-d^-(v)\not\equiv0\pmod3$ except possibly one lie on a common face, its arcs partition into three classes each of whose reversal makes $G$ strongly connected. No bound on the number of exceptional-residue vertices along the face is needed.

**Proof.** Discard loops, which do not affect cuts or imbalances and may be colored at the end. Deleting them only merges faces. One vertex is immediate. Replace each arc $uv$ by a new sink $s_{uv}$ with one incidence from $u$ and two from $v$. Every old vertex is now a source. The drawing follows each old edge, putting the doubled segment in a thin strip with an empty digon. A common old face still has a corresponding face incident with all its old boundary vertices. This works also for repeated boundary visits and bridges.

A set with no entering arc in this lift has some source set $X$ and a sink set $Y$ whose two suppliers are in $X$. Thus $|Y|\le i(X)$. The smallest outgoing boundary for fixed $X$ takes every eligible sink. For proper nonempty $X$ its size is $k(X)\ge3$. If $X=V$ a proper shore omits at least one sink, and if $X$ is empty no sink is eligible.

Choose an integral point of (1). At the possible off-face vertex require $a_v\equiv d_v\pmod2$. This is possible because when $d_v$ is divisible by three its third already has its parity, and otherwise the two adjacent roundings have opposite parity. At all vertices of zero remainder the required parity is automatic since $d_v\equiv d^+(v)-d^-(v)\pmod3$.

Choose one incident edge at each sink so that each source $v$ is chosen $a_v$ times. To justify existence, make $a_v$ copies of $v$. Any collection of sinks with combined supplier set $X$ sees $a(X)$ copies, at least the number of those sinks by (1) or the total equality. If a maximum matching left a sink unmatched, follow unmatched edges to copies and matched edges back from copies. All reached copies must be matched to reached sinks, or an augmenting path exists. Every neighbor of a reached sink is reached, including its matched neighbor when present. This gives fewer reached copies than reached sinks, a contradiction. All copies are used by equality of totals. Realize each match by any corresponding incidence.

On the shore $(X,Y)$ the chosen count is $a(X)-|Y|$, at least one, and the unchosen count is $d(X)-a(X)-2|Y|$, at least two, by (1). For $X=V$ the counts are one and two per omitted sink. The selected set is therefore a dijoin. In the unselected support all sinks have degree two. Its odd-degree sources all lie on the lifted common face. The plane version of Lemma 9.1 splits the unselected arcs into two more dijoins.

Every sink star has all three colors. Give $uv$ the color of its tail incidence. For any nonempty proper $X$ all three colors occur on the smallest lifted boundary. The count for color $j$ there equals
$$
|\delta^+(X)\cap F_j|+|\delta^-(X)\setminus F_j|,
$$
where $F_j$ denotes the original arcs given color $j$. An entering original arc contributes its two head incidences, with the two colors different from its own. The formula counts arcs entering $X$ after reversing $F_j$. Positivity on every such $X$ gives strong connectivity, since the set unreachable from a vertex would otherwise have no entering arc. $\square$

**Primal corollary.** In a connected simple plane orientation, suppose all faces with signed boundary imbalance nonzero modulo three, with at most one exception, meet a single vertex. Then the orientation admits an exact majority triple. In a triangulation these are exactly the transitive faces. Indeed dual divergence is the signed facial imbalance up to sign. Every dual dicut has size at least three by simplicity and §2. Apply Theorem 9.3 to the dual. Each flipped primal graph must be acyclic since a directed cycle would give a dicut in the strongly connected flipped dual. Topological orders are exact. This result applies at arbitrary rank, including to plane triangulations where the number of transitive faces is unbounded.

For example, take a bipyramid with an even rim of length $m\ge4$. Give the rim alternating colors 0 and 1, and both apices color 2. Orient the rim and the spokes of one apex by the cyclic rule $0\to1\to2\to0$, and make the other apex a source. All $m$ faces around the first apex are directed. Those around the source are transitive, with alternating signs of imbalance because the rim arrows alternate. The sum of the least nonnegative residues divided by three is $(m/2)(1+2)/3=m/2$ in either direction. Thus even the smaller of the two remainder parameters is unbounded.

### 9.4 Two exceptions can prevent this rounding

The proof of Theorem 9.3 only needs one integral point of (1) for which the sources with $d_v-a_v$ odd are cofacial. We give an example with two exceptions in which there is no such point, even on reversing the whole digraph.

Use the cube with square layers $0123$ and $4567$ and corresponding corners joined. Its arcs are

```text
40 73 30 74 51 10 45 62 12 56 32 67
```

Every nontrivial cut has size at least three. A smaller shore of size $s\le4$ spans at most $0,1,2,4$ edges respectively for $s=1,2,3,4$ by bipartiteness, and the cut has size $3s-2i(X)$. Here $d=(6,4,6,4,4,4,4,4)$. The six vertices other than 0 and 2 have nonzero residue. Only the face $4567$ contains four of them. Each other face contains 0 or 2. In the lift each added digon touches only one old vertex.

The total of 12 forces exactly two of the six nonintegral thirds to be rounded up. The four rounded down are the odd residual sources. Cofaciality therefore forces $a=(2,2,2,2,1,1,1,1)$. On $4567$ its sum is four, below $1+i(X)=5$. After reversal $d'=(3,5,3,5,5,5,5,5)$. Now the four rounded up are odd residual sources, forcing $a'=(1,1,1,1,2,2,2,2)$, which fails the lower bound on $0123$. The verifier checks all the box choices in both directions. The cube itself admits three strong flips by applying §6 to its octahedral dual. This obstruction is specific to using the box and the cofacial parity test together.

## 10. What a rooted obstruction would have to look like

### 10.1 Separators

The proof of §6.2 without the width restriction shows that the **rooted exact statement** for all plane graphs is equivalent to its restriction to 4-connected triangulations, with $K_4$ handled separately. In a 4-connected triangulation any prescribed triangle is facial. This gives a sufficient target for unrestricted planar Woodall. In the original unrooted weak problem a directed separating triangle always reduces, because its profile is unique. For a transitive separator the three exact profiles in §6.1 already disagree as multisets. A mere permutation of voters need not match two existing solutions. This does not show that the two sides cannot be solved again with compatible profiles. No reduction to the **unrooted** 4-connected case is claimed.

### 10.2 Local deletion and contraction

Suppose the rooted exact assertion fails and take a smallest counterexample by vertex count, completing to a triangulation and reducing as in §6.2. Fix its prescribed triangle. At a vertex $v$ off that triangle of degree $d=4$ or 5 the rim is chordless, since a chord through two nonconsecutive neighbors would give a separating triangle through $v$. Delete $v$ and triangulate the open rim by directed diagonals. Call the local reduction successful if **some** such choice permits inserting $v$ exactly into **every** triple exact on the rim and those diagonals with the assigned orientations. Slots in the restricted orders lift to gaps in the full orders. Smaller instances with the original prescription are solvable, so no successful wheel occurs there.

| Degree | Labeled rim and spoke words | Successful | Failures grouped by indegree of $v$ |
|---|---:|---:|---|
| 4 | 256 | 230 | 26 at 2 |
| 5 | 1,024 | 824 | 20 at 1, 80 at 2, 80 at 3, 20 at 4 |

**Finite proof.** In `check_wheel_reduction` enumerate multisets of three permutations of the rim. Record pairwise majorities and unanimities. Use each of the two quadrilateral triangulations or the five pentagonal fans with no unanimous used pair. For every triple try all $(d+1)^3$ slots, rejecting unanimous new spokes. For a given directed triangulation, union the sets of impossible spoke words over its compatible triples. Intersect those unions over all triangulations and their diagonal orientations with the same rim word. These intersections give exactly the stated failures. The failures describe a quantifier over fixed old orders and do not refute rooted extension.

**Contraction rule.** If the endpoints of a non-root edge have no directed two-step path between them either way, contract the edge, dropping its loop and duplicate arcs. Opposite arcs cannot arise, since they would witness just such a path. Expand the contracted vertex into consecutive copies in each order and choose their internal order to give the edge two votes. The prescription survives since at most one endpoint belongs to it. Thus every edge outside the prescribed triangle must have such a path.

There is a stronger restriction for a degree-four vertex $v$ off the root. For every rim edge $ab$ that is not an edge of the prescribed triangle, the facial neighbor on the side opposite $v$ must itself give a directed two-step path between $a,b$ in one direction. To prove this, assume otherwise. Delete $v$ and contract $ab$ to $X$. A 4-connected triangulation has no nonfacial triangles, so after deletion this edge has only the stated common neighbor. Hence the smaller orientation is valid. In it $X$ and the remaining rim vertices $c,d$ form a triangle. Their exact profile can be used as follows.

If $a,b$ have the same relation to $v$, insert $v$ at this triangle by the $K_4$ rule and duplicate $X$ consecutively. Otherwise suppose $a\to v\to b$ after naming the ends. Choose one voter placing $v$ strictly before $X$, a second strictly after $X$, and in the third place $v$ at the position of $X$ relative to $c,d$. These choices can give either desired exact comparison to each of $c,d$ simultaneously. The finite lemma `check_twin` enumerates the 20 unordered nonunanimous profiles of $X,c,d$, the four possible spoke pairs, the six assignments of voters to roles, and the gaps before and after $X$ in the first two roles. Each of the 80 cases has at least one choice. In the third voter replace $X$ by $a,v,b$. In the other two voters make $a,b$ consecutive, choosing the internal orders to give their specified edge exactly two votes overall. Then both $a\to v$ and $v\to b$ have two votes. All old comparisons to the corresponding copy of $X$ persist, so the prescription is unchanged. This contradicts minimality. $\square$

These rules apply with no bound on the graph's width. They leave configurations of both degrees unexcluded. In particular the treewidth proof does not extend merely by replacing treewidth four with degeneracy four.


## 11. Exact computational evidence

The universal claims in §§3–10 use their specified proofs and finite lemmas. The following tests measure behavior on additional inputs.

### 11.1 Counterexample search

Each sample below produced an exact majority triple. Counts are trials and include possible repetitions. No count is an isomorphism census.

| Sphere | Vertices | Arcs | Trials | Directed facial triangles, observed range | Exact triples verified |
|---|---:|---:|---:|---:|---:|
| Icosahedron | 12 | 30 | 256 | 13–14 | 256 |
| Icosahedron with edges bisected | 42 | 120 | 32 | 56–68 | 32 |
| Octahedron with edges bisected | 18 | 48 | 512 | 16–27 | 512 |
| Octahedron with two successive bisections | 66 | 192 | 16 | 76–83 | 16 |

Each bisection joins the three new midpoints in each old face. The script checks the sphere incidence data. On the first two maps it greedily directs edge-disjoint faces cyclically in shuffled order, fills the remaining directions, then makes four shuffled passes reversing an arc when doing so increases the number of directed triangles, also accepting half the ties by a random bit. This count compares the two directions' numbers of directed return paths of length two. On the last two maps every sample is at the tight packing limit. One face class is directed with independent random senses, so disjoint triangles and the verified orders jointly prove $\tau_{\rm fas}=16$ and $64$, respectively. Each family starts its own pseudorandom stream with seed 122.

For the icosahedron the minimum FAS has size seven on 179 trials and eight on 77. For each vertex subset $S$ the verifier computes
$$
f(\varnothing)=0,\qquad f(S)=\min_{v\in S}\left(f(S-\{v\})+|N^-(v)\cap S|\right).
$$
This places $v$ first and counts precisely its backward incident arcs. Minimum backward count equals minimum FAS by §2. The script makes no minimum-size claim for the 42-vertex sample.

In the search, a decision specifies the sole dissenting voter on an arc. Add the corresponding three comparisons to the transitive closures and backtrack on a cycle. A comparison already forced in reverse fixes the dissent, and a comparison already forced forward rules that voter out. After the first ordering by triangle participation the search can restart with a new edge ordering, preferring edges incident to already reached vertices. Restarts use seed 918 and a node limit of 1,200 for these trials. Exhausting the permitted restarts fails the script. A timeout is never evidence of impossibility. The successful comparisons are sorted by decreasing number of strict successors, which respects reachability because for a strict comparison the earlier vertex reaches the later vertex and all of its successors. The final check uses just the three permutations and the original arcs.

### 11.2 Parity and rounding regression tests

On the octahedron fix apex 5. There are 16 bit assignments away from it up to complementation, since the remaining five vertices induce a connected graph. Combine each with the 16 arbitrary subsets of available spokes at 5. For each of these 256 distinct supports try all $2^{12}$ orientations. Exactly 321,718 support–orientation pairs have a peel as unavailable complement. For all of them the rule of §9.1 gives all three colors on every directed cycle. The routine intersects bit masks for the directions on every simple cycle, independently of the parity proof.

On the cubic plane dual of that octahedron, scan all 4,096 direction words. In 158 the nonzero residues fit on a single face. In another 496 exactly one exception is needed. For a minimizing face in each of the 654 cases the verifier enumerates box roundings of $d/3$ until finding one meeting the total, prescribed parity and both inequalities of (1) on all 254 proper nonempty shores. These examples check the coordinate choice. They are separate from the arbitrary-order proof.

## 12. Lean 4.35 formalization blueprint

No Lean files are part of this study. The following names refer to existing declarations. Proposed additions are described separately so that the remaining work is explicit.

### 12.1 Existing interfaces

* [`DATG/Targets/Woodall/ExactK3.lean`](../../../../DATG/Targets/Woodall/ExactK3.lean) defines `NoDigons`, `IsDicycleM`, `IsFAS`, `HasThreeDisjointFAS` and `IsAcyclicSet`. The endpoint for the order arguments is `hasThreeDisjointFAS_of_three_orders`. It takes three real potentials, a no-tie proof on arcs and the at-least-two count. Cast finite ranks. Use `planar_three_disjoint_fas_and_dual_woodall_k3_of_multi` for the plane conclusion. The FAS predicate quantifies over balanced arc sets, so a development using simple cycles needs a cycle extraction step or the existing potential interface.
* The same target provides `dualRes`, `isBridge_dualRes_iff_same_undirComp`, `planar_bc_zero_iff_induced_acyclic_partition` and `twoComponent_bridge_peel_woodall_k3`. The bridge interface uses nonbridge primal darts. All triangulations in the obstructions are bridgeless since every edge lies on a triangle.
* [`DATG/Core/PlanarDuality.lean`](../../../../DATG/Core/PlanarDuality.lean) supplies `planar_dicycle_iff_dual_dicut`, `planar_isFAS_iff_dual_isDijoin`, `planar_disjoint_fas_iff_dual_disjoint_dijoins`, `simple_dual_cut_card_ge_three`, `deleteEdgeSet_planar_submap`, `planar_k33_free`, `planar_edge_bound_of_face_deg_ge_general` and `simple_planar_dicycle3_isTotallyUnimodular`. These are map or adjacency statements, not an existing separator decomposition of all plane triangulations.
* [`DATG/Core/DirectedTreewidth.lean`](../../../../DATG/Core/DirectedTreewidth.lean) gives `HasTreeDecomp`, `IsPartialKTree` and `isPartialKTree_hasTreeDecomp`. Prove §6 for the first predicate at four, then specialize to partial four-trees.
* [`DATG/Core/MatroidIntersection.lean`](../../../../DATG/Core/MatroidIntersection.lean) gives `crossing_supermodular_box_int_decomp`. For §9.3 use all nonempty proper sets, $p(X)=1+i(X)$, the floor and ceiling boxes, total $m$, multiplicity three and vector $d$. Each summand satisfies the upper bound of (1) by subtracting the other two lower bounds. At the specified vertex the three rounded summands sum to $d_v$, so one has the desired parity. This bypasses the real-polytope integrality proof when formalizing just the packing theorem.
* [`DATG/Targets/Woodall/Rank4And5.lean`](../../../../DATG/Targets/Woodall/Rank4And5.lean) provides `HasThreeStrongFlips` and the small-rank lift proof, including `bipartite_sink3_src34_three_dijoins` and `three_strong_flips_of_min_rho_le_four`. Their numerical hypotheses preclude simply invoking them in §9. Extract reusable incidence matching and flip-projection steps, then supply the new parity argument.

### 12.2 Proposed Core additions

1. Prove restriction, gap insertion and amalgamation for finite triples of orders. Represent a triple by three injective ranks and a profile by its orbit under voter permutation. Give a separate predicate for exactness on a specified pair set. Prove tree amalgamation from the running-intersection axiom. For §7 the only new order computation is lexicographic comparison of slot and topological rank, with anchor ranks interleaved.
2. In combinatorial maps prove that deleting a primal dart pair merges the corresponding face classes, then identify residual dual components with spanning-subgraph faces, including isolated primal vertices. For triangle sums construct the dart permutation by splicing the two vertex rotations at matched corners. Prove the face projection law for edges retained from the coarse map. This supplies both the rank calculation and the bridge injection in §5.
3. For §6 prove the bag-subtree clique lemma, contraction and contained-bag removal, and the plane separator facts for three and four vertices. An entirely combinatorial proof can use the transitions of facial sets at a vertex and the rotation of the disjoint paths in $K_{2,k}$. Prove the induced five-vertex bag shape lemma before introducing voter profiles. The same rotation facts give the incidence cases of §7, including the repeated vertex on the boundary of region 023.
4. For §8 prove that antisymmetric integer dart increments summing to zero on faces of a connected sphere map have vertex potentials. One approach decomposes closed walks into simple cycles and uses the dual shore, summing signed face rows to cancel the interior. For §9 use the analogous parity statement after omitting one vertex. The arc coloring lemma itself needs only Boolean labels and consecutive available arcs of a simple cycle.
5. For §9 isolate the plane operation subdividing an arc and adding a consecutive parallel incidence. Record preservation of the chosen facial incidences. Use source copies and Hall's finite matching theorem for the integer point, then project colors on the smallest lifted shore. Handle loops and isolated blocks explicitly.

### 12.3 Woodall target and finite proof obligations

* Begin with the nine-vertex impossibility by the sink rule, the octahedral disk lemma, the double cone counting proof, the cyclic three-anchor table and the parity split. None needs a large reflected census. The 17-vertex matching contradiction has the three branches of §3.2.
* For the width-four lemma, store the 64 stable sets as explicit lists of finite profile indices with a proved decoder. It suffices to check closure under every type and every tuple of child sets, plus the root intersections. Minimality of those 64 sets and the history of the iteration are unnecessary in Lean. Verify witness rows by reconstructing their five-vertex profiles and checking votes and restrictions. Prove that the finite list of types includes every allowed incidence pattern.
* For the four-anchor lemma, use the six rows of §7 and generate certificate data mapping each specification either to common slots or to one regional witness per topological permutation. Check projections, boundary compatibilities and the earlier–later comparisons. Only sufficiency is needed, so neither search heuristics nor failure counts need to enter the kernel.
* To formalize global order minimality in §3, independently prove contraction completeness, reconstructibility of the map code and the cycle-mask interpretation before certifying map and orientation coverage. For the two deletion-minimality claims check explicit surviving partitions or selected-edge masks. The large graph replay provides testing, while the arbitrary-$r$ proof uses the gluing lemmas.
* Use proved Boolean reflection, small kernel reductions and explicit equality proofs, with no unchecked oracle. The Python results here supply finite data and algorithms for generating proof witnesses. They do not replace kernel verification.

## 13. Replay and remaining questions

From the repository root run

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/woodall/astra122_planar_woodall_k3_strike/verify_astra122.py
```

The verifier is self-contained, uses only standard-library integer operations, and refuses optimized Python with assertions disabled. The audit checks the syntax tree, runtime warnings, exit status and cache hygiene.

The residual bridge count is unbounded even at exact equality with a packing. The new parity theorem depends on the location of odd residual degrees. The remaining general question is whether one can force a splittable residual when the parity defects cannot be concentrated on a single face, or solve the rooted 4-connected order problem beyond the finite bag structure. This study does not establish all 4-degenerate planar orientations, all $K_4$-free planar orientations, or all three-colorable planar orientations. It finds no planar counterexample to three disjoint FASs.

