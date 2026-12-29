# Directed Arithmetic Tensor Geometry · Study 124

## Two marked vertices, three orders and two acyclic colors

**Result.** Let $D$ be a finite connected simple plane orientation. Call a face defective when its signed boundary sum (forward steps minus backward steps) is nonzero modulo three. Suppose **two vertices together meet every defective face**. Then

* there are three linear orders in which **each arc goes forward exactly twice**,
* the vertices partition into **two induced DAGs**.

On a sphere triangulation the defects are exactly the transitive faces. In the dual formulation **two arbitrary faces** covering the vertices of nonzero imbalance modulo three suffice for three strong flips, provided every dicut has size at least three. The faces need not touch. This includes the one-face-plus-one case of [Study 122, §9](../../targets/woodall/astra122_planar_woodall_k3_strike/report.md). There is no bound on either remainder rank, treewidth or feedback vertex number.

There is a stronger joint version for **arbitrarily many separated marks**. Group the defects by their marks. Only two groups may have nonzero *total* residue. One coloring of the ordinary vertices then extends to **every simultaneous precoloring** of the marks. The distance-three sufficient condition for this last conclusion is sharp. The same construction gives exact orders. The asymmetric part of a sink-free digraph can use the resulting coloring for weighted quasi-kernel membership and coverage.

These are analytic proofs relative to the indicated existing DATG results, with exact computational checks and a Lean implementation plan. No finite search lemma is needed. “New” here refers to the deductions over the supplied v3.6 baseline. I make no publication-priority claim. I used the [catalog](../../../DATG/CATALOG.md), [README](../../../README.md), Studies [122](../../targets/woodall/astra122_planar_woodall_k3_strike/report.md) and [123](../../targets/ch/astra123_uhp_hidden_structure_strike/report.md) as the starting point. The kernel statistics belong to that baseline. No new Lean theorem or rerun of the library audit is claimed.

# Part 1 · Core harmonization and cross-pollination

### 1.1 What should a Core interface preserve?

A useful common question is what information survives replacing the inside of a region. Specify the outside tests, the way a solution lifts, and the quantity that pays for any loss. For example, deleting a vertex may keep the degree floor but shorten a return path. A local coloring may leave the same bits on a separator but reverse a forced comparison. An integral choice may satisfy every row individually but fail to coexist with the other choices. The strongest useful abstraction depends on which of these tests is actually compositional.

Here is my audit of all 32 engine entries. The numbering below is **catalog order**, separate from the historical engine numbers in the files. The final column gives design judgments and proposed work unless a result is proved below. A hypothesis attached to a sharp theorem should survive as a specialization.

| Entry | Existing strength or restriction | Core interface worth extracting |
|---|---|---|
| 1 · `DPCG` | Finite games, equivariant averaging, substitution | Carry *conditional* payoff laws on the interface. A marginal bound can lose correlations needed to glue two witnesses. |
| 2 · `GaloisResidual` | `galoisResidualK_expandK_qfree` and real shell contraction compare relations in a prescribed extension family | Allow changed supports with certificates for every new short return. Keep a separate direction for lifting solutions. |
| 3 · `DiscreteConvexity` | `lovaszExt_reachBoundary_eq_sum_max_sub` already handles multistep reach | Use port-to-port distance inequalities and modular corrections before applying separation. A difference of two submodular bounds needs a sign check. |
| 4 · `SignedSupport` | Principal supports, positive inverses and rank-one loss | Record the inverse response of the retained block to simultaneous row changes, and require positivity on both sides of elimination. |
| 5 · `MeasuredStability` | Two laws and cyclic interval cleanup | Separate the two-law accounting from the cyclic template. Preserve error on the preimages of changed relations. |
| 6 · `SchurMonotonicity` | `bordered_schur_inv` handles a zero rank-one update pivot after elimination of an invertible block | Include the inhomogeneous right-hand side and terminal payoff in the elimination interface. A stochastic trace alone loses excursion cost. |
| 7 · `CutFlow` | Cut modularity, integral flow rounding and packing denominators | Transport a chosen orientation by integer vertex differences preserving every period. Keep separate data for the direction still available on each edge. |
| 8 · `TotalUnimodularity` | Signed, laminar and network matrices | Use TU for the equations it actually controls. Record how columns project to vertices before inferring vertex integrality. |
| 9 · `LucchesiYounger` | Integral minima and fractional packing | Preserve *all signed traversal budgets* after a first choice. A minimum transversal need not leave a splittable complement. |
| 10 · `MatroidIntersection` | `crossing_supermodular_box_int_decomp` already works at every multiplicity | Couple decomposition to prescribed incidences. For graphic endpoint choices one can pool remainders along an entire hierarchy (§3.5). |
| 11 · `BlossomMatching` | Matching and capacitated factors | Distinguish capacities on a graph from one choice simultaneously covering a book of many objects. Use matching for the former and retain the latter as a set constraint. |
| 12 · `IndependentSets` | Deficits for triangle-free subcubic graphs | Expose the local deficit and boundary conditions before translating to a target. A high-multiplicity page changes the dual graph itself. |
| 13 · `DirectedConnectivity` | `mader_splitting_off` and Eulerian local requirements | Intersect admissibility by cuts with admissibility by short walks. Prove existence separately when both requirements are imposed. |
| 14 · `TracialSOS` and `TracialSOSSextic` | Explicit quartic and sextic matrix inequalities | Preserve a tested compression and its error term through elimination. A trace identity without support constraints cannot identify the forbidden walks. |
| 15 · `SpectralPerron` | Positive stationary laws and scaling | Normalize the return law and retain mean holding time when passing to a smaller support. |
| 16 · `SpectralGap` | Non-normal mixing and Cheeger inequalities | Combine gap bounds on separate blocks with exact boundary flux. A global mixing hypothesis can discard structured extremizers. |
| 17 · `StationaryQuadratic` | `schurTraceChain_stochastic_and_stationary` already treats nested traces | Transport signed rewards with the chain (§1.2 D). Keep exact-load constraints when seeking positivity. |
| 18 · `FlagSOS` | Error-controlled finite products, blowup and certificate checking | Pass boundary-conditioned densities to the verifier. A finite certificate for an inequality gives no impossibility result for all higher orders. |
| 19 · `CombinatorialNullstellensatz` | Alon–Tarsi and coefficient nonvanishing | Retain boundary monomials when multiplying pieces. An admissible orientation still needs a surviving coefficient. |
| 20 · `AdditiveStructure` | Atoms, transitive templates, group-free tube loss | Replace translation arguments only where the required covering or packing of fragments is available. Treat coverage as an input. |
| 21 · `PlanarDuality` | Dart maps, signed cuts and odd-mincut TU | Integrate a finite abelian-group cochain after deleting marks. On other surfaces supply the missing periods. Only the planar conversion uses separation. |
| 22 · `DirectedTreewidth` | `kTree_cliqueExtension_dicoloring` and one-vertex random coupling | Replace one-step extension by relations on sibling interfaces, with sets of allowable states and explicit permutation actions. |
| 23 · `CyclePacking` | Directed Menger, fractional packing and minimum cycle means | Use signed walk tolls and potential feasibility on a compressed set of terminals. Zero and positive returns must be distinguished. |
| 24 · `HoleRotation` | Local recoloring, kernels and fractional acyclic covers | Move a topological prefix as a unit. Period preservation will replace the need to check each affected colored cycle afresh. |
| 25 · `Coverage` | Affine self-credit, coupled substitution and fractional dichromatic laws | Give a deletion its own lift for independence, direct predecessors and distance-two absorption. Coupling already matters even for substitution. |
| 26 · `EntropicLLL` | Exact Shearer conditions and entropy | Expose the dependency graph after a repair. Conditioning or changing a frontier can create dependencies across old components. |
| 27 · `LayeredGirth` | Power laws, weighted shells and ball duality | Use path budgets on auxiliary arcs. Concatenation, rather than equality of all step lengths, is the important operation. |
| 28 · `DegeneratePeeling` | Nonuniform blowups, Farkas repairs and trap extraction | Index a failure by a new cumulative minimum so earlier costs are accounted for once. A trap existence lemma still needs a payment rule. |
| 29 · `RepairSampling` | Product probabilities and descending repair chains | Parameterize the required floor, the lower-mass oracle and the cost of shared terminal repairs separately. |
| 30 · `BackwardSeparator` | `qFree_transfer_of_single_entry` uses a single gate and a two-step witness | A return-distance test gives the exact many-gate version for one recipient (§1.2 A). Finding the recipient is a further problem. |
| 31 · `LightCycleCharge` | Disjoint light cycles, common exits and `lightCharge_transfer_le` | Seek assignments of charges to individual incidences with bounded use under surgery. The strict slack and weight-below-two lemmas cannot just be dropped. |
| 32 · `RegularityStability` | Counting, two-law error and exact cleanup | Preserve signed interface errors through refinement. Converting a small edited proportion into exact feasibility requires a separate repair proof. |

`Bridges` is horizontal. It should transport orientation, induced-subgraph and cost identities between the graph types. No Core proof should need a target's definition of a conjecture.

### 1.2 Ranking four fusions

**1 · B, augmented by A.** Combine `PlanarDuality`, `MatroidIntersection` and `CutFlow`. The first orientation is an integral degree vector with a whole class of realizations. Its signed cycle counts are fixed. An integer change of potential can still move the cost **between** two open paths. This freedom removes the obstruction left by the one-face proof. For well-separated marks, reserve the star directions *before* rounding and distribute copies by bipartite matching. Part 3 gives the two target results. `LucchesiYounger` explains why the fractional and minimum-cover sides are strong, but supplies no automatic simultaneous coloring. The Tuza application is more limited. Periods constrain entire closed walks, whereas a triangle cover can profit from a single edge shared by many triangles.

**2 · A, reach and incidence surgery.** Let $G$ have no nonempty closed walk of length at most $q$. Remove $u$, send all its parents to $z\ne u$, assume $z$ was not a parent, and add $w(u)$ to $w(z)$. Each surviving row loses at most the mass it gains if it formerly saw $u$. Other rows cannot lose. Write $I(u)$ for the old parents. The exact test is
\[
  \mathrm{QFree}(G',q)\quad\Longleftrightarrow\quad
  \min_{a\in I(u)}\operatorname{dist}_{G-u}(z,a)\ge q,
\]
with missing distances and the empty minimum infinite. A shorter return closes via $a\to z$. Conversely a shortest bad cycle uses a changed arc and only one such arc, since all end at $z$. Its remaining path is old. Equivalently the old distance from $z$ to $u$ exceeds $q$. Thus in a smallest-support violation of a fixed-floor order inequality closed under such merging, **every ordered pair of distinct vertices is at distance at most $q$**. This uses deletion on the surviving support. In `transferWeight` the erased ambient vertex is reset to one and must be excluded from the total.

For a set $B$ containing $I(u)$ but excluding $z$, it suffices that **each** exterior entry tail $p$ have a positive old path of length at most two to $z$. The segment from $p$ into $B$ and on to the new arc costs at least two, so replacing it contradicts girth. This works at any separator size. One certified gate does not suffice. On the cyclic word $p,y,z,r,a,u$ take $B=\{a,u,y\}$. The entry tails are $p,r$ and $p\to y\to z$ works. Merging $u$ into $z$ creates $z\to r\to a\to z$. Even the unique split of a directed $(q+1)$-cycle keeps strong connectivity but gives a $q$-cycle for $q\ge2$.

For simultaneous rewiring take the graph of surviving old arcs and add a transition from changed arc $e$ to changed arc $f$ of length $1+\operatorname{dist}(\operatorname{head}e,\operatorname{tail}f)$ there. A bad closed walk exists iff the old part has one or this transition graph has a closed walk of cost at most $q$. Split at changed arcs in one direction and expand shortest paths in the other. This is the common interface for girth and acyclicity, with the latter forbidding every finite return. For connectivity test the lost capacity across *each* required cut. For coloring or coverage an old solution must also be reconstructible. Neither the cut test nor the walk test implies that. A Galois residual gives a natural set of allowed pairs, but pairs admitted separately can close a return together. On the two disjoint arcs $0\to1,2\to3$, either $1\to2$ or $3\to0$ alone leaves a DAG. Together they close a directed square.

**3 · C, profile amalgamation.** For a finite set of boundary states, use a relation $L(p,p_1,\ldots,p_b)$ of locally realizable parent and child profiles. If the child sets are $A_i$, pass exactly
\[
   \{p:\exists p_i\in A_i,\ L(p,p_1,\ldots,p_b)\}.
\]
The recurrence is exact when every restriction gives such a row and compatible witnesses glue. Induction from leaves proves both directions. It is increasing in each input, so a family of sufficient guarantees may keep only its inclusion-minimal members. This is the common content of the 211-state invariant and the 64 minimal guarantees, despite their different meanings.

For orders, align voter labels and concatenate in the gaps between consecutive shared vertices. For DAG colors, keep the boundary colors **and** each color's induced reachability relation through the piece. Close their union transitively and reject positive diagonal entries. A crossing cycle cuts into exactly such paths. Gluing two directed two-edge paths in opposite directions already defeats color-only states. For fixed $q$ do the same with positive distances truncated at $q+1$. A shortest bad walk splits at visits to a bag. For ES-QK one exact implementation guesses a distance label $0,1,2$ at each vertex, uses label zero for the independent chosen set, and requires an outgoing neighbor of strictly smaller label at every positive label. Record whether that neighbor is already witnessed, require it at forgetting, and charge chosen vertices once at forgetting. Shortest distances give the converse. This yields a minimum-weight algorithm on arbitrary bounded-width decompositions. Triangle packing/cover uses a used/selected bit per bag edge, processing each triangle once in a containing bag, with disjoint usage at joins. These are exact algorithmic closures. A uniform ratio on all widths of interest still requires a preserved inequality or a successful finite invariant. For context, a width-four **undirected** forest partition is already in [Merker–Schneider–Ueckerdt, Theorem 1.4](https://arxiv.org/pdf/2611.14327). I do not count its oriented consequence as a breakthrough here.

**4 · D, analytic elimination with a signed reward.** For a finite irreducible chain $P$, nonempty retained set $S$, interior $I$ and stationary row $\pi$, put $N=(1-P_{II})^{-1}$ with $1$ the identity. A bounded number of steps gives a uniformly positive chance of hitting $S$ from each interior point, so the geometric series converges. Eliminate $\pi_I=\pi_S P_{SI}N$ in the two stationary equations. For any column reward $g$ this gives
\[
 T=P_{SS}+P_{SI}NP_{IS},\qquad \pi_S T=\pi_S,\qquad
 \pi g=\pi_S(g_S+P_{SI}Ng_I).
\]
Here $\pi_S$ is unnormalized. A positive bound on the reduced reward plus $(1-T)h$ suffices for the same sign of the global average. This gives a specific place for local flag or tracial certificates under a signed-support constraint. `SchurMonotonicity` controls the elimination, `StationaryQuadratic` controls the law, and `DPCG` can optimize over the tests. Entrywise positivity of an inverse and PSD of a Gram matrix are different assertions. Shearer handles joint avoidance only with verified conditional dependencies. Discrete separation needs its own convexity or exchange hypotheses. None supplies the missing sign for free.

# Part 2 · Target walls to Core advances

The following are walls of specific arguments. An example against an intermediate assertion is not a counterexample to the target.

### 2.1 Caccetta–Häggkvist

For $q\ge2$ the local step of [`ch_realWeighted_subdiagonal_order_allQ`](../../../DATG/Targets/CH/UpperHalfPlane.lean), namely `realWeighted_local_seedBall_subdiagonal_allQ`, uses $w(B_\gamma)<\delta\le q+1$ to get an acyclic backward ball with at most $q$ vertices. This supplies a source behind a singleton layer. Past that bound a whole $(q+1)$-cycle can fit. Also, the charge monotonicity proof uses that a recipient of weight at least two cannot be on a new light cycle. For the longer strip, one needs both a replacement for the source and a way to price overlapping deficient regions without paying repeatedly for the same incidence. For $d\le q+3$, $q\ge89$, [`girth_unit_record_ball_window`](../../../DATG/Core/RepairSampling.lean) assumes the order bound at $d-1$ and a first ball failure by radius $\lceil q/2\rceil+1$. It extracts a strongly connected trap of size $q+1$ through $d$ with boundary $d-1$. It does not sum the losses. The large trap-free window of Study 123 is conditional. In particular, a two-gate return certificate from A alone does not settle $q+2$, $q+3$ or a linear slope.

For $q\ge2$, in [Study 123, §5](../../targets/ch/astra123_uhp_hidden_structure_strike/report.md) the root sees a $(q+1)$-cycle of mass $q+2$. The second step adds mass $\delta-1$, giving $q+1+\delta<2\delta$ for $q+1<\delta\le q+2$, even out-prime. The verifier rebuilds this family, checks the floors and computes the out-module closure of every pair by adding every distinguishing target until stable. Every containing module must contain that closure. The obstruction is to pointwise growth. The order of the example is safe.

Dense $q=3$ requires controlling the overlap of successive heads under an admissible law. In [Study 119, §4.2](../../targets/ch/astra119_wave_f_ch_strike/report.md) take rows $12,23,3,4,0$ on $0,\ldots,4$ with weights $(2,1,1,2,2)$. Put $s_i=w(O_i)$, $R_i$ the vertices distinct from and nonadjacent to $i$, and let the chain sample successors proportionally to weight. Direct substitution gives
\[
 \pi=(6,3,4,6,6)/25,\qquad
 \sum_i\pi_i(w(R_i)-s_i)/s_i=-1/25 .
\]
For adjacency matrix $A$, $\det(I+3A)=82$ and the exact-load solution of $(I+3A)x=\mathbf1$ has third entry $-10/41$. Fusion D must keep the positive-support hypotheses. Using this stationary reward with unrestricted weights is false even on a strong orientation without directed triangles.

### 2.2 Planar Woodall at three

A first peel must leave two witnesses on every directed cycle. Its remaining arcs may still fail to split. Study 122 §§3–5 excludes a uniform bridge-component bound and the forest strategy. Even a rainbow test on all directed triangles misses a directed square. Attach a directed triangle at one vertex of the square, color its edges distinctly and color the whole square with one color. Study 122 §8.3 gives the stronger saturated version. A transitive separating triangle also admits different order profiles, so unrooted solutions cannot simply be identified. B uses the *freedom among integral realizations of the same cut counts*. A signed walk records both ways of crossing every edge. Section 3.4 bypasses the two-exception cube obstruction. C remains useful for gluing restrictions, particularly outside the two-mark regime.

### 2.3 Erdős–Székely

Use absorbing quasi-kernels. For a minimum one $Q$ write $A=I(Q)$, choose minimal $P\subseteq Q$ with $I(P)=A$, and put $F=V\setminus(Q\cup A)$. Assign an exit in $F$ to each member of $Q\setminus P$ as in [Helium B5](../../targets/es/helium_b5_delta6_q2_half/report.md). With multiplicities $w$, $Z=\{v\in F:w(v)=0\}$, the exact identity by counting is
\[
 n-2|Q|=|Z|+|A|-|P|-\sum_{v\in F}(w(v)-1)_+ .
\]
At indegree six the extra-predecessor argument still leaves internal indegree up to three on multiplicity-two exits. In the local relaxation a directed triangle of constant multiplicity $w=3,4$ gives a singleton quasi-kernel, direct covered excess $E=2(w-1)$, one direct predecessor and total loss $L=3(w-1)$. The pruning expression $7E+6+1-6L$ is $-1,-5$ respectively. This describes a local relaxation only. Helium B5 §2.1 defeats the corresponding full constructions by reselecting vertices in $A$. The missing estimate must price the obligations created when these replacements block exits of $Q\setminus P$, instead of charging each disabled predecessor for up to six vertices of $Z$. The tournament on $\mathbb Z_7$ with steps $1,2,4$ has largest DAG three, yet every singleton is a quasi-kernel with uniform half-credit $3+1/2$. A two-DAG sufficient condition misses this case.

The exact export [`deltaIn_le_eight_asym_le_five_q2_le_half`](../../../DATG/Targets/ES/AsymmetricIndegreeEight.lean) takes $5\le d\le8$, total indegree at most $d$, asymmetric indegree at most five **and** `NoShortAsymCycleFive D d`. The last condition excludes asymmetric cycles of length $\ell$ entirely at asymmetric indegree five with $2\ell<d+1$. The $19/30$ membership result is for total indegree at most four. Full coverage, half self-credit and low membership are different games.

An A-type shortcut can decrease the optimum even at fixed total mass. Shrink a directed $(3r+1)$-cycle by merging one vertex into its successor, $r\ge2$. Both graphs are $(3r-1)$-free. Each selected vertex covers at most three consecutive vertices. Cyclic gaps $2,2,3,\ldots,3$ (with $r-1$ threes) attain size $r+1$ before, and gaps all three attain $r$ after, avoiding the doubled vertex. There is no cost-preserving lift to the original unit weights. Use C to track obligations or the actual acyclic-cover bridge in §3.7.

### 2.4 Neumann–Lara

The $12/5$ three-color palette and $7/3$ general partial-four-tree certificates are fractional. Independently choosing colors on two sides of a separator can close a monochromatic path. B addresses the simultaneous choice directly. Even on planar maps triangle arc TU cannot be applied to vertex columns. Take arcs $01,12,13,20,30,23,34,42$, a tetrahedron with a vertex added at edge $23$. The directed triangles $012,013,234$ on columns $0,2,3$ have rows $110,101,011$, determinant $-2$. The constant third is a fractional vertex hit, while no single vertex hits all three. This is the obstruction in [Study 115, §1](../../targets/nl/astra115_planar_c3_tu_breaks_borodin/report.md). Part 3 uses *signed facial imbalance* and reaches integral two-colorability on a class with unbounded directed-triangle packing.

### 2.5 Oriented and undirected Tuza

For arc multiplicity at most two, triangles are vertices of a conflict graph and a shared arc is a pair. Packing gives independence, covering costs the number of triangles minus a maximum matching. Eulerian boundary parity and subcubic independence estimates give [`tuza_seven_fifths_exactTwoReg` and `tuza_seven_tenths_of_c5Free`](../../../DATG/Targets/Tuza/OrientedTuzaThreeHalves.lean). The first gives $5\tau\le7\nu$ for exact multiplicity two. The second gives $7\tau\le10\nu$ under multiplicity at most two and exclusion of induced pentagons in the **triangle conflict graph**. At multiplicity three the directed book $u\to v\to w_i\to u$, $1\le i\le3$, has $\tau=\nu=1$ but the conflict graph is $K_3$ and the matching formula gives two. The next interface should retain a whole book as one cover choice and remember its capacity when joining pieces (C), with parity imposed on the actual incidences (B). Increasing the degree bound in the subcubic inequality would not repair that formula.

On the undirected side the four triangles of $K_4$ meet pairwise in edges, have no common edge and are covered by opposite edges. Thus $\tau=2\nu=2$ already in the plane. The planar zero-4CT theorem is an existing result. Outside the plane the missing step is a replacement for the oriented planar minimax after the orientation/cover reduction, or a direct compatible packing across overlapping books. The new signed-period argument below gives no unrestricted triangle minimax.

**Decision.** Fusion B has two independently checkable pieces, an integral degree decomposition and a switch that preserves all closed-walk counts. It attacks the exact known cube failure, and the same residual bits can certify a vertex coloring. I chose that linked pair for the full proof.

# Part 3 · A common certificate for orders and acyclic colors

### 3.1 Statements and conventions

Use the oriented sphere. A facial walk counts edge occurrences, so opposite visits to a bridge cancel in its signed sum. A mark meets a face if it occurs on that walk. For a connected plane orientation $D$, orient its dual $G$ from left to right across each arc. Thus at a dual vertex $v$ the quantity
\[
 d_v=d_G^+(v)+2d_G^-(v)
\]
is congruent to outdegree minus indegree, or the signed sum with the corresponding face on the left. A loop in $G$ contributes three. Let $m$ be the number of edges, and $i(X)$ the number internal to $X\subseteq V(G)$ including loops. An orientation here has no loops or opposite arcs in $D$. Unless specifically stated, the vertex coloring theorem assumes a simple underlying graph.

**Theorem I (two marks).** Suppose a set $S$ of at most two vertices of $D$ meets every defective face.

1. The edges partition into three classes such that reversing any one class gives a DAG. This holds also with parallel edges in the same direction. Equivalently there are three orders giving every arc exactly two forward votes.
2. For simple $D$, its vertices admit two acyclic colors. The two marks can be given the **same** color.
3. Equivalently on the cut side of assertion 1, let $G$ be any finite connected plane multidigraph with every dicut of size at least three. If vertices with nonzero imbalance modulo three lie on the union of two faces, there is a partition into three strong flips. In particular there are three disjoint dijoins.

**Theorem II (many marks with prescribed colors).** Let $D$ be simple and $S$ independent, meeting every defective face. Assign each face incident with $S$ to one of its incident marks. Assume that among the groups of faces so obtained at most two have nonzero sum of $d_v$ modulo three. For a traversal $C$ of a simple undirected cycle let
\[
 K(C)=\#\text{forward steps}+2\#\text{backward steps},\qquad
 t(C)=|V(C)\cap S|.
\]
Suppose $K(C)\ge3t(C)$ for **both** directions of every such cycle. It suffices that distinct marks have ordinary graph distance at least three. Indeed a cycle with at least two marks has at least three edges between consecutive marks, and every cycle has length at least three.

Then assertion 1 of Theorem I holds. Moreover there is **one fixed coloring of $V(D)\setminus S$** such that every map $S\to\{0,1\}$ completes it to a dicoloring. Equivalently each of the two ordinary color classes can absorb *all* marks as an induced DAG. The construction gives both the orders and this coloring from the same first orientation. Even when the groups are large, no individual bound on their sizes is needed.

**Local test for two nonadjacent marks.** For $S=\{a,b\}$ the signed condition in Theorem II is equivalent to the following two tests. Every two-edge path $a,x,b$ has the same $K$-cost in the indicated direction, and no directed five-cycle contains both marks. Indeed only cycles of length four or five through both can violate the condition. If the path costs are $P_x,P_y$, the square using those paths costs $6+P_x-P_y$ in one direction and $6+P_y-P_x$ in the other. On five edges a cost below six means every step is forward. The group hypothesis is automatic for two marks covering the defects. In particular on a triangular bipyramid a directed rim and the same mixed spoke directions at both poles pass the test. Take rim $0\to1\to2\to0$, and direct both poles toward $1,2$ and away from $0$. Every two-step pole path costs three. Every five-cycle through the poles contains such a path, ruling out a directed five-cycle.

The theorems apply componentwise when the stated conditions hold in the separate sphere maps. Isolated vertices are free. A one-vertex cut-side input with loops poses no problem. A dicut means the nonempty boundary of a proper nonempty shore with all crossing arcs directed the same way.

### 3.2 Core lemma · Signed traversal costs and switching

This part works without an embedding. Give each arc $e=uv$ of $D$ a bit $c_e$. Write $H$ for the orientation which agrees with $D$ on bit zero and reverses bit one. Define additive costs on walks in the underlying graph, keeping edge identities.

| Traversal | $K$ | $A$ | $R$ |
|---|---:|---:|---:|
| $u$ to $v$ | $1$ | $1-c_e$ | $c_e$ |
| $v$ to $u$ | $2$ | $c_e$ | $2-c_e$ |

Thus $A$ counts steps along $H$, $K=A+R$, and $R$ reduces to $c_e$ modulo two in either direction. Suppose

* every positive closed walk has $A\ge1$ and $R\ge2$,
* on ordinary vertices there is a bit $p$ with $c_{uv}=p(u)\mathbin{\rm xor}p(v)$ on ordinary edges.

It suffices to check the closed-walk bounds on simple circuits in both directions, since a backtrack costs $(A,R)=(1,2)$ and a walk splits at a repeated vertex. In particular $H$ and its reverse are DAGs.

**Splitting criterion.** Make a digraph on $S$ with a link $x\to y$ for distinct marks whenever an underlying walk from $x$ to $y$ has $R$-cost at most one. If this digraph is acyclic, exact orders exist.

Indeed, put all bit-zero edges in class 0. Reversing them gives the reverse of $H$. For the second orientation keep the zero edges as in $D$ and direct every bit-one edge out of an ordinary endpoint of bit 0 or into an ordinary endpoint of bit 1. The rules agree when both apply. If neither applies, choose a direction arbitrarily. The third orientation reverses just the bit-one edges of the second. Assign each bit-one edge to the unique one of classes 1 and 2 whose orientation reverses it from $D$.

On a directed segment of the second orientation with no internal mark, at most one bit-one edge can occur. Between two consecutive such edges the bit would have to stay constant on zero edges but go from 1 to 0. The third orientation exchanges the roles of the bits. On such a segment $R$ equals the number of bit-one edges, since all zero edges are traversed forward in $D$. A simple directed cycle with zero or one mark therefore violates $R\ge2$ (start at the mark if present). A cycle through two or more marks gives a directed cycle of links. This proves the criterion. The proof also works whenever every simple cyclic traversal meeting $t\ge2$ marks costs **more than $t$** in $R$, directly by summing the segment bounds.

**Two-mark switch.** When $|S|\le2$ the link condition can always be achieved by changing $c$ within its class of integer periods. Only the pair $a,b$ with both directed distances at most one is problematic. Their sum is at least two by concatenation, so both equal one. Choose a topological order of $H$ and an initial segment containing just the earlier mark. With its indicator $h$ put
\[
                 c'_{uv}=c_{uv}+h(u)-h(v) .                 \tag{1}
\]
Every crossing edge of $H$ points out of the segment. Thus (1) toggles exactly those bits and stays binary. On every signed path $P:x\leadsto y$ we have
\[
 R'(P)=R(P)+h(x)-h(y),\qquad A'(P)=A(P)-h(x)+h(y).
\]
Both closed-walk bounds persist. The two distances become zero and two in some order, since **every** path between the given ends shifts equally. On ordinary vertices use $p'=p\mathbin{\rm xor} h$. This proves the splitting criterion after at most one switch. It is important that the first class is allowed to change.

Each of the three DAGs has a linear order by repeated removal of sources. Exactly one orientation changed each edge, which gives exactly two forward votes in the three orders. Conversely the unique dissenting order of each edge defines such a partition, since flipping that order's dissents makes every arc forward. Each class meets every directed cycle of $D$.

**Vertex version.** If every mark is a source of $H$ and $R(C)>t(C)$ for every simple directed cycle of $D$ meeting a mark, $p$ extends for every assignment at the marks. On a monochromatic cycle all ordinary edges have bit zero. On entering a marked source of $H$ along $D$ the bit is one, and on leaving it the bit is zero. With independent marks this gives exactly $t(C)$ units of $R$. An all-ordinary cycle costs zero. Both are impossible.

There is an exact test for reserving the sources by a switch of arbitrary integer height. For independent $S$ it is
\[
      A(W)\ \ge\ \#\{\text{steps of }W\text{ starting at a mark}\}
                    \quad\text{for every closed walk }W.       \tag{2}
\]
Necessity follows by telescoping. For sufficiency give a step $x\to y$ in either direction length $A(x,y)-\mathbf1_{x\in S}$. With a new origin joined to every vertex at zero cost, shortest distances $f$ exist and are integers, since no negative closed walk exists and repetitions can be removed. Set $h=-f$ in (1). Then $A'(x,y)=A(x,y)+f(x)-f(y)\ge\mathbf1_{x\in S}$. Opposite values sum to one, so they are binary and give the required sources. This proof identifies the exact difference constraints behind the construction. Theorem II will realize (2) directly.

### 3.3 Converting closed walks to integral counts

For a dual shore $X$ set
\[
     k(X)=d(X)-3i(X)=|\partial^+ X|+2|\partial^- X|.
\]
For every nonempty proper shore $k(X)\ge3$. If both directions occur the coefficients suffice. Otherwise use the dicut hypothesis. On the primal side a dicut in the dual gives a nonempty balanced directed edge set in $D$, by counting transitions around each primal vertex. Such a set contains a directed cycle by following edges. There are no loops or digons, so the hypothesis holds. For a general cut-side input, take the inverse plane dual so its left-to-right dual is $G$. A primal loop or digon would give a dicut of size one or two by separation. Same-direction parallels cause no difficulty.

An orientation of the underlying edges of $G$ with outdegree vector $a$ exists exactly when $a$ is integral, $a(V)=m$ and $a(X)\ge i(X)$ for all $X$. Necessity is counting. For sufficiency start with any orientation, counting each loop once. If there is a vertex with excess outdegree, it reaches a deficit vertex. Otherwise the reachable set $X$ has no outgoing edge and outdegree sum $i(X)>a(X)$, impossible. Reversing a simple path from excess to deficit reduces the sum of positive excesses by one. This terminates. Loops can keep their original dart choice.

Orient $D$ as $H$ by dualizing this orientation back, so a reversal in the dual toggles the corresponding primal bit. For a simple closed traversal $C$ let $X$ consist of the faces on its left. An edge has one face on each side precisely when on the curve. This is sphere separation, valid also for a two-edge circuit on parallel edges. Then
\[
  K(C)=k(X),\qquad A(C)=a(X)-i(X),\qquad
  R(C)=d(X)-a(X)-2i(X).                                      \tag{3}
\]
Indeed a dual edge going out crosses along the corresponding primal orientation. Internal edges count once in $a$ and three times in $d$. Reversing the traversal uses the complementary shore.

Assign every face incident with a mark to one such mark. If $d_v-a_v$ is even on each unassigned face and has even sum in each group, a cycle avoiding all marks has even $R$. All faces assigned to a mark lie on its side of that cycle, as seen by a small neighborhood of the mark. Opposite traversals of a single edge have equal parity, so path parity from a root in each ordinary component gives the bit $p$ of §3.2. This proves integrability even for ordinary graphs with holes. In particular merely checking the individual unmarked faces would miss a period around a hole.

### 3.4 Proof of Theorem I for orders and flips

Use the existing [`crossing_supermodular_box_int_decomp`](../../../DATG/Core/MatroidIntersection.lean) with multiplicity three. Its input is a crossing family, a crossing-supermodular lower bound, a total and integer coordinate boxes. An integral vector satisfying their threefold dilation splits into three integral feasible rows. Here use all nonempty proper subsets, lower bound $1+i(X)$, total $m$, boxes $\lfloor d_v/3\rfloor,\lceil d_v/3\rceil$, and vector $d$. The family is closed under intersection and union on crossing pairs. Internal-edge indicators are supermodular (an edge between opposite differences only increases the right side), and the constant cancels. Feasibility follows from $k(X)\ge3$ and $d(V)=3m$. Equivalently one can omit dual loops first, adding one to each row at the incident vertex on restoration.

Write $a_0+a_1+a_2=d$. For a group $U$ of faces
\[
      \sum_{j=0}^2 (d(U)-a_j(U))=2d(U).
\]
Thus at least one row has even residual there. Every unassigned face has $3\mid d_v$, so all three rows equal $d_v/3$ there. Since $d(V)-a_j(V)=2m$, the row good for one group is automatically good for the other. Empty groups are allowed.

Realize this row as in §3.3. For each simple traversal (3) gives $A\ge1$ and $R\ge2$ by adding the other two lower bounds. The parity condition gives the ordinary bits. Apply the two-mark switch and splitting criterion. This proves assertion 1.

For each color the flipped dual is strong. Otherwise the condensation has a source component giving a dicut, and the corresponding balanced nonempty primal set would contain a directed cycle in the flipped DAG. A class whose reversal gives strong connectivity has to meet every original dicut. This proves assertion 3 including all parallel copies. If the minimum dicut equals three the packing number is exactly three. When it is larger the conclusion here is a lower bound. No source–sink lift, retention of a fixed peel, or bound on the number of residual components was used.

### 3.5 Core lemma · Reserving incidences and balancing groups

Here is the second ingredient. It works for any positive integer multiplicity $j$ on any finite undirected multigraph $L$. Write $i_L(X)$ for its internal count. Suppose $b$ is integral, $b(V)=j|E(L)|$ and $b(X)\ge j i_L(X)$ for every $X$. Given a rooted hierarchy of partitions of the vertices down to singletons, there are $j$ orientations with total outdegree vector $b$ whose outdegree sums on **every cluster** differ pairwise by at most one.

Orient $j$ copies of each edge with demands $b$ by the path-reversal proof of §3.3. Each copy now has a tail. We will color the copies so each original edge has every color and every cluster is balanced.

Construct a bipartite multigraph from the leaves up. The original edges are left nodes with one free incidence for each copy, presented at its tail leaf. At a cluster take the incidences presented there, forming full bundles of $j$ at new right nodes. If $0<r<j$ remain, attach them to one more right node and join this node by $j-r$ parallel edges to a fresh left node. Pass the remaining $r$ free incidences of that **left** node up to the parent. At a leaf the input is its copies, and at an internal cluster it is the union of the passed incidences of the children. The number passed up is $b(X)\bmod j$ by induction. Nothing remains at the root.

The resulting graph is $j$-regular on both sides. A set of left nodes has at least that many neighbors by counting its incident edges. If a maximum matching misses a left node, explore unmatched edges to the right and matched edges back. An unmatched reached right node would give an augmentation. Otherwise all neighbors of the reached left set are matched back to that set, which also contains the initial unmatched node, a contradiction. Equal side sizes give a perfect matching. Remove it and repeat down to degree zero.

Color by the matchings. The $r$ incidences passed up from a partial bundle have exactly the same **set** of colors as its $r$ inputs, since both are complementary to the same $j-r$ parallel edges. Thus by induction the original copies in each cluster give a constant count per color plus one extra for each of the distinct colors passed up. This is the required balance. Taking the chosen tail of each original edge in each matching proves the lemma. Simply splitting one remainder over arbitrary later bundles without the connecting pair would lose this argument.

### 3.6 Proof of Theorem II

Let $M$ consist of primal edges incident with marks and identify edges with their duals. On $M$ require $H$ to point away from the mark. This is consistent by independence. The corresponding orientation of the dual edges in $M$ is balanced at every dual vertex. Indeed along the boundary walk of a face, arrivals at a marked vertex pair with departures, one against and one along the chosen direction. Write $u_v$ for this common outdegree and indegree, half the marked degree counting loops twice. Thus
\[
 u(X)=i_M(X)+s(X),\qquad s(X)=|\partial_M X|/2.
\]
We claim $k(X)\ge3s(X)$ for **all** shores. Orient the primal edges of the cut so $X$ is on the left. Transitions around each vertex balance, so these edges partition into simple directed circuits in this auxiliary orientation by extracting cycles. Their $K$-costs relative to $D$ sum to $k(X)$. Each circuit uses two marked edges per visited mark, and no edge is counted twice at different marks. Summing the hypothesis proves the claim. This step works for disconnected shores.

On the unmarked dual edges $L$ put $b=d-3u$. The exact cancellation is
\[
 b(V)=3|E(L)|,\qquad
 b(X)-3i_L(X)=k(X)-3s(X)\ge0 .                              \tag{4}
\]
In particular the singleton inequalities give nonnegative demands. Apply §3.5 with $j=3$, the assigned groups, and each unassigned face as its own group. Empty groups can be discarded. Add back the prescribed marked orientation to each of the three resulting dual orientations. Their outdegrees $a_j$ sum to $d$ and are balanced at each vertex and on each group. For each $X$,
\[
                  a_j(X)-i(X)\ge s(X).                       \tag{5}
\]
This follows by counting the marked outgoing edges and then the other outgoing edges. Equivalently the lower function in (5) is $i_L+u$, supermodular with a modular summand. The reserve in (4) is what permits grouping and fixing the incidences simultaneously.

At every group of total divisible by three, each row has exactly one third of that total, so its residual is even. The same holds for each unassigned face. At most two other groups remain. As in §3.4 choose one row good for both by parity. Take its actual primal orientation $H$ and corresponding bits $c$. Formula (3) and (5) give $A(C)\ge t(C)$ and $R(C)\ge2t(C)$ on every simple traversal meeting a mark.

If $C$ avoids all marks, the left side $X$ is a union of whole groups and unassigned faces. In $3a(X)-d(X)$ only the two exceptional groups can contribute. Each contribution has absolute value at most two by balance, and their sum on the whole graph is zero. Consequently
\[
          |3A(C)-K(C)|\le2 .
\]
Since $K(C)\ge3$, integrality gives $A(C)\ge1$ and $R(C)\ge2$ (use $3R\ge2K-2\ge4$). This deals also with cycles separating the two groups, which need not have zero signed period modulo three. Section 3.3 now gives $p$. For $t\ge1$ the bound $2t>t$ enables both versions of §3.2. This proves the simultaneous conclusions. In particular the degree-three decomposition is used to bound the residual in **every** signed direction, without assuming that three independently oriented graphs already constitute the desired packing. $\square$

### 3.7 Finishing Theorem I for vertex colors

When the marks are at distance at least three use Theorem II. With no marks, integrate the increment $+1$ along an arc and $-1$ in reverse in $\mathbb Z/3$. All periods vanish by adding the facial sums on one side of a simple cycle, cancelling internal edges and then splitting arbitrary closed walks. The resulting potential sends every arc to a step of the directed three-cycle. One label is independent and the other two induce a DAG with directed paths of length at most one. With a single mark the same proof works after deletion, using the side away from the mark. Add the mark to the independent class, where a single vertex cannot create a cycle in an orientation.

For two distinct close marks $a,b$ draw **all** the paths between them of length one or two, ignoring direction. They consist of the possible edge $ab$ and the paths via the common neighbors $U$. Their interiors are pairwise disjoint. On the sphere successive paths bound sectors in cyclic order, by inserting the paths one at a time in disks. A lone path has a single disk with two copies of the path on its boundary, obtained by cutting along it. Keep separate boundary occurrences until gluing. For a single edge there are no internal boundary vertices. In each sector delete $a,b$ and integrate the same increment in $\mathbb Z/3$ in each remaining component. This is legitimate even when the sector has a repeated boundary occurrence. A simple cycle in the cut disk bounds a side away from the exterior, with neither pole there or on the cycle. That side consists of clean faces, since a face incident to a pole cannot be separated from it by a curve avoiding it. Thus the sum vanishes. Equivalently one may perturb a boundary portion into the exterior collar before summing. Every edge avoiding the poles belongs to one sector and each ordinary vertex outside $U$ is internal to one sector.

Make both poles blue. In each sector choose **one** label for blue, avoiding the at most two boundary labels in $U$, and make the other two red. This makes every common neighbor red consistently, even for a lone path with two copies of the same neighbor. Locally the blue ordinary vertices are independent and a red directed path has length at most one. Thus the blue graph consists of two stars, possibly joined by $ab$, and isolated vertices. No ordinary interior red vertex can be on a red cycle, since its two incident cycle edges would lie in the same sector.

Only $D[U]$ can now cause failure. Edges between distinct common neighbors can only join consecutive paths, by the sector separation. With the edge $ab$ there is a gap, and with at most two common neighbors there is no directed cycle. In the remaining case a red cycle must be the **entire directed rim**. Pick one common neighbor $x$ and in each of its two incident sectors use the label of $x$ for blue. The opposite common neighbor of each sector has a different label, by the rim edge. Thus only $x$ changes color among common neighbors. The red rim breaks, and the same local argument excludes every other red cycle. There is now one blue common neighbor and no $ab$, so even the underlying blue graph is a forest. This proves the near case, and completes Theorem I. $\square$

**ES-QK consequence.** For a nonempty finite sink-free loopless digraph $B$, allow arbitrary digons. If each component of its asymmetric part has a plane embedding covered by either theorem, then
\[
    \vec\chi_f(B^{\rm asym})\le2,\qquad
    \gamma_{\rm cov}(B)\ge\tfrac12,\quad
    v_{\rm QK}(B)\le\tfrac12,\quad q_2(B)\le\lfloor |V(B)|/2\rfloor .
\]
The two DAG classes, with unit weights on their sets, give the first claim. Apply [`hasFracAcyclicCover_es_qk_master`](../../../DATG/Targets/ES/ClosuresAndPaper2Complete.lean) at $\theta=2$ to get the others, since $\max(1/2,1-1/2)=1/2$. The membership conclusion means a distribution on quasi-kernels with every vertex's inclusion probability at most one half, by attainment of the finite minimum over row mixtures (`DPCG.exists_colMax_eq_vDual` applied to `qkMemMatrix`). In particular for any nonnegative vertex weights some quasi-kernel has at most half the total weight, by expectation. The stated coverage uses the **full** closed in-neighborhood. The theorem gives no new general half-self-credit assertion.

### 3.8 Why the result goes beyond the earlier tests

**An infinite family with two nonzero periods.** For $m\ge4$, $H\ge1$ use vertices $(i,h)$, $i\in\mathbb Z/m$, $0\le h\le H$. In every row put the directed rim $i\to i+1$. Between successive rows use
\[
 (i,h)\to(i,h+1),\qquad (i+1,h+1)\to(i,h).
\]
These are a triangulated cylinder, with both triangles of every cell directed. Cone each end to its own mark. At each cap direct the spokes from the mark to the consecutive indices $2i<m$ in $0,\ldots,m-1$, and direct the others to the mark. The two mark degrees grow in both directions. There is one directed cap triangle per end, precisely at the transition from an outgoing to an incoming spoke. The other $m-1$ at that end are transitive. With the end rim traversed forward the signed sums are $1+s_i-s_{i+1}$ where $s_i=1$ for an outgoing spoke and $-1$ otherwise. Thus the cap total is $m$ in that convention. In coherent sphere conventions the two totals are opposite, and each sign of nonzero defect occurs $m-1$ times globally.

Take $m=6r+1$, $r\ge1$, $H=m-1$. The caps are disjoint, at distance $H+2$ between marks. Both grouped residues are nonzero. In particular the ordinary arcs admit **no** map increasing by one modulo three, since a rim has length $m$. Each dual remainder $\frac13\sum_v(\pm(d^+_v-d^-_v)\bmod3)$ equals $m-1$. No vertex meets all but one transitive face, since even the better cap leaves the opposite $m-1$ faces. The minimum dicut is three by simplicity and a directed facial triangle. The dual is cubic and every edge cut has size at least three, so it has no cut vertex (two components after removal would require at least six incidences). The unbounded ranks occur in a single block.

These examples have minimum degree five. An odd end rim with its apex requires four colors. Every triangle is facial. Indeed the rim has no triangle, and an edge of one row has precisely one common neighbor in each adjacent row, or the apex on the capped side. No triangle can use three different rows. Thus the graphs are also $K_4$-free and 4-connected. To recall the separation argument, neighbor cycles reroute paths after deletion of one vertex and then of a second, proving 3-connectivity. If three vertices separate, every component sees all three. The faces incident to one component have a nonempty boundary supported on the three vertices, by connected face adjacency. Boundary degrees there are even by rotation. This is a triangle. Two different components cannot occupy the same side of it, since contracting one to a three-spoke star leaves no region on that side touching all three corners. This would be a nonfacial triangle. A $K_4$ in a larger triangulation likewise has a triangular region holding another vertex.

Deleting the wrap edges leaves an $m$ by $m$ grid subgraph after dropping diagonals and caps. The connected crosses consisting of a row and a column touch pairwise. In any tree decomposition their bag subtrees meet pairwise and so meet at one bag (root the tree and take the deepest highest node). Fewer than $m$ vertices miss a row and a column, hence a cross. Width is at least $m-1$. Finally the triangles $((i,h),(i+1,h),(i+1,h+1))$ for even $h<H$ and even $i<m-1$ are disjoint. They force feedback vertex number at least $\lceil H/2\rceil\lfloor m/2\rfloor$. Thus none of bounded width, few feedback vertices, a single defective star with one exception, or a bounded remainder explains the result.

For arbitrarily many groups one may additionally insert a source into each of a collection of directed cell triangles away from the caps, well separated in the row coordinate, joining it to the three corners. Mark all new sources. The three signed face sums in each replacement add to the old sum by cancellation. These groups have residue zero. Taking starting rows at least three apart and at least two rows away from either end suffices, since one edge changes the row by at most one on the cylinder and each new source needs a spoke to enter it. One may orient the new spokes arbitrarily without changing those totals.

### 3.9 Exact obstructions and limits

**The cube.** In the labeling of Study 122 §9.4, the layers are $0123,4567$ with corresponding corners joined. Direct the edges as
`40 73 30 74 51 10 45 62 12 56 32 67`.
The loads are $(6,4,6,4,4,4,4,4)$. In the old one-face box test the total 12 forces two upward roundings among the six nonintegral coordinates. The four downward roundings are the odd residuals, and only the face $4567$ could hold four such vertices. Its rounded sum would be four, below $1+i(4567)=5$. On reversal the loads are $(3,5,3,5,5,5,5,5)$. The four upward roundings would have to be on $4567$, giving the same failure on $0123$. The two faces together cover all defects. For §3.4 a valid triple of rows in order $0,\ldots,7$ is
\[
(2,1,2,1,2,1,1,2),\quad (2,2,2,1,1,2,1,1),\quad (2,1,2,2,1,1,2,1).
\]
The first row has even residual on each layer. An explicit strong-flip labeling in the displayed edge order is `002011021000`. Its nonzero labels reverse exactly the edges needed to realize that first row. The cube has minimum undirected cut three, verified on all proper shores or by the cubic bipartite bound on a smaller shore of at most four vertices.

**Freezing the bit rule.** Take $a\to x\to b\to y\to a$ and $z\to x,z\to y$. Give just $ax,by$ bit one. Then $H$ has $z$ before $x,y$ before $a,b$. The only directed cycle of $D$ has $R=2$. A traversal of cost below two involving a backward step would have to use a single reversed bit-one edge and otherwise forward zero edges, giving an $H$-cycle. Thus the closed-walk tests hold. Off $a,b$ the bits force $p(x)=p(y)=p(z)$, and the two available edges on the square get the same color by the frozen rule, for either choice of bit. The two opposite distances are $1,1$. The prefix switch makes them $0,2$. This shows a failure of that rule, without claiming that every arbitrary split of the old residual fails.

**Sharp distance for simultaneous vertex prescriptions.** In the triangular bipyramid with poles 3 and 4 take
`01 12 02 30 31 23 40 14 42`.
All faces meet a pole and the poles have distance two. Vertices 0 and 1 must have different colors if both independent pole prescriptions are to remain available, by $0\to1\to4\to0$. Likewise 1 and 2 must differ by $1\to2\to3\to1$, and 0 and 2 must differ by $0\to2\to3\to0$. This is impossible with two colors. The rim is transitive so an ordinary dicoloring is immediate. This example rules out an unconditional distance-two replacement in Theorem II. Its directed four-cycle $1\to4\to2\to3\to1$ also violates the signed spacing test.

**Three genuinely exceptional groups.** Start with $0\to1\to2\to0$ and a common sink 3. In each of the three transitive faces take its order $(u,v,w)$, insert a fresh $x$ and add $v\to x,\ x\to u,\ w\to x$. The two triangles containing $u$ and $x$ are cyclic. Continue in the transitive face $(v,w,x)$, for **four insertions per original transitive face**. Mark the last insertion of each chain. Each mark is adjacent only to the first three new vertices of its chain. Distinct marks therefore have distance at least four, and the three final defective faces are vertex-disjoint. Each has the same nonzero residue, since the initial three transitive faces have coherent equal signed sums and subdivision only left one defect per region.

If each group must be rounded to floor or ceiling of its third and have even residual, the three groups of residue 1 must all round up, or the three of residue 2 must all round down. The errors then have the same strict sign while every other face is exact, contradicting the total. This also rules out the ungrouped coordinate-box parity choice here, since each group has only one nonintegral coordinate. The instance is a stacked triangulation. The verifier actually constructs exact orders and a dicoloring. The obstruction concerns the parity selection step. It does not give a three-mark counterexample to either conjecture.

### 3.10 What was checked

[`verify_astra124.py`](verify_astra124.py) is self-contained. It uses integer arithmetic and rational stationary probabilities. It checks both directions of the distance test in 14,880 four-vertex merger cases, the transition test on 960 simultaneous changes to four-vertex DAGs, the split and bad-gate examples, quasi-kernel minima, out-prime radius-two witnesses, the stationary sign and reward identities, triangle examples, all local residue roundings and the explicit obstructions. The universal inequalities use the counting, path and congruence arguments above. Sampling finite orders is not a proof of their unbounded quantifiers.

* The sphere checker orients triangular faces consistently, verifies the two occurrences per edge, connected face adjacency, cyclic links and Euler characteristic two. It reconstructs the left-to-right dual.
* For (2), the verifier independently enumerates all simple traversals and all feasible normalized heights on the four-cycle, the four-cycle with one diagonal, a triangle with a pendant edge and the three-leaf star. It uses every acyclic initial orientation and independent mark set. Adjacent heights differ by at most one, so after subtracting the minimum the range $0,1,2,3$ is exhaustive. The tests agree on 338 feasible and 24 infeasible cases.
* On the octahedron it enumerates all 4,096 orientations and all possible strong first orientations, caches the latter by outdegree, and obtains three rows by an exact complement lookup. All 254 nontrivial shore inequalities are checked for each chosen decomposition. There are 2,656 distinct input load vectors. With the script's representative choices 767 calls use (1). Each output is checked independently by topological ordering, counting votes and testing strong connectivity in each flipped dual. These counts describe the chosen replay, without asserting any switch is necessary for all choices.
* The sector replay checks all 4,608 labeled orientations of the triangular and quadrangular bipyramids. It encounters 640 directed rims. Exactly 368 orientations pass the two-pole signed spacing test, checked against both short traversal costs and an independent search for a robust coloring. It also exercises a pole edge and sectors with interior vertices.
* Nested balancing is checked on 2,274 indexed cycle inputs across multiplicities one through five, and on loop and parallel incidences. For the cylinder and added-mark tests the verifier actually reverses augmenting paths to realize (4), builds the regular bipartite graph including the partial-bundle connections, strips perfect matchings, integrates bits, verifies that each class absorbs all marks, and checks the three votes and flips. At $m=19,H=18$ the map has 363 vertices, remainder 18 and 81 exhibited vertex-disjoint directed triangles. A separate case has five marks. The signed distance-two example and the smallest cylinder additionally check (4) and (5) on all 62 and 65,534 nontrivial shores respectively.
* The 16-vertex three-group example checks all choices of the three rounded totals and uses gap insertion to produce actual orders. Exhaustion or a missing witness raises an exception. No solver, downloaded data, probabilistic search or tolerance is involved.

# Part 4 · Prioritized Lean 4.35 formalization blueprint

The names in **proposed** modules below are design suggestions. The linked files and named dependencies are existing declarations inspected in this checkout. This study adds no Lean files. The first formalization milestone should be the two-mark order theorem, which does not depend on the sector lemma or the matching construction.

### P0 · Signed paths independent of the surface

**Proposed `DATG/Core/SignedTraversal.lean`**. Fix finite vertex and edge types. Keep one edge identifier through all switches. Use a signed step consisting of that identifier and a `Bool` for reversal, with endpoint equations for lists. Reuse [`CutFlow.MultiDigraph` and `reorient`](../../../DATG/Core/CutFlow.lean) for the loopless base. Work in `ℤ` for the three sums and coerce the two possible bit values explicitly. For an orientation forget multiplicities only when passing to the adjacency relation. Acyclicity transports because an adjacency step has an edge witness.

1. Prove proposed `split_closed_walk` by strong induction on length at a repeated vertex, distinguishing the same-edge backtrack from a two-edge circuit. Derive closed-walk budgets from circuit budgets. For a closed walk in the reverse of $H$ the $A$-sum is zero. Use [`DirectedConnectivity.exists_topological_order_of_acyclic`](../../../DATG/Core/DirectedConnectivity.lean), with its list predicate `IsDirCycle`, to get an equivalence with `Fin n` for $H$.
2. Prove proposed `switch_path_sum` by list induction, with a local binary constraint for each switched edge. For the prefix use a threshold on the rank equivalence. Define a link **by existence** of a walk costing at most one. With two links, every such witness has cost one by concatenation against a fixed reverse witness. This avoids a shortest-path API for Theorem I. For the optional general height criterion (2), minimize on finite simple paths from an added origin, proving the relaxation inequality by appending and erasing repetitions.
3. Prove proposed `split_of_no_short_link_cycle` and `split_of_marked_cost` separately from a shared segment lemma. Cut a simple directed cycle at its marks. On a segment, induct up to the first bit-one step and propagate the forced ordinary bit thereafter. Output a labeling $E\to\mathrm{Fin}\ 3$ and acyclicity of each reversal. The vertex lemma should output two acyclic *supersets* covering the ordinary vertices disjointly and both containing the marks. Downward closure immediately gives a single assignment off the marks valid for all extensions.

### P1 · Spherical periods, then the two-mark order theorem

**Proposed `DATG/Core/MapPeriods.lean`**. In [`PlanarDuality`](../../../DATG/Core/PlanarDuality.lean) use `OrientedCombMap`, `M.numComps = 1` and `M.IsPlanarMap`. Define face incidence by a dart at the vertex with that face. Index all arrays by the original `M.FwdDarts`. Prove that selecting the opposite dart on a prescribed subset induces an equivalence with the new forward darts. Work with both face endpoints even when equal. The existing `dualMultiDigraph` indexes only `NonBridgeDarts`. For that interface remove dual loops, subtracting three per loop from $d$, one from each degree row and one from the internal count on every shore containing its vertex. Restore a freely chosen direction, or the prescribed marked direction, before reading vertex bits.

* Orient an arbitrary circuit along its traversal, prove `IsSimpleDicycle` in the changed map (balance, degree at most one and minimality), apply `OrientedCombMap.exists_dual_dicut_of_simple_dicycle`, and transport the boundary back. The reorientation in `simple_dual_cut_card_ge_three` gives a useful pattern. Its simplicity hypothesis is **not** needed for (3). Split the edge sum by the four endpoint membership cases to establish all three identities. In the converse direction reorient a whole boundary, apply `dual_dicut_is_dicycle` and repeatedly subtract a cycle from `exists_simple_dicycle_subset`. Preserve balance and induct on edge count.
* For a vertex avoided by a circuit, use `CombMap.faceOf_α_σ` around its rotation to prove that every incident face lies on the same shore. Represent the assignment by `M.Face → Option M.Vertex` with incidence and domain conditions. A shore of an ordinary circuit is a union of whole fibers and unassigned singletons. Prove proposed `potential_of_zero_periods` for an additive commutative group by choosing one root and one path per component, comparing paths by reversal. Instantiate with `ZMod 2` and `ZMod 3`. Isolated vertices, which have no incident darts, get a separate graph-level constructor.
* **Proposed `DATG/Core/OrientationBalance.lean`**. Use two endpoint functions on edge IDs, allowing loops. Prove outdegree realization by minimizing total positive excess among the finite choices of tails. A shortest excess-to-deficit path has distinct vertices, so reversing its edge set changes just the two endpoint counts. A second route is the slot argument of `Bridges.exists_strict_orientation_outDeg_le_iff` using `MatroidIntersection.rado_transversal_iff_of_matroid_intersection` on edge IDs. The existing bridge assumes a simple graph. In the multigraph generalization a subfamily of edges is internal to the union of its endpoints, so the slots there suffice, and equality of totals forces every slot to be used. Prove internal-count supermodularity edge by edge. Invoke [`MatroidIntersection.crossing_supermodular_box_int_decomp`](../../../DATG/Core/MatroidIntersection.lean) with [`LucchesiYounger.IsCrossingFamily`](../../../DATG/Core/LucchesiYounger.lean) on the proper nonempty shores, `IsCrossingSupermodular` for $1+i$, total $m$, lower $d_v\mathbin{\mathrm{div}}3$, upper $(d_v+2)\mathbin{\mathrm{div}}3$, `j = 3` and input $d$. Unpack `InIntCrossingBaseBox`. A `Fin 3` sum and parity lemma selects the row in §3.4. Put the application joining the two Core modules in a downstream Core file to avoid reverse imports.

**Proposed `DATG/Targets/Woodall/TwoFaces.lean`**. Use [`ExactK3.NoDigons`, `hasThreeDisjointFAS_of_three_orders` and `planar_three_disjoint_fas_and_dual_woodall_k3_of_multi`](../../../DATG/Targets/Woodall/ExactK3.lean) on `orientedToMultiDigraph`. First export the exact vote equality. Cast the three topological ranks to real potentials, prove no ties by injectivity and weaken equality to the required lower bound. This yields the FAS and dijoin conclusions.

For the stronger [`Rank4And5.HasThreeStrongFlips`](../../../DATG/Targets/Woodall/Rank4And5.lean), take the three label fibers. Apply `planar_acyclic_iff_dual_no_dicut` with empty deletion set to each changed map. A proper nonempty shore with no outgoing edge gives a forbidden shore by complement, precisely what `CutFlow.IsStrongReorientation` needs. Use `isDijoin_of_isStrongReorientation` for each fiber. For input on the cut side use `dualOrientedMap`, `CombMap.dualMap_isPlanar_iff` and `dualMap_dualMap_iso`. Account for the dart swap $α$ in the bidual, reversing the initial dual orientation if necessary. The transport of endpoint order and the proof excluding length-one and length-two directed circuits by the dicut bound are separate obligations. The existing FAS packing equivalence alone would lose the partition and strong-flip properties.

### P2 · Arbitrary multiplicity and simultaneous coloring

Extend the proposed balance file with a rooted tree of disjoint child partitions. Use `E × Fin j` for copies. Store at each node its newly created right nodes, an optional extra left node, a finite list of exposed incidences and the invariant that their count is the residue of the node demand. Close at the root. Apply `MatroidIntersection.konig_bipartite_matching_of_matroid_intersection` to the two endpoint functions of the auxiliary edge type. A cover of size $c$ meets at most $jc$ edges. Thus the returned equally large matching is perfect for $j>0$. Induct on the degree of the remaining regular graph. Then induct **up** the partition tree on the color counts, using the complementary color sets at each connector. This is the only matching machinery needed.

In the map file prove the marked incidence balance by pairing the two occurrences at each marked corner. For each cut use the extracted circuits from P1 and count the marked edges twice per visited mark. Formalize (4) and (5) without halves using $2s(X)=|\partial_M X|$. For an ordinary circuit use the partition of the shore into fibers and bound the sum of errors by considering which of the at most two exceptional fibers occur. This yields Theorem II, hence the distant part of Theorem I. Keep the distance-three corollary separate from the signed hypothesis.

### P3 · Close marks and exports to NL and ES

**Proposed `DATG/Core/MapSectors.lean`**. The missing geometric lemma is a decomposition along all one- and two-edge paths between the poles. Prove the cyclic order by applying the P1 separation lemma to pairs of paths and comparing the two rotations. Use sectors indexed by gaps. Assign ordinary incidences to gaps and split the occurrences of common neighbors, with two copies in the one-path case. Show that an interior vertex uses one gap, each gap sees at most two common boundary vertices, and ordinary circuits in a gap have zero period modulo three. For the latter, the two poles remain joined outside the circuit by a boundary path when possible. In the remaining cases use the side away from the exterior of the cut disk as in §3.7. This disk or equivalent rotation lemma is new work. The sector coloring can first be proved against this explicit interface. On the common neighbors only the full rim can be cyclic. Recolor one common vertex in the two incident gaps and check that the union of the blue stars has no undirected cycle.

**Proposed `DATG/Targets/NL/MarkedFaces.lean`**. For simple maps use `OrientedCombMap.toDigraph` and `toDigraph_isOriented`. Return an actual [`HoleRotation.Digraph.IsAcyclicColoring`](../../../DATG/Core/HoleRotation.lean) with `k = 2`. Apply `hasFracAcyclicCover_of_isAcyclicColoring` there. The different hypotheses of [`threeColorable_planar_vecChiF_le_twelve_fifths_uncond` and `threeColorable_planar_noBichromC4_vecChiF_le_two_uncond`](../../../DATG/Targets/NL/ThreeColorPlanar.lean) make them comparisons, with no need for a three-color input here.

**Proposed `DATG/Targets/ES/MarkedAsym.lean`**. Use the Core coloring result on the weak components of `D.asym`, pulling back along adjacency equivalences. A closed directed walk stays in one component. Register the finite quasi-kernel subtype and [`Bridges.nonempty_qkSet_two`](../../../DATG/Core/Bridges.lean) on `hrToDPCG D`. Supply `[Nonempty V]`, `D.IsSinkFree` and the cover at real parameter two to `hasFracAcyclicCover_es_qk_master`. Simplify the maximum and cast the size inequality back to naturals. Keep all conjecture statements in target directories.

**Verification order.** For future Lean work check each new file individually under the pinned toolchain with `lake env lean path/to/File.lean`, in dependency order. Review `#print axioms` on the public endpoints for a subset of `propext`, `Classical.choice` and `Quot.sound`, require zero warnings or proof placeholders, and keep generated artifacts outside version control. No workflow trigger is needed for this study. The reproducible check for the two files delivered here, from the repository root, is

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/core/astra124_datg_vision_quest_synthesis/verify_astra124.py
```

