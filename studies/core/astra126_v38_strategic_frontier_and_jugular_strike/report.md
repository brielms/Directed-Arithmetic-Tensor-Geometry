# Directed Arithmetic Tensor Geometry • Study 126

## Sharp triangle packing at width three, a uniform multiplicity gap, and rigidity of dense CH bridges

**Decision.** Put the first formalization effort into oriented triangle packing. For **every subfamily** of the directed triangles of an oriented partial 3-tree,
\[
                         \boxed{3\tau\le4\nu}.
\]
This settles the sharp endpoint asked for in Carbon #2. In fact two short odd cycles in vertex links completely characterize when the hereditary bound holds for *undirected* triangle families of this width (§2). A separate exchange argument attains \(3/2\) without a width or multiplicity cap when every packed triangle has a private competitor (§3). At every fixed upper bound on arc multiplicity there is a uniform gap below two (§4). Its worst-case numerical value is very weak.

The second recommendation is to enforce **realizability before optimizing CH quotients**. Section 5 rules out Carbon #1's formal \(C>1\) example as a finite biregular realization, gives a weighted CH(3) theorem with no regularity inside the three blocks, and proves strict quadratic and score inequalities on a specified regular subclass. These results leave all five unrestricted targets open. Novelty here means an advance relative to the supplied board. I make no publication-priority claim.

**Evidence.** The proof in §2 uses a finite, exhaustive induction certificate checked by [the accompanying program](verify_astra126.py). Sections 3–5 have analytic proofs. The other program tests are independent finite checks. I inspected the working tree read-only outside this study. During the assessment the [catalog](../../../DATG/CATALOG.md) changed from v3.7 to v3.8. I use the engine numbering of [the Core aggregator](../../../DATG/Core.lean), with `TracialSOSSextic` part of #10 and `Bridges` horizontal. I did not run Lean or certify any concurrent changes.

## 1. Strategic assessment

### 1.1 What is vulnerable?

The percentages are my prospective judgments for **one focused research cycle of roughly a month** with exact search and proof review. The first number concerns the specified next milestone from the starting board, the second a proof of the full target. They are subjective decision estimates. The first row separates a milestone now completed from the harder next one.

| Rank and target | Nearest consequential milestone | What the existing machinery actually stops at | Milestone / full |
|---|---|---|---|
| 1. Oriented directed-triangle Tuza | Sharp \(4/3\) at width three, then \(3/2\) on the multiplicity-three core | Carbon #2's \(3/2\) certificate leaves the interval down to \(4/3\). Carbon #4's choice of one arc per packed row leaves odd cycles in a degree-two graph. Charging them independently can cost more than \(2\nu\). Section 3 locates the remaining difficulty at packed rows with **no** private competitor. | 75% for width three, now proved here. 25% for the core / 5% |
| 2. ES-QK | The unweighted half bound at total indegree six with arbitrary digons | With asymmetric indegree at most five Carbon #3 closes it. At six its price \(6E+5\tau+\sigma-5L\) gives \(-3,-2,-2\) on the cited weight-four triangle, weight-three regular five-tournament and nonmaximal seven-tournament example. These values measure the deficit in the price test. The last improves to \(+29\) under the displayed maximal extension. No exhaustive classification of global failures follows from the three examples. | 35% / 5% |
| 3. Planar Woodall at \(k=3\) | A first-row choice theorem for six odd terminals, or all prescribed triangle profiles on a substantially larger 4-connected class | The fixed-row test requires **both** \(\lvert w(X)\rvert\le q(X)\) and \(\lvert w(X)\rvert\le r(X)-2\) with zero total and terminal parity. Study 125's three two-terminal paths and four forbidden transversal partitions obstruct even unrestricted flux for that row. A different first row works there. Three transitive-root profile types prevent automatic separator gluing. | 30% / 4% |
| 4. Planar Neumann–Lara | One weighted constant strictly below \(5/2\) on all simple planar orientations | The \(36/7\) cut-off is a dual obstruction for the specified joint 30-matching LP. A degree-six vertex can get zero bonus in the 60-set construction. The cubic matching criterion needs \(N+\lfloor N/3\rfloor<2g\), or actual circuit control. None bounds the best possible extension using several vertices. | 20% / 3% |
| 5. CH(3) and super-diagonal CH | Remove realizability artifacts on the bridge face, then treat mixed quotients without a density threshold. On the order side, pay for *overlapping* traps at \(d=q+2\) uniformly in \(q\). | Carbon #1 has a 9-vertex failure of the proposed trap disjointness and a 16-vertex failure of single-transfer repair. Its trap-free theorem covers even \(q\) and \(q\le3\) in the stated range. The stationary test at exponent one has a different correction from exponent two. | 45% for the selected dense class, now proved here. 15% for uniform trap accounting / 2% for unrestricted CH(3) |

I rank by distance to a target-wide mechanism as well as odds of finishing a subclass. By the full ES target I mean the sharp quasi-kernel half bound for every sink-free digraph, with the distributional membership and coverage versions tracked separately. The full Tuza target here is the \(3/2\) conjecture. For Woodall it is the three-dijoin conclusion at minimum dicut three in the planar setting, and for NL it is integral two-dicoloring. For CH(3) the goal is a directed triangle at minimum outdegree at least \(n/3\) in an orientation.

**Why strike here.** Tuza has both a sharp lower witness and a separator with exactly three resources. Cover purchases and packing permissions can be optimized independently, which makes the final test monotone. This gives a verifiable stopping rule for a proof search. The CH bridge comes second for immediate execution because its alleged obstruction specifies enough equalities to force concrete neighborhood intersections. I put ES second for longer-term investment because an exchange can act on many bad configurations at once, whereas the CH partition proof currently needs three dense forward relations.

For ES the fallback \(346q_2\le205n\) and the 47-vertex reselection are useful calibration. The next experiment should maximize direct coverage **jointly** with which \(A\)-vertices can be selected after pruning, including the newly disabled \(P\)-vertices. An isolated gain in one of the three examples cannot discharge a sum over interacting copies. The sharp distributional results at width three and on triangle-free planar hosts give boundary cases for a transfer theorem. The all-degree color-pairing method still permits \(v_{\rm QK}=5/7\) in its bound at indegree five.

For Woodall the first test should store the reachable terminal *pairings* at fixed outdegree under cycle reversals, and retest all tight shores after a change. Here \(q\) counts crossing one-edges and \(r\) adds twice the outgoing zero-edges in the reversed convention of Study 125. A directed reversal preserves outdegrees while it can change the components of the disagreeing edges. The four-terminal and eight-defect results apply without separation. For NL the matching objective should be the signed sum of errors **inside each separating directed circuit**. An average charge over the whole sphere loses cancellation on nested regions. A proof would have to extract one matching meeting the simultaneous restrictions. The bounds \(84/37\) on \(C_4\)-free hosts and \(12/5\) at maximum degree five use restrictions missing in the general case. For CH, a relaxed matrix can disprove an algebraic implication. A digraph counterexample also needs a lifting construction. For odd \(q\ge5\) the trap-free result still loses the last unit at \(d=q+2\), giving \(n\ge q(q+2)\).

### 1.2 Cross-engine work worth doing

The rows below account for the 40 engines once each by primary role. The named collaborations are my proposals or the deductions indicated here. They do not assert that an interface already exists in Lean.

| Engines | Operation, useful output, and test of failure |
|---|---|
| 16 `DirectedTreewidth`, 6 `TotalUnimodularity`, 28 `IndependentSets` | Transfer a packing and a cover independently through the same boundary. Label the corners by distances in *links*, retaining exactly the short odd-walk exclusions. This closes §2. The resulting hereditary property also survives a one-column join to any exact incidence block. |
| 17 `BlossomMatching`, 30 `RepairSampling`, 25 `DirectedConnectivity` | Use bipartite duality at a pivot, reserve small components in a random order, and pay for each successful component once. Section 4 gives a local sum even with unbounded multiplicity. Independent Bernoulli inclusion is unnecessary here. |
| 1 `DPCG`, 3 `HoleRotation`, 4 `Coverage`, 15 `DiscreteConvexity` | Keep a table of disabled predecessors and surviving exits for each two-layer exchange. Optimize a law on feasible tables. The key check is whether the minimum cost of restoring obligations has a usable submodular upper bound under unions. Two feasible exchanges can conflict on independence. |
| 5 `CutFlow`, 7 `LucchesiYounger`, 13 `MatroidIntersection`, 34 `OrientationBalance`, 38 `FluxSplitting` | Couple each integral degree row to a realization and its residual components. Optimize row choice on a separator before splitting. Fractional dijoin packing and integral row sums alone lose these components. |
| 20 `PlanarDuality`, 33 `SignedTraversal`, 35 `MapPeriods`, 36 `MapSectors`, 37 `HeightSwitching`, 39 `SignedTransshipment`, 40 `RootedSectors` | Store the three labeled order restrictions together with signed return distances when gluing a disk. Use height feasibility to reject an incompatible gluing, keeping other profiles. Study 125's 16-vertex stacked and 18-vertex square examples rule out a universal ordinary-parity shortcut. Its rooted triangle extension assumes cyclic labels off the root. |
| 8 `CombinatorialNullstellensatz`, 14 `EntropicLLL`, 18 `FlagSOS` | For a planar palette, enumerate simultaneous changes on a directed two-color forest with one attached color. Store the boundary orientation or monomial and certify a lower bound on weight gained. A product bound would need the actual dependency graph after recolorings. The present LP wall concerns single roles. |
| 2 `GaloisResidual`, 9 `CyclePacking`, 24 `LayeredGirth`, 29 `DegeneratePeeling`, 31 `BackwardSeparator`, 32 `LightCycleCharge` | Give simultaneous shortcut transfers a minimum-return-length test, then charge overlapping traps to original incidences with bounded total capacity. A successful girth test alone does not prove the row floor or reduce the seed set. |
| 11 `AdditiveStructure`, 19 `SpectralGap`, 22 `MeasuredStability`, 26 `RegularityStability` | Replace an assumed coset partition by overlap equivalence of actual neighborhoods. Section 5 makes the partition exact above a density threshold, including unequal block sizes. Below it ask for a quantitative estimate on failed intersections before using mixing. |
| 10 `TracialSOS`, 12 `SpectralPerron`, 21 `SignedSupport`, 23 `SchurMonotonicity`, 27 `StationaryQuadratic` | Carry the inhomogeneous reward and the exponent through a Schur trace. A useful certificate should bound the quadratic form on the realizable block masses, or directly bound the exponent-one correction. Section 5 does the former and compares both tilts explicitly. |

**Source boundaries.** I used [Study 125, §§3–8](../astra125_multi_group_cohomology_parity_strike/report.md), [Study 122, §10.1](../../targets/woodall/astra122_planar_woodall_k3_strike/report.md), [Carbon #1, A.3–4 and B.2](../../targets/ch/carbon1_uhp_surgery_and_schur_ch3/report.md), [Carbon #2, §§1.3 and 3.3](../carbon2_unified_profile_automaton_tw/report.md), [Carbon #3, §§1.2–1.5](../../targets/es/carbon3_esqk_indegree6_and_obligations/report.md) and [Carbon #4, A.2 and B.1–4](../../targets/nl/carbon4_planar_nl_and_book_tuza/report.md). For the next ES exchange, the available starting points in `DATG.Targets.ES.ObligationPruning` are `two_layer_rs_exchange` and `dynamic_obligation_min_qk_pruning`. For the unrestricted directed baseline see [McDonald, Puleo and Tennenhouse, Theorem 1.1 and Conjecture 1.2](https://arxiv.org/pdf/1806.08809). They already prove strict \(2\nu\) for nonempty directed multigraphs. A fixed factor below two for all orders is a different assertion. An additive error of order \(o(n^2)\), as in the [asymptotic packing paper](https://arxiv.org/abs/1909.07120), need not be small compared with a sparse packing.

## 2. The sharp hereditary theorem

Let \(\mathcal F\) be a set of triangles of a finite simple undirected graph \(G\). A row is the set of its three edges. Write \(\nu\) for maximum pairwise edge-disjoint row count and \(\tau\) for minimum hitting edge count. Both vanish for the empty family. The **link** \(L_v\) has vertex set \(V(G)\setminus\{v\}\) and edge \(xy\) precisely when \(vxy\in\mathcal F\). A cycle here need not be induced. The incidence graph has the rows and the graph edges as its two parts. Hereditary means every subset of the selected rows, keeping the same available columns.

**Theorem 2.1 (computer-assisted finite induction).** Suppose \(G\) is a partial 3-tree. For \(a=2,3\) the following are equivalent.

1. Every \(\mathcal H\subseteq\mathcal F\) satisfies \(a\tau(\mathcal H)\le(a+1)\nu(\mathcal H)\).
2. Every \(L_v\) has no odd cycle of length less than \(2a+1\).
3. The incidence graph has no 6-cycle for \(a=2\), and no 6- or 10-cycle for \(a=3\).

In particular every subfamily of directed triangles in an **orientation** of a partial 3-tree satisfies \(3\tau\le4\nu\), at arbitrary multiplicity. Indeed each underlying edge represents just one arc, and each link is bipartite by the in/out split at its apex. For the family of all undirected triangles the two forbidden link cycles are precisely a wheel with rim three (a \(K_4\)) and a wheel with rim five as subgraphs.

### 2.1 Necessity and the induction domain

A link cycle of length \(2j+1\), with \(j=1\) or 2, gives just the rows of the wheel if we discard the others. Consecutive rows share spokes, the rim edges are private, and there is no triple intersection. Thus \(\nu=j,\ \tau=j+1\) by alternating around the rim, giving the obstruction when \(j<a\). A link cycle also gives an incidence cycle of twice its length, so 3 implies 2.

To see 1 implies 3 directly, distinct rows share at most one edge. An incidence 6-cycle gives three pairwise intersecting rows with distinct intersections, hence \((\nu,\tau)=(1,2)\). In its absence, the rows on an incidence 10-cycle induce a chordless pentagon in the conflict graph. A chord connects rows at distance two and gives a forbidden three-row configuration with their intervening row. Its new intersection must differ from the other two by linearity. Thus \((\nu,\tau)=(2,3)\), impossible at \(a=3\). This argument uses distinct intersection **columns**, a condition revisited in §3.

For 2 implies 1, fix any subfamily, and retain the link distances from the original family. Complete the host to a 3-tree, selecting no added row. Concretely the first three vertices form a clique and each later vertex attaches to the three vertices of an existing triangle. This is the partial-tree definition used here. Equivalently a width-three tree decomposition gives such a completion. Make each bag a clique, repeatedly remove a leaf bag contained in its neighbor, or eliminate a vertex unique to a leaf bag. Its remaining neighbors form a clique of size at most three by the connected bag condition. For one bag eliminate in any order. In reverse, a clique of at most three in a growing 3-tree extends to a triangle once three vertices exist, by using a construction bag containing the clique (take its latest vertex). Use all earlier vertices if fewer than three exist. This gives the required completion. Orders below three are trivial.

Give every triangular facet, selected or not, a label at corner \(v\) equal to the distance between its other two vertices in \(L_v\), capped at \(a\), with infinity capped too. A selected face has all labels 1. At one vertex of a four-vertex bag the three labels \(x,y,z\) on its incident faces satisfy
\[
  2\max(x,y,z)\le s=x+y+z,\qquad s\text{ even or }s\ge 2a+1. \tag{1}
\]
The truncated triangle inequality gives the first test. If an entry equals the cap, \(s\ge2a\), so the second follows. Otherwise an odd sum below the threshold would yield an odd closed walk in the link by concatenating shortest paths. Splitting at repetitions produces an odd simple cycle no longer than the walk. This proves (1) even when the links are disconnected.

**Decomposition.** Start with a root facet. Every insertion on a facet creates exactly three new facets, each owned by its creating insertion. A clique containing the new vertex and two older vertices uses two of its three parents, proving that no other new facet is missed. Several insertions on one facet give siblings. A selected row is recorded once on its facet. Descendants only reuse older vertices of their attaching facet, by induction on the insertion order. Thus sibling branches share only boundary resources. When folding the three new facets, the only extra shared resources are the three spokes of the new vertex. This also describes an elimination algorithm from the last insertion back to the root.

### 2.2 Exact boundary arithmetic

Take a piece with three boundary edges \(B\), including unused fill edges. Let \(c(X)\) be minimum cover cost with \(X\subseteq B\) already free, i.e. minimize \(|C\setminus X|\). Let \(p(Y)\) be maximum packing using no boundary edge outside \(Y\subseteq B\). A boundary edge in \(Y\) is available, not compulsory. All values are finite. Put \(b=a+1\) and store
\[
 d=ac(\varnothing)-bp(\varnothing),\quad f=c-c(\varnothing),\quad g=p-p(\varnothing).
\]
This represents the full table \(D(X,Y)=d+af(X)-bg(Y)\). At an empty leaf the data are zero. At a selected triangle they are \(d=a\), \(f(X)=-[X\ne\varnothing]\), \(g(Y)=[Y=B]\). The latter leaf is allowed only at sort \(111\).

At a join on the same boundary,
\[
 c(X)=\min_{Z\supseteq X}\bigl(|Z\setminus X|+c_1(Z)+c_2(Z)\bigr),\qquad
 p(Y)=\max_{U\subseteq Y}\bigl(p_1(U)+p_2(Y\setminus U)\bigr). \tag{2}
\]
At a fold, \(B\) is the base, \(S\) the three spokes, and \(B_i\) the three child boundaries. With \(W\subseteq S\) and each spoke assigned to exactly one of its two incident children (sets \(S_i\)),
\[
\begin{split}
 c(X)&=\min_{Z\supseteq X,W}\left(|Z\setminus X|+|W|+
       \sum_i c_i((Z\cup W)\cap B_i)\right),\\
 p(Y)&=\max_{(S_i)}\sum_i p_i((Y\cap B_i)\cup S_i). \tag{3}
\end{split}
\]
For covers, the union of the local covers and the bought resources costs at most the displayed expression. Conversely take exactly the boundary purchases of a global optimum, including the free edges, and its spoke purchases. Remaining costs are disjoint. For packings a partition prevents double use. Any actual packing assigns each used shared edge to its user, and idle edges can be assigned arbitrarily. These two directions prove the recurrences. Substituting \(f_i,g_i\) for \(c_i,p_i\) gives raw outputs \(c',p'\). Add \(ac'(0)-bp'(0)\) to the sum of child offsets and subtract each raw zero entry from its vector.

The order on triples is pointwise order on \(D\). Equivalently
\[
 (d,f,g)\preceq(e,h,k)
 \iff d+a\max_X(f-h)+b\max_Y(k-g)\le e. \tag{4}
\]
The maxima separate because cover and packing choices are independent. In particular, each parent entry is a minimum of sums of child entries plus the cover charge times \(a\), since \(-b\max p=\min(-bp)\). Hence the two operations are monotone for (4), even for upper tables that are not themselves realized. At the root the required entry is \(D(0,7)=d-bg(7)\), where masks 0 and 7 denote the empty and full boundary.

### 2.3 Exhaustive finite lemma and proof of sufficiency

Here are the precise finite quantifiers and the replay rule. Use all ordered sorts in \(\{1,\ldots,a\}^3\), recording labels at corners **opposite** the boundary edges in order \(01,12,02\). The child on \(uv\) uses edge order \(uv,u3,v3\). For child labels \(x,y,z\) in the base edge order and parent labels \((u,v,w)\), test (1) on exactly
\[
 (x_0,y_0,z_0),\quad(u,y_1,z_1),\quad(v,x_2,z_2),\quad(w,x_1,y_2).
\]
These are the four vertices \(3,2,0,1\). All edge orders of a triangle arise from vertex permutations. Induct for *every* ordered labeling, so each child is available in the required order.

For each sort keep a list initially containing the zero triple, with the additional triangle triple at \(111\). From a snapshot take **all ordered pairs** at the same sort through (2) and **all ordered triples** through (3) at every allowed parent sort. Insert an output unless already dominated, deleting entries it dominates. Stop at an unchanged pass. The program then fixes these lists, clears the discovery membership cache, checks both seeds again, checks every join and fold for domination by a fixed entry at its output sort, and checks every root. It would fail on an incomplete search. No clamping, solver tolerance, random choice or reachability assumption occurs. The exhaustive result from `profile_proof` is

| \(a\) | Sorts | Distinct triples | Triples counted by sort | Ordered joins | Fold outputs counted by parent sort | Largest root entry |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 8 | 43 | 225 | 6,441 | 617,384 | 0 |
| 3 | 27 | 86 | 1,009 | 38,011 | 16,246,464 | 0 |

For sorted labels in lexicographic order the list sizes are \(21,26,31,33\) and \(27,34,34,38,39,36,36,42,41,37\), respectively. For clarity on the count, identical numerical triples occurring at different child sorts are evaluated once. For each triple of numerical inputs the code unions the parent bitsets over the Cartesian product of their three sort supports. This is exact existential projection of (1), since numerical arithmetic is independent of sort. It counts each resulting parent sort once per numerical input triple. In (3) the three bits of the packing mask select the first incident child of each spoke, with the other child receiving its complement. `check_restrictions` checks the allocation, the three inherited base bits and all eight distinct choices.

This is the only computer-assisted lemma in the universal arguments. The displayed construction and [executable enumeration](verify_astra126.py) specify a reproducible finite proof. The final inclusion checks suffice whatever method produced the lists. By structural induction each actual table is dominated by an entry of its sort, using the seeds, monotonicity and closure. The root inequality gives the result for the arbitrary chosen subfamily. This proves Theorem 2.1. \(\square\)

**Smaller direct certificate for the oriented conclusion.** Orient all fill edges arbitrarily, without adding any selected row. At a corner put 1 if its incident directions differ relative to the corner, 2 if they agree. A cyclic face gives \(111\) and a transitive face gives a permutation of \(122\). At each vertex of a four-vertex bag, the three comparisons are \(222\) or a permutation of \(112\). This follows by splitting the three incident edges into entering and leaving ones. Both patterns satisfy (1) for \(a=3\). Thus the same induction can use just the four face sorts \(111,122,212,221\), with no distance data. The verifier additionally enumerates all 64 orientations of the four-vertex clique and checks that their parent-child sort tuples equal the restricted relation used in the computation. The four lists have sizes \(24,35,35,35\). A separate fixed-list check gives **60 distinct triples, 129 tagged entries, 4,251 joins, 618,821 fold outputs and maximum root entry zero**. This is the shorter route to Carbon #2's Conjecture 3.5.

### 2.4 Sharp witnesses and closure beyond partial 3-trees

Write \(ij\) for \(i\to j\) and \(ijk\) for a cyclic row in that order. In each of the first two examples below the listed arcs are exhaustive, as are the rows. To check the latter, for each least vertex take an outgoing and an incoming neighbor above it and test for the intervening forward arc.

* Carbon #2's \(D_7\) has arcs \(01,13,30,02,12,32,\ 24,34,41,\ 05,25,53,\ 26,61,63\). Eliminate \(6,5,4,3,2,1,0\). The successive remaining neighborhoods are cliques of size at most three. The rows in circular conflict order are \(013,134,124,612,632,325,305\).
* Its \(D_5\) has arcs \(01,10,13,30,02,32,21,04,41,43\). Eliminate \(4,2,3,1,0\) with the same property. Its rows are \(013,213,210,041,043\) in circular conflict order.
* The tournament \(I(5,2)\) has all \(i\to i+1,i+2\) modulo five. Its cyclic triples are \((i,i+1,i+3)\), since the three positive steps must sum to five. Two rows conflict precisely for indices differing by \(\pm2\).

In each case there is a simple odd conflict cycle and no arc hits more than two rows. On a cycle of length \(2j+1\), a packing has at most \(j\) rows, attained by alternate rows up to the penultimate one. A cover needs at least \(j+1\) arcs, attained by pairing neighbors and covering the leftover row. Thus \(D_7\) gives equality \(4/3\) even at multiplicity two. A single digon in \(D_5\) or one more unit of width in the tournament permits \(3/2\). The wheel families for rims \(3,5,7\) likewise have ratios \(2,3/2,4/3\). Triangulating the rim by a fan and adjoining the apex gives a 3-tree completion. The program constructs the rows, checks the indicated eliminations and computes the optima by branching on whether a row is packed and which of its edges covers it.

**Proposition 2.2.** A hereditary bound \(a\tau\le b\nu\), \(0<a\le b\), survives the union of two row systems with disjoint row sets sharing at most one column. It also holds with common binary column costs for covers and capacities for packings.

**Proof.** Fix arbitrary row restrictions on the two sides. Disjoint columns are additive. For shared column \(e\), delete all rows using \(e\) on each side and denote the new packing sizes by \(\nu_i^-\). If neither optimum drops, combine the two avoiding packings and use the two original covers. Otherwise one side has a packing of size at least \(\nu_i^-+1\). Combine it with an avoiding packing on the other side. Buying \(e\) and covering both reduced systems costs at most \(1+(b/a)(\nu_1^-+\nu_2^-)\), as required. Finally buy every zero-cost column for free. The rows they meet are forbidden to a packing by capacity zero. The remaining problem is a row restriction with unit costs and capacities. \(\square\)

In particular, one can attach arbitrary pieces having equality on all row restrictions, or further pieces satisfying Theorem 2.1, along single columns. This is a statement about the given row set. If gluing host graphs creates extra cyclic triples one must include those rows in the decomposition.

## 3. A packing exchange with no width or multiplicity restriction

Consider **any selected family** of directed cyclic triangles of a finite oriented graph. Disjointness means arc-disjointness. Fix a maximum packing \(M\). Call its members centers. A private competitor of \(I\in M\) is a row outside \(M\) meeting \(I\) but no other center. Call a center active if it has a private competitor. Write \(A,D\) for the numbers of active and inactive centers.

**Theorem 3.1.** Buy the common private-competitor arc at each active center and all arcs at each inactive center. Each row left uncovered determines a distinct pair of active centers. These pairs form a matching, and each endpoint has exactly one private competitor. In particular, if \(s\) active centers have exactly one private competitor, then
\[
                \tau\le A+3D+\lfloor s/2\rfloor. \tag{5}
\]
If some maximum packing is entirely active, \(2\tau\le3\nu\). In that class \(\tau=\nu\) if the graph omits \(I(5,2)\) as a subtournament, or if \(s\le1\). The tournament in §2.4 has an entirely active maximum packing (take two nonconsecutive rows in the conflict pentagon) and attains \(3/2\).

**Proof.** Two arcs of a directed triangle determine the third. Also, three rows cannot intersect pairwise on three distinct arcs. Indeed take the middle row \(abc\), and after cyclic relabeling take the others \(abd,cae\) with \(d,e\) outside \(a,b,c\). They have no common arc even if \(d=e\). Both facts hold with digons as well. Thus private competitors at different arcs of one center would be disjoint, enabling a two-for-one exchange. This proves the common-arc assertion. Write \(e_I\) for that arc, called the anchor.

Every uncovered row \(R\) touches two or three distinct active centers, on nonanchor arcs. Maximality forces a contact, and exactly one would make it private. It is disjoint from every private competitor of each touched center by the three-row exclusion. If one could choose mutually disjoint private competitors at all its contacts, replacing those centers by the choices and \(R\) would enlarge \(M\). So some two groups of competitors conflict.

Here is the role-specific form of the pentagon argument. Write \(R=uvw\), with two contacts \(I=uvp,\ J=vwq\), using cyclic order. All five vertices are distinct. Equality \(p=w\) or \(q=u\) would give \(R\) itself, and \(p=q\) would force a digon at \(v\). A competitor on an anchor incident with the shared corner \(v\) will be called inner for this comparison. The two arcs other than the anchor are shown below, with third vertices \(r,s'\) respectively.

| Center | Inner | Outer |
|---|---|---|
| \(I\) | \(pr,rv\) | \(ur,rp\) |
| \(J\) | \(vs',s'q\) | \(qs',s'w\) |

Only these displayed arcs can give a conflict, since neither competitor meets the other center. For two inner anchors the only possible equality is \(pr=s'q\), forcing \(r=q\) and hence the packed arc \(qv\). For inner and outer, \(pr=s'w\) forces \(wv\) against \(vw\), and \(rv=qs'\) uses the packed arc \(qv\). The other mixed order follows by reversing all arcs and exchanging the two centers. For two outer anchors, \(ur=s'w\) forces \(uw\) against \(wu\). The remaining possibility is \(rp=qs'\), forcing \(r=q,\ s'=p\). All omitted equalities require equality of two of the five distinct vertices or a loop. Thus the competitors are forced to be \(puq,wqp\), sharing \(qp\). The ten arcs on the five vertices form the cycle \(qpuvwq\) with its two-step chords reversed. With the vertices numbered along this cycle the allowed steps are \(1,-2\) modulo five, isomorphic to \(1,2\) by multiplication by two.

At each contact the anchor avoids just one endpoint of the contact arc. Therefore a conflict requires both anchors to avoid their common corner, and a contact can take part in at most one conflicting pair for \(R\). Among at most three contacts there is exactly one such pair. Every choice at that pair must conflict, since otherwise any competitor at the possible third contact completes a disjoint choice. The forced coordinates above imply both groups are singletons.

Finally fix \(I=uvp\) with anchor \(pu\) and sole competitor \(puq\) as above. A pair through \(uv\) forces the other center to contain \(qv\). The packing determines this center uniquely, hence also \(w\) and \(R\). A pair through \(vp\) forces \(vq\) by the same argument in the reversed graph with center \(pvu\). The arcs \(qv,vq\) cannot coexist. This proves the matching assertion globally. Add one arc per uncovered row to get (5). If there are no inactive centers and no possible pair, the anchors alone suffice, and \(\nu\le\tau\) follows by disjointness. \(\square\)

The proof only uses the absence of improving exchanges removing at most three centers, including the empty exchange. For a packing with that local property the same construction gives (5) in terms of its size. In particular, an entirely active such packing already implies the \(3/2\) estimate. Inactive centers are a genuine limitation of this accounting. For a family of disjoint rows all centers are inactive, and the initial purchase costs \(3\nu\) although \(\tau=\nu\).

**A qualification on the pentagon in Carbon #4.** The headline of Theorem B.3 includes non-induced cycles. The proof later narrows this to five distinct intersection arcs, as does the Lean statement. Here is why the qualification matters. Take the six-vertex orientation with arcs \(01,02,30,40,15,50\) and all four arcs from \(\{1,2\}\) to \(\{3,4\}\). The only rows are \(T_{ij}=0ij\) for these four pairs and \(015\). The order \(T_{13},015,T_{14},T_{24},T_{23}\) closes a conflict pentagon with chord \(T_{13}T_{14}\). Its first two intersections coincide at \(01\), which has multiplicity three. Deleting vertex 0 leaves a bipartite graph, so there is no \(K_4\), let alone the tournament. The program independently tests the row set, conflict edges, cycle and clique exclusion. This distinction leaves the multiplicity-two application intact.

## 4. A uniform gap at every fixed arc multiplicity

This section applies to arbitrary subfamilies of cyclic triangles in a finite simple digraph, **allowing digons**. The multiplicity of an arc is its row count in the selected family. Define the integer defect \(s(\mathcal F)=2\nu(\mathcal F)-\tau(\mathcal F)\). It is additive over components of the conflict graph, since distinct components have disjoint arc sets.

### 4.1 The pivot and the strict unit saving

For completeness here is the local argument underlying [McDonald–Puleo–Tennenhouse](https://arxiv.org/pdf/1806.08809), adapted to selected rows. At vertex \(v\), take the bipartite graph whose left vertices are outgoing arcs and right vertices incoming arcs at \(v\). Join two when they make a selected row, labeling this edge by its arc opposite \(v\). Each label occurs just once at \(v\). Let \(p\) be maximum matching size. There is a vertex cover of size \(p\). Indeed, start at unmatched left vertices, traverse unmatched edges left-to-right and matched edges right-to-left. No unmatched right vertex is reached, since reversing an augmenting path would enlarge the matching. Matched endpoints are reached in pairs. Take unreached left vertices and reached right vertices. Each edge is covered by the traversal rule, and this takes exactly one vertex of each matched pair and no others.

Write \(X\) for those \(p\) incident arcs, \(B\) for the \(p\) opposite labels of the matching. The matching gives \(p\) disjoint rows. Delete rows through \(v\) and rows using any arc of \(B\), obtaining \(\mathcal F'\). The chosen packing extends any residual packing and \(X\cup B\) extends any residual cover, so
\[
 \nu\ge p+\nu',\qquad \tau\le 2p+\tau',\qquad s(\mathcal F)\ge s(\mathcal F'). \tag{6}
\]

**Lemma 4.1.** Every nonempty family has \(s\ge1\).

**Proof.** Induct on row count, pivoting at a vertex of a row. A nonempty residual system gives the claim by (6). Otherwise \(p\ge1\) and only \(\tau=2p,\ \nu=p\) needs exclusion. The \(p\) labels alone cannot cover. Choose a row \(R\) through \(v\) avoiding \(B\). It meets \(j=1\) or 2 matched rows by incident arcs, by maximality of the matching. Call their opposite labels \(B_0\).

Look at rows away from \(v\) avoiding \(B\setminus B_0\). Each uses some member of \(B_0\) by emptiness of the residual. Their cover number is at least \(j\), since a cheaper cover with \(X\cup(B\setminus B_0)\) would cost less than \(2p\). They contain \(j\) disjoint rows. For \(j=1\) this is nonemptiness. For \(j=2\), a pairwise intersecting family has a common arc by linearity and the three-row exclusion of §3 (take any two rows and test every other row against them). This would give a one-arc cover.

These \(j\) rows avoid the remaining \(p-j\) matched rows. They also avoid \(R\). Each contains a label in \(B_0\) sharing its head or its tail with the opposite arc of \(R\), since the corresponding matched row shared an incident arc with \(R\). The two labels are distinct, and a cyclic triangle cannot use two distinct arcs of the same head or tail. Thus we have \(p-j+j+1=p+1\) disjoint rows, a contradiction. \(\square\)

### 4.2 A local inequality independent of the maximum multiplicity

For a row \(T\), let \(S_T\) consist of the vertices of \(T\) and of every row sharing an arc with \(T\). In the subfamily on \(S_T\) take the conflict component \(H_T\) containing \(T\). Write \(m_T\) for its number of distinct arcs, \(t_T\) for its number of rows. Let \(B_T\) consist of vertices **outside** \(S_T\) in rows sharing an arc with \(H_T\). These definitions refer to the original family throughout.

**Theorem 4.2.** For any integer \(K\ge3\) and any packing \(P\),
\[
 \boxed{\displaystyle
 \lfloor K/3\rfloor\,s(\mathcal F)\ \ge\
 \sum_{\substack{T\in P\\m_T\le K}}
 \binom{|S_T|+|B_T|}{|S_T|}^{-1}.} \tag{7}
\]
In particular a positive fraction of a maximum packing with uniformly bounded local data suffices for a uniform improvement, even if other arcs have unbounded multiplicity.

**Proof.** Order all host vertices uniformly at random. Before each vertex pivot, remove every current nonempty conflict component with at most \(K\) distinct arcs. Call each such removal a peel. Then apply (6) to the current rows at that vertex, allowing an empty pivot. The final family is empty. Each peel contributes at least one unit of defect by additivity and Lemma 4.1. Pivots cannot increase the remaining defect. Hence the number of peels is at most \(s(\mathcal F)\) in every order.

For each summand consider the event that all of \(B_T\) precedes all of \(S_T\). Until the first vertex of \(S_T\), no pivot can delete \(T\). It would either be at a vertex of \(T\), or select an opposite label of a row sharing an arc with \(T\). Either type of pivot vertex belongs to \(S_T\). If \(T\) has not yet been peeled, just before that first pivot every row using a vertex of \(B_T\) has gone. The current component of \(T\) lies inside \(H_T\). Indeed the first step on a conflict path leaving \(H_T\) would have to use an outside vertex, necessarily in \(B_T\), since all internal neighbors belong to the original component. So this component has at most \(K\) arcs and is peeled at that latest time.

Assign each successful \(T\) to the peel that took it. At most \(\lfloor K/3\rfloor\) disjoint packed rows fit in a peel. The relative order on \(S_T\cup B_T\) gives precisely the reciprocal binomial probability in (7), including probability one for \(B_T=\varnothing\). Take expectations of the deterministic count. No independence between events is needed. \(\square\)

### 4.3 Consequence for every fixed cap

**Corollary 4.3.** Let the maximum multiplicity be at most \(d\ge2\). For orientations put \(K=\binom{3d}{2}\), and with digons use \(K=3d(3d-1)\). Put
\[
 L=\left\lfloor\frac{(2d-3)K+3}{2}\right\rfloor,\qquad
 Q_d=\lfloor K/3\rfloor\binom{3d+L}{3d}.
\]
Then
\[
                       Q_d\tau\le (2Q_d-1)\nu .
\]
At \(d=1\) there is equality \(\tau=\nu\).

**Proof.** Each of the three arcs of \(T\) adds at most \(d-1\) vertices, giving \(|S_T|\le3d\) and \(m_T\le K\). A connected order of the \(t_T\) rows starts with three arcs and adds at most two each time, so \(m_T\le2t_T+1\). The \(m_T\) arcs have at most \(d m_T\) incidences, of which \(3t_T\) are internal. Each outside vertex counted in \(B_T\) needs a distinct additional incidence, since a row sharing a fixed internal arc has only one vertex left. Consequently
\[
 |B_T|\le d m_T-3t_T\le ((2d-3)m_T+3)/2\le ((2d-3)K+3)/2.
\]
The binomial coefficient in (7) is nondecreasing in each of the two set sizes by the factorial formula. Use a maximum packing and clear denominators. At cap one all rows are disjoint. \(\square\)

For oriented `MultLeThree`, \(K=36,\ L=54,\ Q_3=12\binom{63}{9}=284012277780\). This is a **uniform** factor below two for arbitrary order. Its numerical weakness is severe. For \(\nu<Q_3\) the integer saving given by this worst-case constant is already supplied by Lemma 4.1. The structural gain is the local additive count (7) and its all-\(d\) consequence. Neither it nor (5) proves \(3/2\) on all of `MultLeThree`. The dependence on \(d\) gives no absolute factor below two for the unrestricted problem.

## 5. Dense CH bridges must split into halves

### 5.1 Realizability and weighted CH

Let a finite oriented graph with no directed triangle have three nonempty blocks \(X,Y,Z\) of sizes \(n_X,n_Y,n_Z\). The only allowed cross relations are
\[
 X\xrightarrow{a}Y,\qquad Y\xrightarrow{b}Z,\qquad
 Z\xrightarrow{c}X,\qquad Y\xrightarrow{f}X.
\]
Each is biregular. A label \(p\) means that every source sees a fraction \(p\) of the destination block and every destination receives from a fraction \(p\) of the source block. Internal orientations are arbitrary subject to the global hypotheses. Assume
\[
           \min(a,b,c)>2/5,\qquad 2a+f>1. \tag{8}
\]

**Theorem 5.1.** Each block splits into two equal nonempty halves indexed by \(0,1\). The three forward relations run only \(X_i\to Y_i,\ Y_i\to Z_{1-i},\ Z_i\to X_i\), so \(a,b,c\le1/2\). No internal arc of \(X\) or \(Y\) crosses its two halves. Every such graph satisfies `WeightedCH D 3`. Explicitly, for every nonnegative vertex weight \(w\) some vertex \(v\) satisfies
\[
                   w_v+3w(O(v))\le \sum_u w_u. \tag{9}
\]

**Proof of the partition.** For \(x\in X\) put \(U_x=O(x)\cap Y,\ W_x=I(x)\cap Z\). If \(x,x'\) share \(y\in U_x\cap U_{x'}\), the \(Z\)-outneighbors of \(y\) avoid \(W_x\cup W_{x'}\), giving
\[
             |W_x\cap W_{x'}|\ge (2c+b-1)n_Z>0 .
\]
Conversely, a common \(z\) in the \(W\)'s makes its \(Y\)-inneighbors avoid both \(U\)'s. Thus \(|U_x\cap U_{x'}|\ge(2a+b-1)n_Y>0\). The two intersection relations coincide. They are transitive, since two such intersections inside one \(U\) have combined size greater than \(a n_Y\) by \(3a+2b>2\). Hence we have equivalence classes.

There are at most two classes because representatives have disjoint \(U\)'s of size \(a n_Y\). For fixed \(x\) the average intersection size over \(x'\in X\) is \(a^2 n_Y\), by the indegrees in \(Y\). One class would force it to be at least \((2a+b-1)n_Y>a^2 n_Y\), since \(b>(1-a)^2\). There are exactly two classes \(X_i\).

Every vertex of \(Y\) belongs to the \(U\)'s of exactly one class in the sense that its nonempty set of \(X\)-predecessors lies in that class. Define \(Y_i\) accordingly, and \(Z_i\) by the analogous \(W\)'s. Counting \(X_i\to Y_i\) and \(Z_i\to X_i\) gives
\[
             |X_i|/n_X=|Y_i|/n_Y=|Z_i|/n_Z=\lambda_i .
\]
Each \(\lambda_i\ge a\), hence each is at most \(1-a<3/5\). For \(y\in Y_i,z\in Z_i\), their \(X\)-predecessors and \(X\)-successors respectively have sizes \(a n_X,c n_X\) in the same \(X_i\). They intersect since \(a+c>\lambda_i\). So \(yz\) is forbidden, and all \(Y_i\)-outflow to \(Z\) goes to \(Z_{1-i}\). Counting it both ways gives \(b\lambda_i=b\lambda_{1-i}\). This proves the halves assertion and the forward density bounds.

An arc \(x\to x'\) between different \(X\)-halves would make \(I(x)\cap Y\) disjoint from both \(U_x\) and \(U_{x'}\), by absence of digons and triangles respectively. Those two \(U\)'s are disjoint, contradicting \(2a+f>1\). For an arc \(y\to y'\) across \(Y\)-halves use \(O(y')\cap X\) against the disjoint \(X\)-predecessor sets of \(y'\) and \(y\). This proves confinement. Only this last step used the second inequality in (8).

**Proof of (9).** For zero total mass the claim is immediate. Normalize a positive total to one, and write \(x,y,z\) for the block masses and \(x_i,y_i\) for half masses. Suppose all loads on the left of (9) exceed one. In \(X_i\) with \(x_i>0\) take their average with probabilities \(w_v/x_i\). Internal outgoing products sum to at most \((x_i^2-\sum_{v\in X_i}w_v^2)/2\), since each unordered pair occurs at most once. All external outneighbors lie in \(Y_i\). Hence
\[
           1<\tfrac32 x_i+3y_i .
\]
This also holds if \(x_i=0\), by taking any vertex there. Adding gives \(2<3x/2+3y\), or \(x/2+z<1/3\). Choose \(i\) with \(x_i\le x/2\). Any vertex in \(Z_i\) has load at most \(3(z+x_i)<1\), a contradiction. \(\square\)

This last argument only needs the indicated support restrictions on outneighbors of \(X_i\) and \(Z_i\). It uses neither regularity nor completeness of those allowed relations once the partition is known. It proves the weighted assertion on the full host, with the witnessing vertex allowed to have zero weight. Arbitrary induced subgraphs may lose entire halves.

### 5.2 Strict quadratic bound and both stationary scores

For this part assume in addition that all vertices in each block \(i\) have internal indegree and outdegree \(d_i\). Keep the explicit numerical premise \(1+3d_Z\le n_Z\) so the proof below is elementary and self-contained. The repository's existing `StationaryQuadratic.regular_qFree3_card_ge` supplies this premise on \(Z\) in a Lean specialization. Put \(\alpha_i=(1+3d_i)/n_i\) and write the load quotient on **total** masses as
\[
 M=\begin{pmatrix}\alpha_X&3a&0\\3f&\alpha_Y&3b\\3c&0&\alpha_Z\end{pmatrix}.
\]

**Theorem 5.2.** If \(M\ell=\mathbf1\) has a strictly positive solution, then \(f<c\) and \(C=m^\top M m<1\) for **every** probability vector \(m\) with \(m_X+m_Y>0\). For a stationary probability \(m\) of \(L=M\operatorname{diag}(\ell)\), both normalized scores defined below satisfy
\[
                   U_1\ge1-C>0,\qquad U_2=1-C+E_{R,2}>0 . \tag{10}
\]
No group action on any block is assumed.

**Proof of strictness.** First \(\alpha_X,\alpha_Y<3/5\). In either confined half of size \(N=n_i/2\) with positive degree \(d=d_i\), the \(d\) outneighbors of a fixed vertex send \(d^2\) arcs. At most \(d(d-1)/2\) stay among them. None goes to the root or its \(d\) inneighbors, so the rest number at most \(d(N-2d-1)\). Thus \(5d\le2N-3\), giving the strict bound. For degree zero use \(n_i\ge2\).

The last row gives \(3c\ell_X+\alpha_Z\ell_Z=1\), whereas the middle row gives \(3f\ell_X+3b\ell_Z<1\). Since \(3b>\alpha_Z\), necessarily \(f<c\le1/2\). Moreover
\[
 \ell_X<1/(3c)<5/6,\quad
 \ell_Y=(1-\alpha_X\ell_X)/(3a)>1/3,\quad
 3f\ell_X+3b\ell_Z\ge 2f(3c\ell_X+\alpha_Z\ell_Z)=2f .
\]
It follows that \(\alpha_Y<3(1-2f)\).

For \(r=m_X,s=m_Y,t=m_Z\), expansion of the squared total gives
\[
 1-C=(1-\alpha_X)r^2+(1-\alpha_Y)s^2+(1-\alpha_Z)t^2
 +(2-3(a+f))rs+(2-3b)st+(2-3c)tr . \tag{11}
\]
The terms involving \(t\) are nonnegative. Write \(k=\max(0,3(a+f)-2)\). If \(f\le13/30\), then \(k\le4/5\) and both diagonal deficits exceed \(2/5\). If \(13/30<f\le4/9\), then \(k\le5/6\) and \(1-\alpha_Y>3/5\). If \(f>4/9\), then \(k<1\) and \(1-\alpha_Y>2/3\). In all three cases \(k^2<4(1-\alpha_X)(1-\alpha_Y)\). Completing the square in \(r,s\) proves strictness for \(r+s>0\).

**Stationary law and normalization.** The vertex matrix \(I+3A\), with \(A\) the outgoing adjacency matrix, has integer determinant congruent to one modulo three by the determinant expansion. It is invertible and preserves the three-dimensional subspace of block-constant functions, so its restriction there is onto. Its unique load solving \((I+3A)\xi=\mathbf1\) is therefore block-constant, with \(\xi_v=\ell_i/n_i\) on block \(i\). The quotient formula follows by summing the outgoing weights at a vertex.

The row-stochastic matrix \(L\) has a stationary probability. For instance average the first \(N\) iterates of any initial probability and take a convergent subsequence in the compact simplex. Multiplication by \(L\) changes each average by a difference of probabilities divided by \(N\). Stationarity and the positive forward cycle force all three masses positive. Set
\[
 \sigma=\sum_i\ell_i,\quad h_i=m_i/\ell_i=(M^\top m)_i,\quad
 g_i=\sigma-1-\tfrac13\sum_j(M_{ji}-M_{ij})\ell_j,\quad
 U_1=\sum_i m_i g_i,\quad U_2=\sum_i m_i h_i g_i .
\]
By biregularity \(\mu_v=m_i/n_i\) is stationary for \((I+3A)\operatorname{diag}(\xi)\), and \(h_v=h_i=\mu_v/\xi_v=\mu_v+3\sum_{u\to v}\mu_u\). With \(o_v,i_v,r_v\) the outgoing, incoming and nonneighbor \(\xi\)-masses excluding \(v\), we have \(\xi_v+3o_v=1\) and \(g_i=\sigma-1-i_v+o_v=r_v-o_v\). In the repository's notation, normalize \(\pi_v\) proportional to \(\mu_v o_v\). It is stationary for the outgoing walk with probabilities \(\xi_w/o_v\) on \(v\to w\), since \(\xi_w\sum_{v\to w}\mu_v=\mu_w o_w\). Thus \(\Lambda=\sum_v\pi_v/o_v\) gives \(U_1=\mathcal S/\Lambda\) for the ordinary stationary score. \(U_2\) uses exponent two.

These lifted laws are unique for the respective walks. The forward half-block sequence is \(X_0,Y_0,Z_1,X_1,Y_1,Z_0,X_0\). Every prescribed two-step passage through consecutive halves is possible by intersection in the middle half, since both degrees there exceed half its size. Longer passages follow by extending one step at a time with nonempty incoming sets. Hence the vertex walks are irreducible. For two stationary probabilities with the second strictly positive, a maximum ratio of the first to the second at a vertex is a convex average of the ratios at its predecessors. The maximum then propagates to all predecessors, hence everywhere, and normalization gives equality.

**The exponent-two identity.** Define
\[
 E_{R,2}=\sum_{i<j}\left(1-\tfrac{M_{ij}+M_{ji}}3\right)
              \ell_i\ell_j(h_i-h_j)^2\ge0 .
\]
This is exactly the sum of \(\xi_v\xi_w(h_v-h_w)^2\) over unordered nonedges. Within-block differences vanish. Expansion yields \(\sum_v\xi_v h_v^2 r_v-2\sum_{\{v,w\}\text{ nonedge}}\mu_v\mu_w\). Also
\[
 \sum_v\xi_v h_v^2 o_v
 =\tfrac13\left(C-\sum_v\mu_v^2\right)
 =\sum_{v\to w}\mu_v\mu_w ,
\]
using \(C=\sum_v\mu_v h_v\) and the load and stationarity identities. Subtraction and the expansion of \((\sum_v\mu_v)^2=1\) give \(U_2=1-C+E_{R,2}\).

**The exponent-one comparison.** The probability on ordered block pairs \(m_i L_{ij}\) has both marginals \(m\). Write \(t=h_i,u=h_j\), so \(0<t,u\le 8/5\) since all entries of \(M\) are at most \(3/2\). Put \(F(t)=(t-1)^2/t\). Pointwise,
\[
                 (1-t)(u-1)/t\le F(t)+F(u).
\]
For \(u\le4t\), the absolute value on the left is \(\sqrt{u/t}\sqrt{F(t)F(u)}\le F(t)+F(u)\) by squaring the difference of square roots. For \(u>4t\), \(t<2/5\) and \(u-1\le3/5<1-t\), so \(F(t)\) suffices. Now \(\mathbb E t=C,\ \mathbb E(1/t)=\sigma,\ \mathbb E(u/t)=\ell^\top M m\) by direct summation. Taking expectations gives
\[
 \ell^\top M m-\sigma-C+1\le2(\sigma+C-2).
\]
Therefore \(U_1=\sigma-1-(\ell^\top M m-1)/3\ge1-C\). This completes (10). \(\square\)

### 5.3 Recomputing the Carbon #1 obstruction

The matrix in [Obstruction B.2](../../targets/ch/carbon1_uhp_surgery_and_schur_ch3/report.md) is
\[
 M_*=\begin{pmatrix}1&3/2&0\\3/4&1&3/2\\3/2&0&1/4\end{pmatrix}.
\]
Its printed vector \((71,24,19)^\top/107\) maps to \((1,423/428,445/428)^\top\). The corrected vectors and scores, verified by substitution, are
\[
 \ell=(68,26,20)^\top/107,\qquad m=(459,221,65)^\top/745,\qquad
 \sigma=114/107,\qquad C=555116/555025,
\]
\[
 U_1=6853/159430,\qquad U_2=134071/4440200,\qquad
 E_{R,2}=134799/4440200.
\]
In particular the \(C>1\) obstruction to the **relaxed** quadratic test stands. The nonedge identity gives \(U_2>0\), while \(U_1>0\) is a separate calculation and \(U_1\ne U_2\). As an algebraic check of the exponent-two formula even without a host, expand the displayed quotient sum for \(E_{R,2}\) with these rational vectors. The script checks both load and stationarity equations before comparing the scores.

A finite biregular realization with regular interiors is impossible. Here \(a=b=c=1/2,\ f=1/4\) satisfy (8), which forces \(\alpha_X,\alpha_Y<3/5\) by the confined-half count, contradicting both printed diagonal entries 1. The same exclusion holds if these entries are specified only by average internal degrees. In a half of size \(N\) an orientation has average outdegree at most \((N-1)/2\), giving \((1+3\bar d)/(2N)\le(3N-1)/(4N)<1\) also after averaging the two halves. This takes the obstruction beyond the Abelian orbit setting.

**Realized examples.** Give each block size \(n\), each half coordinates modulo \(n/2\), and use no internal arcs. For the three forward relations in Theorem 5.1 use all coordinate offsets \(0,\ldots,k-1\) into the prescribed half. For \(Y_i\to X_{1-i}\) use \(0,\ldots,j-1\). The reverse relation misses every opposite forward arc. Any directed triangle would traverse all three forward relations, which change the half index once. All degrees follow by translation.

| \((n,k,j)\) | Positive load \(\ell\) | Reverse density |
|---|---|---|
| \((4,2,1)\) | \((124,112,52)/199\) | \(1/4\) |
| \((12,5,3)\) | \((2532,2424,912)/3241\) | \(1/4\) |
| \((16,8,7)\) | \((1264,1216,112)/1903\) | \(7/16\) |
| \((20,10,9)\) | \((17420,16880,1220)/26191\) | \(9/20\) |

The program builds all four graphs from scratch, counts both sides of every relation, excludes every cyclic triple, recovers the two equivalence tests and checks the exact stationary laws and inequalities. The examples include all three reverse-density ranges of (11), and the second has all three forward densities strictly below half.

**Remaining obstruction.** At lower forward densities the argument for transitivity of neighborhood overlap can fail its numerical test. If \(2a+f\le1\), the forbidden union used for confinement fits inside one block in the counting argument. Neither observation supplies a counterexample to weighted CH. We have no proof here for arbitrary bridge parameters, arbitrary stationary CH supports, or the general super-diagonal problem.

## 6. Lean 4.35 blueprint in dependency order

The following are source-level integration notes. Names identified as proposed are new. The concurrent [ProfileAutomaton](../../../DATG/Core/ProfileAutomaton.lean), [BoundedTreewidth](../../../DATG/Targets/Tuza/BoundedTreewidth.lean) and [ObligationPruning](../../../DATG/Targets/ES/ObligationPruning.lean) files were present on the final read. Treat the catalog's 40 numbered engines and the newly visible source modules separately. No claim about compilation of those files is made here.

1. **Selected rows and costs.** Use [`DATG.Targets.Tuza.OrientedTuzaThreeHalves`](../../../DATG/Targets/Tuza/OrientedTuzaThreeHalves.lean) for `Arc`, `DirTri`, `triHasArc`, `triArcs`, `mem_triArcs`, `triArcs_card`, `trisContaining`, `dirTri_unique_of_two_arcs_general`, `c3Matrix`, `triangleAdjGraph` and `nuC3_eq_indepNum_dual`. Keep the existing least-vertex convention. Propose `selectedRows` as a row subtype for a `Finset (DirTri D)`, with the same arc columns. Prove once that Boolean supports compute unit `tauInt` and `nuInt` of this matrix. Truncate integral covers at one, use nonempty rows to bound packing entries by one, and convert to disjoint row supports. Specialize at `univ` to `tauC3` and `nuC3`. The interfaces `IsIntCover` and `IsIntPacking` live in [`DATG.Core.TotalUnimodularity`](../../../DATG/Core/TotalUnimodularity.lean). Keep the generic incidence lemma independent of digraphs.

2. **Facets and labels.** In [`DATG.Core.DirectedTreewidth`](../../../DATG/Core/DirectedTreewidth.lean) use `digraphUnderlying`, `IsPartialKTree` and the earlier-neighbor ordering of `IsKTree`. The host completion alone suffices. `partialKTree_embed_oriented_kTree` can supply an oriented completion if needed, but new fill triangles must stay unselected. Propose a finite fold by descending insertion index, with an accumulator per ordered facet. Prove the facet ownership invariant of §2.1 before introducing costs. Reuse `facetMap` for indexing and permute the three edges into the stated order. `isPartialKTree_hasTreeDecomp` goes from partial trees to bags. For a public result starting with `HasTreeDecomp` one needs the reverse conversion of §2.1. For the first oriented theorem one may label each corner by 1 for opposite incident directions and 2 for equal directions in a completed orientation. At every bag vertex these triples are \(222\) or permutations of \(112\), hence legal even for \(a=3\). This bypasses distance formalization for that corollary. Add the capped-distance lemma separately for the full undirected equivalence.

3. **Cost semantics.** Instantiate `DATG.Core.ProfileAutomaton.TropicalProfileAutomaton` with sorts `Fin 3 → Fin a` offset by one (or the four direction sorts in §2.3), profiles `Fin 8 × Fin 8`, zero `base`, equality-only zero `relaxCost` and identity-only `autAct`. Give empty and selected leaves arity zero and legal folds arity three. The `transCost` and `joinCost` kernels take the least cover charge times \(a\) among choices inducing the requested child masks in (2)–(3), with `⊤` for an impossible tuple. Set `rootCost` to zero at \((0,7)\) and `⊤` elsewhere. Prove the semantic correspondence with `TropTree`, `evalTree`, `liftTrans` and `liftJoin`. Prove that decoding \((d,f,g)\) commutes with normalization and that (4) is `DATG.Core.ProfileAutomaton.TableLe`. Those are the only arithmetic bridges needed.

4. **Small invariant, independent checker.** Store the fixed triples and their sort-support masks, using [`DATG.Targets.NL.PartialFourTreesCert`](../../../DATG/Targets/NL/PartialFourTreesCert.lean) declarations `numStates`, `stateTable`, `facetTable` as a packing pattern only. Check the masks, seeds, joins, folds and roots, omitting discovery. For each numerical output compute the union of sort masks of all entries above it and check that this contains the required parent mask. Factor the three input support unions as in `first`, `second` and `tags`. Prove their membership specification by finite disjunction. Split the final closed Boolean test by the first input index and use small kernel-reduced batches (`decide +kernel`). The work per triple and elaboration cost need measurement. Use `IsClosedTropicalFamily` and `tropical_oneFacet_root_soundness` at \(B=0\), without a clamp. Propose `oriented_partialThreeTree_tuza_four_thirds` in the Tuza target. The matching lower example and the digon boundary are already stated in `DATG.Targets.Tuza.BoundedTreewidth.orientedThreeTree_D7_tau_four_nu_three` and `digonThreeTree_D5_tau_three_nu_two`.

5. **One shared column.** Generalize the coefficients of `OrientedTuzaThreeHalves.unitCap_sharedArc_tuza_gluing` to \(0<a\le b\) by the two cases of Proposition 2.2. [`DATG.Targets.Tuza`](../../../DATG/Targets/Tuza.lean) also has `sharedArc_tuza_gluing` and `PlanarTriangleSystem.weighted_minimax`. Use `TotalUnimodularity.IsTotallyUnimodular.submatrix` and `tu_integral_packing_covering` for exact pieces under row restriction. Avoid an arbitrary-capacity conclusion for the new width-three estimate.

6. **Exchange branch, depends only on step 1.** In [`DATG.Targets.Tuza.MultLeThree`](../../../DATG/Targets/Tuza/MultLeThree.lean) use `dirC3_incidence_no_four_cycle` and `dirC3_incidence_no_six_cycle`. The existing `single_T1_arc_lemma` takes a maximum packing of the full family. Abstract its exchange to selected rows or use the short exchange directly. `conflict_c5_forces_I52` correctly requires injectivity of both rows and intersection arcs. Its existential embedding alone does not fix the roles of \(p,q,v\). Propose `private_pair_forced_coordinates` for the four cases of §3, then `residual_pair_injective_on_centers` by packing uniqueness and asymmetry at \(qv\). Sum the two-element fibers on singleton groups to obtain (5). No `MultLeThree` premise enters this branch.

7. **Local saving branch, depends only on step 1.** Build the pivot graph on the two kinds of incident arc. [`DATG.Core.BlossomMatching.bipartite_konig_duality`](../../../DATG/Core/BlossomMatching.lean) returns a cover and matching of equal cardinality. Map `Sym2` edges to unique opposite labels and prove (6) and Lemma 4.1. Define \(s\) in `ℤ` to avoid truncated subtraction. Prove additivity by partitioning columns of components. Induct on a distinct list of vertices, recording the set of packed roots peeled so far. Formalize the order count by restricting permutations to \(S\cup B\) and counting the positions of \(S\), clearing positive binomial denominators. The finite-sum interchange resembles [`DATG.Core.RepairSampling.prodExpect_sum`](../../../DATG/Core/RepairSampling.lean), but `prodExpect_indicator_disjoint` is for a product law and does not supply this permutation count. Use `MultLeThree.sum_arc_mult_eq_three_mul` for the internal incidence term and specialize the general cap lemma to `MultLeThree.MultLeThree`. Keep the integer statement \(Q_d\tau\le(2Q_d-1)\nu\) at the public boundary.

8. **CH branch, independent.** In the CH target propose `BridgeData` for the three block predicates and four biregularities. Prove `overlap_iff`, `two_equal_classes`, `confined_internal_arcs`, then the weighted averaging result with conclusion [`DATG.Targets.CH.SignedInverseAndStability.WeightedCH D 3`](../../../DATG/Targets/CH/SignedInverseAndStability.lean). Keep §5.2 downstream. In [`DATG.Core.StationaryQuadratic`](../../../DATG/Core/StationaryQuadratic.lean) reuse `regular_qFree3_card_ge` on the induced \(Z\), `loadMatrix`, `loadMatrix_nat_mulVec_injective`, `secondMarkov_stochastic`, `secondMarkov_stationary`, `dualProb` and `stationaryQuad`. Prove the block lift, (11) and its three rational inequalities with denominators cleared. For `powerScore` and `nonEdgeEnergy` reuse `exponent_two_nonedge_sos` and `power_ge_one_lower_bound`, and for `stationaryScore` use `stationary_score_eq_one_sub_quad_add_correction` and `stationaryStepCorrection_nonneg`. Keep the rational obstruction check separate from graph realizability.

The high-value first export is step 4 with the direction labels of step 2. The independent analytic branches can proceed in parallel. The kernel replay, runtime tuning, warning checks and axiom audits are future work for the Lean authors.

## 7. Reproduction and scope of verification

Run from the repository root.

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/core/astra126_v38_strategic_frontier_and_jugular_strike/verify_astra126.py
```

The final run reported `[AST PASS]` with 7,155 AST nodes, zero floats, zero raw division and only standard-library imports, then `[RUN PASS]` with exit 0, zero warnings and zero cache directories. The verifier writes no data files.

* **Proof computation.** The three `PROOF` lines certify two link-family closures and the separate four-sort oriented closure. Their complete counts are in §2.3. The passage to all orders uses the decomposition and monotonicity proof.
* **Independent finite tests.** The small optima use direct row-set recursion, separate from the facet tables. All 32,768 labeled six-vertex tournaments yielded 107,600 maximum packings, including 1,440 with nonempty residual pairs. The code checks the anchor, unique pair, singleton and matching conclusions as well as the cost bound. This is a test of §3, with the proof given there.
* **Order test.** For the seven-vertex circulant with steps \(1,-2\), all 5,040 orders were simulated with \(K=7\). Each row has \(\lvert S\rvert=5,\lvert B\rvert=2\) and succeeds in 240 orders. The program checks the pivot inequalities, actual peels and packing charges, and tests the exterior-size arithmetic for \(2\le d\le30\). The symbolic proof covers arbitrary \(d\).
* **Bridge test.** Exact fractions check the misprinted load, corrected scores, four realized examples and the scalar inequality on the grid \(t,u\in\{1/40,\ldots,64/40\}\). The grid plays no role in the analytic proof.

**Verdict.** The sharp width-three constant is settled by finite induction. The exchange theorem identifies a class attaining the proposed global \(3/2\) bound, and the order argument gives a uniform gap at each fixed multiplicity. The next Tuza problem is to account for the inactive centers while retaining the forced matching on the active ones. On CH, test realizability by neighborhood overlap before spending search effort on a stationary matrix. No unrestricted conjecture is claimed here.
