# Honest Scorecard

| Status | Result |
|---|---|
| **PROVED [All-N]** | A Hall obstruction of excess one on five-exit rows can be repaired unless contracting a tight set leaves a single row with three pairs spanning all five exits. The theorem works successively on ordered blocks, with no bound on total excess (§2). |
| **PROVED [All-N]** | A common feedback set forces a first exit with a small in-neighborhood. This gives a higher-order analogue of the source step in Engine 71. Disjoint cycles also impose a one-vertex separator and simultaneous return-path constraints on every triangle of a maximum triple (§§1, 3). |
| **DISPROVED [Counterexample]** | At excess one the exceptional single row already prevents pruning at the least possible order, ten. Even a 3-strong, directed-\(K_{3,3}\)-free, arc-dominated mixed orientation with five lows need not have a spanning arc-dominated four-exit pruning. The 12-vertex witness packs three triangles (§2). |
| **DISPROVED [Counterexample]** | The claim that the girth-six local arborescences are impossible is false. A 342-vertex nonabelian Cayley orientation realizes it, even with no two rows sharing three targets. It packs 19 disjoint six-cycles (§4). |
| **PROVED [All-N]** | With a fixed cycle sending no arcs to some shortest cycle, minimum unselected-edge rotation gives a trichotomy. At girth six the perpetual rotation case forces one specific induced ring, \(C_{11}(1,2)\). This part uses a finite proof on orbit data, independent of host order (§5). |
| **PROVED [All-N]** | For any fixed weights one CFZ row satisfies all two-sided Hall inequalities. Arbitrary distance intervals have separate forward and backward witnesses. A multichannel symplectic dimension identity bounds the number of vertices on cycles of a normalized kernel support graph (§§6–7). |
| **PROVED [All-N]** | A coupled system of \(q-1\) equations has exactly the desired \(q\)-shell dimension excess. Generic surjectivity follows at an arc-minimal shell failure. The resulting sufficient criterion identifies the remaining simultaneous algebraic requirements (§8). |
| **DISPROVED [Counterexample]** | A common shell witness fails by an unbounded factor. The quadratic load can be positive even on a tight cycle. A fixed ordering of the relations fails by one integer unit on every row. Left and right trace ranks can have different generic maxima, 16 and 14. Even on every tight cyclic interval template, generic surjectivity can coexist with impossibility of the first restricted normalization (§§6–8). |
| **OPEN [Exact Obstruction]** | Unrestricted mixed packing, degree-four In-Cycle including the triangle-free case, BT at four including the \((3,3,1)\) and girth-six cases, and CH at three and general \(q\). The residual alternatives are given where the proofs stop. |

# Directed Arithmetic Tensor Geometry · Astra 150

These are mathematical proofs and an [exact Python replay](verify_astra150.py). The proposed extensions have no Lean verification claim. I use the [v6.1 catalog](../../../DATG/CATALOG.md) and actual theorem statements. The old classification dependencies of [Round 6](../../targets/bt/astra142_bt_k4_siege_round6/report.md) and [Round 7](../../targets/bt/neon144_bt_k4_siege_round7/report.md) needed here have been discharged. I never assume the general intercyclic feedback-number bound three.

## 1. What the source argument really gives

Digraphs are finite and loopless. An orientation excludes digons. Write \(I,O\) for open in- and out-neighborhoods, extended to sets by union, \(U(Q)=\{x:Q\subseteq O(x)\}\), and \(\nu\) for the largest number of vertex-disjoint directed cycles. A feedback set meets every cycle. A dominated arc \(e=u\to v\) has a nonempty parent set \(P_e=I(u)\cap I(v)\). In an arc-dominated graph with positive outdegrees every vertex has an entrance, and each entrance has a predecessor within the same in-neighborhood. We write \(C_v\) for a shortest cycle there. A shortest cycle in an induced subgraph has no chord.

**First exit theorem.** Suppose \(D\) has minimum indegree at least \(d\), no directed \(K_{d,t+1}\), and positive outdegrees. Suppose a feedback set \(X\) sends completely to a set \(W\) of \(t\) vertices. Assume an orientation and \(t,d\ge1\). Then

* \(X=\bigcap_{w\in W}I(w)\), and all sources of \(D-X\) lie in \(W\).
* There is an \(a\in O(W)-W\) with \(I(a)\subseteq X\cup W\), \(1\le |I(a)\cap W|\), and \(d\le d^-(a)\le d-1+t\). If the girth is at least \(d\), then \(I(a)\) is acyclic.

**Proof.** A vertex outside \(X\cup W\) receives at most \(d-1\) arcs from \(X\), so it has a predecessor outside \(X\). Following predecessors in the complementary DAG gives a path from \(W\). It therefore cannot send to every member of \(W\), and no member of \(W\) can do so either. Looplessness puts \(W\) in the complementary DAG. A sink of \(W\) has an exit outside \(W\), necessarily outside \(X\). Take the first outside vertex in a topological order of the complement. This gives the estimates. No arc goes from \(W\) to \(X\), and fewer than \(d\) vertices of \(X\) enter \(a\). This proves acyclicity. \(\square\)

For \(d=2,t=1\), take \(X=C_w\) in the directed-\(K_{2,2}\)-free intercyclic setting of Engine 71, with minimum indegree at least two. The result gives the exact cycle, the unique source and the two entrances. The [Engine 71 proof](../../../DATG/Core/IntercyclicClassification.lean) then uses the fact that a two-exit row entering another such row has its other exit forced to be the cycle successor, followed by low/high acyclicity and contractions. That last step needs the **single** other exit.

For \(d=3,t=2\), in any 3-strong orientation without three cycles, a common feedback set gives an exit of indegree three or four with acyclic in-neighborhood. Indeed three disjoint paths back across a directed \(K_{3,3}\) would close separately by [Engine 69](../../../DATG/Core/InCyclePacking.lean). Hence under degree-four In-Cycle and minimum outdegree four this exit is high. Under arc domination **deleting the common in-neighborhood of any two distinct vertices always leaves a cycle** in a putative failure, since Engine 69 supplies 3-strong connectivity. Equivalently, the existence of such a common feedback set forces three cycles. The missing hypothesis for a single low is now explicit. Two-fold common targets are allowed by the biclique exclusion, and deleting a single in-cycle need only leave an intercyclic graph. This proof does not infer 3-strong connectivity for unrestricted In-Cycle.

## 2. Hall failure, endpoint sharing and deleting a request

The inputs from [Engine 70](../../../DATG/Core/FourRegArcDom.lean) and [Engine 71](../../../DATG/Core/IntercyclicClassification.lean) are the four-out-regular arc-dominated three-cycle theorem and the degree-two In-Cycle theorem. Write \(F=\{x:d^+(x)>4\}\). A request is an arc with \(P_e\subseteq F\). Let \(E(S)=\{e:P_e\subseteq S\}\) for \(S\subseteq F\). A row serving an arc retains its two endpoints. There are two distinct savings. Three requests can use only four endpoints, and a deleted arc requires no parent.

### 2.1 An abstract assignment lemma

Take \(m\ge2\) servers with five-element target sets, and \(2m+1\) distinct unordered target pairs. Each pair has a nonempty set of eligible servers containing both endpoints in their target sets. Eligibility need not include every such server. For every nonempty proper server set \(Y\), suppose at most \(2|Y|-1\) requests have all eligible servers in \(Y\). Then either all requests can be served using at most four targets per server, or **each server sees exactly the three edges of a triangle and one disjoint pair, the latter eligible only there**.

**Proof.** Fix a server \(x\). It sees at least four requests by applying the bound to its complement. Give it three slots and the others two each. Any two distinct incident requests can be prescribed at \(x\). After reserving them, each proper subset containing \(x\) has remaining capacity \(2|Y|-1\), and the whole set has the correct total. Hall applies, as any coalition of requests lies among those confined to its union of eligible servers.

Suppose no four-target solution exists. Choose two incident pairs sharing an endpoint, possible among four pairs on five points. A matching prescribing these two must assign the complementary pair \(c\) as the third, since otherwise the three fit. In fact every matching with the stated slot counts assigns \(c\) to \(x\). Compare the first matching with one moving \(c\). Direct each changed request from its old to its new server. The balanced multigraph decomposes into simple directed cycles by following and removing cycles. Switching just the cycle containing \(c\) preserves the two prescribed assignments and replaces \(c\), impossible. If another server were eligible for \(c\), prescribing it there would cost one slot, covered by strict slack on proper sets and the removal of one request globally. Thus \(c\) is private.

For any two other incident pairs, their union with \(c\) must span all five targets. On the three points off \(c\), each of these pairs must therefore omit a nonempty set disjoint from the omissions of every other pair. There are at least three such pairs. Their omissions are exactly the three singletons. This proves the description. \(\square\)

### 2.2 Repair theorem for orientations

**Theorem.** In a nonempty arc-dominated orientation of minimum outdegree at least four, partition the high rows into ordered blocks. Charge each request to the **last** block meeting its parent set. Within that block retain as eligible all parents there. For a block \(S\), let \(h(Y)\) count charged requests whose remaining eligible set lies in \(Y\subseteq S\). Allow either of these two kinds of block.

* \(h(Y)\le2|Y|\) throughout. There is no upper bound on the degrees in this block.
* Every row has five exits, \(h(S)=2|S|+1\), and \(h(Y)\le2|Y|\) for proper subsets. Choose a maximal proper tight set \(T\), meaning \(h(T)=2|T|\). The empty set is allowed. Require that \(B=S-T\) have at least two rows, or that the three requests left after removing those confined to \(T\) span at most four endpoints.

Then \(\nu\ge3\).

**Proof.** Process the blocks in order, keeping exactly four targets at each processed row. Ensure that every charged arc either has both endpoints retained by a parent or is itself deleted at its already processed tail. A block of the first kind is immediate by Hall. In the second kind match the \(2|T|\) confined requests in \(T\) the same way, fill to four and fix these choices. For all other requests of the block, restrict eligibility to \(B\). The new count on \(Y\subseteq B\) is
\[
 h(T\cup Y)-h(T).
\]
This gives \(2|B|+1\) in total and strict slack on every nonempty proper subset by maximality. A singleton is settled by the endpoint hypothesis.

Write \(m=|B|\ge2\). Apply §2.1, ignoring orientations since no opposite pair occurs. If the assignments fit, retain their endpoints and fill to four. Otherwise each row has a triangle of requests and a disjoint private pair. A designated private pair belongs to no other row's triangle in \(B\) and is disjoint from its own. Removing these \(m\) distinct pairs leaves a set \(G\) of \(m+1\) requests. For every nonempty proper \(Y\subset B\), at most \(|Y|-1\) of them are confined to \(Y\), after subtracting its private pairs. In particular **any one** request in \(G\) can be dropped and the rest assigned one per row by Hall.

If some triangle is cyclic, no low sees two of its vertices, since every edge is a request. Delete the cycle in the original graph. The remainder is nonempty and has minimum outdegree at least two. Every row now of degree two originally had degree five and hit the whole triangle. It receives nothing from the triangle, so its original in-cycle survives. Engine 71 supplies two cycles in the remainder.

Otherwise take a transitive triangle at \(x\in B\), say \(a\to b,a\to c,b\to c\). Its top \(a\) is a parent of \(b\to c\). By the charging rule \(a\) is either already processed or in \(B\).

* If already processed, either \(a\) kept both \(b,c\) and covers the base, or it deleted at least one of the other two requests. Drop the corresponding request from \(G\).
* If \(a\in B\), the base also has parent \(x\ne a\), so it belongs to the triangle at \(a\). **Erase** \(e=a\to b\) and prescribe at \(a\) the edge \(t\) opposite \(b\) in its own triangle. These are distinct since no target of \(a\) is \(a\). Assign \(G-\{e,t\}\) one per remaining row. Requests now confined to \(Y\) were confined to \(Y\cup\{a\}\), giving at most \(|Y|\) for proper \(Y\) in the remaining rows, including the empty set. For the whole set use the total \(m-1\). The private pair and \(t\) at \(a\) exclude \(b\), as required.

In either case each row of \(B\) keeps its private pair and the assigned edge. This maintains the stated condition. At the end keep all lows. Each surviving arc has either an unchanged low parent or a retained parent. Engine 70 finishes. \(\square\)

**Consequence for mixed degrees.** If \(\max_{S\subseteq F}(|E(S)|-2|S|)=1\), take any inclusion-minimal violating \(S\) first. The complementary block satisfies the first rule, by subtracting \(|E(S)|\) from the bound for \(S\cup Y\). Thus in a packing failure **every** such \(S\) and every maximal proper tight \(T\) leave one row with three pairs covering all five points. Their undirected graph is a two-edge path and a disjoint edge, by the degree sum six and absence of isolated vertices. Moreover, in every two-slot realization of \(T\) filled to four, all three requests must remain uncovered by \(T\) and undeleted there. Otherwise the remaining two fit. This includes \(S\) itself a singleton. For larger excess the ordered theorem can be applied repeatedly whenever the next minimal violating block has unit excess and passes the same test.

For a nonvacuous strict block, the eleven row masks, with bit \(j\) denoting target \(j\), are
`1580,1585,282,354,169,960,519,1097,1170,1292,116`. Highs 0 and 1 privately serve \(9\to3\) and \(4\to0\) respectively. Both can serve the three edges of \(5\to9\to10\to5\). Thus the old Hall test fails. Deleting \(0\to2,1\to5\) works. The verifier checks all 25 trims and finds three valid ones.

### 2.3 Exact obstruction to unrestricted pruning

For a seed deletion set iterate
\[
 L\mapsto L\cup\{(u,v):\forall p\in P_{uv},\ (p,u)\in L\text{ or }(p,v)\in L\}.
\]
This increasing operator stops, and induction puts every iterate in every closed superset of the seed. Closed sets are exactly deletions leaving all surviving arcs dominated. A four-exit pruning exists precisely when a closed set uses exactly \(d^+(x)-4\) deletions per row. In a subgraph minimal under single deletions preserving domination and the degree floor, every high row's targets are covered by its private requests. Otherwise deleting an uncovered exit is safe. In particular every remaining high alone violates the two-slot bound. In a mixed failure its private graph on five targets is triangle-free even as an undirected graph. A cyclic triangle closes by §2.2, and a transitive one supplies an additional parent for its base edge.

**Sharp singleton.** Take the ten row masks
\(\texttt{110,156,432,596,225,450,900,777,523,23}\).
The only high is 0. Its private requests \(2\to5,5\to1,3\to6\) cover all five targets. They all survive every four-exit trim because their tails are low. The graph is 3-strong and directed-\(K_{3,3}\)-free. Its triangles \((0,1,4),(2,8,9),(3,6,7)\) are disjoint. The example is order-minimal, since \(4n+1\le\binom n2\) forces \(n\ge10\). Thus even at unit excess the exception in §2.2 is real for pruning. It does not contradict the packing conclusion.

**Propagation across rows.** On \(\mathbb Z_{12}\) take steps \(2,3,4,5,11\), dropping step 2 at \(0,1,2,6,7\). The verifier checks all cuts of size below three, all row triples and every parent set. The unique parent 3 of \(2\to5,6,7\) forces row 3 to retain \(2,5,6,7\). It loses 8. This kills \(5\to8\), then \(4\to8\) and \(8\to10\), both private to 5. All three parents \(3,4,5\) of \(8\to7\) now miss 8. Row 8 cannot afford two losses. All \(5^7\) trims fail, yet \((0,11,1),(2,5,9),(3,6,10)\) are disjoint triangles. This is why an unrestricted proof needs an additional packing argument.

## 3. Directed returns through a feedback complement

Let \(X\) be a disjoint union of \(k\) cycles in a graph with \(\nu=k\), and \(R=V-X\). Fix one cycle \(T\). For **every** \(Q\subseteq T\) with at least two points, all paths starting in \(Q\), thereafter in \(R\), and ending in \(U(Q)\cap R\) have a common vertex if any such path exists. Indeed, two disjoint paths close independently, leaving the other \(k-1\) cycles. In the digraph with just the permitted transitions, directed vertex Menger with endpoints chargeable gives a separator of size at most one. This is the directed theorem from [CyclePacking](../../../DATG/Core/CyclePacking.lean). Undirected Mader paths would lose the return orientation.

There is a complementary test with different terminal sets. For each root \(p\in T\) and integer \(b\ge2\), work backwards in the DAG \(R\). Mark \(v\) for \(p\) if \(v\to p\) or at least \(b\) of its successors in \(R\) have the mark. Write \(L_p\) for the marked exits of \(p\) in \(R\). **No \(b\) different roots have distinct representatives in their lists.** Otherwise put tokens at the representatives. Freeze each token when it can return to its own root. Repeatedly advance the earliest unfinished token to an unoccupied marked successor. At most \(b-1\) current positions are forbidden. All vacated positions precede the moving position or are that position, by induction. The topological ranks strictly increase, so disjoint paths result. This extends the two-rule argument of [Engine 68](../../../DATG/Core/DirectedOriginSeparation.lean). In particular at \(b=2\) either only one list is nonempty or all nonempty lists are the same singleton.

**Application to the remaining triples.** Use the [unconditional exchange reduction](../../../DATG/Targets/BT/K4TriangleExchange.lean). In a \(\mathrm{MinCEK4}\) graph, for a triple with only \((3,3,1)\) sinks, choose gates \(b_i\in T_i\cup R\) as above for the full \(T_i\), using no gate for an empty path family. Each sink \(s\) with exactly one exit into \(T_i\) sends to every point of the other two triangles. After removing the gates, no surviving root of either of those two triangles can reach \(s\) through \(R\). More generally each remaining \(v\in R\) reaching surviving sinks of **two different types** has no incoming root left and no path from a surviving root through the remaining DAG. Its entire original in-cycle must meet a gate, since that cycle meets \(X\) and each of its vertices sends to \(v\). In fact every original root entering \(v\) is itself a gate.

**Separation of sink types.** Write \(Q\) for the set of chosen gates and \(M\) for the set of remaining DAG vertices reaching at least two types of surviving sink in \(R-Q\). Either \(M\) is empty or all of the following hold.

1. The three gates are distinct and form a directed triangle. Every gate sends to all of \(M\). No vertex of \(M\) lies on a triangle.
2. Every exit from \(M\) outside \(M\) has head in \(B=V-(M\cup Q)\) with no arc to \(Q\).
3. The graph on \(B\) is a degree-four In-Cycle counterexample with minimum outdegree at least four.

Indeed \(M\) is predecessor-closed in \(R-Q\), and the preceding return argument forbids entrances from \(X-Q\). Thus \(B\) is nonempty (it contains surviving roots) and has no arcs to \(M\). If \(M\ne\varnothing\), 3-strong connectivity forces three gates. Apply the [three-cut theorem](../../../DATG/Targets/BT/K4InCycleStructure.lean) and its [complete-entrance extension](../../../DATG/Targets/BT/K4TriangleExchange.lean) to the cut \(M,Q,B\). This gives precisely 1–3. In particular when the gates overlap, or can be chosen not to form a triangle, the sets of surviving ancestors of different sink types in the remaining DAG are disjoint. This reduces the case of mixed ancestors to a specific smaller target. The argument still permits a single sink type or disjoint sets of ancestors. It need not supply two different initial marks.

Fractional packing by itself cannot replace this routing. On the bidirected five-clique the ten digons at weight \(1/4\) saturate every vertex and the constant vertex price \(1/2\) is feasible, giving exactly \(5/2\), the [Ai–Yi floor](../../../DATG/Core/CyclePacking.lean) at four exits. The integral packing is two. Ordinary in-neighborhoods are cyclic and pure ones empty. Even in the oriented category the [30-vertex example](../../../DATG/Targets/BT/K4FourExceptions.lean) has fractional optimum \(5/2\). Base \(i\) sends to its five private chain vertices, which send to all other bases and to their next chain point if present. Every cycle needs two bases, so price the bases at \(1/2\). For each pair of bases take the four-cycle through their first private points with weight \(1/4\). The last points of the five chains have acyclic in-neighborhoods, precisely the missing hypothesis.

## 4. A finite model of all the girth-six trees

Assume girth \(g\ge3\), outdegree \(g+1\), arc domination and acyclic open out-neighborhoods. Each row omits at least one membership \(x\in C_y\), since a source of \(O(x)\) cannot be such a \(y\). Summing gives
\[
 gn\le\sum_y |C_y|\le gn .
\]
Thus every \(C_y\) has length \(g\), and the unique unselected exit \(f(x)\) is the unique source. An unselected arc has no two-step bypass. Every vertex of \(I(y)-C_y\) has no exit in \(I(y)\), so \(C_y\) is its only cycle and every selected arc \(x\to y\) has unique common predecessor \(x^-_{C_y}\). For \(y\ne f(z)\) in \(O(z)\), its unique selected predecessor in that row is the successor of \(z\) on \(C_y\). The selected internal arcs form a rooted tree. This is the counting argument of [K4TriangleFreeMiracle](../../../DATG/Targets/BT/K4TriangleFreeMiracle.lean) at arbitrary \(g\).

**Cayley criterion.** For right steps \(S\) in a group, the products \(s_i s_j=s_k\) list exactly the edges \(i\to k\) on the exits of the identity and \(k\to j\) on its entrances labeled by inverses. Every right factor occurring is equivalent to domination of every arc, since \(s_i^{-1}\) then reaches both the identity and \(s_j\). Left translations propagate the tests. In an abelian group the two local graphs are reversals under inversion, which precludes the configuration. If a homomorphism separates the steps indexing an in-cycle, translates of that cycle by its kernel are pairwise disjoint. Equality of two translated vertices first forces equal step labels in the quotient, then equal translating elements.

**Model.** Use \((u,i)(v,j)=(u+11^iv\bmod19,i+j\bmod18)\) on \(\mathbb Z_{19}\rtimes\mathbb Z_{18}\). This is a group since \(11^3\equiv1\bmod19\). In order, take
\[
 (17,13),(2,6),(1,3),(2,8),(0,2),(0,1),(14,7).
\]
The full product table within the set, as triples \((i,j,k)\), is
\[
 (1,4,3),(1,7,5),(2,1,6),(2,5,4),(3,3,2),(6,6,5),(6,7,4),(7,2,1).
\]
The exit order \(7,1,3,2,6,5,4\) is topological. The entrance graph has the cycle \(1,2,3,4,5,6\) and extra arcs \(5\to7,4\to7\). The successive exact product sets \(S^j\), obtained by right multiplying from the identity, have sizes \(7,37,123,245,326,342\), with first identity return at six. Thus the orientation is strong of girth six. The unselected step is 7. Projection onto the second coordinate gives 19 disjoint cycles. Direct intersection of the identity row with every other row gives maximum two, which suffices by translation. The verifier also checks all 342 trees individually. This settles local realizability. The packing restriction remains essential.

## 5. Moving the unselected edge

### 5.1 A rotation theorem

More generally, let an arc-dominated orientation of girth \(g\ge4\) have a specified induced cycle \(C_y\subseteq I(y)\) at each vertex. Declare \(x\to y\) selected when \(x\in C_y\). Assume exactly one unselected exit \(f(x)\) per vertex and no two-step bypass of that exit. Suppose \(\nu\le3\). Fix a cycle \(A\) and suppose some \(g\)-cycle \(B\) receives no arc from \(A\). Such a \(B\) automatically avoids \(A\). Minimize the number \(m\) of unselected edges among these \(B\). Then at least one of the following holds.

1. \(m=0\).
2. On some minimizer there is an unselected \(x\to w\) and a path \(A\to C_w\to w\) of length two.
3. \(m=1\), and there is a periodic sequence \(b_i\), indexed by the integers, with \(b_i\to b_{i-1}\) selected and \(f(b_i)=b_{i+g-1}\). Every consecutive \(g\)-window is a minimizing cycle. Both its vertices and the cycles \(C_{b_i}\) receive no arcs from \(A\).

**Proof.** For an induced cycle \(K\), \(E(K)=I(K)-K\) contains a cycle. Dominate a cycle edge to see nonemptiness. If \(u\in E(K)\) sends to \(k\) and has no predecessor there, domination forces \(k^-\to u\), then \(k^{--}\to u\) and so on, contradicting orientation. This is the external predecessor argument in Engine 69.

Suppose \(m>0\) and alternative 2 fails. Write \(z,x,w\) consecutively on a minimizer with \(f(x)=w\). The cycle \(C_w\) misses \(A\) and \(B\), since only \(x\) on \(B\) enters \(w\). Unless \(B\to C_w\) somewhere, the external predecessor cycle of \(C_w\) is a fourth. A path of length two into \(w\) from \(B\) can start only at \(x\) or \(z\) by girth, and \(x\) has no bypass. Thus \(z\to q\to w\) with \(q\in C_w\). Replace \(x\) by \(q\). The cycle remains admissible. Since \(q\to w\) is selected, minimality forces \(z\to x\) selected and \(q=f(z)\). The unselected edge has moved one position backwards. Two or more such edges would allow moving one until its predecessor was unselected, contradicting the same rule.

With just one, iterate the deterministic replacement on cyclically ordered windows with the marked edge. Finiteness gives a periodic part. If \(b_i\) is the successive removed tail, its predecessor \(b_{i+1}\) enters it by a selected arc. The inserted \(f(b_{i+1})\) becomes the removed tail \(g\) operations after \(b_i\), giving the stated indexing. Every \(b_i\) occurs as an unselected head, so failure of alternative 2 gives the final assertion. \(\square\)

For example a pair as in the hypothesis occurs in §4's setting if some \(z\to A\) is missed by the first two forward layers of \(A\), taking \(B=C_z\) when \(z\notin A\). This argument requires no choice of a globally minimum counterexample.

### 5.2 Exact classification of the periodic alternative at six

**Theorem (finite certificate on orbit data).** Under the hypotheses of §4 with \(g=6\), strong connectivity and \(\nu\le3\), alternative 3 above, in the absence of 1 and 2, forces the induced graph on \(W=\{b_i\}\) to be \(\mathbb Z_{11}\) with steps \(1,2\), where \(f\) is step 1.

Here is the full reduction and the enumeration specification for `rotation()`. No bound on the order of the ambient graph enters the certificate.

The map \(f\) permutes \(W\), since it acts as index shift five on a periodic list. There are at most two orbits, as three orbits and \(A\) would pack four. The edges forced by the windows are invariant under simultaneous application of \(f\), even if the sequence repeats vertices. Call this graph the skeleton. Reject a closed walk of length at most five or a selected closed walk of length six, the latter being a shortest cycle contradicting \(m=1\). Reject three disjoint cycles in \(W\), two skeleton parents of a selected edge, or a bypass of an unselected edge.

**A source test.** When \(W\) has two disjoint cycles, \(E(W)=I(W)-W\) is acyclic, since it misses \(A\) and a cycle there would give four. It is nonempty by strong connectivity. Take a source \(u\) there with \(u\to w\in W\). A common predecessor belongs to \(W\). For every \(p\in W\cap I(u)\), a common predecessor of \(p,u\) again belongs to \(W\), since otherwise it precedes \(u\) in \(E(W)\). Hence \(W\cap I(u)\) contains the unique cycle \(C_u\) of §4. It avoids the closed forward three-ball of \(w\) by girth. To check impossibility on a skeleton, allow every extra edge \(x\to y\) separately unless \(y\) reaches \(x\) in at most four skeleton steps or the edge with one skeleton edge bypasses an \(f\)-edge. Search this superset for a simple six-cycle outside the skeleton ball. One representative \(w\) per orbit suffices by symmetry of the tests.

**One orbit.** In coordinates \(f=+1\bmod n\), the five selected steps of a window have sum \(-1\bmod n\). Every translate and permutation of those five steps followed by 1 gives a cycle, by translation of the forced edges and girth. A six-set meets at most \(1+6\cdot5=31\) of its translates, counted by translating element. Thus \(n\le62\), or a greedy choice gives three. Enumerate the first four steps in nondecreasing order from \(2,\ldots,n-1\), infer the fifth and require it to be at least the fourth. For the set \(S\) of steps including 1, test returns by iterated modular addition, forbid \(1\in S+S\), and require \(|(S+s)\cap S|\le1\) for selected \(s\). Reject three disjoint translated windows, including permutations. The complete survivors before the source test are
\[
 (11,2^5),\ (12,7^5),\ (16,3^5),\ (17,10^5),\ (19,2\,4^4)
\]
where powers indicate repetitions. All except the first have two disjoint six-cycles and fail the source test. At 11, steps 1 and 2 reach every residue from 1 to 8 within four steps. Any additional step from 3 to 10 would close a short cycle.

**Two orbits.** Write their sizes \(m_X=ah,m_Y=bh\) with \(h\) their gcd. An edge crossing from one to the other gives all pairs with that offset modulo \(h\), by simultaneous translation and the elementary two-modulus congruence criterion. Both directions occur. Thus \(a,b\le6\) by the seven exits including the internal step 1. One crossing each way and at most \(h-1\) unit steps can close a walk, so \(h\ge5\). Each orbit has at most one internal selected step, since otherwise minimum outdegree three there supplies two cycles by Engine 69, in addition to the other orbit and \(A\).

For each orbit of size \(n\) carrying an internal selected step \(s\), discard \(\gcd(s,n)>1\) (two step cycles), a return within five, or \(6s=0\bmod n\). For each \(1\le k<n\), put \(u=ks\bmod n\). When \(k+n-u\le n/2\), the walk with \(k\) steps \(s\) and \(n-u\) unit steps is closed. Discard if its vertices admit a disjoint translate. All these tests are necessary even if the walk is nonsimple.

Up to rotation and exchange there are three five-letter orbit words. Traverse the five selected steps forward and put the unit step on the indicated \(Y\)-run, possible by choosing the window start. Normalize the first crossing \(X\to Y\) to offset zero by translating coordinates. Write \(c,d\) for internal selected steps modulo \(h\) on \(X,Y\), when present. The two position lists below can be translated independently for computing differences.

| Word | \(X\to Y\) offsets | \(Y\to X\) offsets | Positions in \(X\) | Positions in \(Y\) |
|---|---|---|---|---|
| XXXXY | \(0\) | \(-1-3c\) | \(0,c,2c,3c\) | \(0,1\) |
| XXXYY | \(0\) | \(-1-2c-d\) | \(0,c,2c\) | \(0,d,d+1\) |
| XXYXY | \(0,e\) | \(b',-1-c-b'-e\) | \(0,c,c+b'\) | \(0,b'+e,b'+e+1\) |

Take the union of within-list differences modulo \(h\). Its size is at most \(1+4\cdot3+2\cdot1=15\), so \(h\le30\) by the same greedy translation argument. Enumerate all listed residues, using \(b',e\) freely in the last row. Reject three disjoint residue translates. For mixed short returns, reserve one crossing in each direction, then add any internal steps and any further paired crossings up to the length limit. A zero sum lifts, since the internal steps can be grouped by orbit and the last crossing has arbitrary lift within the required residue. Do this with unit steps through length five and without them through length six. Three disjoint mixed six-cycles in the residue graph also lift, since each uses a crossing and disjoint residues stay disjoint. Finally enumerate all coprime multipliers and surviving internal steps with those residues. Check row capacities, selected parent counts and disjoint six-cycles directly. Simple cycles are listed by extending only unused vertices larger than the start and testing the closing edge at length six. The three records remaining are

| Sizes | Internal selected steps | Cross offsets \(X\to Y, Y\to X\) |
|---|---|---|
| \(11,11\) | \(2,\varnothing\) | \((0),(4)\) |
| \(11,11\) | \(2,\varnothing\) | \((0,0),(4,4)\) |
| \(13,13\) | \(2,7\) | \((0),(1)\) |

The last has a two-crossing bypass of step 1. The first two give the same skeleton and fail the source test on both orbits. This completes the finite argument. \(\square\)

**What remains.** The 11-ring has no two disjoint cycles by girth. Its \(C_i\) meets the ring exactly at \(i-2\). For nonconsecutive \(i,j\) modulo 11, \(C_i,C_j\) must meet, since deleting \(i-2,j-2\) leaves a cycle by walking in order and skipping the two holes. Otherwise those three cycles and \(A\) pack four. In particular \(C_i\cap C_{i-2}\) consists of exactly the unique common predecessor of \(i-2\to i\). It lies outside the ring.

There must also be a cycle in \(E(W)\). Strong connectivity makes this set nonempty, and the source argument above would otherwise put a six-cycle on the four vertices outside the closed forward three-ball of some \(w\) in the ring. Every cycle \(K\) disjoint from \(A\cup W\), including that external cycle, meets **every** \(C_i\). Otherwise \(K,A,C_i\) and a cycle walking around the ring past the single hole \(i-2\) are disjoint. In particular \(K\) sends to every point of \(W\), and the five points \(C_i-W\) are a feedback set of the exterior \(D-(A\cup W)\) for each \(i\). These are necessary conditions, with no assertion of an ambient realization. The rotation theorem also leaves cases 1 and 2 and the possibility of no admissible pair.

## 6. What the two-relation theorem gives at arbitrary distances

Use [Engine 61](../../../DATG/Core/SymplecticTwoRelation.lean), in the exact [Engine 58 interface](../../../DATG/Core/WeightedRectangles.lean). On a nonempty finite set let \(A,B\) be reflexive, with \(A(i,j)\land B(j,i)\Rightarrow i=j\). For nonnegative real weights the CFZ theorem gives some row with
\[
 w(A_i)+w(B_i)\le w((AB\cup BA)_i)+w_i .
\]
Here products are Boolean, traversed from left to right. Write \(R[X]=\bigcup_{x\in X}R_x\).

**Simultaneous Hall theorem.** There is one \(i\) such that for *every* \(X\subseteq A_i-\{i\},Y\subseteq B_i-\{i\}\),
\[
 w(X)+w(Y)\le w(B[X]\cup A[Y]).
\]
Otherwise choose a violating pair independently for each row and retain exactly those off-diagonal entries on the two sides. Compatibility survives. The new product union off \(i\) is contained in the original \(B[X]\cup A[Y]\), by reflexivity even when the first step is stationary. This contradicts CFZ on the pruned relations. For integer weights this is exactly a matching of two labeled sets of demands with \(w_x\) copies each into endpoint capacities \(w_j\). Testing full groups of identical copies suffices. It is also the coordinate-vector case of Rado. For real masses, a transportation flow gives the same splitting by the cut condition, or take limits of rational solutions using the finitely many possible witness rows and bounded flows.

Let \(L_j^\pm(i)\) denote exact directed distance layers and \(D_t^\pm(i)\) their union for \(1\le j\le t\). Put \(B_t^\pm=\Delta\cup D_t^\pm\). If the directed girth exceeds \(a+b\) for \(a,b\ge1\), then
\[
 \exists i\quad w(D_{a+b}^+(i)-D_b^+(i))\ \ge\ w(D_a^+(i)),
 \qquad
 \exists j\quad w(D_{a+b}^+(j)-D_b^+(j))\ \ge\ w(D_a^-(j)).
\]
The first follows with \(A=B_a^+, B=B_b^+\). A reverse pair would close a short walk and the product is \(B_{a+b}^+\). For the second take \(A=B_a^-\), \(B_i=V-D_{a+b}^+(i)\). These are compatible. Both products avoid \(D_b^+(i)\). Indeed in \(AB\) concatenate the reversed entrance path with the alleged short forward path. In \(BA\) follow the alleged forward path and then the path to the intermediate vertex. In either case a positive walk of length at most \(a+b\) contradicts \(B\), including when it would return to its start. Subtraction proves the claim. Both applications retain the full Hall conclusion within the respective row. These are interval estimates with distinct quantifiers.

### 6.1 Two sharp failures of stronger quantifiers

**No positive factor for a common witness.** Fix \(q\ge3\), \(t=q-1\), \(m\ge3\). There are hubs \(H_i\) and private lanes \(L_{i,1},\ldots,L_{i,t-1}\) running forward to \(H_i\). A hub enters the first point of every other lane. The girth is \(2t\). Give the first points mass one and all others \(M=(m-1)^2\). At \(H_i\) the first mass is \(m-1\) and at distance \(q\) only its own first point is new. At \(L_{i,s}\) the first mass is \(M\), and at distance \(t-s+1\) there are just the \(m-1\) first points of other lanes. Thus
\[
 \max_v\min_{2\le j\le q}\frac{w(L_j^+(v))}{w(L_1^+(v))}=\frac1{m-1}.
\]
For equality use the hub, whose intervening layers each weigh \((m-1)M\). Independent twins convert the integer weights into unweighted examples through radius \(q\), since a return to the original fiber would be too short.

At \(q=3\) the six-vertex weighted obstruction is order-minimal. In a sink strong component of size at most five, a singleton works trivially. Otherwise take \(v\) of minimum weighted outdegree there. A predecessor lies outside \(\{v\}\cup D_2^+(v)\), so \(D_2^+(v)\) has at most three vertices and is acyclic. Sinks of the first layer and of \(D_2^+(v)\) send all exits to the next layer in each case, giving both inequalities. This argument works at every \(q\) whenever the punctured \((q-1)\)-ball at such a minimum is acyclic.

**Fixed product order fails even with high girth.** On the directed \((q+1)\)-cycle add all loops to each of \(q\) relations. Give edge \(i\to i+1\) colors \(i+1,i+2\) for \(0\le i\le q-2\), edge \(q-1\to q\) colors \(q-1,q\), and \(q\to0\) colors \(1,2\). Use \(w_0=2^q-1,\ w_i=2^{q-i}\) for \(1\le i\le q\). Traversing the colors in increasing order, from \(i<q\) one reaches just \(i+1,\ldots,q\) off the diagonal. Crossing both last edges in order is impossible. From \(q\) all other points are reached. In every row the product mass off the diagonal is exactly \(2w_{i+1\bmod(q+1)}-1\), one less than the sum of off-diagonal row demands. This is the minimum positive integral deficit and minimum possible order since smaller graphs have a sink. Relabeling defeats any prescribed order. The union over all orders is a different problem. With only pairwise compatibility even that union fails on three identical reflexive directed triangles with unit weights, by demand three versus capacity two. Their union is not triangle-free.

## 7. A multichannel symplectic theorem

The following linear algebra separates the trace argument from the graph realizability question. Work over a field \(F\), let \(M=M_n(F)\), \(V=M^{2r}\), and set
\[
 [x,y]=\sum_{j=1}^r(x_{2j-1}y_{2j}-x_{2j}y_{2j-1}),\qquad
 \omega(x,y)=\operatorname{tr}[x,y].
\]
Only the traced form is asserted alternating. Cyclicity of trace proves alternation and matrix units give nondegeneracy. For a subspace \(U\) write \(\rho(U)\) for the rank of the restricted alternating form. For \(1\le a\le s\) let \(Z_a\subseteq M\) be subspaces, \(R_a=Z_a^\perp\) with respect to \(\operatorname{tr}(UV)\). Let \(X\subseteq V\) be isotropic. Suppose
\[
 [P^a,E^b]=0,\qquad [P^a,X]\subseteq Z_a,\qquad [X,E^a]\subseteq Z_a .
\]
On \(\bigoplus R_a\) define \(L(U)=\sum U_aP^a\), \(T(U)=\sum E^aU_a\) componentwise. On \(X\) define \(\Phi(x)=([x,E^a])_a\) into \(\bigoplus Z_a\). Put \(K=\ker\Phi\), \(H=X\cap\operatorname{im}L\), and \(W=X+\operatorname{im}L\).

**Exact dimension identity.** \(H\subseteq K\), and
\[
 \dim(K/H)=(r-s)n^2+\dim\ker L+\operatorname{codim}\operatorname{im}\Phi
       +\tfrac12\{\rho(\operatorname{im}L)-\rho(W^\perp)\}.                 \tag{7.1}
\]
Replacing \(\rho(W^\perp)\) by \(\rho(\operatorname{im}T)\) gives an upper bound.

**Proof.** Cross vanishing gives \(H\subseteq K\). Taking traces in the other inclusions gives \(X\subseteq\operatorname{rad}W\) and \(\operatorname{im}T\subseteq W^\perp\). For example \(\omega(L(U),T(V))=\sum_{a,b}\operatorname{tr}(U_a[P^a,E^b]V_b)=0\). Hence \(\rho(W)=\rho(\operatorname{im}L)\). The two spaces \(W,W^\perp\) have common radical \(W\cap W^\perp\) and dimensions summing to \(2rn^2\), so their rank difference is \(2(\dim W-rn^2)\). Substitute
\[
 \dim W=\dim X+sn^2-\sum_a\dim Z_a-\dim\ker L-\dim H
\]
and use rank-nullity for \(\Phi\). Rank cannot increase under restriction. This proves both claims. For \(s\le r\) the first term alone is attained by \(Z_a=0\), \(P^a=E^a\) the identity in odd channel \(a\) only, and \(X\) arbitrary odd matrices in the remaining channels. \(\square\)

### 7.1 A bound on all vertices in cycles of the normalized support

Let \(F\) be infinite, \(s=r\), each \(Z_a\) a coordinate pattern space, and \(X\) closed under projection to any single matrix row simultaneously in all channels. Odd coordinates of \(X\) have zero diagonal. Stack the odd blocks of \(P^a\) as block row \(a\) of \(B_P\), and write \(x_o\) for the horizontal concatenation of odd blocks. Fix \(P_0\) with invertible \(B_0=B_{P_0}\) and invertible \(r\times r\) diagonal vertex blocks (indices with a common vertex). Allow independent perturbations \(P^a=P_0^a+k_a,\ k_a\in K\) for \(a\) in a nonempty set \(J\), fixing all other rows. Require the hypotheses of (7.1) throughout and that off-diagonal entries of each odd block of \(P^a\) lie in the pattern \(Z_a\).

Make a directed graph, allowing loops, on the \(n\) vertex indices. Put \(i\to j\) if some \(x\in K\) has \((x_o B_0^{-1})_{i,(a,j)}\ne0\) for some \(a\in J\). Then the number of vertices on at least one directed cycle is at most
\[
 e=\operatorname{codim}\operatorname{im}\Phi+
 \tfrac12\left(\max_{P:\,B_P\ \mathrm{invertible}}\rho(\operatorname{im}L_P)
                  -\rho(\operatorname{im}T_E)\right).                    \tag{7.2}
\]

**Proof.** At any such \(P\), \(L_P\) is injective by the odd stack. For \(x\in H_P\), the row of blocks \(x_o B_P^{-1}\) equals \((U_a)_a\) with \(U_a\in R_a\). Every \(U_a(i,i)=0\). Indeed, in the diagonal entries of \(x_o\) all terms \(U_a(i,j)P^a_{2h-1}(j,i)\) for \(j\ne i\) vanish by the transposed forbidden pattern of \(R_a\). The remaining homogeneous equations have invertible vertex block. Both \(K,H_P\) split by rows, since left row projection preserves \(X,R_a\) and commutes with the relevant right multiplications.

For each cyclic vertex \(i\) choose a shortest cycle **through \(i\)**. For each edge \(v\to w\) on it choose a witnessing vector supported on row \(v\), and denote its nonzero column by \((a_w,w)\). Put that vector in the update of row \((a_v,v)\), with an independent scalar parameter for each row. In \(\det(B_P)/\det(B_0)\) the coefficient of the product of these parameters is the corresponding principal minor of the normalized update. It is nonzero. Any contributing permutation must use a cycle through \(i\) as long as the whole chosen cycle. Starting at \(i\), an edge skipping ahead in the chosen order would shorten that cycle by following its remaining suffix. Hence the only Hamiltonian order is the chosen one, with nonzero product. This includes a loop as a one-row minor.

Consequently for each cyclic \(i\) there is a fixed single-row direction whose determinant derivative is a nonzero polynomial on the full allowed parameter space. The coefficient just exhibited is square-free in those independent parameters, so the assertion also works in positive characteristic. The product of these derivative polynomials and \(\det B_P\) is nonzero. Over an infinite field it is nonzero somewhere, by induction on the variable count using the univariate root bound. At that common point the single-row determinant formula gives derivative \(\det(B_P)(x_o B_P^{-1})_{i,(a_i,i)}\). Thus each chosen direction is outside \(H_P\), by the diagonal calculation. Distinct row supports give linearly independent cosets in \(K/H_P\). Apply (7.1). \(\square\)

In particular \(e=0\) forces acyclicity and hence a sink row. This identifies a sufficient rank comparison and the loss when it fails.

### 7.2 Left and right ranks really can differ

The test below concerns the rank-transfer step in isolation. It makes no simultaneous cross-normalization claim. Use zero-based indices, \(n=4,r=s=2\), and abbreviate \(ij\) for the unit \(e_{ij}\). In both constraint slots let \(Z\) have pattern
\[
 F_0=\{01,12,31\},\quad F_1=\{20,02,23,30\},\quad F=F_0\cup F_1 .
\]
Then \(R\) has the four loops and \(a=01,b=12,c=23,d=30,e=31\). In the two tuples \(D^h\), odd blocks are diagonal, and even block \(p\) has pattern \(\Delta\cup F_p\). These paired supports are reflexive and compatible. For the same allowed tuple family the maxima of the pullback ranks under \(U\mapsto\sum U_hD^h\) and \(U\mapsto\sum D^h U_h\) are **16 and 14**, respectively.

For the upper bounds one may normalize the odd vertex blocks to identity. Indeed invertibility of all of them is a nonempty polynomial open condition meeting a rank-maximizing minor condition. For left multiplication of the tuples by the inputs, change the two input coefficients at each column using that vertex's odd block. For right multiplication use the corresponding row instead. Both operations preserve the input pattern and mix tuple labels at each allowed even entry without changing the allowed channel rows. Write \(C_{ij}(p,h)=(D^h_{\mathrm{even}\ p})_{ij}\) after normalization. The diagonal inputs decouple from the rest since \(ij\in R,\ i\ne j\) implies \(ji\notin F\). They contribute at most eight. For inputs \(ij,ki\) with \(j\ne k\), multiplication of units gives block \(C_{jk}\) on the right and \(-C_{jk}^{\mathsf T}\) on the left. There are no opposite off-diagonal inputs. The only possible off-diagonal interactions, up to skew symmetry, are
\[
 (b,a):20,\ (b,e):23,\ (c,b):31,\ (d,c):02,\ (e,c):12.
\]
On the right the first two touch coordinate \(b_1\), the rest touch \(c_0,c_1\). Deleting three rows and columns kills the form, so this part has rank at most six. On the left \(a,d\) each have one neighbor with block rank at most one, giving independent null directions and rank at most eight. For attainment set
\[
 C_{ii}=e_{01},\quad C_{20}=e_{10},\quad C_{23}=C_{02}=e_{11},\quad C_{12}=e_{00},
\]
other entries zero, now using two-by-two units. The verifier forms the actual matrix products and traces, then performs rational elimination. Transpose all patterns and matrices to reverse the two ranks. There is no universal favorable inequality in either direction.

## 8. A distance system with exactly the CH shell excess

Let \(q\ge3\), \(r=q-1\), and assume there is no positive closed walk of length at most \(q\). Let \(A_j\) mean the pattern of positive distances through \(j\), \(B_j=\Delta\cup A_j\), \(B_0=\Delta\), and \(d_j(i)=|L_j^+(i)|\). In ordinary adjacency notation the triangle-free condition for an orientation is \(A^{\mathsf T}\circ A^2=0\) for entrywise product, equivalently \(\operatorname{tr}(A^3)=0\). The untransposed \(A\circ A^2\) detects **shortcuts**. On \(C_7(1,2)\) it detects step 2 in every row despite girth four.

Take the following coordinate spaces in §7, now using one-based channel numbers.
\[
 \begin{array}{c|cc}
 &\text{odd }j&\text{even }j\\ \hline
 X&A_1&A_j\\
 P^a,E^a&B_{a+1-j}&B_a
 \end{array}
 \qquad Z_a=A_{a+1}.
\]
A negative subscript is the empty pattern. Products of a positive path with a path of complementary length stay in the asserted positive ball, since they cannot return. This proves both inclusions required in (7.1), and \(X\) is isotropic since \(1+j\le q\). The identity that makes these widths useful is
\[
 \dim X_i-\sum_a\dim (Z_a)_i
 =r d_1(i)+\sum_{j=1}^r |A_j(i)|-\sum_{a=1}^r |A_{a+1}(i)|
 =q d_1(i)-|A_q(i)|.
\]
Here the subscript \(i\) denotes a single row. In particular at three the excess is \(2d_1-d_2-d_3\). A nonpositive row gives \(q d_1(i)\le n-1\), exactly the uniform row test for \(I+qA-J_{\rm all}\). For nonnegative weights the corresponding load test is \(w_i+q w(O_i)\le\sum w\). The interval bounds in §6 do not establish it. In the terminology of [StationaryQuadratic](../../../DATG/Core/StationaryQuadratic.lean), no sign for the unrestricted stationary quadratic follows from separate row choices.

**The quadratic shortcut fails for all \(q\).** Even on the tight directed \((q+1)\)-cycle, \(M=I+qA-J_{\rm all}\) admits strictly positive integral \(w\) with \(w^{\mathsf T}Mw>0\). Its row and column sums vanish. Thus for \(w=\mathbf1+e_0+e_1\), the quadratic equals its value on the two adjacent unit masses, namely \(2+q-4=q-2\). This rules out averaging the load against the demand vector itself. It makes no claim about weights constrained by a stationarity equation.

**Sufficient criterion.** Suppose the displayed supports admit \(P_0,E\) with cross vanishing and both required pivot invertibilities for \(P_0\). Take \(J=\{r\}\) in §7.1. Only this last block row is freely updated by \(K\), since its allowed pattern contains \(X\). Suppose \(e=0\) and for each \(i\) the linear map on \(X_i\)
\[
 x\longmapsto\left(\Phi_i(x),\, (x_o B_0^{-1})_{i,(r,*)}\right)
\]
is injective. Then there is a nonpositive excess row. Indeed at a sink of the normalized support graph the second component vanishes on \(K_i\), so \(K_i=0\), giving the dimension bound. More generally if \(e<n\), an acyclic **induced** remainder alone need not give a sink in the original graph, since paths can end in a cyclic component. This is why the zero in the criterion matters.

### 8.1 The generic linear part at a minimal shell failure

Suppose every row strictly fails \(q d_1(i)\le |A_q(i)|\). Choose an arc-minimal such subgraph. Every proper \(S\subsetneq O(i)\) satisfies
\[
 |B_{q-1}[S]|\ge q|S|.
\]
Otherwise restrict just row \(i\) to \(S\). Its new positive \(q\)-ball is contained in the displayed union, and all other rows keep their degrees and can only lose reach. This contradicts minimality.

**Then \(\Phi\) is surjective for generic independently supported \(E\)** over any infinite field. For the last output \(A_q(i)\), match its points into \(q\) copies of \(O(i)\), with \(k\) serving \(j\) when \(j\in B_{q-1}(k)\). For a nonempty output set \(Y\), its non-neighbors \(S\) inside \(O(i)\) form a proper subset, by reachability. Since \(B_{q-1}[S]\subseteq A_q(i)-Y\), we have
\[
 |Y|\le |A_q(i)|-q|S| < q(|O(i)|-|S|).
\]
Hall supplies the matching. The \(q\) copies correspond to all odd input channels and the first even one, whose coefficients in the last equation have pattern \(B_{q-1}\). For each earlier equation \(a\), match its outputs to even channel \(a+1\) using the allowed diagonal of odd block \(a+1\) of \(E^a\). In a fixed row matrix every allowed position uses a distinct indeterminate up to sign. The matching minor has a noncancelling monomial. The product of the row minors is nonzero, proving simultaneous generic surjectivity. This argument makes no regularity assumption.

### 8.2 An all-\(q\) obstruction to completing by genericity

On the tight circulant \(C_{qd+1}(1,\ldots,d)\), \(d\ge1\), every layer through \(q\) has size \(d\). Let \(H\) be the forward unit shift. Choose the following coefficients, setting all others to zero.

* For \(a<r\), odd block \(a+1\) of \(E^a\) is identity. Even block 1 of \(E^1\) is \(H^d\).
* For \(E^r\), odd blocks 1 and 2 are \(H^{rd},I\). Even block 2 is \(I\), and even block \(j\ge3\) is \(H^{(j-1)d}\).

They respect the displayed supports. For a fixed row encode coefficients by powers of a shift variable \(t\) relative to the row vertex. No exponent exceeds \(qd\), so these are ordinary polynomial identities without wraparound. Write \(U_j,V_j\) for odd and even inputs. The kernel equations are
\[
 V_2=U_1t^d,\qquad V_3=\cdots=V_r=0,\qquad
 U_2+\sum_{j=3}^r U_jt^{(j-1)d}-V_1t^{rd}-V_2=0.
\]
For \(X\), all \(U_j,V_1\) are supported in degrees \(1,\ldots,d\). The last equation after substitution separates them into \(q\) disjoint length-\(d\) blocks. Hence \(\Phi\) is an isomorphism by dimension equality.

Now require a first tuple \(P^1\) with \([P^1,E^a]=0\) for **all** \(a\), in its prescribed pattern. The very same equations hold, but \(U_1,V_j\) have degrees \(0,\ldots,d\), \(U_2\) is constant and all later \(U_j=0\). The first equation forces \(U_1\) constant. In the last equation the degrees \(0,d,\ge rd\) are disjoint. All entries vanish. Thus the linear map on the restricted first tuple is injective as well. Nonvanishing minors give both properties on a common nonempty polynomial open set. Even allowing arbitrary diagonals has left no nonzero first tuple. This refutes the automatic normalization step on tight templates. These templates have equality, so this calculation does not rule out additional identities peculiar to strict failure.

**Exact outstanding issue.** A proof along these lines needs special coefficients with simultaneous cross solutions, a rank comparison on the allowed last-row perturbations and control of the last projected kernel. Independent genericity only solves one part. The rank and normalization counterexamples address different assertions.

## 9. Verification and formalization plan

The [verifier](verify_astra150.py) uses integer sets, modular addition, exact matching, and rational Gaussian elimination. Its only pseudorandom choices are positive integer weights in the control suite, with seed 150071. The orbit calculation is exhaustive with the exclusions in §5.2. The weighted controls also check the forward and dual interval statements for \(a=1\) and every tested \(1\le b\le3\) with \(b+1\) below girth. They count 44 graph/weight/radius combinations. The following extra controls distinguish the hypotheses.

* The quadratic-residue tournaments on 7 and 11 points are arc-dominated and directed-\(K_{3,3}\)-free, with equal first and second layers. On 7 there are only two disjoint cycles by order, at three exits. On 11 every arc has exactly two common predecessors, refuting a forced uniquely dominated arc even at five exits.
* The balanced independent threefold blowup of \(C_4\) has three layers of size three. The irregular fibers \(1,2,4,8\) test the weighted statements without equal layer sizes. The powers-of-two circulant modulo 95 has girth six and cyclic out-neighborhoods, unlike §4.
* The replay checks all four choices of retained lower endpoints at a previously processed transitive top, the ten-vertex singleton, 42 lane examples and one unweighted twin lift, the ordered family for \(3\le q\le15\), and the interval maps and quadratic value \(q-2\) for \(3\le q\le8,\ 1\le d\le5\). These ranges exercise the formulas. Proofs of the families are independent of the ranges.

### Lean 4.35 blueprint

The following signatures are mathematical specifications, with proposed new identifiers in backticks. They refer to finite types with decidable equality, `Coverage.Digraph`, `SPaths.IsOriented`, `SPaths.HasDisjointDirCycles` and the `InCyclePacking` predicates. All files below are proposed. No Lean source was changed.

| Module and imports | Statements to formalize |
|---|---|
| `DATG/Core/FeedbackEntrances.lean` imports `InCyclePacking`, `CyclePacking`, `DirectedOriginSeparation` | `common_feedback_first_exit` with the hypotheses and full conjunction of §1. `return_paths_separator` takes a family of \(k\) disjoint cycles and no \(k+1\), \(Q\subseteq T_i\), and returns \(Z\subseteq Q\cup R,\ \lvert Z\rvert\le1\) hitting every permitted path to \(R\cap U(Q)\). `dag_marked_paths` takes \(b\) distinct starts in a finite DAG, marks \(M_i\) and terminals \(E_i\subseteq M_i\), and \(\lvert O(v)\cap M_i\rvert\ge b\) for \(v\in M_i-E_i\). It returns disjoint paths from the respective marked starts to the respective terminal sets. |
| `DATG/Core/EndpointAssignment.lean` imports `MatroidIntersection`, Mathlib Hall | `strict_excess_one_assignment` on finite server and point types with five-set targets and two-set requests. Under §2.1 return either an eligible map with endpoint unions of card \(\le4\), or for each server a three-set whose three pairs together with its private complementary pair are exactly its incident requests. `least_closed_deletions` returns the least fixed superset under the §2.3 map. |
| `DATG/Core/ArcDomRepair.lean` imports `EndpointAssignment`, `FourRegArcDom`, `IntercyclicClassification` | `three_cycles_of_ordered_excess_blocks` takes precisely §2.2's ordered partition, last-parent charging and the stated alternative on each block and concludes `HasDisjointDirCycles D 3`. Use `two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle` on the cyclic branch and `three_disjoint_cycles_of_four_outRegular_arcDominated` on the repaired subgraph. |
| `DATG/Core/SelectedCycleRotation.lean` imports `FeedbackEntrances`, `LayeredGirth` | `selected_tree_of_girth_saturation` takes the first sentence of §4 and returns the cycle lengths, unique omitted exits, common predecessors and rooted tree described there. `minimum_unselected_rotation` has exactly §5.1's three alternatives, with a period \(p>0\) and sequence on \(\mathbb Z/p\mathbb Z\). `source_far_cycle` gives \(u\to w\) and \(C_u\subseteq W-B_3^+(w)\) under the source test hypotheses. |
| `DATG/Targets/BT/K4Rotation.lean` imports `SelectedCycleRotation`, `K4TriangleFreeMiracle`, `K4TriangleExchange` | `minCEK4_girth6_rotation_ring` takes `MinCEK4 N H`, girth six, all \(O\) acyclic and alternatives 1 and 2 false with the family nonempty. Return an embedding \(u:\mathbb Z/11\hookrightarrow V\) with \(f(u_i)=u_{i+1}\) and \(u_i\to u_j\iff j-i\in\{1,2\}\). Prove the skeleton reductions first, then replay the two finite lists by certified Boolean folds, including the source test. `minCEK4_sink_gates` returns the gate separators and the empty-or-three-cut conclusion of §3 for `IsLabDisjTriple` with only `IsSink331` sinks. |
| `DATG/Core/RelationTransversals.lean` imports `SymplecticTwoRelation`, `LayeredGirth` | `exists_joint_hall_row` is §6 with \(\exists i\,\forall X\,Y\), derived from `twoRelationIneq_proved`. `distance_interval_witnesses` takes `GaloisResidual.QFree D (a+b)`, \(a,b>0,\ w\ge0\), and returns both separately quantified inequalities of §6. |
| `DATG/Core/SymplecticChannels.lean` imports Mathlib matrix trace, finite-dimensional rank and multivariate polynomial evaluation | `channel_defect_identity` asserts (7.1) with denominators cleared and \(H\le K\). `cyclic_support_card_le` asserts twice the cyclic-vertex count is bounded by twice (7.2) for the exact update family in §7.1. Use paired matrix coordinates indexed by `Fin r`, matrix-unit row projection, and a nonzero monomial for the principal minor. |
| `DATG/Core/DistanceChannel.lean` imports `SymplecticChannels`, `RelationTransversals` | `distance_channel_excess` asserts \(\dim X_i+\lvert A_q(i)\rvert=\sum_a\dim (Z_a)_i+qd_1(i)\). `minimal_shell_generic_surjective` gives a nonzero product of full row minors under §8.1's minimality premise. `interval_first_channel_injective` asserts both injectivities of §8.2 for all \(q\ge3,d\ge1\). |
| `DATG/Targets/CH/DistanceChannelCriterion.lean` imports `DistanceChannel`, `StationaryQuadratic` | `ch_of_distance_channel_certificate` takes a nonempty \(q\)-free digraph and the simultaneous assumptions of §8's sufficient criterion and concludes \(\exists i,\ 1+q\,d^+(i)\le \lvert V\rvert\). No existence of such certificates is postulated. |

Run from the repository root.

~~~sh
python3 -u -B -W error tools/audit_zero_float.py studies/core/astra150_core71_directed_symplectic_stew/verify_astra150.py
~~~

The recorded audit returned `[AST PASS]` on 9,296 AST nodes with zero floats, zero raw divisions and only standard-library imports. It returned `[RUN PASS]` with exit code 0, zero warnings and zero `__pycache__` directories.
