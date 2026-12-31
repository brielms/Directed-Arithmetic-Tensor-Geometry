**Target 1 PROVED [Uses McCuaig] — \(e_{\rm gen}=e_{\rm ori}=4\), sharp. Target 2 STILL OPEN — girth six with a heavy row beyond two steps or consecutive multiply dominated edges. Target 3 STILL OPEN — \(\nu_\Delta=1\), both \(\tau_\Delta=1,2\), with universal predecessors off the triangles.**

# Directed Arithmetic Tensor Geometry · Astra 137 · Bermond–Thomassen, Round 4

## 1. Result and dependencies

**Four exceptions.** Every finite nonempty loopless digraph of minimum outdegree at least four with at most four vertices of outdegree four contains three vertex-disjoint directed cycles. This proves `bermond_thomassen_k3_two_exceptions` and its three- and four-exception extensions. In particular, **every triangle of a `MinCEK4` has at least five universal predecessors**. The proof is a computer-assisted paper proof. The [verifier](verify_astra137.py) contains the finite parts. It assumes no upper bound on the order of a counterexample.

The key is a statement about two cycles. In an orientation of minimum outdegree two with no two disjoint cycles, **some vertex of outdegree two has an acyclic in-neighborhood**. It is important that this conclusion holds with *arbitrarily many* degree-two vertices. Applied after deleting a triangle, it locates an exceptional row and fixes the direction of its missing incidence. This avoids a case split according to whether the original graph has disjoint triangles, intersecting triangles, or a common triangle vertex.

The external structural input is McCuaig's **classification**, stronger than the bound on feedback sets used for order estimates in earlier rounds. The exact version used is [Bang-Jensen, da Silva and Havet, *On the inversion number of oriented graphs*, Theorem 5.4 and Figures 5–7, pp. 19–20](https://dmtcs.episciences.org/articles/10510/download#page=19). We give all consequences needed below. We use the proved two-cycle theorem for minimum outdegree two with at most two twos and ordinary BT3 for minimum outdegree five from [ExactK3](../../../../DATG/Targets/BT/ExactK3.lean). The linkage observation in §3 generalizes the triangle argument in [Bai and Manoussakis, §3, Claim 2](https://arxiv.org/pdf/1805.02999#page=5). We do not need the one-exception theorem as an input.

Digraphs are finite and simple as directed graphs. Opposite arcs are allowed and form a cycle of length two. An orientation has no opposite pair. Degrees count distinct neighbors. Write \(I(v),O(v)\) for open in- and out-neighborhoods, \(O(S)=\bigcup_{s\in S}O(s)\), \(U(S)=\{z:S\subseteq O(z)\}\). A cycle is directed and simple. We use its vertex set in incidences. A shortest cycle in an induced subgraph has no chord, since a chord shortens it. An intercyclic graph here contains a cycle and has no two disjoint cycles. A feedback set meets every cycle.

## 2. A two-cycle lemma with an in-neighborhood condition [Uses McCuaig]

**Lemma.** Let \(H\) be a nonempty orientation with minimum outdegree two or more. If \(H[I_H(w)]\) contains a cycle for every \(w\) of outdegree two, then \(H\) has two disjoint cycles.

Suppose otherwise. A sink strong component contains a cycle, so every cycle is in that component. Restrict to it. All its outdegrees are unchanged and every required in-cycle survives. Choose a smallest such strong counterexample.

**No feedback pair.** If a set \(F\) of size at most two meets all cycles, take a sink \(w\) of the DAG \(H-F\). The remainder is nonempty by the degree condition and orientation. All exits of \(w\) are in \(F\), so \(O(w)=F\) and \(d^+(w)=2\). By orientation \(I(w)\) misses \(F\), contradicting the required in-cycle.

**Reduction.** If \(x\) has sole predecessor \(p\), it has at least three exits since its in-neighborhood is acyclic. The arc \(p\to x\) lies on no triangle. Indeed such a triangle would be a feedback set by intercyclicity, and deleting \(x\) from that set still hits all cycles because any cycle through \(x\) uses \(p\).

Identify \(x\) with \(p\), drop \(p\to x\) and coalesce parallel arcs. There is no digon since it would have come from a triangle on this arc. The result is strong. Only the merged row changes among surviving rows, and it has all the old exits of \(x\), hence at least three. Any surviving two-row \(w\) keeps an in-cycle. Project its old in-cycle by the identification. If both \(p,x\) occur, they occur consecutively in this order, and the one collapsed edge is deleted. The remaining closed walk is positive and all its vertices still point to \(w\). Conversely a packing in the quotient lifts. All entrances to the merged vertex were entrances to \(p\), and one uses \(p\to x\) before the exit if that exit came from \(x\). Only one packed cycle can require this. This contradicts minimality. Thus the minimum indegree is at least two.

**Classification.** We now have exactly the reduced form in the cited theorem, strong with both minimum degrees at least two. We need only the following features of its four alternatives.

* In \(\mathcal T\) identifying two source-sink pairs in a DAG gives the graph. The two identified points meet all cycles.
* In \(\mathcal K\) the four added cyclic vertices each have two exits and two entrances. Two in-neighbors in an orientation cannot contain a cycle.
* In \(\mathcal H\) there are three arc-disjoint DAGs with the indicated sources and sinks. Only the five numbered vertices belong to multiple pieces.

| Piece | Sources | Sinks |
|---|---|---|
| \(\alpha\) | \(4,3,1\) | \(5,2\) |
| \(\beta\) | \(4,5\) | \(3,1,2\) |
| \(\gamma\) | \(1,2\) | \(3,4\) |

If \(\alpha\) or \(\gamma\) has an internal vertex, choose the last internal vertex \(z\) of that piece in a topological order. Its only possible exits are the two sinks, so it has degree two. Its in-neighbors are internal vertices and sources in that same piece. A cycle among them would have to use only sources, since internal vertices have no exit to a source and the internal subgraph is acyclic. In \(\gamma\) there are only two sources. Among the three sources of \(\alpha\), vertex 3 has no exit to either of the others, since all its outgoing arcs belong to \(\alpha\). Thus neither piece has internal vertices. Vertex 3 must now send to both 5 and 2 in \(\alpha\), and vertex 2 to both 3 and 4 in \(\gamma\). This gives a digon.

* The remaining alternative \(D_7\) has seven vertices. The following certificate covers **all** orientations on seven vertices with the required properties, independently of the drawing of \(D_7\).

A two-row exists by the ordinary two-cycle theorem. Normalize it to \(0\to1,2\). A cycle in \(I(0)\) can use only \(3,4,5,6\), so mark the first \(h=3\) or 4 of these in cyclic order and require all to send to 0. The function `seven` tries every still undecided unordered pair as absent or in either direction, forbidding another exit at 0. It tests both degree minima, the necessary indegrees at twos and the actual in-cycles. For the last test it checks every triple and its complement for simultaneous cyclicity by iterated source deletion. Two disjoint cycles on seven vertices in an orientation include a triangle, so this suffices.

| \(h\) | Completions | Both minima at least two | Every two has indegree at least three | All required in-cycles | Without a pair |
|---:|---:|---:|---:|---:|---:|
| 3 | 1,062,882 | 44,233 | 17,683 | 5,647 | 0 |
| 4 | 177,147 | 14,014 | 6,666 | 2,340 | 0 |

This exhausts the classification and proves the lemma.

## 3. Reducing the four-exception problem [Uses McCuaig]

Suppose a failure exists. Minimize order over **general** failures with at most four exceptions, then prune to exactly four rows of degree four (the *lows* \(L\)) and degree five elsewhere. This is possible since the order is at least five, and deleting arcs cannot create a packing. The graph is strong since a proper sink component would give a smaller failure.

On a non-digon arc \(u\to v\), delete \(u\) and redirect every entrance to \(u\) to \(v\), coalescing duplicates. There is no loop. The loss at a surviving row \(p\) is precisely \(\mathbf1_{p\in I(u)\cap I(v)}\). Only one packed cycle could use the new entrance to \(v\), and it lifts through \(u\). Thus every such arc has a common predecessor. For a low tail, either a low is a common predecessor or there are at least two high common predecessors. Removing one low pays for **one** newly created four by minimality at budget four. This last strengthening is unnecessary below.

### Digons, including overlapping digons

Deleting a digon leaves a nonempty graph of minimum outdegree at least two. Its twos are exactly the outside lows hitting both ends. There must be at least three by the two-exception theorem. In particular every digon arc is also dominated and no digon has two low ends. Every \(I(v)\) now has internal minimum indegree at least one by arc domination, so contains a cycle \(C_v\), chosen shortest there.

Two disjoint digons would have at least two common low hitters \(s,t\) outside their union \(P\), both sending precisely to \(P\). Since the complement is acyclic, \(C_s\) meets \(P\) at some \(p\). The digon \(ps\) has neither \(s\) nor \(t\) available as an outside low hitter, impossible.

If there is any digon, choose one \(ab\) with a low end \(a\) if possible. No outside low \(z\) hitting both ends receives from either. This is immediate if no digon has a low end. Otherwise \(a\to z\) would give a digon with two low ends. And \(b\to z\) would make \(bz\) a digon requiring all three other lows, including \(a\), to hit \(z\). Thus \(D-\{a,b\}\) is oriented and every two-row retains its entire in-cycle. Section 2 gives two more cycles, a contradiction. This proves orientation.

### Cycle witnesses and connectivity

In an oriented arc-dominated graph the external predecessors of an induced cycle \(K\) contain a cycle. To see this, write \(E=I(K)-K\), where \(I(K)\) is the union of incoming neighborhoods. Dominating any arc of \(K\) shows \(E\ne\varnothing\). If \(u\in E\) has no predecessor in \(E\), take \(u\to k\in K\). A common predecessor must be \(k^-\), the unique predecessor of \(k\) on \(K\). Dominating \(k^-\to u\) forces the previous vertex of \(K\) to point to \(u\), and iteration gives \(k\to u\), impossible. This proves internal minimum indegree one.

Consequently any two disjoint induced cycles in our failure send arcs both ways. Otherwise the external predecessor cycle of the unreceiving one is a third. If \(z\) dominates an induced cycle \(K\), then \(K\) is disjoint from \(C_z\) by orientation. An arc from \(K\) to \(C_z\) supplies a **witness**
\[
                       z\to i\to j\to z,\qquad i\in K,\quad j\notin K.
\]
There is at least one triangle. Otherwise every \(O(z)\) is acyclic by this witness argument. A source \(y\) there cannot have \(z\in C_y\), since the successor of \(z\) would point to \(y\). Counting memberships gives \(4n\le\sum_y |C_y|\le\sum_z(d^+(z)-1)=4n-4\).

The graph remains strong on deleting at most two vertices. Otherwise after deleting \(S\), \(|S|\le2\), partition the remainder into nonempty \(A,B\) with no \(B\to A\). The minimum outdegree in \(B\) is at least two. Any cycle inside \(A\), shortened to an induced one, and its external predecessor cycle would both avoid \(B\). Hence \(A\) is acyclic. A source there has its in-cycle inside \(S\), impossible.

**Three common targets are forbidden for three distinct rows.** The three targets and the three tails are disjoint by looplessness. Link the targets to the tails by three vertex-disjoint paths. For completeness split every vertex into an entrance and exit joined by an arc of capacity one. Give each old transition capacity three, add a source feeding the three target entrances and a sink fed by the three tail exits, also at capacity three. Any cut of capacity less than three would delete at most two vertex arcs, leaving a target and tail connected by the preceding paragraph. Augmenting along residual paths yields integral flow three, since if augmentation stops earlier the reachable set supplies just such a cut. Remove flow cycles and read off three paths. Each closes independently by an arc from its own last to first vertex.

### What deleting a triangle forces

For every triangle \(T\) at least one outside low \(w\) satisfies one of
\[
 \boxed{\quad T\subseteq O(w)\qquad\text{or}\qquad
   T-\{j\}\subseteq O(w),\quad j\to w\quad(j\in T).\quad}                 \tag{1}
\]
Indeed if no low dominates \(T\), then \(H=D-T\) has minimum outdegree at least two and no disjoint pair. Section 2 supplies a two-row with acyclic in-neighborhood in \(H\). A high two-row hits all of \(T\), hence retains its in-cycle. A low two-row hits two of \(T\), and must receive from the missed point to lose its in-cycle. Every low supplied by (1) lies on a triangle, by the witness in the first case and by \(w\to j^-\to j\to w\) in the second.

Also, if no low dominates \(T\), then
\[
  |U(T)|\ \ge\ 3-\#\{w\in L-T:|O(w)\cap T|=2\}.                        \tag{2}
\]
This counts the twos in \(H\) using the two-exception theorem. We use both (1) and (2).

## 4. Eliminating triangles with multiple lows [Uses McCuaig]

Here is a short deduction from §2 for the requested two exceptions alone. Minimize with budget two and prune to two lows. The reductions of §3 apply with the same proofs, with the digon step already impossible by the count of outside lows, and with \(4n-2\) in the triangle-existence argument. No triangle contains both lows by (1). A triangle with a low exists by (1). For each such low \(s\), its supporter \(w\) in (1) must send to \(s\), since missing \(s\) gives the two-low triangle \(w,s^-,s\). The supporter is itself on a triangle. Thus the nonempty set of lows on triangles has internal minimum indegree one, impossible on two vertices. This argument uses neither of the search trees below.

Return to four lows. We exclude every triangle with three or two lows, using two finite forced-subgraph proofs. A state in `low_triangles` specifies required arcs only, with vertices \(0,1,2,3\) the lows. Reject loops, opposite pairs, row sizes above four or five as appropriate, three rows with three common targets, and any exhibited three-packing. Recompute all directed triangles, including incidental ones.

**First start.** Suppose \(T=(0,1,2)\) consists of lows. Its only possible supporter 3 must dominate it. Otherwise if 3 misses \(j\), the triangle \(3,j^-,j\) can only be supported by \(j^+\), which already receives from \(j\) and 3. Normalize the witness to \(3\to0\to4\to3\) by rotation. On any triangle \(3,i,4\) with \(i\in T\), the supporter must be \(i^-\) since it cannot hit 3 and must hit \(i,4\). This gives the next triangle \(3,i^-,4\). Iterating forces \(T\to4\). The initial rows in decimal bit masks are \((18,20,17,7,8)\), bit zero denoting vertex 0.

**Second start.** A triangle with exactly two lows can be written \(0\to1\to4\to0\) by renaming. Use \((2,16,0,0,1)\). Now any all-low triangle rejects by the first search.

For each triangle \(T\), form the following requirements when unmet.

1. For (1), if no known low already supplies it, try each outside low, either adding the full triple of exits or choosing a missed vertex \(j\) and adding \(j\to w\) and both other exits.
2. For each currently known \(z\in U(T)\) require a witness \(z\to i\to j\to z\), \(i\in T\). Try every \(i\in T\) and every old \(j\) or one new vertex.
3. If there is no known low dominator, let \(b\) count outside lows having at most one known entrance from \(T\) and at most two known exits off \(T\). This overestimates the possible double hitters. If the known dominators number fewer than \(3-b\), try a low dominating \(T\) or one further high dominator, old or fresh, by adding all three arcs.

Remove intrinsically invalid children on addition and deduplicate identical ordered row tuples. Choose the requirement with fewest children, breaking ties in the displayed priority order and then by generation order. An empty disjunction rejects. A state with no requirement raises an error. Memoization is on the exact tuple. The cycle routine checks its positive witnesses for distinct vertices, arcs and disjointness. Only positive answers are used for rejection.

**Completeness.** Given any embedding into a failure, each selected requirement has a realization there by §3. In rule 3, if the host has no low dominator then (2) guarantees another high one. A witness needing a previously unnamed point can name it with the next index, since all lows were named at the start. Thus some child retains an embedding. Each extension adds an arc. The finite trees below terminate without a cutoff, and with no open leaf, ruling out the initial embeddings.

| Lows in start triangle | Distinct states | Common targets | Prior all-low exclusion | Three-packing | Empty support disjunction | Open leaves |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 5,718 | 550 | 0 | 1,302 | 1,645 | 0 |
| 2 | 21,691 | 318 | 6,026 | 2,416 | 3,113 | 0 |

The rejection columns count terminal states. Internal states are included in the first numeric total. Neither run needs an empty witness or count disjunction.

## 5. The forced four-cycle and sharpness [Uses McCuaig for the lower guarantee]

Let \(L'\) be the lows on triangles. It is nonempty by (1). For \(i\in L'\), take a triangle through \(i\). Its supporter \(w\in L'\) must send to \(i\), for otherwise \(w,i^-,i\) is a triangle with two lows. Hence \(L'\) has internal minimum indegree one. By orientation and §4 it contains a four-cycle, using all four lows. It is chordless. Write it as \(i\to i+1\) modulo four.

The graph \(H=D-L\) is nonempty by orientation and minimum outdegree four, and has no two disjoint cycles. **Some \(v\) sends to all four lows.** Otherwise \(H\) has minimum outdegree two. Its two-rows hit three lows, and cannot receive from the missed low \(i\), since \(i\to w\to i-1\to i\) would have two lows. Thus every two-row retains an in-cycle, contrary to §2.

For any \(p\to v\) receiving from a low \(i\), **all four lows send to \(p\)**. Indeed \(v,i,p\) is a triangle. No low can hit \(v\), so by (1) the supporter must send to \(i,p\), and can only be \(i-1\). Iterate. At least one such \(p\) exists by the cycle witness applied to \(v\) and \(L\).

Fix this \(p\) and \(T=(v,i,p)\). Among outside lows only \(i-1\) hits two vertices of \(T\) and none dominates it. Thus (2) gives at least two high dominators. Take one \(z\). No low sends to \(z\), since \(z\to v\) would then force all lows to send to \(z\), including \(i\), whereas \(z\to i\).

Use the witness \(z\to r\to s\to z\) with \(r\in T\). We cannot have \(r=v\) since no low hits \(z\) or \(v\). If \(r=p\), (1) requires a low \(k\) hitting \(p,s\) and receiving from \(z\), so \(z,k,s\) is a triangle. For \(r=i\) take \(k=i\) directly. Now on \(z,k,s\) a supporter must hit \(k,s\) and receive from \(z\), because no low hits \(z\). It must be \(k-1\). Repeating around the four-cycle forces \(z\) to hit all four lows in addition to \(p,v\). These are six distinct exits. This contradiction finishes the proof for every finite order.

**Sharpness [McCuaig-free].** The complete bidirected graph on five vertices has five fours and no three disjoint cycles. For an oriented example give each old vertex \(u\) a private ordered block of five points, replace its exits by its block, and give each block point exits to the four old vertices other than \(u\). Add consecutive forward chain arcs within the block. Only the last point in each block is low. Each cycle uses a base and reaches another base, and passages through a block project to old arcs. Disjoint cycles use disjoint bases. Hence this oriented graph also fails with five fours. This proves the exact equality \(e_{\rm gen}=e_{\rm ori}=4\). No claim about arbitrary deeper deficits is used.

## 6. Consequences for seven exits [Uses McCuaig]

Use only the oriented, arc-dominated, strongly connected, seven-out-regular, no-four hypotheses of [`MinCEK4`](../../../../DATG/Targets/BT/AllKSevenAndHighGirth.lean). No global minimality is used. Choose shortest \(C_y\subseteq I(y)\) as before. The external predecessor lemma of §3 still holds. Its deduction that two cycles send arcs both ways was specific to no three.

For every induced cycle \(A\) let \(h_A(z)=|O(z)\cap A|\) for \(z\notin A\). The remainder is nonempty, since an induced cycle has only one internal exit per vertex. Deleting \(A\) and applying §5 gives
\[
  \max h_A\ge4\qquad\text{or}\qquad
  |\{z:h_A(z)=3\}|\ge5.                                                  \tag{3}
\]
A triangle has no four-hit row. Thus **\(|U(T)|\ge5\)**, with no restriction on other triangles. If just one row \(z\) hits \(A\) at least three times, it hits at least four. For every \(v\in O(z)-A\) there must be at least **five** common predecessors of \(z,v\) outside \(A\) hitting \(A\) twice. Indeed contracting \(z\) into \(v\) in the remainder deletes the only deficient row and only those collisions can drop another row below five, each to four. The smaller graph is nonempty as it contains \(v\). A packing lifts as in §3.

If exactly five rows hit three times and none hits more, their residual exit sets are pairwise distinct. Otherwise for equal rows \(p,q\) add \(p\to q\), apply §5 and shortcut any use of the new arc by going directly from \(p\) to the successor of \(q\). There is no reverse arc by equality and looplessness. Also on contracting any such \(p\) into any residual exit \(v\), another one of the five or a two-hit row must be a common predecessor of \(p,v\) outside \(A\). Otherwise at most four fours remain. This calculation is different from minimizing at budget two, where deleting one low pays for one new low.

There is also a two-cycle test independent of (3). For disjoint cycles \(A,B\) with a nonempty complement, put \(P=A\cup B\). Then
\[
 \exists z\notin P:\quad |O(z)\cap P|\ge6
 \quad\text{or}\quad
 \bigl(|O(z)\cap P|=5\ \text{ and }\ z\in O(P)\bigr).                     \tag{4}
\]
Otherwise the complement has minimum outdegree two, and every two-row retains its entire in-cycle. Section 2 supplies two further cycles. This rules out the whole configuration where all outside losses are at most five and every extremal hitter is missed by the pair.

### Girth six

**Elimination of a local configuration.** For a six-cycle \(A=(a_i)_{i\bmod6}\), one of the following holds.

* There is an outside \(z\) hitting at least three vertices, with no path of length one or two from \(A\) to \(z\). For this \(z\) the forward ball through distance three, with \(z\) and \(A\) excluded, is acyclic.
* There are at least five outside rows hitting exactly three consecutive vertices each. Two consecutive edges of \(A\) each have at least two distinct common predecessors of their ends.

To prove this, a path of length \(j=1,2\) from \(a_i\) to a hitter \(z\) permits only the next \(j+1\) positions as hits. Otherwise the return along \(A\) makes a positive closed walk shorter than six. In the no-short-return case \(B=C_z\) avoids \(A\) and receives no arc from \(A\). A cycle in the specified forward ball off \(A\) avoids \(B\) and sends no arc into \(B\) by girth, since \(B\to z\). Hence it and \(A,B\) leave the external predecessor cycle of \(B\) available as a fourth. If the first alternative fails, (3) gives five consecutive triples. Each claims the two consecutive edges it covers. If the edges claimed at least twice were pairwise nonconsecutive, each triple would use at least one singly claimed edge, requiring at least five such edges. With at most one multiply claimed edge, there are at most \(5+5=10\) claims in total, and equality requires all five triples to use that same edge and five different neighbors of it. There are only two neighbors. So two consecutive edges are multiply claimed.

In particular, if \(A=C_t\) has length six and \(O(t)\) contains a cycle, the first alternative is impossible. Indeed \(z\to a_i\to t\) puts that cycle in the indicated ball, off \(A\) by orientation and off \(z\) by girth. Here a heavy row means an outside row with at least three hits. In this case every heavy row hits exactly three consecutive positions. For each such \(z\) with hits \(a_1,a_2,a_3\) after rotation, put \(B=C_z\) and fix a cycle \(K\subseteq O(t)\). The external predecessors \(E_B\) of \(B\) meet \(A\cup K\) **exactly at \(a_0\)**. No point of \(K\) can send to \(B\), by the return \(B\to z\to a_1\to t\to K\). Only \(a_0\) can send from \(A\) to \(B\) by the two-step restriction. The external predecessor cycle must meet \(A\cup K\), since \(A,K,B\) are disjoint. Thus \(E_B-\{a_0\}\) is acyclic, and \(a_0\) sends both to \(B\) and to another point of \(E_B\).

When all \(O(x)\) are acyclic, the source count of §3 gives \(6n\le\sum |C_y|\le6n\), hence all local cycles have length six and each \(x\) belongs to exactly six of them. Its single unselected exit \(f(x)\) is the unique source in \(O(x)\). Any \(u\in I(y)-C_y\) has no exit in \(I(y)\), since \(f(u)=y\) is a source in \(O(u)\). Thus if \(x\in C_y\), the only common predecessor of \(x,y\) is the predecessor of \(x\) on \(C_y\). In the second alternative above the consecutive repeated edges therefore form a path \(x\to f(x)\to f(f(x))\) on \(A\).

**Remaining obstruction.** In the mixed case the forced consecutive repetitions and the one allowed entrance \(a_0\) above have not been excluded. In the all-acyclic case a local six-cycle can still face the no-short-return alternative or have that two-edge path of unselected arcs. The argument gives no contradiction in either situation. It does not eliminate girth six or establish the premise for passing to girth five.

### Pairwise intersecting triangles

Let \(Y\) be the union of all directed triangles and suppose \(\nu_\Delta=1\). There is an important correction to the proposed reduction. For a common center \(x\), \(D-x\) has minimum outdegree at least six and **contains** three disjoint cycles by ordinary BT3. The correct constraint is that these cycles together must meet \(\{a,b\}\) for every triangle \(x,a,b\). The graph \(D-T\) for an entire triangle \(T\) forbids three cycles.

**No common vertex.** Some triangle has **at least four** universal predecessors off \(Y\). In fact, if each triangle has two universal predecessors in \(Y\), then the triangles have a common vertex. To check the latter assertion, a dominator \(z\in Y\) of \(T\) lies on a triangle meeting \(T\), necessarily in exactly one point since \(z\to T\). This gives the witness \(z\to i\to j\to z\), \(i\in T\).

The finite proof `intersecting` uses the unmarked tree of [Round 3, §2](../astra136_bt_k4_siege_round3/report.md) with the row cap raised to **seven**. Start with cyclic \(012\). Recompute all triangles and reject a disjoint pair. For each currently common point require a triangle avoiding it and meeting all existing triangles, trying both orientations and up to two fresh names in consecutive order. For each triangle with fewer than two known universal predecessors try one more old or fresh dominator with the witness above, using at most one further fresh name for \(j\). Counting incidental dominators even before verifying a witness for them only relaxes the test. Reject loops, reversals and excess degrees. Choose a requirement with fewest distinct children, common points first in a tie, then generation order. In a putative host the missing triangle or a new witnessed dominator extends the current embedding. As in §4 memoize exact tuples and fail on an open leaf. The counts at occupied sizes \(3,5,6,7,8,9,10,11\) are \(1,3,9,84,117,90,51,9\), totaling 364 with no open leaf. Now apply (3).

**Common vertex.** For any nonempty set \(B\) of triangle vertices pointing to \(x\), choose for each \(b\in B\) a label \(c_b\in O(x)\) with \(c_b\to b\). Define
\[
 d_b=|B\cap U(\{x,c_b,b\})|.
\]
Then some \(d_b\le3\), or at least five \(d_b\)'s are at most four. In particular, taking \(B=Y\cap I(x)\), some triangle has a universal predecessor off \(Y\). More precisely, a chosen triangle has at least two such predecessors, or at least five distinct chosen triangles each have at least one.

Indeed form \(G\) on \(B\) with \(p\to b\) for each of the counted dominators, so each such arc also requires \(p\to c_b\) in the original graph. If the assertion fails, the reverse of \(G\) satisfies §5. Take three disjoint cycles in \(G\). They span \(B\), since an omitted \(b\) gives a fourth cycle \(x,c_b,b\) in \(D\).

Labels do not repeat on any one of these cycles. Consecutive labels differ by orientation. For a repetition at positions \(0,j\) in a cyclic list of length \(m\), \(2\le j\le m-2\), keep positions \(0,\ldots,j-1\) and close through the common label. The last kept vertex sends to that label by its arc to position \(j\) in \(G\). Position \(j+1\) was omitted and has a different label, so its triangle avoids the shortened list with the added label and the other two cycles. This again gives four.

If \(p\in B\) hits \(h\) labels in \(O(x)\), its outdegree in \(G\) is at most \(3h\), by the three cycles with distinct labels, and at most \(6-h\), since it also sends to \(x\). The smaller of these bounds is at most four for every integer \(h\). On the other hand all \(d_b\ge4\) and at most four equal four. The three cycles need more than four vertices, so some \(d_b\ge5\). This contradicts the degree sum of \(G\).

**Remaining obstruction.** Both cover cases now require dominators outside the triangle union. If \(z\in U(T)-Y\), then \(C_z\) avoids \(T\) and receives no arc from \(T\), since such an arc would put \(z\) on a triangle. Consequently \(T,C_z\) and the external predecessor cycle of \(C_z\) give three disjoint cycles. A fourth has not been forced. The label argument cannot assign such a \(z\) an incoming label at \(x\), and the noncentral tree cannot supply its witness. Neither cover case is claimed closed.

## 7. Adversarial falsification log

Run from the repository root.

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/bt/astra137_bt_k4_siege_round4/verify_astra137.py
```

The final run reported `[AST PASS]` with 4,947 AST nodes, standard library only, no floats and no raw division, and `[RUN PASS]` with exit 0, zero warnings and zero cache directories. The seed for the independent sample is 137004. The proof trees and seven-point enumeration are deterministic and use no sampling.

* **Cycle detection.** On 180 seeded orientations the verifier independently finds inclusion-minimal cyclic subsets by source deletion and compares the entire family with the chordless cycles generated through each vertex. It compares pair and triple packing decisions with direct subset disjointness. A minimum cyclic set is an induced cycle, and every cycle can be shortened to one. The recursive packing algorithm tries a shortest cycle, then other chordless cycles using one of its vertices, then omits that vertex. Every returned packing is checked directly.
* **One bad two-row matters.** In decimal masks \((66,72,17,69,11,28,52)\) from [Round 3, §7](../astra136_bt_k4_siege_round3/report.md), exactly \(0,1,2\) have outdegree two. Of these \(0,2\) have cyclic in-neighborhoods, while 1 does not. There is no disjoint pair. Thus even two in-cycles among three twos do not justify §2. The proof uses the universal quantifier over twos.
* **Overlapping digons.** The implication that a row hitting both ends retains its whole in-neighborhood would be false in a general digraph. Section 3 first selects the low-ended digon if available and uses the required three hitters to rule out a return. For the indegree-one contraction in §2, triangle exclusion precedes coalescing. Otherwise that identification could produce a digon.
* **The former center obstruction.** In [Round 3, control 4](../astra136_bt_k4_siege_round3/report.md) rows 5, 9 and 11 all hit \(1,6,8,12,16\). The partial graph has no three-packing, but even three of those common targets contradict §3 in any embedding into a minimum failure. The ambient connectivity argument is essential to that rejection.
* **Sharpness.** Both the complete bidirected five-vertex graph and its 30-vertex oriented lift have exactly five fours. The verifier finds a pair but no three-packing in either. The projection in §5 gives the independent obstruction.
* **Girth and labels.** The verifier tests all 768 starting-position, short-distance and hit-mask combinations on a directed six-cycle. The 252 multisets of five cyclic triple starts have respectively 78, 96 and 78 cases with two, three and four multiply claimed edges. All have adjacent repeated edges. Separately it checks the two disjoint cycles made by the label shortcut in 12,312 tests on cyclic words over four labels through length eight. The arbitrary-length proof is in §6.
* **Why no four matters.** In the seven-out circulant on 15 points with steps \(1,2,3,4,5,6,8\), triangle \((0,1,7)\) has only one universal predecessor. In the 95-point circulant with steps \(1,2,4,8,16,32,64\), the shortest cycle \((0,1,3,11,75,79)\) has just one three-hit row and no larger hitter. These controls from Round 3 are strongly connected, oriented and arc-dominated. The verifier checks the step sets, girths, hit counts and explicit four-packings. Neither graph satisfies the no-four premise. The controls do not refute (3).

## 8. Lean 4.35 formalization blueprint

This is a plan for kernel verification. The mathematical proof uses McCuaig's theorem as a published result, and the Python checks have not been replayed in Lean. No Lean files were edited or run.

| Proposed location under `DATG/Targets/BT/` | Obligations |
|---|---|
| `IntercyclicInCycles.lean` | Define the two-row in-cycle property on finite loopless orientations. Prove inheritance in a sink component, absence of a feedback pair, and the strong reduction by identifying a sole entrance. Express the reduced classification as a proposition supplied to the deduction, with the four cases of §2. Until a proof of the classification is supplied, keep that dependency explicit in the theorem type. |
| `IntercyclicSeven.lean` | Normalize a two-row and its in-cycle by a permutation of `Fin 7`. Prove coverage of the unordered-pair recursion and the equivalence of nonempty stable source deletion with cyclicity. Replay the two finite trees by checked folds or proof certificates. |
| `K3FourReduction.lean` | Minimize over general failures, then prune to exactly four marked rows. Use `bermond_thomassen_k2_two_exceptions`, prove the overlapping-digon step, and reuse the induced-cycle and external predecessor lemmas. Derive the three-target exclusion via a finite unit-vertex linkage theorem. State (1) and (2) separately. |
| `K3LowTriangles.lean` | Formalize a partial orientation with fixed low indices and an injective embedding preserving required arcs. For each demand prove that some child preserves any embedding. Certify packing rejections by cycle lists, the common-target rejection by two triples, and empty branches by finite enumeration. Replay the all-low tree before using it in the second tree. |
| `K3FourExceptions.lean` | Extract the cycle on active lows, rotate its four indices, apply the two-row lemma to its complement and formalize the two predecessor iterations of §5. Deduce the smaller budgets by monotonicity. Prove the block projection separately for sharpness. |
| `K4FourExceptions.lean` | Import the seven-exit record and derive (3), (4), the two contraction tests and the six-cycle alternatives. For the common-center statement reverse the graph of selected dominations, then formalize the spanning and label shortcut arguments. The other cover case uses its own 364-state tree. |

A complete unconditional Lean theorem requires a formal proof of the classification or a replacement for it. The blueprint introduces no custom axiom. The computer-assisted results here settle the unit-exception problem and leave the two unrestricted BT4 branches described in §6 open.
