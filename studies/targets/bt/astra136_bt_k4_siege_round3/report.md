**PROVED [McCuaig-free] — `bermond_thomassen_k3_one_exception`, \(e_{\rm gen}=e_{\rm ori}\ge1\), by a computer-assisted paper proof. \(e\ge2\) STILL OPEN. Unrestricted BT \(k=4\) STILL OPEN, \(18\le N\le88\) [Uses McCuaig 1993 for the upper bound].**

# Directed Arithmetic Tensor Geometry · Astra 136 · BT siege, Round 3

Here \(\nu_\Delta\) counts disjoint triangles and \(\tau_\Delta\) is their covering number. **F** means **[McCuaig-free]** and **M** means **[Uses McCuaig 1993]**. Tags on intervals apply to upper endpoints. All lower endpoints are F. The entries are necessary conditions, with no assertion of existence. The first two columns of orders and the unchanged restrictions are from [Round 1](../astra134_bt_k4_siege_round1/report.md) and [Round 2](../astra135_bt_k4_siege_round2/report.md). The triangle-free rows have both triangle parameters zero.

| Girth | \(\nu_\Delta\) | \(\tau_\Delta\) | Round 1 | Round 2 | Round 3 |
|---|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 18–83 M | 20–83 M | **21–80 M** |
| 3 | 1 | 2 | 18–83 M | 18–83 M | **19–80 M** |
| 3 | 2 | 2–5 | 18–58 M | 18–58 M | 18–58 M |
| 3 | 3 | 3–8 | 18–54 F | 18–53 F | 18–53 F |
| 4 | 0 | 0 | 20–87 M | 22–87 M | **22–85 M** |
| 5 | 0 | 0 | 24–90 M | 26–90 M | **27–88 M** |
| 6 | 0 | 0 | 32–91 M | 33–88 M | **35–88 M** |
| 6, every \(O(v)\) acyclic | 0 | 0 | 32–91 M | 33–68 M | **35–68 M**, also 35–89 F |

In particular order 18 requires two disjoint triangles. Orders 18 and 19 are not excluded in general. Every triangle now has at least **two** universal predecessors, independently of the row of this table. The disjoint-triangle proof at level three is analytic. The intersecting-triangle proof uses two finite searches with no assumed bound on host order. The [verifier](verify_astra136.py) is part of the proof. No SAT run or Lean compilation is an input to the new finite certificates.

## 1. One exception, reductions [McCuaig-free]

**Theorem.** Every nonempty finite simple loopless digraph with all outdegrees at least four and at most one outdegree four has three vertex-disjoint directed cycles. As usual digons count, and degrees count distinct neighbors.

Write \(I(v),O(v)\) for open in- and out-neighborhoods, \(O(A)=\bigcup_{a\in A}O(a)\), \(U(T)=\{p:T\subseteq O(p)\}\), and identify cycles with their vertex sets for incidence statements. We use the proved two-cycle theorem with at most two degree-two exceptions and minimum outdegree two, and the ordinary three-cycle theorem at minimum outdegree five, from [ExactK3](../../../../DATG/Targets/BT/ExactK3.lean). We give the reductions, including the portions of Round 2 used below, to specify all degree dependencies.

Minimize the order of a general failure. Delete surplus arcs, keeping one low vertex \(w\) of degree four and all other rows of degree five. There must be a four by the ordinary theorem. A source could be deleted. A digon could be deleted leaving a nonempty graph of minimum outdegree two with at most one two, giving two further cycles. Thus the failure is oriented and \(n\ge11\) by \(5n-1\le\binom n2\).

On an arc \(u\to v\) delete \(u\), redirecting entrances to \(v\) and coalescing duplicates. There is no loop by orientation. The loss at a surviving row is exactly the indicator of membership in \(I(u)\cap I(v)\). A packing lifts by routing the one possible new transition through \(u\). Thus each arc has a common predecessor, and each arc from \(w\) has at least two, since deleting \(w\) pays for one new four. The proof below actually needs only the first property. A proper sink strong component would itself be a smaller failure.

Each \(I(v)\) has internal minimum indegree one. Choose a shortest cycle \(C_v\) there. It is induced since a chord would shorten it. Every feedback set \(X\) thus satisfies \(O(X)=V\). Also for any induced cycle \(K\), its external predecessors contain a cycle. The set is nonempty by domination of a cycle arc. If \(p\) in it had no predecessor there, dominate \(p\to k\) for a hit \(k\in K\). The unique predecessor of \(k\) on \(K\) must point to \(p\). Dominate this new arc and continue backwards around \(K\), forcing \(k\to p\), impossible. Consequently any two disjoint induced cycles send arcs both ways, since otherwise the external predecessor cycle of the unreceiving one is a third.

If \(z\) dominates a cycle, shorten it to an induced \(T\subseteq O(z)\). It is disjoint from \(C_z\). An arc \(u\to p\) from \(T\) to \(C_z\) gives the witness triangle \(z\to u\to p\to z\). In particular every triangle dominator lies on a triangle. If there were no triangle, every \(O(z)\) would be acyclic. A source \(y\) of \(O(z)\) cannot have \(z\in C_y\), since the successor of \(z\) there points to \(y\). Counting selected arcs \(z\to y\) with \(z\in C_y\) gives \(4n\le\sum_y|C_y|\le4n-1\). Thus there is a triangle.

For every triangle \(T\),
\[
 w\in U(T)\quad\text{or}\quad |U(T)|\ge
 3-\mathbf1_{\{w\notin T,\ |O(w)\cap T|=2\}}. \tag{1}
\]
Indeed, in the second case deleting \(T\) leaves minimum outdegree two. Its twos are the universal predecessors and possibly \(w\) as indicated, so at least three are needed. Call a triangle requiring three by (1) **strong**, and one requiring two **weak**. The low-dominated case is separate. The same deletion with several low vertices subtracts the number of outside lows hitting twice, unless a low dominates.

## 2. Intersecting triangles [McCuaig-free]

Suppose the triangles pairwise intersect. We recall and rerun the Round 2 finite proof that they have a common vertex. A state records only required arcs. Recompute every triangle on those arcs, including incidental ones, and reject disjoint triangles, reversals, loops and excess row sizes. Normalize the first cycle to \(012\).

* If all triangles have at least two dominators, impose demand two, with row cap five.
* Otherwise \(w=3\) can be chosen to dominate \(012\), with witness \(3\to0\to4\to3\). Its row cap is four. Demand zero if 3 already dominates, three if 3 lies on the triangle or has more than two required exits outside it, and two otherwise. In that last case adding 3 as a dominator is an allowed branch and discharges demand.

For each vertex still common to every triangle require a triangle avoiding it and meeting all known triangles. Enumerate both cyclic directions and at most two new points, named consecutively. For each unmet demand try one more distinct dominator, old or fresh, sending to all three vertices. Add its witness with the middle triangle vertex on that triple and the remaining point old or fresh. Choose the requirement with fewest distinct valid children, common vertices first in a tie, then generation order. Empty disjunctions refute states. A state with no requirement would be an open leaf. Each operation preserves at least one embedding into any actual failure lacking a common vertex, by assigning the next names to previously unseen vertices. Memoization identifies only identical tuples of masks. `intersecting` visits respectively 364 and 6,885 states with zero open leaves. No size cutoff is used.

### A graph of labels and dominators

Fix a common vertex \(x\). Put \(A=O(x)\), and let \(Z\) be all triangle dominators, a nonempty subset of \(I(x)\) by (1). Each \(b\in Z\) belongs to a triangle, hence admits a label \(c_b\in A\) with \(c_b\to b\). Fix one such label independently for each \(b\). Make a graph \(G\) on the labels and \(Z\) using precisely
\[
 c_b\to b,\qquad p\to b,\quad p\to c_b
 \quad(p\in U(\{x,c_b,b\})).
\]
All these \(p\) lie in \(Z\). Pad the labels to five with isolated places if necessary. The graph is a subgraph off \(x\), so has girth at least four. Label rows have capacity five, and \(Z\)-rows capacity four, reduced to three at \(w\), since they also send to \(x\). Every \(b\) has a predecessor in \(G[Z]\). For two disjoint cycles of \(G\) with union \(P\) one must have
\[
                 b\in P\quad\text{or}\quad c_b\in P\qquad(b\in Z), \tag{2}
\]
or the corresponding triangle is a third cycle.

**No disjoint pair wholly in \(Z\).** Such a pair must span \(Z\) by (2), and both cycles are chordless, since shortening would leave an uncovered vertex. On each cycle the labels are distinct. If two occurrences have the same label, either cyclic gap is at least three, since the path from the first to just before the second closes via that label. Keep this closed path and the opposite cycle. The vertex just after the second occurrence is omitted and has a different label, violating (2). Thus each cycle has length four or five. A vertex cannot send to two points of the opposite cycle in \(G[Z]\), since this requires two distinct label exits as well as those two points and its own successor, exceeding capacity four. So the number of \(Z\)-arcs is at most \(2s\), \(s=|Z|\ge8\).

If \(w\not\to x\), losses from the baseline demand three require hitting the tail \(b\) and its label and total at most four. This also covers \(w=x\), with no loss. If \(w\to x\), write \(P_A=O(w)\cap A,\ Q=O(w)\cap Z\). Demand at \(b\) is at least
\(3-\mathbf1_{c_b\in P_A}-\mathbf1_{b\in Q}\), even if \(w\) dominates. Each label occurs at most twice, so total demand is at least \(3s-2|P_A|-|Q|\ge3s-6>2s\). This proves the exclusion.

### Complete finite certificate for the remaining label graphs

Use indices \(0,\ldots,4\) for labels and \(5,6,\ldots\) for \(Z\). A required \(Z\)-arc always includes the required exit to its head's label. The following disjunction covers all hosts.

1. If all \(G[Z]\)-indegrees are at least two, take a cycle with the fewest \(Z\)-points among cycles using at most one label. Existence follows by following predecessors inside \(Z\). A pure cycle can be converted to one using one label by subdividing its closing arc through the first vertex's label. Write the result \(v_0,\ldots,v_{m-1},c_{v_0}\). No label repeats among the \(v_i\), since the interval ending just before a repetition closes through the repeated label with fewer \(Z\)-points. Thus \(3\le m\le5\). Start with \(v_i=5+i,c_{v_i}=i\), the displayed cycle, all label entrances and the label exits accompanying all path arcs. Require two predecessors per \(Z\)-vertex. Reject any cycle using at most one label with fewer than \(m\) points of \(Z\).
2. Otherwise (1) forces \(w\) to dominate the chosen triangle of a vertex with only one \(Z\)-predecessor. Start with \(w=5,b=6,c_w=0,c_b=1\), distinct labels by orientation, and \(w\to1,6\). Require three predecessors of \(w\). Any vertex already hit by a selected arc of \(w\) needs no further predecessor. Require two everywhere else, raised to three for labels other than 1 as soon as the three available exits of \(w\) in \(G\) are filled. Indeed the third known exit must then be a second tail with label 1, since a different label requires two new exits. In the host \(w\) has spent all four exits including \(x\). There is no minimal-cycle restriction here beyond girth four.

Take the largest numbered deficient head \(v\). Try every unused possible predecessor \(u\in Z\), including one new vertex. Require \(u\to v,c_v\). For a new vertex give it each existing label or the first unused one, adding the label entrance. Enforce row capacities, exclude loops and opposite arcs and check girth, the pure-pair exclusion and (2). For a new \(Z\)-point also check (2) on all old pairs. Its only entrance so far is from its label. A new cycle always uses the changed tail, also in this fresh case.

`center_extend` suffices with chordless cycles through that tail. Each stored cycle remains a genuine cycle after more arcs, even if it acquires a chord. Newly listed cycles at one step all meet at the tail. For soundness, even omitting some cycle rejections would only enlarge the search. Every rejection used exhibits a forbidden subgraph or a violated capacity. In particular the test with minimum three in case 2 just excludes cycles of length at most three when one label is used. The fresh choices exhaust embeddings by label symmetry. If a required incoming arc exists in the host, its tail and the two forced exits occur in one of these branches. Each step adds a \(Z\)-arc and the five label rows allow at most 25 \(Z\)-points. There is no resource cutoff, and a state with all demands met raises an assertion.

| `centers` start | Visited states | Largest occupied order including labels | Open leaves |
|---|---:|---:|---:|
| \(m=3\) | 4,872 | 15 | 0 |
| \(m=4\) | 3,136 | 16 | 0 |
| \(m=5\) | 363 | 16 | 0 |
| Marked | 42,046 | 19 | 0 |

This eliminates the entire common-center branch without a bound on the ambient order.

## 3. Disjoint triangles [McCuaig-free]

Let \(A,B\) be any disjoint directed triangles, \(X=A\cup B\), \(R=V-X\). The remainder is a nonempty DAG. Every vertex receives from \(X\). If \(\ell\) counts the cross arcs between the triangles, exactly \(24-\ell-\mathbf1_{w\in X}\) arcs leave \(X\). The proof works without an order ceiling or equality in any indegree sum.

### A restriction valid at every pair

**At most one vertex of \(B\) sends to all of \(A\)**, and likewise with the sides exchanged. Otherwise in cyclic order \(b_0,b_1,b_2\) let \(b_0,b_1\) both do so. No vertex of \(A\) can dominate \(B\), so (1) supplies an external predecessor of \(b_1\) in \(R\). Choose the earliest \(p\in R\) pointing to \(b_1\) in a topological order. If \(r\in A\cup\{b_2\}\) points to \(p\), then \(p,b_1,r\) is a triangle. No vertex of \(R\) can dominate it by the choice of \(p\), and the only possible root is \(b_0\). By (1) it must be \(w\), impossible since it needs exits to all of \(A\), to \(b_1\) and to \(p\). Thus \(I(p)\cap X=\{b_0\}\). A cycle in \(I(p)\) must use \(b_0\) and leave it for a point of \(R\) other than \(p\). This needs a sixth exit of \(b_0\).

### Moving the degree-five sinks

Here is the termination argument of Round 2. Keep six cyclically labeled positions. A high (degree-five) sink \(s\) in \(R\) hits all roots but one \(u\), which must point to it. Replace the successor of \(u\) by \(s\). This gives a triangle, since \(s\) sends to the predecessor of \(u\), and its complement is again acyclic by no three. In particular every high sink is a triangle vertex. The new occupant sends to the old one and all retained roots except the preceding position.

If the process repeats a labeled state, repeat that period. Let \(P\) be the fixed occupants and \(W\) all occupants of changing positions during the period. Every vertex of \(W\) has degree five and sends only into \(P\cup W\), from its entry step. At each changing position the replacements in reverse time yield a positive closed walk and thus a cycle on its occupants. Both sides change, since otherwise a cycle on the moving side sends to the entire fixed triangle and cannot receive from it. Shorten the cycle if needed. If no position is fixed then \(W\) has minimum outdegree five internally, impossible.

A changing position immediately after a fixed \(p\) has all occupants receiving from \(p\). Every other changing position has occupants pointing to \(p\) on entry. Hence that following position's occupant set is disjoint from all other positions' occupant sets. There is at least one such position, so we have two disjoint cycles in \(W\), one on each side. Their union is a feedback set, hence \(V=P\cup W\). If a side has two fixed positions, a fixed vertex followed by a fixed vertex receives from all of \(W\), leaving at most three available exits. If each side has one fixed position, the two following positions and any third changing position give three disjoint cycles. If just one position is fixed, delete it and the occupant set of its following position. At entry every remaining occupant sent at most twice to these deleted sets. Minimum outdegree three in the nonempty remainder gives two cycles there, besides the one in the deleted set. This exhausts repetition, so a terminal pair exists.

Fix this pair. Its sole complementary sink is \(w\), all four of its exits are in \(X\), and at least one missed root points to it. In particular the six roots are high and \(L+\ell=24\) for their outgoing cut \(L\). Each penultimate vertex in a topological order sends to \(w\) and four roots. We will instead exploit the *first* strong triangle. The \(3+1\) case and the \(2+2\) case are both included.

### The prefix before a strong triangle

Use a topological order of \(R\). The following argument applies also to any pair with \(O(w)\subseteq X\) and \(w\in X\). A triangle meeting \(R\) cannot be low-dominated. A weak one has precisely two roots, both hit by \(w\), since \(R\) is acyclic.

Induct over the vertices of \(R\) strictly before the first vertex belonging to a strong triangle. Each such vertex \(p\) on a triangle has **exactly one** exit in \(X\), and every triangle through it has the following form after possibly exchanging the sides.
\[
             p\to a\to b\to p,\qquad a\in A,\ b\in B,
 \qquad a^-,b^-\in U(\{p,a,b\}). \tag{3}
\]
Indeed its triangles are weak. A dominator in \(R\) would be an earlier triangle vertex hitting two roots, contrary to induction. Two roots on the same side of a triangle with \(p\) would require two opposite-side universal predecessors, already excluded. With one on each side the only possible root dominators are their respective cyclic predecessors, so both are required. The only additional possible root exits of \(p\) are \(a^+,b^+\). Each would make a same-side triangle via its successor \(a^-\) or \(b^-\), impossible. This proves the induction including its initial step.

At the terminal pair a strong triangle meeting \(R\) exists. In shape \(2+2\), a missed root pointing to \(w\) and its predecessor form a triangle with \(w\). In shape \(3+1\), \(w\) dominates a triangle and hence lies on one. Either witness is strong. Let \(q\) be the first \(R\)-vertex of any strong triangle. A strong triangle through \(q\) with two roots cannot have a dominator in \(R\) by the prefix result, and cannot have three root dominators by the cross restriction. Thus it has the form
\[
                     C=(a,q,r),\qquad a\in A,\quad q<r .
\]
Minimize \(r\) subject to this first \(q\), allowing either root side before naming \(A\). Write \(A=(a,c,u)\). At most \(u\) from \(A\) and at most one member of \(B\) can dominate \(C\), by applying the cross restriction to \(C,B\). Thus at least one \(p\in R\) dominates \(C\). Every such \(p\) precedes \(q\), hits \(a\) alone among the roots, and satisfies (3) for some \(b\in B\). In particular \(u\to p,b\), and \(w\to a,b\). Neither \(q\) nor \(r\) is \(w\). Indeed \(q\to r\) excludes \(q=w\), and \(p\to w\to b\to p\) would be an earlier strong triangle if \(r=w\).

### The second pair forces the unique-hit case

Consider the DAG complementary to \(C,B\). Neither \(c\) nor \(u\) is a sink, since \(c\to u\to p\). A high sink \(t\) must therefore be in the old \(R\). It sends five arcs into \(\{a,q,r\}\cup B\), hence at least three into the old roots. It lies on a triangle by the high-sink observation. It cannot precede \(q\) by (3), nor follow \(r\) since it could then hit neither \(q\) nor \(r\). For \(q<t<r\) its exits are exactly \(a,r\) and all of \(B\). The missing root \(q\) points to it. The strong triangle \(a,q,t\) contradicts the secondary minimization of \(r\). Thus a sink must be \(w\). Intersecting the two root sets gives
\[
                              O(w)=\{a\}\cup B. \tag{4}
\]
This excludes \(2+2\) without needing to keep \(w\) in a triangle during a long exchange sequence.

If \(c\to w\), replace \(u\) by \(w\), obtaining \((a,c,w),B\). All exits of \(w\) are still roots. There is an outside triangle vertex, namely \(u\) on the original \(A\). For this new pair, if the first outside triangle vertex has a strong triangle, the same two-root exclusion forces a one-root triangle. Its three dominators would require an earlier outside triangle vertex, impossible. Otherwise (3) applies to the first outside triangle vertex. The root on the changed side must be \(a\), the only one there hit by \(w\). Its cyclic predecessor \(w\) would have to dominate a triangle meeting the complement, contrary to (4). Thus \(c\not\to w\).

Now \(u\) alone among \(X\) points to \(w\). For each outside dominator \(p\) of \(C\), (3) requires \(u\to b,p\) for some \(b\in B\). Along with \(a,w\) these are four exits, leaving no room for \(u\) to hit both \(q,r\). So \(C\) needs at least two outside dominators. The five exits of \(u\) are forced to be \(a,w,b,p_1,p_2\). A cycle in \(I(w)\) must go through \(u\) and next to one of the \(p_i\). But \(p_i\to w\) gives the strong triangle \(p_i,w,b\) before \(q\). This contradiction finishes the disjoint branch and the theorem.

### Threshold and the second exception [McCuaig-free]

The unit thresholds coincide in the general and oriented categories. Prune to degrees five and four. Replace each row by five exits into a private block of five new vertices, each sending to all old targets of that row. In each low block add the forward chain through its five vertices. The result is oriented, with just the last member of each low block low. A cycle visiting a block enters from its base and exits to an old target. Projecting these passages preserves disjointness, and conversely one can lift each old transition using the first block point. The complete bidirected five-vertex graph and this lift give \(1\le e_{\rm gen}=e_{\rm ori}\le4\).

Here is one part of the proof that survives two lows. In a minimum failure with two low sinks at the same terminal pair, both having shape \(2+2\), **some triangle must have fewer than two dominators**. Suppose otherwise. The source, orientation, domination and witness reductions work unchanged, since even two low rows allow digon deletion. The cross restriction holds by the two-dominator hypothesis alone, using the same earliest \(p\) proof. Every triangle with two outside vertices requires three dominators, as neither low has an exit outside the roots. Use “strong” here for actual multiplicity at least three. Before the first strong vertex the proof of (3) works with demand two and needs no statement about which low hits the roots. There must be a strong vertex since both lows lie on triangles and have four root exits. Choose \(q,r\) as before. After replacing \(A\) by \(C\), every remaining low still hits \(c\) or \(u\). Neither can be a sink. The high-sink contradiction is unchanged, since \(a,q,t\) has two outside vertices. Thus the asserted obstruction is necessary. If neither low dominates a triangle, a deficient triangle must be hit twice by both lows. Equal low rows are impossible after the one-exception theorem, by adding an arc between them and shortcutting past its head in a packing. This conditional argument leaves cases open, and §7 gives a direct obstruction to reusing the center certificate.

## 4. Application to unrestricted BT at seven exits [McCuaig-free]

Use the [`MinCEK4` record and reduction](../../../../DATG/Targets/BT/AllKSevenAndHighGirth.lean) at lines 2823–2856. The graph is oriented, strongly connected, arc-dominated, seven-out-regular, has no four disjoint cycles and \(15\le n\le129\). No extra order minimality is assumed. The in-cycles \(C_v\), feedback property and external predecessor lemma in §1 still apply. Write \(l_v=|C_v|\). We do not assume that every dominator lies on a triangle at this level.

For any induced cycle \(C\), set \(h_p=|O(p)\cap C|\) outside it. The nonempty remainder has degrees \(7-h_p\). The theorem just proved gives
\[
 \max h_p\ge4\quad\text{or}\quad |\{p:h_p=3\}|\ge2.
 \qquad\text{In particular } |U(T)|\ge2\text{ for every triangle }T. \tag{5}
\]
There are two additional tests.

* If \(z\) is the only row with at least three hits, it has at least four. For **each** \(v\in O(z)-C\) at least two outside common predecessors of \(z,v\) have exactly two hits on \(C\). Otherwise contracting \(z\) into \(v\) in the remainder leaves at most one four and all other degrees at least five.
* If exactly two rows \(z,z'\) hit three times and none more, their residual exit sets differ by the equal-row shortcut. For each \(v\in O(z)-C\), either \(z'\) points to both \(z,v\), or some outside row hitting \(C\) twice does so. Otherwise the contraction leaves just \(z'\) low. Interchange the rows as well. This applies to every triangle with equality in (5).

Both contractions lift as in §1. For a shortest \(C\) of length \(g\), a path of length \(j\) from \(a\in C\) to a hitter \(z\) permits only hits \(b\) with \(\operatorname{dist}_C(b,a)+j+1\ge g\), by the resulting closed walk. Thus at least four hits imply no return in one or two steps. In the first test even the required common predecessors are missed by \(O(C)\).

**Triangle incidence loss.** Let \(Y\) be the vertices on triangles. At \(y\in Y\) the predecessor on such a triangle has at least two incoming arcs inside \(I(y)\) from its universal predecessors by (5). So \(I(y)\) cannot equal the vertices of the induced cycle \(C_y\). Hence
\[
                 d^-(y)\ge l_y+1\quad(y\in Y),\qquad
                 \sum l_y\le7n-|Y|. \tag{6}
\]
This supplies a loss in every triangle regime.

### Small local facts used for the lower endpoints

For reference, `seven` and `eight` rerun the Round 2 finite proofs. A triangle-free orientation on seven points of minimum outdegree two has exactly two incoming and two outgoing arcs everywhere. An orientation on at most eight points of girth at least five cannot have minimum outdegree two. Prune each row to two, fix the first row to \(1,2\) by symmetry, then try all unordered pairs for the next row, excluding loops and reverse paths that would make a forbidden cycle. Each newly created cycle uses the new row. The 48 leaves on seven points are two-in and maximal since the reverse two-step path forbids every missing arc. On eight points the counts at depths 0 through 8 are \(1,1,15,200,2700,25542,121067,12828,0\). Smaller orders can be padded with new sources sending to two original points. This also excludes minimum two in a triangle-free orientation on at most six vertices.

We will use the resulting bound \(n\ge3d+1\) for triangle-free orientations with minimum outdegree \(3\le d\le6\). Prune to exactly \(d\) exits. In \(O(v)\) some row has internal degree at most one, and no exit from it goes to \(v\) or \(I(v)\). Thus there are at least \(d-1\) nonneighbors of each \(v\). Order at most \(3d\) forces equality everywhere and indegrees all \(d\). The internal one-exit row \(i\) hits all nonneighbors and needs a predecessor \(p\in I(v)\), since at most \(d-2\) internal rows and \(v\) can point to it. No nonneighbor can point to \(p\), by triangle-freeness. This leaves only \(d-1\) candidate predecessors of \(p\), impossible.

### Two vertices hitting all triangles

At order 18 delete such a pair. The triangle-free graph on 16 points has degrees 5, 6, 7. If \(n_6,n_7\) count the last two, \(n_6+2n_7\ge13\), since at least 13 arcs from the removed pair forbid as many reverse arcs. The three row types have respectively at least \(4,4,3\) nonneighbors by applying the local facts to their out-neighborhoods, so have indegrees at most \(6,5,5\). Thus
\[
 80+n_6+2n_7\le96-n_6-n_7 ,
\]
impossible since \(n_6+n_7\ge7\). With the intersecting-family transversal from Round 1 this excludes order 18 for \(\nu_\Delta=1\).

### One vertex hitting all triangles

Deleting the common vertex \(x\) leaves minimum outdegree six, so \(n\ge20\) by the preceding bound. Suppose \(n=20\). All neighborhoods in this paragraph and the next three are in \(F=D-x\) unless subscripted. Let \(A=O_D(x), B=I_D(x), H=V(F)-B,\ b=|B|\). Thus \(A\subseteq H,\ |A|=7,\ b\le12\). Degrees are six on \(B\) and seven on \(H\). Write \(M(v)\) for the nonneighbors of \(v\) in \(F\). Every \(i\in O(v)\) sends only to \(O(v)\cup M(v)\). A predecessor of \(v\) pointing to \(i\) cannot receive from any member of \(M(v)\) hit by \(i\).

The local facts give \(|M(v)|\ge5\) on \(B\) and at least four on \(H\), hence all indegrees are at most seven. If \(v\in H\) has indegree seven then \(|M(v)|=4\). All seven rows of \(O(v)\) must have two internal exits, degree six and all four nonneighbor hits. Each nonneighbor has its seven incoming arcs already, so sends at least six exits into \(I(v)\). For every \(i\in O(v)\), domination of \(v\to i\) needs a common predecessor in \(I(v)\) since \(i\in B\). Fix one nonneighbor. It can miss at most one point in \(I(v)\), and all those common predecessors must be missed. The same row would send to \(v\) and all seven \(i\), impossible.

The indegree caps are now seven on \(B\) and six on \(H\). Their total unused capacity is \(\sigma=2b-19\), so \(10\le b\le12\) and \(\sigma\le5\). Call a vertex attaining its cap saturated. There is a saturated \(a\in A\). For every such \(a\), \(|I(a)|=6,\ |M(a)|=5\), and \(O(a)\) has minimum internal outdegree at least one. For \(t\) points of \(I(a)\), of which \(j\) are in \(B\), each receiving at most \(e\) arcs from \(M(a)\), the unused capacity on these points is at least
\[
             6t+j-t(5+e)+\binom t2. \tag{7}
\]
Indeed, no arc enters them from \(a\) or \(O(a)\), and each pair among the \(t\) costs an internal possibility.

If some \(i\in O(a)\) has just one internal exit, then \(i\in B\) and hits all \(M(a)\). By (5) the triangle \(x,a,i\) has two universal predecessors in \(I(a)\cap B\), receiving nothing from \(M(a)\). Formula (7) costs five, so \(b=12\), all slack is on this pair and both are deficient. Now \(A=H\) and all seven \(A\) are saturated. Each \(a'\in A\) has a \(B\)-exit with at least four hits on \(M(a')\). Indeed use an internal one-exit row if present, otherwise every internal degree is two and at least one exit is in \(B\). By (5) this yields two \(B\)-predecessors of \(a'\) with at most one incoming arc each from \(M(a')\), hence indegree at most six. The same two deficient rows would have to hit all seven \(A\), exceeding degree six.

Thus at every saturated \(a\in A\) the seven exits are internally two-in and two-out. An \(H\)-exit \(i\) hits all \(M(a)\). If saturated it needs three predecessors in \(I(a)\) in addition to \(a\) and the two internal ones. None of those three receives from \(M(a)\), costing at least six by (7). Therefore every \(H\)-exit is deficient. There is a \(B\)-exit because \(7>\sigma\). Its two universal predecessors for the triangle with \(x,a\) have at most one entrance each from \(M(a)\) and cost at least three together. In particular both are deficient. The seven exits, disjoint from this pair, include a saturated \(B\)-exit \(i\). This \(i\) needs three predecessors in \(I(a)\) because it gets at most one entrance from \(M(a)\), two internally and one from \(a\). Choose three including its two universal predecessors. All three get at most one entrance each from \(M(a)\), so (7) costs at least five. Equality forces \(b=12\), two \(B\) and one \(H\) in the triple and all slack there. At least six \(A\) are saturated, each needing the same two deficient \(B\)-predecessors. They already send to \(i\in B\), exceeding their six exits. This proves \(n\ge21\).

## 5. Higher-girth lower endpoints [McCuaig-free]

These improvements use only the seven-exit record. They are independent of (5). Use open forward and backward balls, excluding the center. Opposite balls are disjoint when the radii sum to less than the girth. The backward two-ball contains two disjoint cycles by the in-cycle and external predecessor argument. Thus at girth six the forward three-ball has no two disjoint cycles. At girth five or six every forward two-ball has size at least 13 by the eight-point fact applied to the seven exits.

Take \(v\) of maximum indegree \(d\ge7\). In \(I(v)\) some internal indegree is at most one for \(d\le8\), at most two for \(9\le d\le10\), and at most \(\lfloor(d-2)/2\rfloor\) thereafter. For the middle assertion, reverse a putative minimum three, prune to three exits and take a point of maximum indegree. Its three exits form a DAG, so a sink gives at least six points forward within two steps. At least three lie in the opposite two-ball. This requires at least ten vertices, with equality forcing all indegrees three. Reversal then gives six in the opposite ball too. The last bound follows by orientation, since equality in the tournament average at odd order would give a regular tournament, which contains a triangle. If the applicable bound is \(k\), the backward two-ball has size at least \(d+\max(0,\delta^- -k)\), with \(\delta^-\ge g\), or seven if \(d=7\). This is at least \(g+7\).

**A seven-point distance fact.** In a seven-point orientation of girth at least five and minimum outdegree one, every vertex reaches a row of outdegree one within two steps, allowing zero steps. Normalize an induced shortest cycle of length \(j=5,6,7\) and exhaust the three possible statuses of each pair not internal to it. Keep minimum one and girth \(j\). `small_layers` finds \(6865,87,1\) cases respectively, all passing the stated distance bound. In a seven-point DAG, if every row reachable from \(r\) within two steps has at least two exits, taking the latest available successor three times reaches the last position of a topological order, a sink.

**Girth five.** At \(n=26\) both opposite two-balls are tight, and \(d\ge8\) since regularity would give 13 backwards. Write \(F=O(v)\), \(S\) for the six new points at distance two forward. Each \(F\)-row has at least one internal exit, and each with only one sends to all \(S\). Every \(F\)-point thus reaches every \(S\)-point in at most three steps. No \(S\)-point can return to \(F\), nor to \(v,I(v)\). There are only \(12-d\le4\) backward second-layer points. Thus \(S\) has internal minimum outdegree at least three, impossible. The ball bounds already exclude smaller orders.

**Girth six, forward expansion.** At any center put \(F=O(v)\) and let \(S,P\) be the exact second and third forward layers. We prove \(|F\cup S\cup P|\ge20\). Suppose the size is at most 19. As \(F\cup S\) cannot have two cycles, some row there has at most two internal exits by the two-cycle theorem. Thus \(|P|\ge5\), and \(6\le|S|\le7\).

If \(|S|=6\), the distance fact as above gives no \(S\to F\) and \(F\) contains a cycle. Since \(|P|\le6\), every \(S\)-row has an internal exit, giving a second cycle. If \(|S|=7\), then \(|P|=5\) and \(F\cup S\) has internal minimum outdegree two. No \(r\in F\) receives from two distinct \(S\)-points, or from an \(s\in S\) with a predecessor in \(S\). Indeed in either case every point reachable from \(r\) within two steps inside \(F\) must miss both indicated \(S\)-points by girth, hence needs two exits in \(F\). This contradicts the distance fact when \(F\) has minimum one. For completeness, if \(F\) has a cycle and a sink, the cycle has length six and the remaining point is the sink. Any two-exit cycle vertex points to the sink, also impossible. In the DAG case the latest-successor argument reaches a sink in three steps, which still must miss the point sending to \(r\), impossible as it hits all \(S\).

If there is an arc inside \(S\), the nonempty set of heads of such arcs has minimum two internally, since none can point to \(F\). This contradicts the eight-point fact. Otherwise at least 14 arcs go from \(S\) into \(F\), exceeding seven. This proves the expansion, hence \(n\ge34\).

**Girth six, excluding 34.** We need the small fact that minimum outdegree two at girth at least six requires at least eleven vertices. Pad to ten and prune to two. A shortest cycle of length \(m\) has one exit per point off it, hence \(6\le m\le9\). Its complement has at most four points and is topologically ordered. Normalize the cycle, try all \((10-m)^m\) choices of its extra exits, then give each remaining point two exits into the cycle or later points. Exclude any target already reaching the row within \(m-2\) steps. These are exactly the forbidden new short returns. The counts by depth in `ten` are

| \(m\) | Nodes starting after the cycle rows |
|---:|---|
| 6 | 4096, 48009, 237234, 162999, 0 |
| 7 | 2187, 9355, 3745, 0 |
| 8 | 256, 68, 0 |
| 9 | 1, 0 |

At order 34 the maximum-indegree vertex has exactly 13 points in its backward two-ball. Thus \(d\le13\) and \(I(v)\) has internal minimum indegree at least \(6-(13-d)=d-7\). For \(11\le d\le13\) this violates the triangle-free \(3(d-7)+1\) bound, and for \(d=9,10\) it violates the ten-point fact.

For \(d=8\) take a shortest cycle of length \(j\ge6\) in \(I(v)\). Its at most two extra points are reached from it by internal minimum indegree one and acyclicity off the cycle. An extra point at distance \(r\) from the cycle sends to at most \(r+1\) cycle positions by shortestness. The two extras together cover at most five positions, since if one has distance two the other has distance one. Take an uncovered \(u\), with predecessor \(p\) on the cycle. Its only possible ambient predecessors are \(p\) and the five backward second-layer points. All six are necessary and induce a six-cycle by arc domination and girth. Thus only one second-layer point sends to \(p\), and at most \(1+8-j\le3\) points of \(I(v)\) do. This contradicts minimum indegree six.

Finally if \(d=7\), every vertex is regular and all backward two-balls have size 13 by the forward expansion. Counting ordered reachable pairs gives the same average forward, hence each forward two-ball has size 13. At any center \(|S|=6,\ |P|=7\). The first case above again gives a cycle in \(F\) and no \(S\to F\). Thus \(S\cup P\) is acyclic. A sink in \(S\) hits all \(P\), so every \(F\)-vertex reaches every \(P\)-vertex within four steps. No \(P\)-vertex can return to \(F\). A sink in \(S\cup P\) is in \(P\) and cannot hit \(v\) or \(I(v)\) by girth. Only the six backward second-layer vertices remain, impossible. Thus \(n\ge35\).

## 6. Large orders [Uses McCuaig 1993]

The external input here is the intercyclic feedback bound three of W. McCuaig, *Intercyclic digraphs*, Contemporary Mathematics 147 (1993), 203–245, in the form used in Round 1 §2. It is confined to the BT4 upper bounds. We include the particular counting deduction to make the hypotheses explicit.

**Pair bound.** For disjoint cycles \(A,B\), \(H=D-A-B\) has no two disjoint cycles. The set \(M=V-(O(A)\cup O(B))\) lies in \(H\) and is acyclic, since an induced cycle there has all its ambient external predecessors in \(H\), giving another cycle in \(H\). Every \(t\in M\) has \(C_t\subseteq H\). We claim \(|M|\le16\). This is immediate for acyclic \(H\), otherwise take a feedback set \(X\) of \(H\) of size at most three.

For any \(p\), at most six of the \(C_t\) with \(t\in M\) use \(p\). Indeed the successor of \(p\) on the cycle for the earliest such \(t\) in a topological order of \(M\) cannot be another such target, since it points to \(t\). Unless \(M\subseteq X\), take the earliest \(y\in M-X\) in a topological order of \(H-X\). Assign \(y\) to any \(p\in C_y\cap X\), and assign each other \(t\) to a member of \(C_t\cap C_y\cap X\) if possible. Otherwise \(C_t,C_y\) intersect at a point \(q\) in \(H-X\). Assign \(t\) to the last point of \(X\) on \(C_t\) before \(q\). Its successor is no later than \(q\) in \(H-X\), hence strictly before \(y\) since \(q\to y\), and outside \(M\).

Points of \(C_y\cap X\) other than the owner of \(y\) have at most five assignments. If a point off \(C_y\) has six, their cycles start with its unique remaining exit outside these six targets. They coincide, since at every further common point all six targets are exits and none can be a next cycle vertex by inducedness at the starting point. The seventh exit is forced up to closure. At an intersection of this cycle \(K\) with \(C_y\) the exit to \(y\) forces \(y\) to be the successor on \(K\), since \(y\) was not assigned here. Then \(y\) sends to all six targets, so \(C_y\) avoids them. From that intersection it too would have to follow \(K\) into \(y\), impossible. This proves \(6+5+5=16\).

For disjoint cycles \(A,B,C\) the images cover every point by the feedback property, and at most 16 points belong exclusively to each image. Thus
\[
 n\le |O(A)|+|O(B)|+16,\qquad
 2n\le |O(A)|+|O(B)|+|O(C)|+48. \tag{8}
\]
When all three cycles are triangles this triple inequality is F, by using the remaining triangle as the three-point feedback set in each pair argument.

### Intersecting triangles revisited

Suppose \(\nu_\Delta=1,\ n\ge81\). For every triangle \(T\), \(l_y\ge8\) outside \(O(T)\), since \(C_y\) avoids \(T\) and \(|O(C_y)|\le6l_y+1\) by the common exit to \(y\). Otherwise (8) gives \(n\le21+43+16\).

Let \(h\) count indexed triangles \(C_y\), with repetitions. If \(h=0\), (6) gives \(7n\ge8n-4\cdot21+3\). Equality at 81 is the only possibility, forcing \(|O(T)|=21,\ Y=T\) and \(d^-(y)=l_y=4\) throughout \(O(T)-T\). For \(p\in T\) and \(y\in O(p)-T\), the sole root predecessor \(p\) lies on the induced four-cycle \(I(y)\). Its successor is another member of \(O(p)-T\) pointing to \(y\), since no second root sends to \(y\). Thus the six-point set \(O(p)-T\) has minimum indegree one internally and contains a cycle disjoint from \(T\), contradicting \(n\le21+42+16\).

Otherwise \(h\le14\) by the two-point triangle transversal and seven exits per vertex, and \(3h\le7|Y|\). For any indexed triangle \(T\) put \(E(T)=\sum_{y:l_y=3}(|C_y\cap T|-1)\). The term of its own index contributes two, and \(|O(T)|\le21-E(T)\) by repetitions at the indicated targets. All \(h\) indices lie in \(O(T)\). Thus by (6)
\[
                n\le84-4E(T)+h-|Y|.
\]
If \(E(T)\ge3\) for any choice this gives at most 80 since \(h-|Y|\le8\). Otherwise the triangles are distinct and pairwise meet in one point. Their incidence vectors on \(Y\) have Gram matrix \(2I+J\), with \(J\) all ones, positive definite over the rationals. Hence \(h\le |Y|\), again impossible. This proves both upper endpoints 80.

### Charging exits into a shortest cycle at girths four and five

Let \(a=\min l_v,\ W=\min(7g,6a+1)\). Choose a shortest cycle \(A\) with \(|O(A)|\le W\), using an indexed cycle if \(a=g\). For \(a>g\) we have \(W=7g\). Use \(g\le a\le7\). If \(n>W+16\), take a shortest indexed cycle \(B=C_y\) over \(y\notin O(A)\), of length \(b\). At least \(m=\max(0,n-W-6b-1)\) targets miss both images, so \(m\le16\). For \(m>0\) choose a shortest \(C_z\) on these missed targets, of length \(c\ge b\). Then \(2n\le W+6(b+c)+50\) by (8). Put \(c=b\) if \(m=0\), with no triple test.

Set \(f=\lfloor(2n-99-W)/6\rfloor\) and \(S=\{y\notin O(A):l_y\le f\}\). For \(y\in S\), an out-neighborhood cycle \(K\subset O(y)-A\) would be disjoint from \(A,C_y\) by orientation. Its length is at most seven, giving \(2n\le W+6l_y+1+49+48<2n\). In particular each \(y\in S\) either has an exit to \(A\) or has an acyclic out-neighborhood and loses a selected arc by the source argument of §1. Count selected arcs **whose heads are outside \(A\)**. Every \(A\)-row loses at least its successor, and every \(S\)-row loses at least one by the preceding alternative. These row sets are disjoint, so
\[
              \sum_{v\notin A} l_v+g+|S|\le7n .
\]
This count does not add two potentially overlapping indegree losses.

The function \(l\mapsto l+\mathbf1_{l\le f}\) is nondecreasing on integers. Among the \(n-W\) guaranteed targets outside \(O(A)\) take \(m\) with length at least \(c\), and \(n-W-m\) others of length at least \(b\). The remaining \(W-g\) points outside \(A\) cost at least \(a\) each. Applying also the ordinary length sum, the necessary test is
\[
\begin{split}
 (7-a)n-(b-a)(n-W)-(c-b)m\ \ge\
 \max\{0,(n-W-m)\mathbf1_{b\le f}+m\mathbf1_{c\le f}-g(a-1)\}.
\end{split} \tag{9}
\]
`profiles` takes all orders 18 through 129, accepts \(n\le W+16\) for this test, and otherwise enumerates \(a\le b\le c\le n\) with the preceding restrictions. The upper endpoints by \(a\) are

| \(g\) | \(a=4\) | \(a=5\) | \(a=6\) | \(a=7\) |
|---|---:|---:|---:|---:|
| 4 | 85 | 85 | 84 | 81 |
| 5 | — | 88 | 88 | 84 |

Together with Round 2 at girth six and (8) for two triangles, these yield the stated upper envelope. The bounds 53 for three disjoint triangles, 88 at girth six and 68 in its all-acyclic subcase are retained from Round 2 §§6, 8, 9, respectively. The lower exclusion through 17 and the triangle transversal bound are retained from Round 1 §§4, 6. No new case of unrestricted BT4 is claimed solved.

## 7. Adversarial falsification log [McCuaig-free]

Run from the repository root with

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/bt/astra136_bt_k4_siege_round3/verify_astra136.py
```

The seed is 136003. The AST and runtime checks passed with exit code zero, no warnings and no cache files. The proof searches have deterministic branching independent of that seed. The samples below test implications and look for counterexamples. Only the exhaustive checks identified in the proofs carry universal conclusions.

* `pack` tries a shortest cycle, then every other chordless cycle through a fixed point of it, then deletion of that point. Shortening any packing to induced cycles proves completeness. Each positive answer is checked for arc incidence and disjointness. All 4,096 four-point digraphs agree with direct disjoint-digon tests. A separate subset test on 160 oriented graphs compares the entire induced-cycle family and the three-packing decision. The redirect formula is tested on 1,192 contractions in 416 seeded general graphs with one or two fours.
* The center search is adversarial at the level of forced subgraphs. The packing search also checks 512 center hosts of orders 17–32, with the low row sending to the center and a label. Separately, on the 22-point circulant of steps \(1,2,7,9,16,17\) the verifier replaces row zero by \(1,7,16,22\), tries five labels including 1 for the new center 22, gives nonlabels other than zero an extra exit to 22 and iteratively drops unsupported arcs. It finds 47 oriented arc-dominated center hosts with all low exits doubly supported and every other degree at least five. All pack three. This family is allowed surplus exits.
* The terminal search plants both cyclic triples, outdegrees \(5,\ldots,5,4\), a forward DAG and a unique low sink. It checks 12 completions for each hit shape at each order 11–24, 336 total. Of these 164 have double support on every low exit. It checks the penultimate row, path to the sink and \(L+\ell=24\). All have a three-packing. These planted graphs need not have full arc domination. The independent small circulant search tests 750 strongly connected supported hosts of orders 7–16, 594 supported one-low and 534 supported two-low variants, with 24 one-low variants doubly supported. Every pruned variant packs three. Small supported no-three controls separately check 14 feedback pairs and 14 domination witnesses.
* `swaps` covers all 63 nonconstant-position masks. `root_checks` checks 837 two-full configurations of the three free cross pairs and nonempty root arrivals avoiding the second full vertex. It normalizes (3) to \(p=6,a=0,b=3\), varies six free cross pairs and the remaining two adjacencies to \(p\) over all three states, and checks root witnesses on every triangle through \(p\) and the cross restriction on all disjoint pairs. Only root masks \((I_X(p),O_X(p))=(44,1),(60,1)\) survive, in 561 and 373 cases. It checks the three rank ranges of a new high sink, the five-slot count at \(u\), all four-hit masks and all 72 ordered distinct pairs of \(2+2\) masks, split 36 each at intersections two and three. `pure_checks` verifies 4,644 loss tuples. These tests supplement the general arguments.
* `cover_checks` checks the triangle-cover degree counts and exhausts the possible internal pairs and outside contributions for (7). `payoff` includes 228 two-universal controls, checks (6) locally, and tests residual contractions, girth and ball properties. The small layer certificates and the profile enumeration are separate from those graph tests.

### Exact failed strengthenings and repairs

Rows are decimal masks with vertex 0 as the least significant bit. In a circulant, add each step modulo its order. All examples below are checked by `controls` or `payoff`. The low-degree labels of a reduced model need not meet the minimum degrees of a full host.

1. **Just one witnessed dominator per triangle does not force a center.** The Round 2 control `(194,580,81,7,265,28,560,100,133,276)` has pairwise intersecting triangles with no common point and no three disjoint cycles. The marked search retains the three-demand clauses of (1).
2. **Uniform demand two alone permits a spanning pure pair.** The oriented center model `(1056,2112,4224,768,0,10306,12420,8968,9249,9249,10306,12420,8968,31)` has center 13 and two universal predecessors on each triangle. The cycles \((6,7,8,5)\) and \((10,11,12,9)\) span the tails, and there is no third disjoint cycle. Section 2 excludes the spanning pair using the total losses allowed by the actual low row.
3. **Requiring only two on the unhit tails, apart from three on the mark, leaves open graphs.** Two exact examples with \(w=5\), center last, are `(32,576,6272,1280,0,8770,9480,8225,14468,9480,14468,8225,8225,31)` and `(32,4160,2176,1280,25088,36930,34948,34056,57872,32801,57872,34056,34948,32801,32801,31)`. Neither has a pure pair or three disjoint cycles. In both, the mark hits the center, label 1 and two tails of that label. The triangle using label 2 and tail 7 has only two dominators despite needing three. This is why the marked search raises demand when the final exit fills.
4. **The same center proof with two marked lows fails.** Use `(2592,4416,128,1024,0,69954,65668,66569,65668,69954,68129,69954,65668,65561,98313,0,31)`. The center is 16, labels \(0,\ldots,4\), dominators \(5,\ldots,12\) and marked fours 13 and 14 with distinct rows. Both lows hit \(16,0,3\). Triangles with label 0 or 3 have one dominator, and those with label 1 or 2 have three, exactly meeting the two-low deletion formula. Every dominator lies on a triangle. There is no pure pair or three-packing. Some other rows have insufficient degree and the host lacks full domination. Thus the local conditions alone do not settle \(e\ge2\).
5. **One low in-cycle does not replace the two-exception hypothesis at level two.** The oriented rows `(66,72,17,69,11,28,52)`, `(20,40,34,69,14,25,37)`, `(12,96,34,134,73,25,37,70)` and `(6,160,34,386,386,73,385,37,131)` each have minimum two, exactly three twos, an in-cycle at 0 and no disjoint pair. Even independence of the twos does not suffice. In the eight-point example give vertices 1 and 2 private blocks \(8,9,10\) and \(11,12,13\) respectively, using the construction of §3 with block size three. The independent twos are \(0,10,13\). This rules out that shortcut for two-low residuals.
6. **A legal swap alone need not preserve an acyclic complement.** At order 11 with steps \(1,2,3,5,7\) delete \(0\to1\). The triangles on \(238,579\) leave topological order \(10,1,4,6,0\) and sole sink 0. The replacement \(8\to0\to3\to8\) ejects 2, exposing \(4\to6\to2\to4\). This supported example lacks the no-three assumption and also has only one common predecessor on \(0\to3\). For a high-sink control, the order-11 steps \(1,2,3,6,7\) with triangles \(014,256\) allow sink 10 to replace 0, exposing \(7\to8\to0\to7\). Section 3 invokes no three after each exchange.
7. **The record's no-four premise matters for (5).** The order-15 steps \(1,2,3,4,5,6,8\) give the triangle \((0,1,7)\) with just one universal predecessor, 14. With steps \(1,2,3,4,8,16,32\) at 45 and 63, and \(1,2,4,8,16,32,64\) at 95, the induced cycles \((1,5,13,0),(3,7,15,31,0),(1,3,7,15,31,0)\) each have a single heavy row, respectively 42, 62 and 94, which actually hits the **whole** cycle. These examples meet the first alternative of (5). In the same respective hosts take \((0,1,5,37),(0,3,7,39,55),(0,1,3,11,75,79)\) instead. Each is a shortest cycle and the same sole heavy row now has exactly three hits, violating both alternatives of (5). All four graphs are oriented, strongly connected and arc-dominated, and have explicit four-packings returned by the verifier. Deletion plus the new one-exception theorem rules out the single three-hit examples in a failure.

## 8. Lean 4.35 formalization blueprint [McCuaig-free except the separate upper-bound input]

These are proposed modules under `DATG/Targets/BT/`. No Lean file was edited or checked in this study.

| Proposed module | Proof obligations |
|---|---|
| `K3OneException.lean` importing `DATG.Targets.BT.ExactK3` | State `bermond_thomassen_k3_one_exception` for a finite nonempty vertex type with decidable equality. Minimize over general failures before pruning. Use `bermond_thomassen_k3` and `bermond_thomassen_k2_two_exceptions` directly. Reprove the structural lemmas for a record with a marked four. Do not coerce this record to `MinCE`. |
| `K3OneExceptionCenter.lean` with the shared reduction facts factored out | Separate finite forced-arc states from embeddings into the host. Use an optional marked vertex for the first tree, then a finite label type and disjoint tail type with a label map. Prove the spanning-pair contradiction before exposing it as a rejection rule. Prove preservation of an embedding along one branch for every unmet demand and the minimal-cycle start lemma. Use kernel-checked finite folds or explicit proof trees with correctness theorems for the integer masks. A stored cycle need only certify its own arcs. |
| `K3OneExceptionPair.lean` | Use cyclic positions on two copies of `Fin 3`, the order of the induced complement, and finite-state repetition for high moves. Prove the two-full exclusion for arbitrary pairs, induction up to the first strong vertex, lexicographic minimization of \((q,r)\), and the two new pairs of §3. This replaces the uniform-five charges in `card_add_crossArcs_le_22` and `inDeg_sum_bound_three` for this task. |
| `K4OneException.lean` importing the theorem and `DATG.Targets.BT.AllKSevenAndHighGirth` | For `MinCEK4` prove (5), the two contraction alternatives and (6), then the cap sums and layer bounds. For the finite neighborhood checks prove pruning, normalization, topological relabeling and completeness of each extension rule. |
| `K4OrderProfiles.lean` | Parameterize (8) by a supplied three-point feedback theorem. Prove the selected-arc inequality with heads outside \(A\) before the monotone integer charge (9). Keep the imported intercyclic hypothesis out of the auxiliary and lower-bound modules. |

No custom axiom, placeholder or unchecked finite decision is proposed. The Python search is a reproducible mathematical certificate, with Lean certification still to be done. The surviving obstructions are the extra low-row patterns beyond §3 and the unrestricted seven-exit orders in the table.
