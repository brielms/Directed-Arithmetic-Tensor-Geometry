**STILL OPEN — unrestricted BT at \(k=4\). The baseline and this study give \(0\le e_{\rm gen}=e_{\rm ori}\le4\), with no positive allowance established. The surviving order envelope is \(18\le N\le90\) [Uses McCuaig 1993]. No counterexample found.**

# Directed Arithmetic Tensor Geometry · Astra 135 · BT4, Round 2

These are necessary outer bounds for `MinCEK4`. Neither an interval nor a transversal entry asserts feasibility. The two triangle parameters count a maximum disjoint family and a minimum vertex cover of the directed triangles. The feedback column is for all directed cycles. An **F** in the table means **[McCuaig-free]**, an **M** means **[Uses McCuaig 1993]**. All lower endpoints and triangle transversal bounds are F. Tags in the last two columns apply separately to the upper endpoint and the feedback bound.

| Girth | \(\nu_\Delta\) | \(\tau_\Delta\), both rounds | Round 1 order | Round 2 order | Feedback bound |
|---|---:|---|---:|---:|---:|
| 3 | 1 | 1 | 18–83 | **20–83 M** | 22 M |
| 3 | 1 | 2 | 18–83 | 18–83 M | 22 M |
| 3 | 2 | 2–5 | 18–58 | 18–58 M | 9 M |
| 3 | 3 | 3–8 | 18–54 | **18–53 F** | 9 F |
| 4 | 0 | 0 | 20–87 | **22–87 M** | 26 M |
| 5 | 0 | 0 | 24–90 | **26–90 M** | 29 M |
| 6 | 0 | 0 | 32–91 | **33–88 M** | 32 M |
| 6, all \(O(x)\) acyclic | 0 | 0 | 32–91 | **33–68 M**, also 33–89 F | 32 M |

The strongest changes on the auxiliary front concern entire configurations. For one low row, intersecting triangles must have a common vertex \(x\), and the low row must hit **both** \(x\) and some out-neighbor of \(x\). With disjoint triangles, for any positive number of exceptions through four, every starting pair admits a sequence of degree-five sink exchanges ending with **only low sinks**. For every auxiliary digon the graph left by deletion has girth at most five. These statements are F. In the auxiliary problem all these reductions apply after choosing a minimum-order general failure and pruning its rows. The proof below does not count the supplied Colab runs as certificates.

## 1. Hypotheses and dependencies

**Standing reductions [McCuaig-free].** Graphs are finite simple loopless digraphs. Write \(O(v),I(v)\) for open out- and in-neighborhoods, \(O(S)=\bigcup_{v\in S}O(v)\), and \(U(T)=\{v:T\subseteq O(v)\}\). A cycle is simple and directed. We freely identify it with its vertex set when taking intersections. A shortest cycle in an induced subgraph is induced, since any chord shortens it. A graph with no two disjoint cycles will be called intercyclic, allowing a DAG.

Use [AllKSevenAndHighGirth, lines 2823–2856](../../../../DATG/Targets/BT/AllKSevenAndHighGirth.lean) for the reduction to `MinCEK4`. We have strong connectivity, orientation, exactly seven exits per vertex, positive indegrees, a common predecessor for each arc (arc domination), no four disjoint cycles and \(15\le n\le129\). The record does **not** include order minimality. All BT4 theorems below hold for this record. Only the explicitly identified reversal observation needs global order minimality. The auxiliary minimum is a separate choice over general digraphs.

We take the two proved results of [ExactK3](../../../../DATG/Targets/BT/ExactK3.lean) as inputs. Minimum outdegree five forces three cycles, and minimum outdegree two with at most two rows of degree two forces two. Each application concerns vertex-disjoint cycles on a nonempty vertex set. For unchanged results see [Round 1, §§3–6](../astra134_bt_k4_siege_round1/report.md), in particular the order-17 quadratic certificate, the triangle cover tree, the order profiles and the feedback bounds. No inference from fractional to integral packing is used. The double-hit and feedback definitions in [FractionalGapRigidity](../../../../DATG/Targets/BT/FractionalGapRigidity.lean) have different hypotheses. A feedback set need only hit a cycle once.

**Local cycle tools [McCuaig-free].** Arc domination makes every nonempty \(I(v)\) have internal minimum indegree one. Choose a shortest cycle \(C_v\) there, with length \(l_v\). Thus \(l_v\ge g\) and \(\sum l_v\le7n\) at BT4. Every feedback set \(F\) has \(O(F)=V\) by meeting each \(C_v\). In an oriented arc-dominated graph every induced cycle \(K\) has a cycle in its external predecessors. This set is nonempty by dominating a cycle arc. If \(u\) there has no predecessor there, start with \(u\to k\in K\). A common predecessor must be the predecessor of \(k\) on \(K\). Dominating its arc to \(u\) forces its own predecessor to hit \(u\), and iteration gives a digon. The same proof works when a deleted set sends no arcs to \(K\) and the remaining graph is oriented. Indeed each common predecessor used points to \(K\). In particular, in the oriented no-three setting two disjoint induced cycles send arcs both ways, and in the no-four setting each member of a disjoint induced triple receives an arc from the other two together. In either setting the union of a maximum-size packing is a feedback set.

**Target count [McCuaig-free with a specified feedback set].** We recall the argument because two applications need its exact hypothesis. In an oriented intercyclic \(H\) of maximum outdegree \(d\ge3\), let \(M\) be acyclic and choose induced \(K_t\subseteq I_H(t)\) for \(t\in M\). For a feedback set \(X\) of size \(s\ge1\),
\[
 |M|\le (d-2)s+1.
\]
For \(T_p=\{t:p\in K_t\}\), take the earliest \(t\) in a topological order of \(M\) if the set is nonempty. The successor of \(p\) on \(K_t\) points to \(t\), so is outside \(T_p\). Thus \(|T_p|\le d_H^+(p)-1\) for nonempty \(T_p\).

If \(M\subseteq X\) we are done. Otherwise take the earliest \(y\in M-X\) in a topological order of \(H-X\). Assign \(y\) to any member of \(K_y\cap X\). Assign each other \(t\) to a point of \(K_t\cap K_y\cap X\) if possible. Otherwise choose an intersection \(q\) of the two cycles in \(H-X\) and assign \(t\) to the last point of \(X\) on \(K_t\) before \(q\). Its successor is at or before \(q\), hence earlier than \(y\) since \(q\to y\), and outside \(M\). The other points of \(K_y\cap X\) lose the assignment of \(y\), so have at most \(d-2\) assignments. If \(p\in X-K_y\) has \(d-1\), the assigned cycles start with the same unique successor outside the assigned targets. They coincide. At each subsequent common vertex the \(d-1\) targets are still exits, and a successor among them would give a chord from \(p\). This forces the one remaining exit through closure. Every vertex of this cycle \(K\) sends precisely to its successor and the assigned targets. At a point of \(K\cap K_y\) the exit to \(y\) forces \(y\in K\). Now \(y\) sends to all assigned targets, so \(K_y\) contains none of them by orientation. It must follow \(K\) around, impossible. Only the owner of \(y\) can have \(d-1\) assignments.

**Pair inequalities [Uses McCuaig 1993 in general].** The external input is W. McCuaig, *Intercyclic digraphs*, Contemporary Mathematics 147 (1993), 203–245, the feedback set bound three for intercyclic graphs, as used in Round 1 §2. Delete disjoint cycles \(A,B\) at BT4. In \(H=D-A-B\), the missed set \(M=V-(O(A)\cup O(B))\) is acyclic by the external predecessor argument and \(I(t)\subset H\) for \(t\in M\). Apply the target count with \(d=7\), handling acyclic \(H\) by \(M=\varnothing\). For three disjoint cycles we obtain
\[
 |M|\le16,\qquad 2n\le |O(A)|+|O(B)|+|O(C)|+48.                 \tag{1}
\]
Indeed the images cover and each exclusive part has size at most 16. **[McCuaig-free]** if the third cycle is a triangle for the pair in question, it is itself a three-point feedback set of \(H\). Thus both inequalities are F for a triple of triangles.

## 2. Auxiliary threshold and the actual degree dependencies

**Transfer and sharp ceiling [McCuaig-free].** For \(d=3,5\), prune to degrees \(d,d-1\). Give each base vertex \(v\) a private ordered block of \(d\) new vertices. Send \(v\) to the block instead of its old exits, and each block vertex to all old exits. For an old low row add the directed chain through its block. This is oriented. Each cycle using a block enters from its base and exits to an old neighbor. Contracting the passages preserves disjointness, and conversely each old transition lifts via the first block member. Exactly the last member of each low block is low. Hence the unit-exception thresholds agree in the two categories. The bidirected complete graph of order \(d\) and its lift of order \(d(d+1)\) witness the ceiling \(d-1\). Thus the oriented two-cycle threshold is **exactly two**. With arc domination and positive indegrees, orientation alone already gives two cycles by §1, with no degree-two cap. At level three the lower bound used here is still zero.

**Minimum auxiliary failure [McCuaig-free].** Fix a failed budget \(1\le r_0\le4\), minimize order among general failures with at most that many degree-four vertices and minimum outdegree four, then prune to four or five. Let \(r\) be the actual positive number of fours. A source can be deleted. On \(u\to v\) outside a digon, delete \(u\) and redirect each incoming arc to \(v\), coalescing duplicates. Every row except \(u\) loses exactly the indicator of being a common predecessor. At most one redirected arc is used by a packing and it lifts through \(u\). Thus every such arc is dominated. Moreover a low tail forces **two common predecessors or a low common predecessor**. Otherwise its removal pays for the only new low. For \(r=1\) this forces two on every arc leaving the low vertex.

Deleting a digon leaves minimum outdegree two. At least three outside low rows hit both ends by the two-exception theorem. This dominates its arcs as well. Two disjoint digons would have two common low hitters \(s,t\) sending to all four ends. The remaining graph is a DAG, so \(I(s)\) contains a cycle meeting an end \(p\). The digon \(ps\) then needs three low hitters with neither \(s\) nor \(t\) eligible, impossible. This proves all the digon preliminaries used below.

For oriented failures \(n\ge11\) by \(n(n-1)\ge10n-2r\) and \(n\ge5\). A vertex \(z\) dominating a cycle \(T\) lies on a triangle \(z\to u\to w\to z\) with \(u\in T,w\notin T\). Shorten \(T\), and apply the two-way arc property to it and \(C_z\). In the absence of triangles every \(O(z)\) is therefore acyclic. A source in \(O(z)\) cannot be a selected target \(y\) with \(z\in C_y\), because the successor of \(z\) would point to \(y\). This gives \(4n\le\sum l_y\le4n-r\), impossible.

For every triangle \(T\), either a low vertex dominates it or
\[
 |U(T)|\ \ge\ 3-\#\{w\text{ low outside }T: |O(w)\cap T|=2\}.        \tag{2}
\]
Otherwise \(D-T\) satisfies the two-exception theorem. In particular for one low \(w\), a triangle containing \(w\) needs three dominators, as does any triangle hit at most once by \(w\). When \(w\) dominates one of two disjoint triangles it hits the other at most once.

**Bounds with external input [Uses McCuaig 1993].** For \(A\) a triangle in the oriented case or a digon in the other case, \(D-A\) is oriented and intercyclic. As in §1 the missed set is acyclic, and the target count gives \(n\le |O(A)|+10\), hence 25 or 20 respectively. The exclusions in §§3–5 do not use these ceilings.

### Audit of the proof in ExactK3 [McCuaig-free]

The line numbers refer to the inspected [Lean file](../../../../DATG/Targets/BT/ExactK3.lean). This table records which dependencies survive replacing exact fives by fours. The proofs below replace only the steps explicitly stated.

| Lines | Degree dependence |
|---|---|
| 1031–1153 | The deletion calculation uses five to get three universal predecessors. Replace it by (2). The witness triangle and two-way arc arguments use orientation, domination and no three. |
| 1191–1321 | Acyclic out-neighborhoods and the source omission are structural. The handshaking equality uses fives. Positive \(r\) gives the strict contradiction above. |
| 1322–1606 | Three heavy rows on a four-cycle use the exact deletion degrees. Unique predecessor counting and Property C use the earlier equality and a third-cycle contradiction. At BT4 a third cycle is allowed. |
| 1642–2185 | The four-chain contradiction uses intersection only. Lines 1757, 1971, 2061 and 2077 extract respectively three, two, one and one dominators. The witness calls at 1782, 1993, 2063 and 2081 survive. Section 3 replaces the whole chain argument for one low. |
| 2203–2355 | Membership of a dominator in \(Y\), the triangle vertices, survives. For \(t\) universal predecessors the corresponding lower bounds at a triangle vertex are \(t+1\) in \(Y\) and at least \(t+2\) globally. For the latter, if only the predecessor on the triangle and those \(t\) vertices enter, the triangle predecessor has no internal exit, and an in-cycle of dominators cannot receive from the triangle. The bound three inside \(Z\), the dominators, and \(|Y|\ge9\) used uniform \(t=3\). |
| 2356–2589 | Lines 2400 and 2447 use an upper bound five, but equality at 2415–2424 needs the lower bound three on \(Z\). Reverse packing at 2482, the two witness counts at 2527–2528 and the indegree at 2552 require new justification. |
| 2636–3035 | At 2695, 2717 the exact identity becomes \(L+\ell=24-r_X\) for the six roots. The topological setup survives. The five/four lower bounds at 2825–2826, 2858, 2870, 2887 and the use of nine triangle vertices do not follow uniformly. Thus \(n+\ell\le22\) is not imported. |
| 3036–3298 | At 3061–3065, 3123–3127 both the lower charges on \(Y\) and total \(5n\) change, the latter to \(5n-r\). The one missed root at 3195 needs a high sink. |
| 3299–4514 | The cross-arc step needs the high setup and the order bound. The three-dominator extractions at 3392, 3507, 3753, 3851, 4021, 4119 and 4297 are conditional on the relevant triangle. Ranking survives, while the 13-, 15-, 16-vertex and indegree charges depend on those extractions. Equality at 4241–4293 is unavailable. The lower bound five at 4364 is no longer guaranteed, 4426 needs the triangle indegree upgrade, and the final upper bound five at 4451 survives. |

## 3. One low row and intersecting triangles

**Theorem [McCuaig-free].** In an oriented minimum auxiliary failure with \(r=1\), pairwise intersecting triangles have a common vertex.

Here is a complete finite witness proof, independent of the order of the host. Keep only required arcs, discard a reversal, a loop or more than five exits (four at the marked vertex), and recompute **all** cyclic triples, including incidental ones. Two disjoint triples reject the branch. For each vertex still common to all triples require a triple avoiding it and meeting all current triples. Try both orientations and at most two fresh vertices in consecutive order. For a triple with too few known dominators require another one \(z\), old or fresh, and a witness \(z\to u\to w'\to z\) with \(u\) on the triple, \(w'\) old or fresh. Add all three arcs from \(z\) to the triple too. No already counted dominator is required to exhibit a second witness.

* If every triple has at least two dominators, start at \(012\) in cyclic order, with demand two everywhere.
* Otherwise a triple with fewer than two must be dominated by the low vertex by (2). Mark it 3, normalize the triple to \(012\) and its witness to \(3\to0\to4\to3\). Use demand zero when 3 is already a dominator, three if 3 belongs to the triple or already has more than two forced exits outside it, and two otherwise. In this last case a new dominator may be 3, after which the demand becomes zero.

Choose a requirement with the fewest distinct children, breaking ties by common vertices then triples in increasing minimum vertex and cyclic traversal order. A requirement with no child refutes the state. A state without requirements is an open leaf and fails the certificate. Each step extends an embedding in any putative failure, since the missing witness can be renamed with the next unused labels. Thus checking all reached states, without truncation or an assumed bound on fresh labels, is sufficient. `intersecting` memoizes exact tuples of integer row masks.

| Start | Number of states at each occupied order, in increasing order | Total | Open leaves |
|---|---|---:|---:|
| Unmarked, orders 3 and 5–11 | 1, 3, 9, 84, 117, 90, 51, 9 | 364 | 0 |
| Marked, orders 5–18 | 1, 4, 25, 71, 98, 130, 74, 274, 263, 248, 694, 3293, 1546, 164 | 6885 | 0 |


**Common-center restriction [McCuaig-free].** Suppose all triangles contain \(x\). Put \(A=O(x)\) and let \(Z\) be the vertices dominating some triangle. Write \(w\) for the low vertex. Then \(w\to x\) and \(O(w)\cap A\ne\varnothing\).

Suppose one condition fails. Then \(w\) dominates no triangle, so \(w\notin Z\). Every \(b\in Z\) lies on a triangle by §2 and points to \(x\), hence has at least one label \(a\in A\) with \(a\to b\). Here \(Z\) is nonempty by (2). Call the number of such labels \(m_b\). For each such label take demand 3 if \(w\) is on the triangle or hits it at most once, and 2 otherwise. Let \(h_b\) be the maximum and fix a maximizing label. Set \(s=|Z|,\ H=\sum_b(3-h_b)\). Then \(H\le3\). If \(w\not\to x\) it needs an exit to a label as well as each weak \(b\). If \(w\to x\) and misses \(A\) it has only three remaining exits. Every maximizing demand is met by vertices of \(Z\), so \(d^-_Z(b)\ge h_b\).

In fact \(d^-_D(b)\ge h_b+3\). In \(I(b)\) there is no \(x\), so a shortest cycle has length at least four. If it contains the chosen \(a\), at most one chosen dominator lies on it, by inducedness. If it misses \(a\), the only possible violation is \(h_b=3\), indegree five, and a four-cycle of the three dominators and one more vertex \(q\). The triangle must send to this cycle, necessarily to \(q\). The arc \(a\to q\) would give a triangle off \(x\) with the successor of \(q\), so \(x\to q\). But the triangle \(x,q,b\) has at most one dominator, the predecessor of \(q\) on that four-cycle. This contradicts (2).

Put \(W=V-(Z\cup A\cup\{x\})\), \(q=\sum_b(d^-_Z(b)-h_b)\), \(D_A=\sum_{z\in Z}(|O(z)\cap A|-1)\), and \(E=|E(Z,W)|\). Every \(z\) hits \(x\) and at least one label. Counting the five exits gives
\[
 q+D_A+E=H,\qquad 2\sum_b(m_b-1)\le q+2D_A.                  \tag{3}
\]
For the second inequality count triples \(z\to a,b\), \(a\to b\). Beyond the first label per \(z\), an extra label has at most two exits of \(z\) into \(Z\) to pair with. The demand at \(b\) is at least \(h_b+2(m_b-1)\).

There are two disjoint cycles in \(Z\). Otherwise the reversed two-exception theorem implies exactly three vertices \(b\) have internal indegree two, exhausting all weak vertices. On each of their six incoming arcs \(z\to b\) there must be a common successor \(c\) in \(Z\) of indegree at most three. Indeed reverse-contract \(b\) into \(z\) as in §2. If all collisions cost only vertices of indegree at least four, the two remaining exceptions are allowed. The contracted reverse is nonempty by orientation and minimum indegree two. Now \(c\) has exactly its demand, whether weak or strong. Both \(b,z\) therefore hit its chosen label, different from the label of \(b\), which points to \(b\). Also \(z\) hits the label of \(b\). Such \(z\) spends two exits on labels and has at most two exits in \(Z\). It cannot serve two exceptional arcs, since each would need the other head as common successor, a digon. Six distinct extra label exits contradict (3).

The two cycles in \(Z\) form a feedback set. Thus every member of \(W\) receives from \(Z\), so \(|W|\le E\). Sum the global indegree bound on \(Z\), using \(x\not\to Z\) and (3), to obtain
\[
 2s\le q+\sum_b(m_b-1)+5|W|\le5H\le15.
\]
But \(Z\) is triangle-free and the two cycles need at least eight vertices. This proves the restriction.

**Another necessary condition [McCuaig-free].** If \(w\) dominates no triangle in the common-center case with one exception, some \(a\in A\) has \(d^-_{D-x}(a)\le3\). Otherwise \(F=D-x\) has minimum indegree four since for each vertex outside \(A\) its whole in-neighborhood avoids \(x\) and has a cycle. All triangle tails \(b\to x\) have indegree at least five by the preceding local proof with demand at least two. For \(b\in Z\) and a label \(a\to b\), reverse \(F-\{a,b\}\). Its minimum outdegree is two or more and it has no two cycles. Thus at least three rows have degree two, necessarily common successors of \(a,b\) outside the triangle tails. Besides these and \(x\), \(b\) has at most one exit to \(Z\), contradicting \(d^-_Z\ge2\) on summation.

**Extension to other budgets [McCuaig-free].** The unmarked tree also applies at any other budget in the oriented reduction if each triangle actually has two or more dominators. Thus a pairwise intersecting family with no common vertex at \(r=2\) requires a triangle either universally dominated by a low row or hit twice by each of the two outside low rows, by (2).

## 4. Disjoint triangles and recurrent exchanges

**Theorem [McCuaig-free].** In an oriented auxiliary minimum failure with \(1\le r\le4\), start from any ordered pair of disjoint triangles. Whenever the complementary DAG has a degree-five sink, perform the following exchange. Every sequence ends at a pair for which all complementary sinks have degree four.

Keep six cyclically labeled positions, three on each triangle. A high sink \(z\) points to five roots. The sixth \(u\) points to \(z\) by the feedback property. Replace the successor \(v\) of \(u\) in its triangle by \(z\). This is a triangle because \(z\) hits the predecessor of \(u\). The new occupant of position \(i\) points to the old occupant and all four retained roots other than the preceding position. These are **all five** of its exits. This is the high-sink step of the Lean setup with the position labels retained.

Suppose a sequence repeats a state. Repeat the intervening moves periodically. Let \(P\) be the vertices in fixed positions and \(W\) all occupants of changing positions over this period. Each \(w\in W\) entered during the period, has degree five and sends only into \(P\cup W\). In each changing position the sequence of replacements, read backwards, gives a positive closed walk on its occupants, hence a directed cycle. Both triangles must change. Otherwise a cycle of occupants on the changing side points in full to the stationary triangle and cannot receive from it, violating §1.

A changing position immediately after a fixed \(p\) has occupants receiving from \(p\). Every other changing position has occupants pointing to \(p\) at their entry. Thus this position's occupant set is disjoint from every other such set, even allowing movement between positions over time. We now check all possibilities.

* With no fixed positions, \(W\) has minimum outdegree five internally, contradicting exact BT3.
* With a fixed position there is at least one changing position immediately after a fixed one. Its cycle and a cycle of occupants in a changing position on the other side are disjoint. Hence every vertex receives from \(W\), so \(V=P\cup W\).
* If one triangle has two fixed positions, the fixed vertex followed by a fixed vertex receives from all of \(W\). It can send only to the at most three other fixed vertices, impossible.
* If both triangles have one fixed position, take the two cycles in their respective following positions and any third changing position's cycle. They are mutually disjoint.
* If just one position is fixed, delete it and the entire occupant set of its following position. Each remaining occupant at entry had at most two exits to the deleted vertices, by the position disjointness just proved. The nonempty remainder has minimum outdegree three, yielding two cycles there in addition to the deleted one.

Thus repetition is impossible. Finiteness and \(n>6\) give the claim. In particular for \(r=1\) at the terminal pair the unique sink is \(w\), every nonroot reaches it inside the DAG, and all four exits of \(w\) belong to the six roots. The two missed roots include at least one predecessor of \(w\). Each of the four exits must have two common predecessors with \(w\) by §2. These conclusions do not guarantee a legal further triangle exchange.

**Order [McCuaig-free].** For a feedback set \(X\) with topologically ordered complement \(R\), mark each active root's first exit to \(R\). If \(c\) roots point to \(y\in R\) and \(f\) marks arrive there, then \(c\ge1\) and \(3(c-1)\ge2f\). When \(c=f\) an in-cycle at \(y\) must lie entirely in \(X\), since a mixed cycle uses a root exit to an earlier vertex pointing to \(y\). Otherwise \(c-1\ge f\). This proves the inequality, with equality only at \((1,0),(3,3)\). For two triangles let \(\ell\ge2\) count cross arcs, \(r_X\) count low roots, and \(j\) count inactive roots. The number of exits to \(R\) is \(24-\ell-r_X\), and \(4j-\min(j,r_X)\le\ell\). Consequently
\[
 n\le 30-\ell-r_X-\lceil 2(6-j)/3\rceil\le24.
\]
In particular the auxiliary disjoint-pair branch does not need McCuaig for an order ceiling below 25.


## 5. Every digon leaves a short cycle

**Theorem [McCuaig-free].** Delete **any** digon \(A\) in a minimum auxiliary failure through four exceptions. Then \(H=D-A\) has girth \(h\le5\), including when other digons meet \(A\).

Here \(H\) is oriented, intercyclic and has minimum outdegree two, with three or four degree-two vertices. Put \(X=O_D(A)-A,\ M=V(H)-X,\ q=|X|\le8,\ m=|M|,\ N=m+q\). As in §1, \(M\) is acyclic and for each \(t\in M\) there is an induced cycle \(K_t\subseteq I_H(t)\).

Suppose \(h\ge6\). Then \(M\ne\varnothing\) by the eight-vertex calculation in §7 (smaller orders can be padded by new sources sending two exits into the old graph). For \(t\in M\) let \(B_i\) be the **closed** forward ball in \(H\), starting with \(\{t\}\). Through radius \(h-2\) it avoids \(K_t\) by girth, so lies in the DAG \(H-K_t\). In one topological order the last vertex of each \(B_i\), \(0\le i\le h-3\), sends all its exits to \(B_{i+1}-B_i\). Hence
\[
 N\ge h+1+d^+_H(t)+2(h-3)\ge3h-3,\qquad m\ge7.
\]
A row \(p\) occurs in at most \(d_H^+(p)-1\) selected cycles by §1, and in \(M\) at most once per later index. Consequently
\[
 hm\le4q+\sum_{i=0}^{m-1}\min(4,i)=4N-10.
\]
For \(h\ge7\) this gives \(m\le7\) while \(N\ge18\) forces \(m\ge10\). For \(h=6\), \(m\le11\). Equality requires \(q=8\) and no loss at any row. Only the last two positions of \(M\) can then have degree two, impossible. Thus \(15\le N\le18\).

In \(M\), \(d^+_H(t)\le N-13\). At 15 all \(m\ge7\) vertices would be low. At 16 we would have \(6m\le4q+2m-3\) with \(m\ge8\). At 17, or 18 with all \(M\)-degrees at most four, we would have \(6m\le4q+3m-6\) with \(m\ge9\). Both inequalities are impossible. Thus \(N=18,q=8,m=10\), and some \(t\in M\) has degree five.

Equality in the ball count gives successive fresh layers of sizes \(5,2,2,2\). For \(i=1,2,3\) the last vertex \(x_i\) of \(B_i\) has degree two and sends to both vertices of the next layer. Each layer follows the entire previous ball, since its last vertex points to all of that layer. For \(i=2,3\) the other layer vertex \(y_i\) has degree at most three, with possible exits only to \(x_i\) and the next layer. The occurrence count has slack \(4N-10-6m=2\). All \(x_i\) must be in \(M\), as membership in \(X\) would lose three. At most one of \(y_2,y_3\) is in \(X\), at cost two. In the order of \(M\), \(x_1\) precedes \(x_2,x_3\) and both \(y_i\) that are in \(M\), by the layer arcs through \(x_2\). If both are in \(M\), \(x_1\) alone loses three. Otherwise it loses at least two in addition to the cost in \(X\). This contradiction finishes the proof.

**Additional restrictions [McCuaig-free].** A shortest \(H\)-cycle \(C\) can be chosen so every \(t\in M-C\) hits it at most once. Maximize \(|C\cap M|\), then prefer earlier members of \(M\) lexicographically. Since \(K_t\) meets \(C\), some \(u\in C\) points to \(t\). By shortestness only the next two positions after \(u\) can be hit. If both are hit, replace the successor of \(u\) by \(t\). If that successor was in \(M\) the arc from \(t\) places it later, so either objective improves. The graph \(H-C\) is a nonempty DAG by minimum degree two. Every sink therefore belongs to \(X\). For a unique digon with \(r=3\) all lows hit both ends and are outside \(X\). Thus a sink has at least four \(H\)-exits, forcing \(h=4\) or 5. In general \(C\) is a feedback set of \(H\), so \(n\le10+3h+1\le26\) without McCuaig.

When \(r=3\), the union of all digon endpoints has size at most three. Each of the three lows points to every endpoint and is outside that union. Four endpoints would give identical low rows. In fact adding \(x\to y\) between two such low twins in \(H\) leaves only two degree-two exceptions, giving two cycles. The one using \(x\to y\) shortcuts past \(y\) using the identical exit, a contradiction. More generally one may minimize \(r\) first and then order to exclude identical low rows directly in the auxiliary graph by the same addition and shortcut. This last choice of minimality is explicit.

## 6. Consequences at seven exits

**Three triangles [McCuaig-free].** Let their union \(X\) be the feedback set, \(\ell\) the cross-arc count, \(R=V-X\). Each triangle receives from the others, so \(\ell\ge3\). At most \(\lfloor\ell/6\rfloor\) roots are inactive. The first-mark argument of §4 gives
\[
 n\le63-\ell-\lceil2(9-\lfloor\ell/6\rfloor)/3\rceil\le54 .
\]
Equality at 54 requires \(\ell=3\), nine active roots, and all arrivals of types \((1,0),(3,3)\). The three marked triples partition \(X\) into directed triangles. If any is mixed, at least two are mixed, each needing at least two cross arcs, impossible. Thus each original triangle sends its three first exits to a single vertex, different for the three triangles. All other arrivals are private. Each triangle receives exactly one cross arc. Choose one sending at most one, say \(A\). Two of its own vertices are missed by the other triangles, and at least \(18-1-2=15\) different vertices of \(R\) are reached exclusively from \(A\). This contradicts the F version of (1). Thus \(n\le53\).

**Contraction after cycle deletion [McCuaig-free].** For any induced cycle \(C\), write \(h_p=|O(p)\cap C|\) on the outside. The residual degrees are \(7-h_p\). A failure requires at least one \(h_p\ge3\). Here is a further unconditional test. If exactly one row \(x\) has \(h_x\ge3\), then for **each** \(v\in O(x)-C\) there is a common predecessor \(p\notin C\) of \(x,v\) with \(h_p=2\). Otherwise contract \(x\) into \(v\) in the remainder. Every collision costs a row of degree at least six, leaving minimum five. The graph is nonempty since \(v\) survives, so BT3 lifts and combines with \(C\). In particular a triangle with a single universal predecessor needs such witnesses covering its four remaining exits. This uses no minimality of \(D-C\).

**Iterated contraction [McCuaig-free].** In the same unique-heavy case set \(G=D-C\), fix any remaining exit \(v\) of \(x\), and start \(P_0=\{x,v\}\). To \(P_j\) add simultaneously all outside vertices \(p\) with
\[
 |O_G(p)-P_j|+\mathbf1_{O_G(p)\cap P_j\ne\varnothing}<5 .
\]
Write \(P\) for the final set. Necessarily
\[
 |O_G(v)\cap P|\ge 3-h_v,\qquad
 \text{there are at least }g-2\text{ nonempty addition rounds}.
\]
Indeed every added vertex has at least two exits into the old set, hence a path to \(x\) avoiding \(v\) of length at most its addition round. Collapse \(P\) to \(v\), keeping only \(v\)'s own exits outside and merging all entrances. Each other remaining row has at least five exits by termination. A cycle using the collapsed point lifts by entering at an original target in \(P\) and following a simple path inside to \(v\). No other packed cycle uses the set. Thus the root must have fewer than five surviving exits, proving the first inequality. It cannot hit \(x\) directly by orientation. Each of its internal exits therefore closes a cycle back through \(x\to v\), proving the second. In particular, the single-heavy alternatives at girths four, five and six need growing chains of collisions. The direct test in the previous paragraph is the first round of this argument.

For a triangle \(T\), all deficits are units and their number is \(|U(T)|\). A future proof of \(e\ge e_0\) would give \(|U(T)|\ge e_0+1\). For general induced cycles the correct implication is that some row has at least four hits **or** there are at least \(e_0+1\) three-hit rows. A unit-exception result alone gives no combined deficit budget for deeper losses. We have no positive \(e_0\) to insert into the Round 1 triangle-pair certificate. Orders 18 and 19 remain in girth three, with the common-vertex exclusion in §7. Neither transversal branch at triangle packing number one is eliminated outright.


## 7. The lower endpoints in girths four through six

**Small-neighborhood certificates [McCuaig-free].** On seven vertices any triangle-free orientation with minimum outdegree two is exactly two-in, two-out. Prune to two and fix the exits of 0 as 1 and 2 by relabeling. For each next row choose any two distinct nonloop exits not creating a digon or a triangle on assigned arcs. The 48 leaves all have indegrees two, and each missing ordered pair has a reverse path of length two, forbidding any restored arc. This is `seven`. On eight or fewer vertices girth at least five forbids minimum outdegree two. For eight, use the same procedure forbidding a reverse path of lengths one through three, as in `eight`. Counts by assigned depth are \(1,1,15,200,2700,25542,121067,12828,0\). Any cycle first created uses the newly assigned row, so the tests are exhaustive. Smaller graphs can be padded by new sources.

**Triangle-free order [McCuaig-free].** In fact any seven-out-regular orientation of girth at least four has \(n\ge22\). Write \(M(v)\) for the nonneighbors of \(v\), of size \(n-8-d^-(v)\). Every \(i\in O(v)\) sends only to \(O(v)\cup M(v)\). Some internal row has at most two exits since otherwise it is a regular tournament containing a triangle. Thus \(|M(v)|\ge5\), giving \(n\ge20\) and maximum indegree at most eight if \(n\le21\).

Suppose \(n\le21\) and \(|M(v)|=5\). The seven-point certificate forces exactly two internal exits at every \(i\in O(v)\), and all five nonneighbors are hit by every such \(i\). If one \(i\) has indegree at least seven, every member of \(O(i)\) has an internal exit since \(|M(i)|\le6\). In particular each vertex of \(M(v)\) sends inside \(M(v)\), since it cannot point back into \(O(v)\). They already receive seven arcs each, so this forces indegree eight at all five, exactly one internal exit each and \(n=21\). For an internal arc \(y\to y'\), both ends have six exits into the eight vertices of \(I(v)\). Thus \(y'\) has at least four exits inside \(O(y)\), contradicting the seven-point certificate at \(y\). We conclude every exit of \(v\) has indegree at most six. At 20 all indegrees would be seven, impossible. At 21 the vertices of indegree eight must all send seven arcs to the low-indegree set of capacity at most six per vertex. There are at least as many eights as lows by the degree sum, excluding any eight.

It remains to exclude a regular graph at 21. If \(i\in O(v)\) has just one internal exit, then it hits all six nonneighbors of \(v\). Its seven incoming arcs require some \(p\in I(v)\) sending to it, since at most five can come from \(O(v)\), one from \(v\), none from \(M(v)\). Such \(p\) cannot receive from \(M(v)\) by triangle-freeness, nor from \(O(v)\) or \(v\). This leaves only six possible predecessors in \(I(v)\). Zero internal exits are impossible by size. Thus all \(O(v)\) are two-regular, and by reversal so are all \(I(v)\). Now every \(i\in O(v)\) hits five of the six nonneighbors and receives at most one arc from them. It still needs an incoming arc from some \(p\in I(v)\). Such \(p\) can receive at most one from \(M(v)\) and two from \(I(v)\), again impossible.

**One vertex hitting all triangles [McCuaig-free].** In fact for \(3\le d\le6\) a triangle-free orientation of minimum outdegree \(d\) needs at least \(3d+1\) vertices. Prune to exactly \(d\). In each \(d\)-point out-neighborhood some row has at most one internal exit. Otherwise pad to seven with new sources of degree two, contradicting the seven-point certificate since a new source has indegree zero. Thus each vertex has at least \(d-1\) nonneighbors. Order at most \(3d\) forces equality and indegrees all \(d\). In \(O(v)\) a vertex \(i\) of internal degree one sends to all \(d-1\) nonneighbors of \(v\), so it must receive from some \(p\in I(v)\), as only \(d-2\) other internal vertices and \(v\) are available otherwise. This \(p\) can receive only within \(I(v)\), impossible. Deleting a triangle cover of size \(s=1,2\) leaves minimum outdegree \(7-s\), giving \(n\ge22-2s\). In particular orders 18 and 19 cannot have a common triangle vertex.

**Ball bounds [McCuaig-free].** Exclude the center from the directed balls \(B_j^\pm(v)\). Opposite balls are disjoint if their radii sum to less than \(g\). The backward two-ball contains \(C_v\) and its external predecessor cycle. Let \(v\) have maximum indegree \(d\ge7\), with \(g=5,6\). The graph on \(I(v)\) has a vertex of internal indegree at most 1 for \(d\le8\), at most 2 for \(9\le d\le10\), and at most \(\lfloor(d-2)/2\rfloor\) thereafter. For the middle assertion, reverse and prune a putative minimum three to three. At a vertex of indegree at least three the three exits induce a DAG with a sink, giving at least six vertices in the forward two-ball. The opposite two-ball has at least three, so order is at least ten. Equality forces all indegrees three by the same argument at a maximum. Reversal gives at least six in the backward ball too. The last assertion follows from orientation and exclusion of regular tournaments. Hence
\[
 |B^-_2(v)|\ge d+\max(0,\delta^- - \text{internal bound})\ge g+7,
\]
using \(\delta^-\ge g\) and regularity when \(d=7\). Every forward two-ball has at least 13 vertices by the eight-point certificate on the seven exits. This proves \(n\ge26\) at five.

At six, every forward three-ball is intercyclic by the opposite two-ball. If the forward two-ball has at least 14 vertices, some row in it has at most two internal exits, so at least five more appear in the three-ball. None can go back to the center. If it has size 13, each of the seven first neighbors has internal outdegree at least one among them. Take a shortest cycle there, length six or seven. On a seven-cycle all seven send to the entire second layer of six. On a six-cycle at most two cycle vertices can hit the extra first neighbor, since it sends back to the cycle and girth confines its cycle predecessors to two consecutive positions. All other cycle vertices send to the full second layer. No second-layer vertex can point to the cycle, since from each cycle vertex a full sender is reached within two steps. Nor can it point to the extra vertex, since that vertex reaches a full sender within three steps. Either return would give a cycle of length at most five. In the six-point second layer some row has at most one internal exit, so the third layer adds at least six. Thus \(|B^+_3(v)|\ge19\) throughout and \(n\ge33\).

## 8. Girth six, including mixed neighborhoods

**Local path structure [McCuaig-free].** Call a vertex active in this section if its out-neighborhood contains a cycle, and let \(a\) count the other vertices. At an active \(x\) take an induced cycle \(A=(a_i)_{i\bmod m}\subseteq O(x)\), \(m=6\) or 7. Put \(U=O(A)-A\). It is a DAG, since the forward three-ball cannot contain two disjoint cycles. For each active \(a_i\), choose an induced cycle \(B_i\subset O(a_i)\). It meets \(A\) exactly at \(a_{i+1}\), since it must meet \(A\) and this is the only possible hit. Removing that vertex leaves a directed path \(Q_i\subset U\), starting at \(z_i\). The \(B_i\)'s pairwise intersect inside \(U\). For consecutive active indices \(i,i+1\), the intersection is exactly \(z_i\), since every member of \(B_{i+1}\) receives from \(a_{i+1}\) and \(B_i\) is induced.

Let \(b\) count consecutive active pairs and \(S\) be the indices incident to such pairs. Assume \(b\ge2\). All pair starts \(i\) have the same \(z_i=z\). Here are the detour details. For distinct active \(j,k\) and \(p\in Q_j\cap Q_k\), use \(a_j\to p\), follow the suffix of \(Q_k\) to \(a_{k+1}\), then return on \(A\) to \(a_j\) (possibly a zero-length return). This cycle skips the \(A\)-vertices \(a_{l+1}\) for \(l\) in the forward half-open interval \([j,k)\), with the convention that when \(k+1=j\) it keeps only \(a_j\). It must meet every \(B_l\) since it lies in the forward three-ball.

For pair starts \(i,j\) with disjoint pairs, use the detour from \(i\) to \(j+1\). It must meet \(B_j\) along \(Q_{j+1}\), thus at \(z_j\), giving \(z_i\le p\le z_j\) in the DAG order. Interchange the starts for equality. For overlapping pairs \(i,i+1\) use the detour from \(i\) to \(i+2\) to get \(z_i\le z_{i+1}\). The reverse inequality follows since \(Q_{i+1}\) contains \(z_i\). Consequently all \(Q_j,\ j\in S\), contain \(z\).

Write \(P_j\) for the portion of \(Q_j\) strictly after \(z\). These portions are disjoint. Fix a pair \(i,i+1\). A detour from any other \(j\ne i+1\) through a common point after \(z\) into \(Q_{i+1}\) would skip \(a_{i+1}\) and miss \(B_i\), since \(Q_{i+1}\cap Q_i=\{z\}\). Thus \(P_{i+1}\) meets no other portion. For two other portions meeting after \(z\), use the direction of the detour whose skipped interval contains \(i+1\). This misses \(B_{i+1}\), also impossible.

For \(v\in P_j\), no exit in \(U\) leads to \(z\) or to any prefix before it. An exit into \(P_k\) or to \(a_{k+1}\), with \(k\in S\) different from \(j\), is impossible if some \(l\in S\) lies strictly between \(j,k\) in forward order. Use the detour \(a_j\to v\), that exit and the corresponding suffix and return. It misses \(B_l\) by disjointness of portions and acyclicity of \(U\). Thus \(O(v)\) meets at most two of the \(B_k\) indexed by \(S\). As \(|S|\ge3\) and \(O(v)\subseteq B^+_3(x)\), \(O(v)\) is acyclic. Each pair start contributes at least four such vertices. Also if \(|S|>m-4\), \(z\) cannot send to \(A\). Indeed each \(a_j\), \(j\in S\), sends to \(z\), and a hit \(z\to a_k\) requires forward distance at least four from \(a_k\) to \(a_j\), allowing only \(m-4\) positions. Thus \(O(z)\) is then acyclic as well, being in the forward three-ball off \(A\).

**Population bound [McCuaig-free].** If \(n\ge86\), then \(a\ge18\). Suppose \(a\le17\). For at most two inactive vertices on \(A\), the binary cyclic masks always give \(b\ge2,\ |S|>m-4\). With at most one inactive vertex, the count \(m-r+4b+1\) is at least 18, where \(r\) counts active vertices on \(A\). These elementary checks over both lengths are in `population`. Hence every active vertex hits at least two inactive ones. Each with exactly two also hits at least two active vertices which themselves hit at least **five** inactive ones, namely the pair starts hitting \(z\) and their own four or more path vertices.

Let \(L,J\) count active rows with respectively exactly two and at least five inactive exits. Inactive vertices receive at least \(3(n-a)-L+2J\) arcs. The \(J\) vertices receive at least \(\max(6J,2L)\), and the other active vertices at least six each. Therefore
\[
 2n-9a\le L-2J-\max(0,2L-6J)\le (L+J)/4\le(n-a)/4 .
\]
The middle inequality follows by splitting at \(L=3J\). This implies \(n\le5a\le85\). Finally the source omission of §2 at every inactive row gives \(\sum l_y\le7n-a\).


**Elimination above 88 [Uses McCuaig 1993].** Suppose \(89\le n\le129\). There is a local six-cycle \(A\) by the population bound, with \(|O(A)|\le37\) since all six rows share its target. Choose \(B=C_y\) of least length \(b\) over \(y\notin O(A)\). It avoids \(A\), and \(|O(B)|\le6b+1\). At least \(m=\max(0,n-37-6b-1)\) targets are missed by both images. This is at most 16 by (1). When positive take a shortest \(C_z\) over these missed targets, of length \(c\). The successive nonnegative increments above length six and (1) require
\[
 6n+(b-6)(n-37)+(c-b)m\le7n-18,\qquad
 2n\le37+(6b+1)+(6c+1)+48.
\]
The first increment alone forces \(b\le7\), so \(m>0\). `profile` enumerates exactly these ranges. The only \((n,b,m,c)\) left are
\[
 (89,6,15,10),\quad(89,7,9,9),\quad(90,6,16,10).
\]

Count indexed local six-sets, with multiplicities, by \(h\). Then \(h\ge18+(c-7)m\). Each point lies on at most seven sets by its outdegree. A pairwise intersecting family of at least 36 is impossible, by the following argument from Round 1 §3. Each member can meet at most 36 others counting multiplicity, leaving at most one repeated intersection per member. A point of frequency seven must exist since frequency at most six gives size at most 31. Among its seven sets, other repeated points can occur only twice and pair disjoint sets of indices, so there are at most three such points. Any outside member must hit all seven in six places and use one such point. They support at most 15 outside members, impossible. Thus in the \(b=7\) case, \(h\ge36\) supplies a disjoint pair of six-sets. Redo the profile starting at one of them. If the other's index is reached from the first, simply take the two given disjoint cycles as \(A,B\). The \(b=6\) inequalities require no first-layer minimality, since the increment is zero. Thus in all cases \(h\ge63\).

Make a graph on the \(h\) indices, adjacent for disjointness. It is triangle-free by (1), as \(3\cdot37+48<2n\). Every edge has at most \(k=90-n\le1\) indices adjacent to neither endpoint, since these are targets common to both images and the images cover at least \(n-16\). This graph is bipartite. Otherwise take a shortest odd cycle of length \(j\ge5\). Each vertex has at most two neighbors on it. For three or more neighbors the cyclic gaps are at least two, with an odd gap at most \(j-4\) closing a shorter odd cycle through the vertex (the cycle itself is chordless). Each vertex therefore misses both ends of at least \(j-4\) cycle edges, contrary to \(h(j-4)\le jk\).

Every member has a disjoint partner since it can meet at most 36 others. Hence each member \(A\) has \(37-|O(A)|\le k\). Its six exits to its own index already account for five repetitions. Each excess intersection with another indexed set costs one further repetition to that other target. So each member has at most one repeated intersection. In either bipartition class, a pairwise intersecting family, the seven-point frequency argument above now gives size at most 31. This contradicts \(h\ge63\).

## 9. Girth six when every out-neighborhood is acyclic

**Selected incidences [McCuaig-free].** The source omission forces equality, \(l_y=6\) and each row is selected exactly six times. Write \(S(A)=\{t:C_t\cap A\ne\varnothing\}\). Each \(O(x)\) has one source \(f(x)\), its only unselected exit. In \(I(y)\) all vertices off \(C_y\) have no internal exit, since \(y\) is a source in their out-neighborhoods. Thus \(d^-(y)=6+|f^{-1}(y)|\). The selected arcs inside \(O(x)\) form a rooted out-tree. Each target \(y\ne f(x)\) there has exactly one selected internal predecessor, the successor of \(x\) on the induced \(C_y\), and \(f(x)\) has none. Acyclicity gives the tree. In particular each unselected arc \(x\to f(x)\) lies on some \(C_y\), by taking a child \(y\) of \(f(x)\) in that tree. The two cycles \(C_y,C_{f(x)}\) are disjoint, since the only predecessor of \(f(x)\) on \(C_y\) is \(x\), which was not selected for \(f(x)\).

**Selected pair count [Uses McCuaig 1993].** For disjoint local six-cycles \(A,B\), put \(H=D-A-B\) and \(M=\{t:C_t\subseteq H\}\). Here \(M\) can include deleted vertices and need not be acyclic. Nevertheless \(|M|\le16\). Take a feedback set \(X\) of \(H\) of size at most three. If \(|M|\ge17\), some \(y\in M\cap(H-X)\) exists since at most 15 points were excluded. Choose the earliest such \(y\) and use the assignment of §1. Every owner has capacity six by selected degree, and every other member of \(C_y\cap X\) has capacity five after losing \(y\). For an owner off \(C_y\), six assignments force a common first successor outside \(M\) exactly as in §1, because that successor lies in \(H-X\) before \(y\). The common-cycle contradiction of §1 applies unchanged, using six targets and one remaining exit. Thus total capacity is at most \(6+5+5\).

**Source counting [McCuaig-free given a defect budget].** Let \(G\) join disjoint indexed local cycles, and define
\[
 d_i=31-|S(C_i)|=\sum_{t\ne i} (|C_i\cap C_t|-1)_+,\qquad
 \deg_G(i)=n-31+d_i .
\]
The equality counts 36 incidences, of which six belong to the index \(i\). For \(n>62\) every edge extends to a triangle, by the degree bound. In any triangle of \(G\) the three selected images cover all vertices because the three cycles are a feedback set. Hence the three defects sum to at most \(93-n\) **[McCuaig-free]**. With the selected pair count the exclusive parts have size at most 16, giving instead \(141-2n\) **[Uses McCuaig 1993]**.

We show that for \(n\ge69\) a triangle defect budget at most three is impossible. For each triangle \(i,j,k\), delete its three cycles and the three indexing vertices as well. The remaining nonempty DAG has a source \(t\), forcing
\[
 C_t\subseteq (C_i\cup\{i\})\cup(C_j\cup\{j\})\cup(C_k\cup\{k\}).
\]
Call such \(t\) a witness. For a fixed \(t\), a label \(i\in C_t\) covers at most the consecutive pair consisting of \(i\) and its predecessor on \(C_t\), by inducedness. A label \(i\ne t\) outside \(C_t\) covering \(h\ge2\) points costs \(h-1\) units of \(d_t\). Also a specified point belongs to at most seven enlarged sets, its own and six selected ones.

Let \(D_0=\max d_i\le3\). If \(D_0\le2\), a witness with only pairs or smaller sets available needs a tiling by three pairs. Even with three extra pairs beyond the six consecutive ones there are at most nine tilings. With no extras used there are two, and for any nonempty subset of extras used there is at most one completion, since the remaining paths have unique perfect matchings if any. If a three-point set is available it consumes both defects. Besides the two ordinary tilings, the remaining three points require one consecutive pair meeting two of them (at most two choices) and a label through the remaining point (at most seven). This gives at most 30 triangles per witness in either case. But the graph has at least \(n(n-31)(n-62)/6>30n\) triangles by summing the lower bound on common neighbors over its edges.

If \(d_y=3\), every neighbor of \(y\) has defect zero and the neighborhood has at least \((n-28)(n-59)/2\) edges by the same intersection count. A witness for a triangle through \(y\) needs at least two points covered by \(C_y\cup\{y\}\). Indeed each other index has defect zero, so can only cover a pair by being one of the points of \(C_t\). There are at most nine candidate \(t\)'s, six with \(y\in C_t\) and at most three more from \(d_y\). If exactly two points are covered, both other indices must be among the remaining four points, giving at most six choices. At most one witness has three or more covered points, as it costs at least two units of \(d_y\). With three covered, at most three choices of a pair label in the remaining three and seven choices for the last point suffice. With four covered, the last two points either use distinct labels (at most 49 choices) or one pair label among the two points and an arbitrary neighbor of \(y\). Larger coverage exceeds the budget. Consequently
\[
 (n-28)(n-59)/2\le9\cdot6+\max(21,49+2(n-28)),
\]
false at 69 and thereafter. This completes the count.

Thus \(n\le89\) **[McCuaig-free]** by the first budget, and \(n\le68\) **[Uses McCuaig 1993]** by the second. The tree and source counts do not show that \(f\) is onto. For **global minimum order only** at girth five or six, \(L=\{y:d^-(y)<7\}\) is nonempty **[McCuaig-free]**. Otherwise reversal is seven-out-regular and also a minimum failure, so every reverse arc is dominated by the contraction of §2 with no collision. The two opposite two-balls would each contain two disjoint cycles. At six in this branch \(L=V-f(V)\). A strictly smaller quotient into outward rooted trees, with all surviving roots receiving from seven other trees would likewise contradict reverse minimality. Join different roots when a vertex of the first tree points to the second root. A packed quotient cycle lifts by following the root-to-tail path in each tree it uses, with distinct quotient cycles using disjoint trees. The proofs above do not establish such a quotient.


## 10. Adversarial verification and failed implications

**Verification scope [McCuaig-free for the computations].** Run from the repository root.

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/bt/astra135_bt_k4_siege_round2/verify_astra135.py
```

The audited run passed both AST and execution checks with exit 0, no warnings and no cache. The seed is 135004. The witness trees, neighborhood enumerations and bounded arithmetic checks discharge the finite obligations named in the proofs. Graph samples stress the arguments independently. They do not certify a universal nonexistence claim. The supplied SAT runs were neither rerun nor needed. In particular no result here relies on a lack of SAT witnesses.

* The packing search shortens cycles to induced ones. After trying a shortest cycle, take one vertex on it and branch on every induced cycle through that vertex or avoid it. At each extension ban chords in both directions, allowing closure to the start. Every returned packing is checked for arcs and disjointness. All 4096 four-vertex digraphs agree with direct disjoint-digon testing.
* The verifier checks both bidirected thresholds and both oriented lifts, 396 seeded graphs of orders 6–16, 1850 non-digon redirections, 240 intercyclic tests with acyclic target sets and lexicographic exchanges, the common-center charge inequalities, all 63 nontrivial fixed-position patterns, and all 280 partitions into three triples. It checks the last-layer arithmetic in the digon proof and the odd-cycle gap and six-point covering counts. The exact tree leaves have no open state.
* In 92 local models of §8, take the cycle \(A\) and, for every active index, add \(a_{i+1}\to z\to p_{i,1}\to\cdots\to p_{i,4}\to a_{i+1}\). Send \(a_i\) to all points of that cycle. The verifier checks girth, absence of a disjoint pair in the model, acyclicity off \(A\), and acyclic out-neighborhoods at the indicated vertices. The 51 dense activity masks and the integer profile tests are separate exhaustive checks. Global ball tests cover 330 vertices in four dominated circulants. These hosts have four-packing witnesses.
* On the Round 1 concentration examples of orders 45, 63 and 95, the §6 test succeeds for **all six** eligible choices of the contraction head. The program checks degree five after contraction and lifts three cycles explicitly for each choice. Separate seeded one-low residual models give 337 successful closures and 71 blocked roots. A blocked root only means this particular reduction does not succeed.

### Falsification ledger [McCuaig-free]

For integer tuples, vertex \(i\) sends to exactly the set bits of row \(i\), with vertex zero the least significant bit. These are counterexamples to the **weakened premises** specified here. None refutes BT4 or the unit-exception conjecture.

1. **One universal witness per triangle is insufficient for a common center.** The oriented rows
   `(194,580,81,7,265,28,560,100,133,276)`
   have seven pairwise intersecting triangles, empty total intersection, no three disjoint cycles, and one dominator with a crossing witness on every triangle. They lack the higher demands of (2). The unmarked tree uses two, and the marked tree restores demand three where forced.
2. **Demand two except on triples dominated by one marked vertex is still insufficient as a pure triangle rule.** Two relaxed searches produced
   `(34322,24964,6241,7,24586,32793,32793,108,108,394,394,1545,1545,6156,6156,24586)`
   with mark 3 and
   `(24594,52,33817,24594,25184,6532,418,15,15,418,594,33798,33798,6178,6178,594)`
   with mark 1. Every dominator has its witness, the triples pairwise intersect, and there is no common vertex. Both graphs do have three cycles. The first has only two dominators on \(034\) despite the marked vertex being on it, and the second only two on \(012\) with the same fault. The marked tree uses the stronger valid implication in (2).
3. **Dominating just the arcs entering a set does not make that set acyclic in an intercyclic graph.** With indices modulo three, take \(p_i\to p_{i+1},q_i\), \(q_i\to p_{i+1},z\), and \(z\to p_i\) for all \(i\). Each \(I(p_{i+1})\) contains \(p_i\to q_i\to z\to p_i\), so all arcs entering the \(p\)-triangle are dominated. Every cycle avoiding \(z\) uses all \(p_i\), and every cycle uses some \(p_i\). In the external predecessor proof the second arc to be dominated can have its head outside the proposed set. Section 1 instead checks that no deleted vertex sends into the cycle and retains ambient domination.
4. **A high sink swap need not preserve an acyclic complement by itself.** On \(\mathbb Z_{11}\) with steps \(1,2,3,6,7\), the triangles with supports \(014\) and \(256\) leave DAG order \(7,8,3,9,10\). The high sink 10 misses 4, so replaces 0. The complement now contains \(7\to8\to0\to7\). The verifier checks all 22 such swaps on this arc-dominated tournament. Section 4 uses the absence of three disjoint cycles at every step.
5. **Arc domination alone does not force two distinct heavy rows at BT4.** The controls from Round 1 are the steps \(1,2,3,4,8,16,32\) at 45 and 63 with cycles \((1,5,13,0)\), \((3,7,15,31,0)\), and \(1,2,4,8,16,32,64\) at 95 with cycle \((1,3,7,15,31,0)\). The only heavy vertices are respectively 42, 62, 94. The valid contraction test uses the no-four premise and explains how to pack despite that concentration.

## 11. Lean 4.35 formalization blueprint and remaining obstruction

These are proposed destinations only. No Lean file was edited or checked.

| Destination | Proof contract |
|---|---|
| `DATG/Core/SPaths.lean` or a new adjacent module | Reuse the in-neighborhood cycle and external predecessor lemmas. Prove an ambient restriction lemma requiring no deleted exit to the chosen cycle. Add a quotient with one rooted contracted set, keeping only root exits, and a degree-loss formula. Lift a cycle through the quotient root by one internal simple path. |
| `DATG/Core/`, directed cycle incidence | Parameterize the target count by a supplied feedback set. Define incidence fibers by finite filters. Prove the earliest-index and common-successor arguments, the first-mark count with equality, the lexicographic shortest-cycle exchange, and the closed forward ball layer inequality. |
| `DATG/Targets/BT/`, auxiliary extension importing `ExactK3.lean` | Use separate records for minimum-order failures and the derived oriented hypotheses. Invoke `bermond_thomassen_k2_two_exceptions` on reversals where specified. Encode the two triangle trees as lists of forced arcs with an injective embedding into the host. Prove fresh-label extension, branch coverage, and rejection before checking the finite tree. Formalize the exchange recurrence with two labeled triples, an ordered-state repeat and the set of changing positions. |
| `DATG/Targets/BT/`, order and girth importing `AllKSevenAndHighGirth.lean` | Specialize to `MinCEK4`. Formalize the seven- and eight-row tests as finite folds with proofs of pruning completeness. Use cyclic indices and topological path order for §8, then cardinality sums over the incidence fibers for §9. Carry the pair bound as a separate hypothesis until the intercyclic theorem is available. Keep the global reversal lemma under a stronger hypothesis than the record. |

Finite folds can use kernel-checked decomposition and ordinary proof terms. The Python run supplies no Lean theorem. No new axiom or unchecked decision procedure is proposed.

**Remaining obstruction [McCuaig-free description of the proof gaps].** With one exception the common-center branch still permits a low row hitting the center and at least one label. In the disjoint branch it remains to eliminate the terminal low sink pair. With two through four exceptions (2) is weaker, and with three or four the digon case still permits short cycles in its remainder. At BT4 the contraction chains need not produce a root retaining five exits. The mixed-neighborhood argument forces many acyclic rows at large orders but no contradiction throughout the table. The all-acyclic source count also stops short of eliminating that case. No proof here excludes all graphs of any one of girths four, five or six.

