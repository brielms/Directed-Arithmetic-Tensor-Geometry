**PROVED [McCuaig-free] — Target 1A for every finite 4-out-regular arc-dominated orientation, plus a mixed-degree sufficient condition. DISPROVED [McCuaig-free] — unconditional witness-preserving five-low pruning, already at three lows. STILL OPEN — general mixed (4,5) arc domination, unrestricted Target 1B, and Target 2 for each of the three triangle packing numbers. Neither conjecture is disproved.**

# Directed Arithmetic Tensor Geometry · Astra 142 · Bermond–Thomassen, Round 6

## 1. Main result and inputs

**Theorem 1 [McCuaig-free].** Every finite nonempty 4-out-regular arc-dominated orientation contains three vertex-disjoint directed cycles.

The proof is computer-assisted. Its finite part is the [standalone verifier](verify_astra142.py). The search starts at two cycles. In the intersecting case one of them comes from a vertex missed by a triangle. Each step spends an exit of the original cycles, so termination has a direct proof. Neither the order ceilings nor the classification of intercyclic digraphs enter Theorem 1.

Write \(I(v),O(v)\) for open neighborhoods and extend by union to sets. Put \(U(Q)=\{z:Q\subseteq O(z)\}\). Cycles, including triangles, are directed and simple. A packing uses disjoint vertex sets. Write \(\nu,\nu_\Delta\) for maximum cycle and triangle packing sizes. All graphs here are finite loopless orientations. Arc domination means \(I(u)\cap I(v)\ne\varnothing\) whenever \(u\to v\). Degrees count distinct neighbors.

The unrestricted in-cycle question asks whether an orientation of minimum outdegree at least four with a cycle in each degree-four vertex’s in-neighborhood must have a three-packing. We call the degree-four vertices lows and the others highs. No condition is imposed on the in-neighborhood of a high. A failure means a nonempty graph satisfying these hypotheses with at most two disjoint cycles.

The inputs below are from [Round 4, §§2–6](../astra137_bt_k4_siege_round4/report.md) and [Round 5, §§2–4](../neon141_bt_k4_siege_round5/report.md).

* **[McCuaig-free]** In an arc-dominated orientation of positive minimum outdegree every \(I(v)\) contains an induced cycle \(C_v\). Indeed every vertex has an entrance and every entrance is dominated within \(I(v)\). For any induced cycle \(K\), the external predecessors \(E(K)=I(K)-K\) contain a cycle by Round 4 §3. Round 5 Theorem 3 settles triangle-free arc-dominated orientations of average outdegree below five. The ordinary two-cycle theorem at minimum outdegree three and its two-exception version are used as in those reports.
* **[Uses McCuaig Classification]** The two-row in-cycle lemma, four-exception theorem and its two-cycle test are imported only where indicated. The classification input is described in Round 4 §2 and in [Bang-Jensen, da Silva and Havet, Theorem 5.4](https://dmtcs.episciences.org/articles/10510/download#page=19).

## 2. Finding the initial cycles

Suppose \(H\) contradicts Theorem 1. It has a triangle. Any two disjoint induced cycles send arcs both ways, since otherwise the external predecessor cycle of the unreceiving one gives a third. Their union \(X\) is a feedback set. In fact \(O(X)=V\), since \(X\) meets every \(C_v\).

**Lemma 2 [McCuaig-free], the intersecting case.** Suppose no two triangles are disjoint. There are disjoint induced cycles \(T,K\) of lengths \(3,k\) with \(K\subseteq O(T)-T\), and a vertex \(q\) missed by \(T\) receiving from all of \(K\). One of the following holds.

1. There is a vertex \(y\) with \(I(y)=T\), outside \(K\), and \(k=4\) or \(5\). At most five arcs go from \(T\) to \(K\).
2. All indegrees are four, \(k=4\), and \(I(q)=K\).

**Proof.** All indegrees are at least three and average four. If any is three, take such a \(y\) and let \(T=I(y)\), necessarily a triangle. Otherwise choose any triangle \(T\). Write \(B=O(T)-T\) and \(M=V-O(T)\). The graph \(H-T\) is triangle-free. Also \(M\) is acyclic, since an induced cycle inside it and that cycle's external predecessor cycle would both avoid \(T\).

We first show \(M\ne\varnothing\). Suppose \(M=\varnothing\).

* With \(I(y)=T\), the three rows of \(T\) spend three exits internally and three on \(y\), so \(|B-\{y\}|\le6\). Every vertex there receives from \(T\), hits at most two of \(T\) and misses \(y\), giving internal minimum outdegree two. This set is nonempty since \(y\) has four exits. In a triangle-free orientation of minimum outdegree two on at most six points, take a vertex \(v\) of indegree at least two. It has two or three exits, forming a DAG, and at most one nonneighbor. A sink of \(O(v)\) needs two nonneighbors of \(v\) as exits, a contradiction.
* With all indegrees four, put \(m=|B|\). Then \(6\le m\le9\) by the degree sum in \(H\) and the nine exits from \(T\). Inside \(B\) there are \(4m-9\) arcs and every indegree is at most three. At \(m=6\) this is a triangle-free tournament, necessarily acyclic, whereas each vertex has at least two exits in \(B\). For \(m=7,8,9\) the total indegree deficit from three is \(9-m\), so the minimum indegree is at least \(m-6\). At a vertex \(v\) of indegree three in \(B\), a source of its three predecessors needs at least \(m-6\) predecessors among the nonneighbors of \(v\), by triangle-freeness. Thus \(d^+_B(v)\le2\). At most \(9-m\) exceptional vertices can have up to four exits each. The sum is at most \(2m+2(9-m)=18<4m-9\).

Take a source \(q\) of the DAG \(M\). Its entire \(I(q)\) lies in \(B\), so a shortest cycle \(K\) there has \(k\ge4\). In the regular indegree case this proves the second description. In the other case \(y\) has no predecessor in \(H-T\), so \(y\notin K\). Arc domination gives \(O(y)\subseteq B-\{y\}\), since every exit must also receive from \(T\).

There must be a point of \(B\) outside \(K\cup\{y\}\). Otherwise a sink of \(M\) must hit \(K\), since it has four exits, cannot hit \(y\) and can hit only three points of \(T\). Take the earliest vertex of \(M\) hitting \(K\). Its in-cycle avoids \(T,y\), and cannot use earlier vertices of \(M\), since they form a DAG with no arc to \(K\). The in-cycle would be all of the chordless \(K\), contrary to orientation. Of the nine exits from \(T\), three go to \(y\) and at least one to the spare point. Thus \(4\le k\le5\) and the first description follows. \(\square\)

**Root enumeration [McCuaig-free].** In the disjoint-triangle branch take a pair maximizing the number of arcs on the six roots. Enumerate the nine cross pairs as missing or oriented either way, require traffic both ways, and take a least code under independent cyclic rotations and interchange. In Lemma 2 put \(T=012\), followed by the cyclically ordered \(K\). Try all three masks of exits into \(K\) covering \(K\), up to rotations. Their individual sizes are at most two in case 1 and three in case 2. In case 1 their total \(b\) is at most five. Each member of \(K\) spends one exit on its successor and another on the future \(q\), leaving at most two hits on \(T\). Try all such hits respecting orientation and mutual traffic. For case 1 append \(y\) immediately, possible since \(I(y)=T\). It sends to between \(4-(6-b)\) and four members of \(K\), since all its other exits require further exits from \(T\). In case 2 reject root indegrees above four. In both cases reject disjoint triangles.

These are induced prefixes. There are no other root arcs to specify.

## 3. A finite proof for all host orders

**Lemma 3 [McCuaig-free], the boundary of a DAG.** Let \(X\) be a feedback set in an arc-dominated orientation of positive minimum outdegree \(d\). Reveal the induced graph on \(X\) and an initial segment of a topological order of the remainder. Let \(S\ne\varnothing\) be the unrevealed suffix, \(r_i\) the number of exits still owed by a revealed row \(i\), and \(A=\{i:r_i>0\}\). Then
\[
 A\subseteq O(A),\qquad O(S)-S\subseteq O(A)\cap X,\qquad |O(A)\cap X|\ge d+1.
\]

For the middle inclusion take the earliest suffix row sending to a given old target. The target must be a root. A common predecessor cannot be later and cannot be earlier in the suffix by the choice of row. It belongs to \(A\). Now for \(i\in A\) dominate an arc from \(i\) into the suffix. An old dominator belongs to \(A\), and a new one puts \(i\) in the middle inclusion. Finally a sink of \(S\) sends to at least \(d\) distinct roots. Its in-cycle meets \(X\), giving another root in \(A\), distinct by orientation. This proves all three assertions.

**Certificate for Theorem 1 [McCuaig-free].** Here \(d=4\). The function **prove** uses Lemma 3, along with the following exhaustive recursion. The roots \(X\) are exactly the two cycles, even when \(y\) is placed immediately after them.

* A state records all arcs on the prefix, the remaining quotas \(r_i=4-d^+_{\rm prefix}(i)\), and a collection of induced cycles and disjoint pairs. For each root arc still lacking a common predecessor, both ends must be in \(O(A)\cap X\), by the middle inclusion. The mask **missing** records ordered pairs, subtracting \(h\times h\) for each new row hitting \(h\) in the roots. In the equal-indegree branch a root short of four entrances must likewise lie in this boundary.
* Every future vertex receives from \(X\). Hence their number is at most \(\sum_{i\in X}r_i\), which must be at least \(\max_i r_i\). Every appended vertex decreases this sum. No order cutoff, timeout, solver or unverified lookup is used.
* For the next vertex \(v\) choose its **whole** predecessor mask \(m\subseteq A\). It meets the roots and every recorded pair union, since every pair is a feedback set. Each \(i\in m\) must receive from \(m\), by domination of \(i\to v\). In the equal-indegree branch \(|m|=4\). Its exits into the prefix are exactly some \(h\subseteq (O(m)\cap X)-m\). This follows by domination of \(v\to j\), orientation and the DAG order. Enumerate all such \(h\) of size at most four.
* Subtract one from each quota in \(m\), obtaining \(r'\), and put \(a=4-|h|\). Each future exit of \(v\) needs an exit to the same point from a parent in \(m\), so \(a\le\sum_{i\in m} r'_i\). Also \(a\le\sum_{i\in X} r'_i\). This gives the two nontrivial terms in **low**, the lower bound on \(|h|\). Apply the parent inequality to every previous nonroot as well, since its parents are final. To evaluate Lemma 3 in advance, let \(A'\) be the old rows with positive \(r'\). Old points in \(A'-O(A')\) must be hit by \(h\) with \(a>0\). The new active rows can reach at most \((O(A')\cup h)\cap X\) in the roots, omitting \(h\) when \(a=0\). If \(A'\) is empty then \(a\) must be zero, since a lone active vertex violates Lemma 3.
* With one triangle, mark the first appended vertex missed by \(T\) and receiving from all of \(K\). Until this happens every row in \(K\) must retain an exit. In case 2 we may put \(q\) first because its whole predecessor set is \(K\). In case 1 the search allows arbitrary vertices after \(y\) before the mark. A source of \(M\) may have an earlier ancestor via \(B\) in the complementary DAG.
* When there is no outstanding mark, order the remaining vertices by repeatedly taking an available source with least numerical predecessor mask. Masks are nondecreasing. Previously available vertices keep their masks, and each newly available vertex has the latest bit, larger than every previous mask. The lower bound resets after the mark. The two-triangle search uses this order from the start.
* The integer **columns(n)[i]** has bit \(m\) set exactly when \(i\in m\), as follows by summing alternating runs of \(2^i\) bits. Boolean intersections implement the predecessor restrictions simultaneously. The loop over set bits visits every surviving mask once.
* **new_cycles** lists induced cycles with the newest point as largest label. It follows a path, omits old out-neighbors of earlier tails to avoid forward chords, prohibits backward chords except closure and stops on a return. Earlier cycles stay induced. A new cycle disjoint from a recorded pair rejects. For each disjoint pair found, require traffic both ways and coverage of every prefix vertex by their combined exits. Require also the chosen maximal arc count for a triangle pair, or forbid such a pair in the intersecting case. The initial recorded pair is just \(X\). Keeping fewer tests on pairs already present in the initial prefix is a relaxation.

Every embedding of a failure has a listed start and at each extension retains a branch by these deductions. An empty active set means there can be no suffix since every suffix vertex needs a root predecessor. A completed branch with the required mark and all arcs dominated triggers an assertion failure. In fact none even reaches the empty active set.

| Initial choice | Starts | States with nonempty candidate mask list | Empty active sets |
|---|---:|---:|---:|
| \(I(y)=T,\ k=4\) | 4,808 | 16,830 | 0 |
| \(I(y)=T,\ k=5\) | 10,018 | 18,854 | 0 |
| All indegrees four, \(k=4\) | 5,326 | 20,727 | 0 |
| Two disjoint triangles | 1,047 | 267,375 | 0 |

The middle count is taken before the mark and exact indegree tests on individual masks. The four verified empty searches, Lemma 2 and the triangle-free input prove Theorem 1. \(\square\)

## 4. Mixed degrees and the unrestricted hypothesis

**Theorem 4 [McCuaig-free], assigning common predecessors.** Let \(H\) be nonempty and arc-dominated with minimum outdegree at least four. Write \(F\) for the vertices of outdegree greater than four and \(P_e=I(u)\cap I(v)\) for \(e=u\to v\). The following condition suffices for three disjoint cycles, without any bound on the number or degrees of high vertices.
\[
 \left|\{e:P_e\subseteq S\}\right|\le 2|S|\qquad(S\subseteq F).                 \tag{1}
\]
Indeed let the arcs with \(P_e\subseteq F\) request one of two slots at any vertex of \(P_e\). For any collection of requests take the union of their eligible vertices as \(S\). Inequality (1) is Hall's condition, so match all requests. Each high row retains both endpoints of each assigned arc, at most four points. Fill arbitrarily to four and keep every low row. Each surviving arc retains a dominator, either its assigned parent or an unchanged low one. Apply Theorem 1. The argument works on any nonempty subgraph meeting the premises.

Thus a mixed arc-dominated failure must have a set of high rows supporting more than twice as many arcs exclusively. A useful different extension of Theorem 1 is that a 4-out-regular orientation with cyclic \(I(v)\) everywhere and **no triangle inside any \(I(v)\)** has a three-packing. Each indegree is at least four, hence exactly four. Each \(I(v)\) is a chordless four-cycle, which implies arc domination. This corollary is **[McCuaig-free]**.

**Theorem 5 [McCuaig-free], exact protection for chosen witnesses.** Fix a cycle \(C_w\) in each low's in-neighborhood. For each high \(x\), the exact set of exits needed to preserve these particular witnesses is
\[
 D_x=\bigcup_{w:\,x\in C_w}\{w,\operatorname{succ}_{C_w}(x)\}.
\]
The two arcs certify membership and the next step of the cycle. Preserving every witness is equivalent to retaining all these exits. Consequently pruning high rows to five while retaining these cycles is possible exactly when all \(|D_x|\le5\). In particular two lows always permit it, as does any number of lows if each high is on at most two chosen cycles.

**Sharp obstruction [McCuaig-free].** The general pruning argument in Round 5 Theorem 2(g) preserves the *vertex set* \(I(w)\) on deleting an arc to a high vertex. That arc may be an internal arc of the only cycle in \(I(w)\). The guarantee without a packing assumption already fails at three lows.

Take \(x=0\), triples \((w_i,y_i,p_i)=(1+3i,2+3i,3+3i)\) for \(0\le i<3\), and 31 vertices \(r_j=10+j\) indexed modulo 31. For each \(i\) write \(R_a=r_{7i+a}\) locally. The following array specifies all exits before the reservoir is filled.
\[
\begin{array}{c|l}
 x & w_i,y_i\text{ for every }i\\
 w_i & R_0,R_1,R_2,R_3\\
 y_i & w_i,p_i,R_0,R_1,R_4\\
 p_i & x,w_i,R_2,R_3,R_4\\
 R_5,R_6 & p_i,y_i
\end{array}
\]
Fill each \(r_j\) to five exits by taking the initial steps of \(1,2,4,8,16\) modulo 31. The graph is 3-strong, has minimum indegree three, has no three rows with three common targets, and every arc incident with a low is dominated. Yet \(I(w_i)\) consists exactly of the triangle \(x,y_i,p_i\). Every exit of \(x\) is indispensable and \(I(x)\) is acyclic. The three cycles \(w_i,R_0,R_4,R_5,p_i,w_i\) are disjoint. Thus this breaks the pruning inference alone. It leaves open a pruning result under the additional no-three assumption.

**Theorem 6 [Uses McCuaig Classification], undominated arcs in a minimum failure.** Suppose an unrestricted in-cycle failure exists. Minimize its order, then its arc count. Call \(x\) critical if some low \(w\) has \(x\) on every cycle in \(I(w)\). Then the failure is 2-strong. Every undominated arc \(x\to y\) with noncritical tail has the following properties.

* Its tail is low. \(P=O(y)\cap I(x)\) is nonempty.
* The lows \(r\in P\) for which **every** in-cycle uses \(y\) contain a directed cycle.
* Every two-packing of \(G=H-\{x,y\}\) uses every point of \(P\). Each \(p\in P\) has at least three predecessors of outdegree three in \(G\).

**Proof.** By Round 5 Theorem 2(a),(e), the minimum failure is strong and deletion of any two vertices leaves two disjoint cycles. If \(u\) has sole predecessor \(p\), it is high and \(p\to u\) lies on no triangle. Otherwise delete \(p\) and the third vertex. The two remaining cycles avoid \(u\) as well. Identify \(p,u\), keeping the union of exits off the pair. No digon is created, the merged row is high, and all other rows keep their degree. In-cycles at surviving lows project, coalescing a consecutive \(p,u\) when necessary. Every entrance to the merged point was to \(p\), so a packing lifts by inserting \(u\) before an exit taken from \(u\). Minimality excludes this. A strong cut of size one would leave nonempty parts \(A,B\) with no \(B\to A\) and minimum outdegree three in \(B\). Thus \(B\) has two cycles, forcing \(A\) acyclic with a source of indegree at most one. This proves 2-strong connectivity.

Choose witnesses avoiding \(x\) at all lows, possible by noncriticality. If \(P\) were empty, delete \(x\) and redirect its entrances to \(y\). No row loses an exit by non-domination and no digon arises by emptiness of \(P\). Witnesses survive and a packing lifts through \(x\), impossible.

Since no row hits both \(x,y\), \(G\) has minimum outdegree at least three. For each \(p\in P\), \(G-p\) has no disjoint pair by the triangle \(x,y,p\). This proves the packing assertion, and the two-exception theorem gives at least three twos in \(G-p\), each a three in \(G\) hitting \(p\). The Round 4 two-row in-cycle lemma supplies a two \(r\) whose remaining in-neighborhood is acyclic. It was low and hit \(p\) and exactly one of \(x,y\). If it hit \(y\), its chosen witness avoiding \(x\) would survive by orientation. Thus it hits \(x,p\), and **all** witnesses at \(r\) use \(y\). In particular \(y\to r\), so \(r\in P\). Every \(p\in P\) has such a predecessor. Restrict to these special lows and follow predecessors to get the asserted cycle. That cycle lies in \(I(x)\). If \(x\) were high, prune it to four exits and use this cycle at \(x\), keeping all other chosen witnesses. This contradicts arc minimality. \(\square\)

This also shows why merely finding a cycle of vertices compulsory in every two-packing of a minimum-three orientation is insufficient. On a triangle \(C\), add \(t\to C\), and for each \(i\in C\) two private points receiving from \(i\) and sending to \(t,C-\{i\}\). A cycle avoiding \(t\) needs at least two points of \(C\), and every cycle needs at least one. Two-packings exist and use all of \(C\). The private points lack the extra in-cycles. This control is **[McCuaig-free]**.

## 5. Direct consequences at seven exits

Here \(D\) is a **MinCEK4** as in Round 5. It is strong, oriented, arc-dominated, 7-out-regular and has no four-packing. Let \(Y\) be the union of the triangles. Every triangle has at least five universal predecessors by Round 4. For a triangle \(T\), \(H=D-T\) has minimum outdegree four, its lows are \(U(T)\), and each low retains its entire in-neighborhood. Every arc incident with a low retains a common predecessor as well, since no member of \(T\) can send to a low. This reasoning gives no such guarantee for arcs between highs. Theorem 1 alone therefore does not finish this reduction.

**Theorem 7 [Uses McCuaig Classification], cuts and four common targets.** In a 3-cut written \(D-Q=A\sqcup B\) with nonempty shores and no \(B\to A\), the whole of \(Q\) sends to every vertex of \(A\). Every target in \(B\) of an \(A\)-row misses \(Q\) completely. In particular \(A\cap Y=\varnothing\). No four distinct vertices of \(Y\) share four targets. If \(\nu_\Delta=1\), no four members of any \(U(T)\) share a fourth target besides \(T\).

By Round 5 Theorem 8(a), \(D\) is 3-strong, \(Q\) is a triangle and \(A\) is acyclic. Take an earliest \(a\in A\) sending to \(Q\), if any. Its in-cycle lies in \(Q\) since no earlier point of \(A\) returns to \(Q\), contradicting orientation. Now all the in-cycles for \(A\) must be \(Q\). For \(b\in B\) hit from \(A\), take the earliest \(a\to b\) there. If \(b\to t\in Q\), then the triangle \(a,b,t\) has all its dominators in \(Q\), impossible. These exclusions leave no triangle through \(A\).

For four tails sharing four targets, use unit-vertex linkage from the target set back to the tail set as in Round 4 §3. Four disjoint paths close separately. Otherwise a separator of at most three vertices leaves surviving targets unable to reach any surviving tail. The reachable shore is \(B\) and the others form \(A\), so a tail lies in \(A\). This is impossible for tails in \(Y\). When \(\nu_\Delta=1\) every triangle \(T\) meets \(Q\), so even a tail in \(U(T)\) is impossible in \(A\). This proves the claims.

**Corollary [Uses McCuaig Classification], both intersecting regimes.** If \(\nu_\Delta=1\), then every \(v\notin T\) receives at most three arcs from \(L=U(T)\). Each \(C_z\) for \(z\in L\) contains a high of \(D-T\), since it has length at least four there. At least \(|L|\) arcs go from \(L\) to highs, by summing the four residual exits and the internal indegree cap. At least \(|L|\) go from highs to \(L\) by the in-cycle condition. This covers both values of the triangle transversal number without a center assumption.

**Theorem 8 [Uses McCuaig Classification], disjoint pairs.** For any disjoint triangles \(A,B\), some triangle disjoint from one member has a vertex outside \(A\cup B\) dominating that member. In particular a pair can be chosen with one triangle sending from a single vertex to the whole other triangle. Also \(U(A)\cap U(B)\) is acyclic.

Apply Round 4 test (4). A five-hit row \(z\) receiving from the missed \(a\in A\) gives the triangle \(a,z,a^-\) disjoint from \(B\), with \(z\to B\). Exchange the names if needed. For a six-hit row \(z\), \(C_z\) avoids both triangles. If neither sent into \(C_z\), its external predecessor cycle would give a fourth cycle. Thus, say, \(a\to p\in C_z\) gives \(z,a,p\) disjoint from \(B\). Finally a cycle among double dominators can be shortened to an induced one and has no entrance from either triangle. Its external predecessor cycle gives the same contradiction.

For the selected pair with \(z\in A\) dominating \(B\), no vertex of \(B\) can dominate \(A\). Thus all five or more universal predecessors of \(A\) remain in \(D-B\), even when \(\nu_\Delta=2\).

## 6. The three-triangle exchange

**Theorem 9 [Uses McCuaig Classification].** Suppose \(\nu_\Delta=3\). Starting at any labeled triple of disjoint triangles and allowing all the \((3,2,2)\) exchanges below, one can reach either

* a triple whose complementary sinks all have shape \((3,3,1)\), or
* a terminal strongly connected class of exchanges with precisely \((2,2,1)\) or \((2,2,2)\) fixed positions by triangle, up to permutation.

In particular a periodic terminal class cannot have a fully fixed triangle or at most four fixed positions. This concerns terminal classes under **all** allowed swaps. It does not assert that every individual closed walk has one of the two profiles.

**Setup.** Keep three labeled, cyclically ordered triples. Their complement is a nonempty DAG, since \(n\ge15\) and four cycles are forbidden. Its sink \(s\) sends all seven exits into the nine roots, and receives from some root because its in-cycle meets the root set. The only hit profiles up to permutation are \((3,2,2)\) and \((3,3,1)\). In the first case, for **each** missed root \(p\) with \(p\to s\), replace \(p^+\) by \(s\). Indeed \(s\to p^-,p^+\). Use all these moves as edges of a finite state graph. Reach a sink strong component. If there is no move we have the first conclusion.

Otherwise tour all edges of the component in a periodic closed walk, using strong connectivity to join them. Write \(P\) for the occupants of fixed positions, \(W\) for all occupants of changing positions and \(S\) for the rest. These sets partition the vertices. In particular \(S\) is acyclic. Every \(w\in W\) has an entry step, when its seven exits are among the old roots. It misses the predecessor of its new position and one root of a different triangle. Thus there is no \(W\to S\). With \(p=|P|\),
\[
 |I(w)\cap P|\le2,\qquad d_W^+(w)\le 9-p.
\]
Each changing position has a cycle on its occupant set by following the replacements in reverse time, since each entrant sends to the displaced point. For a fixed vertex \(f\), \(O(f)\cap W\) is exactly the occupant set of its following position if that position changes, and empty otherwise. Indeed if \(f\to w\) at an entry of \(w\), inserting \(w\) after \(f\) is an allowed alternative in the same terminal component. The converse follows from the triangle arcs.

Every \(w\in W\) has indegree at least seven. At departure from \(f\to w\to b\to f\), its replacement \(t\) satisfies \(f\to t\to w\). Both \(f,t\) are predecessors of \(w\) outside the five universal predecessors of the old triangle. Here \(f\) need not be fixed. If there are no \(S\to W\) arcs, then every \(w\) has at least five predecessors in \(W\). This is impossible for \(p\ge5\) by the displayed bound. For \(p=4\) equality would require every entry to miss two fixed roots. Five changing positions force consecutive changing positions somewhere, contradicting this at an entry after a changing predecessor.

**At most three fixed positions.** If \(S\ne\varnothing\), 3-strong connectivity forces \(p=3\). Theorem 7 then forbids \(S\to W\) since every row in \(W\) hits at least one of the three fixed roots. As \(S\) also misses \(P\), this contradicts strong connectivity. Thus \(V=P\cup W=Y\).

For any repeated triangle edge \(u\to v\) with two different third vertices, the two five-element sets of universal predecessors intersect in at most three points by Theorem 7 on the four targets. Their union has at least seven points, excluding both third vertices. Thus \(d^-(u)\ge9\) and \(d^-(v)\ge8\), counting also the third vertices entering \(u\) and the arc entering \(v\). Each swap repeats the edge opposite its changing position. Each fixed point on a changing triangle lies on such an edge. If there is no fully fixed triangle, the lower bounds on \(W\) and the strict surplus on a repeated edge contradict average indegree seven. If one triangle is fully fixed, the total indegree of its three points is at least \(3+2|W|>21\), since \(|W|\ge12\). This gives the same contradiction.

**Four fixed positions.** Every row in \(W\) has at least three exits there, giving two disjoint cycles. Thus \(P\cup S\) has no disjoint pair. We may assume \(S\ne\varnothing\) by the degree argument. If \(S\) misses \(P\), every \(C_s\) for \(s\in S\) lies in \(P\). Otherwise take the earliest \(s\in S\) sending to \(t\in P\). Its in-cycle must be the triangle \(K=P-\{t\}\). There is no \(t\to k\in K\), since \(t,k,s\) would have all five dominators in \(P\) by earliestness. There is no \(S\to K\) either. At the first such arc its tail \(u\) has \(C_u\subseteq P\cup S\) meeting \(K\) by the two cycles in \(W\). No earlier \(S\) or \(t\) sends to \(K\), forcing \(C_u=K\), impossible. Now every \(C_s\) equals \(K\), since it must meet \(K\) and cannot enter it from elsewhere in \(P\cup S\).

In either case every \(s\in S\) receives from at least three fixed roots. For an earliest \(s\to w\) in \(S\) at a given \(w\in W\), some such root is hit by \(w\). The resulting triangle has all dominators in \(P\), impossible. This gives the no-\(S\to W\) contradiction.

**Two fully fixed triangles.** Neither sends to \(W\). A cycle on a changing position, shortened to an induced one, and its external predecessor cycle therefore avoid both. This would give four.

**Profile \((3,2,0)\).** Write \(T\) for the fixed triangle and \(r\to f\to a\to r\) for the two-fixed side. Let \(A\) be the occupant set of \(a\), \(L=W-A\). Only \(f\) among fixed roots sends to \(W\), exactly to \(A\), so \(|A|\le7\). No \(S\) sends to \(L\) by arc domination at the earliest such entrance to a given point. An \(L\)-entry is on the all-changing side and misses its changing predecessor there, so hits at most two points of \(L\). An \(A\)-entry at \(a\) hits at most three. Hence \(7|L|\le2|L|+3|A|\) and \(|L|\le4\). Each \(x\in L\) receives from some \(z\in A\). If \(x\to f\), then \(f,z,x\) would need five dominators in \(W-A=L\), impossible. Thus every occupant of the all-changing side misses \(f\), including those also in \(A\). At entry there it must therefore hit all of \(T\cup\{r\}\). The original three occupants of that side and its first replacement are four different vertices, contradicting Theorem 7.

**Profiles \((3,1,1)\) and \((3,2,1)\).** On a one-fixed side \(f\to a\to c\to f\), the occupant sets of \(a,c\) are disjoint since one receives from \(f\) and the other sends to it. Their two cycles imply that \((P\cup S)-T\) is acyclic, where \(T\) is the fixed triangle. Thus every \(s\in S\) receives from \(T\). A vertex of \(W\) hitting all of \(T\) cannot receive from \(S\). At the earliest such entrance, a triangle via \(T\) would need five dominators in \(P-T\), since \(T\) misses \(W\). Nor can a vertex missed by \(P\) receive from \(S\), by earliest-arc domination.

Each occupant of \(c\) has no entrance from \(S\). At its entry the missed predecessor is changing. If a fixed vertex sends to it, that vertex must be the other miss, outside \(T\), so it hits all of \(T\). Consequently no triangle of a one-fixed side has a dominator in \(S\). In \((3,2,1)\), for a changing occupant outside both sets of the one-fixed side, a dominator \(s\in S\) of its two-fixed triangle would give \(C_s\), that triangle and both occupant cycles disjoint. Thus each \(w\in W\) has a departure triangle with no dominator in \(S\). Its five dominators, predecessor and replacement give at least five predecessors in \(W\), exceeding \(9-p\le4\) on average.

**Profile \((3,2,2)\).** Denote the sides by \(T,(r,f,a),(s,g,b)\) with only \(a,b\) changing, and occupant sets \(A,B\). Then \(W=A\cup B\), and only \(f,g\) send from \(P\) to \(W\), respectively to \(A,B\). For any distinct \(a\in A,b\in B\) the three triangles exist simultaneously, even if those occupants did not occur together on the tour. Hence \(W-\{a,b\}\) is acyclic.

Each \(x\in W\) hits either one or two members of \(W\) at entry. Suppose \(x\in A\) hits only one. It hits all six fixed vertices other than \(f\), so \(x\notin B\). If \(B\subseteq A\), all members of \(B\) receive from \(f,g\) and therefore hit \(T,r,s\). At least three of them and \(x\) share \(T\cup\{r\}\), forbidden. Otherwise take \(b\in B-A\). At an earliest \(u\in S\) sending to \(x\), no fixed root except \(f\) can send to \(u\). Any such root \(t\ne f\) gives \(u,x,t\) whose dominators can only be \(f\). Thus \(C_u\subseteq S\cup\{f\}\), disjoint from \(T\), a cycle in \(A\), and \((s,g,b)\). This rules out \(S\to x\). But now the five dominators of \((r,f,x)\) must be in \(W-A\subseteq B\), so all also hit \(s\), forbidden. The symmetric argument applies to \(B\).

Thus every row hits two members of \(W\), one in each slot at entry. If \(z\in A\cap B\), then \(W-z\) has minimum outdegree at least one and contains a cycle. Any such cycle spans \(W-z\), since an omitted point \(v\ne z\) permits distinct representatives \(z,v\) for the two slots. Hence \(W-z\) is a chordless cycle and every vertex on it must send its second exit to \(z\), impossible by orientation. So \(A,B\) are disjoint. Each is a chordless cycle, again since omitting a point would allow two representatives.

Let \(F(a)\in B,G(b)\in A\) be the unique cross exits. The cycle \(a\to F(a)\leadsto b\to G(b)\leadsto a\) following the two cycle orders, with zero-length paths allowed, must span \(A\) or \(B\). Thus \(G(b)=a^+\) or \(F(a)=b^+\). Take two distinct \(a_1,a_2\) and choose \(b\) with \(b^+\notin\{F(a_1),F(a_2)\}\). This forces \(a_1^+=a_2^+\), impossible.

These cases exhaust all nonconstant terminal profiles except the two stated. \(\square\)

**Further restriction [Uses McCuaig Classification].** In either surviving terminal profile, \(S\ne\varnothing\) by the degree argument. An initial vertex of \(S\) has an in-cycle inside \(P\). Thus \(W\) cannot have three disjoint cycles. On each of the three sides choose the changing position immediately after a fixed position. Their three occupant sets cannot be pairwise disjoint. An occupant common to two such sets receives from both fixed predecessors, hence misses exactly those two roots whenever it enters. In \((2,2,2)\) each pairwise intersection has size at most three, since all its members hit the other four points of \(P\), and Theorem 7 applies.

## 7. Verification and remaining questions

Run from the repository root.

~~~bash
python3 -u -B -W error /mnt/c/Users/briel/code/datg/tools/audit_zero_float.py /mnt/c/Users/briel/code/datg/studies/targets/bt/astra142_bt_k4_siege_round6/verify_astra142.py
~~~

The final run reported **[AST PASS]** with 5,537 AST nodes, zero floats, zero raw division and standard-library imports only. It reported **[RUN PASS]** with exit code 0, zero warnings and zero cache directories. The verifier ran in one process in about 62 seconds. The four proof trees are deterministic. The supplementary checks use seed **142006**.

* Source deletion gives all inclusion-minimal cyclic masks independently on 192 seeded orientations. The checker compares them to the induced-cycle recursion, compares the integer predecessor filter to direct subset tests, and checks the alternating-bit formula through ten columns.
* The decimal rows \(178,92,105,848,420,202,897,778,549,23\) give a 4-out-regular arc-dominated control with disjoint triangles \(012,347,568\). Adding \(4\to6,8\to1\) gives a mixed example with four requests in (1), whose eligible masks are \(16,16,256,272\) on high mask \(272\). Both high rows together attain equality. The witness-preservation and mandatory-cycle controls are checked separately.
* The verifier checks 7,389 nonempty acyclic subsets of the ten-point control and the circulants on 11 and 15 points with steps \(1,2,4,8\). It tests the boundary assertions using completed adjacency lists. The exchange checks enumerate 108 choices of sink hits and nonempty incoming root sets, the fixed counts and the mixed-cycle shortcut on two rings through length eight. These checks supplement the arbitrary-order arguments.
* Theorem 1 uses the four exhaustive trees in §3. The proofs in §§4–6 are analytic, apart from the explicit finite examples. None of the tests relies on a random search failing to find a counterexample.

The unrestricted in-cycle problem remains open even after the minimum-failure constraints in §4. In the mixed arc-dominated case the uncovered hosts violate (1), and the unrestricted problem also allows acyclic high in-neighborhoods. For **MinCEK4** the two intersecting subcases still allow universal predecessors outside \(Y\). At two disjoint triangles a cross-dominating pair still leaves an intercyclic residual. At three the exchange result leaves the two overlapping profiles and the \((3,3,1)\)-only sink case. No elimination of a full triangle packing number or of girth three is claimed.

## 8. Lean 4.35 formalization blueprint

These are proposed modules under **DATG/Targets/BT/**. The paper proof and Python certificates have not been kernel-checked. No Lean file was changed and no Lean or Lake process was run.

| Module | Proof obligations |
|---|---|
| **K3ArcRoots** | For Lemma 2, derive mutual arcs and feedback coverage using external predecessors. Split the indegree sum at three. Define \(B,M\) as finite sets, take a source of \(M\), and use a first-hit induction for the spare point. Prove the dense remainder inequalities by degree sums and the source in a triple. |
| **K3FeedbackBoundary** | For Lemma 3, define a prefix by an injective labeling and an ordered suffix. Identify the positive-quota set with predecessors of that suffix in the prefix. Use a minimum suffix index for each target, then a last index for the boundary count. Derive the two quota inequalities by finite union bounds. |
| **K3ArcFourCertificate** | For Theorem 1, express each state as finite masks with an embedding into a failure. Normalize by rotations and interchange. Prove that a marker exists, allowing intervening vertices in case 1. Prove the least-source order lemma for the suffix. Recurse by the sum of unspent root exits. Prove each filter preserves some embedded child, and check rejection witnesses for disjoint cycles, absent arcs, exhausted rows and pair coverage. Replay the four finite trees with verified Boolean folds or kernel-checked proof terms. The reported counts alone do not certify coverage. Compose with the triangle-free theorem. |
| **K3DominatingAssignments** | For Theorem 4 match each request to a pair consisting of a high vertex and a slot in \(\mathrm{Fin}\ 2\). Union the endpoint pairs, extend each row to four and prove domination after restriction. For the corollary use indegree equality and chordlessness. |
| **K3ProtectedWitnesses** | For Theorem 5 represent a witness by its injective cyclic list. Prove the two inclusions for the required exits and rowwise padding. On \(\mathrm{Fin}\ 41\) check the six deletions, the three cycles and the connectivity and common-target predicates by finite reflection. |
| **K3CriticalTails** | For Theorem 6 use lexicographic minimality on order and arc count, explicit maps for both contractions, and the two-row lemma as an explicit parameter. Restrict the forced predecessor relation to mandatory lows and extract a cycle. Check the ten-point mandatory control by a finite fold. |
| **K4TriangleCuts** | For Theorems 7–8 use the cut classification, minimum indices on the acyclic shore, a four-terminal vertex-capacity linkage lemma, the five-predecessor guarantee and the two-cycle test. For the intersecting corollary sum internal incidences of \(U(T)\). |
| **K4TriangleExchange** | For Theorem 9 construct the finite transition graph on nine labeled places. Prove closure in a sink component and project a closed edge-covering walk to the changing positions. Establish the fixed-row identity, departure indegree bound and no-outside-entrance count. Split sorted fixed counts, use induced cycles on occupant sets and the two cross-exit functions in the final case. Deduce overlap by an in-cycle of an initial outside point. |

Keep the classification-dependent inputs as hypotheses until their proofs are available. Theorem 1 and its mixed-degree transfer require no such hypothesis. No custom axioms are proposed.
