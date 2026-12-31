**STILL OPEN** — unrestricted Bermond–Thomassen at \(k=4\). The remaining order interval from this study is \(18\le N\le91\).

# Astra 134 · Directed Arithmetic Tensor Geometry · Round 1

The table gives the surviving outer bounds. Each row is a necessary condition. No row asserts existence, or feasibility of every integer in the interval. Here \(\nu_\Delta\) is the maximum number of disjoint directed triangles and \(\tau_\Delta\) the minimum size of a vertex set hitting all of them.

| Girth | \(\nu_\Delta\) | Remaining \(\tau_\Delta\) | Order | Feedback set size at most |
|---|---:|---|---|---:|
| 3 | 1 | 1, 2 | 18–83 | 22 |
| 3 | 2 | 2, 3, 4, 5 | 18–58 | 9 |
| 3 | 3 | 3, 4, 5, 6, 7, 8 | 18–54 | 9 |
| 4 | 0 | 0 | 20–87 | 26 |
| 5 | 0 | 0 | 24–90 | 29 |
| 6 | 0 | 0 | 32–91 | 32 |

The finer order test in §3 depends on the lengths of cycles inside in-neighborhoods. The lower exclusion through 17, the triangle transversal result and the bound 54 are independent of any additional published theorem. The general upper bound, the two-triangle bound 58 and some feedback-set bounds use McCuaig's intercyclic theorem, stated in §2. That input is external to the inspected Lean modules. All new results here are paper proofs or finite certificates.

**Single remaining BT4 decision problem.** Use the feedback set in the table. In the root-and-DAG systems specified in §8, must there always be a simultaneous routing of a permutation with four orbits? This is an equivalent finite obligation. The degree conditions and the negative tests below do not establish that routing. The auxiliary exception thresholds also remain undetermined. I prove \(0\le c_{\rm gen}=c_{\rm ori}\le e_{\rm gen}=e_{\rm ori}\le4\), and reduce any failure with at most four unit exceptions to an oriented core of order at most 25 or a digon case of order at most 20.

## 1. Hypotheses and standard inputs

All graphs are finite, simple as directed graphs, loopless and nonempty unless an induced remainder is explicitly allowed to be empty. Use \(I(x),O(x)\) for the open in- and out-neighborhoods. Write \(O(S)=\bigcup_{s\in S}O(s)\), including members of \(S\) reached this way. A cycle is simple and directed. A shortest cycle in any induced subgraph is induced, since a chord closes a shorter cycle. A feedback set meets every cycle.

Except for the explicitly marked global observation in §5, all BT4 exclusions use only `MinCEK4`. In particular \(D\) is oriented, seven-out-regular, has positive indegrees, each arc has a common predecessor, and it has no four disjoint cycles. The reduction to these hypotheses and \(15\le n\le129\) is `minCE_k4_obstruction` in [AllKSevenAndHighGirth](../../../../DATG/Targets/BT/AllKSevenAndHighGirth.lean). We use the following established results from [ExactK3](../../../../DATG/Targets/BT/ExactK3.lean).

* At minimum outdegree five there are three disjoint cycles.
* At minimum outdegree two with at most two degree-two rows there are two disjoint cycles.

Every \(I(v)\) has internal minimum indegree at least one, by domination of each \(x\to v\). Choose a shortest cycle \(C_v\) there, of length \(l_v\). Then \(g\le l_v\le d^-(v)\), so \(\sum l_v\le7n\). Every feedback set \(F\) satisfies \(O(F)=V\), since it meets each \(C_v\). Every cycle deletion leaves no nonempty induced subgraph of minimum outdegree five. In particular every induced cycle \(A\) has an outside row with at least three exits to \(A\). Such a cycle cannot span a seven-out-regular graph. For triangles this forces a universal predecessor.

We will also use the following local version of [SPaths](../../../../DATG/Core/SPaths.lean), `arcDominated_disjoint_cycle_of_acyclic_or_induced`. Let \(Z\) be an induced cycle in an oriented arc-dominated graph. Its external predecessors \(E=I(Z)\setminus Z\) contain a cycle. Indeed an arc of \(Z\) has a common predecessor outside \(Z\). If \(u\in E\) has no predecessor in \(E\), start at \(z\in Z\) with \(u\to z\). Domination forces \(z^-\to u\), where \(z^-\) is its unique predecessor on \(Z\). Now dominate \(z^-\to u\). Every common predecessor of \(z^-\) and \(u\) outside \(Z\) belongs to \(E\). Iteration forces \(z\to u\), impossible. Thus \(E\) has internal minimum indegree one. When \(Z\) lies in a remainder, we use the ambient \(E\) and check that it stays in the remainder.

## 2. How many vertices can two cycles miss?

The published input is W. McCuaig, *Intercyclic digraphs*, Contemporary Mathematics 147 (1993), 203–245, as stated also in [Small cycle transversals in tournaments, Theorem 1.1](https://www.lirmm.fr/~bessy/publis/SmallTransversTournament.pdf#page=2). Every digraph without two disjoint directed cycles has a feedback set of size at most three. We use just this statement. The following strengthened count with a specified feedback set has a direct proof.

**Target count.** Let \(H\) be oriented, with maximum outdegree at most \(d\ge3\) and no two disjoint cycles. Let \(M\) be an acyclic vertex set. For each \(t\in M\) let \(K_t\subset I_H(t)\) be an induced cycle. If \(X\) is a feedback set of size \(s\ge1\), then
\[
 |M|\le (d-2)s+1 .
\]

For any vertex \(p\), let \(T_p=\{t:p\in K_t\}\). If nonempty, take its first member \(t\) in a topological order of \(M\). The successor of \(p\) in \(K_t\) points to \(t\), hence lies outside \(T_p\). Thus \(|T_p|\le d-1\).

If \(M\subseteq X\) we are done. Otherwise put \(R=H-X\) in topological order and take the earliest \(y\in M\cap R\). Assign each target to a vertex of \(X\) on its cycle. Assign \(y\) first, arbitrarily. Whenever \(K_t\cap K_y\cap X\ne\varnothing\), assign \(t\) to a member of that intersection. In the remaining case \(K_t,K_y\) intersect in \(R\) since \(H\) has no two disjoint cycles. Choose such a point \(q\). Assign \(t\) to the last \(z\in X\) on \(K_t\) before \(q\). Its successor lies in \(R\) at or before \(q\), strictly before \(y\) since \(q\to y\). Thus that successor lies outside \(M\).

Each color \(z\in X\cap K_y\) other than the owner of \(y\) has at most \(d-2\) assignments because \(y\in T_z\). Suppose some \(z\in X\setminus K_y\) has \(d-1\). They exhaust \(T_z\), and all their cycles start at \(z\) with the same unique exit outside \(T_z\). They must coincide. Indeed at any subsequent common vertex, the \(d-1\) arcs to \(T_z\) still exist, and a successor in \(T_z\) would be a chord from \(z\) since the first successor was outside \(M\). Only one other arc is available, including at closure. Call this common cycle \(K\). Every vertex on it has as exits precisely its successor and \(T_z\).

Take \(p\in K\cap K_y\). Since \(p\to y\) and \(y\notin T_z\), we have \(y\in K\). Hence \(y\) points to every member of \(T_z\). Orientation implies \(K_y\cap T_z=\varnothing\). Starting at \(p\), the cycle \(K_y\) must now follow \(K\) all the way round, impossible since \(y\notin K_y\). Only the owner of \(y\) can have \(d-1\) assignments. This proves the count.

**Pair consequence.** For any two disjoint cycles \(A,B\) in `MinCEK4`,
\[
 M=V\setminus (O(A)\cup O(B)),\qquad |M|\le16.                 \tag{1}
\]
Indeed \(H=D-(A\cup B)\) has no two disjoint cycles. Every \(t\in M\) belongs to \(H\) and \(I(t)\subseteq H\). If \(M\) contained an induced cycle, its ambient external predecessor cycle from §1 would lie in \(H\) too, impossible. Apply the target count with \(d=7,s\le3\) using McCuaig. If \(H\) is acyclic then \(M\) is empty. In particular two disjoint triangles imply \(n\le42+16=58\).

For any triple \(A,B,C\) of disjoint cycles, the three images cover \(V\). At most 16 vertices belong to each image alone by (1). Counting memberships gives
\[
 2n\le |O(A)|+|O(B)|+|O(C)|+48 .                             \tag{2}
\]
The arguments need neither optimality of the cycles nor minimum order of the graph.

## 3. Upper bound, including irregular indegrees

Put \(a=\min l_v\), so \(g\le a\le7\). The image of \(C_v\) has size at most \(6l_v+1\), since its \(l_v\) rows all hit \(v\). Choose \(A\) to be a shortest cycle or a shortest among the \(C_v\), using whichever gives the smaller guaranteed image bound
\[
 w=\min(7g,6a+1).
\]
For \(n>w+16\), choose \(B=C_y\) with \(y\notin O(A)\) minimizing \(b=l_y\). It avoids \(A\). The first two layers have sizes at least \(n-w\) outside \(O(A)\) and
\[
 m=\max(0,n-w-6b-1)
\]
outside both images. We have \(m\le16\). Since \(l_v\ge b\) on the first layer, \(b\le\lfloor(7n-aw)/(n-w)\rfloor\). When \(m>0\), choose \(C=C_z\) minimizing \(c=l_z\) outside both images, giving three disjoint cycles. Charging the base length \(a\) everywhere, the increment \(b-a\) on the first layer and \(c-b\) on the second gives
\[
 an+(b-a)(n-w)+(c-b)m\le7n,\qquad
 2n\le w+6b+1+6c+1+48 .                                    \tag{3}
\]
These inequalities use only nonnegative increments. In particular replacing actual layer sizes by lower bounds is safe.

`profile` and `order_box` take \(18\le n\le129\), retaining \(n\le w+16\) automatically. They enumerate the displayed range of \(b\), retain \(m=0\) automatically, and for \(1\le m\le16\) take the largest integral \(c\) permitted by the first inequality, requiring \(c\ge b\) and the second inequality. Here are the maxima before the final intersection test.

| \(g\backslash a\) | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| 3 | 82 | 83 | 80 | 80 | 77 |
| 4 | | 87 | 87 | 85 | 81 |
| 5 | | | 90 | 90 | 84 |
| 6 | | | | 92 | 88 |

**Excluding 92.** We would have \(g=a=6\). Any two local six-cycles intersect by (1), since \(37+37+16<92\). Use a local six-cycle for \(A\). Then \(b=7\) by the first-layer bound and intersection, and \(m=12\). Equation (3) requires \(c\ge10\), since \(37+43+55+48<184\). The twelve or more lengths at least ten force at least 36 lengths equal to six by the degree sum.

Take the indexed family of these \(h\ge36\) six-sets. Every point occurs at most seven times, as it must send to each indexing vertex. An individual set can meet at most \(6\cdot6\) other sets counting multiplicity, so \(h\le37\) and at most one unit of repeated intersection is possible per set. Some point \(p\) occurs seven times, since otherwise \(h\le1+6\cdot5\). Among those seven sets, at most three points other than \(p\) occur twice and none occurs more often. Indeed a repeated point uses the one available repeat at both sets, making the pairs disjoint. Every other set must meet all seven with just six points, so contains one of these at most three repeated points. They can support at most \(3(7-2)=15\) other sets, below \(h-7\). This proves \(n\le91\).

**Feedback size.** By exact \(k=3\), take the two shortest members of a three-packing. They use at most \(\lfloor2n/3\rfloor\) vertices. Add at most three by McCuaig in their complement. Alternatively, when \(n>7g\), take a shortest \(A\) and a shortest local cycle missed by it as above. The bound is
\[
 3+\min\left(\left\lfloor2n/3\right\rfloor,\
 g+\left\lfloor\frac{7n-7g^2}{n-7g}\right\rfloor\right).
\]
Omit the second option at \(n\le7g\). Maximizing by row yields the first table. Two triangles allow the direct \(6+3\) bound and three allow their union.

## 4. A triangle-pair count excludes 15, 16 and 17

Let \(t\) count directed triangles, \(u_y\) count those through \(y\), \(t_e\) those using arc \(e\), and \(p\) count **ordered** disjoint triangle pairs. Inclusion-exclusion on shared vertices gives
\[
 p=t^2-\sum_y u_y^2+\sum_e t_e^2-t.                          \tag{4}
\]
For each pair with union \(X\), give a row weight 3 if it hits all six vertices, 1 if it hits five, 0 otherwise. The outside rows have total weight at least 3. Otherwise the remainder has minimum outdegree two and at most two degree-two rows, contradicting the two-exception theorem. A member of \(X\) hits at most four, so with \(L_y\) the sum of row \(y\)'s weights over pairs,
\[
 3p\le\sum_y L_y.                                                \tag{5}
\]

**The seven-vertex calculation.** Complete \(O(y)\) arbitrarily to a tournament. Write \(A\) for its number of ordered disjoint cyclic triple pairs. Give \(i\to j\) the weight equal to the number of cyclic triples avoiding both ends. Let \(B_j\) be the largest total weight of arcs out of a \(j\)-set into its complement and \(B=\max B_j\). Completing can only add witnesses. A five-hit pair has one vertex \(z\) outside \(O(y)\), distinct from \(y\). The triple through \(z\) uses a cut arc from \(O(z)\cap O(y)\) to the other side. The second triple avoids its ends, and either triple can be first. Thus
\[
 L_y\le 3A+2\sum_{z\notin O(y)\cup\{y\}} B_{|O(z)\cap O(y)|}.
\]
In `triangle_certificate` label a maximum outdegree vertex 0 with exits \(1,\ldots,k\), \(3\le k\le6\). Orient the 15 remaining pairs in all ways. Require nondecreasing total outdegrees within both sides of the cut at 0, possible by relabeling. For each of the 3,616 retained labelings evaluate all 128 cuts. The maxima of \(3A+2sB\) for \(s=7,8,9\) are \(552,624,696\). The maximum of \(3A+6B+6\max_j(2B_j-32j)\) is 300.

Let \(M\) now denote the undirected graph of missing pairs, \(h_y=d_M(y)\), \(e_y\) the number of missing pairs in \(O(y)\), and \(\ell_y\) the number of arcs from \(O(y)\) to \(M(y)\). Counting the 49 exits of \(O(y)\), those inside \(O(y)\) number \(21-e_y\), and those to \(I(y)\) count triangles through \(y\). Hence
\[
 u_y=28+e_y-\ell_y,\quad \ell_y\le7h_y,\quad \sum h_y=n(n-15).
\]

* At 15 the graph is a tournament, \(u_y=28,\ t=140\), and \(p\ge140(140-84)\) by the union bound. This contradicts \(3p\le15\cdot552\).
* At 16 put \(E=\sum e_y\). We get \(3t\ge336+E\) and \(u_y^2\le28u_y+36e_y\), since there are eight missing pairs. Cauchy on the 112 arcs in (4), using \(\sum t_e=3t\), gives
\[
 p\ge(121/112)t^2-85t-36E\ge (121/112)t^2-193t+36\cdot336\ge4032 .
\]
The last quadratic increases for \(t\ge112\). This contradicts \(3p\le16\cdot624\).

**Order 17.** Suppress the local subscript \(y\). Now \(d^-(y)=9-h\ge3\), \(0\le h\le6\), and \(\sum h=34\). Put
\[
 J=\binom h2,\quad f=\sum_{z\in M(y)}(h_z-1),\quad
 q=|E(M[M(y)])|,\quad w=\sum_{z\in M(y)}|I(y)\cap I(z)|.
\]
Summing indegrees over \(M(y)\) and removing the \(J-q\) internal arcs and the \(w\) arcs from \(I(y)\) gives \(\ell=8h-f-J+q-w\). Set \(a=7h-\ell\). Then \(\sum_{z\in M(y)}|O(z)\cap O(y)|\le a\), by counting seven possible arcs to each \(z\) and excluding those already directed towards \(z\). The cut calculation gives
\[
 L_y\le L=\min(696,696-64h+32a).
\]
Indeed, after subtracting \(32a\) the second bound follows by interpolating the affine expression \(3A+2(9-h)B+h\max_j(2B_j-32j)\) at \(h=0,6\), using \(300\le312\) at 6.

Cauchy on arcs entering each \(y\) gives \(\sum_{e\to y}t_e^2\ge u_y^2/(9-h)\), as each triangle uses one such arc. Hence (4)–(5) require
\[
 3(t^2-t)\le\sum_y \left[3(8-h)u^2/(9-h)+L\right].            \tag{6}
\]

Here is the full integer certificate for the summands. Take \(H=\lceil f^2/h\rceil\) for \(h>0\), zero otherwise. The domains are
\[
\begin{aligned}
0&\le f\le\min(5h,34-2h),&0&\le q\le\min(J,\lfloor f/2\rfloor),\\
0&\le w\le\min(8h-J-f+q,h(9-h)),&0&\le e\le17,\\
u&=28-8h+J+f-q+w+e,&0&\le u\le\min(45,7(9-h)),\quad a\ge0 .
\end{aligned}
\]
The \(f\) bounds use the neighbor degree cap and total missing degree outside \(y\). Each internal missing edge counts twice in \(f\). The \(w\) bounds use \(\ell\ge0\) and \(|I(y)|=9-h\). The \(u\) bounds use the 17 missing pairs and the possible arcs from \(O(y)\) to \(I(y)\). Define
\[
 P=195(3J-3-q+w+e)+8[2(13-3h)q-3(h-1)w]
 +100[f-h(h-1)]-1108(h-2)+5[H-h(h-1)^2].
\]
`local17` loops over exactly these 95,168 tuples. The maxima of \(\lceil3(8-h)u^2/(9-h)\rceil+L-P\) at successive \(h=0,\ldots,6\) are \(1156,1217,1179,1225,1226,1211,1180\).

For clarity, the cancellation in this certificate is global.

1. \(\sum f=\sum h(h-1)\) by reversing missing edges. Substituting the formula for \(u\) gives \(\sum(3J-3-q+w+e)=3t-255\).
2. By Cauchy and integrality \(H\le\sum_{z\in M(y)}(h_z-1)^2\). The last bracket therefore sums to at most zero.
3. For any triangle \(xyz\) of **missing pairs**, the three in-neighborhoods lie in the other 14 vertices. Their pairwise intersection sizes sum to at least \(13-h_x-h_y-h_z\) by the union bound with intersections. A missing edge \(yz\) occurs in at most \((h_y+h_z-2)/2\) such triangles. Summing the lower bound over missing triangles gives \(\sum(13-3h)q/3\), and the upper bound is \(\sum(h-1)w/2\). Thus the bracket multiplied by 8 sums to at most zero.

Consequently (6) implies \(3(t^2-t)\le17\cdot1226+585(t-85)\). The left minus the right is \(3(t-98)^2+71>0\). This completes the lower exclusion.

## 5. Girth and short returns

We record the girth argument to specify exactly where the surviving intervals start. Let \(B_j^\pm(x)\) denote the vertices other than \(x\) reachable in at most \(j\) positive steps in the indicated direction. The cycle \(C_x\subset I(x)\) and its external predecessor cycle from §1 lie disjointly in \(B^-_2(x)\). The balls \(B^-_i(x),B^+_j(x)\) are disjoint if \(i+j<g\), since a positive closed walk contains a cycle.

If \(g\ge4\), choose \(v\) of indegree at least seven. No exit from \(O(v)\) goes to \(v\) or \(I(v)\). Some vertex of \(O(v)\) has internal outdegree at most two. Otherwise the 21 possible internal pairs would form a regular tournament, which contains a triangle by shortening any cycle using chords. Thus there are at least five nonneighbors of \(v\), giving \(n\ge20\).

At \(g\ge5\), any seven-vertex out-neighborhood has a row of internal degree at most one. Otherwise take a shortest internal cycle of length \(l\ge g\). Every cycle vertex has at least one exit off the cycle inside the neighborhood. Each off-cycle vertex \(z\) has an exit back to the cycle, since at most two vertices are off it. Fix one such exit \(z\to c\). A cycle vertex \(b\) hitting \(z\) must satisfy \(\operatorname{dist}_{C}(c,b)\ge g-2\). Thus \(l\le(7-l)(l-g+2)\), false for \(5\le g\le l\le7\). This gives \(|B^+_2(v)|\ge13\) and \(n\ge1+13+2g\).

At \(g\ge6\), some \(O(x)\) is acyclic. Here is the argument from [Astra 133 §3.2](../../../core/astra133_core60_closing_theory_strike/report.md). Otherwise take induced \(A\subset O(x)\) cyclic. The forward three-ball has no two disjoint cycles by the backward two-ball. Hence the nonempty \(U=O(A)\setminus A\) is acyclic. For every \(b\in A\) a cycle in \(O(b)\) must use its only neighbor on \(A\), its successor \(b^+\). For a sink \(z\) of \(U\), a cycle in \(O(z)\) avoids \(U\) and must meet every one of these cycles, so contains all \(b^+\). This contradicts orientation since some \(b\to z\). At an acyclic \(O(x)\) a sink gives \(|B^+_2(x)|\ge14\). Some row of the two-ball has internal outdegree at most two by the two-cycle theorem. Its other five exits enlarge the three-ball, since it cannot send to \(x\). Hence \(n\ge1+19+2g\). Girth seven itself would force all \(I(v)\) to be induced seven-cycles by the degree sum. Every \(x\to v\) would then have a shortcut \(x\to w\to v\) inside \(I(v)\), making every \(O(x)\) cyclic. Larger girth contradicts the same degree sum.

**A restriction on nonconsecutive hits.** Let \(A\) be a shortest cycle, \(4\le g\le6\), and \(x\) send at least three arcs to it. There is no arc \(A\to x\). Indeed a return \(a\to x\to b\) would confine every hit \(b\) to the next two positions after \(a\). A path \(a\to p\to x\) confines the hits to the next three positions, since the walk back along \(A\) must have length at least \(g-3\). Thus unless the hits are exactly a cyclic interval of three, there is no such path. In that case \(B=C_x\) is disjoint from \(A\) and receives no arc from it. Then
\[
 D[B^+_{g-3}(x)\setminus A]\ \text{is acyclic}.
\]
A cycle there avoids \(B\) and sends no arc into \(B\) by girth. Together with \(A,B\) it leaves the external predecessor cycle of \(B\) available, giving four. In particular if \(g=6,\ A\subset I(v)\) is a six-cycle and \(O(v)\) contains a cycle, every heavy row at \(A\) has exactly three consecutive hits. Indeed \(x\to A\to v\) puts that forward cycle in \(B^+_3(x)\) off \(A\), and \(x\) cannot itself lie on it by girth.

**Six with acyclic out-neighborhoods everywhere.** Let \(J\) consist of \(x\to y\) with \(x\in C_y\). A source \(y\) of \(O(x)\) cannot be selected in row \(x\), since the successor of \(x\) on \(C_y\) would point to \(y\). Thus \(6n\le\sum l_y\le6n\). All local cycles have length six, all \(J\)-rows have size six and each \(O(x)\) has a unique source \(f(x)\). In \(I(y)\) the vertices off \(C_y\) are exactly \(f^{-1}(y)\), and have no exits within \(I(y)\), by the source condition. In particular
\[
 d^-(y)=6+|f^{-1}(y)|,\qquad L=\{y:d^-(y)<7\}=V\setminus f(V).
\]
Each selected arc \(x\to y\) has exactly one common predecessor, the predecessor of \(x\) on \(C_y\). Each unselected arc goes to a source in its tail's out-neighborhood. These equalities do not handle the mixed case where some out-neighborhoods contain cycles.

**Global minimum only.** At \(g=5,6\) a globally minimum-order failure pruned to seven exits must have \(L\ne\varnothing\). Otherwise degree sums force all indegrees seven. The reverse is another minimum-order failure. An arc without a common predecessor could be contracted, dropping the tail and redirecting its incoming arcs to the head, without losing degree or a lift of any packing. Hence the reverse is arc-dominated. The two disjoint cycles in each of the two opposite two-balls now contradict girth. At six in the all-acyclic case the map \(f\) above must therefore fail to be onto. No use of this reversal is made for an arbitrary `MinCEK4`.

## 6. The triangle ladder

### Intersecting directed triangles

In any oriented graph, if the nonempty family of directed triangles is pairwise intersecting, two vertices hit all of them. The following is a finite proof with no assumed bound on the host order. Work with just the arcs required by the witness triangles so far. Start with the directed triangle \(0\to1\to2\to0\). List **all** triangles on the required arcs, including those created incidentally. Discard the branch if two are disjoint. For each pair covering the current list, a counterexample must have a new triangle avoiding that pair and meeting every listed triangle. It uses at most two unseen vertices since it meets the initial triangle. Name new vertices consecutively, try all allowed triples and both cyclic orientations, and forbid reversal of any required arc. Choose the covering pair with fewest continuations, lexicographically first in a tie. An empty continuation list rules out the state. A state with no covering pair would itself refute the theorem.

`intersecting_triangles` memoizes the exact ordered row tuples. The entire finite tree has the following distinct states, including rejected children. No state survives. Completeness follows by embedding the current required arcs in any alleged counterexample and extending that embedding along the avoiding witness, irrespective of all unused arcs.

| Vertices | 3 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|
| States | 1 | 4 | 130 | 241 |

Consequently \(\nu_\Delta\le\tau_\Delta\le3\nu_\Delta-1\) whenever \(\nu_\Delta>0\). Keep \(\nu_\Delta-1\) members of a maximum packing in full and apply the theorem on the remaining vertices.

**Falsified strengthening.** Requiring the covering pair to belong to a single triangle fails on the six rows
\[
 ( \{1,5\},\{2,3\},\{0,3\},\{4,5\},\{0,2\},\{1,4\} ).
\]
The four triangle supports are \(012,045,135,234\). Each meets the other three at its three different vertices, so every internal pair misses a triangle. The pair \(0,3\) covers them all. This is why the search branches on all covering pairs.

### Three triangles and simultaneous exchanges

Let \(X\) be any feedback set with DAG complement \(R\). For each root having an exit into \(R\), mark its first such exit in a topological order. Write \(c_y=|I(y)\cap X|\) and \(f_y\) for the number of marks arriving at \(y\in R\). Then \(c_y\ge1\). If \(c_y=f_y\), a cycle in \(I(y)\) lies entirely in \(X\). Indeed a mixed cycle must have an arc from a root to an earlier vertex of \(R\) pointing to \(y\), violating its first exit. Hence \(c_y\ge g\) in this case. Otherwise \(c_y-1\ge f_y\). In both cases
\[
 g(c_y-1)\ge(g-1)f_y .                                         \tag{7}
\]
In particular, for \(K\) active roots the exits into \(R\) pay at least \(|R|+\lceil(g-1)K/g\rceil\).

For three disjoint triangles take their union as \(X\) and let \(\ell\) count arcs between different triangles. Each triangle must receive an arc from the others, or its external predecessor cycle is available. Thus \(3\le\ell\le27\). Each inactive root spends six exits on other triangles, so \(K\ge9-\lfloor\ell/6\rfloor\). Exactly \(54-\ell\) arcs leave \(X\). By (7),
\[
 n\le63-\ell-\left\lceil 2(9-\lfloor\ell/6\rfloor)/3\right\rceil\le54 .
\]

**Exchange at every sink.** A sink \(z\) of \(R\) hits seven roots, and has a root predecessor \(u\) because \(I(z)\) contains a cycle. Write its triangle \(a\to u\to b\to a\). If \(z\to a\), replace \(b\) by \(z\). Every \(p\in R-\{z\}\) must still receive from \(X-\{b\}\), since the new triple hits \(I(p)\) and \(z\) is a sink. If no such swap works for any predecessor, \(u\) is the only root predecessor and the two missed roots are \(u,a\). Indeed two distinct predecessors would require two identical missed predecessor pairs, impossible on disjoint directed triangles. Choose \(w\in R\) pointing to \(u,z\) by arc domination, then \(y\in X\) pointing to \(w\) by the feedback property. Orientation gives \(y\ne u\). If \(y=b\), use \(b\to w\to u\to b\), omitting \(a\). Otherwise \(z\) hits the predecessor \(p_y\) of \(y\) on its triangle, so replace that triangle by \(y\to w\to z\to p_y\to y\). In both cases all vertices of \(R\) outside the added vertices whose only root predecessor was the omitted root must receive from \(w\). This follows by applying the feedback property to the new triple. The second exchange can increase total length.

The converse shortcut “any shortest triple can simply be extended” already fails on \(C_3[T_5]\). With rows from each block to the entire next block and internal steps 1 and 2 modulo five, \(013,\,2\,5\,10,\,4\,6\,11\) leave a DAG. The verifier checks all 1,500 maximal triangle triples in this graph and 3,000 one-vertex sink swaps. It also recovers the common-out-neighbor histogram from the previous study. These local obstructions say nothing against the existence of a different four-packing.

## 7. The auxiliary three-cycle problem

Write \(e\) for the largest guaranteed number of degree-four rows with minimum outdegree four, and \(c\) for the largest guaranteed budget \(\sum(5-d^+)_{+}\), allowing deeper deficits. Subscripts indicate general or oriented input.

**Exact transfer of the two unknown thresholds.** Prune degrees above five to five. For each base vertex \(v\) of degree four or five, replace its outgoing row by arcs to five private vertices \(z_{v,1},\ldots,z_{v,5}\). Each private vertex points to all the original exits of \(v\). In the degree-four case add \(z_{v,i}\to z_{v,i+1}\) for \(i<5\). Only the last private vertex is then deficient. Leave deeper rows in place. Every circuit through a private block enters from its base. Contracting its passage to the old exit projects disjoint cycles to disjoint cycles. Conversely each old exit can use the first private vertex. The private blocks themselves are acyclic.

This always orients the unit-exception problem, preserving the exception count. For deficit at most four the only obstruction to orientation is a digon between two degree-three vertices, both consuming two units. In that case deleting the digon leaves minimum outdegree at least three and a nonempty graph, giving two more cycles. Thus a failure of either proposed guarantee through four transfers to an oriented failure. The other implication is inclusion of classes.

The complete bidirected five-vertex graph has no three disjoint cycles and has five unit exceptions. Its oriented lift has 30 vertices, exactly five unit exceptions, and the same packing maximum two. This gives the same upper bound for both deficit problems too. Together with exact \(k=3\),
\[
 0\le c_{\rm gen}=c_{\rm ori}\le e_{\rm gen}=e_{\rm ori}\le4 .
\]
No positive unrestricted exception allowance has been inferred from the search.

**The double-hit case is sharp.** Suppose a five-set \(P\) meets each cycle at least twice. For each \(p\in P\) take a sink in the vertices reachable from \(p\) after deleting \(P-\{p\}\), allowing a path of length zero. The reachable graph is acyclic, and all exits of the sink must go to the deleted roots. If \(h\) roots choose the same sink it has at most \(5-h\) exits. Summing over distinct sinks forces deficit at least five. The same proof works with five replaced by any positive integer. The two examples above attain equality with the original five bases. Thus a failure with deficit at most four cannot have this certificate. For a triangle \(T\) of `MinCEK4` the deficit of \(D-T\) is exactly \(|U(T)|\), so either \(|U(T)|\ge5\) or no five-set double-hits its cycles. The unconditional lower bound here remains one.

**A finite reduction for unit exceptions.** Suppose any guarantee with \(1\le e_0\le4\) fails. Choose a minimum-order failure over general graphs, prune to degrees four and five, and let \(r\le e_0\) be the actual number of fours. Exact \(k=3\) gives \(r\ge1\). Deleting a source preserves all other degrees. On a non-digon arc \(u\to v\) without a common predecessor delete \(u\), redirecting every incoming arc of \(u\) to \(v\). No surviving row loses degree. In a packing at most one redirected arc is used, and it lifts through \(u\). Hence such an arc cannot occur. These are minimum-order arguments for this auxiliary problem only.

For a digon \(ab\), the remainder has minimum outdegree two. At least three degree-four rows outside it must hit both ends, since otherwise we have two further cycles. In particular every digon arc is dominated. Thus the entire failure is arc-dominated, with positive indegrees. There cannot be two disjoint digons. Indeed each would have at least three low dominators among at most four low rows, so two distinct low vertices \(s,t\) hit all four ends \(X\). They are sinks of the DAG outside \(X\). An in-cycle at \(s\) must meet \(X\), giving \(p\in X\) pointing to \(s\). The digon \(ps\) requires three low dominators, yet neither \(s\) nor \(t\) can serve. This is impossible.

If there is a digon \(A\), then \(H=D-A\) is oriented and has no two disjoint cycles. The missed set \(M=V\setminus O(A)\) is acyclic. If it contained an induced cycle, its external predecessor cycle would lie in \(H\). In the proof in §1 all vertices used are in \(H\) because no vertex of \(A\) sends to the cycle, including when dominating an arc back to an external predecessor. Every \(I(t)\) for \(t\in M\) stays in \(H\). Hence §2 with \(d=5\) gives \(|M|\le10\), and \(n\le10+10=20\). This case requires \(r\ge3\).

If there is no digon, there is a triangle. Otherwise every \(O(x)\) is acyclic. A cycle there and an induced cycle in \(I(x)\) would be disjoint with no arc from the former to the latter by triangle-freeness. The external predecessor cycle of the latter gives a third. Now choose \(C_y\) in each \(I(y)\) as in §1. A source in each \(O(x)\) is excluded from selection in row \(x\), giving
\[
 4n\le\sum_y l_y\le\sum_x(d^+(x)-1)=4n-r,
\]
a contradiction. For a triangle \(A\), the same missed-set argument yields \(n\le15+10=25\). Orientation gives \(n(n-1)\ge10n-2r\), hence \(n\ge11\) since \(n\ge5\) and \(r\le4\). In particular for \(r\le2\) only this oriented range remains. In this range every triangle has a low universal predecessor or at least \(3-q\) degree-five universal predecessors where \(q\) is the number of outside low rows hitting exactly two triangle vertices. Otherwise the two-exception theorem applies after deletion. This tightens the auxiliary search domain without asserting it is empty.

**Why a single deeper loss needs care.** At level two the sum-two extension is false. On \(x,a,b_0,b_1,b_2\), take \(x\to a\), all \(a\to b_i\), and \(b_i\to a,x,b_{i+1\bmod3}\). All rows but \(x\) have degree three. Every cycle avoiding \(a\) is the \(b\)-triangle and every cycle through \(a\) meets it. Thus the two unit exceptions cannot be freely combined. For general cycles \(C\) at level four the deficit after deletion is exactly \(\sum_{x\notin C}(|O(x)\cap C|-2)_+\). This identity alone gives no further count of distinct hitters.

## 8. Remaining routing obligation and formalization plan

The exact decision problem uses **all** the hypotheses on the oriented host in §1 except no-four, together with the relevant row of the first table, the local degree and image tests, and a feedback set \(F\) as bounded there. Take \(F\) as the union of two disjoint cycles and at most three additional vertices, or the three triangles when present. In the former description the two cycles can be chosen induced by shortening them **before** taking the additional transversal. Write \(R=V\setminus F\).

The remaining assertion is that some \(U\subseteq F\) admits a permutation with four orbits and paths from each \(u\) to its prescribed image, with interiors in \(R\) and mutually disjoint there. Fixed points require positive returns. Cutting at successive visits to \(F\) proves necessity, and concatenating around orbits proves sufficiency. Every failure has this representation by §§1–6, and a failure of routing in a host of the specified kind would itself refute BT4. A max-flow with unpaired ends cannot certify this assertion. In particular the feedback-set estimates do not guarantee four reciprocal pairs. For a concrete negative test, if eight or more roots have disjoint initial paths with interiors and nonroot endpoints in the DAG, and every endpoint reciprocates with at least half the roots, `reciprocal_pair_cover_half_deg` would already yield four. The origin-separation bound \(69bcL\) with \(c=3,b,L\ge1\) exceeds 91 even at its smallest value. It yields no smaller order bound by direct substitution. No rounding from the fractional gap, or estimate on the concave potential strong enough to enforce the remaining routing, has been established here.

**Lean 4.35 blueprint.** The following are proposed destinations. No Lean edits or Lean checks were made.

| Destination | Statement and dependencies |
|---|---|
| `DATG/Core/SPaths.lean` or a new Core module importing it | Use `arcDominated_inNeighbors_has_induced_dirCycle`, `arcDominated_disjoint_cycle_of_acyclic_or_induced`, and `hasDisjointDirCycles_of_contractArcOutPruned`. Formalize the target count with an explicit feedback set parameter, the first-exit inequality, and private-block projection generically. Supply the restricted ambient domination argument for the digon case. |
| `DATG/Core/`, finite graph counting | Formalize the indexed six-set intersection argument, the triangle-pair inclusion-exclusion identity and directed cut weights. A separate proof of McCuaig's theorem or a verified existing dependency is needed for the three-vertex transversal step. Keep this dependency explicit. |
| `DATG/Core/DirectedOriginSeparation.lean` and `DATG/Core/CyclePacking.lean` | Use the existing directed walk and simple path bridges, feedback-root path decomposition and reciprocal-pair closing. A suffix with one path for each prescribed pair needs joint disjointness. `acyclic_dual_rule_two_paths` requires two legal moves at every nonterminal for each rule. This hypothesis is not supplied by the seven total exits. The parent-deletion results in `AcyclicExchange.lean` do not on their own supply it either. |
| `DATG/Targets/BT/`, auxiliary three-cycle reduction | Import `ExactK3.lean`, specifically `bermond_thomassen_k2_two_exceptions` and `bermond_thomassen_k3`. Specialize private blocks, the two-digon argument and the target count with \(d=5\). Use the feedback definitions and double-hitting framework of `FractionalGapRigidity.lean` where convenient. No new fractional theorem is assumed. |
| `DATG/Targets/BT/`, order and triangle exclusions | Import `AllKSevenAndHighGirth.lean` for `MinCEK4`, `minCE_k4_obstruction` and `minCE_k4_induced_cycle_dominator`. Apply the Core bounds and exact \(k=2,3\) theorems. For §4 use a verified finite fold over normalized tournament encodings and over bounded integer profiles, clearing denominators. For §6 check each covering-pair branch and child embedding. Small kernel-reduced certificates would need ordinary proof terms or `decide` with proved decomposition lemmas. Python output alone is not a Lean proof. |

## 9. Reproduction and falsification ledger

Run from the repository root.

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/bt/astra134_bt_k4_siege_round1/verify_astra134.py
```

The script uses integer bitsets and a fixed seed. Its exact packing solver first tries a shortest cycle. On failure choose one vertex of it. A solution can be shortened to induced cycles, and then either avoids that vertex or uses an induced return through it. The recursion tries both, forbids chords as the path grows, and checks every returned edge and vertex disjointness. All 4,096 loopless four-vertex graphs are compared with a direct two-digon matching test.

* The six-vertex pruned search covers all \(1+30+375+2500+9375=12281\) labeled rowsystems with zero through four unit exceptions. There were also 1,540 mixed-deficit trials at orders 7–16 and 109 oriented transfers. Only the six-vertex count is exhaustive over the stated degree profiles. The two five-exception failures and the level-two failure in §7 are checked exactly.
* The structured run checked 346 distinct labeled hosts, including 7 cyclic block compositions, 36 seven-step trims of \(QR_{19}\), 31 seeds covering every order from 15 through 45, 270 accepted search states, and two larger controls. Of these 250 had irregular indegrees. The tabu search tries single-row replacements and directed triangle reversals. It checks orientation, domination, seven exits and strong connectivity after each proposal. It ranks candidates by failed greedy attempts, then fewer triangles, then larger indegree deviation. The final objective improved on 23 of 31 starts. Every accepted host had an explicitly verified four-packing. Repeated isomorphism types may occur.
* Separate tests use 175 intercyclic systems, topological feedback sets grown on the hosts, local cycle and ball checks, triangle-pair counts and the exhaustive finite calculations in §§3–6. The local tests apply even where other four-packings exist. The full no-four premise is never claimed for a positive host.
* **Failed stronger hitter test.** A shortest cycle need not have two distinct heavy rows in the structural host class. On the cyclic group of order 95 with steps \(1,2,4,8,16,32,64\), the shortest cycle \((1,3,7,15,31,0)\) has only row 94 sending at least three arcs to it. The row sends all six. At orders 45 and 63 with steps \(1,2,3,4,8,16,32\), the respective shortest cycles \((1,5,13,0)\) and \((3,7,15,31,0)\) have only rows 42 and 62. All three hosts pack four. The arc concentration invalidates a distinct-row bound from domination and regularity alone. The valid replacement is the short-return restriction in §5, with its no-four hypothesis where used.

The exhaustive certificates establish only their displayed finite claims. The search found no unrestricted counterexample and gives no proof of its absence.
