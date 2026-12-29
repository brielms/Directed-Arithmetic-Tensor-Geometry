# Directed Arithmetic Tensor Geometry · Astra 128

## A uniform gap for tournaments, fractional exchange and a cap-three bound

Let \(F\) be any selection of the cyclic triangles of a finite oriented graph. A row \(abc\) is the three-element set of arcs \(ab,bc,ca\). Write \(k_e\) for the number of selected rows containing \(e\), \(\nu\) for the maximum size of an arc-disjoint packing, \(\tau\) for the minimum number of arcs hitting all rows and \(\sigma=2\nu-\tau\). All parameters are zero on the empty family. The fractional parameters use unit capacities and costs.

| Scope | Result proved here |
|---|---|
| Every **full tournament**, arbitrary order and scores | \(\boxed{\tau\le(2-\epsilon_T)\nu}\) with a single positive, explicitly specified constant in §5. No degree, width or density hypothesis. |
| Every selected family | \(\boxed{\tau^*=\nu^*\le5\nu/3}\). At cap \(d\ge2\), \((3d-2)\nu^*\le(5d-4)\nu\). |
| Every selected family | A decomposition into rows coverable for \(37\nu/20\) and an exceptional family of at most \(10^{34}(100/99)\nu\) rows, with packing-size and overlap tests for a uniform gap (§3). |
| Every selected family at cap three | \(\boxed{25\tau\le49\nu}\). On exact-three systems the proof gives \(50\tau\le93\nu\). |
| Full oriented families on \(n\) vertices | For every \(\eta>0\), \(\tau\le37\nu/20+\eta n^2\) for sufficiently large \(n\). This auxiliary estimate is weaker than the published asymptotic factor \(9/5\). |

**Scope of the unresolved question.** I do not obtain an absolute integral gap for arbitrary selected families, for all full oriented graphs, or for either the \(K_4\)-free or the \(I(5,2)\)-free class without further hypotheses. The tournament theorem concerns the full family. I have no proof that its constant is optimal, or that either global supremum equals its known lower bound. The proofs and exact tests here are separate from a future Lean formalization.

### What transfers from the cited work

[Haxell, Discrete Mathematics 195 (1999), 251–254](https://doi.org/10.1016/S0012-365X(98)00183-6) improves the trivial bound of three times the packing number. Theorem 5 gives \(66/23=3-3/23\). The proof combines covers from a maximum packing and auxiliary packings classified by contacts. There is no \(43/23\) invariant to transfer. Indeed the six edges of an undirected \(K_4\) give four pairwise intersecting triangles with no common edge. Its packing number is one and two opposite edges cover it. Even the starting statement below two is false there.

The directed pivot in §1 is in the spirit of [McDonald, Puleo and Tennenhouse](https://arxiv.org/abs/1806.08809) and uses the paired version of Astra 127. The fractional rounding in §3 reproduces the argument of [Cooper, Grzesik, Kabela and Kráľ, §3](https://arxiv.org/pdf/1909.07120) for selected families. Their asymptotic theorem motivates the dense step. I give a separate proof of the dense estimate needed here, so the tournament reduction has no black-box regularity or matching approximation assumption.

## Part I. Proofs

### 1. Contacts, books and a dynamic deficit

Two distinct arcs of a cyclic triangle determine its third. Given two pages \(abc,abd\) of one book, any two of their nonspine arcs from different pages are either both incoming at the same vertex, both outgoing there, or vertex-disjoint. No third cyclic triangle can use such a pair. Consequently distinct rows meet in at most one arc and there is no triple intersecting pairwise on three different arcs. Every clique with at least two rows has one common spine. A triangle sharing only a vertex costs no arc capacity. On a fixed four-set there are at most two cyclic triangles, since any three would have to share a spine with only two possible third vertices.

A book is hit at cost one. Deleting it and charging one packing unit requires an extension argument. If a page has both other arcs of multiplicity one, that page extends every packing after deletion. Thus deletion saves at least one unit of \(\sigma\). Without the two private arcs the packing number need not fall, as §7 illustrates.

**Pivot.** At a vertex \(v\) form the bipartite link with incoming and outgoing incident arcs as the two sides. Each row through \(v\) joins its incident arcs, with its third arc as label. Labels are distinct at this pivot. A link matching therefore packs rows. In any bipartite graph a maximum matching has a vertex cover of the same size. From unmatched left vertices follow unmatched edges to the right and matched edges to the left. No unmatched right vertex is reached, since reversing the path would enlarge the matching. Matched endpoints are reached together, and the unreached left and reached right vertices meet every edge and take one endpoint per matched pair.

Choose two edge-disjoint matchings \(M_1,M_2\) of maximum total size, \(p_i=|M_i|\). Each is maximum after deleting the other's edges. Child \(F_i\) deletes all rows through \(v\) and all rows using a label of \(M_i\). Then
\[
 \nu(F)\ge p_i+\nu(F_i),\qquad
 \tau(F)\le p_i+p_{3-i}+\tau(F_i),\qquad
 2\sigma(F)\ge\sigma(F_1)+\sigma(F_2).
\]
The packing extends by \(M_i\). Buy its labels and a link cover after deleting \(M_i\), then a child cover. Summing cancels the difference of matching sizes. This works even when one matching is empty. Isolated rows can instead be removed at a gain of one per row, by additivity on disjoint supports. Processing vertices in any order and averaging the two children proves \(\sigma\ge0\).

Here is the quantitative version used below. Let \(h(T)=\sum_{e\in T}(k_e-1)\). If \(m\) rows have \(h(T)\le r\), then
\[
 \sigma\ \ge\ m\,2^{-r}\binom{r+3}{3}^{-1}. \tag{1}
\]
Use a uniform vertex permutation, first collecting isolated rows through the current vertex, then pivoting on the remainder with a fair child choice. The expected total collected is at most \(\sigma\) by the preceding inequalities. Each neighbor of \(T\) has one outside vertex. No outside vertex can complete two arcs of \(T\), since for consecutive arcs \(ab,bc\) this requires both \(bv\) and \(vb\). The \(h(T)\) outside vertices are distinct. They precede all three vertices of \(T\) with probability \(1/\binom{h(T)+3}{3}\). Condition on such an order. At each of these outside pivots at most one child can kill a still present \(T\), by uniqueness of the label and disjointness of the two matchings. No other earlier vertex can kill it. Conditional survival is at least \(2^{-h(T)}\), with no independence assumption on the links. It is then isolated at its first vertex. Sum these probabilities. In particular, averages along this tree control the total gain without requiring a gain in each individual child.

### 2. A fractional bound from maximum packings

For completeness, finite fractional duality here follows from a short convex argument. Give each column \(j\) a positive capacity \(c_j\), used also as its covering cost. For nonempty rows take the convex hull \(K\) of their incidence vectors divided coordinatewise by \(c_j\). Let \(b=\min_{z\in K}\max_j z_j>0\). Normalizing row weights to sum one shows that the maximum fractional packing has value \(1/b\). For \(a<b\), minimize \(\sum_j(z_j-a)_+^2\) on the compact hull and put \(u_j=(z_j-a)_+\) at a minimizer. Differentiation along every segment in \(K\) gives \(u\cdot z'\ge u\cdot z\ge a\sum u_j\) for every \(z'\in K\). Normalize \(u\) to sum one and take a convergent subsequence as \(a\uparrow b\). The limit \(w\) satisfies \(w\cdot z'\ge b\), so \(w_j/(bc_j)\) covers at cost \(1/b\). Weak duality follows by summing the row constraints against any packing. A bound \(y_T\le\lambda\) on a row variable is represented by an extra column used only by that row, of capacity and cost \(\lambda\).

Fix a feasible fractional packing \(y\) of mass \(Y\). Among maximum ordinary packings choose \(M\) maximizing its total \(y\)-weight. A contact is a packed row sharing an arc. Every outside row has a contact. Let \(P_I\) be the outside rows whose only contact is \(I\). Their members must all use one anchor arc of \(I\), since otherwise two are disjoint by §1 and replace \(I\). Also \(y_P\le y_I\) for every \(P\in P_I\), by a single swap. Of the \(A\) active centers with nonempty groups let \(H\) have groups of size at least two. Call these heavy. There are \(D=\nu-A\) inactive centers. A residual outside row avoids every anchor. It has two or three contacts and misses every private competitor of each contact, by §1.

**A five-row calculation.** Let \(J=abc,\ R=dab,\ S=bce\) meet on the displayed two distinct arcs of \(J\). Here \(d,e\) are different outside vertices by orientation. Suppose \(R,J,S,Y',X,R\) is a conflict cycle with five different shared arcs. Then \(X=eda,\ Y'=ced\). Indeed the outer shared arcs of \(R,S\) are respectively \(da\) or \(bd\), and \(ce\) or \(eb\). In each of these four pairs \(pq,uv\) the tails are distinct and the heads are distinct. The common connecting arc must be \(qu\) or \(vp\), since it is consecutive with both. For \(da,ce\) the choices are \(ac\), forbidden by \(ca\), and \(ed\), giving the answer. For \(bd,ce\), \(dc\) forces \(cb\), while \(eb\) repeats \(S\). For \(da,eb\), \(ae\) forces \(ba\), while \(bd\) repeats \(R\). For \(bd,eb\) we get a loop or identical outer rows. This proves uniqueness. In the applications the five distinct intersections follow also from §1, since each adjacent pair of shared arcs differs and any repeated nonadjacent one would give a chord and a forbidden three-row intersection.

Two consequences suffice.

1. A residual row with two active contacts and no others cannot use a heavy center. Otherwise choose a private representative of the other center and then a disjoint one of the heavy center. At most one choice is blocked by §1 since the first representative avoids the other's anchor. With the residual row this augments two to three. Likewise a residual row with three heavy contacts is impossible. Keep two candidates per group. Between any two groups at most one candidate pair conflicts, by the five-row calculation with the residual row as \(J\) and the two centers as \(R,S\). Of eight triples of choices at most six are blocked. A disjoint triple augments with the residual row.
2. For a fixed inactive \(J\), all residual two-contact rows with other contact heavy use at most **one** arc of \(J\). Otherwise take two such rows \(R,S\) on different arcs. They are disjoint. If their heavy contact is the same, add any of its competitors to \(R,S\) to augment. For distinct contacts \(I,K\), at most one member of \(P_I\) meets \(S\) and at most one member of \(P_K\) meets \(R\), by §1. Both events together are impossible. The cycles \(R,J,S,P_I',I,R\) and \(R,J,S,K,P_K',R\) would place \(I=P_K'\) by uniqueness, although only one is packed. Thus both groups retain a choice and one retains at least two. Choose from the smaller remaining group first and avoid it in the other. Insert both representatives and \(R,S\) for \(I,K,J\), a contradiction.

Write \(C,C_A,C_H\) for total center weight, active center weight and heavy center weight, \(Q\) for private competitor mass, \(Z\) for mass of outside rows with three contacts, and \(U\) for total unused capacity on the \(3\nu\) packed arcs. Counting incidences gives
\[
 S_0:=2Y-3\nu=Q-C-Z-U\le aH-Z,\qquad
 a=1\ \text{or, at cap }d\ge2,\ a=(d-2)/d. \tag{2}
\]
Indeed each singleton group contributes at most zero to \(Q-C\). A heavy group contributes at most \(\min((d-1)y_I,1-y_I)-y_I\le(d-2)/d\) by the swap and the anchor capacity, or at most one without a cap.

Now count the two nonanchor slots of each heavy center. Their total capacity satisfies
\[
 2H\le 2C_H+U+D+(A-Q-C_A)+2Z.
\]
Centers and unused capacity give the first two terms. Residual two-contact rows use at most \(D\) by the two consequences above. Two-contact rows hitting an anchor use at most one heavy nonanchor each and have total mass at most the remaining anchor capacity \(A-Q-C_A\). A three-contact row uses at most two heavy nonanchors by consequence 1. Substitution into (2) and \(2C_H\le C+C_A\) give \(S_0\le\nu-2H+Z\). Twice the first bound on \(S_0\) plus \(a\) times the second gives \((2+a)S_0\le a\nu\). This proves
\[
 \boxed{\tau^*=\nu^*\le5\nu/3},\qquad
 \boxed{(3d-2)\nu^*\le(5d-4)\nu}.
\]
In particular the cap-three fractional coefficient is \(11/7\). No integral rounding is implicit here.


### 3. A sparse exceptional family and a dense estimate

**Rounding the cover.** For any selected family,
\[
                         5\tau\le9\tau^*. \tag{3}
\]
Take optimal fractional cover \(x\) and packing \(y\). If some \(x_e\ge5/9\), buy \(e\) and induct on the remaining rows, where restricting the cover saves at least \(5/9\). Otherwise assign independent fair bits to the vertices. Use thresholds, in ninths, of \(5\) on arcs from bit 1 to bit 0, \(b\) in the reverse direction and \(c\) within parts. Choose \((b,c)=(4,0),(3,1),(2,2)\) with respective probabilities \(6/10,3/10,1/10\). Buy arcs whose weight strictly exceeds their threshold divided by nine. A crossing cycle has one of each kind, and its 5-threshold arc has weight strictly below threshold. An internal cycle has total thresholds at most \(6/9\). Either way the cycle is hit.

At zero the purchase probability is zero. In successive buckets \(((i-1)/9,i/9]\), \(i=1,\ldots,5\), it is \(12,18,21,24,30\) in units of \(1/40\), by weighting the three arc kinds by \(1/4,1/4,1/2\). On every row with \(y_T>0\) the cover has sum one, and each positive cover column has packing load one. Both statements follow by equality in the two sums for weak duality. For three weights summing to one, two probabilities of 30 leave the third at most 12. A 30 and a 24 leave at most 18. A 30 with both others at most 21 also gives at most 72, as do three entries at most 24. Summing probabilities against the tight column loads proves (3).

**A matching lemma for linear triples.** In any finite three-uniform set system with pairwise intersections of size at most one, if each weight of a feasible fractional packing is at most \(\lambda=10^{-32}\), one can pack at least \(99/100\) of its mass. Here is a finite proof with intentionally generous scales.

Use \(p=1/1000,\ r=1-p,\ \Delta=10^{-24}\). In one round with current weights \(y_T\le\Delta\), mass \(Y\), independently propose each row with probability \(p y_T\). Keep proposals meeting no other proposal. Conditional on its own proposal, a row sees another with probability at most \(3p\) by the union bound. The expected gain is at least \(p(1-3p)Y\).

Delete all columns touched by proposals, including collisions. A column \(e\) would survive with probability \(s_e=\prod_{T\ni e}(1-py_T)\ge r\). With independent extra coins retain each untouched column with probability \(r/s_e\). For any set \(B\) of at most five columns the probability all survive is exactly
\[
 r^{|B|}\prod_{T:|T\cap B|\ge2}(1-py_T)^{1-|T\cap B|}.
\]
This follows by canceling the separate untouched probabilities against the joint one. The sum of the excess exponents \(|T\cap B|-1\) is at most \(\binom{|B|}2\) by linearity. The product lies in \([1,1+\Delta]\), since \((1-p\Delta)^{10}\ge1-10p\Delta\ge1/(1+\Delta)\).

Give every surviving row provisional weight \(y_T/r^2\), all others zero. The expected mass is at least \(rY\). Condition on survival of \(e\), with old load \(L\le1\). Its new provisional load \(X\) has mean between \(L\) and \((1+\Delta)L\). Distinct rows on \(e\) use five columns together, so the off-diagonal second moment is at most \((1+\Delta)L^2\). The diagonal is at most \((1+\Delta)\Delta L/r^2\le2\Delta L\). Hence the variance is at most \(3\Delta L\). If \(L<1/2\), deterministically \(X\le L/r^2<1\). Otherwise
\[
 \mathbb E(X-1)_+\le \Delta L+\sqrt{3\Delta L}\le6\sqrt\Delta\,L
\]
by the mean bound and Cauchy–Schwarz. Trim excess successively at all columns by decreasing incident weights until feasible. This can only reduce subsequent excesses. Since \(\sum L=3Y\), the next expected mass is at least \((r-18\sqrt\Delta)Y\). All kept proposals across rounds are disjoint by deletion.

Run 5000 rounds. No weight exceeds \(\lambda r^{-10000}\le\Delta\). With \(u=r-18\sqrt\Delta\), expected total gain divided by initial positive mass is at least
\[
 p(1-3p)\frac{1-u^{5000}}{1-u}>\frac{99}{100}.
\]
For the elementary powers used here, binomial expansion gives \(27/10 < (1000/999)^{1000}<3\). For the lower bound take terms through degree five. For the upper bound one can instead expand \((999/1000)^{1000}\) through degree five, a lower bound by the decreasing alternating tail, giving more than \(1/3\). Thus \(r^{5000}<7/1000\) and \(r^{10000}>10^{-8}\). The last gain comparison is \(p(1-3p)(993/1000)>(99/100)(p+18\cdot10^{-12})\). Some outcome attains the asserted bound.

**Decomposition.** Optimize fractional packing with this row cap \(\lambda\), obtaining value \(Y\le100\nu/99\). By §2 its dual is
\[
 \sum_e x_e+\lambda\sum_T z_T=Y,\qquad
 x,z\ge0,\qquad \sum_{e\in T}x_e+z_T\ge1.
\]
Set \(E=\{T:z_T>1/100\}\). Then \(|E|\le 10^{34}(100/99)\nu\). On \(F\setminus E\), \(100x/99\) covers fractionally, so (3) yields
\[
 \tau(F\setminus E)\le \tfrac95(100/99)^2\nu\le37\nu/20,\qquad
 \tau(F)\le37\nu/20+2\nu(E). \tag{4}
\]
The last step uses §1. For example \(\nu(E)\le\nu/32\) gives \(80\tau\le153\nu\) with no multiplicity or width bound. This is a test on any optimal capped dual. The same proof works whenever the rows left uncovered by the rounded first cover have packing number at most \(\nu/32\).

**Packing the exceptions first.** There is a second test even when \(E\) has large packing number. Write \(X=\sum_e x_e\), take an optimal capped packing \(y\) as above and let \(P\) be any maximum packing in \(E\), of size \(s\). Let \(L_P\) be the mass of \(y\) on rows meeting the union of \(P\), counting each lost row only once. For every host and selection one has
\[
 Y-L_P\ge(19/20)X\quad\Longrightarrow\quad
 \sigma(F)\ge (\nu-s)/20+\sigma(E). \tag{4a}
\]
Indeed the surviving fractional packing rounds by the linear-triple lemma, and every rounded row avoids \(P\). Thus \(\nu-s\ge(99/100)(Y-L_P)\). Rounding \(100x/99\) on the nonexceptional rows costs at most \(20X/11\) by (3). Under the hypothesis this is at most \(39(\nu-s)/20\), since \((39/20)(99/100)(19/20)\ge20/11\). Add an optimal cover of \(E\) and rearrange.

This gives a genuine constant gap on the class satisfying the test. Put \(K=2\cdot10^{34}\), so \(|E|\le K\nu\). For \(s<\nu/2\) the saving is at least \(\nu/40\). Otherwise sum the loads **in \(E\)** over the members of \(P\). Each outside row of \(E\) meets at most three of them, so the sum is at most \(3K\nu\). At least \(\nu/4\) members have load at most \(12K\). Apply (1) inside \(E\) for a saving of at least
\[
           \frac{\nu}{4\cdot 2^{12K}\binom{12K+3}{3}}.
\]
This applies without bounding the number of incident rows in the original family, even on the exceptional arcs. For a sequence with \(\sigma/\nu\to0\), eventually every optimal capped primal-dual pair and every such \(P\) must therefore have \(L_P>Y-(19/20)X\) and \(s>\nu/32\). Neither condition by itself supplies the missing unrestricted contradiction.

**Why dense full systems admit a stronger conclusion.** For every \(\eta>0\) there is an explicit \(N(\eta)\) such that every oriented graph on \(n\ge N(\eta)\) vertices, with all its rows selected, satisfies
\[
                   \tau\le37\nu/20+\eta n^2. \tag{5}
\]
After buying the cover for \(F\setminus E\) in (4), every actual remaining cyclic triangle belongs to \(E\). Since \(\nu\le n^2\), there are at most \(K n^2\) such triangles, where \(K=2\cdot10^{34}\). The following removal argument gives the claimed threshold.

Put \(\gamma=\min(\eta/20,1/100)\), \(k_0=\lceil2/\gamma\rceil\), \(k_{i+1}=k_i 2^{2k_i}\), \(m=k_{\lceil\gamma^{-5}\rceil+1}\) and \(\beta=\gamma/m\). Take
\[
 N(\eta)=\max\{k_0,\ \lceil 2/\gamma\rceil,\ 1+\lceil 2K/(\gamma^3\beta^3)\rceil\}.
\]
Start with \(k_0\) classes differing in size by at most one, so the largest has size at most \(\gamma n\). For classes \(A,B\) use directed density \(d(A,B)\) from \(A\) to \(B\), with denominator \(|A||B|\). An ordered pair of distinct classes is irregular if some \(X\subseteq A,Y\subseteq B\) of relative sizes at least \(\gamma\) have density differing by more than \(\gamma\). While the total \(|A||B|\) of irregular pairs exceeds \(\gamma n^2\), split each class by all its chosen witness sets, one pair of witnesses per irregular ordered pair. There are at most \(2k\) cuts per class for \(k\) classes. The energy
\[
             n^{-2}\sum_{A,B}|A||B|d(A,B)^2
\]
including diagonal pairs lies in \([0,1]\). Its increase on each old rectangle equals the weighted mean squared change of density times the rectangle's mass, by expanding the square. This is nonnegative and on an irregular rectangle exceeds \(\gamma^4\) times its mass, by restricting to the witness subrectangle and using the square of its mean change. Thus every refinement gains more than \(\gamma^5\), giving at most \(m\) final classes.

Delete internal arcs, arcs incident with any class of size below \(\beta n\), arcs in irregular ordered pairs, and arcs in ordered pairs of density below \(2\gamma\). The costs are at most \(\gamma n^2,2\gamma n^2,\gamma n^2,2\gamma n^2\), respectively. If a cyclic triangle remains, its classes \(A,B,C\) in cyclic order are distinct. In the graph before cleaning, all but at most \(2\gamma |A|\) vertices of \(A\) have at least \(\gamma |B|\) out-neighbors in \(B\) and \(\gamma |C|\) in-neighbors in \(C\). For either failure, a larger exceptional set itself witnesses irregularity. For each good vertex, regularity from \(B\) to \(C\) gives at least \(\gamma^3|B||C|\) connecting arcs. Thus there were at least \((1-2\gamma)\gamma^3\beta^3 n^3>K n^2\) cyclic triangles, counted once in the fixed class order. This contradiction proves (5). For arbitrary selections, unselected triangles can remain in unlimited numbers and this removal inference fails.


### 4. Tournaments · separating intervals from crossing triangles

Here and in §5 the tournament is complete and **all** cyclic triangles are selected. Use an order minimizing the number \(B\) of backward arcs. Positions increase from left to right. A backward arc \(j\to i\), \(i<j\), has span \([i,j]\) and length \(\ell=j-i\). Let \(B(I)\) count backward arcs internal to a position interval \(I\).

**Basic order bounds.** We have \(\nu\le B\le3\tau\le6\nu\). Every directed triangle has a backward arc. To prove the middle bound, start with a triangle cover \(C\). At a candidate pivot vertex \(v\), place its in-neighbors before it and out-neighbors after it. The immediate backward arcs between the two sides are counted by the number of cyclic triangles through \(v\). The sum of these costs over all \(v\) is three times the triangle count. Let the loss at \(v\) count cover arcs outside the interiors of the two children. Assign each triangle to a cover arc and charge that arc at the opposite pivot. It crosses the children, and the arc and opposite vertex determine the triangle. Hence the sum of losses is at least the triangle count. Choose a pivot of cost at most three times its loss and recurse on both sides with their restricted covers. This constructs an order costing at most \(3|C|\).

At either end of any interval of length \(\ell\) in position differences, at most \(\ell/2\) of the arcs from that endpoint to the rest are backward, since moving that endpoint to the other end cannot help. Thus every backward \(j\to i\) has a witness \(i\to k\to j\) inside the span. Among \(\ell-1\) candidates, at most \(2(\ell/2-1)=\ell-2\) fail the two direction tests. Both the pivot ordering and the endpoint tests use completeness.

**Short arcs.** For integer \(R\ge1\), if at least \(B/1000\) backward arcs have length at most \(R\), put \(H_0=10^5(R+1)^2\). At most \(2B/H_0\) positions have more than \(H_0\) incident backward arcs. For each short arc choose one witness as above. A position lies in at most \(3(R+1)^2\) such triples, by considering its role as either endpoint or middle. So at least \(B/2000\) distinct witnessed rows avoid the high positions. Distinctness holds since each has just one backward arc. Every arc of each such row has multiplicity at most \(R+2H_0\). A third vertex outside its endpoints' interval requires a backward arc incident to one of those endpoints, and there are at most \(R\) interior choices. Apply (1) with \(r_0=3(R+2H_0)\).

**Partition lemma.** Let \(L\ge2\) be an integer. Call a backward arc dense at level \(a>0\) if it is in an interval \(J\) with \(B(J)\ge a|J|^2\). There is a partition into consecutive blocks with
\[
 \sum_{P:\,|P|>1}|P|^2\le121L^2 B/a,\qquad
 \#\{\text{dense arcs crossing blocks}\}\le52B/L. \tag{6}
\]
Process all such intervals in nonincreasing size. For an interval of size \(s\) pad it by \(Ls\) positions on both sides, using the full integer line. Keep the interval as a core if this pad misses all earlier kept pads. Core intervals are disjoint, so their squared sizes sum to at most \(B/a\).

Expand each kept core by a uniform integer radius in \([4Ls,5Ls]\) on both sides, clipping to the host order. In the same processing order assign each still unassigned contiguous component of each expansion its own block. Leave other positions singleton. Each expansion has size at most \(11Ls\), and splitting can only reduce the sum of squares. This proves the first bound for every outcome.

Fix a witness interval \(J\) of size \(t\) for a dense arc. A kept core of size \(s\ge t\) covers all of \(J\) upon expansion, since either \(J\) was kept or its pad met that of an earlier core and all its points have distance at most \((2L+1)s\) from that core. For its endpoints to separate, an expansion of size parameter \(s\ge t\) must intersect \(J\) without containing it. Indeed the first expansion meeting \(J\) would otherwise assign all of \(J\) together. Such a partial intersection has probability at most \(2t/(Ls)\), counting radii at each boundary. For \(u=2^k t,\ u\le s<2u\), potential core left endpoints lie between \(\min J-(10L+2)u\) and \(\max J+10Lu\). They are separated by at least \(2Lu\), by the disjoint pads. There are at most 13, so summing over \(k\ge0\) bounds the cut probability by \(52/L\). Expectation proves the second bound simultaneously with the first.

**Sparse crossing lemma.** Use
\[
             L=10^6,\qquad \delta=10^{-6},\qquad \rho=10^{-32}.
\]
Suppose a partition satisfies the square bound in (6) for \(0<a\le1\). Put \(b=\rho a\). Consider crossing backward arcs of length at least \(1/\delta\) for which **every** interval \(I\) containing the arc satisfies \(B(I)< b|I|^2\). There is a packing of triangles using only crossing arcs, one for each such backward arc except at most \(3B/10000\) failures.

First discard arcs with an endpoint block of size \(s>\delta\ell\). Such a block is nonsingleton, and the arc is in its padding by \(\lceil s/\delta\rceil\) on either side. If even one candidate occurs there, this padded interval contains at most \(25bs^2/\delta^2\) backward arcs by the assumed sparsity. By (6) the total loss is at most \(3025 L^2\rho B/\delta^2\le B/10000\).

For each remaining candidate let \(d_i,d_j\) count backward neighbors of the corresponding endpoints toward each other in the inclusive span, counting the arc itself. Call an endpoint busy when its count is at least \(\delta\ell\). Discard candidates with both endpoints busy. For the count, group lengths by \(r\le\ell<2r\) with \(r\) a power of two. Partition positions into consecutive intervals of size \(r\), with a possible short last one. For each, let \(K'\) be its union with the next two if available. Every candidate starting at a left position in that first interval lies in \(K'\). If any occurs there, \(B(K')\le9br^2\). Let \(w\) be the number of backward arcs in \(K'\) of length at least \(\delta r/2\). Each busy endpoint has at least \(\delta r/2\) neighbors counted by \(w\) in the required direction, since fewer than \(\delta r/2\) positions are closer. Thus at most \(2w/(\delta r)\) positions qualify in each role, and their product is at most \(36bw/\delta^2\). Each arc contributes to \(w\) at most three times per scale, and at at most 26 scales since its length is between \(\delta r/2\) and \(3r\). The loss is at most \(108\cdot26 bB/\delta^2\le B/10000\).

Process the remaining candidates by nondecreasing length, ties arbitrary. For each designate one light endpoint, and refer to the other as the charged endpoint. Choose a middle position strictly inside the span, outside both endpoint blocks, with two unused forward legs and previous middle count below \(\delta\ell\). Pack the triangle if possible. Otherwise log one failure at the charged endpoint on the side of the candidate.

Here is the full failure count. Every prior use of a middle in the span came from a backward arc in \([i-\ell,j+\ell]\) clipped to the order, of size at most \(4\ell\). This interval contains the current sparse arc. The sum of those middle counts is at most \(16b\ell^2\), excluding at most \(\delta\ell\) choices at the middle-count test since \(16b\le\delta^2\). Each endpoint itself has previously been used as a middle at most \(\delta\ell+1\) times by the greedy rule, excluding at most \(4\delta\ell\) positions per endpoint even counting both legs. The endpoint blocks exclude at most \(2\delta\ell\) further positions.

At the light endpoint at most \(2\delta\ell\) positions fail by a wrong direction or a used forward leg from a previous use as an endpoint on this side. At the charged endpoint let the count be \(d\), with \(f\) earlier failures charged there on this side. Wrong directions exclude \(d-1\). Previous successful uses on this side exclude at most \(d-1-f\), since a prior arc with this same endpoint and side has strictly shorter length and is in the span. Use on the opposite side cannot consume a forward leg inside the span. A failure therefore gives
\[
             \ell-1\le 2d-2-f+13\delta\ell .
\]
It follows that \(d\ge\ell/3\) and \(f+1\le13\delta\ell\) using \(2d\le\ell\). At the last failure of each position and side, all its charges are thus at most \(39\delta\) times its total backward count on that side. These counts sum to \(2B\), giving at most \(78\delta B\le B/10000\) failures. This proves the lemma. Contiguity ensures every leg crosses blocks, and each packed triangle uses only its own backward arc.

### 5. The uniform tournament theorem

Here are parameters independent of the tournament. Put
\[
 a_{\min}=\rho^{9999},\quad
 \eta=\frac{a_{\min}}{10^4\cdot121L^2},\quad
 R=\max\{N(\eta),10^6\},\quad H_0=10^5(R+1)^2,\quad r_0=3(R+2H_0),
\]
\[
               \boxed{\epsilon_T=\frac{1}{2000\cdot 2^{r_0}\binom{r_0+3}{3}}}.
\]
If \(B=0\) there is nothing to prove. If the short-arc case of §4 holds, (1) gives \(\sigma\ge\epsilon_T B\ge\epsilon_T\nu\).

Otherwise assign to each backward arc the maximum of \(B(I)/|I|^2\) over intervals containing it. Among the 10000 disjoint bands \([\rho^{i+1},\rho^i)\) for \(0\le i<10000\), one contains at most \(B/10000\) arcs. Choose its upper level \(a=\rho^i\). Use (6). The crossing arcs above or at \(a\) number at most \(52B/L\). Those in the chosen band cost at most \(B/10000\). Those below it of length at least \(1/\delta\) qualify for the sparse crossing lemma.

For blocks of size at least \(N(\eta)\), use (5) inside each block. All smaller internal backward arcs and all short crossing arcs of length below \(1/\delta\) together number less than \(B/1000\) because their lengths are at most \(R\). Buy the smaller blocks' internal backward arcs and **all** crossing backward arcs. This hits every crossing triangle, since a cycle cannot move weakly forward in block index with at least one strict increase around a closed walk. If \(P\) is the sum of large-block packing numbers and \(Q\) the size of the crossing packing just constructed, \(P+Q\le\nu\) by arc-disjointness. The dense errors sum to at most \(\eta\cdot121L^2 B/a\le B/10000\). Including the short, dense crossing, band and three sparse losses gives
\[
 \tau\le(37/20)P+Q+2B/1000\le(37/20+12/1000)\nu<15\nu/8.
\]
Together these cases prove \(\tau\le(2-\epsilon_T)\nu\). The very small constant is a consequence of converting a dense estimate to an all-orders bound. The proof gives the stronger \(15/8\) in the second case alone.

For a selection \(F\) in a tournament with omitted rows \(G\), a packing of the full family splits between them. Hence \(\tau(F)\le(2-\epsilon_T)(\nu(F)+\nu(G))\). For instance \(\nu(G)\le\epsilon_T\nu(F)/4\) suffices for a gap of \(\epsilon_T/2\). Completion of an arbitrary orientation provides no such estimate in general.


### 6. Cap three · packing by neighborhood deletion, covering by joint marks

Let \(k(T)\) be the sorted triple of multiplicities of a row. The following two estimates have different proofs. The left column of rational weights works for any linear triple system without three rows meeting on three different columns, at column cap three. The cover uses orientation.

| \(k\) | packing weight \(w(k)\) | net loss \(L(k)\) | cover charge \(c(k)\) |
|---|---:|---:|---:|
|111|1|1|peel|
|112|1/2|1|peel|
|113|1/3|1|peel|
|122|2/5|1|5983/9000|
|123|153/500|368/375|5327/9000|
|133|431/1625|1|1819/3500|
|222|17/50|1|29/50|
|223|1049/3750|1|943/1800|
|233|44019/178750|1|5903/12600|
|333|617603/2770625|1|869/2100|

#### 6.1 Packing

For a profile \(k\) put \(d=\sum_i(k_i-1)\) and \(g_i=w(k-\mathbf e_i)-w(k)\) when \(k_i>1\), always resorting after a decrease. The ten weights satisfy
\[
 \nu\ge\sum_{T\in F}w(k(T)),\qquad
 L(k)=(1+d)w(k)-\sum_{i:k_i>1}(k_i-1)(d-k_i+1)g_i\le1. \tag{7}
\]
Here are the arithmetic details for the induction. The nonblank entries are the gains for decreasing a column of the indicated multiplicity.

| \(k\) | \(d\) | \(g_2\) for a 2 | \(g_3\) for a 3 |
|---|---:|---:|---:|
|111|0| | |
|112|1|1/2| |
|113|2| |1/6|
|122|2|1/10| |
|123|3|41/1500|47/500|
|133|4| |53/1300|
|222|3|3/50| |
|223|4|197/7500|113/1875|
|233|5|3391/178750|359/10725|
|333|6| |129383/5541250|

For a fixed multiplicity the gain never increases as \(d\) strictly increases, including comparisons across ties with the next level, by cross-multiplication. Lowering other coordinates can therefore only increase the gain on a given unchanged coordinate. Thus simultaneous decreases by one on distinct coordinates earn at least the sum of their individual gains. Substitution in (7) gives the displayed losses.

Induct on the number of rows, with zero for the empty system. For each possible root \(R\), pack it and delete its closed conflict neighborhood \(N[R]\). A survivor \(T\) loses at most one neighbor per column, since two lost neighbors on one column would meet \(R\) away from that column and contradict §1. Sum the losses in total weight over all roots. A deleted \(T\) costs \((1+d_T)w(k(T))\) over the sum. For every ordered adjacent pair \(T,U\) on column \(e\) of multiplicity \(k_e\), there are exactly \(d_U-k_e+1\) roots deleting \(U\) while preserving \(T\). They are the neighbors of \(U\) off that column, all avoiding \(T\) by §1. This earns at least \(g_e(T)(d_U-k_e+1)\). Pairing this expression with its reverse, replacing the opposite degrees by the respective own degrees can only lower the sum, since
\[
                 (g_e(T)-g_e(U))(d_U-d_T)\ge0.
\]
The net loss summed over roots is at most \(\sum_T L(k(T))\le |F|\). Some root loses at most one. Apply induction after that deletion and add the root. This proves (7).

#### 6.2 Cover

Whenever a row has at least two multiplicity-one arcs, use the book step of §1 and induct for the final ratio. In the remaining case call a row **mixed** if just one of its arcs has multiplicity one, **pure** if none do. Only arcs of multiplicity at least two are called shared in this section.

Choose a uniform vertex order. Provisionally buy every backward shared arc. A mixed row with both shared arcs forward makes a repair request, of probability \(1/6\) since the shared arcs form a directed path. Mark a backward shared arc if every incident row has another backward shared arc. Join marks that occur together in a row. This simple graph has maximum degree at most three, since no row has three backward arcs. It is triangle-free by §1, as a triangle of marks would require three different rows.

A triangle-free graph with \(v\) vertices and \(e\) edges has an independent set of size at least \((3v-e)/5\). Delete vertices of degree at least three until the maximum degree is at most two, which does not decrease \(3v-e\). Each remaining path on \(s\) vertices has an independent set of size \(\lceil s/2\rceil\ge(2s+1)/5\), and each cycle has one of size \(\lfloor s/2\rfloor\ge2s/5\) since odd cycles have length at least five. Combine the sets. Remove such an independent set of marks from the purchase. Each originally hit row retains at least one arc.

Let \(h_e\) count mixed rows using a shared arc \(e\), with \(k=k_e\). For \(h_e=2\) join its two mixed rows if both request repair. The request graph is simple and triangle-free by §1 and the restriction to exactly two mixed users. It has maximum degree two because a mixed row has two shared arcs. It has a matching of at least two fifths of its edge count, by alternating along paths and cycles as above. Each matched pair needs only one repair. Its potential edge occurs with probability at least \(1/24\), since the two forward-path tests together orient a tree on four vertices (the two distinct third vertices each attach once to the common arc). An oriented tree has an extending order by repeatedly taking a source. The expected repair cost is therefore at most the mixed row count divided by six, less \(1/60\) per shared arc with \(h_e=2\).

It remains to count the expected vertices and edges of the mark graph. If \(e=yx\) with \(x<y\) in the order, no third vertex on it may lie between \(x,y\). A mixed row additionally prescribes which exterior side its third vertex occupies, since the other shared arc must be backward. For \(h=h_e\), let \(a\) of the prescriptions be below \(x\), \(h-a\) above \(y\). The unconditional mark probability is
\[
       p_e=\frac{a!(h-a)!}{(h+1)!(k+2)}.
\]
Indeed \(x,y\) must be consecutive in that order among \(k+2\) vertices, of probability \(1/(k+2)\). Contract that pair into one symbol. In the induced order of the symbol and \(h\) prescribed vertices the required fraction is \(a!(h-a)!/(h+1)!\).

For shared arcs of degrees \(k,l\) in one row, their joint mark probability ignoring all mixed prescriptions is
\[
         p_{22}=11/120,\qquad p_{23}=p_{32}=13/180,\qquad p_{33}=71/1260.
\]
Here and below a pair probability is unconditional. Name the arcs \(yx,zy\), so both backward forces \(x<y<z\). The extra third vertices for the first and second arcs are all distinct from one another by orientation, since a common one would complete two consecutive arcs. Distinguish one extra vertex \(u\) of the first and \(v\) of the second. The counts below have denominator \((k+l+1)!\), with rows \(u<x,u>y\), columns \(v<y,v>z\).

| \(kl\) | first row | second row |
|---|---:|---:|
|22|3, 1|4, 3|
|23|15, 5|18, 14|
|32|14, 5|18, 15|
|33|81, 29|93, 81|

For a reproducible hand count, distribute \(k-1\) distinct first vertices into gaps \(0,2,3\) and \(l-1\) second vertices into gaps \(0,1,3\) of the ordered triple \(x,y,z\), numbering from zero. Respect the indicated restrictions on \(u,v\). For each assignment with gap sizes \(n_i\) add \(\prod_i n_i!\). There are at most \(3^4\) assignments. For example in cell \(u<x,v>z\) of 33, the two remaining vertices give products \(6,2,4,2,1,2,4,2,6\) in lexicographic gap order, totaling 29.

Use additional restrictions when an endpoint arc has \(h=1\) and this pair lies in a pure row. Its one prescribed vertex can serve as \(u\) or \(v\). Requiring the exterior choice (\(u<x\) or \(v>z\)) reduces the corresponding unrestricted probability by at least \(44/100\) of that probability. Requiring the other choice reduces it by at least \(26/100\). When both endpoints are restricted, the two reductions can be **added**. These are the four row and column sums and four single cells in each table, compared to the table total. For instance in 33 the exterior-exterior cell is \(29/284\le12/100\), the two mixed cells are \(81/284\le30/100\) and the remaining cell is \(93/284\le48/100\). For one arc in a pure row the two possible adjacent pairs place that arc in opposite roles, so its one prescription gives one exterior and one other reduction. Since \(p_{kl}\ge p_{k3}\), its total rebate in the expected cover cost, including the edge coefficient \(1/5\), is at least
\[
                        b_k=(7/50)(k-1)p_{k3}
\]
over its \(k-1\) pure rows.

For clarity, start the vertex calculation with the approximation \((1-h/2)/(k+2)\) to \(p_e\), exact for \(h=0,1\). We can charge a rebate \(b_k\) per mixed incidence even for \(h\ge2\). In those cases use the vertex surplus and the request matching instead of any joint-probability reduction at this endpoint. The check is
\[
 \frac35\left(p_e-\frac{1-h/2}{k+2}\right)+\frac{\mathbf1_{h=2}}{60}
 \ \ge\ h b_k .
\]
For \((k,h)=(2,2),(3,2),(3,3)\) the minimum probabilities are \(1/24,1/30,1/60\), respectively. The left sides are at least \(1/24,11/300,7/100\), which imply the three comparisons. No repair saving or mark reduction is counted twice.

For each profile let \(J\) be the **list** of its shared entries. The resulting upper bound on the expected cost is \(\sum_T c(k(T))\), where
\[
 c(k)=
 \sum_{j\in J}\frac{1/2-3/(5(j+2))}{j}
 +\frac15\sum_{\{i,i'\}\subseteq\mathrm{positions}(J)} p_{J_i J_{i'}}
 +\mathbf1_{|J|=2}\left[\frac16+
 \sum_{j\in J}\left(\frac{3}{10(j+2)}-b_j\right)\right].
\]
The first term splits the basic backward cost and mark credit evenly among the incident rows. The second counts the potential marked pairs, each in its unique row. The last includes requests, the linear correction for \(h\) and the rebates. Substitution gives the cover column of the table. On each nonpeel line \(25c(k)\le49w(k)\) by cross-multiplication. Together with (7), induction for book deletions proves
\[
                      \boxed{25\tau\le49\nu}.
\]
At exact multiplicity three use just the 333 line for \(50\tau\le93\nu\). The coefficient \(49/25\) is below \(144/73\) since \(49\cdot73=3577<3600\). The method replaces a bounded-load deficit estimate by a packing lower bound for an abstract class of set systems and a separate orientation-dependent cover. The integral cap-three problem at \(3/2\) remains unsettled here.


## Part II. Explicit obstructions and finite verification

### 7. Failed transfers and witnesses

**Buying a book need not pay for a packed row.** On distinct \(a,b,c_i,d_i\), take \(abc_i,bc_id_i\) for \(1\le i\le k\). The \(k\) outside rows are disjoint. Each pair at index \(i\) is hit by \(bc_i\), proving \(\tau=\nu=k\). Deleting the entire \(ab\)-book leaves packing number \(k\). On the book alone the ratio is one for every \(k\). The two-private-arc hypothesis in the book step is one way to ensure the required extension.

**A local gain at every pivot is too much to require.** Take three classes of size \(k\ge2\), all arcs directed cyclically between the classes and no others. The link at each vertex is complete bipartite of side size \(k\). Two disjoint perfect matchings exist by shifts zero and one, so both link costs in the paired pivot are \(k\). Every opposite label has multiplicity \(k\). The displayed local accounting pays \(2k\) for \(k\) packed rows, with no free labels. Yet the rows \((i,j,i+j\bmod k)\) in class order partition the arcs, since any two indices determine the third. All \(k^2\) arcs from the first class to the second cover, giving \(\tau=\nu=k^2\). This also gives the 27-row test at \(k=3\).

**A small number of exceptional rows relative to the ambient order is insufficient.** Use \(q\) disjoint copies of the tournament on \(\mathbb Z/5\) with steps \(1,2\), with all inter-copy arcs going forward in block order if a tournament is wanted. Its rows in each copy are the five translates of \((0,1,3)\), by the step equation \(1+2+2=5\). Their conflict graph is a five-cycle, with one private arc per row. Thus \(\nu=2q,\tau=3q,\nu^*=5q/2\). Indeed independent pairs and adjacent-pair covers give the integer values, each shared arc covers two rows, and weight \(1/2\) on each row or on each shared arc certifies the fractional values. At cap \(\lambda\) in §3, taking \(x=0,z=1\) on all rows is optimal by the feasible row weights \(\lambda\). Then \(E=F\). Even an \(O(n)\) remainder can cost the entire optimum. If just one copy is selected in this host, the ambient minimum backward count is at least \(2q\) while the selected \(\tau\) is three. Thus §4's order bound fails for selections. For incomplete full hosts a disjoint union of directed four-cycles has no cyclic triangles at all, yet each component needs a backward arc in every order.

**The two exclusions do not imply equality.** Steps \(1,-2\) modulo seven give exactly the seven consecutive triples, since the three step sum must vanish modulo seven. The underlying complement is the seven-cycle of distance three, so the host has no four-clique and hence no regular five-tournament. The row conflict graph is \(C_7\), yielding \((\nu,\tau,\tau^*)=(3,4,7/2)\) by the same cycle count. For a second obstruction, add a new vertex \(x_i\) on each rim edge to the steps \(1,-2\) construction on odd \(k\ge5\), adding the row \((i,i+1,x_i)\). These added rows pack and the \(k\) step-one arcs cover. Any collection of disjoint old rows displaces two distinct added rows per old row, so the added packing is the unique maximum. The old rows project to pairs on an odd cycle of its step-one arcs. They cannot all be split by two colors.

**The anchor restriction.** The following two families, from Astra 127, are kept as separate tests. Concatenated digits denote cyclic rows.

* Eight vertices, full, \(I(5,2)\)-free — `012 013 124 205 136 246 056 367 467 567`.
* Nine vertices, selected, \(K_4\)-free — `012 013 124 205 053 136 174 265 534 618 745 658`. Its support adds `134 365 245 126` if all rows are taken.

For eight vertices there is no five-clique. Vertices \(3,4,5\) are independent, 7 sees only \(3,4,5,6\), and none of \(3,4,5\) sees all of \(0,1,2\). For nine, 7 and 8 each have three neighbors including the nonadjacent pair \(1,5\). The other vertices split into independent sets \(\{0,4,6\},\{1,5\},\{2,3\}\). The listed arcs give these checks directly. The finite results below show why consequence 2 in §2 distinguishes heavy active centers from singleton groups.

### 8. What the verifier checked

Run from the repository root with

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/tuza/astra128_global_oriented_tuza_below_two/verify_astra128.py
```

The script uses integers and `fractions.Fraction`. The following are computational results. None of the universal proofs assumes that an inequality extrapolates from this census.

**Enumeration.** Extend each tournament representative by each choice of incident directions at a new vertex. Sort vertices by outdegree, then minimize the upper-triangle bit word over permutations within equal-score classes. Equal words give an isomorphism, and every isomorphism preserves the classes. Every tournament is an extension of a smaller representative up to isomorphism. Any orientation completes to a tournament, so testing every selected mask on every representative also includes every orientation up to relabeling and irrelevant unused arcs. Counts are per representative, with possible repeated supports across completions.

For row mask \(S\) take its first row \(i\), book masks \(C_e\), and \(N[i]=\bigcup_{e\in i}C_e\). With zero empty values use
\[
 \nu(S)=\max(\nu(S-i),1+\nu(S\setminus N[i])),\qquad
 \tau(S)=1+\min_{e\in i}\tau(S\setminus C_e).
\]
These split packings by membership of \(i\), and covers by an arc chosen on \(i\). Both optimum packing branches are retained at equality. For every maximum the script checks contact and anchor consistency, the heavy-contact exclusions and uniqueness of the heavy-to-inactive contact arc. For each supported vertex and every mask it optimizes the disjoint pair in §1 by enumerating a first matching and optimizing the second in its complement. It tests the two reduced-link optima, both residual inequalities, survival in at least one child for every outside row, and (1) at all realized load thresholds. It also checks (7) and the final integral inequality on every cap-three mask.

| Order | Types | Masks | Maximum packings | Largest nonempty \(\tau/\nu\) |
|---|---:|---:|---:|---:|
|1|1|1|1|—|
|2|1|1|1|—|
|3|2|3|3|1|
|4|4|9|10|1|
|5|12|111|166|3/2|
|6|56|3,545|6,532|3/2|
|7 regular|3|49,152|121,900|3/2|
|7 nonregular|453|557,847|1,542,209|3/2|

**Fractional and local checks.** For each full representative, the small witnesses and the sampled selections below, the verifier solves the ordinary packing LP by rational simplex, checking nonnegative feasible certificates of equal primal and dual value. It chooses a maximum packing maximizing the LP weight, then checks the incidence identity and both bounds of §2. The largest full-representative fractional ratio through seven was \(5/4\). The verifier checks the rounding buckets, the numerical inequalities in the 5000-round estimate, and one-round product and load moments on small capped LPs. The test caps \(1/4,1/3\) make the moment checks nontrivial. On the small witnesses and 32 sampled selections it also tests the exceptional-family accounting at the pilot caps and at the theorem cap. For every maximum exceptional packing it computes the loss, checks extension, and tests (4a) whenever the overlap and rounding premises hold. For the larger pilot caps the rounding premise is checked directly against the residual packing optimum. The program does not expand the tower in §3.

For the cap-three estimate it checks all simultaneous coordinate changes, the ordered degree comparisons, net losses and rational cover charges, and enumerates the one-arc and two-arc order tables. On full representatives and additional cap-three systems it checks the neighborhood-deletion sum directly. On eligible small witnesses through seven vertices it runs the actual mark, independent set and matched repairs for every order. For larger examples it uses specified or seeded orders. On full representatives and the larger tests a second implementation finds two disjoint link matchings by an integral flow with vertex capacities two and edge capacities one. It checks a cut of equal value, alternately colors the resulting paths and even cycles, constructs both reduced-link covers, and checks the outside-row survival property. Equality of flow and cut certifies optimality because each unit of flow crosses the cut and its capacity bounds the total.

**Witness results.** The eight-vertex family gives \((\nu,\tau,\nu^*)=(4,5,14/3)\). One of the 16 maxima has three active centers and three forced arcs on its remaining center. The selected nine-vertex family gives \((5,6,6)\). Of its 24 maxima the four with greatest activity all have four active centers and three forced arcs on the remaining center. Here a forced arc means the unique inactive contact arc of a residual row when further purchases are restricted to inactive centers. The full system on that support gives \((6,6,6)\) and four maxima. The code checks these counts against explicit expected histograms. The finite claims can be reproduced by the two mask recurrences and the singleton-contact test above, on 10, 12 and 16 rows respectively.

For \(QR_{11}\) use steps \(1,3,4,5,9\) and write `X` for ten. The 17 cyclic words `012 047 09X 167 45X 056 038 234 149 486 789 27X 269 258 153 1X8 36X` have 51 distinct arcs. The 20 arcs `01 03 04 05 09 23 27 14 15 67 69 X3 X8 25 64 26 34 75 89 X4` hit all progressions \((x,x+d,x+2d)\), checked by the three possible positions in each progression. These are all the rows. Translating and scaling by a nonzero square takes each arc to \(01\), which has three completions \(2,6,10\). This gives 55 rows, and the 55 indicated progressions are distinct by their repeated step. A packing of 18 would leave one arc in a balanced digraph after subtracting cycles, impossible. For a cover of size 19 let \(x_d\) count its arcs of each step. Then \(2x_d+x_{-2d}-11\ge0\) by covering the eleven progressions of step \(d\). These excesses sum to two. Some \(x_d\le3\), forcing its successor at least five, which in turn forces the next at most three by the excess bound. Alternation around the odd permutation cycle \(1,9,4,3,5\) is impossible. Any smaller cover could be enlarged to 19. Thus the optima are \(17,20\), with fractional value \(55/3\) by uniform thirds on both sides. The verifier also checks two active centers for the displayed packing.

**Stress scope.** The deterministic seed is 128. There are books with 3, 31 and 257 pages, also with their outside rows, complete bipartite links of side 4, 13 and 31, odd rims of lengths 5, 7, 9 and 15, and equal independent-class blowups of the step-set \(I(5,2),C_7,QR_7,QR_{11}\) and the directed three-cycle at factors 1 through 4. Here \(QR_7\) has steps \(1,2,4\), and taking all translates of the row with those successive steps partitions its arcs. Any three steps summing to zero modulo seven must be one of each, by enumerating the sums between 3 and 12. The seven step-one arcs therefore cover all rows, giving \((7,7)\).

At each order 8 through 15 the program tests six random tournaments and two structured orders, each also thinned by independent directed-edge deletions. It checks link certificates and incidence conditions on all 128 systems and exact optima and fractional inequalities on selections of up to 12 rows from each, covering 1,359 maximum packings. Large instances use local certificates, without a claim of solving every full integer program. Minimum backward orders are computed on the tournaments by choosing the first vertex and recursing on the remaining subset. Endpoint inequalities, witnesses, padding costs and crossing constructions are tested there and on the small full representatives. Separate 90-position and 360-position tests exercise separated cores and the sparse greedy procedure. Small-scale tests use larger density and lightness parameters to exercise the constructions. The inequalities for the theorem's parameters are checked exactly. No finite search verifies an asymptotic quantifier.


## Part III. Lean 4.35.0 blueprint

### 9. Dependency order

These are implementation plans. Names in the table identify existing namespaces under `DATG.Targets.Tuza` and files in `DATG/Targets/Tuza/`. Names introduced as proposals below are new. The proofs above are human proofs. No Lean changes or kernel check were made for this study.

| Key | Namespace and module stem |
|---|---|
| O | `OrientedTuzaThreeHalves` |
| M | `MultLeThree` |
| E | `ActiveExchangeAndMultiplicityGap` |
| C | `CapThreeCoupledPivot` |
| I | `InactiveCenterCompression` |

1. **Selected incidence and defect.** Work over `[Fintype V] [DecidableEq V]` with `F : Finset (O.DirTri D)` and columns `O.Arc D`. Use `O.triHasArc`, `O.triArcs`, `O.mem_triArcs`, `O.triArcs_card`, `O.dirTri_unique_of_two_arcs_general`, `M.dirC3_incidence_no_four_cycle` and `M.dirC3_incidence_no_six_cycle`. Keep `E.IsTriPacking`, `E.IsTriCover`, `E.nuSel`, `E.tauSel` and `E.tuzaDefect` as the interfaces. Formula (1) can be obtained directly by restricting `C.local_defect_sum_bound` to the filtered rows with `C.triLoad` at most `r`, using `C.defectWeightQ_anti`, `C.defectWeightQ_nonneg` and the explicit `C.defectWeightQ`. At zero the weight is one, and for positive load the existing estimate has an extra factor four. For a literal mechanization of the paired tree, instantiate `DATG.Core.CoupledMatching.pairedMatching_duality` with empty duplicable subset. Use `E.trisAt`, `E.outArcAt`, `E.inArcAt`, `E.oppArcAt_inj`, `C.isTriPacking_of_linkMatching`, `C.coupledResidual` and `C.outside_label_unique`. The existing `C.coupled_vertex_pivot_duality` permits duplication of free edges. Duplicated free labels cannot kill outside rows. The direct bound route avoids formalizing the probability tree a second time.

2. **Fractional contacts.** Define the selected fractional optima using `E.selectedMatrix` and `DATG.Core.TotalUnimodularity.tauStar` and `nuStar` with ones. Apply `lp_packing_covering_duality` in that Core namespace by `O.c3Matrix_zero_one` and `O.c3Matrix_row_nonempty`. For each `IsFracPacking` on the row subtype, take `E.exists_max_triPacking` followed by a finite maximum of the sum of those weights. Use `I.contacts`, `I.mem_privComps_iff_contacts_eq_singleton`, `E.privComps`, `E.exists_unique_anchor_of_active`, `I.anchorsOnly`, `E.disjoint_of_distinct_shared_arcs` and `I.nuSel_exchangePool_le`. Prove a proposed `heavyTwoContact_uniqueInactiveArc` by the coordinate calculation in §2. The relevant existing geometry is `E.private_pair_forced_coordinates` and `M.conflict_c5_forces_I52`. Use `E.residual_pair_matching`, via `E.isLocallyExchangeMax_of_max`, for the all-active exclusion, or formalize the eight choices directly. Separate the choice maximizing fractional mass from `I.exists_activity_max_triPacking`, which optimizes a different objective. Double-count indexed incidences using `Finset.sum_comm`. Prove (2) for arbitrary feasible weights, then pass to the supremum. Proposed endpoints are `oriented_sel_frac_five_thirds` and `oriented_sel_frac_of_multCap` with the displayed coefficients cleared.

3. **Rounding and sparse packing.** Prove LP attainment on finite boxes by truncating cover variables at one, then derive tightness by nonnegative slack sums. Implement the three choices in (3) with integer coefficients \(6,3,1\), summing over subsets of vertices. For the capped dual append singleton columns indexed by the selected row subtype. Multiply all capacities by \(10^{32}\) to use the existing integer-capacity duality and divide packing variables by that same number. A proposed Core theorem `linearTriple_smallWeight_packing` takes arbitrary finite row and column types, three distinct columns per row, pairwise linearity, nonnegative loads and a small maximum row weight. Implement its one-round mass inequality first using `DATG.Core.RepairSampling.prodProb`, `prodExpect`, `prodExpect_indicator_disjoint`, `prodExpect_sum` and `prodExpect_mul_of_depends_disjoint`. Use the disjoint sum of proposal and extra-coin indices. Derive joint survival for sets of size at most five, trim by a fold over columns, then induct on the number of rounds with a varying weight cap. Bound the powers by the elementary estimates in §3. Keep this engine free of digraph language. In the target apply it again on the rows disjoint from the chosen exceptional packing, using the packing extension behind §2 to prove (4a).

4. **Dense full systems.** Map each selected arc deletion to a subdigraph of `DATG.Core.Coverage.Digraph`. Relate the remaining full rows to `DATG.Core.RegularityStability.simpleDirCycleCount` at three, accounting for cyclic rotations by `O.dirTri_verts_ne` and the canonical minimum root. Use `DATG.Core.RegularityStability.directed_cycle_removal_lemma` for an existential threshold in (5). To recover the particular numerical definition of `N` in §3, implement the displayed weighted irregular-pair refinement with `pairEnergy_refine_eq` and `energy_increment_of_irregular`, or quantify the tournament endpoint over any threshold satisfying (5). The latter suffices for uniform existence and avoids unfolding huge numerals.

5. **Ordered intervals.** A proposed Core lemma `padded_interval_partition` should take a finite line, a set of marked unordered pairs and a positive density threshold. Use integer endpoints for untruncated pads, `Finset.sort` by decreasing length for core selection, and a block identifier changing at every boundary of the first-covering expansion. The identifier must split disconnected pieces with the same owner. Bound cut counts by two boundary sums and a finite geometric series. A second proposed Core lemma `sparse_pairs_two_busy_bound` uses the scale summation in §4. These two statements involve only ordered pairs and counts. Keep direction tests, cyclic completion and all witness packings in the target.

6. **Tournament assembly.** Use `DATG.Core.Coverage.Digraph.IsTournament` and a minimizing equivalence `V ≃ Fin (Fintype.card V)`. Show the endpoint inequalities by an interval rotation, then the short-witness count, recursive in/out ordering bound and greedy crossing-packing invariant. Record for each position its count as a middle and two failure counts. Induct on the ordered candidate list, retaining the inequality at the last failure on each side. Relabel induced blocks into the host via `I.mkTri`, `I.triArcs_mkTri` and `I.mkTri_eq_of_arcs`. Unite packings on disjoint arc supports and extend covers by crossing backward arcs. Combine (1), (5), (6) and the finite band pigeonhole. Proposed natural-number endpoint `tournament_universal_tuza_gap` states the existence of a single positive `Q : ℕ` before quantifying over vertex types and tournaments, with `Q * O.tauC3 D + O.nuC3 D ≤ 2 * Q * O.nuC3 D`. One may take the denominator of \(\epsilon_T\).

7. **Cap-three packing, independent of steps 2–6.** Propose a Core theorem `linearTriple_neighborhood_weight_bound` parameterized by a symmetric weight function on profiles satisfying the nonnegative gain, degree ordering and net loss inequalities. Its assumptions are linearity, three columns per row, cap three and exclusion of three distinct pairwise intersections. Sum over roots, transpose ordered pairs, then apply cardinality induction. Instantiate the rational table in the target via `C.arcMult`, `C.sort3` and `E.MultCap`. Check each sorted tuple and its one-coordinate transitions by kernel reduction with denominators cleared. This table has a different meaning from `C.cap3W`. The matrix bridge uses `E.nuSel_eq_nuInt` and `E.tauSel_eq_tauInt`.

8. **Cap-three cover.** Use `C.book_reduction_defect_drop` as a model for the direct extension of a packing and cover, retaining the two separate size inequalities for the new ratio. Adapt `C.bwdUsedArcs`, `C.markedBwdArcs` and `C.markGraph` to shared arcs and the stronger mark test. Prove the independent set inequality by degree deletion on `DATG.Core.IndependentSets.indepNum` with `exists_maxIndep`, and the request matching inequality separately. The matching lemma used inside `I.capThree_repair_matching_inactive_bound` is private, so expose a new target-independent degree-two statement in Core. Use `I.card_equiv_chain_lt` for relative orders and `C.outside_label_unique` for distinct exterior vertices. Encode the four count matrices as finite gap assignments with factorial weights, then verify all single and double restrictions. In the target sum the incidence rebates before evaluating the seven nonpeel lines. Proposed endpoints `oriented_multLeThree_sel_tuza_49_25` and `oriented_exactThreeReg_tuza_93_50` specialize via `M.MultLeThree`, `M.ExactThreeReg`, `O.mem_trisContaining`, `E.tauSel_univ_eq_tauC3` and `E.nuSel_univ_eq_nuC3`. The first result also supplies hereditary leaves for `E.hereditary_oneSharedCol_gluing`.

The Core proposals use only generic set systems, probability or ordered-pair data. Host orientations, the specific rational tables and all target endpoints stay in the Tuza tree. Future checks should use the pinned toolchain one module at a time, with no warnings, placeholders, native evaluation or added axioms, and inspect each endpoint's axiom list against the project allowlist.

