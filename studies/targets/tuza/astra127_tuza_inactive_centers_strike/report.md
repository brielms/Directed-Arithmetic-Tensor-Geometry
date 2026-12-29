# Directed Arithmetic Tensor Geometry · Astra 127

## Inactive centers in oriented cyclic-triangle packing

For a finite oriented graph and **any selected family** \(F\) of cyclic triangles, write \(\nu\) for the maximum size of an arc-disjoint packing, \(\tau\) for the minimum number of arcs hitting every row and \(\sigma=2\nu-\tau\). Multiplicities always count selected rows. Write \(abc\) for the arcs \(ab,bc,ca\) in cyclic order. The support consists of the used arcs and their endpoints.

**Main results.** The proofs below give the following bounds.

| Hypothesis | Conclusion |
|---|---|
| Every used arc has multiplicity at most three | \(\boxed{73\tau\le144\nu}\), a saving of \(2\nu/73\) below \(2\nu\) |
| Multiplicity at most \(d\ge2\) | \((P_d+8)\sigma\ge12\nu\), where \(P_d=2^{3d-3}\binom{3d}{3}\) |
| Unbounded multiplicity, split inactive constraints as in §2 | \(2\tau\le 2A+2t+3D+f\), in particular \(2\tau\le3\nu\) when \(f=0\) |
| Unbounded multiplicity, arbitrary maximum packing | \(6\tau\le6A+6t+9D+3f+b\) |
| Nonempty exact-three incidence | At least 27 rows, with a unique support and row system at equality up to relabelling |

Here \(t\) counts the actual Astra 126 matching edges, \(f\) counts distinct inactive arcs required by mixed rows with one inactive contact, and \(b\) counts rows with two inactive contacts after the anchor purchase. The cap-three proof uses two coupled link matchings, a local defect sum and a second decrease in multiplicity forced by orientation. It works even when every maximum packing has inactive centers. The estimates are upper bounds. The largest ratio observed at cap three was \(3/2\).

The unrestricted absolute gap and the unrestricted \(3/2\) question remain open in this study, including for the clique exclusions in the question. The obstructions in Part II distinguish the cost of a prescribed purchase from the optimum \(\tau\). The new results here are mathematical proofs and finite computations. Part IV specifies future Lean work.

# Part I. Proved theorems

## 1. Exchanges and exactly what activation costs

Use two existing facts from Astra 126 §3 and `MultLeThree.lean`. Distinct rows share at most one arc, and three rows cannot intersect pairwise on three distinct arcs. In particular all cliques of at least two rows have one common arc, by testing every other row against the first two. Also a conflict pentagon with five distinct intersection arcs forces an induced regular five-tournament \(I(5,2)\). These are the two-arc uniqueness, incidence girth and pentagon results identified in Part IV.

Fix a maximum packing \(M\). A contact of \(R\) is a center sharing an arc with \(R\), and \(N_M(R)\) is the contact set, including \(R\) itself when \(R\in M\). Every row has a contact. For \(I\in M\) let \(P_I\) consist of outside rows with sole contact \(I\). Call \(I\) active if \(P_I\ne\varnothing\), inactive otherwise. Their counts are \(A,D\) and \(A+D=\nu\). All members of \(P_I\) share one anchor \(e_I\) with \(I\), since competitors on different arcs would be disjoint and replace one center by two. Buy the \(A\) anchors. Any outside row still uncovered has two or three contacts. It avoids every private competitor at each active contact by the three-row exclusion.

* Among rows with only active contacts, Astra 126 gives \(t\) uncovered rows with disjoint pairs of single-competitor active centers, \(2t\le s\le A\). These are exactly the rows that would remain if one also bought all inactive arcs. Reserve one additional arc per such row. In an \(I(5,2)\)-free host \(t=0\).
* Call an uncovered outside row with one inactive contact **IA**. Its one or two other contacts are active. Let \(L\) be the set of its inactive contact arcs over all IA rows, \(f=|L|\). These arcs are forced when the remaining purchases for IA must come from inactive centers alone.
* Call the other uncovered outside rows with inactive contacts **II**. Exactly \(b\) have two inactive contacts, possibly also one active contact. The rest have three inactive contacts. Count IA and II immediately after buying anchors, even if a reserved extra later helps them.

### 1.1 Exact exchange test

For \(S\subseteq M\), let \(H_S=\{R\in F\setminus M:N_M(R)\subseteq S\}\). The insertion sets after removing \(S\), without reinserting removed rows, are precisely the packings \(X\) of \(H_S\). Thus \(\nu(H_S)\le |S|\). For \(|X|=|S|\), \(M'=(M\setminus S)\cup X\) is maximum and for every row outside \(M'\) its contacts are exactly
\[
           (N_M(R)\setminus S)\ \cup\ \{Q\in X:Q\cap R\ne\varnothing\}.       \tag{1}
\]
Indeed the first test is disjointness from the retained rows and from each other. The inequality follows by maximal size. Partitioning the new centers proves (1), including the removed rows. A retained inactive \(J\) activates exactly when a row now has singleton contact \(J\). A removed center has no retained contacts and must meet an insertion, so cannot itself witness such an activation.

This also characterizes arbitrary chains by iteration or by the net changes \(S=M\setminus M'\), \(X=M'\setminus M\). For a single exchange the choices are exactly \(P_I\), so no inactive center can leave by itself. For two removals \(I,J\), the pool is the two private groups and the rows with exactly those two contacts. Take any two disjoint members. Two members of one private group are impossible. With both centers inactive the two insertions must both bridge them. The two packed triangles can share at most one vertex, since two shared vertices in an orientation imply a shared arc. A bridge must use that common vertex, an incoming arc of one center and an outgoing arc of the other. Thus there are at most two bridges. If both exist they use distinct contact arcs and are disjoint by the three-row exclusion at either center. These tests include every two-for-two case.

### 1.2 A potential over maximum packings

Choose \(M\) maximizing \(A\) among maximum packings. For active \(I\), let \(G_I\) be the set of inactive \(J\) reached by IA rows with sole active contact \(I\). For each \(P\in P_I\) put
\[
 B(P)=\{K\ne I:K\text{ active and }P\text{ meets every member of }P_K\}.
\]
Then
\[
 |G_I|\le |B(P)|,\qquad
 \sum_{I\ {\rm active}} |P_I|\,|G_I|\le 2(d-1)s\quad\text{at cap }d.       \tag{2}
\]
To prove the first inequality swap \(I\) to \(P\). The old \(I\) is private to \(P\), every \(J\in G_I\) gains a private row by (1), and all untouched active centers outside \(B(P)\) retain a private row. Each \(K\in B(P)\) is single-competitor. Otherwise two of its competitors intersect on their packed anchor, which \(P\) avoids, contradicting the three-row exclusion. For each such single \(K\) its unique competitor has two arcs outside the packing and on each at most \(d-1\) other rows. Counting the possible blocking incidences proves the sum. The first inequality does not need a cap.

More generally, select one private representative for each active contact of **one** IA row \(R\). If the choices are disjoint and every untouched active group has a competitor avoiding all choices, swapping those contacts activates the inactive contact of \(R\). The old centers are private to their own replacements because each inserted row was private. No other activity is lost, a contradiction. In particular, if all active groups admit simultaneous disjoint representatives then **\(f=t=0\)**. Restrict those representatives to the relevant contacts for IA, and for a pure active residual row insert that row as well for a strict augmentation. This is a sufficient condition on the chosen activity-maximizing packing.

## 2. Compressing the inactive purchase

The next estimates apply also to a locally three-exchange-maximal packing, with its size in place of \(\nu\) in the resulting upper bounds. Only the anchor and matching conclusions and the absence of a disjoint extra row are used.

### 2.1 Two complementary covers

Project each II row to its two or three inactive contact arcs. Color the three arcs of each inactive center in two colors, using both. Suppose \(u\) projected rows are monochromatic, counting only rows disjoint from \(L\). Then
\[
                 2\tau\le 2A+2t+3D+f+u.                                  \tag{3}
\]
In each of two covers buy the anchors, reserved extras and \(L\), then one color class. Every center and IA row is covered. Each monochromatic projection avoiding \(L\) needs at most one repair in just one cover. The two color classes together cost \(3D\), and forcing \(L\) in both adds \(f\) to their total. Take the cheaper cover.

Call the constraints **split** if \(u=0\) is possible. With \(f=0\) this gives \(3/2\), buying only one or two arcs per inactive center. For arbitrary \(f\) the same conclusion on the ratio holds if \(f+u\le A-2t\). Even \(f+u\le D/2\) gives \(4\tau\le7\nu\). No host width or arc multiplicity occurs in these tests.

A sufficient condition for splitting is that one can choose two inactive contacts per II row so that the simple graph of chosen center pairs is a forest. Root each tree. On each parent-child edge the required pairs of arcs form a partial matching. In fact two rows through the same parent arc and distinct child arcs would form a forbidden three-row configuration with the child. The converse holds with parent and child exchanged. There are at most two pairs by the common-vertex argument in §1.1. Color a root nonmonochromatically. Give each prescribed child arc the color opposite its paired parent arc. At most two arcs have been prescribed, so the remaining arcs can always make the child nonmonochromatic. This finishes each tree, including isolated roots.

Splitting can handle unbounded contact density. Take all \(k^2\) rows \(v x_i y_j\) on two disjoint sets of \(k\) vertices and a hub \(v\), with exactly the arcs of these rows. The only cycles of length three use the hub and follow this order. Pack the diagonal \(i=j\) and buy the \(k\) outgoing hub arcs, proving \(\nu=\tau=k\). Any maximum packing uses each incoming and outgoing hub arc once. All centers are inactive, \(b=k(k-1)\), and the graph on center pairs is complete. Color outgoing hub arcs red and incoming ones blue. Every two-contact projection is split, and the remaining center arcs may take either color. The example shows why a bound in terms of \(b\) alone can lose information.

### 2.2 An order bound and a cap-three refinement

A uniform random linear order of the host vertices colors arcs forward and backward. Every directed triangle uses both colors. Each two-contact projection is a directed two-edge path, monochromatic in two of the six relative orders. By (3),
\[
 \boxed{\tau\le A+t+\tfrac32D+\tfrac12 f+\tfrac16 b.}                     \tag{4}
\]
In particular \(3f+b\le2D\) gives \(6\tau\le11\nu\). Another estimate independent of \(b\) is \(4\tau\le4A+4t+9D+f\). Color vertices by independent fair bits and omit each inactive arc outside \(L\) going from 0 to 1. No cyclic triangle contains two such arcs. All II rows and centers are therefore hit, at expected inactive cost \(3D-(3D-f)/4\).

At cap three one can improve (4) to
\[
 \tau\le A+t+\tfrac32D+\tfrac12 f+\tfrac16 b-\frac{(2b-3D)_+}{60}
 \le A+t+\tfrac{39}{20}D+\tfrac{13}{30} f.                                 \tag{5}
\]
Here \(z_+=\max(0,z)\). Buy all backward inactive arcs and \(L\). Count all two-contact projections whose two arcs are forward as repair requests, even those already hit by \(L\). This gives the expectation in (4) before combining repairs. Join two such requests if they share a projected arc. Before the order test there are at least \((2b-3D)_+\) such edges because each of \(3D\) arcs receives at most two requests and the total incidence count is \(2b\). The graph is simple by linearity, has degree at most two, and has no triangle by the three-row exclusion and the two-request limit. Two paths sharing one arc are simultaneously forward with probability at least \(1/24\). Their third vertices are distinct by uniqueness of the cyclic row on a vertex triple, and the union of the paths is an orientation of a tree on four vertices. At least one topological order works. The surviving graph has a matching of size at least two fifths of its edge count. Paths admit alternating edges covering at least half the edge count, even cycles give half, and odd cycles have length at least five and give the rounded-down half. Each matched pair costs just its common arc. Taking expectations proves the first bound. For the second use \(2b+f\le6D\) by counting distinct noncenter incidences, and replace \((2b-3D)_+\) by \(2b-3D\) before substitution.

### 2.3 The precise recursion issue

Let \(F_0\) be the rows avoiding every active center. Its packing number is \(D\), since it contains the inactive packing and any packing of it extends by all active centers. Let \(b_m\) count the two-inactive rows also meeting an active center after anchors. Then
\[
                      \tau(F)\le A+t+\tau(F_0)+f+b_m.
\]
Use \(L\) for IA and pay once per mixed II row. All other residual rows are already accounted for. If \(A=0\) this recursion makes no progress. Even when \(A>0\), removing both mixed charges is false by the seven-cycle in §5. No assumption about persistence of activity inside a recursive instance is justified by the equality of packing numbers.


## 3. A two-matching pivot and a local defect law

This section changes the packing during the proof. It has no hypothesis on the activity of an optimum. Write \(k_e\) for the current multiplicity of \(e\), \(k(T)\) for the sorted triple of these numbers in \(T\), and \(h(T)=\sum_{e\in T}(k_e-1)\). The latter counts the other rows meeting \(T\).

### 3.1 The pivot inequality

At host vertex \(v\), take the bipartite link with incoming and outgoing arcs as vertices. Each selected triangle through \(v\) gives an edge labelled by its opposite arc. Labels are distinct at this pivot, and link matchings are exactly arc-disjoint sets of rows there. Call a link edge free when its label has multiplicity one in the current family. This is a property of the label, independent of private competitors.

Choose two matchings \(M_1,M_2\) maximizing their total size, subject to sharing only free edges. Break ties by maximizing the total number of free copies \(g_1+g_2\), where \(g_i\) counts free edges in \(M_i\). Write \(p_i=|M_i|\). Delete every row through \(v\) and every row using a label of \(M_i\), leaving \(F_i\). Then
\[
 \nu\ge p_i+\nu(F_i),\qquad
 \tau\le p_{3-i}+p_i-g_i+\tau(F_i),\qquad
 2\sigma(F)\ge \sigma(F_1)+\sigma(F_2)+g_1+g_2.                              \tag{6}
\]
Indeed, \(M_i\) extends any residual packing. In the link with the **nonfree** edges of \(M_i\) deleted, the other matching is maximum, since improving it would improve the pair. By bipartite matching-cover duality there is an incident-arc cover of size \(p_{3-i}\) for this reduced link. Add the \(p_i-g_i\) nonfree labels and a residual cover. The free labels need no purchase, since their rows are in the reduced link and they have no outside users. These inequalities give \(\sigma(F)\ge\sigma(F_i)+p_i-p_{3-i}+g_i\). Sum to cancel the potentially negative terms.

For completeness the bipartite duality used here follows by starting at unmatched left vertices and traversing unmatched edges left-to-right and matched edges right-to-left. A reached unmatched right vertex would give an augmenting path. Matched endpoints are reached together. The unreached left and reached right vertices cover all edges, one per matched pair. We will also use that a bipartite edge multiset of degree at most two is a union of two matchings. Alternate along each path and even cycle, including a doubled edge as a two-cycle. Thus the optimization in (6) is equivalent to maximizing the size of such a multiset with free edges allowed twice and other edges once, with the stated secondary objective.

### 3.2 How the induction works

Let \(\Phi(F)=\sum_{T\in F} w(k(T))\) with weights nonincreasing in each multiplicity. We prove \(c\sigma(F)\ge\Phi(F)\) by induction on the number of rows. The empty case is immediate. If a row has two multiplicity-one arcs, remove the book of rows using its remaining arc, of multiplicity \(k\). The row extends every remaining packing and buying the book arc extends every remaining cover. Hence \(\sigma\) saves at least one. It suffices that \(k w(1,1,k)\le c\), since all deleted rows have weight at most \(w(1,1,k)\) and surviving weights can only increase.

Otherwise take (6) at every **supported** vertex. Both residuals at each such pivot are smaller. It suffices to show
\[
 \sum_v\left[c(g_1+g_2)+\Phi(F_1)+\Phi(F_2)-2\Phi(F)\right]\ge0.             \tag{7}
\]
By induction and (6) each bracket is at most \(2(c\sigma(F)-\Phi(F))\), and the number of pivots is positive.

Here is a way to sum (7). Each row \(T\) loses \(6w(k(T))\) from pivots at its three vertices. Fix an arc \(e\in T\) and each of the \(k_e-1\) other rows \(U\) on it. Pivot at the third vertex \(v\) of \(U\) so \(e\) is its label. No two arcs of \(T\) can be labels at this outside vertex. For consecutive arcs \(ab,bc\), this would require both \(bv\) and \(vb\). There is also just one possible \(U\) for that label at \(v\). Thus these events for \(T\) are all distinct. Let \(w=w(k(T))\), and \(w^-_e\) be the weight after lowering just \(k_e\) by one. The nonfree label is selected at most once across the two matchings.

* Selected once, \(T\) dies in that residual and survives in the other with multiplicity on \(e\) decreased. Its net contribution is at least \(w^-_e-2w\).
* Selected zero times, both copies survive and the contribution is at least \(2w^-_e-2w\).

Survivors have no other negative contributions. We call these the direct decreases. Section 4 accounts for additional decreases caused by deleted rows away from the pivot.

### 3.3 All multiplicities

Set \(c=1\), \(w(k(T))=q(h(T))\) with
\[
 q(0)=1,\qquad q(h)=\frac{4}{2^h\binom{h+3}{3}}\quad(h\ge1).
\]
These weights decrease and \((h+1)q(h)\le1\), by equality at 0 and 1 and the successive ratios below. The book step applies. In the other case every row has \(h\ge2\), and \(h q(h-1)=(2h+6)q(h)\) by cancellation. Summing the smaller direct bound over its \(h\) events pays exactly the six losses at its own vertices. This proves (7) and therefore
\[
                  \boxed{\sigma(F)\ge\sum_{T\in F} q(h(T)).}                \tag{8}
\]
In particular at cap \(d\ge2\), \(P_d\sigma\ge4|F|\) with \(P_d=2^{3d-3}\binom{3d}{3}\). Take a maximal matching in the row conflict graph. Cover each pair by its common arc and each unpaired row individually. The unpaired rows are independent, giving \(2\tau\le |F|+\nu\). Thus \(|F|\ge3\nu-2\sigma\) and
\[
                       (P_d+8)\sigma\ge12\nu.                               \tag{9}
\]
At cap one disjointness gives equality of the two optima. The new worst-case denominator grows as a polynomial times \(8^d\). No relative-order probability on an entire exterior neighborhood is needed.

**A gap with no global cap.** Suppose in some maximum packing at least \(\rho D\) of the inactive centers have \(h(T)\le r\), for fixed \(0<\rho\le1\) and integer \(r\ge0\). Put \(z=\rho q(r)\). Then
\[
                      (3+2z)\sigma\ge z\nu.
\]
Indeed (8) gives \(\sigma\ge zD\), and Astra 126 gives \(2\sigma\ge\nu-3D\) by \(t\le A/2\). Eliminate \(D\). This hypothesis permits arbitrary loads on the active centers and on the remaining inactive centers.

## 4. The cap-three theorem

**Theorem.** For every selected oriented family with \(k_e\le3\), writing \(m\) for the number of used arcs,
\[
                168\sigma\ge m,\qquad 7\tau\le3m,\qquad
                \boxed{73\tau\le144\nu}.                                   \tag{10}
\]

### 4.1 The credit from free labels

After the book step is unavailable, a free link edge has endpoint degrees \(22,23\) or \(33\). Link degrees are the current multiplicities of those incident arcs. At each pivot, if \(n_{ij}\) counts free edges of endpoint degrees \(i,j\) in unordered order, then
\[
                    g_1+g_2\ge \tfrac23 n_{22}+\tfrac49 n_{23}.               \tag{11}
\]
Here are all the charges proving it. Give those two kinds of edges weight \(2/3,4/9\) respectively, and weight zero to \(33\). Charge each selected free edge its own weight once even when doubled. Every omitted free edge of positive weight has a saturated endpoint with both slots occupied by free edges. Indeed at least one endpoint is saturated or we can add a copy. If both are saturated the degree-two endpoint uses two copies of its only other edge, necessarily free. If just one is saturated and it has a nonfree copy, replacing that copy by the omitted edge preserves size and improves the secondary objective. The multiset description after (6) justifies both changes.

Choose one such endpoint and split the omitted weight equally between its two slots. A singly selected free edge receives no transfer at a degree-two endpoint, since an omitted incident edge would require a double copy there to receive charge. At a degree-three endpoint with two distinct selected edges it receives at most \(2/9\), half the weight of at most one omitted \(23\). Thus the total for a single edge of type \(22,23,33\) is at most \(2/3,\,4/9+2/9,\,4/9\), respectively. A doubled edge can receive at most \(2/3\) at a degree-two end and \(8/9\) at a degree-three end. The totals including its own weight are at most \(2,\,4/9+2/3+8/9,\,16/9\), respectively. Each is at most two, proving (11).

### 4.2 An extra decrease forced by orientation

Consider the selected-once case in §3.2 in the residual where \(T=abc\) dies via label \(ab\) at \(v\). Thus \(bv,va\) exist. **For at least one of \(bc,ca\), every other row on that arc survives this pivot.** Neither arc can itself be a label, and no other row on either can contain \(v\), by orientation. Take \(bcd\) on \(bc\). Killing it by \(db\) would use the same incident arc \(bv\) of the link matching as \(ab\), and killing it by \(cd\) requires \(vc\). For \(cad\) on \(ca\), killing it by \(ad\) would reuse \(va\), and killing it by \(dc\) requires \(cv\). The two remaining possibilities require opposite directions on \(vc\). At least one whole side is therefore safe.

Take \(c=3024\) in the induction, with the following integer weights. The column \(G\) is the free-label credit multiplied by 3024, counted once per row at the vertex opposite its unique multiplicity-one arc when present. The final column is explained below.

| Sorted \(k\) | \(w\) | \(G\) | Slack |
|---|---:|---:|---:|
| 111 | 3024 | 0 | book |
| 112 | 1512 | 0 | book |
| 113 | 1008 | 0 | book |
| 122 | 504 | 2016 | 0 |
| 123 | 280 | 1344 | 0 |
| 133 | 80 | 0 | 0 |
| 222 | 138 | 0 | 6 |
| 223 | 70 | 0 | 4 |
| 233 | 30 | 0 | 0 |
| 333 | 18 | 0 | 0 |

Lowering a 2 to 1 increases the weight by at least 50. In the six possible configurations of the other two entries \(11,12,13,22,23,33\), the increases are \(1512,1008,728,366,210,50\). Lowering a 3 to 2 increases it by at least 12, with increases \(504,224,200,68,40,12\). These checks also prove monotonicity. A safe side of multiplicity \(j\) has \(j-1\) surviving neighbors whose multiplicity there decreases. The total additional credit is at least
\[
                  l(1)=0,\qquad l(2)=50,\qquad l(3)=24.
\]
For the death on \(e\) take \(B_e=\min_{a\in T\setminus\{e\}} l(k_a)\). If the label is selected zero times, the extra \(w^-_e\) already available in §3.2 also covers \(B_e\), as \(w^-_e\ge30\) and the only weights below 50 after a decrement arise at \(233\), where \(B_e\le24\).

**No duplicate credit.** In one pivot residual, process each surviving row's direct decrease first if present. Its direct arc has a row through \(v\). Every credited safe side has no such row. Further, on each credited side exactly one row has died, so two different deaths cannot claim the same side. Each death has one direct label at that pivot. A survivor can thus be charged only for distinct additional coordinate decreases. Process them consecutively, using the minima just checked for every possible intermediate triple. All uncharged decreases are harmless.

Consequently the contribution to (7) after summation is at least the sum over rows of
\[
 G(k)+\sum_{e:k_e>1}(k_e-1)(w^-_e+B_e)-2(k_1+k_2+k_3)w(k).
\]
These are exactly the seven numeric slacks in the table. For instance \(233\) gives \(80+4\cdot70+5\cdot24-16\cdot30=0\). The book entries satisfy \(k w(1,1,k)=3024\). This finishes the induction. The table gives \(w(k)\ge18\sum_i 1/k_i\) entry by entry, and the reciprocal incidences sum to \(m\). Thus \(3024\sigma\ge18m\).

### 4.3 Covering the support

Choose a uniform vertex order. Start with all backward used arcs, of expected count \(m/2\). Mark a backward arc \(xy\) if no row on it has both other arcs forward. Equivalently none of its \(k_{xy}\) third vertices lies strictly between \(y\) and \(x\). In the relative order of these vertices and the endpoints, \(y,x\) must be consecutive in that order, of probability \(1/(k_{xy}+2)\ge1/5\).

Join marked arcs lying together in a row. The graph has maximum degree three, since no cyclic triangle is entirely backward and each marked arc occurs at most three times. A triangle in this graph would require three different rows with three distinct intersections, impossible by incidence girth. By the verified Staton bound for triangle-free subcubic graphs, there is an independent set of at least \(5/14\) of the marked arcs. Remove it. A row with a single backward arc keeps it because it was unmarked. A row with two keeps at least one by independence. Taking expectations gives \(\tau\le m/2-(5/14)m/5=3m/7\). Combining with \(m\le168\sigma\) yields \(\tau\le72\sigma\), proving (10).

All these bounds apply to full families by specialization. The cap-three theorem also gives a hereditary class of **unbounded** multiplicity by iterated unions of cap-three row systems sharing at most one used arc at each join. Each leaf bound holds on all subfamilies, so induction using `hereditary_oneSharedCol_gluing` with \(a=73,b=144\) proves the claim, including its binary column version. Arbitrarily many books can meet at the same join arc.


# Part II. Explicit counterexamples and exact obstructions

## 5. Unavoidable inactivity and the smallest gap without a regular pentagon

In each example the arcs are exactly the union of the listed cyclic words, unless a step set is given. Extra triangles in that union are specified separately. An isolated \(012\) already forces \(D=1\), at the absolute minima of three vertices, three arcs and one row. If the conflict graph is required to be connected with at least two rows, take \(012,013,124\) on five vertices and seven arcs. These are all the triangles. The conflict graph is a three-vertex path. Its endpoints are the unique maximum packing, both inactive, and \(\tau=\nu=2\). Two intersecting rows always give an active maximum. In a connected example with at least two rows an unavoidable inactive center needs packing size at least two, hence two arc-disjoint triangles using at least five vertices. A third row needs at least one more arc since it uses at most one from each of those triangles. This proves minimality. Both examples are \(K_4\)-free.

**A gap at all three minima.** On \(\mathbb Z/7\) use steps \(+1,-2\). There are 14 arcs and the full rows are \(T_i=(i,i+1,i+2)\), since a zero sum of three steps modulo seven requires exactly two \(+1\)'s. The underlying graph is the complement of a seven-cycle, hence \(K_4\)-free. The conflict graph is \(C_7\). Packing three alternating rows and pairing neighbors for a cover gives \((\nu,\tau)=(3,4)\), optimal by the cycle independence bound and the fact that an arc covers at most two rows. Every maximum packing has cyclic index gaps \(2,2,3\), giving seven choices. The center between the two gaps of two is inactive. The two others are active, with one competitor each. Thus \(D=1,t=0,f=2\) always. The sole inactive row is all of \(F_0\). Buying its optimum cover plus the two anchors would cost three and cannot work. Thus neither exclusion guarantees equality. This also refutes a single inactive arc with fixed anchors and even the numerical estimate \(\tau\le A+t+3D/2\) with the actual matching size, since \(4>2+0+3/2\).

Here is a self-contained proof that a gap \(\tau>\nu\) in an \(I(5,2)\)-free orientation requires at least **seven vertices, 14 arcs and seven rows**, independently.

1. In the conflict graph, \(\nu\) is independence number and \(\tau\) is vertex clique-cover number, by the common-arc fact of §1. There is no induced diamond (a four-clique missing one edge), since all triangles containing a given conflict edge lie on its common arc. An induced five-cycle is forbidden by the pentagon theorem, as consecutive intersections must be distinct and any repeated intersection would give a chord.
2. A diamond-free graph on at most eight vertices without induced five- or seven-cycles has clique-cover number equal to independence number. Induct on its order. If triangle-free, a shortest odd cycle would be induced and have length five or seven, so the graph is bipartite. The complement of a minimum vertex cover is a maximum independent set, and pairing a maximum matching with singleton leftovers gives the result by bipartite duality. Otherwise extend a triangle to a maximal clique \(T\) and let \(H=G-T\). Each remaining vertex has at most one neighbor in \(T\), since two neighbors and a nonneighbor there would induce a diamond. Give it that neighbor's color or leave it blank. If a maximum independent set \(U\) of \(H\) misses any color, add that vertex of \(T\) to \(U\), and use the inductive cover of \(H\) plus \(T\).
   
   Otherwise every maximum \(U\) sees every color. Write \(a=|U|\) and \(h=|H|\), so \(3\le |T|\le a\le h\le5\). If \(a=h\), attach the vertices of \(T\) to distinct representatives in \(U\). If \(a=3<h\), \(T\) has size three and \(U\) is rainbow. Any \(x\in H\setminus U\) has a neighbor in \(U\). If it has only one, swapping that neighbor for \(x\) forces the same color. If it has two or more, choose two neighbors \(u_i,u_j\) of distinct colors. The cycle \(t_i,u_i,x,u_j,t_j\) would be induced unless \(x\) has color \(i\) or \(j\). Hence \(x\) can be attached to a pair \(t_i,u_i\) it sees. All vertices attached to the same pair form a clique with it by diamond-freeness. This costs \(a\) cliques. The only remaining possibility is \(a=4,h=5\), with one outsider \(x\). If some neighbor \(u\in U\) can be removed while retaining all colors, cover \(x,u\) together and attach \(T\) to the remaining representatives. Otherwise all neighbors of \(x\) in \(U\) are sole representatives of their colors. For just one neighbor the swap forces its color, and for two or more the same displayed five-cycle forces a neighbor's color. Attach \(x\) to that representative and its vertex of \(T\), using other representatives for the remaining colors. This completes the induction.
3. An induced conflict seven-cycle uses 14 distinct arcs, seven consecutive intersections and a third arc unique to each row within the cycle. It also needs at least seven vertices. To see the latter, suppose there are at most six. For each host vertex look at runs of consecutive cycle rows containing it. Every occurrence belongs to at least two consecutive rows because the two distinct shared arcs of its row span all three vertices. Within a proper run of \(k\) rows there are \(k+1\) distinct incident arcs. Each consecutive pair shares an incident arc (sharing the opposite arc as well as the vertex would give identical rows), and nonconsecutive rows share none. Two runs therefore require at least six incident arcs, impossible. Each transition starts exactly one run since consecutive rows share exactly two vertices. Seven starts require seven different vertices. A vertex present throughout contributes no start.
4. On at most six vertices there are at most eight cyclic triangles. Complete to a six-tournament and subtract \(\sum_v\binom{d^+(v)}2\) transitive triples from 20. The sum is minimized at three scores 2 and three scores 3 by balancing, giving 12. Thus steps 1–3 rule out such a gap, and also any gap on fewer than seven rows regardless of the host order.
5. For the arc minimum, take a row-minimal gap supported on at most 13 arcs. A support vertex of degree two lies in only one row, so the book reduction of §3.2 drops the cover cost by at most one while dropping packing size by at least one. This contradicts minimality. All support degrees are therefore at least three and sum to at most 26, so only seven or eight vertices remain to consider. If their degrees are \(d_v\), then \(3|F|\le\sum_v\lfloor d_v^2/4\rfloor\) by counting directed two-edge paths. The increments of \(\lfloor d^2/4\rfloor\) are nondecreasing, so moving one unit from a smaller nonsaturated donor above three to a larger recipient below the upper bound never decreases the sum. At seven vertices the extremal list is \(6,5,3,3,3,3,3\), giving 25. At eight it is \(5,3,3,3,3,3,3,3\), giving 20. Either way there are at most eight rows, and 13 arcs exclude the seven-cycle by step 3. Step 2 precludes a gap.

## 6. Three arcs can be forced even after optimizing activity

The precise rule tested here is to keep the anchors, pay for the pure active residual rows, and cover the remaining rows **using only arcs of inactive centers**. The examples below have \(t=0\). They refute the per-center two-arc rule. They do not refute the numerical inequality \(\tau\le A+2D+\lfloor s/2\rfloor\) with unrestricted purchases.

### 6.1 A smallest forced triple in an \(I(5,2)\)-free host

On vertices \(0,\ldots,7\) take the full family
\[
 \underbrace{012}_{J}\quad
 \underbrace{013,\ 124,\ 205}_{R_0,R_1,R_2}\quad
 \underbrace{136,\ 246,\ 056}_{I_0,I_1,I_2}\quad
 \underbrace{367,\ 467,\ 567}_{P_0,P_1,P_2}.
\]
The 19 arcs are `01 05 12 13 20 24 30 36 41 46 52 56 60 61 62 67 73 74 75`. Vertices 3,4,5 form an independent set, 7 has just the four neighbors 3,4,5,6, and none of 3,4,5 sees all of 0,1,2. This excludes a five-clique. The listed rows follow by inspecting the arcs at 7, then at 6 without 7, then among 0 through 5. Conflicts consist exactly of the paths \(J,R_i,I_i,P_i\) and the clique of the \(P_i\).

With \(J\) selected, a maximum takes one of \(I_i,P_i\) per branch with at most one \(P_i\), giving four choices. Without \(J\) take at most one per pair \(R_i,I_i\) and at most one \(P_j\). Equality requires \(R_j\), giving twelve choices. Hence \(\nu=4\). Only the \(P\)-clique has size three, so four cliques cover at most nine rows. Taking it, the three pairs \(R_i,I_i\) and \(J\) gives \(\tau=5\). In \(M=\{J,I_0,I_1,I_2\}\) only \(J\) is inactive and its three arcs are forced by the \(R_i\).

For clarity, the complete counts for the two examples use the sorted list of forced-arc counts over inactive centers.

| Family | \(A\) | \(D\) | Forced counts | Number of maximum packings |
|---|---:|---:|---|---:|
| Eight vertices | 3 | 1 | 3 | 1 |
| Eight vertices | 3 | 1 | 2 | 12 |
| Eight vertices | 2 | 2 | 2,2 | 3 |
| Nine vertices, selected | 4 | 1 | 3 | 4 |
| Nine vertices, selected | 3 | 2 | 1,2 | 12 |
| Nine vertices, selected | 3 | 2 | 2,2 | 8 |
| Nine vertices, full | 0 | 6 | 0,0,0,0,0,0 | 4 |

With \(J,P_j\) selected, \(R_j,I_j\) are private to them respectively. The other two \(I_i\) are inactive, with both \(R_i,P_i\) forcing arcs. Without \(J\), if the only selected \(R\) is \(R_j\), then \(J\) is private to it and the two other \(I_i\) have private \(R_i\). The inactive \(P_j\) is forced on its clique arc and its arc with \(I_j\). If two or three \(R\)'s are selected, \(R_j\) is inactive with \(J,I_j\) forcing its two contacts. At least one other selected \(R_i\) leaves \(P_i\) private to \(P_j\), and for each \(i\ne j\) the unselected member of \(R_i,I_i\) is private to the selected one. This accounts for all 16 choices.

### 6.2 All activity-maximizers fail in a \(K_4\)-free host

On \(0,\ldots,8\) the 22 arcs are `01 05 12 13 17 18 20 24 26 30 34 36 41 45 52 53 57 58 61 65 74 86`. Select
\[
          012,\ 013,\ 124,\ 205,\ 053,\ 136,\ 174,\ 265,\ 534,\ 618,\ 745,\ 658 .
\]
There is no four-clique. For a short check, the neighbors of 7 are \(1,4,5\) with \(15\) absent and the neighbors of 8 are \(1,5,6\) with \(15\) absent. On \(0,\dots,6\) the missing pairs are \(04,06,15,23,46\). A clique uses at most one of \(0,4,6\), one of \(1,5\) and one of \(2,3\).

The selected conflict graph consists of the four-cycle
\((p_0,p_1,p_2,p_3)=(012,013,053,205)\) and two paths between opposite corners,
\[
 p_0-a-b-c-d-p_2,\quad (a,b,c,d)=(124,174,745,534),
 \qquad p_1-e-f'-g-h-p_3,\quad (e,f',g,h)=(136,618,658,265).
\]
All intersections use separate arcs at each row. Thus \(\tau=6\), by the two-row capacity and a perfect matching (pair the four internal vertices of each path consecutively and match the four-cycle). With no corner one can take at most four rows. With just \(p_0\), five requires \(b,d\) and one of \(eg,eh,f'h\), where juxtaposition here denotes a pair of rows. All four corners are equivalent, giving twelve choices. With opposite \(p_0,p_2\), take one of \(b,c\) and one of the same three pairs. The other opposite pair gives six more. These are all 24 maximum packings and \(\nu=5\).

With one corner, \(b\) and respectively \(e,p_0,h\) are inactive in the three cases. With opposite corners normalize the internal choice to \(b\) by reflecting the path and exchanging its endpoints. Then \(p_0\) is inactive, \(p_2,b\) are active, and the second path has inactive \(e\) for \(eg\), none for \(eh\), and inactive \(h\) for \(f'h\). These symmetries of the conflict graph preserve all contact counts because the selected multiplicity is at most two. Thus all four most-active choices have the form \(p_0,p_2,b,e,h\) up to symmetry. Its three neighbors \(a,p_1,p_3\) force all three arcs of \(p_0\). The support has four extra rows \(134,365,245,126\). On including them the optima become \((6,6)\), as checked by the recurrence in Part III. This is a strict selected-versus-full separation.

### 6.3 Minimality of forcing three IA arcs

Here minimality concerns a specified maximum packing having **three IA-forced arcs at one center**. For \(I(5,2)\)-free hosts the minima are eight vertices, 19 arcs and ten rows, all attained by §6.1. For \(K_4\)-free hosts nine vertices are necessary, even allowing a specified packing, so §6.2 is vertex-minimal for three IA-forced arcs at one center in every activity-maximizer. The enumeration does not address failures caused jointly by IA and II constraints.

Choose witnesses \(R_i\) through the three arcs of \(J\), with nonempty active contact groups \(U_i\) of size at most two. The \(R_i\) are disjoint by three-row exclusion. For each of the \(q=|\bigcup_i U_i|\) active centers choose one private row. It avoids all three \(R_i\). At its own contacts this follows from nonanchor contact. A conflict at a different \(R_j\) would give the pentagon \(J,R_i,I,P_I',R_j\) with five different intersections, where \(P_I'\) denotes the chosen private row of \(I\). Indeed it avoids \(J\), \(I\) is not a contact of \(R_j\) in this case, and the two \(R\)'s are disjoint. Within each \(U_i\) the chosen private rows are disjoint by the pentagon \(R_i,I,P_I',P_K',K\) that a conflict would force. For **every** pair \(i,j\) there must be a private conflict in \(U_i\cup U_j\). Otherwise remove \(J\) and that union, and insert \(R_i,R_j\) and all its chosen private rows, increasing size by one.

Thus the three groups are pairwise incomparable. This needs \(q\ge3\). At \(q=3\) they are either three singletons or all three pairs, since a singleton leaves just two elements for the other incomparable sets. The pairs would force every two representatives disjoint, impossible. Hence \(q=3\) requires three singletons. The row count is at least \(4+2q\). The witnesses together with \(J\) use nine arcs. The active centers add \(3q-\sum |U_i|\) arcs. Their chosen private rows add at least four further arcs, since each has two arcs outside all centers and witnesses, and three such two-sets on at most three arcs would either repeat a pair or give three distinct pairwise intersections. Using \(\sum |U_i|=3\) at \(q=3\) and at most six otherwise gives 19.

For the vertex minima the following small finite lemma is checked exhaustively by `obstruction_search`. Normalize \(J=012\) and \(R_i=(i,(i+1)\bmod 3,i+3)\). The three extra vertices are distinct because equality for two sides would require a digon at their common endpoint. Pad with unused vertices to order 7 or 8. Write \(E\) for these nine fixed arcs.

1. List all cyclic triples compatible with \(E\), requiring orientation and in the second search also absence of \(K_4\). Keep as potential centers those meeting \(E\) but avoiding \(J\). The two lists have sizes \(36,15\) at order 7 and \(51,15\) at order 8.
2. Loop over all \(q\)-subsets of the 15, \(3\le q\le6\). Require pairwise arc-disjointness, compatibility of the entire union with \(E\), and incomparable contact groups. For each center list all compatible triples avoiding \(E\) with exactly one arc in the packed active union, that arc on this center.
3. Loop over the product of those lists. Check joint compatibility, disjointness within each group and a conflict in every two-group union. The necessary conditions proved above suffice for rejection. No test of global packing optimality or regular-pentagon absence is needed at this stage.

| Test | \(q\) | Center sets | All lists nonempty | Compatible products | Pass conflict tests |
|---|---:|---:|---:|---:|---:|
| 7, orientation | 3 | 35 | 9 | 14 | 0 |
| 7, orientation | 4,5,6 | 45,15,2 | 0 | 0 | 0 |
| 8, \(K_4\)-free | 3 | 13 | 1 | 0 | 0 |
| 8, \(K_4\)-free | 4,5,6 | 24,0,0 | 0 | 0 | 0 |

Every witness induces one of the tested configurations after discarding unused rows, so the zero counts establish the finite exclusions. This is a computer-assisted portion of the minimality proof.


## 7. Exact-three incidence and an inactive majority

### 7.1 Sharp oriented support minimum

Suppose every used arc is in exactly three selected rows, with at least one row. At each supported vertex \(v\), counting incident rows by outgoing and incoming arcs gives equal support degrees \(t_v=d^+(v)=d^-(v)\). Each is at least three since the link is simple and cubic. If the support has at most eight vertices then \(t_v=3\) throughout. Write \(O,I\) for the three successors and three predecessors of \(v\). The link must be complete, forcing every arc from \(O\) into \(I\). For \(x\in O\), its successors are exactly \(I\). Completeness at \(x\) forces every member of \(I\) to send to every predecessor of \(x\). These three predecessors lie outside \(I\cup O\) by looplessness and orientation, requiring at least nine vertices.

There are as many rows as used arcs by counting incidences, hence at least \(9\cdot3=27\). Equality forces nine vertices all with \(t_v=3\). With the same \(O,I\), the three remaining vertices are precisely the predecessors of each \(x\in O\), forming a part \(P\). All arcs go \(P\to O\to I\to P\) between parts, with every such arc present and no degree available for other arcs. Every choice of one vertex per part is a selected row by the complete links. Conversely this blowup works. Index each part modulo three, pack the nine triples \((i,j,i+j)\) in part order and buy the nine \(P\to O\) arcs. Thus \(\nu=\tau=9\). Any maximum packing uses all arcs, so every center is inactive.

### 7.2 The quadratic-residue tournament of order eleven

On \(\mathbb Z/11\) take steps \(S=\{1,3,4,5,9\}\). These are the nonzero squares, closed under multiplication and disjoint from their negatives. Translation and multiplication by a square take any arc to \(01\), whose third vertices are \(2,6,10\). Thus there are 55 arcs and 55 rows. They are exactly the progressions \((x,x+d,x+2d)\) for \(d\in S\), whose steps are \(d,d,-2d\). Indeed \(-2=9\bmod 11\) is a square, and the repeated step determines the starting point and step uniquely within each such row.

The following witnesses use `X` for 10.

| Object | Cyclic rows or arcs |
|---|---|
| Packing | `012 047 09X 167 45X 056 038 234 149 486 789 27X 269 258 153 1X8 36X` |
| Cover | `01 03 04 05 09 23 27 14 15 67 69 X3 X8 25 64 26 34 75 89 X4` |

The packing uses 51 different arcs. Eighteen rows would leave one arc, impossible since removing cycles from balanced support leaves equal indegree and outdegree at every vertex. The cover hits every progression, checked by testing its three arcs for each \(x,d\). To exclude a smaller cover it suffices to exclude size 19 by extension. For its counts \(x_d\) of arcs of each step write \(r(d)=-2d\). The eleven rows of step \(d\) need
\[
             e_d=2x_d+x_{r(d)}-11\ge0,\qquad \sum_d e_d=2.
\]
The permutation \(r\) is a five-cycle \(1,9,4,3,5\). If all counts are at least four the sum of excesses is at least five. A count at most three forces a successor at least five, which must in turn have successor at most three since \(e_d\le2\) at every step. Strict alternation around the odd cycle is impossible. This proves \((\nu,\tau)=(17,20)\).

Every maximum packing leaves four arcs forming a directed four-cycle, by decomposing the balanced remainder into cycles of length at least three. Every private row uses a consecutive pair of leave arcs, closed by a packed diagonal. The two paths on each opposite vertex pair require opposite diagonal directions, so at most one per pair works. In a tournament exactly one works for each pair. The two diagonals have disjoint endpoints, so belong to distinct packed rows. **Every maximum packing has \(A=2,D=15\)**. The verifier also enumerates all 440 packings by trying every directed four-cycle leave and partitioning the remaining arcs. This gives a dense test with many inactive centers where the anchor estimate alone is particularly loose.

### 7.3 A limit of the splitting argument

For odd \(k=5,7,9\), use vertices \(i\in\mathbb Z/k\) and distinct new vertices \(x_i\), and take the union of \(J_i=(i,i+1,x_i)\) and \(R_i=(i,i+1,i+2)\). These are all rows. A row containing \(x_i\) is forced, and on the old vertices the steps \(1,-2\) must sum to zero modulo \(k\), forcing two \(+1\)'s. Buying all \(i(i+1)\) gives \(\tau=\nu=k\) with packing \(J_i\). Inserting any nonempty set of disjoint rim rows consumes two distinct centers per insertion, so this maximum is unique and entirely inactive. The two-arc projections on the arcs \(i(i+1)\) form an odd cycle, making splitting impossible. Even a one-arc purchase per center may therefore succeed when the complementary construction fails.

# Part III. Computational tests

The companion `verify_astra127.py` is deterministic and uses Python's standard library with exact integers and rational arithmetic. Run from the repository root with

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/targets/tuza/astra127_tuza_inactive_centers_strike/verify_astra127.py
```

### 8.1 What was exhausted

For row mask \(S\) choose its first row \(r\), write \(C_e\) for the row mask on arc \(e\), and \(N[r]=\bigcup_{e\in r}C_e\). The two independent recurrences with zero empty value are
\[
 \nu(S)=\max\{\nu(S-r),1+\nu(S\setminus N[r])\},\qquad
 \tau(S)=1+\min_{e\in r}\tau(S\setminus C_e).
\]
Every packing either takes \(r\) or skips it, and every cover must take an arc of \(r\). Follow **both** equal optimum branches for packing enumeration. For each such \(M\) initialize empty private groups and insert each outside row in the group of its unique contact whenever \(|N[r]\cap M|=1\). This and the anchor-intersection test reproduce the tables in §6.

Every orientation completes to a tournament by filling missing pairs. For each tournament representative the program tests **all** selected masks. A mask is the full triangle system of some suborientation precisely when its support creates no omitted tournament row. Necessity follows because all support arcs are needed. Sufficiency takes the support itself. This exhausts all oriented cases through six vertices up to relabelling and deletion of arcs unused by the selected family. It does not count labelled hosts differing only by unused arcs. For forbidden subgraphs one may test the support, since deleting unused arcs preserves both exclusions and every passing support is itself a witness. For orders below three only the empty mask occurs.

| Order | Labelled tournaments represented | Orbits | Selected masks | Nonempty closed masks | Maximum packings tested | Largest selected ratio |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 8 | 2 | 3 | 1 | 3 | 1 |
| 4 | 64 | 4 | 9 | 5 | 10 | 1 |
| 5 | 1,024 | 12 | 111 | 99 | 166 | \(3/2\) |
| 6 | 32,768 | 56 | 3,545 | 3,192 | 6,532 | \(3/2\) |
| 7, regular | 2,640 | 3 | 49,152 | 22,438 | 121,900 | \(3/2\) |

Mask and packing counts are per representative, allowing the same support to occur in different completions. The regular seven-tournament orbits of sizes \(720,1680,240\) have full optima \((5,6),(7,7),(7,7)\) respectively. The last includes \(QR_7\), with steps \(1,2,4\), whose seven arcs of step 1 each start an arc-disjoint row of successive steps \(1,2,4\), using every arc once. Its orbit has size 240 as checked by direct permutation enumeration. The highest observed regular-seven selected ratio with unavoidable inactivity was \(4/3\), also the peak on \(I(5,2)\)-free and \(K_4\)-free supports there.

A further census extends each six-tournament representative by every orientation at a seventh vertex, identifying isomorphism by sorting score classes and minimizing over permutations within classes. Any seven-tournament arises by such extension and isomorphisms preserve scores. All 456 orbits were tested on the full family and on every single-row deletion, 4,380 systems and 24,127 maximum packings. The cap-three maximum was \(3/2\), also attained on a full system. Arbitrary selected masks of nonregular seven-tournaments were sampled through these deletions and the explicit examples.

### 8.2 Other checks and observed ratios

* For each small-system maximum the program checks contact groups, active pairs and their pentagons, one-swap losses, the obstruction to disjoint partial swaps, the order and cut inequalities, the recursion with mixed charges and the cap-three repair estimate when applicable. It checks the exact contact update between all maxima through order six and on the small explicit examples. On these deep checks it sums over orders when the inactive support has at most six vertices. The split test tries nonconstant block colorings through three inactive centers and in the deep checks. It verifies the forest implication for the indicated contact projection.
* The defect sum and cap-three inequalities are checked against optima. The two matching choices are also directly optimized after the book test on every mask through order six, every regular-seven mask, the other seven-tournament tests and the adversarial sample. The program checks book removal when available. Otherwise it checks the two dual covers, residual counts, safe sides, free credit and summed potential change. On \(QR_{11}\) it checks the local accounting separately from the large-instance optimization certificates. For each full tournament representative in the exhaustive table it also runs the marked-arc argument over every order of the supported vertices. It checks the complete bipartite links of §2.1 at \(k=2,3,4,5,12,31\), enumerating maximum packings through \(k=5\).
* The deterministic adversarial run uses seed 127. It tests the three odd rims, 80 full tournaments of orders 8–10 with at most 23 rows, 135 full orientations after deleting overloaded arcs, 135 greedily selected systems, 487 further selections biased toward high exact ratios by single-row deletion, and 106 patches in regular systems. These give 11,109 maximum packings. The largest ratio here for full cap-three systems was \(4/3\), for selected ones \(3/2\), and for systems with maximum multiplicity **equal** to three \(4/3\) in this sample. Across all tests both full and selected **at most** three attain \(3/2\) at \(I(5,2)\). Taking just the rows on \(0,1,2,4,7\) in \(QR_{11}\) also attains \(3/2\), exceeding its full \(20/17\).
* For cyclic step sets through order 23 with all steps used, the verifier chooses neither or one direction per non-antipodal difference pair. It keeps precisely sets \(S\) with \(\#\{y\in S:-x-y\in S\}=3\) for every \(x\in S\), which counts completions of a fixed step-\(x\) arc. The only nonempty cases, up to multiplication by units, are orders 9 with steps \(1,4,7\), 11 with \(1,3,4,5,9\), 15 with \(1,4,7,13\), and the two disjoint copies at 18 and 22 obtained by doubling the steps at 9 and 11. Unused steps could always be discarded without changing the rows. At 15 take \((x,x+d,x+2d)\) for \(x=0\bmod 3\) and all four steps \(d\). All steps are 1 modulo three, and \(-2d\) permutes them, so these 20 rows partition the arcs. Buying all arcs from the zero residue class suffices. The exact-three peak observed in this census is \(20/17\). The census makes no assertion of extremality among general exact-three systems.
* The program also tests every locally three-exchange-maximal packing below optimum on the exhaustive masks. There are none through six vertices and 2,071 such packing-mask pairs at regular order seven. A nonoptimum of size \(k\le3\) is never locally maximal. For \(k\ge4\), retain each possible \(k-3\) of its rows in turn. An improvement exists exactly if the rows avoiding those retained rows have packing number at least four for some choice. The program checks §2 on the extra cases without assuming the equality \(\nu(F_0)=D\) or activity maximality.

The finite searches found no ratio above \(3/2\). They do not establish that as an upper bound. The central remaining obstacle is a family with many high-load inactive centers and mixed projections that cannot be split cheaply. Fixing the maximum number of active centers alone cannot eliminate that obstacle, as §6.2 shows for the prescribed purchase.


# Part IV. Lean 4.35.0 blueprint

This is a dependency order for a future formalization. Names after the namespace keys below are existing declarations unless explicitly marked as proposals. No Lean module was changed or compiled in this study.

| Key | Namespace under `DATG.Targets.Tuza` | File under `DATG/Targets/Tuza/` |
|---|---|---|
| O | `OrientedTuzaThreeHalves` | `OrientedTuzaThreeHalves.lean` |
| M | `MultLeThree` | `MultLeThree.lean` |
| E | `ActiveExchangeAndMultiplicityGap` | `ActiveExchangeAndMultiplicityGap.lean` |
| W | `WidthThreeFourThirds` | `WidthThreeFourThirds.lean` |

1. **Selected rows and contact calculus, target.** Use `O.triHasArc`, `O.triArcs`, `O.mem_triArcs`, `O.triArcs_card` and `O.dirTri_unique_of_two_arcs_general`. The no-three-intersections inputs are `M.dirC3_incidence_no_four_cycle`, `M.dirC3_incidence_no_six_cycle`, `M.dirC3_incidence_girth_ge_eight` and `E.disjoint_of_distinct_shared_arcs`. Define a public contact filter on `M` using `¬ Disjoint`. The internal `residualTouched` of E is private. Prove (1) by `Finset.ext` before specializing to `E.IsTriPacking`, `E.privComps`, `E.activeCenters`, `E.inactiveCenters` and `E.singleCompCenters`. Use `E.exists_max_triPacking` and a second finite maximum over packings with cardinality `E.nuSel D F`. Derive (2) by injecting lost groups into the two outside books of each single. Reuse `E.isLocallyExchangeMax_of_max`, `E.exists_unique_anchor_of_active`, `E.anchorArc_spec` and `E.residual_pair_matching`. Keep the anchor image separate from `E.activeAnchorCover`, which includes all inactive arcs. Only the pure active residual count should be identified with `(E.residualRows D F M).card`.
2. **Two-color covers, Core candidate.** Proposed `twoClassCover_bound` takes disjoint nonempty blocks, forced columns, a finite row family and a two-color map. Construct the two covers explicitly and prove their sum bound by charging unsplit rows once. A separate finite-forest lemma extends partial matchings of size at most two between three-element blocks. Neither statement needs directed graphs or a target name. In the target instantiate (3) with projected arc intersections, and use `E.tauSel_le_card`, `E.nuSel_le_tauSel`, `E.card_le_nuSel` and `E.active_packing_exchange_bound_local`. For (4) count restrictions of permutations to three vertices, for (5) to at most four. `E.card_equiv_before` provides a reference for the permutation counting pattern. For the bit-cut variant use `DATG.Core.RepairSampling.prodExpect_indicator_mem`, `prodExpect_mul_of_depends_disjoint` and `exists_subset_le_prodExpect` in that namespace.
3. **Paired bipartite matchings, Core candidate.** Proposed `pairedMatching_duality` takes a finite edge type with left and right maps and a designated duplicable subset. Maximize the two cardinalities lexicographically as in §3.1. Apply `DATG.Core.MatroidIntersection.konig_bipartite_matching_of_matroid_intersection` to the edge subtype remaining after the opposite matching's nonduplicable edges are removed. Its returned matching has size equal to the other chosen size by maximality and weak duality. Prove the degree-two decomposition on an edge type with copies, so two coincident copies survive. Then prove the subcubic charge lemma (11) by slot sums scaled by nine. These statements belong in `DATG/Core/` with neutral graph and capacity vocabulary.
4. **Coupled pivots, target.** Lift the link maps of `E.exists_vertex_pivot` using `E.trisAt`, `E.outArcAt`, `E.inArcAt`, `E.oppArcAt`, `E.oppArcAt_inj` and `E.triHasArc_iff_pivot`. The existing `E.vertex_pivot_duality` uses a single full-link cover of size at most its own matching. Prove the two inequalities in (6) directly, since the opposite size can exceed one's own. Use `E.exists_min_triCover` for extension and express cancellation in `ℤ` via `E.tuzaDefect`. Prove outside-label uniqueness with `E.dirTri_arcs_consecutive`, `E.dirTri_third_vertex` and `DATG.Core.Coverage.Digraph.IsOriented` from `DATG/Core/Coverage.lean`. Formalize the safe-side lemma before introducing the weights.
5. **The induction and table.** A Core candidate for (7) is a finite descent lemma on sets with a strictly smaller pair of children per index, additive gain and a nonnegative summed potential change. It requires only an ordered additive group and well-founded descent. In the target define multiplicity as the cardinality of the filtered selected rows, consistent with `E.MultCap`. For (8) use rational weights and the factorial identity, then clear denominators. For (10) use natural-number table entries on three sorted bounded indices. Prove the six single-coordinate differences for each source value, the seven slacks and reciprocal inequalities by cases and kernel reduction. Count changes by indexed incidences \((v,i,T,e)\), processing the direct decrement before the safe ones. The injection for safe-side credits maps to a survivor and a changed coordinate, with the unique dead row on that coordinate providing the inverse. Avoid real-valued limits.
6. **Support cover and gluing.** On the subtype of marked arcs use `M.dirC3_incidence_no_six_cycle` to prove triangle-freeness, then `DATG.Core.IndependentSets.staton_subcubic_triangleFree_indep` and `DATG.Core.IndependentSets.exists_maxIndep`. The consecutive-endpoint probability follows by contracting the ordered pair into one symbol in the induced permutation. Sum over `E.usedArcs`. Derive the selected theorem first, then use `O.trisContaining`, `O.mem_trisContaining`, `M.MultLeThree`, `E.tauSel_univ_eq_tauC3` and `E.nuSel_univ_eq_nuC3` for the full version. For glued leaves use `E.tauSel_eq_setTau`, `E.nuSel_eq_setNu` and `E.hereditary_oneSharedCol_gluing` or `E.matrix_oneSharedCol_gluing`. To include width-three leaves, bridge the two definitions of selected optima using `E.tauSel_eq_tauInt` and `E.nuSel_eq_nuInt`. `E.selectedMatrix` and `W.c3MatrixSel` have the same entries. Apply `W.oriented_partialThreeTree_hereditary_tuza_four_thirds` and weaken its coefficients before gluing. `W.partialThreeTree_hereditary_three_halves_tfae` is the existing alternative for its link hypothesis.
7. **Obstructions and exact regularity, target.** Use `M.clique_common_spine_of_card_ge_three` and `M.conflict_c5_forces_I52` with distinct intersection arcs for §5–6. For the finite lemma encode normalized cyclic words, disjointness and the four filtering counts separately, with a proved correspondence before enumeration. For §7 count cubic links on the support of the selected system, specializing to `M.ExactThreeReg` and `M.activeArcs` only for the full case. `M.exactThreeReg_moore_and_half` supplies the previous general lower bound. The balance argument uses integer in/out counts, stronger for the leave than merely invoking `M.odd_multiplicity_eulerian_boundary_mod2` and `M.odd_multiplicity_boundary_ne_one_two`.

The proposed Core results are independent of the application. All geometric statements, the numerical table, forbidden subtournaments and witness encodings stay in the target. A subsequent Lean implementation should check one file at a time with the pinned toolchain, no warnings or proof placeholders, no native decision procedure or added axioms, and inspect `#print axioms` for each endpoint against the repository allowlist.

