# Astra 119 · Exact weighted Caccetta–Häggkvist after Wave F

**Directed Arithmetic Tensor Geometry (DATG) · Research report and [exact replay](verify_astra119.py)**

**Verdict.** This study does not prove unrestricted CH(3) or CH(q). The strongest all-\(q\) result here is a stationary-walk proof of weighted CH when no arc has an alternative directed walk of length \(2,\ldots,q-1\). Equality on a nontrivial strong positive support for \(q\ge3\) forces a uniformly weighted directed \((q+1)\)-cycle. A separate suppression argument proves hereditary weighted CH on **every orientation of a partial 2-tree**. Both results allow highly irregular graphs.

| Question | Proved here | Boundary |
|---|---|---|
| Which Schur eliminations survive? | A bordered formula valid at every pivot, exact null vectors at singular pivots, two-sided sign constraints and the sharp range of regular rank-one splittings | Inverse positivity of the compressed matrix gives no automatic principal-support minimality |
| Can a minimum failure have a two-cut? | No at \(q=3\). Hereditary gluing holds for arbitrary two-sums there and for edge-clique sums at all \(q\). All other candidates have a prescribed serial form with exact distance and cost tests | A cyclic interior crossing distance layers can obstruct the fixed-terminal path substitution |
| Can mixed light vertices be eliminated? | All-\(d\) dual certificate, unconditional elimination with sink cores, and a sharp formula for a whole family with complete outer joins. A smallest saturated mixed example has order 10 and passes all three scalar screens | General cyclic cores with conflicting light arcs remain open at load \(m\) |
| What does regularity buy? | A finite cut-norm criterion with recursive excess transfer and an explicit Shen stopping size. There is also an unconditional neighborhood of any fixed independent-fibre template with a weighted certificate | The hypotheses on density, degrees and inner structure matter. Simultaneous ball doubling fails already on five vertices |

These are mathematical proofs and finite tests. I make no priority claim. I read the pinned source statements without running Lean. Relevant baselines are the [README](../../../../README.md), [catalog](../../../../DATG/CATALOG.md), [Astra 118](../astra118_datg_close_ch/report.md), [Neon 36](../neon36_signed_inverse_killtests/report.md) and [SignedInverseAndStability](../../../../DATG/Targets/CH/SignedInverseAndStability.lean). New statements below are candidates for formalization.

## Conventions and imported facts

Let \(D\) be finite, nonempty, loopless and simple, with \(A_{ij}=[i\to j]\). Write \(O_i,I_i\) for open neighborhoods, \(R_i=V\setminus(\{i\}\cup O_i\cup I_i)\), \(J=\mathbf1\mathbf1^\top\), \(M=I+qA,\ N=M-J\), \(q\ge2\). The condition \(QFree(q)\) excludes directed cycles of lengths at most \(q\), equivalently nonempty closed walks that short. The weighted conclusion is

\[
  \min_i (Mw)_i=\min_i\{w_i+q w(O_i)\}\le W=w(V)\qquad(w\ge0). \tag{W}
\]

Unit weights give \(q\delta^++1\le n\). Hereditary means (W) for every nonempty induced subgraph. Universal equivalence to ordinary CH follows from `ch_amplification_equivalence`. Nothing below requires another amplification conjecture.

Here are the exact uses of [SignedSupport](../../../../DATG/Core/SignedSupport.lean) and `ch_minimal_failure_properties`. Choose a smallest **induced** support with a strict failure. Its witness is positive, and the graph is strong by restriction to a sink SCC. If \(Nh\ge0\) and some \(h_i<0\), increase a strict positive witness along \(h\) to the first zero coordinate. Its image stays strictly positive and restriction contradicts minimality. Both signs of a kernel vector then give invertibility, and the coordinate preimages give \(B=N^{-1}\ge0\). Off-diagonal entries are positive since \(\operatorname{adj}N\equiv (1-n)I+J\bmod q\), by evaluating at \(I-J\). Put
\[
 u=B\mathbf1,\quad v=B^\top\mathbf1,\quad T=\mathbf1^\top u=\mathbf1^\top v,\quad H=T+1.
\]
Then \(Mu=M^\top v=H\mathbf1\), with \(u,v>0\). Minimality holds in the transpose too. If a proper support admitted a transposed violation, the same boundary argument on a smallest such support would give a nonnegative inverse there, hence a primal violation there. This is impossible. Moving mass between dominated columns and applying the transpose gives both open-neighborhood antichains. In particular \(O_i=\{j\}\) iff \(I_j=\{i\}\) on an arc \(i\to j\).

An **order-minimum** failure is smallest among all \(QFree(q)\) failures. This stronger choice is specified where an arc addition or a new gadget is used. A graph of the same order obtained solely by adding legal arcs still fails and still has all the minimum-support properties. The reverse of an order-minimum failure is also order-minimum by the nonnegative inverse argument. Finally, finite minimax says that (W) on a fixed graph is equivalent to the existence of a probability \(\lambda\) with \(M^\top\lambda\le\mathbf1\). This follows by maximizing the minimum row payoff over column probabilities and interchanging the players. No integrality assertion is involved.

## 1. Elimination with one scalar border

### 1.1 A formula with no exceptional \(M\)-pivots

For a proper nonempty eliminated set \(F\), retain \(K\) and write
\[
 C=M_{FF}^{-1},\quad L=M_{KF},\quad R=M_{FK},\quad
 D=M_{KK}-LCR,\qquad
 a=\mathbf1-LC\mathbf1,\quad b^\top=\mathbf1^\top-\mathbf1^\top CR,\quad
 d_F=1-\mathbf1^\top C\mathbf1 .
\]
All ones vectors have the indicated block sizes. Every principal \(M\)-determinant is \(1\bmod q\). Thus \(C\) and \(D^{-1}=(M^{-1})_{KK}\) always exist over the rationals, including at composite \(q\). In the localization with denominators coprime to \(q\), \(a,b\equiv\mathbf1\) and \(d_F\equiv1-|F|\pmod q\).

**Theorem 1.** The determinant of \(N_{FF}\) is \(\det(M_{FF})d_F\). For \(d_F\ne0\),
\[
 S=N/N_{FF}=D-\frac{ab^\top}{d_F},\qquad S^{-1}=B_{KK} \quad\text{if }N\text{ is invertible}. \tag{1}
\]
For every \(F\), even when \(d_F=0\), the correct reduced operator with the scalar retained is
\[
 \mathcal D_F=\begin{pmatrix}D&-a\\-b^\top&d_F\end{pmatrix},\qquad
 \mathcal D_F^{-1}=\begin{pmatrix}B_{KK}&u_K\\v_K^\top&1+T\end{pmatrix}. \tag{2}
\]
The inverse assertion requires only invertibility of the full \(N\). In particular
\[
 B_{KK}a=d_Fu_K,\quad b^\top B_{KK}=d_Fv_K^\top,\quad
 v_K^\top a=b^\top u_K=d_F(1+T)-1. \tag{3}
\]

**Proof.** Append a row and column to form \(\begin{pmatrix}M&-\mathbf1\\-\mathbf1^\top&1\end{pmatrix}\). Pivoting on 1 gives \(N\), and direct multiplication gives inverse \(\begin{pmatrix}B&u\\v^\top&1+T\end{pmatrix}\). Pivoting instead on \(M_{FF}\) gives (2) by block elimination. The determinant calculation on \(F\) uses the same two orders. Eliminating the remaining scalar gives (1). Multiplying (2) on both sides gives (3). This also proves the iterated formula, since solving for eliminated variables successively gives the unique solution for their union. For signed pivots one must check each intermediate determinant, as required by `crabtree_haynsworth_inv_nonneg` in [SchurMonotonicity](../../../../DATG/Core/SchurMonotonicity.lean). □

**Consequences.** At a minimum induced failure every admissible signed compression has a nonnegative inverse with positive off-diagonal entries, positive primal and dual row sums, and total inverse mass and trace bounded by those of \(B\), by restriction. At a singular pivot with invertible full matrix, \(B_{KK}\) has nullity **exactly one**. Its right and left null vectors are \(a,b\), with no zero coordinate by the congruence. A second independent kernel vector could be combined with the first so that appending a zero gives a nonzero vector killed by the full inverse in (2). When \(|K|\ge2\), each vector must have both signs by positivity off the diagonal. For \(|K|\ge2\), if \(F\) itself has positive exact primal and dual laws \(h=C\mathbf1,\ k=C^\top\mathbf1\) of sum 1, some external vertex sends to \(h\)-mass above \(1/q\) and another sends to mass below \(1/q\). Both inequalities also occur for incoming \(k\)-mass. For \(|K|=1\), (3) forces **both** external incidences above \(1/q\).

For \(F=I(qr+1,r)\) the two laws are uniform. A vertex cannot have both at least \(r+1\) parents and \(r+1\) children in \(F\). Its child set plus \([0,(q-2)r]\) must miss its parent set by short returns. Adding an interval of length \(l+1\) to a nonempty cyclic set increases size by at least \(l\) unless it fills the circle, by extending runs into gaps. The sizes would total at least \(qr+2\). Thus a minimum support containing this interval has **distinct** external vertices, one receiving from at least \(r+1\) interval vertices and one sending to at least \(r+1\). In particular a one-vertex extension cannot be a minimum failure. This conclusion does not assume that the interval itself has hereditary weighted CH.

### 1.2 Structured pivots worked out

* **Singleton.** \(N_{vv}=0\) always. There is no ordinary one-vertex Schur complement of \(N\). With \(l=A_{Kv}, r=A_{vK}\), the border gives \(D=M_{KK}-q^2lr,\ a=1-ql,\ b^\top=1-qr,\ d_F=0\). Thus \(B_{KK}\) is singular even when \(B\) is invertible.
* **Out-neighborhood \(F=O_v\).** Put \(s=\mathbf1^\top C\mathbf1\). Then \(L_{v*}=q\mathbf1^\top,\ R_{*v}=0\), so \(D_{v*}=(M_{KK})_{v*}-q\mathbf1^\top CR,\ D_{*v}=(M_{KK})_{*v},\ a_v=1-qs,\ b_v=1\). If \(d_F\ne0\), \(S_{vv}=(q-1)s/(1-s)\). At \(q\ge3\), columns of \(R\) indexed by \(I_v\) vanish as well, by \(A^2\circ A^\top=0\). The in-neighborhood formula is the transpose on the reversed digraph. Internal arcs of \(O_v\) need not vanish.
* **Independent shore of size \(f\).** \(C=I,\ d_F=1-f\). If \(l_i=|O_i\cap F|,\ r_j=|I_j\cap F|,\ c_{ij}=|O_i\cap F\cap I_j|\), then for \(f\ge2\)
\[
 S_{ij}=M_{ij}-q^2c_{ij}+(1-ql_i)(1-qr_j)/(f-1).
\]
Maximality only ensures \(l_i+r_i>0\). An inclusion antichain of neighborhoods does not imply independence, so one must use (1) for a general such shore.
* **Induced forward path on \(f\) vertices.** With shift \(U\), \(C=\sum_{j=0}^{f-1}(-q)^j U^j,\ d_F=1-\sum_{j=0}^{f-1}(f-j)(-q)^j\). For \(f\ge2\) this is nonzero by the recurrence below. For an induced cycle replace \(U\) by the cyclic shift and divide the finite inverse sum by \(1-(-q)^f\). Then \(d_F=1-f/(1+q)\), singular precisely at \(f=q+1\). Substitution in (1) counts signed walks between boundary neighbors. Extra chords require the actual \(C\).
* **Leave a two- or three-vertex separator.** If \(F=\bigsqcup F_j\) with no intershore arcs, \(D=M_{KK}-\sum L_jC_jR_j,\ a=1-\sum L_jC_j1,\ b^\top=1^\top-\sum1^\top C_jR_j,\ d_F=1-\sum1^\top C_j1\). This reduces the entire question to order two or three plus one scalar, even for singular individual signed shores. For two retained vertices and nonsingular signed pivot, \(S_{11},S_{22}\) have weak sign \(\det S\), and \(S_{12},S_{21}\) have strict opposite sign by the two-by-two inverse. At three vertices the identical test is \(\operatorname{cof}_{ji}(S)/\det S\ge0\) with strict inequality off the diagonal. These tests concern the retained inverse block only.

For the path nonvanishing, let \(c_f=\mathbf1^\top C\mathbf1\). The successive increments \(c_f-c_{f-1}=(1-(-q)^f)/(1+q)\) alternate with growing magnitude from \(f=2\) onward. Starting at \(c_1=1\), the even terms are strictly below 1 and the odd terms from 3 strictly above 1. This proves the stated pivot test.

One useful arithmetic refinement of the zero-walk law holds for all principal blocks. For distance \(r\) inside that block,
\[
  C_{ij}\equiv(-q)^r(A_{FF}^r)_{ij}\pmod{q^{r+1}},\qquad C_{ii}\equiv1\pmod{q^{q+1}}\quad(QFree(q)).
\]
Truncate the geometric series and multiply by \(I+qA_{FF}\) to verify both. No infinite series over the reals is being used.

### 1.3 The exact range of the natural splitting

**Theorem 2.** Suppose \(n\ge2\) and \(B\ge0\). Set \(c=\min_{ij}B_{ij}/(u_i v_j)\). For \(t\ge0\), the splitting \(N=(N+tJ)-tJ\) is regular exactly for
\[
 0\le t\le t_*=\frac{c}{1-Tc}<1,\qquad
 \rho((N+tJ)^{-1}tJ)=\frac{tT}{1+tT}.
\]
Indeed \((N+tJ)^{-1}=B-tuv^\top/(1+tT)\), verified by multiplication. Summing \(B\ge cuv^\top\) gives \(Tc\le1\), with equality forcing rank one. The iteration matrix is rank one with the displayed nonzero eigenvalue for \(t>0\). At \(t=1\) inverse nonnegativity is impossible. If \(M^{-1}\ge0\), then \(I=MM^{-1}\ge M^{-1}\) since \(M\ge I\). Its inverse would be diagonal, impossible in the presence of an arc. With no arcs \(N\) has no strict witness. This proves the strict upper endpoint. In fact the rank-one iteration products are nonnegative even beyond \(t_*\), while the required nonnegative pivot inverse has failed. This locates the missing hypothesis of the regular and weak-regular comparison theorems exactly. The Z-matrix exclusion also requires *minimal* positive support. For \(q\ge3\), even on the forbidden control \(C_q\) the positive-inverse matrix \(N\) has a positive scalar compression after eliminating \(q-1\) vertices, with no contradiction.

For reference, if \(G=M^{-1}, x=G1,y=G^\top1,\sigma=1^\top x\), then \(B=G+xy^\top/(1-\sigma)\) for \(\sigma\ne1\). A minimum failure has \(x,y>0,\sigma=T/(1+T)<1\). Its full inverse test is \((1-\sigma)(-G_{ij})\le x_i y_j\) for **all** ordered pairs. There is no justification for discarding the nonedges. With \(F_+=\sum_{i\to j}B_{ij}\), \(Z=\sum_i\sum_{j\in R_i}B_{ij}\), \(E=T-\operatorname{tr}B\), taking the trace of \(NB=I\) gives
\[
 q\sum_{i\to j}B_{ji}=n+E,\qquad qZ=(q-1)E-n-qF_+ .
\]
Thus \(Z<-n/q\) iff \((q-1)E<qF_+\). The weaker condition \((q-1)E<n\) and \(F_+\ge0\) by itself gives \(Z<0\) in this calculation. The stronger conclusion in Neon 36 §I.2 needs the extra comparison, which does hold for its three final regular examples because \(E<0\). At \(q=3\), \(P=2N+N^\top\) has entries \(3,0,-3\) on forward arcs, reverse arcs and nonedges. It yields the existing SNC separator, without a pointwise sign law for \(B\).

| \(n,q\) | Signs of minima on diagonal, forward, reverse | Negative ordered nonedges |
|---|---|---:|
| 9, 5 | − − + | 48 |
| 12, 3 | + − + | 60 |
| 29, 3 | − + + | 406 |
| 63, 5 | + + + | 1,638 |
| 79, 3 | + + + | 3,081 |
| 139, 3 | + + + | 9,591 |

The replay constructs all six from rows or multiplicative orbits, verifies saturation and both antichains, and solves the full integer inverse systems. It also tests 24 irregular saturated completions. The rank-one identities explain exactly what is inherited. They do not force a sign contradiction.

## 2. Two terminals, exact costs and minor exclusion

### 2.1 The two-variable LP and its only structural escape

Write \(V=X\sqcup\{a,b\}\sqcup Y\), both interiors nonempty with no arcs between them. Retain \(K=X\cup\{a,b\}\), delete \(Y\), and put \(r=w(O_a\cap Y), s=w(O_b\cap Y)\). For \(j\in K\) write \(c_j=(M_{aj},M_{bj})\). The terminal columns are \((1,q[b\to a])\) and \((q[a\to b],1)\). Interior columns belong to \(\{0,q\}^2\).

**Theorem 3.** Form the lines \(c_j\cdot z=1\) for nonzero columns, and the two coordinate axes. Intersect every nonparallel pair, retaining \(z\ge0\) with \(c_j\cdot z\le1\) for all \(j\). Call this finite set \(E_K\). Exactly
\[
 \operatorname{cost}(K;w)=q\max_{z\in E_K}(r z_1+s z_2).
 \tag{4}
\]
The shore is reducible in the specified replacement sense iff **each** vertex value is at most \(w(Y)\). Exchange the interiors or reverse the graph for the other tests. After merging identical columns the test has constant size.

**Proof.** Only the two terminal rows lose load, so all other replacement constraints have right side zero and nonnegative coefficients. Strong duality is `twoCut_block_shore_duality` in [DirectedConnectivity](../../../../DATG/Core/DirectedConnectivity.lean). The dual polygon is bounded since the terminal columns bound both coordinates by 1. A linear optimum lies at a vertex. Adding the optimal replacement to the retained weights preserves all retained loads and does not increase the total when (4) passes. □

A common successor in \(X\) gives cost \(\max(r,s)\) by placing that mass there and using the per-row coefficient bound \(q\). With nonadjacent terminals, surviving successors for both and no common one, the cost is \(r+s\). With a terminal arc, (4) includes the diagonal credit automatically.

**Theorem 4 (serial dichotomy).** On a minimum induced failure with a two-cut, up to exchanging \(a,b\), all boundary arcs have the form
\[
                  a\longrightarrow X\longrightarrow b
                   \longrightarrow Y\longrightarrow a. \tag{5}
\]
Every indicated interface is used. The terminals are nonadjacent. Conversely (5) forces failure of all four direct shore tests on the two strict exact laws.

**Proof.** A common successor in either interior would give a replacement. In its absence, deleted demands use disjoint columns, so any shore where both terminals have a surviving successor works by replacing each lost mass separately. Thus each shore has a terminal with no surviving successor. The same terminal cannot be missing on both shores by strong connectivity. Hence the two terminals lose on opposite shores, forbidding even a terminal arc. Apply the same argument in the transpose. The pairing which returns each interior to its own entry would disconnect the graph. This proves (5). Conversely, deleting \(Y\) leaves row \(b\) with only its diagonal, so the cost is \(q w(O_b)=H-w_b>w(Y)\) at \(w=u\). The other three tests follow by symmetry. □

**Corollaries.** For every \(q\), edge-clique sums of hereditarily valid pieces are hereditarily valid. At \(q=3\) the edge requirement drops completely. Take a minimum induced failing support. If it lies in one shore it is excluded by hypothesis. If it spans both interiors it needs both terminals by strong connectivity and the one-cut lemma. An edge contradicts (5). At \(q=3\) apply (W) inside each of \(X,Y\) and use the singleton rows \(a,b\). In the cyclic list of four masses \(W_i\) these give \(H\le W_i+3W_{i+1}\). Summing gives \(4H\le4T\), impossible. These proofs iterate over a tree of such gluings. In particular a minimum weighted CH(3) failure has **3-vertex-connected underlying graph**, since it is strong, has at least four vertices, and has no one- or two-cut. This says nothing about deleting two vertices while preserving *directed* strong connectivity.

The distinction between gluing and an unconditional class theorem matters. Every graph embeds as an induced subgraph of a graph with a two-cut, by adjoining two new terminals pointing to the graph and a new vertex pointing to both terminals. Thus hereditary (W) on all two-separable graphs with arbitrary pieces would imply universal (W). Minimum-support exclusion alone does not prove ordinary (W) for arbitrary pieces either.

### 2.2 The exact metric and load tests for gadgets

Let \(s\) be the shortest \(a\)-to-\(b\) length through \(X\) and \(t\) the shortest return through \(Y\) in (5). In a general separator write \(d_X(i,j)\) for the shortest passage with nonempty interior in \(X\), infinity if absent. A simple cycle meeting both interiors goes once through each terminal. Cutting there splits it into opposite passages. Conversely such paths glue to a simple cycle. So the shortest crossing length is exactly
\[
 \min\{d_X(a,b)+d_Y(b,a),\ d_X(b,a)+d_Y(a,b)\}.
\]
One must also check both closed-shore girths. This proves the criterion of `twoCut_girth_formula` and explains why `twoCut_gadget_preserves_girth` works. For one fresh path \(a\leadsto b\) of length \(l\), test \(l+\operatorname{dist}_{\rm retained}(b,a)>q\), including direct terminal arcs in the retained graph. For an added arc take \(l=1\), counting a duplicate only once.

**Further order-minimal rigidity.** In (5), \(s+t=q+1\). Indeed if \(s+t\ge q+2\), let \(x\) follow \(a\) on a shortest passage. Add \(a\to j\) for every \(j\in O_x\). A cycle through a new arc has length at least \(1+s-2+t>q\), since every such \(j\) needs at least \(s-2\) steps to \(b\), including the possibility \(j=b\). No simple cycle uses two new arcs. Now \(O_x\subseteq O_a\), impossible. Further, every \(x\in X\) satisfies
\[
 \operatorname{dist}(a,x)\le s-1,\qquad \operatorname{dist}(x,b)\le s-1.
\]
If the second fails, each child \(j\) of \(x\) has distance at least \(s-1\) to \(b\), so the same additions are safe and impossible. Reverse for the first bound and exchange shores for \(Y\). All this needs order minimality, since a larger arc set has been used.

**Theorem 5 (sharp replacement budget).** In (5), replace \(X\) by a path \(a\to z_1\to\cdots\to z_k\to b\) with no other arcs on its interior, \(k\ge1\), and fix the old weights elsewhere. For a target \(h\), put \(r_0=w_a,\ r_i=(h-r_{i-1})_+/q\). The minimum new mass to meet the terminal-\(a\) and interior targets is
\[
  C_{\rm fix}=\sum_{i=1}^k r_i+(h-qw_b-r_k)_+,\qquad
  C_{\rm top}=\sum_{i=1}^k r_i+(h-qw_b-r_k)_+/q \tag{6}
\]
when \(b\) is fixed and when a nonnegative top-up at \(b\) is included in the cost, respectively. All other old rows retain their previous lower bounds. Greedily decrease any excess in \(z_i\) for \(i<k\) by \(\Delta\), raising its successor by at most \(\Delta/q\). This preserves feasibility and decreases cost. On the last constraint the extra unit costs 1 at \(z_k\) and \(1/q\) at \(b\). This proves (6). For a direct new arc the test is \(w_a+q w_b\ge h\), or top up \(b\) by the shortfall divided by \(q\).

Order drops iff \(k<|X|\). For target \(H\), cost at most \(w(X)\) suffices. With the exact original law the path substitution carries a strict failure iff some \(h\le H\) satisfies \(T-w(X)+C(h)<h\), with the corresponding cost in (6). Indeed a row in \(Y\) stays at \(H\) even after a top-up, and all retained rows other than \(a\) stay at least there. With arbitrary gadgets and all weights free, minimize \(\sum w_i\) subject to \(Mw\ge1,\ w\ge0\). A strict violation exists iff this optimum is below 1, by scaling. For a reduction, impose the girth test above and fewer new interior vertices than deleted ones as well. For two shores minimize over terminal weights and a split of each residual demand \((1-w_i-q[i\to j]w_j)_+\) between the interiors. Each interior independently minimizes its mass subject to its own rows and to delivering its two assigned terminal demands. Adding the values and the terminal weights gives the full optimum, because every feasible vector splits its deliveries this way, and the two solutions paste. This separates the metric and load questions exactly.

**A closed all-\(q\) subfamily.** In \(X\), set \(L_j=\{x:\operatorname{dist}(x,b)=j\}\) for \(1\le j<s-1\), \(L_{s-1}=\{x:\operatorname{dist}(x,b)\ge s-1\}\), and \(L_0=\{b\}\). For every \(1\le j\le s-1\), suppose the tail \(\bigcup_{i\ge j}L_i\) has a sink SCC contained in \(L_j\). This holds for an acyclic interior, since its tail has a sink and a shortest next step forbids a sink in any higher layer. It also holds if each SCC is confined to one layer. Apply proper (W) to that sink SCC. Its only exits from the tail go to \(L_{j-1}\), by the distance inequality. Therefore
\[
                   H\le w(L_j)+q w(L_{j-1}).
\]
The entry satisfies \(H\le w_a+q w(L_{s-1})\). This compresses the side at total mass unchanged. With the condition on both sides, the cyclic sequence of \(s+t\ge q+1\) masses gives \((s+t)H\le(q+1)T\), impossible. In particular **both interiors acyclic** suffices for hereditary two-sum closure at every \(q\) with valid shores, since acyclicity persists in the minimum support. A single side satisfying the test contradicts order minimality if it loses at least one vertex. A side of length two compresses regardless of its SCCs. This also proves the case of a feedback vertex set of size one, by layering the acyclic remainder toward the removed root with top layer capped at \(q\). In a strong obstruction all children of the root are in that top layer, and a shortest return supplies every layer.

**Smallest failure of the fixed-terminal shortcut.** For \(q\ge3\) take \(X=C_{q+1}\) with positions \(0,\ldots,q\), \(a\) pointing to every position except 1, and only \(1\to b\) exiting. Return by a path of length \(\max(2,q-2)\) through \(Y\). All masses are 1 except \(w_b=1/(2q)\) and the first vertex of \(Y\) of mass 2. The shortest crossing has length \(\max(5,q+1)\) and the internal cycle has length \(q+1\). The minimum load is \(h=q+1\), attained at ordinary internal cycle rows. The first distance layer has load bound \(1+1/2<h\). In (6), \(k=2,\ r_1=r_2=1\), so \(C_{\rm fix}=h+1/2>w(X)=h\). Top-up succeeds. This example concerns preservation at the stated target. It satisfies (W).

Any obstruction to this shortest-path test at a common lower load must have a cyclic deleted interior, since the acyclic proof needs only a sink. Thus \(|X|\ge q+1\). With \(Y\ne\varnothing\) and two terminals this gives \(n\ge q+4\). The construction attains this lower bound at \(q=3,n=7\) and \(q=4,n=8\). At 3 a shorter new path is also legal. The obstruction is specifically to copying the original shortest passage length at fixed terminal weights. At 4 no shorter path is legal.

For odd \(q\ge5\) take instead \(a\) pointing to the even positions and all odd positions pointing to \(b\). It has the same fixed-price obstruction. It is a saturated bilateral antichain. Every pair lies together on a \((q+1)\)-cycle, using either the interior cycle or an even-to-odd step and the return path. This forbids every absent arc. Singleton rows target odd positions or vertices along the return path, each with just one parent. The remaining rows are distinct even-successor-plus-\(b\) pairs and the set of all evens, which are mutually incomparable. Reversal interchanges the roles of the parities.

### 2.3 All partial 2-trees

**Theorem 6.** If the underlying graph is \(K_4\)-minor-free, (W) holds hereditarily for every \(q\ge2\). This includes partial 2-trees, series–parallel and outerplanar graphs. For standard graph-class terminology see [Longest Paths in Partial 2-Trees, §2](https://arxiv.org/pdf/1310.1376#page=4).

**Proof.** Work in a minimum induced obstruction. Every degree-two vertex has one incoming and one outgoing arc by strong connectivity. If all degrees are two, a directed cycle of length at least \(q+1\) satisfies (W) by summation. Otherwise suppress maximal chains with degree-two interiors. They are directed paths. A path \(a=v_0\to\cdots\to v_L=b\) with \(L\ge2\) forces \(O_a=\{v_1\}, I_b=\{v_{L-1}\}\) by paired degree rigidity. A loop would leave only degree two at its branch. Same-direction parallel paths are impossible. Two opposite paths with interiors would again force degree two at their endpoints.

The remaining parallel possibility is that path and a direct arc \(b\to a\), whence \(L\ge q\). Let \(U\) be the remaining vertices. If empty, the endpoints cannot be branches. Otherwise \(U\) can send to the path only at \(a\), so proper (W) gives \(H\le w(U)+q w_a\). Sum with the first \(L\) path rows at \(w=u\). This gives
\[
 (L+1)H\le(q+1)T-w_b-qw(U),
\]
a contradiction. The suppressed graph is now a simple minor of minimum degree at least three.

For completeness such a graph has a \(K_4\) minor. In a \(K_4\)-minor-free graph on at least three vertices, given a prescribed clique of size at most two, there is a vertex of degree at most two outside it. Induct on order, the three-vertex case being immediate. For a separation of order zero or one take a component away from the prescribed clique and include the separator, prescribing the separator in the induction. If that subgraph has only one or two vertices, use a vertex of its interior directly. For a two-cut in a 2-connected graph do the same and complete the cut edge, which is a minor by contracting a path through the opposite side. The degree found off the cut is unchanged. In a 3-connected graph remove a vertex. The remainder has minimum degree at least two and contains a cycle. The component outside the cycle containing the removed vertex has at least three attachments by 3-connectivity. Contract this component and reduce the cycle to a triangle retaining three chosen attachments to obtain a \(K_4\) minor. This proves the contradiction. Outerplanarity is minor closed and excludes \(K_4\) by the outerplane edge bound \(2n-3\), obtained by triangulating the polygon. □

The argument also works directly under the assumption that the underlying graph has no subdivision of a simple graph of minimum degree at least three. Suppression produces precisely such a subdivision.

### 2.4 Splitting off

`complete_splitting_off_eulerian_local` preserves local arc connectivities away from the eliminated vertex in the capacitated Eulerian setting. On \(C_{q+1}\) there is just one pairing and it creates \(C_q\), preserving all those connectivities. This is a smallest nontrivial strong \(QFree(q)\) example. A single split \(i\to z\to j\) is safe for girth iff the return distance \(j\leadsto i\) in the residual graph exceeds \(q-1\). With several splits one must also test cycles using multiple new arcs. With retained weights fixed, a parent's load change in a complete splitting of a simple graph, after suppressing duplicates, is \(q([j\notin O_i]w_j-w_z)\). On \(I(2q+1,2)\) the pairing \(-1\to0\to1\) collides with the existing jump two. With unit weights, distinct fresh heads preserve each parent's open degree. Arbitrary weights already defeat load preservation on the forced cycle split by taking \(w_z>w_j\). The splitting theorem alone supplies neither of the extra conditions.

## 3. Mixed exceptions, global transfer and scales

### 3.1 A dual certificate that ignores every arc inside the exception set

Use the core hypotheses of [MeasuredStability](../../../../DATG/Core/MeasuredStability.lean) with \(q=3,\ d\ge1,\ m=3d+1,\ \eta=1/(192m)\). The two positive laws \(w,p\) have total \(m\) each. Disjoint cores \(K_i,\ i\in\mathbb Z_m\), have each mass between \(1-\eta\) and \(1+\eta\), and their complement \(U\) has each mass at most \(\eta\). On each prescribed link \(i\to i+1,\ldots,i+d\) every endpoint misses at most \(\eta\) of the opposite core under either law. Assume forward \(w\)-loads and reverse \(p\)-loads at least \(m-1/32\). No discrepancy bound is used.

For \(x\in U\) let \(J_x=\{j:w(O_x\cap K_j)>\eta\}\), \(P_x=\{i:p(I_x\cap K_i)>\eta\}\). Each has size at least \(d+1\), since a smaller list gives neighborhood mass at most \(d+(m+1)\eta\), less than \(d+(31/32-\eta)/3\). Each \(i\in P_x\) avoids \(J_x+[1,d]\), since a single prescribed link would create a triangle. In fact **every** parent core avoids that sumset, by the incoming link bound on the parent. The cyclic gap count gives \(|J+[1,d]|\ge |J|+d-1\) when proper, by extending each run into the following gap by up to \(d-1\). Hence both lists have size exactly \(d+1\), and every parent core is in \(P_x\). Reversal gives the analogous full child containment. When \(d>1\), equality forces a single run since one gap is longer than \(d-1\) and a second would contribute strictly more. Thus \(J_x=[i,i+d]\), \(P_x=[i-d,i]\), called regular of label \(i\). At \(d=1\) the additional possibility is \(P_x=J_x=\{i,i+2\}\), called antipodal. Each listed piece has mass at least \(5/16\) by subtracting \(d(1+\eta)\) and all unlisted remainders from the lower bound.

All arcs **between cores** follow prescribed links. For a purported illegal \(x\in K_i\to y\in K_j\) with \(t=i-j\bmod m\) in \([d+1,2d]\), the two-step return exists since the middle core has mass \(>2\eta\). For \(1\le t\le d\) the link \(K_j\to K_i\) misses \(y\) at \(x\), hence \(w_y\le\eta\). The row of \(y\) sends at most \(d(1+\eta)\) to prescribed cores, at most \(d\eta\) backwards by digon exclusion and incoming link density, at most \(\eta\) to \(U\), and nothing across the already excluded offsets. Its load forces more than \(\eta\) of its own core as children, since \(1-1/32>(6d+7)\eta\). One of them points to \(x\), again impossible.

**Theorem 7.** Choose probabilities \(\lambda_i\) on \(K_i\) with \(M_{K_iK_i}^\top\lambda_i\le1\), available from proper (W). Set
\[
     c=w(U),\qquad h_x=\sum_i\lambda_i(I_x\cap K_i).
\]
Then
\[
  \min_{v\in\bigcup K_i}(Mw)_v
  \ \le\ m-\frac1m\sum_{x\in U}w_x(m-3h_x). \tag{7}
\]
In particular \(h_x\le d+1/3\) for every \(x\) closes the forward inequality, with strict exclusion at \(m\) if any column has strict spare capacity. This certificate is exact for a dual supported on the cores with mass \(1/m\) per core **and the specified internal caps**. Its feasibility is a linear problem. The converse for arbitrary dual laws is not asserted.

**Proof.** Sum the rows against all \(\lambda_i\). Each core column costs at most one internally and at most \(3d\) externally. Each exceptional column costs \(3h_x\). Divide the resulting \(m(m-c)+3\sum w_xh_x\) by \(m\). The calculation never charges a row in \(U\), even if it sends illegal arcs to other exceptional vertices. □

It suffices to cap the own-core parent mass at \(1/3\) for regular \(x\), and the parent mass in one of its two cores at \(1/3\) for antipodal \(x\), since the other \(d\) contributions cost at most one each. In particular a common successor in that core of all those parents enforces the cap by its dual column.

**Unconditional mixed elimination with sinks.** If every core has an internal sink \(s_i\), use its point mass. The forward lower load implies
\[
 w_{s_i}\ge1-1/32-3(d+1)\eta.
\]
Consequently every visible out-piece of mass at least \(5/16\) contains that sink, since \(1+\eta-w_{s_i}<5/16\). In the shared own core (both shared cores for antipodes) the sink cannot point to \(x\). Thus \(h_x\le d\) and (7) gives \(\min Mw\le m-c/m\). This excludes every nonempty mixed set at load \(m\), including arbitrary cyclic or illegal light-to-light arcs. No induction is needed. Acyclic cores are a special case.

### 3.2 Sharp load thresholds for split cores

Take complete prescribed joins and no other cross-core arcs. In every core fix a sink \(s_i\) receiving from every other core member and a source \(t_i\) sending to every other member. They coincide for singletons. Allow arbitrary \(QFree(3)\) interiors satisfying these endpoint rules. Suppose each exceptional vertex sends to at least \(d+1\) distinct core sinks and receives from at least \(d+1\) core sources. Other arcs at \(U\) are unrestricted subject to girth. Fix the two positive laws on \(U\), with sufficiently small totals. Define
\[
 e_i=3w(O_{s_i}\cap U),\quad \beta_w=-c+\frac{\sum e_i}{m}.
\]
Define \(\beta_p\) by reversing arcs, interchanging sinks and sources and using \(p\).

**Theorem 8.** The sharp supremum of the simultaneous minimum of all forward and reverse loads over positive core laws in the mass windows is
\[
                  m+\min(\beta_w,\beta_p). \tag{8}
\]
Each forward exception costs at least \(w_x/m\) off the threshold, and similarly in reverse. With a nonsingleton core the corresponding endpoint upper bounds are strict for positive core weights.

**Proof.** The sink rows sum to at most \(m(m-c)+\sum e_i\), with an exact loss \(\sum_i(w(K_i)-w_{s_i})\). For each \(x\) its \(d+1\) or more sink targets exclude \(J+[1,d]\) from the set of core sources pointing to it, by triangles. Its \(d+1\) or more source parents force equality in the same gap count as before, so there are exactly \(d+1\) possible parent indices. At least one is also a sink target, since the two profiles share an index. Hence at most \(d\) sinks point to it. This proves the stated deficit. The reverse proof is identical.

Let \(L=I+3A_{I(m,d)}\). Put \(W=\mathbf1+L^{-1}(\beta_w\mathbf1-e)\). Then \(\sum W_i=m-c\) by the column sums of \(L\), and \(LW+e=(m+\beta_w)\mathbf1\). For example \(c\le\eta/(8\max(1,\|L^{-1}\|_\infty))\) suffices, using the maximum absolute row sum norm, since \(|\beta_w|\le c,\ |e_i|\le3c\). Put almost all \(W_i\) on the sink and share a vanishing positive remainder over the other members. Sink rows approach the upper bound. Other core rows have at least the prescribed joins and their own sink, and every exceptional row hits \(d+1\) sinks. In the limit all these rows have load at least \(3(d+1)(1-\eta)>m\). The two assignments are independent, so the reverse construction gives (8). □

**A smallest saturated mixed example.** Here “mixed” requires an antipode and two distinct regular uncovered vertices joined by an illegal cross-arc at \(m=4\). In order \(B_0,A_0,C,B_2,A_2,B_3,A_3,x,y,z\) take the following zero-based rows.

```text
0   1 2 7 9       5   0 1 6 7
1   2             6   0 1
2   3 4 8         7   1 2 8 9
3   4 5 6 8 9     8   4 6
4   5 6           9   1 4 8
```

The first seven vertices are the four cores in order, with \(C\) alone. The regular labels are \(0,2\) for \(x,y\), with \(x\to y\) illegal, and \(z\) is antipodal on \(0,2\). The exact replay verifies for each ordered pair \(i\ne j\) that \(i\to j\) iff the return distance exceeds two. This finite certificate proves both girth and saturation. Each regular label requires a split own core by disjointness of the two visible pieces. At illegal offset two, \(I_x\cap O_y=\varnothing\) forces a third split core at their shared intermediate label. At offset one the two own labels are adjacent, so one of the antipodal labels gives a third split. Thus at least seven core vertices and three exceptional vertices are necessary.

At equal exceptional masses \(e>0\) in each law the sharp supremum is **\(4-9e/4\)**. Indeed the forward sink rows \(1,2,4,6\) sum to \(16-9e-\sum w_{B_i}\), and the reverse source rows \(0,2,3,5\) to \(16-9e-\sum p_{A_i}\). Explicit forward core masses are \(1-e(27,21,63,9)/40\) and reverse masses \(1-e(63,21,27,9)/40\) coordinatewise. Give the lighter endpoint mass \(0<\tau\le e\) in each split core, favoring sinks forward and sources in reverse. Direct substitution gives the simultaneous minimum \(4-9e/4-\tau\) for \(e\le\eta/3\). The order is \(1\bmod3\), and direct inverse calculation gives
\[
 \det N=-6354,\qquad T=13144/3177>2,\qquad
 \|u-v\|_1=6206/1059>2 .
\]
Both inverse row-sum laws have negative coordinates. The example fails the antichain test. The three scalar screens together with saturation therefore cannot restore cleanup at arbitrarily small negative slack. The order congruence comes from **exact homogeneous** load, not the strict failure equations. In the strict case one cannot impose it as an extra necessity.

For the earlier \(G_9\), four split cores and a single antipode sending to the even sinks and receiving from the even sources, no sink sends to the antipode. Formula (8) gives \(4-e\) at fixed exceptional mass \(e\), attained in the limit as the lighter endpoint mass tends to zero. Thus the sharp boundary for these families is genuinely approached from below. There is no counterexample at 4 here. For general cyclic cores the existence of the simultaneous caps in (7) or a different certificate remains unresolved.

### 3.3 Finite cut neighborhoods and quantitative descent

Use the labelled directed cut norm
\[
 \|A-H\|_\square=n^{-2}\max_{S,T\subseteq V}
           \left|\sum_{i\in S,j\in T}(A_{ij}-H_{ij})\right|.
\]
Here a relabeling exhibiting the claimed partition is enough. A fractional graphon overlay without a vertex partition is a different hypothesis.

**Theorem 9 (finite-template neighborhood).** Let \(F\) be any loopless template with nonempty independent fibres of proportions \(p_i\), and let \(H\) be its complete blow-up adjacency matrix. Put \(b_i=p(O_i^F)\). If
\[
 \|A-H\|_\square<\max_i p_i(1/q-b_i),
\]
then \(q\delta^+(A)+1\le n\). In particular if \(\min_i(p_i+qb_i)\le1\), a radius \((\min_i p_i)^2/q\) works. For a balanced tight \(m\)-part template the displayed threshold is \(1/(qm^2)\).

**Proof.** A failure has \(\delta^+\ge n/q\). On fibre \(i\) times all vertices the signed difference divided by \(n^2\) is at least \(p_i(1/q-b_i)\). This proves the result, including for graphs with errors inside the fibres. For the corresponding weighted cut norm, replace the normalized pair count by product mass. The test with vertex probabilities \(\mu\) and cell masses \(p_i\) has lower bound \(\max_i[p_i(1/q-b_i)-\sum_{x\in i}\mu_x^2/q]\) on a strict failure, by summing the individual strict row inequalities. The diagonal term cannot simply be dropped. □

This result uses no girth hypothesis on the perturbed graph. The next one permits **arbitrary internal blocks** in the comparison kernel, where the diagonal slack can be completely spent.

**Theorem 10 (excess descent).** Let \(q\ge3,d\ge1,\ m=qd+1,\ \eta=1/(64qm)\). In a \(QFree(q)\) graph set \(e(D)=1+q\delta^+(D)-n\). Suppose a partition \(D_i\) has sizes \((1\pm\eta/2)n/m\), every vertex has both \(1+q d^\pm(x)\ge(m-1/32)n/m\), and
\[
  \sum_{i\to j\text{ in }I(m,d)}
  (|D_i||D_j|-e_D(D_i,D_j))\ \le\ \eta^2 n^2/(32m^2). \tag{9}
\]
Here \(e_D(S,T)\) counts ordered arcs. It suffices to be within \(\eta^2/(32m^3d)\) in the above cut norm of any kernel equal to 1 on the prescribed rectangles, by summing \(md\) tests. There is a partition \(V_i\) with
\[
 (1-\eta)n/m\le |V_i|\le(1+2\eta)n/m,\qquad
 \max_i e(D[V_i])\ge e(D).
 \tag{10}
\]
In particular, ordinary CH holds whenever all the final parts are valid. A sufficient condition requiring no knowledge of those parts is \((1+2\eta)n/m\le q\lfloor(q+2)/2\rfloor\). More generally one may recurse on the cleaned parts, varying \(d\) at every level, until reaching that size or any other proved class.

**Proof.** Give every vertex both weights \(m/n\). The missing-link sum under the combined law squared is at most \(\eta^2/8\) by (9). Delete from the cores vertices exceeding missing mass \(\eta\) in any required direction, charging each deletion to an incident missing link. Each directional charge removes combined mass at most \(\eta/8\). The remaining cores meet the mass and link conditions, and the discrepancy at \(q=3\) is zero. Apply `uniform_block_density_to_exact_interval_core`, the cleanup step of [RegularityStability](../../../../DATG/Core/RegularityStability.lean) used by `uniform_block_density_contradicts_excess`. It extends the cores to a full partition with only allowed cross-arcs. Core mass and total discarded mass give the size bounds. Taking a minimum internal row in each part gives
\[
 n+e(D)\le e(D[V_i])+|V_i|+q\sum_{j=1}^d|V_{i+j}|.
\]
The last two terms average to \(n\), proving (10). A positive excess descends without any absolute loss and increases per vertex by at least \(m/(1+2\eta)\). For a nonempty leaf of size \(N\le q\lfloor(q+2)/2\rfloor\), a failure would give minimum degree at least \(r=\lceil N/q\rceil\) with \(2r-2\le q\). Then `high_girth_qFree_exact_bound` gives \(qr+1\le N\), impossible. This proves the recursive assertion by finite descent. □

The source theorem assumes validity on all proper induced sets. Here only the selected descendants need a stopping certificate. Neither a semidegree assumption nor inner validity follows from an arbitrary small edit bound on the cross-rectangles.

**An arithmetic stopping criterion.** For nonnegative integer weights \(a\) of positive total \(W\), put \(r=W/\gcd(W,q)\). If \(2r-2\le q\), then (W) holds. Indeed put \(l=q/\gcd(W,q)\), omit zero weights and replace vertex \(i\) by \(I(la_i,\lfloor(la_i-1)/q\rfloor)\), allowing independent fibres. A short cycle stays within a fibre or projects to a short nonempty closed walk, both impossible. The degree in that fibre is \(\lfloor(l(Ma)_i-1)/q\rfloor\). A strict failure makes it at least \(r\) everywhere at order \(qr\), contradicting Shen. Rational laws use a common integer scaling. More generally, with arbitrary positive fibre sizes \(b_i\), put \(d_i=\lfloor((Mb)_i-1)/q\rfloor\). When all \(d_i\ge1\) and \(2r-2\le q\), `shen_high_girth_deficit_bound` applied to the same construction gives
\[
 qr+1\le\sum_i b_i(1+(r-d_i)_+).
\]
The open-load blow-up theorem alone would omit the diagonal contribution.

**What removal actually transfers.** For fixed \(q\), consider graphs with \(o(n^l)\) simple directed \(l\)-cycles for every \(2\le l\le q\). By `directed_qfree_removal_lemma` there is a \(QFree(q)\) subgraph after \(o(n^2)\) deletions, by applying the theorem for each positive tolerance. Cut norms change by \(o(1)\). Thus a finite-template gap in Theorem 9 with fixed slack persists. If the original minimum degree exceeded \(n/q\) by \(\gamma n\) for fixed \(\gamma>0\), discard the \(o(n)\) vertices losing more than \(\gamma n/4\) out-arcs. The remaining induced cleaned graph still has a positive linear excess, by subtracting also the discarded order. For two directions discard the analogous incoming exceptions too. With fixed slack in the size, degree and missing-link bounds, the restricted partition satisfies (9) and the other hypotheses for large \(n\). Hence (10) forces a positive linear excess in some smaller cleaned part. In particular if the cleaned descendants have the stopping certificates above, the original sequence satisfies \(\delta^+\le n/q+o(n)\). This is an asymptotic transfer. A universal such transfer at fixed \(q\) would imply exact CH by amplification. Restricting the certificate to a class without amplification closure does not justify that last implication.

`reducedDigraph_qfree_of_few_cycles` supplies bounded equipartitions for fixed parameters \(0<2\epsilon<d_0\le1\) and a prescribed lower number of parts. The oriented reduction is \(QFree(q)\), and the full reduction is guaranteed so only for \(q\ge4\). A grouping of its clusters that exhibits (9) in the **original** densities and the required degree and size bounds gives (10). In particular, if the prescribed rectangles split into cluster pairs with a total exceptional area fraction \(\xi\) and every remaining pair there has density at least \(1-\zeta\), their missing fraction is at most \(\xi+\zeta\), sufficient when this is at most \(\eta^2/(32m^2)\). Thresholding at a low positive density does not supply these near-complete joins. A regularity-only proof would still have to detect such a grouping or handle its absence.

### 3.4 Doubling at multiple radii

[LayeredGirth](../../../../DATG/Core/LayeredGirth.lean) proves `exists_real_weighted_kStep_ball_doubling` with the root chosen **after** \(t\), by applying weighted second-neighborhood expansion to the oriented distance power. Write \(b_t(i)=w(B_t^+(i)\setminus\{i\})\). For an interval \(I(qd+1,d)\) at unit weights, \(b_t=td\) through radius \(q\). Thus every tested doubling can be tight simultaneously.

The proposed exchange of quantifiers is false even when there are only two radii. On \(C_5\), \(q=4\), use weights \((1,3,2,1,4)\) in cyclic order. The roots with \(2b_1\le b_2\) are exactly \(\{2,4\}\), and those with \(2b_2\le b_4\) are \(\{0,1,3\}\), by summing consecutive entries. This is smallest possible since two scales require \(q\ge4\) and fewer than five vertices then force a sink, which works at every radius. There is a precise surviving positive statement. On the oriented \(t\)-power, finite minimax applied to the row differences \(1_{B_{2t}\setminus B_t}-1_{B_t\setminus\{i\}}\) gives a single probability on roots working for every weight at that fixed scale. Its existence follows because for every column probability some row has nonnegative payoff. Different scales give different minimax games. The example rules out a common deterministic root, without ruling out all joint probabilistic couplings.

## 4. Stationary walks, short alternate routes and the remaining gap

### 4.1 The strongest cross-engine result

**Theorem 11.** Suppose \(QFree(q)\) and
\[
       A\circ A^l=0\qquad(2\le l\le q-1). \tag{11}
\]
Then (W) holds hereditarily. For \(q\ge3\) on a nontrivial strong graph with strictly positive weights, equality in (W) holds **exactly** for a directed \(C_{q+1}\) with constant weights. In particular this proves weighted CH on orientations of undirected girth greater than \(q\). At \(q=3\) the extra obstruction in (11) is just a transitive triangle. At larger \(q\) the orientation condition permits many short undirected cycles.

Here is a proof combining the positive stationary law from [SpectralPerron](../../../../DATG/Core/SpectralPerron.lean), an entropy inequality and the walk exclusions of LayeredGirth. It needs no minimality assumption in the strong case.

Restrict a putative strict failure to its positive support and then to a sink SCC there. Its loads are unchanged on the retained rows and its total can only decrease. A singleton cannot fail. Thus assume a strong graph, \(x_i>0\), \(W=\sum x_i\), \(s_i=x(O_i)>0,\ t_i=x(I_i)\). Use the Markov chain
\[
 P_{ij}=[i\to j]x_j/s_i,\qquad \pi^\top P=\pi^\top,\quad
 f_{ij}=\pi_iP_{ij},\quad z_i=\pi_i/(x_i s_i).
\]
For existence, take a convergent subsequence of the Cesàro means of the iterates of any probability on this finite simplex. The telescoping difference tends to zero, so the limit is stationary. Positivity propagates along arcs, hence every entry is positive.

**Two stationary inequalities.** For any positive \(g\) and any two random vertices \(U,V\) with equal marginals, \(\mathbb E[g(V)/g(U)]\ge1\), by \(r-1\ge\log r\) and cancellation of the logs. Equality forces equal values on every pair of positive probability. Apply this to \(s\) at times \(0,k\) and to \(z\) across an arc. The crucial identity is
\[
 \mathbb E_\pi[t_i/s_i]
 =\sum_{i\to j}f_{ij}\frac{z_j}{z_i}
 =\sum_{i\to j}x_i\frac{\pi_j}{s_j}\ge1. \tag{12}
\]
It supplies the incoming term even when no minimum indegree is given.

Along a walk \(v_0,\ldots,v_{q-2}\), the \(q-1\) open rows are pairwise disjoint. A common child of \(v_i,v_j\), \(i<j\), gives an alternate walk of length \(j-i+1\) parallel to the first arc to that child. These rows also miss \(\{v_0\}\cup I_{v_0}\), since hitting it would close a walk of length at most \(q\). Therefore
\[
 W\ge x_{v_0}+t_{v_0}+\sum_{k=0}^{q-2}s_{v_k}.
\]
Divide by \(s_{v_0}\) and take stationary expectations. By (12) and the other \(q-2\) ratio inequalities,
\[
                  \mathbb E_\pi\frac{W-x_i-q s_i}{s_i}\ge0. \tag{13}
\]
Some row satisfies (W). Both assumptions are hereditary. A shortcut plus its arc would give an undirected cycle of length at most \(q\), since under \(QFree(q)\) the short walk is simple. This proves the undirected-girth corollary.

**Rigidity.** If the minimum load is \(W\), every inequality above is tight. All rows have load \(W\), every walk covers everything, and for \(q\ge3\) the time-one ratio makes \(s\) constant by strong connectivity. So \(x\) is constant. Equality in (12) makes \(z\) constant, hence \(\pi\) uniform. Stationarity gives equal in- and outdegree \(r\) everywhere, and \(n=qr+1\). For any vertex \(v\) fix a walk of length \(q-3\) ending there. Vary the last step among its children. All the other disjoint sets in the coverage identity stay fixed, so all those children have identical open out-neighborhoods. Every class of vertices with identical rows has size at least \(r\) by taking a predecessor of a member. It has size at most \(r\) since all its members send to the same head of indegree \(r\). Thus \(r\mid n\), forcing \(r=1\). Conversely the uniform cycle gives equality. The singleton also has equality if allowed. □

A further closure follows directly. Replace the vertices of any hereditarily valid template by arbitrary hereditarily valid digraphs and allow **any subset** of the prescribed cross-arcs. For each induced support use only its nonempty fibres, with weights their total masses. A low template row and a low internal row in its fibre give a low global row. When the factors are \(QFree(q)\), projection of closed walks preserves that condition as well. Applying this to Theorems 6 and 11 gives exact examples with internal shortcuts, large treewidth and unequal fibre sizes.

### 4.2 Exact accounting when shortcuts exist

For an unrestricted \(QFree(q)\) walk of the same length put
\[
 U_*=\bigcup_{k=0}^{q-2}O_{v_k},\quad
 C_*=\sum_{k=0}^{q-2}s_{v_k}-x(U_*),\quad
 D_*=W-x_{v_0}-t_{v_0}-x(U_*).
\]
Both costs are nonnegative. The first counts repeated head mass with multiplicities and the second is uncovered mass. Put \(J_t=\mathbb E_\pi[t_i/s_i]-1\) and \(J_k'=\mathbb E[s_{v_k}/s_{v_0}]-1\) for \(1\le k\le q-2\). Direct subtraction yields
\[
 \mathbb E\frac{C_*-D_*}{s_{v_0}}=
 \mathbb E_\pi\frac{x_i+q s_i-W}{s_i}+J_t+\sum_k J_k'. \tag{14}
\]
All \(J\)'s are nonnegative, by (12). For a minimum failure with \(x=M^{-1}\mathbf1\), the first term is \((1-\sigma)\mathbb E_\pi[1/s_i]>0\). This is the exact price of the shortcut terms. Merely proving (14) or bounding its left side by the sum of the gaps on those very failures is no independent solution.

At \(q=3\), \(C_*=x(O_i\cap O_j)\) and \(D_*=x(R_i\setminus O_j)\) on \(i\to j\). Taking the difference with \(J_1'\) leaves the scalar
\[
 \mathcal S(x)=\sum_i\pi_i \frac{x(R_i)-s_i}{s_i}
              =\sum_i\pi_i\frac{W-x_i-3s_i}{s_i}-J_t. \tag{15}
\]
The sign on the left is chosen so that a nonnegative value proves (W). More precisely, \(\mathcal S=J_1'-\mathbb E[(C_*-D_*)/s_{v_0}]\). This specifies an explicit choice of averaging law for the \(2N+N^\top\) separator. Weighted SNC supplies a favorable vertex for every weight. It does not prescribe this average.

**Smallest counterexample to the unrestricted average.** Use rows \((\{1,2\},\{2,3\},\{3\},\{4\},\{0\})\) at weights \((2,1,1,2,2)\). This is saturated \(QFree(3)\), with \(\pi=(6,3,4,6,6)/25\) by direct multiplication. Formula (15) gives \(-1/25\). The graph satisfies (W) at these weights, and its solution of \(Mx=1\) is \((11,20,-10,17,8)/41\). Every nontrivial strong \(QFree(3)\) graph of order at most four is \(C_4\), since a chord gives a short return. Its score is nonnegative by the consecutive-weight ratio inequality. Thus the counterexample has minimum order on the domain of positive strong stationary chains. The smaller obstruction to pointwise disjointness alone is just a three-vertex transitive triangle.

### 4.3 What the engine scan changes

| Engines considered | Mathematical interface or limitation |
|---|---|
| DPCG, SignedSupport, SchurMonotonicity, DiscreteConvexity | Probability duals, the bordered pivot and the finite two-price polygon are enough here. No exchange axiom for the full support objective was established. |
| DirectedConnectivity, CutFlow, TotalUnimodularity, LucchesiYounger, MatroidIntersection, BlossomMatching | SCCs, two-port demands and local connectivity have precise uses. A terminal column with coefficient \(q\) already prevents raw TU. No dicut, matroid or matching representation of the remaining layered demand has been proved. |
| LayeredGirth, GaloisResidual, AdditiveStructure, MeasuredStability, RegularityStability | Use fixed-scale powers, the real-weight SNC row, cyclic gap growth, core extraction and relative excess descent. The thresholds for reduced digraphs and near-complete links are different. |
| SpectralPerron, EntropicLLL, SpectralGap, TracialSOS and TracialSOSSextic, FlagSOS, CombinatorialNullstellensatz | Perron stationarity and the elementary entropy inequality give (12). The modular calculation tracks shortest walks. It supplies neither a universal real sign nor a nonvanishing coefficient for an unrelated polynomial. Gap and trace tests or finite flags alone do not establish the missing correlation. |
| DirectedTreewidth, PlanarDuality, CyclePacking, Coverage, HoleRotation, Bridges | Suppression plus the degree pairing excludes partial 2-trees. The stationary proof uses distinct heads on a path. A general planar orientation need not suppress to a graph of low degree. The bridge equivalences permit the same adjacency conventions, without creating a path-cover or coloring bound for CH. |

### Ranked post-Wave-F plan

1. **Formalize the stationary ratio identity and Theorem 11.** The essential lemma is the equality of the two finite arc sums in (12). A stationary coupling on length-\(q-2\) walks can be constructed inductively. This gives a broad all-\(q\) theorem, its equality case and the exact deficit identity.
2. **Formalize (4)–(6), arbitrary two-sum CH(3) gluing and suppression.** The first two use the existing two-cut duality and transpose antichains. The partial 2-tree proof needs a finite degree-two-chain suppression lemma. The strongest unconditional conclusions are hereditary, so they compose.
3. **Formalize the scalar border and the regular splitting endpoint.** These are direct block products with a useful singular case, and specify precisely what extra data survives elimination of tight blocks.
4. **Formalize (7), the sink case, (8) and (10).** The former removes the discrepancy hypothesis for an identifiable mixed class. The latter uses the existing partition extraction but keeps a quantitative excess in one descendant. The finite obstructions should accompany these statements as scope tests.

**Single remaining gap and next falsifiable strike.** At \(q=3\) the unsolved issue is to control common out-neighbor mass against uncovered mass on the simultaneous positive load laws. The sharp next test I would run is the following stronger conjecture. On a saturated bilateral antichain with \(QFree(3)\), \(M^{-1}\mathbf1>0\) and \(M^{-\top}\mathbf1>0\), does **at least one** of \(\mathcal S_D(M^{-1}\mathbf1)\) and \(\mathcal S_{D^{\rm op}}(M^{-\top}\mathbf1)\) have nonnegative sign? Both directions have the same total \(\sigma\), so (15) would force \(\sigma\ge1\) and exclude a saturated order-minimum failure. The conjecture deliberately does **not** assume \(B\ge0\) or \(\sigma<1\). A refutation may therefore live on a valid CH instance. Search asymmetric positive two-law examples with nonconstant stationary densities, keeping the exact \(J_t\) in both directions. The five-vertex example disproves the version without the support and load hypotheses. In the seeded search below, 233 eligible completions passed in both directions, including 21 with differing scores. These are finite tests only. For larger \(q\), (14) states exactly the additional multi-step correlation needed in this approach.

## 5. Exact computational ledger

The [standalone verifier](verify_astra119.py) regenerates the graphs. It does not read any saved output or import a previous study. It uses integer fraction-free elimination with a full product check on every nonsingular solve, exact rational simplex with matching feasible primal and dual values, finite set operations, rational stationary flows and deterministic random seeds. Tests are evidence for implementations, counterexamples and intermediate identities. The general results rest on the proofs and the explicitly imported library theorems.

| Replay | Exact scope and outcome |
|---|---|
| Signed inverses | The nine-vertex bit rows are \(18,4,8,144,32,64,130,256,1\). The 12-vertex jumps are \(1,3,7\). Remaining jump sets are cyclic multiplicative subgroups generated by \(7,52,8,6\) at orders \(29,63,79,139\). All six pass the stated sign, girth and antichain checks. |
| Compression | Six named and 24 irregular saturated graphs, plus cycle controls. The structured test calls split into 194 nonsingular pivots, 94 singular pivots with full inverse, and 49 singular-full cases. Sets may coincide. Seven additional three-terminal compressions, independent-set formulas, path/cycle determinants, nested quotients and splitting endpoints were checked. |
| Connectivity | 2,592 price instances compared with simplex, giving 2,116 passing budgets and 476 escapes. Separate incidence tests reached the serial branch 108 times. All 243 oriented four-vertex cut patterns checked the girth formula, including 6 crossing cases. There were 630 path optima, 56 serial constructions, the fixed-terminal family through \(q=10\), and feedback-vertex layer checks. |
| Small graph controls | All suborientations of \(K_5\) and of two labelled six-vertex 2-trees, plus full orientations off the separator in a six-vertex two-sum with all three terminal-edge choices. After sink and girth filters the LP counts were 774 and 24 at order 5 for \(q=3,4\), and 350, 18 and 2 at order 6 for \(q=3,4,5\). Counts are test instances, with possible repetitions. |
| Stability and scales | Direct solves and row sums for \(G_9,G_{10}\), the split-core family through \(d=8\), 192 minimum-size interval profiles, 90 cut and excess tests, integer fibre and deficit controls, all smaller orders for the incompatible-root example, and interval doubling tests through \(q=12\). |
| Stationarity | 440 graph-law checks, 157 satisfying (11), including the six named cases using rotation for the five circulants. The five-vertex refutation has exact score \(-1/25\). Twelve nonuniform tight substitutions have score zero. |
| Falsifiable conjecture | Seed 119, 250 attempted completions for each of 2–4 orbits of common size 3–11. Add translation orbits of arcs greedily, rejecting digons and triangles. Retain saturated bilateral antichains with a shortcut and distinct strictly positive exact laws. The 233 retained trials, including repeats, have 21 differing forward/reverse scores and minimum individual score \(41/211\). No universal inference follows. |

Reproduction command, run from the supplied workspace with bytecode disabled and warnings fatal.

```sh
python3 -u -B -W error /mnt/c/Users/briel/code/datg/tools/audit_zero_float.py /mnt/c/Users/briel/code/datg/studies/targets/ch/astra119_wave_f_ch_strike/verify_astra119.py
```

**PASS.** 17,836 AST nodes, zero floating or complex literals, zero raw division operators, standard library only. Runtime and audit exited 0 with zero warnings and zero `__pycache__` directories. Only `report.md` and `verify_astra119.py` are in the study folder.

