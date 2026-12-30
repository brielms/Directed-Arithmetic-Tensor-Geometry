# Directed Arithmetic Tensor Geometry • Astra 131

## What survives the cross-engine tests

The main packing result is $5\nu^*\le8\nu$ for selected triangles of $K_4$-free graphs and selected cyclic triangles of oriented graphs. Here $\nu^*$ is the fractional packing optimum and $\nu$ the integral one. It comes from a second application of local exchanges to the rows exposed by the first. Both Lovász theta and Schrijver theta on the triangle conflict graph inherit this bound. They separate sharply from one another on graphs with a private edge in each triangle, while on a full Paley tournament both attain the fractional packing optimum strictly above the integral optimum.

The entries tagged **[New Result]** are theorems derived here beyond the supplied repository baselines. The label makes no assertion of publication priority. **[Advancement]** includes transfers, stronger consequences and alternative proofs. **[Obstruction]** identifies a specific implication or approach that fails. All proofs below are paper proofs, some with exhaustive finite steps reproduced by [the exact verifier](verify_astra131.py). No new Lean theorem is claimed.

| Status | Scope | Conclusion |
|---|---|---|
| [New Result] F1–F4 | Triangle-free oriented digraphs, real nonnegative vertex weights | $15\beta_w\le11\gamma_w$. If each missing pair is a diagonal of at most one directed square, both $2\beta_w\le\gamma_w$ and weighted CH(3) hold. Positive exact loads of total one are rigid. Both inequalities extend by substitution and arc deletion. |
| [Advancement] F3–F4 | Directed girth at least five, and a diagnostic at girth four | The weighted half-bound already holds at girth five. We give a direct $(3-\sqrt5)/2$ bound. A CH(3) counterexample of minimum outdegree $r$ needs one diagonal in at least $3r$ squares. |
| [Obstruction] F5 | Stationary sign test | The half-bound substituted into the feedback identity can leave a negative lower bound for $U_2$ even when $U_2=0$. |
| [New Result] T1 | Every selected family in every $K_4$-free graph or every oriented graph | $20Y+Z\le32\nu$ for any fractional packing of mass $Y$ and the specified triple-contact mass $Z$. Thus $\vartheta'\le\vartheta\le\nu^*\le8\nu/5$. |
| [Advancement] T1 | Undirected $K_4$-free with an optimum fractional cover positive on used edges | $5\tau\le12\nu$, including all edge-transitive hosts and the strict below-half case. |
| [New Result] Private columns | Equivalently, claw-free conflicts. Arbitrary nonnegative row rewards | Sharp $\vartheta/\nu=9/8$ in the undirected class and $\sqrt5/2$ in the oriented class. Sharp $\vartheta'/\nu=\sqrt5/2$ in both, with a distribution over packings. |
| [Obstruction] SDP and LP | Full $QR_{11}$, plus exact algebraic and integer certificates | $17<\vartheta'=\vartheta=\nu^*=55/3$, $\tau=20$. Neither SDP uniformly shrinks the additive LP gap. The abstract ten-row example separates the SDPs but has no simple host. |
| [Obstruction] T2 | Private columns, even for full families | For either SDP the sharp cover-to-SDP supremum is $2$ undirected and $3/2$ oriented. The undirected lower bound therefore applies globally. |
| [New Result] B1 | All $k$, digons allowed | BT holds for partial $9$-trees, $K_9$-minor-free shadows, maximum average degree below $14$, Euler genus at most $21$, or order at most $2k+6$. For $k=4$ a single digon suffices at degree seven. |
| [New Result] B2–B3 | Arbitrarily high directed girth, even strong bipartite orientations | The forcing thresholds agree with the unrestricted ones. Six cannot force four cycles, and five is exact for three. The construction preserves the integral, fractional and both SDP packing numbers. |
| [New Result] B4 | Every minimum outdegree floor $d\ge2$ | A positive degree-dependent interval above the sharp fractional floor is empty. At equality the dual is uniquely binary, any matching of the roots can be routed simultaneously along disjoint initial paths, and $p=\lfloor(d+1)/2\rfloor$. |

**Limits.** This study leaves unrestricted CH(3), the unrestricted $U_2$ sign, the general weighted CSS half-bound and sufficiency of seven for four cycles unresolved. It gives no smaller large-$k$ cutoff than the one proved by [Ai and Yi](https://arxiv.org/abs/2612.36586). It does not prove either requested unrestricted integral Tuza improvement, nor an oriented cover-to-SDP upper bound below $42/25$. No small-order search is used to infer any of these statements.

**Inputs.** The repository baselines are the statements of the named Core and Target files, the exchange notation of [Astra 128, §2](../../targets/tuza/astra128_global_oriented_tuza_below_two/report.md), and [Carbon 9, §§1.2 and 2](../../targets/tuza/carbon9_global_k4free_and_oriented_tuza_strike/report.md). The self-contained arguments below use standard finite-dimensional LP duality, Gram factorization, the matching and path min–max theorems, and the indicated established graph theorems. Specific external dependencies are identified at their uses. In particular the $K_9$ consequence uses an external extremal theorem. None of the new inequalities relies on the correctness of Carbon's global integral bound.

## Front 1. Two directed paths across a missing pair

In this section $A_{ij}=1$ for an arc $i\to j$ and zero otherwise. All digraphs here are finite, loopless and oriented with no directed triangles, i.e. `QFree D 3`. A **square** is a directed four-cycle up to rotation. Its two diagonals must be missing pairs, since either chord direction makes a directed triangle. Write $O_i,I_i,R_i$ for the open out-, in- and non-neighbourhoods, excluding $i$. Write $w(S)=\sum_{i\in S}w_i$, $w_{ij}=w_iw_j$ for nonnegative real weights, $\gamma_w$ for the sum of $w_{ij}$ over unordered missing pairs and $\beta_w$ for the minimum backward arc weight in a linear order. This equals minimum feedback deletion weight by topologically sorting after deletion and by deleting the backward arcs of any order. Zero-weight vertices can be removed and reinserted freely for this optimization.

### F1. [New Result] A shared sufficient condition for the two sharp bounds

Suppose **each missing pair is a diagonal of at most one square**. Equivalently, for $i,j$ nonadjacent,
$$
 |O_i\cap I_j|\,|O_j\cap I_i|\le1 .
$$
Then simultaneously
$$
 2\beta_w\le\gamma_w,\qquad
 \exists i\in\operatorname{supp}w:\quad w_i+3w(O_i)\le w(V)\quad (w(V)>0).
$$
In particular $3\delta^++1\le |V|$ for nonempty inputs. For $x>0$ on a nonempty graph satisfying $(I+3A)x=\mathbf1$, equality $\sum x_i=1$ occurs only at a singleton or the uniform directed four-cycle. Both sharp bounds are attained on the unit-weight directed four-cycle.

The hypothesis permits arbitrarily many squares, transitive triangles and nonuniform loads. The directed graph with jumps $1,2$ modulo ten and one extra arc $0\to4$ has this property and a transitive triangle $0,1,2$. Its positive exact load, multiplied by $98092$, is
$$
(14221,13909,5647,22414,8401,16825,13072,14017,14323,13702),
$$
of numerator sum $136531$. It is strong by the unit jumps. It has no nontrivial proper module. The verifier checks every subset of sizes two through nine for an outside vertex distinguishing two members by directed adjacency. This gives a nonregular example outside a decomposition into proper substitution blocks.

### F2. [New Result] The symmetric square inequality

Work with positive weights. For each **ordered** missing pair $p=(i,j)$ put
$$
 k_p=w(O_i\cap I_j),\quad l_p=w(O_j\cap I_i),\quad
 a_p=(k_p+l_p)/2,\quad d_p=(k_p-l_p)/(k_p+l_p),\quad
 \rho_p=1-d_p^2,
$$
taking $d_p=0$ when $a_p=0$. Thus $d_{ji}=-d_{ij}$. Use $w_p=w_{ij}$. Write $p\sim q$ if $p,q$ are opposite diagonals of the same directed square, allowing both orders of both pairs. Then $\sum_{q\sim p}w_q=2k_pl_p$. For $p\sim q$, the two sets of intermediates of $q$ are disjoint and their union is contained in $R_i\cup R_j$. Indeed each intermediate on one side is nonadjacent to every intermediate on the other, as either connecting arc makes a directed triangle. The vertices $i,j$ are themselves on opposite sides. Consequently
$$
 S:=\sum_p w_p\rho_p a_p
 \le \sum_p w_p\rho_p U_p,\qquad U_{ij}=w(R_i\cup R_j)/2. \tag{F2}
$$
More generally any nonnegative $U_p$ dominating every $a_q$ for $q\sim p$ works. To prove it, sum over ordered incidences. Both $a_p,a_q$ are positive there. By symmetry
$$
 S=\tfrac12\sum_{p\sim q}\frac{w_pw_q}{a_p}
 \le\tfrac12\sum_{p\sim q}w_pw_q\frac{a_q}{a_p^2}
 \le\sum_{p:a_p>0} w_p\rho_p U_p .
$$
The first difference, after averaging the two directions, has numerator $(a_p-a_q)^2(a_p+a_q)$ over $a_p^2a_q^2$, apart from the common factors. The second uses $k_pl_p=\rho_p a_p^2$. Under F1 every such $q$ has exactly the two intermediates $i,j$, so $U_p=(w_i+w_j)/2$ suffices. In particular $S\le D_0:=\sum_i w_i^2w(R_i)$ there. This replacement of a union by two individual weights is the key to the half-bound.

### F3. [Advancement] One recursive ordering proof, with and without squares

Here $QFree(q)$ means no directed cycle of length at most $q$. The following three bounds hold.
$$
\begin{array}{c|c}
\text{hypothesis}&\beta_w/\gamma_w\text{ at most when }\gamma_w>0\\ \hline
\text{none beyond QFree(3)}&11/15\\
\text{F1}&1/2\\
\text{QFree(4), hence also QFree(5)}&(3-\sqrt5)/2
\end{array}
$$
The last line is classical in substance. See [Liang–Xu on higher girth](https://www.sciencedirect.com/science/article/pii/S0020019013000379) and the [specific four- and five-free results of Liang–Xu](https://doi.org/10.1007/s10114-012-1538-5). Product weights also transfer from any unweighted bound on a class closed under transitive cloning. For integer weights replace each vertex by that many transitively ordered clones with identical external arcs. A block order gives one inequality and sampling a uniform representative in every nonempty block of an optimal order gives the reverse in expectation. No internal missing pairs appear. Projection preserves the girth condition. Scaling and continuity of the minimum of finitely many polynomials give the real case. For general directed girth at least four, [Peng–Wu's December 2026 preprint](https://zenodo.org/records/25034156) reports $(2+\sqrt{22})/9$ with product weights and uses coupled pivot placements. The argument here needs no external numerical bound. Its separate contribution is the symmetric harmonic sum F2 and the simultaneous class F1. The comparison $11/15<(2+\sqrt{22})/9$ follows by squaring $23/5<\sqrt{22}$.

**Pivot calculation.** Choose a multiplier $\lambda>1$ and write $b_p=(1-1/\lambda)d_p$. At pivot $v$, put all of $I_v$ left, all of $O_v$ right and $v$ between the two sides. Send $u\in R_v$ right with probability $(1+b_{vu})/2$. With probability $\eta$ use independent coins and otherwise use one common uniform threshold. For a common uniform threshold in $[0,1]$, send each vertex right exactly when the threshold is below its specified probability. Only a finite distribution is needed, since one can split the interval at those probabilities. The margin is the missing weight outside the two induced sides minus $\lambda$ times the backward weight outside those sides. Sum expected margins over pivots with multipliers $w_v$.

* Missing pairs incident with the pivot contribute $D_0$. Arcs incident with it are forward.
* Missing pairs between $I_v$ and $O_v$ contribute $\sum_p w_p a_p$ by counting induced directed two-paths at their middle. No arc goes from $O_v$ to $I_v$. At pivot $i$ the expected backward contribution between $j\in R_i$ and $O_i\cup I_i$, before multiplication by $\lambda$ and including the pivot weight, is $w_p[k_p(1-b_p)+l_p(1+b_p)]/2$. Thus these two terms together give exactly $-(\lambda-1)S$.
* For a triple with just one arc $x\to y$ and third vertex $v$, write $s=b_{vx}, t=b_{vy}$. Remove its weight $w_vw_xw_y$. Pivoting at $x$ and $y$ contributes missing weight $1+(s-t)/2$ in total by antisymmetry. At $v$ the arc goes backward with probability $(1-\eta)(s-t)_+/2+\eta(1+s)(1-t)/4$. For $1<\lambda\le2$ the net contribution is at least $(g(|s|)+g(|t|))/2$, where
$$
 g(z)=1-z-\lambda\eta(1-z)^2/4 .
$$
Indeed expand the net contribution as $1-\lambda\eta/4+(2-\lambda)(s-t)/4-\lambda(1-\eta)|s-t|/4+\lambda\eta st/4$. Use $|s-t|\le |s|+|t|$ and $2st\ge-s^2-t^2$.
* On an independent triple, at pivot $v$ the probability of separating $x,y$ is at least $\eta(1-st)/2\ge\eta(\rho_{vx}+\rho_{vy})/4$ by $2st\le s^2+t^2$ and $b_p^2\le d_p^2$. The other triples have either two arcs with common head or common tail, or a transitive tournament. They give zero, as a missing pair then lies on one side and no forced crossing arc is backward.

For F1 take $\lambda=2,\eta=0$. Both triple contributions are nonnegative and $D_0\ge S$. For no squares, $S=0$. Take $\lambda=(3+\sqrt5)/2,\eta=0$. Directly the one-arc triple has net contribution at least $1-(\lambda-1)(1-1/\lambda)=0$, using $(\lambda-1)^2=\lambda$. This step does not use the estimate restricted to $\lambda\le2$.

In general take $\lambda=15/11$, $\eta=8/11=2(\lambda-1)$. For $u=|d_p|$ we have
$$
 g(4u/15)-\eta(1-u^2)=\frac{1288u^2-244u+45}{1815}>0
$$
by the negative discriminant. To see the accounting explicitly, expand $\sum_p w_p\rho_p U_p$ in F2. The two endpoints contribute at most $D_0$. A one-arc triple as above contributes $\rho_{vx}+\rho_{vy}$ times its weight, counting each missing pair in both orders with coefficient $1/2$. An independent triple contributes half the sum of $\rho$ over its six ordered pairs. Multiplying by $\lambda-1$, the first amount is covered by $D_0$, the second by the one-arc estimate and the third by the independent estimate. Thus the total expected margin is nonnegative in every case.

There exists a pivot and a placement of nonnegative margin. Recurse on the two smaller induced sides. All three hypotheses are hereditary, and adding the two internal inequalities to the margin gives $\lambda\beta_w\le\gamma_w$. Empty sets and singletons have zero cost. This proves the ordering assertions.

### F4. [New Result] The load argument for F1

Let $x>0$, $(I+3A)x=\mathbf1$, $\sigma=\sum x_i$, $s_i=x(O_i)=(1-x_i)/3$, $t_i=x(I_i)$ and $P_j=\sum_i x_i^j$. Use the F2 path masses at weights $x$. If a sink exists its weight is one, giving the required floor and singleton rigidity immediately. Otherwise all $s_i>0$. Put $G=\sum_{\{i,j\}\text{ missing}}x_ix_j(k_{ij}+l_{ij})$. Count the paths by initial vertex. Subtract the shortcuts within $O_i$, bounding their weight by all unordered pairs there. This gives
$$
\begin{aligned}
G&\ge\sum_i x_i\left[\sum_{j\in O_i}x_js_j-\tfrac12\left(s_i^2-\sum_{j\in O_i}x_j^2\right)\right]\\
 &= (\sigma-P_3)/18+\sum_i x_i^2t_i/6.
\end{aligned}
$$
Since the total arc weight is $(\sigma-P_2)/3$, we have $\gamma_x=(3\sigma^2-2\sigma-P_2)/6$. Consequently
$$
 G-\gamma_x/3\ \ge\ \sigma(1-\sigma)/6+\sum_{i\to j}x_ix_j(x_i+x_j)/6 .\tag{F4}
$$

For an upper bound, every missing pair with only one direction of two-paths, or none, contributes at most zero to $G-\gamma_x/3$ since $s_i<1/3$. The remaining pairs are exactly the diagonals of squares, counted without repetition by F1. For a square with cyclic weights $a,b,c,d$ its contribution is
$$
 ac(b+d-1/3)+bd(a+c-1/3)
 \ \le\ \sum_{\rm cyc}\frac{abc(a+b)}{2(1-b)} .\tag{F5}
$$
We prove F5 below. Charge the displayed cyclic term to the arc of weights $a,b$. It equals $ab(a+b)/6$ times $c/s_b$, where $s_b=(1-b)/3$ denotes the out-mass at the second vertex. For a fixed arc, the third vertices of the squares containing that arc are distinct, since a repeated third vertex would repeat the first diagonal. Their masses sum to at most $s_b$. Hence the total square contribution is at most the arc sum in F4. This proves $\sigma\ge1$. Equality requires every arc's budget to be exhausted, so there is a square, and equality in F5 forces all four masses $1/4$. They use the entire unit mass.

**Exact proof of F5.** For consecutive entries $a,b$ we have $a+3b\le1$ by the load equations. For $0\le b<1$,
$$
 \frac1{1-b}-\frac{8(1+2b)}9=\frac{(1-4b)^2}{9(1-b)} .
$$
After using this lower bound on the right of F5 and multiplying the difference by 18, it suffices to prove the homogeneous quintic at $W=1$ is nonnegative,
$$
 P=\sum_{\rm cyc}\big[3acW^3-18abcW^2+8abc(a+b)(W+2b)\big].
$$
The tangent is strict in a positive square unless every mass is $1/4$.

Here is a bounded integer coefficient proof with the complete enumeration rule. Subtract $4\min(a,b,c,d)$ times the uniform point $(1,1,1,1)/4$ and divide by the remaining convex weight, unless it is zero. This preserves the four inequalities, since the uniform point saturates them. Rotate to put a zero first. The remaining coordinates are $b=u/3,c=v(1-b)/3,d=z(1-c)/3$ for $u,v,z\in[0,1]$. This map is affine separately in each parameter, so interpolation puts the point in the convex hull of its eight Boolean corners. Include the uniform point as a ninth corner.

Scale every corner by $108$ and append $W=108$. Substitute the five linear forms given by these nine columns with nonnegative coefficients $y_0,\ldots,y_8$ into $P$. For each of the twelve products with multiplier $3,-18,8$, start a table with that multiplier at the empty tuple. For each of its five linear factors with coefficients $L_i$, replace each entry $(T,h)$ by contributions $hL_i$ at $\operatorname{sort}(T\mathbin{+\!+}[i])$ for all nine indices, adding coincident terms. Add the twelve tables. Out of $\binom{13}5=1287$ entries, 1169 are positive, 118 are zero, and their sum is $82478468298240$. The verifier recomputes every coefficient. This proves F5 by homogeneity, including all boundary points.

**From exact loads to arbitrary weights.** If some nonempty induced support failed, take one of minimum order. Rescale the violating weights so $Mx\ge\mathbf1$ with $M=I+3A$ and total below one. Minimize the total subject to this constraint and $x\ge0$, taking an extreme optimum. Such a point exists by restricting to total at most the original feasible total and then taking an extreme point of the compact minimizing face. A zero coordinate would give the same strict failure on a smaller positive support. Thus the point is positive. All rows must bind, since otherwise the active rows have a nonzero common null direction and small perturbations in both signs contradict extremality in the original feasible set. This contradicts the exact floor. This argument also explains why the hypothesis must survive restriction.

**Closure and an unweighted diagnostic.** Both inequalities persist under substitution of graphs satisfying them into a template also satisfying them. Order the blocks with their total weights and then order each internally for CSS. For weighted CH use a low template row of positive block mass and then a low internal row there. Both proofs allow deleting arbitrary arcs afterward. The equality classification was proved only on the original class. In the unweighted direction there is also a separate test. Trim an input of minimum outdegree $r>0$ to exactly $r$ arcs per row. If $n\le3r$, the count of induced directed two-paths is at least $nr(r+1)/2$ by the shortcut count. There are at most $n(r-1)/2$ missing pairs. Since $(r-1)(r+2)<r(r+1)$, some pair has at least $r+3$ intermediates in total. Each direction has at most $r$, forcing product at least $3r$ by $(r-k)(r-l)\ge0$. Such a pair remains missing in the original because it has paths in both directions. Thus any unweighted counterexample requires a diagonal in at least $3r$ squares.

### F5. [Obstruction] What the stationary bridge loses

For a positive exact load on a nonempty graph let $m$ be a stationary probability of $(I+3A)\operatorname{diag}(x)$, $h_i=m_i/x_i$, and $C=m^\top(I+3A)m$. Let $U_2=\sum_i x_i h_i^2[x(R_i)-x(O_i)]$. Write $F$ for forward mass in a minimum-backward order with weights $m$. The #27 and #54 identities give
$$
 C-1=F+\beta_m-2\gamma_m,\qquad
 U_2=1-C+\sum_{\{i,j\}\text{ missing}}x_ix_j(h_i-h_j)^2.
$$
Indeed $1=\sum_i m_i^2+2(F+\beta_m)+2\gamma_m$. Stationarity gives $h_j(1-x_j)=3\sum_{i\to j}m_i$, so $\sum_i x_i h_i^2x(O_i)=\sum_{i\to j}m_i m_j$. Expand the missing-pair squares to obtain the second identity. In the other direction the reset identity reads $U_2=C(\sigma-1)-\sum_{i\to j}x_ix_j(h_i-h_j)^2$. It follows by expansion using the same two row and column equations. In particular a nonnegative score would imply the load floor.

Thus F3 gives the universal coefficient $19/15$ in the lower bound $U_2\ge (19/15)\gamma_m-F+\sum x_ix_j(h_i-h_j)^2$ over missing pairs, and F1 gives $3/2$ there. A valid half-bound alone need not make that lower bound nonnegative. On the directed interval with jumps $1,2$ modulo seven, $x=m=\mathbf1/7$ and $U_2=0$. In units of $1/49$, $\gamma=7$, $\beta=3$, and $F=11>3\gamma/2$. The cyclic order attains three backward arcs, and the last two vertices of any order contribute at least two and one respectively. The verifier also minimizes by subset recurrence, deleting the last vertex and charging its arcs to the remaining set. The example obstructs the inference from the relaxed inequality alone. It does not refute the sign conjecture. Neither unrestricted weighted CH nor unrestricted CSS at one half follows here.

**A second test using the nonedge graph.** Let $N$ have precisely the missing pairs as edges, $t=\vartheta(N)$, and let $V_0$ denote the missing-pair square sum above. For every such stationary law,
$$
 U_2\ge V_0-\sum_i m_i^2+\frac{3-t}{2t}.
$$
Indeed the arc mass is at most $(1-1/t)/2$. To see this, whenever two positive masses are on a missing pair move their sum to the endpoint of greater total adjacent mass. The arc mass does not decrease, because the objective is affine in this split. Iterate to a clique of the underlying graph of size $s\le\alpha(N)\le t$. Its arc mass is at most $(1-1/s)/2$ by Cauchy–Schwarz. Substitute in $C=\sum m_i^2+3\sum_{i\to j}m_i m_j$. This gives a separate sufficient condition for the sign and is exact on the uniform directed square. Its nonedge graph is two disjoint edges, hence $t=2$ by the sandwich. On the seven-vertex example $t\ge3$ by the transitive triple, $V_0=0$, and $\sum m_i^2=1/7$, so even the maximum of these two lower bounds with the CSS half coefficient stays strictly negative.

## Front 2. Two rounds of exchanges in triangle packings

Let $F$ be any selected family of triangles of a simple $K_4$-free graph, or of cyclic triangles of a loopless oriented graph. A row is a triangle viewed as a set of three columns, its edges or arcs. Adjacency in the conflict graph means sharing a column. Write $\nu,\tau$ for the largest number of disjoint rows and the smallest number of columns covering them. A fractional packing $y\ge0$ has load at most one on each column, and a fractional cover has nonnegative entries summing to at least one on each row. Their common optimum is $\nu^*=\tau^*$ by finite LP duality. For the two SDPs $p=\vartheta,\vartheta'$ on conflicts use the trace-one formulation below, with value zero for the empty family. We have $\nu\le\vartheta'\le\vartheta\le\nu^*$. Indeed an independent set gives its normalized indicator outer product. A column induces a clique. In the projection argument below the squared projection lengths sum to at most one on every clique by orthogonality and their total dominates the primal objective, giving the asserted fractional upper bound.

### T1. [New Result] A hereditary fractional bound for both hosts

For **every** feasible $y$ of total mass $Y$, choose a maximum packing $M$ by the rule below, and let $Z$ be the mass of outside rows meeting three members of $M$. Then
$$
\boxed{20Y+Z\le32\nu},\qquad
\nu\le\vartheta'\le\vartheta\le\nu^*\le\tfrac85\nu .
$$
This improves the repository's $5/3$ even before applying the SDP. The proof uses the actual triangle realizations. In particular it assumes neither a bound on column multiplicities nor closure under adding other host triangles.

#### Local facts and finite proof of the path cases

Two distinct rows meet in at most one column. Three pairwise intersecting rows have a common column. Indeed, otherwise the three shared edges are pairwise incident, hence form a triangle or a star. In the triangle case they determine the same row. A star would require a $K_4$ or three arcs pairwise composable at their common endpoint. We use two consequences repeatedly. Rows meeting a given row at distinct columns are disjoint. A row missing the common column of a group can meet at most one member.

Call the members of $M$ packed centers. Here and below a string such as $I,R,J,T,K,S,L$ describes a path in the conflict graph, with **only consecutive intersections**. A page on a packed row meets it on a specified column, called its anchor, and avoids the other packed rows. Whenever pages are considered at an end of a path, the anchor differs from the path intersection there. Pages at one end are distinct and use the same anchor. Use the following facts.

1. For $J,T,K$, a page on $J$ and one on $K$ that meet each other complete a pentagon. In the undirected case both their anchors contain the common endpoint of $J\cap T$ and $K\cap T$ (regarded as edges). In the directed case there is at most one completing ordered pair of pages. In both cases the two outer intersection columns on $J,K$ used to continue this path into a pentagon are uniquely determined. Thus in a path $A,J,T,K,B$ one cannot have both a page on $A$ meeting $K$ and a page on $B$ meeting $J$. Those two pentagons would force the intersection of $J$ with $A$ to be the intersection of $J$ with the page on $B$, contrary to that page avoiding packed $A$.
2. On $I,R,J,T,K,S$, with $I,J,K$ packed, at most one page on $I$ meets $T$ or $S$ in total. No page on $I$ meets $R$.
3. On the seven-row path above with $I,J,K,L$ packed, suppose $I,L$ each have at least two pages. We want two disjoint pages, one on each end, avoiding $R,T,S$. If this fails, it is undirected. Label the middle $T=012$, $J=013$, $K=124$. Then $R=035$, $S=245$, and, with $p,q$ lost pages and $w,z$ surviving pages on the respective sides, the only possibilities up to relabelling are
$$
\begin{array}{cc|cc|cc}
 I& L&p&w&q&z\\\hline
356&457&256&568&057&578\\
056&257&456&568&357&578
\end{array}
$$
In particular the apex of $R$ outside $J$ equals the apex of $S$ outside $K$, and the two vertices of $R\cap J$ are both outside $S$. The analogous statement holds with the ends interchanged.

Here is the finite proof, with all loops specified so the census can also be reproduced separately from `check_exchanges`. At each step continue a specified column by trying every old vertex outside that column and **one** new vertex. An arc has a unique cyclic continuation on that triple. Reject an antiparallel pair in the oriented union or a four-clique in the undirected union. This inductively exhausts all possibilities up to renaming, since the union of the selected rows itself suffices as host. Take $T=012$, $J=013$, $K=124$ in cyclic order for the directed test. Relabelling, and global arc reversal if needed, normalize these contacts. The apices 3 and 4 must be different by the host exclusions.

* For fact 1 try either unused column of $J$ and either of $K$, extend in order, require the two pages disjoint from $T$ and from the opposite center and intersecting each other. There is one completion in either test up to renaming the new apex. In the undirected case the shared edge joins 1 to a new vertex. In particular the two specified columns are unique even if many different new vertices are available. The directed completion uses no new vertex, so there is at most one actual pair in that case.
* For fact 2 first extend $J,K$ respectively to $R,S$ on their unused columns, then $R$ to $I$, requiring exactly the path intersections. This leaves 17 undirected and 41 directed paths. For each anchor of $I$ other than its intersection with $R$, list continuations other than $I$ meeting the packed union exactly at that anchor and touching $T$ or $S$. Such a page has no new vertex, since the touching column is different from its anchor. No two different listed pages coexist in a legal union.
* For fact 3 also extend $S$ to $L$, giving 61 undirected and 180 directed paths. For each pair of admissible anchors form both page lists with the four packed rows. By fact 2 on both ends at most one page per end is lost. If either side retains two, a surviving page on the other side misses at least one. Hence failure requires exactly one lost and one surviving page per side, with the survivors intersecting. Enumerate these four pages and check the whole union. Lost pages use old vertices. If a survivor uses a fresh vertex, the other must share it, because their intersection is on neither packed anchor. One common fresh label therefore suffices. This yields the two rows of the table and zero directed cases. The table explains why choosing an arbitrary fixed pair of replacements without the next exchange is insufficient.

#### The first set of replacements

Put $n=\nu$. Among maximum packings choose one whose list of $y$-weights, sorted in **decreasing** order, is lexicographically largest. Each outside row has between one and three contacts, the members of $M$ it meets. A private competitor of $I\in M$ is an outside row with sole contact $I$. All such competitors share an anchor in $I$, since two on different columns replace $I$ and increase the packing. Each has weight at most $y_I$ by a single exchange. Call a center heavy if it has at least two competitors, write $H$ for their set, $f=|H|$, and $q_I$ for the total mass of the competitors of $I$.

Here is a useful consequence of fact 1. Suppose two disjoint rows $J,K$ meet a row $T$ on different columns, and $J,K$ each meet one further distinct packed center $A,B$, respectively, with the five rows forming a path $A,J,T,K,B$. Suppose each of $A,B$ has at least two available representatives on a common anchor different from its path column. The representatives avoid the other packed centers, including $T$. One can select disjoint representatives avoiding both $J,K$. Indeed each group misses the adjacent row automatically, and at most one member is blocked by the opposite row. Both groups cannot suffer a loss by fact 1. Select first from the smaller remaining group. Its choice rules out at most one in the other. We will also apply this observation when representatives have additional contacts **outside** the indicated centers.

Remove from consideration all rows touching any heavy anchor. Every remaining outside row has a nonheavy contact. To see this, an all-heavy double contact could be inserted along with a disjoint private choice at each end, replacing two by three. For three heavy contacts keep two private choices at each. In the directed case each pair of centers blocks at most one pair of choices by fact 1, so at most six of the eight triples are blocked. In the undirected case a conflict forces both anchors to contain the corresponding corner of the inserted triangle. Each anchor contains only one endpoint of its center's contact edge. Thus two different pairs cannot conflict, since their common center would have to use both endpoints. Choose disjointly for the only potentially conflicting pair. In either host the chosen pages avoid the inserted row, giving an augmentation.

For each nonheavy $J$ form a group $G_J$ consisting of its original private competitors and all remaining two-contact rows joining $J$ to a heavy center. Call the latter inherited representatives, and their heavy contacts parents. **Each nonempty group uses a single column of $J$.** Indeed two on different columns are disjoint. If only one parent is involved, restore it by one of its pages, avoiding the other representative if necessary. With no parents just insert both. With two distinct parents use the five-row observation with middle $J$. In each case the replacements increase the packing. Write $b,s,u$ for the numbers of groups of size at least two, one and zero, so $n=f+b+s+u$. The column of a nonempty group is its group anchor.

**Exclusion.** A remaining two-contact row $T$ avoiding group anchors cannot join a group of size at least two at $J$ to a nonempty group at $K$. Choose $S\in G_K$, then $R\in G_J$ disjoint from $S$. Both avoid $T$. Replace $J,K$ by $R,T,S$, restoring any displaced parents with private pages. If both representatives have the same parent, the pages miss both and at most one meets $T$. With only one inherited representative use fact 2. With distinct parents use fact 3. In an exceptional pattern switch $R$ to any other member of $G_J$. It still avoids $S$, because both endpoints of its group anchor are outside $S$. A second exception would force the same apex outside $J$ and hence exactly the original $R$. All cases increase the packing, proving the exclusion.

#### The second set of replacements

Call a parent reliable if it has at least four competitors and $y_I\le1/4$. A representative is reliable if original or inherited from such a parent. Let $B$ count groups with at least two reliable representatives.

**Second exclusion.** Fix an empty group at $J$. All two-contact rows from $J$ to the $B$ groups avoiding group anchors use at most **one** column of $J$. Suppose $T,O$ used different columns. They are disjoint. If their other center is the same, insert both and one reliable representative of that center, restoring its parent if present by avoiding at most two obstructions. If the other centers $A,D$ differ, apply the five-row observation to $A,T,J,O,D$ with reliable representatives. Obtain $R,S$ respectively, disjoint and avoiding $T,O$. Insert all four in place of $A,J,D$. To restore a parent $I$ of $R$, its pages already miss $R$. By fact 2 on $I,R,A,T,J,O$, at most one is lost to $T,O$ together. Another may be lost to $S$. With a common parent the same argument suffices, and with distinct parents each retains at least two choices, so one can use disjoint pages. The right end works by reversal of the path. All restored pages avoid the remaining packed rows by privacy. Again we gain one row.

#### Charging the two exclusions

Set $E=2Y-3n$ and $W=f-E-Z$. Counting loads on the $3n$ packed columns gives
$$
 E+Z\le\sum_{I\in M}(q_I-y_I),\qquad
 W\ge\sum_{I\in H}(1+y_I-q_I)\ge0. \tag{T1}
$$
A packed row counts three times, a private competitor once, and other outside rows twice or three times. Nonheavy summands in the first inequality are nonpositive, and $q_I+y_I\le1$ for heavy $I$.

Write $X=\sum_{J\notin H,\ J\in M}(y(G_J)-y_J)$. Removing the heavy anchors costs at most $f$ mass. On the $3(n-f)$ remaining packed columns, nonheavy packed rows count three times and group members once. Other surviving outside rows count at least twice, except that a three-contact row can now count only once, costing at most $Z$ in total. Hence $E+f\le X+Z$.

An inherited representative $R$ with parent $I$ at $J$ satisfies $y_R\le\max(y_I,y_J)$. Replace $I,J$ by $R$ and a private competitor of $I$ and use lexicographic maximality. Also $y_R+y_I\le1$, so $y_R-y_J\le1/2$. For reliable representatives this difference is at most $1/4$, and for original ones at most zero. A whole group has mass at most one. The total inherited mass from unreliable $I$ is at most $2(1-y_I)$ by the two nonanchor capacities. This is at most $3(1+y_I-q_I)$, since for $y_I\ge1/4$ use $q_I\le1-y_I$, and otherwise use $q_I\le3y_I$ by unreliability. In a group outside the $B$ groups, charge at most one reliable representative against $y_J$ and charge every other representative to its unreliable parent. Thus
$$
 E+f\le b+s/2+Z,\qquad E+f\le B+(n-f-B)/4+3W+Z. \tag{T2}
$$

For the first exclusion pay one on every heavy anchor and every group anchor, half on each remaining column at singleton groups, and one on all three columns at empty groups. This covers all but possibly the outside triple contacts. For the second exclusion pay one on those same anchors, half on both other columns of every nonempty group outside the $B$ groups, and at each empty group pay one on its designated column (any if none is required) and half on each other column. To check these assignments, a surviving double contact to a heavy is a group member. A double contact between nonheavy centers avoiding anchors either meets an empty group or joins two singletons by the first exclusion. In the second assignment any such contact meeting a $B$ group uses the designated column at an empty group. All packed rows are covered as well. Multiplying the covers by the row masses and charging the exceptions directly therefore gives
$$
 Y\le f+b+2s+3u+Z,\qquad Y\le f+2(n-f)-B+Z. \tag{T3}
$$
Combine the first slacks of (T2),(T3) with multipliers $4,2$, then the second slacks with multipliers $8,6$. The results are
$$
 13E+8W+2Z\le3n,\qquad 27E-8W+2Z\le5n .
$$
Adding gives $40E+4Z\le8n$, exactly the asserted bound. The verifier reproduces these linear identities on a basis. No row weights were rounded. $\square$

**Integral consequence [Advancement].** In the undirected setting if some optimum fractional cover is positive on every used column, then $\boxed{5\tau\le12\nu}$. This includes optimum covers with maximum strictly below $1/2$, and full edge-transitive hosts (average an optimum, giving thirds in the nonempty case). If the maximum cover entry is below one half, a zero on any row would force its sum below one. Every positive cover column has packing load one by equality in weak duality. Hence there are at most $3\nu^*$ used columns. A uniform binary coloring of the vertices covers all triangles by the monochromatic edges at expected cost at most $3\nu^*/2$. Apply T1. This is the support argument of Carbon #9 with a stronger packing input. Buying a column of fractional cost $1/2$ and iterating does not by itself preserve that $3/2$ cost multiplier.

### Sharp SDP gaps when every triangle has a private edge

Call a row *private* if at least one of its three columns occurs in no other row. A column is an arc for directed triangles. The result allows arbitrary multiplicity on the other columns and applies to selected subfamilies.

**Theorem [New Result].** Over nonempty families in which every row is private, the suprema below are maxima.

| Host | $\max \vartheta/\nu$ | $\max \vartheta'/\nu$ |
|---|---:|---:|
| $K_4$-free undirected | $9/8$ | $\sqrt5/2$ |
| Oriented | $\sqrt5/2$ | $\sqrt5/2$ |

All four extrema occur for full triangle families. In particular the undirected cone below exceeds the pentagon ratio for ordinary theta. The proof combines the matching case of the paths min–max, the theta primal and dual, and a finite realization test. Its graph form gives the first row for the line graph of every triangle-free graph.

**Reduction.** Discard one private column per row and regard each remaining pair as an edge of a graph $H$ on columns. Rows cannot share two columns. Moreover $H$ is triangle-free. Indeed, three distinct original host edges pairwise sharing an endpoint form either a triangle or a star. The first case cannot give three different rows, and the star requires all three edges between its leaves in the undirected case. In the directed case three incident arcs cannot be pairwise composable at the hub. The conflict graph is $L(H)$, $\nu$ is the matching number $m(H)$, and $\tau$ is the vertex cover number of $H$ since each discarded column can be replaced by either endpoint of its row. Conversely the cone over any triangle-free $H$ is $K_4$-free, with one triangle per base edge and these exact invariants.

We use the trace-one primal $X\succeq0$ with $X_{ij}=0$ on conflicts, maximizing $\langle J,X\rangle$, and also $X\ge0$ entrywise for $\vartheta'$. For either parameter $p$, partitioning the vertex set costs at most the sum of the induced values. For Gram vectors $u_i$ of $X$ the sum on each part has norm at most $\sqrt{p(\mathrm{part})\sum_{i\in\mathrm{part}}\|u_i\|^2}$ by normalizing its principal submatrix, so the triangle inequality and Cauchy–Schwarz suffice. Both parameters are monotone under induced subgraphs by zero padding.

By Tutte–Berge take $S\subseteq V(H)$ with
$$
m(H)=|S|+\sum_{Q\text{ component of }H-S}\lfloor |Q|/2\rfloor.
$$
Assign edges meeting $S$ to one incident vertex in $S$, at cost at most $|S|$ by cliques, then pay separately for $L(Q)$. The half weight on each vertex covers every edge of $Q$, giving $p(L(Q))\le |Q|/2$. This suffices for even orders and orders at least 11, since $11/10<\sqrt5/2$. Bipartite graphs satisfy the matching bound by König, so orders 1 and 3 are harmless. At order 5 the only nonbipartite possibility is $C_5$, with both values $\sqrt5$. At order 9 the half bound already gives $9/8$ for ordinary theta in the undirected case.

**A parity inequality.** Suppose deleting one vertex makes $Q$ bipartite and $n=|Q|$ is odd. Choose signs $s_v=\pm1$ bipartitioning the rest. All monochromatic edges form a star and have the same sign $\epsilon$ if any. We use a projection bound directly from the ordinary primal. For a unit handle $h$ and pairwise orthogonal directions on incident edges, let $z_e$ be the projection of $h$ onto the edge direction and $r_v=h-\sum_{e\ni v}z_e$. The sum $z$ of the monochromatic projections satisfies $\langle h,z\rangle=\|z\|^2\le1$. With $b=\sum s_v$ odd,
$$
\Big\|\sum_v s_v r_v\Big\|^2=\|b h-2\epsilon z\|^2
=(1-\|z\|^2)b^2+\|z\|^2(b-2\epsilon)^2\ge1.
$$
If $z=0$ either sign works. By Cauchy–Schwarz, $1\le n\sum_v\|r_v\|^2=n(n-2\sum_e\|z_e\|^2)$. To see why this bounds the primal, write $X$ as the Gram matrix of vectors $u_e$. Use their normalized directions (zero projections for zero vectors) and $h$ along $\sum_e u_e$ when nonzero. Orthogonality on incident edges holds, and Cauchy–Schwarz gives $\langle J,X\rangle=(\sum_e\langle h,u_e\rangle)^2\le(\sum_e\|u_e\|^2)\sum_e\|z_e\|^2=\sum_e\|z_e\|^2$. The zero-sum case is immediate. Thus $\vartheta(L(Q))\le(n-1/n)/2$, at most $40/9<2\sqrt5$ for $n=9$.

**Finite reduction for 7 and 9.** Extend the graph on the same vertices to a maximal triangle-free graph. This adds vertices to its line graph while preserving all adjacencies among old ones. A nonbipartite maximal triangle-free graph contains an induced pentagon. Otherwise on a shortest odd cycle of length at least seven, vertices three steps apart cannot be adjacent (a chord gives a shorter odd cycle), and maximality makes them have a common neighbor. The three-step path together with that neighbor gives a pentagon, as a neighbor internal to the path would create a triangle.

Label that pentagon $0,\ldots,4$ in order. Enumerate the other vertices' neighborhoods on it as a nondecreasing list of masks from the 11 independent sets, then add any subset of pairs of outside vertices with disjoint masks. Retain exactly those graphs where each pair is adjacent XOR has a common neighbor. This is precisely triangle-freeness plus maximality. The verifier obtains 15 lists at order seven and 135 at order nine, with repetitions up to isomorphism allowed. At order seven there is an independent set of four, giving a cover of three, or the graph is isomorphic to $S_7$ below. At order nine 65 lists fail the vertex-deletion test, all isomorphic to $A$ or $B$. These are exact adjacency masks, bit $j$ denoting vertex $j$.

```
S7  18  37  74  52  73  74  52
A   82 133  42 212 265 324  41 266 176
B   50  69 298  84 393 133 394 112  84
```

**Integer dual certificates.** Sort edges lexicographically from index 0. Form
$M=tI-1000J+W$. Give the unordered intersecting pairs of distinct edges their orbits under vertex automorphisms, sorted by the least pair in each orbit. The listed entries of symmetric $W$ are constant in this order. All other entries are zero except the single symmetric pair specified in the last column.

| Graph | $t$ | Orbit entries | Extra pair |
|---|---:|---|---|
| $S_7$ | 3350 | 1681,1846,764,2068,1668 | none |
| $A$ | 4472 | 2462,2162,2163,2291,2335,2325 | $(0,12)\mapsto-1205$ |
| $B$ | 4472 | 2393,2447,2101,2162,1519,2526,2505,1632,2519,2432,2421,2218,2210,2095,2404 | $(1,6)\mapsto-1153$ |

All three matrices have strictly positive successive Schur pivots, checked by rational elimination. Thus $0\le\langle M,X\rangle\le t-1000\langle J,X\rangle$ for the ordinary primal on $S_7$ and the entrywise nonnegative primal on $A,B$. Squaring gives $3350/1000<3\sqrt5/2$ and $4472/1000<2\sqrt5$. This proves all upper bounds except ordinary theta at order nine for oriented systems.

**Directed realization test.** The original graph $Q$ at order nine may be a proper subgraph of its maximal extension. If it fails the vertex-deletion test, it contains a spanning edge-minimal failure in $A$ or $B$. Recursively delete any edge preserving failure, deduplicating labeled masks. This produces respectively 29 and 20 terminal graphs. No terminal graph admits the required oriented realization. Here are the full decision rule and its justification. Use formal tail and head symbols for each vertex of the terminal graph, representing one retained arc. For each edge $ij$ either identify head $i$ with tail $j$, or head $j$ with tail $i$. In the first case the closing arc goes from head $j$ to tail $i$, and conversely in the second. Take the equivalence closure of these identifications. Reject if any retained or closing arc is a loop, or if any two of these distinct columns have the same unordered endpoint pair. Rejection persists under all additional identifications, so pruning after each edge is exact. Every actual realization makes one of these choices at every step, and additional host coincidences cannot undo rejection. The verifier exhausts this binary search, with $C_5$ as a positive control. Hence the parity inequality always suffices in the oriented case.

**Equality and strict separation.** $W_5$ (a five-cycle and hub) and the tournament $I(5,2)$ (steps 1 and 2 modulo 5) have five rows, pentagon conflicts, and $(\nu,\nu^*,\tau)=(2,5/2,3)$. Each has one private column per row. For $A$, a matching uses edges $0,5,10,11$ and a minimum vertex cover is $\{0,1,3,5,8\}$, of size five by the verifier. The cone therefore has $(\nu,\nu^*,\tau)=(4,9/2,5)$. Indeed the following symmetric matrix $P$ on $L(A)$, given by upper triangular rows, has trace 72, sum 324, zeros on conflicts and rank six with positive nonzero Schur pivots and vanishing rows at zero pivots. Thus $P/72$ proves $\vartheta=9/2$ by the half cover. The negative entry is essential since $\vartheta'\le4472/1000<9/2$.

```
4 0 0 0 0 1 3 1 1 1 3 3 -2 3
6 0 4 2 2 0 0 3 1 0 3 3 3
6 2 4 1 3 3 0 2 3 0 3 0
6 0 0 0 2 1 3 0 3 3 3
6 3 3 1 2 0 3 0 3 0
4 0 0 0 0 2 3 1 1
6 2 3 1 4 0 0 2
4 0 0 0 1 1 3
4 0 1 0 1 2
4 3 2 1 0
6 2 0 0
6 0 4
4 0
6
```

This establishes the two distinct sharp constants and an actual full-host strict separation. The discarded-column hypothesis matters to the reduction.

### Exact host witnesses and an obstruction to contracting the LP gap

Here are values in the order packing, Schrijver theta, Lovász theta, fractional packing, cover. They give the requested ratios by division. All rows in this table are full families except the expressly abstract last entry.

| Family | $\nu$ | $\vartheta'$ | $\vartheta$ | $\nu^*$ | $\tau$ |
|---|---:|---:|---:|---:|---:|
| $W_5$, $I(5,2)$ | 2 | $\sqrt5$ | $\sqrt5$ | $5/2$ | 3 |
| $K_{3,3,3}$, also cyclically oriented | 9 | 9 | 9 | 9 | 9 |
| Carbon's McGee $\ltimes P_3$, sorted neighbors | 18 | 18 | 18 | 18 | 19 |
| $QR_7$ | 7 | 7 | 7 | 7 | 7 |
| $QR_{11}$ | 17 | $55/3$ | $55/3$ | $55/3$ | 20 |
| Cone over $A$ | 4 | $[4,559/125]$ | $9/2$ | $9/2$ | 5 |
| Abstract $\mathcal H_{10}$ | 3 | $(3+\sqrt2+\sqrt{11-2\sqrt2})/2$ | $3+1/\sqrt2$ | 4 | 4 |

For completeness, a connected 2-regular conflict graph on five vertices is $C_5$ (a simple 2-regular graph on five vertices must be connected). Each of the two pentagon hosts has exactly one private column per row and one column per consecutive pair. The packing and cover counts follow by alternating edges and the fractional counts by half weights. With $C$ the cycle adjacency matrix and $\bar C=J-I-C$, the primal $(I+(\sqrt5-1)\bar C/2)/5$ has objective $\sqrt5$. The dual slack $\sqrt5 I-J+(5-\sqrt5)C/2$ is PSD, as is the primal, since $C^2=I-C+J$ and the same holds for $\bar C$, giving eigenvalues $(-1\pm\sqrt5)/2$ off the constant direction. For the tripartite graph, use rows $(i,j,i+j)$ modulo 3 and the nine edges between the first two classes as a cover.

**McGee computation.** On $\mathbb Z_{24}$ take cycle neighbors and the chord from $i$ of step $12,7,-7$ according as $i\bmod3=0,1,2$. Join the first to the second and the second to the third neighbor in increasing label order at each vertex. Direct enumeration gives 84 edges, no $K_4$, and exactly the 48 planned triangles. Number the 36 original edges lexicographically starting at zero, so each added link gives a pair of labels. The resulting graph on labels has a perfect matching and a 19-vertex cover, listed in the verifier. The lower bound 19 follows by two disjoint nine-cycles
$(0,1,22,23,24,16,15,4,3)$ and $(5,6,31,30,28,27,26,8,7)$ together with nine disjoint edges on the rest. Every cover thus costs at least $5+5+9$. Half weights give fractional cost 18. This sharpens the cost-only test for this instance in Carbon #9.

**A reusable saturation criterion [Advancement].** In any nonempty triple system with constant column multiplicity three, assume the rows are transitive under automorphisms and the real column-by-row incidence matrix $D$ has nonzero kernel. Then $\vartheta=\nu^*=|F|/3$. Indeed, the orthogonal projector onto the kernel has positive constant diagonal by transitivity, so normalize it to a Gram matrix $K$ of unit vectors. Every column gives a zero sum of three vectors, forcing all pairwise inner products there to be $-1/2$. The all-ones vector is orthogonal to the kernel since row lengths are three. Consequently $(J+2K)/(3|F|)$ is a trace-one primal of value $|F|/3$, matched by the uniform one-third cover. If no entry of $K$ is below $-1/2$, the same holds for $\vartheta'$. For directed triangles, incidence singularity here follows automatically. The matrix is square by counting, and the signed incidence of arcs at any active host vertex gives a nonzero left null vector.

**Paley tournaments [Obstruction].** Orient by the nonzero square differences of the field. For prime powers $q\equiv7\pmod{12}$ take $r$ of order three in the square subgroup (cyclic of order $(q-1)/2$). For each square coset modulo $\langle r\rangle$ choose $d$ and use every translate of the triangle of successive steps $d,rd,r^2d$. This partitions arcs since $1+r+r^2=0$. The uniform one-third cover now gives $\nu=\vartheta'=\vartheta=\nu^*=q(q-1)/6$. For 7 all cyclic triples use step 1, giving the matching-size cover as well. The verifier checks 7, 19, 31 and 43.

For 11 label both the arc $(x,x+d)$ and the row $(x-d,x,x+d)$ by $(x,d)$, ordering $x=0,\ldots,10$ and within it $d=1,3,4,5,9$. All zero-sum square triples have exactly two equal steps, so these are exactly the 55 rows. Affine maps with square slope act transitively. Define an integer matrix $P$ by taking its entry at $((x,d),(y,e))$ from the following array at $((y-x)/d,e/d)$ over the field, with the same ordering.
```
10  2  2  4  4
-5 -3  1  1 -5
 5  4 -2  3  1
-4  1  4 -1  0
 1 -1 -3  0  3
-2 -2 -1 -5 -1
-2 -2 -1 -5 -1
 1 -1 -3  0  3
-4  1  4 -1  0
 5  4 -2  3  1
-5 -3  1  1 -5
```
The verifier checks symmetry, $P^2=55P$, zero row sums, diagonal 10, all entries at least $-5$ and equality on every conflict. Thus $(5J+P)/825$ is a feasible Schrijver primal of value $55/3$. Every arc occurs three times, giving the same LP value. A packing of 18 would leave just one arc in a balanced tournament after removing directed cycles, impossible. The verifier supplies a packing of 17 and a cover of 20. It excludes cost 19 by branching on each of the three arcs of the first uncovered row, removing its incident rows and reducing the budget by one. A node with more than three times the remaining budget in rows is infeasible. This exhausts covers because some arc of the branching row must be bought.

Consequently **neither SDP satisfies** $p-\nu\le c(\nu^*-\nu)$ with any uniform $c<1$, even for full triangle-transitive oriented hosts at cap three. The exact ratios here are $p/\nu=55/51$ and $\tau/p=12/11$. The example rules out that contraction strategy without ruling out a uniform bound on $p/\nu$.

### The abstract ten-row test has two distinct exact SDP values

Take the rows of Carbon #9 in the following zero-based order.
```
0 7 10 | 0 1 11 | 4 6 9 | 2 9 10 | 2 8 11 | 0 5 6 | 6 8 12 | 2 3 13 | 3 7 12 | 1 3 4
```
The outer rows in cyclic order $(0,3,2,9,1,4,6,8)$ conflict exactly at distances 1 and 4. The two inner rows 5 and 7 do not conflict with each other and meet respectively the even and odd outer positions. The outer rows at weight one-half and the cover $\{0,2,3,6\}$ certify the LP value and cover 4. Rows $0,2,4$ pack, and the theta bound below excludes four. To verify nonembedding in any simple graph, label the three edges of row 0 on vertices $0,1,2$. At each step take an unplaced row with most already labeled edges, at least one by connectivity. Fix one such edge and try every existing third vertex or a single fresh one, in both assignments of the two remaining edges. Require consistency and distinctness of all column labels. This is exhaustive up to vertex renaming and has no surviving assignment.

**Proof of the SDP values.** Average the primal under octagon symmetries, swapping the inner rows when parity changes. The outer circulant block has diagonal $a$, entries $b,c$ at distances 2 and 3, and zeros at 1 and 4. The inner block has diagonal $d$ and off-diagonal $e$. The allowed cross entries equal $f$. Fourier modes $1,3,5,7$ and $2,6$ give $a\ge\sqrt2|c|$ and $a\ge2b$ respectively. The remaining two blocks, in orthonormal constant and alternating modes paired with the inner sum and difference, are
$$
\begin{pmatrix}a+2b\pm2c&\pm2f\\ \pm2f&d\pm e\end{pmatrix}
$$
up to sign of the off-diagonal. Increasing $b$ to $a/2$ preserves feasibility and improves or preserves the objective. If $a=0$ only the inner block contributes and the value is at most 2.

Otherwise set $t=c/a$, $x=8a$, $v=2(d+e)$, $w=2(d-e)$, $h=4f$, $A=x(1+t)$, $B=x(1-t)$. The trace and objective before normalization are $T=x+(v+w)/2$ and $O=2A+v+4h$. The constraints are
$$
 |t|\le1/\sqrt2,\quad v,w\ge0,\qquad 2h^2\le Av,\quad 2h^2\le Bw.
$$
For Schrijver also require $t,h\ge0$ and $v\ge w$. For ordinary theta,
$$
 (3+t)T-O=B+\tfrac{1+t}{2}v+\tfrac{3+t}{2}w-4h
 \ \ge\ B+4h^2/B-4h\ \ge\ 0.
$$
At $t=1/\sqrt2$, choose $x=4(1+t)$, $v=2(1-t)^2$, $w=h=2(1-t)(1+t)$, attaining equality.

For Schrijver let $\ell=(3+\sqrt2+\sqrt{11-2\sqrt2})/2>2$. Then $(\ell-2-2t)(\ell-1)\ge2(1-t)$ since the difference decreases in $t$ and vanishes at $1/\sqrt2$. Thus
$$
 \ell T-O\ge(\ell-2-2t)x+(\ell-1)w-4h
 \ge 2\sqrt{2Bw}-4h\ge0.
$$
At $t=1/\sqrt2$, $x=\ell-1$, $v=w=\ell-2-2t$, $h=1-t$ give equality. Normalizing by $T$ proves both claims. The verifier reduces the equalities in the rational basis $1,t,\ell,t\ell$ using $2t^2=1$ and $\ell^2=(3+2t)\ell-4t$. These distinct values describe an abstract system only.

### The same sharp constants for every nonnegative row weighting

**Theorem [New Result].** The four constants in the private-edge table remain sharp when triangles have arbitrary nonnegative rewards $w_e$, the packing maximizes their sum, and the SDPs replace $J$ in the objective by $\sqrt w\sqrt w^{\mathsf T}$. The private-edge hypothesis itself is equivalent, for these hosts, to the conflict graph having no induced claw. Indeed three neighbors using different columns of a center are pairwise disjoint, since otherwise their intersection together with the two center contacts gives three pairwise intersecting rows without a common column. Such a triple is impossible by the star-or-triangle argument above. Conversely three disjoint neighbors have to use three distinct columns.

**Proof.** Retain the graph $H$ on columns. Let $c$ be the appropriate constant. Take feasible trace-one Gram vectors $u_e$ for the weighted primal and a unit vector $h$ along $\sum_e\sqrt{w_e}u_e$ unless that sum vanishes, in which case the desired upper bound is immediate. Project $h$ onto each $u_e$ to get $z_e$, taken zero if $u_e=0$, and let $b_e=\|z_e\|^2=\langle h,z_e\rangle$. Each star has $b$-sum at most one by orthogonality. For every odd vertex set $U$ of $H$, let $R=E(H[U])$, $s=\sum_{e\in R} b_e$. If $s>0$ the Gram matrix of the $z_e$ in $R$, divided by $s$, is feasible for the corresponding unweighted primal on $L(H[U])$. In the Schrijver case all $\langle h,u_e\rangle$ are nonnegative by the original entrywise condition and the choice of $h$, so projection uses nonnegative multipliers. This feasible objective is
$$
\frac{\|\sum_{e\in R}z_e\|^2}{s}\ge
\frac{\langle h,\sum_{e\in R}z_e\rangle^2}{s}=s.
$$
The unweighted theorem therefore gives $s\le c\lfloor |U|/2\rfloor$ including the zero case. In the oriented case the subgraph inherits its realization by retaining just the corresponding rows. Consequently $b/c$ satisfies every blossom inequality and every degree constraint. By Edmonds's matching polytope theorem (`BlossomMatching.mem_conv_matchings_iff_inBlossomPolytope`) it is a convex combination of matching indicators. Finally
$$
\left\|\sum_e\sqrt{w_e}u_e\right\|^2
\le\left(\sum_e\|u_e\|^2\right)\left(\sum_e w_e b_e\right)
\le c\max_{M\text{ matching}}\sum_{e\in M}w_e
$$
by Cauchy–Schwarz on the handle projections. The unit rewards already witness sharpness. This proof also furnishes a distribution over integral packings with prescribed marginals $b_e/c$.

### T2. [Obstruction] Sharp cover-to-SDP ratios even with a private column in every row

For either $p\in\{\vartheta',\vartheta\}$ one has
$$
 \sup_{\text{private, undirected }K_4\text{-free}}\tau/p=2,
 \qquad
 \sup_{\text{private, oriented}}\tau/p=3/2 .
$$
Both lower bounds use **full** triangle families. Both statements also hold with $p=\nu$ or $\nu^*$. In particular a uniform coefficient below two for $\tau/p$ on all $K_4$-free families is impossible. This direction matters because shrinking the denominator can only make rounding harder.

**Upper bounds.** The retained graph $H$ of the private-column reduction has $\tau=\tau_{\rm vc}(H)$ and $\nu=m(H)$. The endpoints of a maximum matching give the undirected upper bound. For the oriented case we include a short proof of the unweighted private-arc bound from `OrientedTuzaThreeHalves`. Use the Tutte–Berge set $S$ above. Buy $S$. In a component on $m$ retained arcs it suffices to find an independent set of size at least $m-\tfrac32\lfloor m/2\rfloor$. The arcs of a directed cut are independent, since no two compose. Fair independent vertex bits give expected size $m/4$, enough for even $m$ and, by rounding up, $m\equiv1\pmod4$.

When $m\equiv3\pmod4$ the goal is $(m+3)/4$. If the host graph of these arcs has three vertex-disjoint edges, give each pair opposite fair bits, independently between pairs and from all other vertices. This adds $3/4$ to the expectation. Otherwise endpoints of a maximal matching cover the arcs and number at most four. At most six arcs are internal to these endpoints. One direction across the partition has at least $(m-6)/2$ arcs, enough for $m\ge15$. For $m=3,7,11$ we need independent sets of sizes $2,3,4$ respectively in a triangle-free graph. The first is immediate. At seven use a degree-three-or-higher neighborhood, or greedily take three vertices if maximum degree is at most two. At eleven use a degree-four-or-higher neighborhood, or one vertex and the seven-vertex result on its nonneighbors. This proves the claim upon summing.

**Undirected lower bound.** A cone over a triangle-free graph $H$ of order $N$ has $\tau=N-\alpha(H)$ and $\nu^*\le N/2$ by half weights on the spokes. There are such graphs with $\alpha=o(N)$. For clarity take independent edge probability $n^{-3/4}$ on $n$ vertices. There are at most $n^{3/4}$ expected triangles, whereas the probability of any independent set of size $a=\lceil\delta n\rceil$ is at most $2^n\exp(-n^{-3/4}\binom a2)=o(1)$ for fixed $0<\delta<1$. Delete one vertex per triangle in a sample with at most $n^{7/8}$ triangles and no such set, available by Markov's inequality. Let $\delta$ tend to zero. This gives a shorter obstruction than the link product when density is not required.

**Oriented lower bound.** Start with an oriented graph $D$ whose undirected girth is at least seven. For each two-arc path $a\to b\to c$ add $c\to a$. Each added arc is new and specific to that path, by the exclusions of triangles and four-cycles. The result is oriented. Its only cyclic triangles are the intended ones. Indeed, replace the edges of any triangle by their underlying paths of length one or two. The connected union has at most six edges and hence is a tree. Three marked vertices at pairwise distance at most two in a tree are either a middle vertex with two neighbors, or three neighbors of a common fourth vertex. The latter case requires three incident arcs pairwise composable. The former is the intended path. Thus every row has a private closing arc. For $m=|A(D)|$, the retained graph has the original arcs as vertices and composable pairs as edges, allowing isolated vertices. Its independent sets are precisely subsets of directed cuts, since their tails and heads are disjoint. Consequently
$$
 \tau=m-\operatorname{maxdicut}(D),\qquad \nu^*\le m/2 .
$$

There exist such $D$ with $\operatorname{maxdicut}(D)\le(1/4+o(1))m$. Include each pair independently with probability $q=n^{-7/8}$ and orient it fairly. Put $M=q\binom n2$. The edge count is $(1+o(1))M$ in probability by the variance bound $M$. The expected number of cycles of lengths three through six in the shadow is at most $\sum_{i=3}^6(nq)^i=O(n^{3/4})$. For each fixed cut the forward count $X$ is a sum of independent indicators of mean at most $qn^2/8$. For any fixed $\delta>0$, choose small fixed $t>0$ with $(e^t-1)/4<t(1/4+\delta)$. Then
$$
 \Pr[X\ge (1/4+\delta)M]\le
 \exp((e^t-1)qn^2/8-t(1/4+\delta)M)
$$
by multiplying the moment generating functions and using $1+x\le e^x$. The exponent is at most $-c_\delta M$ for large $n$, so even $2^n$ cuts cost $o(1)$ in total probability. Delete one arc per short cycle in a sample with fewer than $n$ such cycles. This costs $o(M)$ and cannot increase a cut. Sending $\delta$ to zero proves the assertion. The verifier also constructs the closure on cyclically directed 7- and 11-cycles, checks every cyclic triangle, and independently matches its cover with the cut formula.

**Scope.** For unrestricted families the bounds here give $9/8\le\sup\vartheta/\nu\le8/5$ in the undirected case and $\sqrt5/2\le\sup\vartheta/\nu\le8/5$ in the oriented case. For $\vartheta'$ both intervals have lower endpoint $\sqrt5/2$. We do not infer the unrestricted suprema from the claw-free subclass. The $12/5$ integral corollary needs its support condition. In particular the argument does not establish a global integral bound below $5/2$ or a uniform oriented bound below two.

## Front 3. Cycle packing, sparse hosts and the cost of forbidding digons

Write $p(D)$ for the maximum number of vertex-disjoint simple directed cycles, counted up to cyclic rotation. Digraphs here are finite, nonempty, loopless, with no repeated arcs. Write $U(D)$ for the simple undirected shadow, counting a reciprocal pair once. Let $p^*$ be the fractional packing with unit vertex capacities and $h,h^*$ the integral and fractional feedback vertex numbers. The LP duality $p^*=h^*$ uses ordinary cycle constraints of right-hand side one. The prices $z$ of `CyclePacking` and `VariablePriceBalls` have right-hand side two.

### B1. [New Result] An all-$k$ necessary minor and induced-subgraph obstruction

Suppose $\delta^+(D)\ge 2k-1$ but $p(D)<k$. Then each of the following holds for some $4\le j\le k$, with possibly different $j$ in the two assertions.

* Some induced shadow on $m\ge4j-1$ vertices has at least $(2j-1)m$ edges. One can take $m=|V(D)|-2(k-j)$.
* Some minor of $U(D)$ is the shadow of a strongly connected, arc-dominated, oriented, $(2j-1)$-out-regular digraph $H$ with $p(H)<j$. If its directed girth is $g$, this minor has minimum degree at least $2j-1+g\ge10$, and every open neighbourhood contains a cycle. Its order $N$ satisfies
  $$
  4j-1\le N\le (j-1)\big((2j-1)(2j-2)+1\big).
  $$

**Proof.** Deleting the two ends of any digon leaves minimum outdegree at least $2(j-1)-1$ at the next lower demand and preserves failure, since the digon extends any remaining packing. At each step the input has at least $2j$ vertices. Demand three cannot fail by `ExactK3.bermond_thomassen_k3`, and demands one and two follow from a longest path and the two-cycle theorem. When the digons run out, a simple orientation with minimum outdegree $2j-1$ has at least $(2j-1)m$ distinct underlying edges. Compare with $\binom m2$.

For the second conclusion choose, over all failures at demands $j\le k$ whose shadow is a minor of the original, one of minimum order, breaking ties by minimum arc count. A sink strong component inherits the degree bound, so the choice is strong. Digon deletion and individual arc deletion show that it is oriented and exactly $d=2j-1$ out-regular. If $x\to y$ has no common predecessor, discard $x$'s other outgoing arcs, merge $x$ into $y$, and suppress repetitions. No row loses an out-neighbour, since $y\not\to x$ and no other row sees both. A packing lifts by replacing a redirected $a\to y$ with $a\to x\to y$ if needed. Only one packed cycle uses $y$. The shadow is a minor, contradicting minimality. Thus every arc has a common predecessor.

For each $v$, every $u\in N^-(v)$ has an in-neighbour there. Strong connectivity makes this set nonempty, so it contains a cycle $C_v$. This is the in-neighbourhood lemma of #53. Consequently $d^-(v)\ge g$ and orientedness gives the claimed minimum degree. For the order bound join $v,w$ when their in-neighbourhoods intersect. Each row contributes at most $\binom d2$ pairs to this auxiliary graph. In a uniform random ordering, vertices earlier than all their neighbours form an independent set of expected size $\sum_v1/(1+\deg v)\ge N/(1+d(d-1))$ by Cauchy–Schwarz. Independent vertices give disjoint cycles $C_v$, so the expectation is at most $j-1$. This last size estimate is [Alon's classical counting argument](https://www.math.tau.ac.il/~nogaa/PDFS/dicycles3.pdf). $\square$

**Consequences.** Each of the following hypotheses suffices for BT, simultaneously for every $k$, with arbitrary digons.

1. Every nonempty induced shadow has $e<7m$. Equivalently, the maximum average degree is below $14$. The same obstruction also gives BT on every graph of order at most $2k+6$ (then $m\le2j+6<4j-1$), and on every graph embeddable in Euler genus at most $21$. Indeed an oriented residual has $m\ge15$, hence $7m\le 3m-6+3\gamma$ would force $3\gamma\ge66$. Here $\gamma$ is Euler genus, twice the orientable genus. The usual surface edge bound follows by summing face degrees in a cellular embedding of each connected component of order at least three, using $3f\le2e$ and Euler's formula. Equivalently apply it just to a connected component of the oriented residual, which itself inherits the outdegree floor.
2. The shadow excludes $K_9$ as a minor. We use the external [Song–Thomas extremal theorem, Theorem 1.3](https://thomas.math.gatech.edu/PAP/K9/k9.pdf). At $m\ge9$ an exception with at least $7m-27$ edges is $K_{2,2,2,3,3}$ or a $(K_{1,2,2,2,2,2},6)$-cockade. The two base graphs have respectively $(m,e)=(12,57),(11,50)$ and clique gluing along six vertices preserves $e=7m-27$ since $7\cdot6-\binom62=27$. Neither reaches $7m$.

   There is a shorter route for $K_6$ using only the repository's minimum-degree-three $K_4$-minor lemma. Any graph with $e\ge cm$, $m>0$, for positive integer $c$, has a minor with an edge and every edge in at least $c$ triangles. Choose a nonempty minor of smallest order still satisfying the inequality. Contracting an edge with fewer than $c$ common neighbours would lose at most $c$ edges. With $c=3$ a nonempty open neighbourhood therefore has minimum degree at least three, giving a $K_4$ minor there and $K_5$ after adjoining the centre. With $c=6$ the neighbourhood has at least three times its order in edges, now giving $K_5$ there and $K_6$ at the centre.
3. Every nonempty minor has a vertex of degree at most nine. This includes **all partial $9$-trees**. In a tree decomposition of width at most nine, each edge contraction replaces its two endpoints throughout by a single vertex whose occurrence subtree is connected since the two subtrees met. Deletion is immediate. Suppress leaf bags contained in their neighbours. A vertex private to a remaining leaf has all its neighbours in that bag, and in the one-bag case any vertex works. Thus the second obstruction is impossible.

In item 1 the small-order and surface conclusions use the residual's required order, so neither requires a separate sparsity check on unrelated small induced graphs. At $k=4$, any digon already suffices. Otherwise any failure reduces to a $7$-out-regular oriented minor on $15$ through $129$ vertices. None of the reductions asserts that the remaining critical orientations exist.

### B2. [New Result] An exact transfer to oriented high-girth graphs

Fix $d\ge1$, $\delta^+(D)\ge d$, and positive integers $L_v$. Retain each original vertex as a root. After root $v$ put $L_v-1$ private layers of $d$ vertices each. Join the root to its first layer, each layer completely forward to the next, and the last completely to the original out-neighbours of $v$. When $L_v=1$ just keep that row. Denote the result by $R$.

The order is $|V|+d\sum_v(L_v-1)$, and $\delta^+(R)\ge d$. Exact $d$-out-regularity and strong connectivity each pass from $D$ to $R$. Constant even $L_v=L\ge2$ makes $R$ bipartite and oriented. Its directed girth is $L$ times that of $D$. In full generality,
$$
(p,p^*,h,h^*,\vartheta,\vartheta')(R)=(p,p^*,h,h^*,\vartheta,\vartheta')(D),
$$
where both SDPs are taken on the conflict graph of **all directed cycles under vertex intersection**.

**Proof.** A simple cycle necessarily visits roots and projects to a simple directed cycle on precisely those roots. Conversely each base cycle $C$ lifts by choosing one vertex per intervening layer, giving $d^{\sum_{v\in C}(L_v-1)}$ choices, each of length $\sum_{v\in C}L_v$. Two lifts meet exactly when their projections meet, since sharing a private vertex forces sharing its root. Thus integral packings project and lift. Fractional packings aggregate over each fibre, respecting root capacities, and lift using a fixed representative, since any private load is bounded by the corresponding root load. A transversal projects by replacing private vertices with their roots, merging repetitions. A fractional cover projects by adding their weights at the root. In both cases lifting with all private entries zero works.

The conflict graph replaces each base vertex by a clique of its lifts with complete joins on original conflict edges. For either trace-one SDP of #52, with incidence matrix $P_{C,\widetilde C}=1_{\pi(\widetilde C)=C}$, the pushforward $X\mapsto PXP^\top$ is PSD. It has trace one because every off-diagonal entry in a fibre is zero, retains total sum, preserves zeros on edges and preserves entrywise nonnegativity when imposed. Conversely extend a base solution by zero outside one representative per fibre. This proves both equalities. $\square$

For $k\ge2$ and **every** fixed directed girth floor, even restricted to strongly connected bipartite orientations, the least forcing degree for $k$ cycles agrees with the unrestricted degree. Indeed a counterexample at $d\ge1$ can first be trimmed to $d$ outgoing arcs per row and restricted to a sink strong component, then lifted with an arbitrarily large even $L$. The reverse implication is inclusion. The degree-zero endpoint for strong *nontrivial* graphs is immaterial for $k\ge2$, since a long even directed cycle itself fails at degree one.

### B3. [Obstruction] Exact sharpness examples, including the two SDPs and the price variance

Take $n=d+1=2k-1$ and $D=\overleftrightarrow K_n$, $k\ge3$. Every lifted cycle consumes at least two roots and disjoint pairs of roots yield $k-1$ cycles. The $L=2$ instance is the bipartite tournament construction of [Bai–Manoussakis, Corollary 2](https://arxiv.org/pdf/1805.02999). This rules out degree four at $k=3$ and degrees five and six at $k=4$. Thus the oriented forcing degree is **exactly five** at $k=3$ and **at least seven** at $k=4$, with sufficiency of seven equivalent to unrestricted BT at four. For any prescribed exact directed girth $g\ge3$, give one root length $\lfloor g/2\rfloor$ and the others $\lceil g/2\rceil$. Every cycle uses at least two roots and the shortest pair attains $g$. At most one length is one, so the result remains oriented.

The exact values are
$$
p=(n-1)/2,\qquad h=n-1,\qquad p^*=h^*=\vartheta'=\vartheta=n/2.
$$
Indeed leaving two roots in the base misses their digon. Unit cover price $1/2$ on each root and packing weight $1/(n-1)$ on each base digon are equal LP certificates. For the SDP lower certificate index the $M=\binom n2$ pairs by $e$, let $B$ be their unsigned vertex incidence matrix (one row per pair), and let $A=J-BB^\top+I$ be disjointness adjacency. On one chosen lift per pair use
$$
X=\frac{I+A/(n-3)}{M}
$$
and extend by zeros. This is entrywise nonnegative, vanishes at conflicts, has trace one, and has sum $1+\binom{n-2}2/(n-3)=n/2$. Since $B^\top B=(n-2)I+J$, $A$ acts by $\binom{n-2}2$ on constants, $-(n-3)$ on $B\mathbf1^\perp$, and $1$ on $\ker B^\top$. These subspaces span, proving positivity. The upper bound is #52's conflict inequality.

With #55's normalization the **unique** optimal nonnegative price is one on the roots, zero elsewhere. Replace all private layer prices by their minimum added once to the corresponding root and put zeros in the layer. Feasibility follows by choosing the least expensive lift of each cycle. Any nonzero layer strictly decreases total cost, since $d>1$. At optimum the remaining pair inequalities $z_u+z_v\ge2$ all bind by summation, forcing all entries one. Thus $\sum z_i(1-z_i)=0$, and both sides of the diagonal correction involving the stopping factor vanish. Increasing the variance coefficient cannot yield a positive uniform gain over the sharp fractional floor, even at arbitrarily large directed girth. This observation does not bound the power of other rounding arguments at degree $2k-1$.

### B4. [New Result] A gap above the sharp fractional floor, rigidity and exact rounding

Let $d\ge2$, $\delta^+(D)\ge d$, and put
$$
\eta_d=\frac{1}{10d^2(1+18d)^{\lceil d/2\rceil}}.
$$
The following three conditions are equivalent.
$$
2p^*(D)\le d+1+\eta_d,\qquad 2p^*(D)=d+1,\qquad
\exists W\subseteq V,\quad |W|=d+1,\quad |C\cap W|\ge2\text{ for every directed cycle }C.
$$
Under these conditions every optimum cycle price vector with threshold two is the same binary vector $1_W$. There are pairwise disjoint paths $P_w$ starting at $w\in W$, otherwise outside $W$, whose ends send arcs to **all other roots**. Thus
$$
p(D)=\lfloor(d+1)/2\rfloor,\qquad h(D)=d.
$$
At $d=2k-1$ this gives the integral BT conclusion on the entire indicated fractional class. The gap depends on degree alone, with no order or girth restriction. Its size is a sufficient certificate. We do not claim optimality.

**Proof.** We use the sharp fractional theorem of [Ai–Yi, §3](https://arxiv.org/pdf/2612.36586), implemented by `CyclePacking`, to analyse the total slack in all its Menger linkages. The new step compares fans for different full sets. For completeness, the sharp price bound used here also follows from the full-set and fan counts below by induction on graph order, for every positive degree floor. Choose a minimal full set as below without assuming small excess. If it has more than $r$ vertices, apply the inductive bound on the proper tight pieces to give total price at least $r+2$. Otherwise the fan count gives $r z(V)\ge r(r+1)$ directly. The induction starts vacuously when no positive degree floor is possible.

**Two large prices.** Let $r\ge2$, $\delta^+(G)\ge r$, $z\ge0$, $z(C)\ge2$ on all cycles, and $z(V)=r+1+\epsilon$, with $0\le\epsilon\le1/(10r^2)$. Put $\lambda=r\epsilon$. Two distinct vertices have price at least $1-9\lambda$. To prove this, note first that every entry is at most $1+\epsilon$, by deleting that vertex and applying the sharp bound at $r-1$.

For nonempty $Y$ put $b(Y)=|N^+(Y)\setminus Y|$. A full set $Q$ satisfies $b(Y)+|Q\cap Y|\ge r$ for every such $Y$. The entire vertex set is full, since any vertex of $Y$ has at least $r$ out-neighbors in $Y$ together with its boundary. Choose an inclusion-minimal full set. A tight set has equality in that condition. Every member of $Q$ lies in a tight set by minimality. The function $b$ is submodular since $b(Y)+|Y|$ is the size of a union of closed out-neighbourhoods. Thus intersecting tight sets have tight intersection and union. If $|Q|>r$, the maximal tight sets meeting $Q$ are disjoint proper sets $Y_i$ covering $Q$. Each induces minimum outdegree at least $r-b(Y_i)=|Y_i\cap Q|\ge1$. The sharp bound gives $z(Y_i)\ge|Y_i\cap Q|+1$, contradicting $z(V)<r+2$. Since $Y=V$ forces $|Q|\ge r$, we have equality.

For **every** full $r$-set, from $r$ distinct out-neighbours of any $p\in Q$ there are $r$ vertex-disjoint directed paths to $Q$, trivial paths permitted. Otherwise directed Menger gives a separator of size less than $r$. The vertices reachable from surviving starts after deleting the separator form a nonempty set, disjoint from $Q$, with boundary of size less than $r$, contradicting fullness. Since all $r$ targets are used and the paths are disjoint, no target can be internal. Prepending the first arcs gives walks $P_{pq}$, $q\in Q$, internally disjoint for fixed $p$, interiors outside $Q$. Call the family for a fixed $p$ its fan. Use the $r$ closed walks $P_{pp}$ and the concatenations $P_{pq}P_{qp}$ for unordered distinct pairs. Count the closing vertex only once. Each closed walk costs at least two by cycle extraction. Each root occurs $r$ times and each outside vertex at most once per fan. Consequently
$$
\sum_p z(\text{outside vertices missed by the fan from }p)
+\sum_{\text{closed walks above}} (\text{price}-2)
= r z(V)-r(r+1)=\lambda.
$$
In particular a paired walk has no repeated vertex apart from closure, since splitting at a repetition would give cost at least four.

Let $D(a,b)$ be minimum walk cost counting each tail, excluding the final vertex, and $L(a,b)=D(a,b)+z_b$ for distinct reachable endpoints. For $p\ne q$ in $Q$, $2\le D(p,q)+D(q,p)\le2+\lambda$. The excess of the actual cost of $P_{pq}$ over $D(p,q)$ is bounded by the excess of its paired walk over two. Thus
$$
0\le(r-1)z_p+z(V)-\left(2+\sum_{q\in Q\setminus\{p\}} L(p,q)\right)\le\lambda.
$$
Indeed this difference is precisely the missed mass of that fan, the excess of the self-return, and the individual path excesses combined. Therefore replacing $q$ in $Q$ by $y\notin Q$ while preserving fullness gives $|L(p,q)-L(p,y)|\le\lambda$ for each retained $p$.

Let $X$ be a minimal tight set meeting $Q$, and $t=|Q\cap X|$. Every tight set containing any $q\in Q\cap X$ contains all of $X$, by tight intersection. Hence *any* such $q$ can be replaced by *any* $y\in X\setminus Q$ while preserving fullness. For the fan from $p\in Q\cap X$, all $r-t$ paths to outside targets use distinct vertices of the $r-t$ element boundary of $X$. Paths to targets in $X$ must stay inside.

If $t\ge2$, take distinct $p,q\in Q\cap X$. On $P_{pq}$ count the heads instead of the tails. Apart from the first head $y$, their total price is at most $2\lambda$. For a single arc this is automatic. Otherwise $y\in X\setminus Q$, and the actual inclusive cost to $q$ is at most $L(p,q)+\lambda$, while the prefix costs at least $L(p,y)\ge L(p,q)-\lambda$. The reverse path has the same property. The two first heads are distinct by simplicity of the paired walk. Their total price is at least $2-4\lambda$, proving the claim by the cap $1+\epsilon$.

Now $Q\cap X=\{p\}$. Write $Q_0=Q\setminus\{p\}$, which is nonempty. For each $a\in Q_0$, put $c_a=2-L(a,p)$. Apply the row comparison and the two-way distance bound in the full sets $Q_0\cup\{y\}$, $y\in X$, to obtain
$$
D(a,y)\ge2-z_y-c_a-\lambda,\qquad D(y,a)\ge z_y+c_a-\lambda.
$$
On $Q_0$ draw an arc $a\to b$ for distinct roots when $P_{ab}$ visits $X$. If it visits $y\in X$, its tail cost is at least $D(a,y)+D(y,b)\ge2-c_a+c_b-2\lambda$. Consequently $D(b,a)\le c_a-c_b+3\lambda$. A directed cycle in this auxiliary graph would give, by reversing its cyclic order and concatenating minimum-cost walks, a positive closed walk of price at most $3r\lambda<2$. Choose a sink $a$.

Only $P_{ap}$ and $P_{aa}$ in this fan can meet $X$. On either path, each prefix ending at $y\in X$ costs inclusively between $L(a,y)$ and $L(a,y)+\lambda$, since shortening it by more would lower a closed price below two. All these $L(a,y)$ lie within $\lambda$ of $L(a,p)$. Hence on each path all visits to $X$ after the first cost in total at most $3\lambda$, by comparing the first and last prefixes. The fan misses at most $\lambda$ of $X$, as $p$ is a target. But $z(X)\ge2$ since $P_{pp}$ stays inside. The first visits therefore carry at least $2-7\lambda$ in total. Both must exist, since $1+\epsilon<2-7\lambda$, and they are distinct by fan disjointness. The individual cap proves the two-large-prices claim.

**Reduction to a final DAG.** Take any feasible price $z$ of total $d+1+\epsilon_0$ with $0\le\epsilon_0\le\eta_d$. Repeatedly apply the claim at current degree floor $r$, deleting two large vertices, except that when $r$ is odd delete just one. This reaches $r=0$ after $\lceil d/2\rceil$ steps without visiting one. While the new degree is positive the new excess is nonnegative by the sharp bound, and at every step the new excess over the new degree plus one is at most $(1+18d)$ times the old excess. Thus each use is legitimate since the accumulated upper bound is at most $\rho=1/(10d^2)$. The $d$ deleted vertices form a set $T$. Its complement $F$ has price at most $1+\rho$ and is acyclic. Every vertex of the original graph has price at most $1+\epsilon_0$.

Take two distinct roots $u,v\in T$. Each has an arc to $F$. Any path from either root through $F$ to a sink of $F$ uses at least $1-\epsilon_0$ price in $F$, since the sink must send to all $d$ roots. Thus the two roots have a common exterior descendant, since $2(1-\epsilon_0)>z(F)$. Take the earliest such $x$ in a topological order of $F$, using only approaches with interiors in $F$. The two prefixes to $x$ are disjoint before $x$.

There are two paths from $x$ to $\{u,v\}$ with interiors in $F$, disjoint after $x$ and ending at different roots. Indeed each vertex of $F$ has at least two out-neighbours in $F\cup\{u,v\}$. Suppress outgoing arcs of $u,v$. From any two chosen successors of $x$, deleting at most one vertex still leaves a start from which one can continue to a surviving target, by acyclicity of $F$. Apply directed Menger and prepend the arcs from $x$. The two suffixes cannot meet the prefixes in $F$ before $x$, by topological order. Attach each suffix to the prefix of its own target. These two cycles overlap only at $x$, so
$$
2(1-\epsilon_0)\le z(F)+z_x,\qquad z(F\setminus\{x\})\le 2\rho+2\epsilon_0.
$$
Now $W=T\cup\{x\}$ hits every cycle at least twice, since a cycle meeting it at most once would cost at most $1+3\epsilon_0+2\rho<2$. The binary price $1_W$ and the sharp floor force equality. Rerun with any optimum, $\epsilon_0=0$. Each successive excess is zero while the degree is positive. Every deleted vertex has price exactly one by the claim and the cap. Hence $z(F)=1$, forcing $z_x=1$. All optimum prices are binary, and uniqueness follows by averaging any two.

**Simultaneous integral rounding.** Follow an exterior path from each $w\in W$ until reaching an end with no exterior successor, using $w$ itself if needed. The exterior is acyclic, and each such end misses all roots from which it is reachable through the exterior, since a return gives a cycle with just one root. At least $d$ of $d+1$ roots are out-neighbours, so it misses precisely its own root. If two paths met they could follow the same suffix, giving an end with two origins. The paths are therefore disjoint. Arbitrary pairs of roots close simultaneously by cross-connecting the corresponding ends. This realizes the claimed packing, optimal since each cycle requires two roots. Deleting $d$ roots covers all cycles. Any $d-1$ vertices miss two entire paths, whose closed pair survives, proving $h=d$. $\square$

**Independent small-order check.** The verifier generates every labelled $d$-out-regular loopless digraph on $3\le n\le5$, $2\le d<n$, allowing digons. Among 8,884 graphs, exactly 1,739 admit a feasible price with entries in $\{0,1/3,2/3,1\}$ and sum $d+1$. In each case there is just one such vector, it is binary, and the verifier constructs all required disjoint root paths. The feasibility test applies sink deletion to every induced subset and enforces price at least two on each cyclic subset. Nonnegativity makes this equivalent to checking all cycles. This finite grid checks examples independently of the real-price proof.

**Two further consequences of B4.** If $d\ge3$, the cycles for all pairs of roots constructed above induce $L(K_{d+1})$ in the cycle conflict graph. They use fixed, mutually disjoint initial paths, so they intersect exactly when the root pairs meet. The B3 matrix works for every order at least four, including even orders. Hence $\vartheta'=\vartheta=p^*=(d+1)/2$. For $d=2$ every cycle uses at least two out of three roots, giving a complete conflict graph and both SDP values one.

More generally if $D$ is $s$-vertex-strong (deletion of fewer than $s$ vertices leaves it strongly connected) and a **proper** subset $W$ hits every cycle twice, then $|W|\ge d+s$. Choose an exterior sink in the acyclic complement and take all roots which can approach it with interiors in the complement. It sends to at least $d$ roots and to none of those origins. Deleting all origins blocks access from each of the surviving roots to the sink, so there must be at least $s$ origins. In particular a 2-vertex-strong equality graph in B4 must be the complete bidirected graph on $d+1$ vertices, since the roots must exhaust the vertices and all $d$ other vertices must be out-neighbors.

## Lean 4.35.0 blueprint and replay

The following are prospective file boundaries. Only the two study files were written. In particular the references to existing Lean statements are dependency suggestions, without a fresh kernel or axiom audit.

| Order | Sovereign Core work | Target applications and proof milestones |
|---|---|---|
| 1 | Extend `Core/FeedbackArcDeficit` with ordered missing-pair incidence symmetry (F2), the finite common-threshold distribution and the pivot margin lemma. Use `fasWeight_eq_min_backArcWeight` and finite induction on the vertex set. | Put the square overlap hypothesis and F4 under `Targets/CH`. Use `StationaryQuadratic.exponent_two_nonedge_sos`, `FeedbackArcDeficit.stationaryQuad_sub_one_eq_fwd_add_back_sub_two_nonEdge` and `StationaryReset.stationary_u2_eq_C_mul_sigma_sub_one_sub_arc_sq` for the two signs of the energy term. Formalize the extreme-point reduction separately from the load inequality. |
| 2 | Add a generic linear-triple exchange lemma on a finite row-to-column map. Its hypotheses are the three local facts, with the last exception replaced by the property that a second choice at that anchor succeeds. Store the nonincreasing weight list as a sorted multiset. Separate the exchange lemmas from the four linear inequalities. | In `Targets/Tuza` supply the two host instantiations. Start with `UndirectedFrontier.k4Free_no_incidence_six_cycle`, `k4Free_conflict_c5_forces_W5` and the oriented private-pair lemmas. Prove completeness of the finite extension rule by renaming vertices in order of first appearance. Factor by middle three rows and use the two explicit exception records. Combine T1 by `linarith`, apply `LovaszTheta.hypergraph_nu_le_lovaszTheta_le_nuStar` and `two_tau_le_three_tauStar_of_heavyFree` for the strict below-half case. |
| 3 | Extend `Core/LovaszTheta` with projection marginals, restriction, clique substitution, line-graph parity and a rational Schur-complement certificate checker. Import `BlossomMatching.tutte_berge_formula` and `mem_conv_matchings_iff_inBlossomPolytope`. The matching case of `SPaths.gallai_aPaths_minMax` is obtained by making all vertices terminals. | In `Targets/Tuza` prove the private-edge reduction and directed realizability exclusion. Check the small masks by independent verified recursions. Lift the Paley projector via $P^2=55P$ and symmetry, then the cone certificate by successive pivots. General payoff weights apply only in the claw-free theorem. |
| 4 | Add the general path replacement and root projection maps to `Core/SPaths`, with conflict clique substitution supplied by step 3. Use `hasDisjointDirCycles_of_contractArcOutPruned`, `arcDominated_inNeighbors_has_induced_dirCycle` and `dirCyclePackNum_eq_sum_sccs`. | In `Targets/BT` first prove the minor reduction with `ExactK3.bermond_thomassen_k3`, then treewidth and the elementary $K_6$ argument via `DirectedTreewidth`. Keep the Song–Thomas consequence separate unless its extremal theorem is available. |
| 5 | In `Core/CyclePacking` expose the full-set fan construction, the exact missed-mass identity and the change-of-one-target bound. Use `directed_menger`, `closedWalk_price_ge_two`, `ai_yi_cycle_price_on` and `ai_yi_cycle_price_ge_delta_add_one`. Keep the threshold-two normalization in `VariablePriceBalls.variable_price_variance_one_fifth` separate from unit LP prices. | In `Targets/BT` first specialize to zero excess, then prove the quantitative induction with an explicit invariant for the remaining degree, followed by the final DAG linkage and B4. |

For the F4 quintic, encode monomials as sorted five-tuples in $\mathrm{Fin}\ 9$ with integer coefficients. Prove once that sorted insertion models multiplication by a linear form, then evaluate by kernel reduction in small batches. For the finite graph proofs use a soundness and completeness lemma for each enumerator, with explicit lists or recursive splits checked by ordinary kernel reduction. No floating solver or trust in the Python evaluator is needed in the proposed Lean proof. Usual module gates remain compilation with no warnings, no proof placeholders, and an axiom audit restricted to `propext`, `Classical.choice`, `Quot.sound`.

### Independent finite tests

The two seven-row exceptions in T1 really occur in $K_4$-free hosts. In each case the union of the eleven named rows has 20 edges and 12 full triangles. The selected eleven have packing number four. The verifier tests every subpacking by branching on the first row, and confirms that no fixed choice restores both ends while inserting $R,T,S$. A separate directed example starts with a cyclic triangle $J$, grows $T$ on one arc, then $A$ on a new arc of $T$, each time adjoining one fresh vertex with the unique cyclic completion. On a new arc of $A$ grow two representatives. Grow a parent on a new arc of each representative, then four private pages on one new arc of each parent. The verifier recovers exactly these 15 cyclic triangles and a maximum packing of size four consisting of $J,A$ and the parents. Uniform fifths are feasible, so $A$ is counted by $B$ and $J$ is an empty group with the designated contact.

As a separate check, enumerate all $2^{15}$ edge masks on six labels, once as simple graphs with four-cliques filtered out and once as orientations of the complete graph. Store triangles as bitmasks on the underlying pairs. For tournaments each pair has only one direction, so intersections are preserved. Branch on the first row, recursively trying its omission and its inclusion with all intersecting rows deleted. Retain both branches on ties. The verifier checks the group and both exclusion statements on **every** maximum packing, including the second exclusion with every parent of at least four pages eligible. It caches equal row sets. The counts (hosts, distinct row sets, maximum packings with host multiplicity) are $(27626,3388,40499)$ and $(32768,8563,107600)$ respectively. These are regression tests in addition to the bounded path proof.

Run from the repository root with Python assertions enabled.

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/core/astra131_core55_cross_engine_remix_strike/verify_astra131.py
```

The script uses only integer, rational and explicitly reduced algebraic calculations. The finite cases certify the stated finite claims. The universal quantifiers in the report are justified by the proofs and the specified complete reductions to finite cases.

### Exact audit transcript

The absolute-path invocation exited with status 0.

```text
[AST PASS] /mnt/c/Users/briel/code/datg/studies/core/astra131_core55_cross_engine_remix_strike/verify_astra131.py (15298 AST nodes, 0 floats, 0 `/`, stdlib-only)
Front 1 PASS | square charge, 1287 quintic coefficients, C4, I(7,2), 10-vertex prime digraph
EXCHANGE PASS | mixed 17+41, double 61+180, exceptions 2+0 | 20Y+Z <= 32nu
HOST PASS | two exact failed replacements, directed 15-row second round
SIX VERTICES | hosts, row sets, maximum packings [(27626, 3388, 40499), (32768, 8563, 107600)]
Line graphs: 15 + 135 maximal lists, 3 PSD duals, 29 + 20 exclusions, cone 9/8
Host witnesses: W5, I(5,2), K333, McGee (18,19), Paley, QR11 (17,55/3,20)
Abstract H10: nonembedding and distinct exact algebraic theta values
CLOSURE PASS | directed 7- and 11-cycle completions, private arcs and cuts
BT PASS | routed K4,K5,K7 | girths 3,4,5,8 | exact cycle SDP, LP and prices
BT equality PASS | 8884 out-regular digraphs, 1739 feasible third-grid prices
PRICE PASS | fan bounds and residual recurrence through degree zero
[RUN PASS] /mnt/c/Users/briel/code/datg/studies/core/astra131_core55_cross_engine_remix_strike/verify_astra131.py (exit 0, 0 warnings, 0 __pycache__)
```
